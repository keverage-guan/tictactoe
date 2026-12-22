import TicTacToe.Bits
import Std.Data.HashSet

/-!
# The certificate checker (executable part)

`Decode` is untrusted: whatever stream it returns is checked. Soundness is in `Sound.lean`
and `Items.lean`.
-/

namespace TicTacToe

/-! ### Decoder (nothing is proved about it) -/

namespace Decode

def sextet (c : UInt8) : UInt32 :=
  if 65 ≤ c && c ≤ 90 then (c - 65).toUInt32
  else if 97 ≤ c && c ≤ 122 then (c - 71).toUInt32
  else if 48 ≤ c && c ≤ 57 then (c + 4).toUInt32
  else if c == 43 then 62 else 63

partial def base64 (s : ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if i + 3 < s.size then
    let v := sextet (s.get! i) <<< 18 ||| sextet (s.get! (i+1)) <<< 12 |||
      sextet (s.get! (i+2)) <<< 6 ||| sextet (s.get! (i+3))
    let acc := acc.push (v >>> 16).toUInt8
    let acc := if s.get! (i+2) == 61 then acc else acc.push (v >>> 8).toUInt8
    let acc := if s.get! (i+3) == 61 then acc else acc.push v.toUInt8
    base64 s (i + 4) acc
  else acc

partial def varint (b : ByteArray) (i : Nat) (sh acc : Nat) : Nat × Nat :=
  if i < b.size then
    let c := (b.get! i).toNat
    if c < 128 then (acc + (c <<< sh), i + 1) else varint b (i + 1) (sh + 7) (acc + ((c - 128) <<< sh))
  else (acc, i)

partial def literals (b : ByteArray) (n i : Nat) (out : Array UInt16) : Nat × Array UInt16 :=
  if n = 0 then (i, out) else
    let (v, i) := varint b i 0 0
    literals b (n - 1) i (out.push v.toUInt16)

partial def copy (n p : Nat) (out : Array UInt16) : Array UInt16 :=
  if n = 0 then out else copy (n - 1) (p + 1) (out.push (out.getD p 0))

partial def lz (b : ByteArray) (i : Nat) (out : Array UInt16) : Array UInt16 :=
  if i < b.size then
    let (h, i) := varint b i 0 0
    if h % 2 = 0 then
      let (i, out) := literals b (h / 2) i out
      lz b i out
    else
      let (d, i) := varint b i 0 0
      lz b i (copy (h / 2) (out.size - d) out)
  else out

def decode (s : String) : Array UInt16 := lz (base64 s.toUTF8 0 .empty) 0 #[]

end Decode

/-! ### Positions -/

@[inline] def lineOk (X O : List UInt16) (p q r : UInt16) : Bool :=
  let op := O.contains p; let oq := O.contains q; let or := O.contains r
  (!op && !oq) || (!op && !or) || (!oq && !or) ||
    (!op && X.contains p) || (!oq && X.contains q) || (!or && X.contains r)

/-- O has no winning cell. -/
def safe (X O : List UInt16) : Bool :=
  O.all fun a => O.all fun b =>
    let M := mask a b
    M == 0 || lineOk X O (p1 a M) (p2 a M) (p3 a M)

/-- `c` is a winning cell of X. -/
def winCell (X O : List UInt16) (c : UInt16) : Bool :=
  !X.contains c && !O.contains c && X.any fun a =>
    let M := mask c a
    M != 0 && X.contains (p1 c M) && X.contains (p2 c M) && X.contains (p3 c M)

/-- `s = [x₁, o₁, …, xₜ, a, b]` is a forced win with final winning cells `a`, `b`. -/
def forced : Nat → List UInt16 → List UInt16 → List UInt16 → Bool
  | n + 1, X, O, x :: o :: s =>
    !X.contains x && !O.contains x && safe (x :: X) O && winCell (x :: X) O o &&
      match s with
      | [b] => n != 0 && o != b && winCell (x :: X) O b
      | s => forced n (x :: X) (o :: O) s
  | _, _, _, _ => false

/-- The replies `o₁, …` of O in `s`. -/
def replies : List UInt16 → List UInt16
  | _ :: o :: s => match s with
    | [_] => []
    | s => o :: replies s
  | _ => []

/-- The critical cells of Lemma 5.2. -/
def crit (O s : List UInt16) : List UInt16 :=
  let os := replies s ++ O
  s ++ os.flatMap fun a => os.flatMap fun b =>
    if a < b then
      let M := mask a b
      if M == 0 then [] else [p1 a M, p2 a M, p3 a M]
    else []

/-! ### Trees -/

abbrev Stream := Array UInt16

def readSeq (A : Stream) : Nat → Nat → List UInt16
  | 0, _ => []
  | n + 1, i => A.getD i 0 :: readSeq A n (i + 1)

/-- Replies `z` (`k` of them, from position `i`), all answered by the node at `j`. Returns the
end of that node. -/
def group (A : Stream) (m : Nat) (rec : List UInt16 → Nat → Option Nat) (O : List UInt16)
    (j : Nat) : Nat → Nat → Nat → List UInt16 → Option (Nat × List UInt16)
  | 0, _, e, seen => some (e, seen)
  | k + 1, i, _, seen =>
    let z := A.getD i 0
    if valid m z then
      match rec (z :: O) j with
      | some e => group A m rec O j k (i + 1) e (z :: seen)
      | none => none
    else none

def groups (A : Stream) (m : Nat) (rec : List UInt16 → Nat → Option Nat) (O : List UInt16) :
    Nat → Nat → List UInt16 → Option (Nat × List UInt16)
  | 0, i, seen => some (i, seen)
  | g + 1, i, seen =>
    let k := (A.getD i 0).toNat
    match group A m rec O (i + 1 + k) k (i + 1) (i + 1 + k) seen with
    | some (e, seen) => groups A m rec O g e seen
    | none => none

/-- Check the tree at position `i` of the stream, for the position `(X, O)` with X to move and
at most `n` moves of X. Returns the end of the tree. -/
def tree (A : Stream) (m : Nat) : Nat → List UInt16 → List UInt16 → Nat → Option Nat
  | 0, _, _, _ => none
  | n + 1, X, O, i =>
    if A.getD i 0 == 0 then
      let len := (A.getD (i + 1) 0).toNat
      let s := readSeq A len (i + 2)
      if s.all (valid m) && forced (n + 1) X O s then some (i + 2 + len) else none
    else
      let y := A.getD (i + 1) 0
      if !(valid m y && !X.contains y && !O.contains y && safe (y :: X) O) then none
      else if A.getD (i + 2) 0 == 0 then
        let e := A.getD (i + 3) 0
        if valid m e && winCell (y :: X) O e then tree A m n (y :: X) (e :: O) (i + 4) else none
      else
        let len := (A.getD (i + 3) 0).toNat
        let s := readSeq A len (i + 4)
        if !(s.all (valid m) && forced n (y :: X) O s) then none
        else
          match groups A m (fun O' j => tree A m n (y :: X) O' j) O
              (A.getD (i + 4 + len) 0).toNat (i + 5 + len) [] with
          | none => none
          | some (e, seen) =>
            if (crit O s).all fun z =>
                (y :: X).contains z || O.contains z || seen.contains z || forced n (y :: X) (z :: O) s
            then some e else none

end TicTacToe
