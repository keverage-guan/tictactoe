import AG5Core.Search
import Std.Data.HashMap
/-!
# Tables and Boolean checks

All data and decidable checks used by the reductions, in a separate module so that they run as compiled code.
Nothing here is assumed: every property used later is established by one of the `...OK`, `...M1`, `...M2`, `chk` checks.
(The checks take a dummy `Unit` argument, and closed-term extraction is switched off for them, so that they are not
evaluated whenever the compiled module is loaded.)
-/
namespace AG5

/-- `f` maps every line of `F_5^m1` (coded, below `n1 = 5^m1`) to a line of `F_5^m2` -/
def affOK (m1 m2 : Nat) (f : Nat → Nat) : Bool :=
  allB (5^m1) fun a => decide (f a < 5^m2) &&
    allB (5^m1) fun d => decide (d = 0) ||
      (let fa := f a
       let e := sub m2 (f (add m1 a d 1)) fa
       decide (e < 5^m2) && decide (e ≠ 0) && allB 5 fun t => decide (f (add m1 a d t) = add m2 fa e t))

def permOK (n : Nat) (f : Nat → Nat) : Bool := ((List.range n).map f).isPerm (List.range n)

def dot3 (a b : Nat) : Nat := ((a%5)*(b%5) + (a/5%5)*(b/5%5) + (a/25%5)*(b/25%5)) % 5

/-- for each plane an affine permutation of `F_5^3` taking `z = 0` to it -/
def psi : Array (Array Nat) :=
  ((List.range 31).flatMap fun i =>
    let n := dirs3[i]!
    let ker := (List.range 125).filter fun u => u ≠ 0 && dot3 n u == 0
    let u := ker.head!
    let v := (ker.filter fun v => (List.range 5).all fun t => add 3 0 u t ≠ v).head!
    let w := ((List.range 125).filter fun w => dot3 n w == 1).head!
    (List.range 5).map fun e =>
      ((List.range 125).map fun p => add 3 (add 3 (add 3 (add 3 0 w e) u (p%5)) v (p/5%5)) w (p/25)).toArray).toArray

def psiF (k p : Nat) : Nat := psi[k]![p]!

def incP : Array Nat :=
  ((List.range 155).flatMap fun k =>
    let s := (psi[k]!).toList.take 25
    (List.range 125).map fun q => if s.contains q then 1 else 0).toArray

def incPF (k q : Nat) : Nat := incP[k*125+q]!

set_option compiler.extract_closed false in
def planesOK (_ : Unit) : Bool :=
  allB 155 fun k => affOK 3 3 (psiF k) && permOK 125 (psiF k) &&
    allB 125 fun p => decide (incPF k (psiF k p) = if p < 25 then 1 else 0)

set_option compiler.extract_closed false in
def planesM1 (_ : Unit) : Bool := allB 125 fun q => decide (sm 155 (fun k => incPF k q) = 31)

set_option compiler.extract_closed false in
def planesM2 (_ : Unit) : Bool := allB 125 fun q => allB 125 fun r =>
  decide (sm 155 (fun k => incPF k q * incPF k r) = 6 + if q = r then 25 else 0)

def masks : Array Nat := #[32470722, 32470384, 32470788, 32470658, 32470594, 32470352, 32470320, 32470289, 32470216, 32470128, 32469360, 32469255, 32466122, 32466009, 32459821]

/-- the 12000 affine maps of the plane, extended to `F_5^3` by the identity on `z` -/
def Gs : Array (Array Nat) :=
  ((List.range 625).flatMap fun abcd =>
    let a := abcd % 5; let b := abcd / 5 % 5; let c := abcd / 25 % 5; let d := abcd / 125
    if (a * d + 4 * (b * c)) % 5 = 0 then [] else
    (List.range 25).map fun ef =>
      ((List.range 125).map fun p =>
        let x := p % 5; let y := p / 5 % 5
        (a*x + b*y + ef%5) % 5 + 5 * ((c*x + d*y + ef/5) % 5) + 25 * (p/25)).toArray).toArray

def GF (g p : Nat) : Nat := Gs[g]![p]!

set_option compiler.extract_closed false in
def GsOK (_ : Unit) : Bool := allB 12000 fun g => affOK 3 3 (GF g) && permOK 125 (GF g) && allB 25 fun p => decide (GF g p < 25)

/-- untrusted lookup table: image mask ↦ (mask index, group element) -/
def orbTable : Std.HashMap Nat (Nat × Nat) :=
  (List.range 15).foldl (fun H i => (List.range 12000).foldl (fun H g =>
    let m := masks[i]!
    let e := Gs[g]!
    let im := (List.range 25).foldl (fun s p => if m.testBit p then s + 2^(e[p]!) else s) 0
    H.insert im (i, g)) H) (Std.HashMap.emptyWithCapacity 200000)

/-- the 30 lines of the plane `z = 0`: base point, direction, bit mask -/
def plLines : List (Nat × Nat × Nat) :=
  (List.range 25).flatMap fun a => ((List.range 25).filter isNorm).filterMap fun d =>
    let l := (List.range 5).map fun t => add 3 a d t
    if l.all (fun q => decide (a ≤ q)) then some (a, d, l.foldl (fun s q => s + 2^q) 0) else none

set_option compiler.extract_closed false in
def plLinesOK (_ : Unit) : Bool := plLines.all fun (a, d, l) =>
  decide (a < 125) && decide (d < 125) && decide (d ≠ 0) && allB 5 fun t => decide (add 3 a d t < 25) && l.testBit (add 3 a d t)

def bitsProper (m : Nat) : Bool := plLines.all fun (_, _, l) => m &&& l != 0 && m &&& l != l

def chk (m : Nat) : Bool :=
  if bitsProper m then
    if 15 ≤ sm 25 (fun p => ind (m.testBit p)) then
      match orbTable[m]? with
      | none => false
      | some (i, g) => decide (i < 15) && decide (g < 12000) &&
          allB 25 fun p => m.testBit (GF g p) == (masks[i]!).testBit p
    else true
  else true

/-! ### Hyperplanes of AG(4,5) -/

/-- normalised vectors of `F_5^4` (first nonzero digit is 1) -/
def isNorm4 (d : Nat) : Bool :=
  d % 5 == 1 || (d % 5 == 0 && (d / 5 % 5 == 1 || (d / 5 % 5 == 0 && (d / 25 % 5 == 1 || (d / 25 % 5 == 0 && d / 125 == 1)))))

def dirs4 : Array Nat := ((List.range 625).filter isNorm4).toArray

def dot4 (a b : Nat) : Nat :=
  ((a%5)*(b%5) + (a/5%5)*(b/5%5) + (a/25%5)*(b/25%5) + (a/125%5)*(b/125%5)) % 5

/-- position of the leading 1 -/
def lead (n : Nat) : Nat := if n % 5 ≠ 0 then 0 else if n / 5 % 5 ≠ 0 then 1 else if n / 25 % 5 ≠ 0 then 2 else 3

/-- affine permutation of `F_5^4` taking the hyperplane `x_3 = 0` to `{x : n·x = e}` -/
def phi : Array (Array Nat) :=
  ((List.range 156).flatMap fun i =>
    let n := dirs4[i]!
    let j := lead n
    let oth := (List.range 4).filter (· ≠ j)
    (List.range 5).map fun e =>
      ((List.range 625).map fun p =>
        let q := p%5 * 5^(oth[0]!) + p/5%5 * 5^(oth[1]!) + p/25%5 * 5^(oth[2]!)
        q + ((p/125 + e + 4 * dot4 n q) % 5) * 5^j).toArray).toArray

def phiF (k p : Nat) : Nat := phi[k]![p]!

def incH : Array Nat :=
  ((List.range 780).flatMap fun k =>
    let n := dirs4[k/5]!
    (List.range 625).map fun q => if dot4 n q = k % 5 then 1 else 0).toArray

def incHF (k q : Nat) : Nat := incH[k*625+q]!

set_option compiler.extract_closed false in
def hypOK (_ : Unit) : Bool :=
  allB 780 fun k => affOK 3 4 (phiF k) && permOK 625 (phiF k) &&
    allB 625 fun p => decide (incHF k (phiF k p) = if p < 125 then 1 else 0)

set_option compiler.extract_closed false in
def hypM1 (_ : Unit) : Bool := allB 625 fun q => decide (sm 780 (fun k => incHF k q) = 156)

set_option compiler.extract_closed false in
def hypM2 (_ : Unit) : Bool := allB 625 fun q => allB 625 fun r =>
  decide (sm 780 (fun k => incHF k q * incHF k r) = 31 + if q = r then 125 else 0)

end AG5
