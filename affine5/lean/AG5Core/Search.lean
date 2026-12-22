import AG5Core.Basic
/-!
# Verified exhaustive search over colourings of AG(3,5)

A plain backtracking search with unit propagation. The branching rule `pick` is untrusted:
soundness (`search_sound`) holds whatever point it returns. Every complete colouring the search reaches is checked
for its class sizes and for critical lines (`leaf`).
State: an array of 125 entries, `0` = undecided, `1` = red (`true`), `2` = blue (`false`).
-/
namespace AG5

/-- first nonzero base-5 digit is 1 -/
def isNorm (d : Nat) : Bool :=
  d % 5 == 1 || (d % 5 == 0 && (d / 5 % 5 == 1 || (d / 5 % 5 == 0 && d / 25 == 1)))

/-- the 31 normalised directions of `F_5^3` -/
def dirs3 : Array Nat := ((List.range 125).filter isNorm).toArray

/-- for each point `p` and direction index `j`, the four other points of the line -/
def tbl : Array Nat :=
  ((List.range 125).flatMap fun p => (List.range 31).flatMap fun j =>
    (List.range 4).map fun i => add 3 p dirs3[j]! (i+1)).toArray

def tblCheck : Bool :=
  allB 125 fun p => allB 31 fun j =>
    let k := (p*31+j)*4
    let d := dirs3[j]!
    decide (d < 125) && decide (d ≠ 0) &&
    decide (tbl[k]! = add 3 p d 1) && decide (tbl[k+1]! = add 3 p d 2) &&
    decide (tbl[k+2]! = add 3 p d 3) && decide (tbl[k+3]! = add 3 p d 4) &&
    decide (tbl[k]! < 125) && decide (tbl[k+1]! < 125) && decide (tbl[k+2]! < 125) && decide (tbl[k+3]! < 125) &&
    decide (add 3 p d 0 = p)

theorem tblCheck_ok : tblCheck = true := by native_decide

theorem line_ok {c} (h : Proper 3 c) {p j : Nat} (hp : p < 125) (hj : j < 31) :
    let k := (p*31+j)*4
    (tbl[k]! < 125 ∧ tbl[k+1]! < 125 ∧ tbl[k+2]! < 125 ∧ tbl[k+3]! < 125) ∧
    ¬ (c tbl[k]! = c p ∧ c tbl[k+1]! = c p ∧ c tbl[k+2]! = c p ∧ c tbl[k+3]! = c p) := by
  have := allB_spec (allB_spec tblCheck_ok p hp) j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := this
  refine ⟨⟨h7, h8, h9, h10⟩, ?_⟩
  rintro ⟨e1, e2, e3, e4⟩
  apply h p hp _ h1 h2
  intro t ht
  match t, ht with
  | 0, _ => rw [h11]
  | 1, _ => rw [← h3]; exact e1
  | 2, _ => rw [← h4]; exact e2
  | 3, _ => rw [← h5]; exact e3
  | 4, _ => rw [← h6]; exact e4

/-- colouring `c` agrees with the partial state `s` -/
def Ag (c : Nat → Bool) (s : Array Nat) : Prop :=
  s.size = 125 ∧ ∀ p, p < 125 → s[p]! ≠ 0 → c p = (s[p]! == 1)

theorem Ag.set {c s} (h : Ag c s) {q v : Nat} (hv : c q = (v == 1)) :
    Ag c (s.set! q v) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro p hp h0
  by_cases e : q = p
  · subst e
    have : (s.set! q v)[q]! = v := by
      simp [h.1, hp]
    rw [this]; exact hv
  · have : (s.set! q v)[p]! = s[p]! := by
      simp [h.1, hp, e]
    rw [this] at h0 ⊢; exact h.2 p hp h0

/-- what a line with other points coloured `xa xb xc xd` forces, given that `p` has colour `v` and `w` is the
opposite colour: `0` nothing, `1..4` the corresponding point must get `w`, `5` contradiction -/
def force (v w xa xb xc xd : Nat) : Nat :=
  if xa = w then 0 else if xb = w then 0 else if xc = w then 0 else if xd = w then 0 else
  if xa = v then
    if xb = v then
      if xc = v then (if xd = v then 5 else 4)
      else (if xd = v then 3 else 0)
    else if xc = v then (if xd = v then 2 else 0) else 0
  else if xb = v then (if xc = v then (if xd = v then 1 else 0) else 0) else 0

theorem force_spec (v w xa xb xc xd : Nat) :
    (force v w xa xb xc xd = 1 → xb = v ∧ xc = v ∧ xd = v) ∧
    (force v w xa xb xc xd = 2 → xa = v ∧ xc = v ∧ xd = v) ∧
    (force v w xa xb xc xd = 3 → xa = v ∧ xb = v ∧ xd = v) ∧
    (force v w xa xb xc xd = 4 → xa = v ∧ xb = v ∧ xc = v) ∧
    (force v w xa xb xc xd = 5 → xa = v ∧ xb = v ∧ xc = v ∧ xd = v) := by
  unfold force
  by_cases ha : xa = v <;> by_cases hb : xb = v <;> by_cases hc : xc = v <;> by_cases hd : xd = v <;>
    simp only [ha, hb, hc, hd, if_true, if_false] <;> (repeat' split) <;> simp

/-- scan the 31 lines through `p` (colour `v`); `w` is the opposite colour -/
def scan (p v w : Nat) : Nat → List Nat → Array Nat → Option (List Nat × Array Nat)
  | 0, q, s => some (q, s)
  | j+1, q, s =>
    let k := (p*31+j)*4
    let a := tbl[k]!
    let b := tbl[k+1]!
    let c := tbl[k+2]!
    let d := tbl[k+3]!
    match force v w s[a]! s[b]! s[c]! s[d]! with
    | 0 => scan p v w j q s
    | 1 => scan p v w j (a::q) (s.set! a w)
    | 2 => scan p v w j (b::q) (s.set! b w)
    | 3 => scan p v w j (c::q) (s.set! c w)
    | 4 => scan p v w j (d::q) (s.set! d w)
    | 5 => none
    | _ => scan p v w j q s

theorem bool_ne {x y : Bool} (h : ¬ x = y) : x = !y := by cases x <;> cases y <;> simp_all

theorem scan_sound {c} (h : Proper 3 c) {p v w : Nat} (hp : p < 125) (hv0 : v ≠ 0)
    (hcp : c p = (v == 1)) (hw : (w == 1) = !(v == 1)) :
    ∀ j, j ≤ 31 → ∀ q s, Ag c s →
      ∃ r, scan p v w j q s = some r ∧ Ag c r.2 := by
  intro j
  induction j with
  | zero => intro _ q s hs; exact ⟨_, rfl, hs⟩
  | succ j ih =>
    intro hj q s hs
    have ih := ih (by omega)
    obtain ⟨⟨la, lb, lc, ld⟩, hl⟩ := line_ok h hp (show j < 31 by omega)
    have key : ∀ z, z < 125 → s[z]! = v → c z = c p := by
      intro z hz e; rw [hs.2 z hz (by rw [e]; exact hv0), e, hcp]
    have opp : ∀ z, ¬ c z = c p → c z = (w == 1) := by
      intro z hz; rw [hw, ← hcp]; exact bool_ne hz
    obtain ⟨f1, f2, f3, f4, f5⟩ := force_spec v w s[tbl[(p*31+j)*4]!]! s[tbl[(p*31+j)*4+1]!]!
      s[tbl[(p*31+j)*4+2]!]! s[tbl[(p*31+j)*4+3]!]!
    unfold scan
    dsimp only
    split
    · exact ih q s hs
    · rename_i e; obtain ⟨eb, ec, ed⟩ := f1 e
      exact ih _ _ (hs.set (opp _ fun e => hl ⟨e, key _ lb eb, key _ lc ec, key _ ld ed⟩))
    · rename_i e; obtain ⟨ea, ec, ed⟩ := f2 e
      exact ih _ _ (hs.set (opp _ fun e => hl ⟨key _ la ea, e, key _ lc ec, key _ ld ed⟩))
    · rename_i e; obtain ⟨ea, eb, ed⟩ := f3 e
      exact ih _ _ (hs.set (opp _ fun e => hl ⟨key _ la ea, key _ lb eb, e, key _ ld ed⟩))
    · rename_i e; obtain ⟨ea, eb, ec⟩ := f4 e
      exact ih _ _ (hs.set (opp _ fun e => hl ⟨key _ la ea, key _ lb eb, key _ lc ec, e⟩))
    · rename_i e; obtain ⟨ea, eb, ec, ed⟩ := f5 e
      exact absurd ⟨key _ la ea, key _ lb eb, key _ lc ec, key _ ld ed⟩ hl
    · exact ih q s hs

/-- unit propagation from a queue of freshly coloured points -/
def prop : Nat → List Nat → Array Nat → Option (Array Nat)
  | 0, _, s => some s
  | _+1, [], s => some s
  | n+1, p::q, s =>
    if p < 125 then
      let v := s[p]!
      if v = 1 then
        match scan p 1 2 31 q s with
        | none => none
        | some (q', s') => prop n q' s'
      else if v = 2 then
        match scan p 2 1 31 q s with
        | none => none
        | some (q', s') => prop n q' s'
      else prop n q s
    else prop n q s

theorem prop_sound {c} (h : Proper 3 c) : ∀ n q s, Ag c s → ∃ s', prop n q s = some s' ∧ Ag c s' := by
  intro n
  induction n with
  | zero => intro q s hs; exact ⟨s, rfl, hs⟩
  | succ n ih =>
    intro q s hs
    match q with
    | [] => exact ⟨s, rfl, hs⟩
    | p::q =>
      unfold prop
      split
      · rename_i hp
        dsimp only
        split
        · rename_i e
          obtain ⟨⟨q', s'⟩, e1, hs'⟩ := scan_sound h hp (v := 1) (w := 2) (by decide)
            (by rw [hs.2 p hp (by rw [e]; decide), e]) (by decide) 31 (by omega) q s hs
          rw [e1]; exact ih q' s' hs'
        · split
          · rename_i e
            obtain ⟨⟨q', s'⟩, e1, hs'⟩ := scan_sound h hp (v := 2) (w := 1) (by decide)
              (by rw [hs.2 p hp (by rw [e]; decide), e]) (by decide) 31 (by omega) q s hs
            rw [e1]; exact ih q' s' hs'
          · exact ih q s hs
      · exact ih q s hs

/-! ### Branching rule (untrusted) -/

/-- all 775 lines, five byte codes each -/
def lineBytes : ByteArray :=
  ByteArray.mk (((List.range 125).flatMap fun p => (List.range 31).flatMap fun j =>
    let l := (List.range 5).map fun i => add 3 p dirs3[j]! i
    if l.all (fun q => decide (p ≤ q)) then l.map (fun q => UInt8.ofNat q) else []).toArray)

/-- colour codes `0,1,8` for undecided, red, blue -/
def codes (s : Array Nat) : ByteArray :=
  s.foldl (fun b x => b.push (if x = 0 then 0 else if x = 1 then 1 else 8)) (ByteArray.emptyWithCapacity 125)

@[inline] def bump (b : ByteArray) (i : UInt8) (v : UInt8) : ByteArray :=
  let i := i.toNat
  b.set! i (b.get! i + v)

/-- accumulate, for every point, weights of the red-only and of the blue-only lines through it -/
def weigh (s : ByteArray) : Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, r, b => (r, b)
  | n+1, k, r, b =>
    let p0 := lineBytes.get! k
    let p1 := lineBytes.get! (k+1)
    let p2 := lineBytes.get! (k+2)
    let p3 := lineBytes.get! (k+3)
    let p4 := lineBytes.get! (k+4)
    let t := s.get! p0.toNat + s.get! p1.toNat + s.get! p2.toNat + s.get! p3.toNat + s.get! p4.toNat
    if t == 2 then
      weigh s n (k+5) (bump (bump (bump (bump (bump r p0 2) p1 2) p2 2) p3 2) p4 2) b
    else if t == 3 then
      weigh s n (k+5) (bump (bump (bump (bump (bump r p0 8) p1 8) p2 8) p3 8) p4 8) b
    else if t == 16 then
      weigh s n (k+5) r (bump (bump (bump (bump (bump b p0 2) p1 2) p2 2) p3 2) p4 2)
    else if t == 24 then
      weigh s n (k+5) r (bump (bump (bump (bump (bump b p0 8) p1 8) p2 8) p3 8) p4 8)
    else weigh s n (k+5) r b

def pickAux (s r b : ByteArray) : Nat → Nat → UInt32 → Nat
  | 0, best, _ => best
  | n+1, best, bw =>
    let p := 124 - n
    if s.get! p == 0 then
      let w := ((r.get! p).toUInt32 + 1) * ((b.get! p).toUInt32 + 1)
      if bw < w then pickAux s r b n p w else pickAux s r b n best bw
    else pickAux s r b n best bw

def zeros125 : ByteArray := ByteArray.mk (Array.replicate 125 0)

/-- a most constrained undecided point, or `125` if all points are decided -/
def pick (s : Array Nat) : Nat :=
  let c := codes s
  let (r, b) := weigh c 775 0 zeros125 zeros125
  pickAux c r b 125 125 0

/-! ### Critical lines -/

/-- the line through `p` in direction `d` is critical for `p`: its other four points have the other colour -/
def CritC (c : Nat → Bool) (p d : Nat) : Prop := ∀ t, 1 ≤ t → t < 5 → c (add 3 p d t) ≠ c p

/-- the lines through `p` in directions `d` and `e` have no point other than `p` in common -/
def ApartC (p d e : Nat) : Prop := ∀ s t, 1 ≤ s → s < 5 → 1 ≤ t → t < 5 → add 3 p d s ≠ add 3 p e t

def Dir (d : Nat) : Prop := d < 125 ∧ d ≠ 0

/-- `p` lies on three critical lines that meet only in `p` -/
def Good (c : Nat → Bool) (p : Nat) : Prop :=
  ∃ d1 d2 d3, Dir d1 ∧ Dir d2 ∧ Dir d3 ∧ CritC c p d1 ∧ CritC c p d2 ∧ CritC c p d3 ∧
    ApartC p d1 d2 ∧ ApartC p d1 d3 ∧ ApartC p d2 d3

/-- all points but at most one are good -/
def OneBad (c : Nat → Bool) : Prop := ∀ u v, u < 125 → v < 125 → ¬ Good c u → ¬ Good c v → u = v

/-- what the searches establish about a proper colouring of AG(3,5) -/
def Res3 (c : Nat → Bool) : Prop := (cnt 125 c = 62 ∨ cnt 125 c = 63) ∧ OneBad c

def dirsOK : Bool := allB 31 fun j => decide (dirs3[j]! < 125) && decide (dirs3[j]! ≠ 0)

theorem dirsOK_ok : dirsOK = true := by native_decide

theorem dir_of {j} (hj : j < 31) : Dir dirs3[j]! := by
  have := allB_spec dirsOK_ok j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- distinct lines through a point meet only in that point -/
def apartOK : Bool :=
  allB 125 fun p => allB 31 fun j => allB 31 fun k => decide (j = k) ||
    allB 4 fun s => allB 4 fun t => decide (add 3 p dirs3[j]! (s+1) ≠ add 3 p dirs3[k]! (t+1))

theorem apartOK_ok : apartOK = true := by native_decide

theorem apart_of {p j k} (hp : p < 125) (hj : j < 31) (hk : k < 31) (hjk : j ≠ k) :
    ApartC p dirs3[j]! dirs3[k]! := by
  intro s t s1 s5 t1 t5
  have h := allB_spec (allB_spec (allB_spec apartOK_ok p hp) j hj) k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq, hjk, false_or] at h
  have h2 := allB_spec (allB_spec h (s-1) (by omega)) (t-1) (by omega)
  simp only [decide_eq_true_eq] at h2
  rwa [show s - 1 + 1 = s by omega, show t - 1 + 1 = t by omega] at h2

/-- in the decided state `s`, the line through `p` in direction number `j` is critical -/
def critJ (s : Array Nat) (p j : Nat) : Bool :=
  allB 4 fun t => (s[add 3 p dirs3[j]! (t+1)]! == 1) != (s[p]! == 1)

/-- three critical lines through `p` -/
def crit3 (s : Array Nat) (p : Nat) : Bool :=
  anyB 31 fun j1 => critJ s p j1 && anyB j1 fun j2 => critJ s p j2 && anyB j2 fun j3 => critJ s p j3

theorem critJ_sound {c s p j} (hs : Ag c s) (hd : ∀ q, q < 125 → s[q]! ≠ 0) (hp : p < 125)
    (h : critJ s p j = true) : CritC c p dirs3[j]! := by
  intro t t1 t5
  have h1 := allB_spec h (t-1) (by omega)
  simp only [show t - 1 + 1 = t by omega, bne_iff_ne, ne_eq] at h1
  have hq : add 3 p dirs3[j]! t < 125 := add_lt 3 p dirs3[j]! t
  rw [hs.2 _ hq (hd _ hq), hs.2 p hp (hd p hp)]
  exact h1

theorem crit3_sound {c s p} (hs : Ag c s) (hd : ∀ q, q < 125 → s[q]! ≠ 0) (hp : p < 125)
    (h : crit3 s p = true) : Good c p := by
  obtain ⟨j1, h1, e1⟩ := anyB_spec h
  simp only [Bool.and_eq_true] at e1
  obtain ⟨j2, h2, e2⟩ := anyB_spec e1.2
  simp only [Bool.and_eq_true] at e2
  obtain ⟨j3, h3, e3⟩ := anyB_spec e2.2
  exact ⟨_, _, _, dir_of h1, dir_of (by omega), dir_of (by omega),
    critJ_sound hs hd hp e1.1, critJ_sound hs hd hp e2.1, critJ_sound hs hd hp e3,
    apart_of hp h1 (by omega) (by omega), apart_of hp h1 (by omega) (by omega),
    apart_of hp (by omega) (by omega) (by omega)⟩

/-! ### Search -/

/-- all points decided, 62 or 63 of them red, and all points but at most one with three critical lines -/
def leaf (s : Array Nat) : Bool :=
  allB 125 (fun p => decide (s[p]! ≠ 0)) &&
  (let r := sm 125 (fun p => ind (s[p]! == 1)); r == 62 || r == 63) &&
  allB 125 (fun u => crit3 s u || allB 125 (fun v => decide (v = u) || crit3 s v))

/-- a contradictory child is fine; otherwise recurse -/
def child (r : Option (Array Nat)) (f : Array Nat → Bool) : Bool :=
  match r with
  | none => true
  | some t => f t

/-- `true` only if every proper colouring agreeing with `s` has 62 or 63 red points, and all its points but at
most one lie on three critical lines -/
def search : Nat → Array Nat → Bool
  | 0, _ => false
  | n+1, s =>
    let p := pick s
    if p < 125 then
      child (prop 1000 [p] (s.set! p 1)) (search n) && child (prop 1000 [p] (s.set! p 2)) (search n)
    else leaf s

theorem search_sound {c} (h : Proper 3 c) : ∀ n s, search n s = true → Ag c s → Res3 c := by
  intro n
  induction n with
  | zero => intro s hs; cases hs
  | succ n ih =>
    intro s hr hs
    unfold search at hr
    dsimp only at hr
    split at hr
    · rw [Bool.and_eq_true] at hr
      obtain ⟨h1, h2⟩ := hr
      cases e : c (pick s) with
      | true =>
        obtain ⟨t, e1, ht⟩ := prop_sound h 1000 [pick s] _ (hs.set (q := pick s) (v := 1) (by rw [e]; rfl))
        rw [e1] at h1; exact ih t h1 ht
      | false =>
        obtain ⟨t, e1, ht⟩ := prop_sound h 1000 [pick s] _ (hs.set (q := pick s) (v := 2) (by rw [e]; rfl))
        rw [e1] at h2; exact ih t h2 ht
    · simp only [leaf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨ha, hb⟩, hg⟩ := hr
      have hd : ∀ p, p < 125 → s[p]! ≠ 0 := fun p hp => by simpa using allB_spec ha p hp
      have : cnt 125 c = sm 125 (fun p => ind (s[p]! == 1)) := by
        apply sm_congr; intro p hp
        rw [hs.2 p hp (hd p hp)]
      refine ⟨by rw [this]; exact hb, ?_⟩
      intro u v hu hv gu gv
      have h1 := allB_spec hg u hu
      simp only [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact absurd (crit3_sound hs hd hu h1) gu
      · have h2 := allB_spec h1 v hv
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with h2 | h2
        · exact h2.symm
        · exact absurd (crit3_sound hs hd hv h2) gv

/-- start state: the plane `z = 0` coloured by the bits of `m` -/
def start (m : Nat) : Array Nat :=
  ((List.range 125).map fun p => if p < 25 then (if m.testBit p then 1 else 2) else 0).toArray

/-- the whole computation for one plane colouring -/
def caseOK (m : Nat) : Bool :=
  match prop 1000 (List.range 25) (start m) with
  | none => true
  | some s => search 200 s

theorem start_ag {c m} (hm : ∀ p, p < 25 → c p = m.testBit p) : Ag c (start m) := by
  refine ⟨by simp [start], ?_⟩
  intro p hp h0
  have e : (start m)[p]! = if p < 25 then (if m.testBit p then 1 else 2) else 0 := by
    simp [start, hp]
  rw [e] at h0 ⊢
  by_cases h25 : p < 25
  · rw [hm p h25]; cases m.testBit p <;> simp [h25]
  · simp [h25] at h0

theorem case_sound {c m} (h : Proper 3 c) (hm : ∀ p, p < 25 → c p = m.testBit p)
    (hc : caseOK m = true) : Res3 c := by
  obtain ⟨s, e, hs⟩ := prop_sound h 1000 (List.range 25) _ (start_ag hm)
  unfold caseOK at hc; rw [e] at hc
  exact search_sound h 200 s hc hs

end AG5
