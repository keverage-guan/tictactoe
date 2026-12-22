import Std.Tactic.BVDecide
import TicTacToe.Lifting

/-!
# Cells of `Q^m`, `m ≤ 8`, as 16-bit words

Coordinate `i` is stored in bits `2i, 2i+1`. The line through two cells `a ≠ b` (if any) is
`{a, a ⊕ M, a ⊕ 2M, a ⊕ 3M}`, where `M` has a `1` in each active coordinate.
-/

namespace TicTacToe

/-- `M` if `a ≠ b` lie on a common line, and `0` otherwise. -/
@[inline] def mask (a b : UInt16) : UInt16 :=
  let d := a ^^^ b
  let m := (d ||| d >>> 1) &&& 0x5555
  let h := (a ^^^ a >>> 1) &&& m
  if (d == m || d == m <<< 1 || d == (m ||| m <<< 1)) && (h == 0 || h == m) then m else 0

@[inline] def p1 (a M : UInt16) : UInt16 := a ^^^ M
@[inline] def p2 (a M : UInt16) : UInt16 := a ^^^ (M <<< 1)
@[inline] def p3 (a M : UInt16) : UInt16 := a ^^^ (M ||| M <<< 1)

/-- Coordinate `i`. -/
def dig (c i : UInt16) : UInt16 := (c >>> (2 * i)) &&& 3

def maxCode : Nat → UInt16
  | 0 => 0 | 1 => 0x3 | 2 => 0xf | 3 => 0x3f | 4 => 0xff
  | 5 => 0x3ff | 6 => 0xfff | 7 => 0x3fff | _ => 0xffff

@[inline] def valid (m : Nat) (c : UInt16) : Bool := c ≤ maxCode m

def U (t : Fin 4) : UInt16 := match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
def F (x : UInt16) : Fin 4 := if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else 3

theorem F_U (t : Fin 4) : F (U t) = t := by revert t; decide
theorem U_lt (t : Fin 4) : U t < 4 := by revert t; decide
theorem U_rev (t : Fin 4) : U (Fin.rev t) = 3 ^^^ U t := by revert t; decide
theorem U_inj {s t : Fin 4} (h : U s = U t) : s = t := by rw [← F_U s, h, F_U]
theorem U_F {x : UInt16} (h : x < 4) : U (F x) = x := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by bv_decide
  rcases this with rfl | rfl | rfl | rfl <;> decide
theorem dig_lt (c i : UInt16) : dig c i < 4 := by unfold dig; bv_decide

/-- The cell of `Q^m` with code `c`. -/
def dec (m : Nat) (c : UInt16) : Cell (Fin m) := fun i => F (dig c (UInt16.ofNat i.1))

theorem U_dec (m c) (i : Fin m) : U (dec m c i) = dig c (UInt16.ofNat i.1) := U_F (dig_lt _ _)

theorem dec_eq_iff {m c} {f : Cell (Fin m)} :
    dec m c = f ↔ ∀ i : Fin m, dig c (UInt16.ofNat i.1) = U (f i) := by
  constructor
  · rintro rfl i; exact (U_dec m c i).symm
  · intro h; funext i; exact U_inj ((U_dec m c i).trans (h i))

theorem ext8 {a b : UInt16} (h0 : dig a 0 = dig b 0) (h1 : dig a 1 = dig b 1)
    (h2 : dig a 2 = dig b 2) (h3 : dig a 3 = dig b 3) (h4 : dig a 4 = dig b 4)
    (h5 : dig a 5 = dig b 5) (h6 : dig a 6 = dig b 6) (h7 : dig a 7 = dig b 7) : a = b := by
  unfold dig at *; bv_decide

theorem ext_dig {a b : UInt16} (h : ∀ i : Nat, i < 8 → dig a (.ofNat i) = dig b (.ofNat i)) :
    a = b :=
  ext8 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
    (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide))

theorem valid_dig {m : Nat} (hm : m ≤ 8) {c : UInt16} (h : valid m c = true) {i : Nat}
    (hi : m ≤ i) (hi8 : i < 8) : dig c (.ofNat i) = 0 := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | (exfalso; omega)
    | (simp only [valid, maxCode, decide_eq_true_eq] at h
       simp only [dig, UInt16.reduceOfNat]
       bv_decide)

theorem valid_of_dig {m : Nat} (hm : m ≤ 8) {c : UInt16}
    (h : ∀ i, m ≤ i → i < 8 → dig c (.ofNat i) = 0) : valid m c = true := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  have e : ∀ i, m ≤ i → i < 8 → dig c (.ofNat i) = 0 := h
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [valid, maxCode, decide_eq_true_eq]
    try have h0 := e 0 (by decide) (by decide)
    try have h1 := e 1 (by decide) (by decide)
    try have h2 := e 2 (by decide) (by decide)
    try have h3 := e 3 (by decide) (by decide)
    try have h4 := e 4 (by decide) (by decide)
    try have h5 := e 5 (by decide) (by decide)
    try have h6 := e 6 (by decide) (by decide)
    try have h7 := e 7 (by decide) (by decide)
    clear e h hm
    try simp only [dig, UInt16.reduceOfNat] at *
    bv_decide

theorem dec_inj {m : Nat} (hm : m ≤ 8) {a b : UInt16} (ha : valid m a = true)
    (hb : valid m b = true) (h : dec m a = dec m b) : a = b := by
  refine ext_dig fun i hi => ?_
  by_cases him : i < m
  · rw [← U_dec m a ⟨i, him⟩, h, U_dec]
  · rw [valid_dig hm ha (by omega) hi, valid_dig hm hb (by omega) hi]

/-- Digits, first coordinate first. -/
def pack : List UInt16 → UInt16
  | [] => 0
  | d :: ds => d ||| (pack ds <<< 2)

theorem dig_pack : ∀ (l : List UInt16), (∀ d ∈ l, d < 4) → l.length ≤ 8 → ∀ i, i < 8 →
    dig (pack l) (.ofNat i) = l.getD i 0
  | [], _, _, i, _ => by simp [pack, dig]
  | d :: ds, hd, hl, i, hi => by
    have h1 : d < 4 := hd d (by simp)
    have ih := dig_pack ds (fun x hx => hd x (by simp [hx])) (by simp at hl; omega)
    cases i with
    | zero =>
      simp only [pack, dig, List.getD_cons_zero, UInt16.reduceOfNat]
      generalize pack ds = p at *
      bv_decide
    | succ i =>
      rw [List.getD_cons_succ, ← ih i (by omega)]
      simp only [pack]
      generalize pack ds = p at *
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [dig, UInt16.reduceOfNat, Nat.reduceAdd] <;> bv_decide

theorem valid_pack (l : List UInt16) (hd : ∀ d ∈ l, d < 4) (hl : l.length ≤ 8) :
    valid l.length (pack l) = true :=
  valid_of_dig hl fun i hi hi8 => by rw [dig_pack l hd hl i hi8]; simp [List.getD, hi]

theorem dec_surj {m : Nat} (hm : m ≤ 8) (f : Cell (Fin m)) : ∃ c, valid m c = true ∧ dec m c = f := by
  let l := List.ofFn fun i => U (f i)
  have hl : l.length = m := by simp [l]
  have hd : ∀ d ∈ l, d < 4 := by
    intro d hd
    obtain ⟨i, rfl⟩ := (List.mem_ofFn).1 hd
    exact U_lt _
  refine ⟨pack l, by simpa only [hl] using valid_pack l hd (by omega), dec_eq_iff.2 fun i => ?_⟩
  rw [dig_pack l hd (by omega) _ (by omega)]
  simp [l, List.getD]

/-- The points on the line through `a` and `b` have valid codes. -/
theorem dig_pts (a b i : UInt16) (h1 : dig a i = 0) (h2 : dig b i = 0) (hi : i < 8) :
    dig (p1 a (mask a b)) i = 0 ∧ dig (p2 a (mask a b)) i = 0 ∧ dig (p3 a (mask a b)) i = 0 := by
  unfold dig p1 p2 p3 mask at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem ofNat_lt8 {i : Nat} (hi : i < 8) : UInt16.ofNat i < 8 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem valid_pts {m : Nat} (hm : m ≤ 8) {a b : UInt16} (ha : valid m a = true)
    (hb : valid m b = true) : valid m (p1 a (mask a b)) = true ∧ valid m (p2 a (mask a b)) = true ∧
      valid m (p3 a (mask a b)) = true := by
  have h := fun i (h1 : m ≤ i) (h2 : i < 8) =>
    dig_pts a b _ (valid_dig hm ha h1 h2) (valid_dig hm hb h1 h2) (ofNat_lt8 h2)
  exact ⟨valid_of_dig hm fun i h1 h2 => (h i h1 h2).1,
    valid_of_dig hm fun i h1 h2 => (h i h1 h2).2.1,
    valid_of_dig hm fun i h1 h2 => (h i h1 h2).2.2⟩

theorem pts_ne (a M : UInt16) (hM : M &&& 0x5555 = M) (h : M ≠ 0) :
    p1 a M ≠ p2 a M ∧ p1 a M ≠ p3 a M ∧ p2 a M ≠ p3 a M := by
  unfold p1 p2 p3; refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem mask_low (a b : UInt16) : mask a b &&& 0x5555 = mask a b := by
  unfold mask; bv_decide

/-! ### From masks to lines -/

theorem mask_digit (a b i j u : UInt16) (hu : u < 4) (hi : i < 8) (hj : j < 8)
    (hj' : dig (mask a b) j ≠ 0) :
    (dig (mask a b) i = 0 → dig (a ^^^ mask a b) i = dig a i ∧
      dig (a ^^^ (mask a b <<< 1)) i = dig a i ∧
      dig (a ^^^ (mask a b ||| mask a b <<< 1)) i = dig a i) ∧
    (dig (mask a b) i ≠ 0 → (dig a i = dig a j ∨ dig a i = 3 ^^^ dig a j) ∧
      dig (a ^^^ mask a b) i = dig a i ^^^ 1 ∧
      dig (a ^^^ (mask a b <<< 1)) i = dig a i ^^^ 2 ∧
      dig (a ^^^ (mask a b ||| mask a b <<< 1)) i = dig a i ^^^ 3) := by
  unfold dig mask at *
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_⟩⟩ <;> bv_decide

theorem exists_dig {M : UInt16} (h : M ≠ 0) : ∃ i : Nat, i < 8 ∧ dig M (.ofNat i) ≠ 0 := by
  apply Classical.byContradiction
  intro H
  have H' : ∀ i : Nat, i < 8 → dig M (.ofNat i) = dig 0 (.ofNat i) := fun i hi => by
    have : dig 0 (.ofNat i) = 0 := by simp [dig]
    rw [this]
    exact Classical.byContradiction fun h' => H ⟨i, hi, h'⟩
  exact h (ext_dig H')

theorem four_cases {x s : UInt16} (hx : x < 4) (hs : s < 4) :
    x = s ∨ x = s ^^^ 1 ∨ x = s ^^^ 2 ∨ x = s ^^^ 3 := by bv_decide

/-- If `mask a b ≠ 0`, the four points form a line. -/
theorem mask_line {m : Nat} (hm : m ≤ 8) {a b : UInt16} (ha : valid m a = true)
    (hb : valid m b = true) (hM : mask a b ≠ 0) :
    ∃ L : Fin 4 → Cell (Fin m), IsLine L ∧ ∀ u, L u = dec m a ∨ L u = dec m (p1 a (mask a b)) ∨
      L u = dec m (p2 a (mask a b)) ∨ L u = dec m (p3 a (mask a b)) := by
  obtain ⟨j, hj8, hj⟩ := exists_dig hM
  have hjm : j < m := Classical.byContradiction fun h => hj <| by
    have h1 := valid_dig hm ha (Nat.le_of_not_lt h) hj8
    have h2 := valid_dig hm hb (Nat.le_of_not_lt h) hj8
    generalize UInt16.ofNat j = j' at *
    unfold dig mask at *
    bv_decide
  have key := fun (i : Fin m) (u : UInt16) (hu : u < 4) =>
    mask_digit a b (.ofNat i.1) (.ofNat j) u hu (ofNat_lt8 (by omega)) (ofNat_lt8 hj8) hj
  let L : Fin 4 → Cell (Fin m) := fun u i =>
    if dig (mask a b) (.ofNat i.1) = 0 then dec m a i
    else if dig a (.ofNat i.1) = dig a (.ofNat j) then u else Fin.rev u
  refine ⟨L, ⟨fun i => ?_, ⟨⟨j, hjm⟩, .inl fun t => ?_⟩⟩, fun u => ?_⟩
  · by_cases h1 : dig (mask a b) (.ofNat i.1) = 0
    · exact .inr (.inr ⟨dec m a i, fun t => by simp [L, h1]⟩)
    · by_cases h2 : dig a (.ofNat i.1) = dig a (.ofNat j)
      · exact .inl fun t => by simp [L, h1, h2]
      · exact .inr (.inl fun t => by simp [L, h1, h2])
  · simp [L, hj]
  · -- which point: compare `u` with the value of `a` at `j`
    have digL : ∀ (c : UInt16), (∀ i : Fin m, dig c (.ofNat i.1) = U (L u i)) → L u = dec m c :=
      fun c h => (dec_eq_iff.2 h).symm
    have UL : ∀ i : Fin m, U (L u i) = if dig (mask a b) (.ofNat i.1) = 0 then dig a (.ofNat i.1)
        else if dig a (.ofNat i.1) = dig a (.ofNat j) then U u else 3 ^^^ U u := by
      intro i
      simp only [L]
      split
      · exact U_dec m a i
      · split
        · rfl
        · exact U_rev u
    have n3 : ∀ x : UInt16, ¬ 3 ^^^ x = x := by intro x; bv_decide
    have x1 : ∀ x : UInt16, 3 ^^^ (x ^^^ 1) = (3 ^^^ x) ^^^ 1 := by intro x; bv_decide
    have x2 : ∀ x : UInt16, 3 ^^^ (x ^^^ 2) = (3 ^^^ x) ^^^ 2 := by intro x; bv_decide
    have x3 : ∀ x : UInt16, 3 ^^^ (x ^^^ 3) = (3 ^^^ x) ^^^ 3 := by intro x; bv_decide
    rcases four_cases (U_lt u) (dig_lt a (.ofNat j)) with hu | hu | hu | hu
    · refine .inl (digL _ fun i => ?_)
      rw [UL, hu]
      have k := key i 0 (by decide)
      split
      · rfl
      · rename_i h
        rcases (k.2 h).1 with e | e
        · simp [e]
        · rw [if_neg (by rw [e]; exact n3 _), e]
    · refine .inr (.inl (digL _ fun i => ?_))
      rw [UL, hu]; unfold p1
      have k := key i 0 (by decide)
      split
      · rename_i h; exact (k.1 h).1
      · rename_i h
        rw [(k.2 h).2.1]
        rcases (k.2 h).1 with e | e
        · simp [e]
        · rw [if_neg (by rw [e]; exact n3 _), e, x1]
    · refine .inr (.inr (.inl (digL _ fun i => ?_)))
      rw [UL, hu]; unfold p2
      have k := key i 0 (by decide)
      split
      · rename_i h; exact (k.1 h).2.1
      · rename_i h
        rw [(k.2 h).2.2.1]
        rcases (k.2 h).1 with e | e
        · simp [e]
        · rw [if_neg (by rw [e]; exact n3 _), e, x2]
    · refine .inr (.inr (.inr (digL _ fun i => ?_)))
      rw [UL, hu]; unfold p3
      have k := key i 0 (by decide)
      split
      · rename_i h; exact (k.1 h).2.2
      · rename_i h
        rw [(k.2 h).2.2.2]
        rcases (k.2 h).1 with e | e
        · simp [e]
        · rw [if_neg (by rw [e]; exact n3 _), e, x3]

/-! ### From lines to masks -/

/-- `(x, y)` are the values at times `s, t` of an admissible coordinate. -/
def Co (s t x y : UInt16) : Prop := (x = s ∧ y = t) ∨ (x = 3 ^^^ s ∧ y = 3 ^^^ t) ∨ x = y

theorem mask_ne (a b s t j : UInt16) (hs : s < 4) (ht : t < 4) (hst : s ≠ t) (hj : j < 8)
    (h0 : Co s t (dig a 0) (dig b 0)) (h1 : Co s t (dig a 1) (dig b 1))
    (h2 : Co s t (dig a 2) (dig b 2)) (h3 : Co s t (dig a 3) (dig b 3))
    (h4 : Co s t (dig a 4) (dig b 4)) (h5 : Co s t (dig a 5) (dig b 5))
    (h6 : Co s t (dig a 6) (dig b 6)) (h7 : Co s t (dig a 7) (dig b 7))
    (hne : dig a j ≠ dig b j) :
    mask a b ≠ 0 ∧ mask a b = ((a ^^^ b) ||| (a ^^^ b) >>> 1) &&& 0x5555 := by
  unfold Co dig mask at *
  constructor <;> bv_decide

theorem mask_pt (a b s t u x i : UInt16) (hs : s < 4) (ht : t < 4) (hu : u < 4) (hst : s ≠ t)
    (hi : i < 8)
    (hM : mask a b = ((a ^^^ b) ||| (a ^^^ b) >>> 1) &&& 0x5555)
    (h : (dig a i = s ∧ dig b i = t ∧ x = u) ∨
      (dig a i = 3 ^^^ s ∧ dig b i = 3 ^^^ t ∧ x = 3 ^^^ u) ∨ (dig a i = x ∧ dig b i = x)) :
    (u = s ^^^ 1 → dig (p1 a (mask a b)) i = x) ∧ (u = s ^^^ 2 → dig (p2 a (mask a b)) i = x) ∧
    (u = s ^^^ 3 → dig (p3 a (mask a b)) i = x) := by
  rw [hM]; clear hM
  unfold dig p1 p2 p3 at *
  refine ⟨fun hu' => ?_, fun hu' => ?_, fun hu' => ?_⟩ <;> bv_decide

/-- If the codes `a`, `b` are on a line `L`, then `mask a b ≠ 0` and `L` is the set of the four
points. -/
theorem line_mask {m : Nat} (hm : m ≤ 8) {L : Fin 4 → Cell (Fin m)} (hL : IsLine L) {s t : Fin 4}
    (hst : s ≠ t) {a b : UInt16} (ha : valid m a = true) (hb : valid m b = true)
    (hs : L s = dec m a) (ht : L t = dec m b) :
    mask a b ≠ 0 ∧ (∃ u, L u = dec m (p1 a (mask a b))) ∧ (∃ u, L u = dec m (p2 a (mask a b))) ∧
      (∃ u, L u = dec m (p3 a (mask a b))) ∧
      ∀ u, L u = dec m a ∨ L u = dec m (p1 a (mask a b)) ∨ L u = dec m (p2 a (mask a b)) ∨
        L u = dec m (p3 a (mask a b)) := by
  have mode : ∀ (i : Fin m) (u : Fin 4),
      (dig a (.ofNat i.1) = U s ∧ dig b (.ofNat i.1) = U t ∧ U (L u i) = U u) ∨
      (dig a (.ofNat i.1) = 3 ^^^ U s ∧ dig b (.ofNat i.1) = 3 ^^^ U t ∧ U (L u i) = 3 ^^^ U u) ∨
      (dig a (.ofNat i.1) = U (L u i) ∧ dig b (.ofNat i.1) = U (L u i)) := by
    intro i u
    rw [← U_dec m a i, ← U_dec m b i, ← hs, ← ht]
    rcases hL.1 i with h | h | ⟨c, h⟩
    · left; simp [h]
    · right; left; simp [h, U_rev]
    · right; right; simp [h]
  have co : ∀ i : Nat, i < 8 → Co (U s) (U t) (dig a (.ofNat i)) (dig b (.ofNat i)) := by
    intro i hi
    by_cases him : i < m
    · rcases mode ⟨i, him⟩ 0 with h | h | h
      · exact .inl ⟨h.1, h.2.1⟩
      · exact .inr (.inl ⟨h.1, h.2.1⟩)
      · exact .inr (.inr (h.1.trans h.2.symm))
    · exact .inr (.inr (by
        rw [valid_dig hm ha (by omega) hi, valid_dig hm hb (by omega) hi]))
  obtain ⟨j, hj⟩ := hL.2
  have hjne : dig a (.ofNat j.1) ≠ dig b (.ofNat j.1) := by
    rw [← U_dec m a j, ← U_dec m b j, ← hs, ← ht]
    intro h
    have h := U_inj h
    rcases hj with hj | hj
    · exact hst (by simpa [hj] using h)
    · exact hst (by simpa [hj, Fin.rev_inj] using h)
  have hUst : U s ≠ U t := fun h => hst (U_inj h)
  obtain ⟨h0, hM⟩ := mask_ne a b (U s) (U t) _ (U_lt s) (U_lt t) hUst (ofNat_lt8 (by omega))
    (co 0 (by decide)) (co 1 (by decide)) (co 2 (by decide)) (co 3 (by decide))
    (co 4 (by decide)) (co 5 (by decide)) (co 6 (by decide)) (co 7 (by decide)) hjne
  have pt := fun (u : Fin 4) (i : Fin m) =>
    mask_pt a b (U s) (U t) (U u) (U (L u i)) (.ofNat i.1) (U_lt s) (U_lt t) (U_lt u) hUst
      (ofNat_lt8 (by omega)) hM (mode i u)
  have c1 : ∀ u, U u = U s ^^^ 1 → L u = dec m (p1 a (mask a b)) := fun u hu =>
    (dec_eq_iff.2 fun i => (pt u i).1 hu).symm
  have c2 : ∀ u, U u = U s ^^^ 2 → L u = dec m (p2 a (mask a b)) := fun u hu =>
    (dec_eq_iff.2 fun i => (pt u i).2.1 hu).symm
  have c3 : ∀ u, U u = U s ^^^ 3 → L u = dec m (p3 a (mask a b)) := fun u hu =>
    (dec_eq_iff.2 fun i => (pt u i).2.2 hu).symm
  have ex : ∀ k : UInt16, k < 4 → ∃ u, U u = U s ^^^ k := fun k hk =>
    ⟨F (U s ^^^ k), U_F (by have := U_lt s; generalize U s = x at *; bv_decide)⟩
  refine ⟨h0, ?_, ?_, ?_, fun u => ?_⟩
  · obtain ⟨u, hu⟩ := ex 1 (by decide); exact ⟨u, c1 u hu⟩
  · obtain ⟨u, hu⟩ := ex 2 (by decide); exact ⟨u, c2 u hu⟩
  · obtain ⟨u, hu⟩ := ex 3 (by decide); exact ⟨u, c3 u hu⟩
  · rcases four_cases (U_lt u) (U_lt s) with hu | hu | hu | hu
    · exact .inl (U_inj hu ▸ hs)
    · exact .inr (.inl (c1 u hu))
    · exact .inr (.inr (.inl (c2 u hu)))
    · exact .inr (.inr (.inr (c3 u hu)))

end TicTacToe
