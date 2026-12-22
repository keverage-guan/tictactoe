import AG5.Reduce
/-!
# AG(4,5) has no proper 2-colouring

Each of the 780 hyperplanes of AG(4,5) would carry 62 or 63 red points. With `R` red points in all,
`Σ_H h = 156 R` and `Σ_H h² = 31 R² + 125 R`, so `Σ_H (h-62)(h-63) = 31 R² - 19375 R + 3046680 > 0`: contradiction.
-/
namespace AG5

theorem hypOK_ok : hypOK () = true := by native_decide
theorem hypM1_ok : hypM1 () = true := by native_decide
theorem hypM2_ok : hypM2 () = true := by native_decide

theorem arith4 (R : Nat) (h : 31 * (R * R) + 125 * R + 780 * 3906 = 125 * (156 * R)) : False := by
  -- 4·31·(31 R² - 19375 R + 3046680) = (62 R - 19375)² + 2397695
  have h1 : (31 : Int) * ((R : Int) * R) + 125 * R + 3046680 = 19500 * R := by
    have := congrArg (Int.ofNat) h
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at this
    omega
  have h2 : (0 : Int) ≤ (62 * R - 19375) * (62 * R - 19375) := by
    rcases Int.le_total 0 (62 * (R : Int) - 19375) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h3 : (62 * (R : Int) - 19375) * (62 * R - 19375) = 3844 * (R * R) - 2402500 * R + 375390625 := by
    simp only [Int.sub_mul, Int.mul_sub]
    have : (62 * (R:Int)) * (62 * R) = 3844 * (R * R) := by
      rw [Int.mul_assoc, Int.mul_left_comm (R:Int) 62 R, ← Int.mul_assoc]; rfl
    omega
  omega

/-- **AG(4,5) has no 2-colouring without a monochromatic line** (coded form). -/
theorem no_proper4 (H : AllCases) (c : Nat → Bool) : ¬ Proper 4 c := by
  intro h
  have hs : ∀ k, k < 780 → affOK 3 4 (phiF k) = true ∧ permOK 625 (phiF k) = true ∧
      ∀ p, p < 625 → incHF k (phiF k p) = if p < 125 then 1 else 0 := by
    intro k hk
    have h := allB_spec hypOK_ok k hk
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, fun p hp => by simpa using allB_spec h.2 p hp⟩
  have hb : ∀ k, k < 780 → sm 625 (fun q => incHF k q * ind (c q)) = cnt 125 (fun p => c (phiF k p)) := by
    intro k hk
    obtain ⟨_, h2, h3⟩ := hs k hk
    exact block_cnt h2 (by omega) h3
  have m1 := first_moment 780 625 156 incHF c (fun q hq => of_decide_eq_true (allB_spec hypM1_ok q hq))
  have m2 := second_moment 780 625 31 125 incHF c
    (fun q hq r hr => of_decide_eq_true (allB_spec (allB_spec hypM2_ok q hq) r hr))
  rw [sm_congr (fun k hk => hb k hk)] at m1
  rw [sm_congr (g := fun k => cnt 125 (fun p => c (phiF k p)) * cnt 125 (fun p => c (phiF k p)))
    (fun k hk => by rw [hb k hk])] at m2
  have key : sm 780 (fun k => cnt 125 (fun p => c (phiF k p)) * cnt 125 (fun p => c (phiF k p)) + 3906)
      = sm 780 (fun k => 125 * cnt 125 (fun p => c (phiF k p))) := by
    apply sm_congr; intro k hk
    rcases cnt3 H (affOK_proper (hs k hk).1 h) with e | e <;> rw [e]
  rw [sm_add, sm_const, sm_mul, m1, m2] at key
  exact arith4 _ key

/-! ### Uncoded statement -/

/-- points of the affine space AG(m,5) -/
abbrev Pt (m : Nat) := Fin m → Fin 5

theorem digit_add : ∀ m a d t i, i < m → add m a d t / 5^i % 5 = (a / 5^i % 5 + t * (d / 5^i % 5)) % 5 := by
  intro m
  induction m with
  | zero => intro a d t i hi; omega
  | succ m ih =>
    intro a d t i hi
    match i with
    | 0 => simp only [add, Nat.pow_zero, Nat.div_one]; omega
    | i+1 =>
      have e : ∀ x, x / 5^(i+1) = x / 5 / 5^i := by
        intro x; rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [e, e, e, ← ih (a/5) (d/5) t i (by omega)]
      have : add (m+1) a d t / 5 = add m (a/5) (d/5) t := by simp only [add]; omega
      rw [this]

/-- decode a number into a point -/
def dec (m p : Nat) : Pt m := fun i => ⟨p / 5^i.val % 5, Nat.mod_lt _ (by decide)⟩

theorem dec_add (m a d : Nat) (t : Fin 5) :
    dec m (add m a d t.val) = fun i => dec m a i + t * dec m d i := by
  funext i
  apply Fin.ext
  simp only [dec, Fin.val_add, Fin.val_mul]
  rw [digit_add m a d t.val i.val i.isLt]
  generalize t.val * (d / 5 ^ i.val % 5) = z
  omega

theorem dim4 (H : AllCases) (c : Pt 4 → Bool) :
    ∃ a d : Pt 4, (∃ i, d i ≠ 0) ∧ ∀ t : Fin 5, c (fun i => a i + t * d i) = c a := by
  apply Classical.byContradiction
  intro hn
  apply no_proper4 H (fun p => c (dec 4 p))
  intro a ha d hd hd0 hm
  apply hn
  refine ⟨dec 4 a, dec 4 d, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hz
    have hz : ∀ i : Fin 4, d / 5^i.val % 5 = 0 := by
      intro i
      apply Classical.byContradiction
      intro h; exact hz ⟨i, fun e => h (by simpa [dec] using congrArg Fin.val e)⟩
    have hd' : d < 625 := hd
    have z0 : d / 1 % 5 = 0 := hz ⟨0, by decide⟩
    have z1 : d / 5 % 5 = 0 := hz ⟨1, by decide⟩
    have z2 : d / 25 % 5 = 0 := hz ⟨2, by decide⟩
    have z3 : d / 125 % 5 = 0 := hz ⟨3, by decide⟩
    omega
  · intro t
    have := hm t.val t.isLt
    simp only [dec_add] at this
    exact this

/-- **Every 2-colouring of AG(m,5), m ≥ 4, has a monochromatic line.** -/
theorem dim_ge4 (H : AllCases) (m : Nat) (hm : 4 ≤ m) (c : Pt m → Bool) :
    ∃ a d : Pt m, (∃ i, d i ≠ 0) ∧ ∀ t : Fin 5, c (fun i => a i + t * d i) = c a := by
  let ext : Pt 4 → Pt m := fun x i => if h : i.val < 4 then x ⟨i.val, h⟩ else 0
  obtain ⟨a, d, ⟨i, hi⟩, h⟩ := dim4 H (fun x => c (ext x))
  refine ⟨ext a, ext d, ⟨⟨i.val, by omega⟩, by simpa [ext] using hi⟩, ?_⟩
  intro t
  have e : ext (fun i => a i + t * d i) = fun i => ext a i + t * ext d i := by
    funext i
    simp only [ext]
    split
    · rfl
    · exact (show ∀ t : Fin 5, (0 : Fin 5) = 0 + t * 0 by decide) t
  rw [← e]; exact h t

end AG5
