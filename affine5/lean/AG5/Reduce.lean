import AG5Core.Tables
/-!
# Reductions

* affine maps preserve `Proper`, permutations preserve the count, and both preserve critical lines;
* every proper colouring of AG(3,5) has a plane with at least 15 points of one colour;
* every proper plane colouring with at least 15 red points is affinely equivalent to one of 15 masks;
* hence (`res3`) every proper colouring of AG(3,5) has 62 or 63 red points, and all its points but at most one
  lie on three critical lines.
-/
namespace AG5

theorem affOK_proper {m1 m2 f c} (hf : affOK m1 m2 f = true) (h : Proper m2 c) : Proper m1 (fun p => c (f p)) := by
  intro a ha d hd hd0 hm
  have h1 := allB_spec hf a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := allB_spec h1.2 d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | ⟨⟨h3, h4⟩, h5⟩
  · exact hd0 h2
  · refine h (f a) h1.1 _ h3 h4 ?_
    intro t ht
    have h6 := allB_spec h5 t ht
    simp only [decide_eq_true_eq] at h6
    rw [← h6]; exact hm t ht

theorem perm_sm {n f} (hf : permOK n f = true) (x : Nat → Nat) : sm n (fun p => x (f p)) = sm n x := by
  have h := (List.isPerm_iff.mp hf).map x
  rw [sm_eq_list, sm_eq_list, ← h.sum_nat, List.map_map]; rfl

theorem perm_surj {n f} (hf : permOK n f = true) {u} (hu : u < n) : ∃ p, p < n ∧ f p = u := by
  have h : u ∈ (List.range n).map f := (List.isPerm_iff.mp hf).mem_iff.mpr (List.mem_range.mpr hu)
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h
  exact ⟨p, List.mem_range.mp hp, e⟩

theorem perm_inj {n f} (hf : permOK n f = true) {a b} (ha : a < n) (hb : b < n) (e : f a = f b) : a = b := by
  have hn : ((List.range n).map f).Nodup := (List.isPerm_iff.mp hf).nodup_iff.mpr List.nodup_range
  have hp : List.Pairwise (fun a b => f a ≠ f b) (List.range n) := List.pairwise_map.mp hn
  have key : ∀ n, List.Pairwise (fun a b => f a ≠ f b) (List.range n) → ∀ x y, x < y → y < n → f x ≠ f y := by
    intro n
    induction n with
    | zero => intro _ x y _ hy; omega
    | succ n ih =>
      intro hp x y hxy hy
      rw [List.range_succ, List.pairwise_append] at hp
      by_cases e : y = n
      · subst e; exact hp.2.2 x (List.mem_range.mpr hxy) y (List.mem_singleton_self _)
      · exact ih hp.1 x y hxy (by omega)
  apply Classical.byContradiction; intro hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key n hp a b h hb e
  · exact key n hp b a h ha e.symm

/-- `f` maps the line through `a` in direction `d` to a line through `f a` -/
theorem affOK_line {m1 m2 f} (hf : affOK m1 m2 f = true) {a d} (ha : a < 5^m1) (hd : d < 5^m1) (hd0 : d ≠ 0) :
    f a < 5^m2 ∧ ∃ e, e < 5^m2 ∧ e ≠ 0 ∧ ∀ t, t < 5 → f (add m1 a d t) = add m2 (f a) e t := by
  have h1 := allB_spec hf a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := allB_spec h1.2 d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | ⟨⟨h3, h4⟩, h5⟩
  · exact absurd h2 hd0
  · exact ⟨h1.1, _, h3, h4, fun t ht => by simpa using allB_spec h5 t ht⟩

/-! ### Critical lines under affine maps and exchange of colours -/

theorem good_map {f c p} (hA : affOK 3 3 f = true) (hP : permOK 125 f = true) (hp : p < 125)
    (h : Good (fun q => c (f q)) p) : Good c (f p) := by
  obtain ⟨d1, d2, d3, g1, g2, g3, c1, c2, c3, a12, a13, a23⟩ := h
  obtain ⟨_, e1, l1, n1, k1⟩ := affOK_line hA hp g1.1 g1.2
  obtain ⟨_, e2, l2, n2, k2⟩ := affOK_line hA hp g2.1 g2.2
  obtain ⟨_, e3, l3, n3, k3⟩ := affOK_line hA hp g3.1 g3.2
  have crit : ∀ {d e}, CritC (fun q => c (f q)) p d → (∀ t, t < 5 → f (add 3 p d t) = add 3 (f p) e t) →
      CritC c (f p) e := by
    intro d e hc hk t t1 t5
    rw [← hk t t5]; exact hc t t1 t5
  have apart : ∀ {d e d' e'}, ApartC p d d' → (∀ t, t < 5 → f (add 3 p d t) = add 3 (f p) e t) →
      (∀ t, t < 5 → f (add 3 p d' t) = add 3 (f p) e' t) → ApartC (f p) e e' := by
    intro d e d' e' ha hk hk' s t s1 s5 t1 t5 heq
    rw [← hk s s5, ← hk' t t5] at heq
    exact ha s t s1 s5 t1 t5 (perm_inj hP (add_lt 3 p d s) (add_lt 3 p d' t) heq)
  exact ⟨e1, e2, e3, ⟨l1, n1⟩, ⟨l2, n2⟩, ⟨l3, n3⟩, crit c1 k1, crit c2 k2, crit c3 k3,
    apart a12 k1 k2, apart a13 k1 k3, apart a23 k2 k3⟩

theorem onebad_map {f c} (hA : affOK 3 3 f = true) (hP : permOK 125 f = true)
    (h : OneBad (fun q => c (f q))) : OneBad c := by
  intro u v hu hv gu gv
  obtain ⟨p, hp, rfl⟩ := perm_surj hP hu
  obtain ⟨p', hp', rfl⟩ := perm_surj hP hv
  rw [h p p' hp hp' (fun g => gu (good_map hA hP hp g)) (fun g => gv (good_map hA hP hp' g))]

theorem good_compl {c p} (h : Good (fun q => !c q) p) : Good c p := by
  obtain ⟨d1, d2, d3, g1, g2, g3, c1, c2, c3, a⟩ := h
  have cc : ∀ {d}, CritC (fun q => !c q) p d → CritC c p d :=
    fun hc t t1 t5 e => hc t t1 t5 (congrArg (fun b => !b) e)
  exact ⟨d1, d2, d3, g1, g2, g3, cc c1, cc c2, cc c3, a⟩

theorem onebad_compl {c} (h : OneBad (fun q => !c q)) : OneBad c :=
  fun u v hu hv gu gv => h u v hu hv (fun g => gu (good_compl g)) (fun g => gv (good_compl g))

theorem sm_lt {n k : Nat} (hk : k ≤ n) (x : Nat → Nat) : sm n (fun p => (if p < k then 1 else 0) * x p) = sm k x := by
  induction n with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ n ih =>
    simp only [sm]
    by_cases e : k = n + 1
    · subst e
      simp only [sm]
      rw [sm_congr (g := x)]
      · simp
      · intro i hi; rw [if_pos (by omega), Nat.one_mul]
    · rw [ih (by omega), if_neg (by omega)]; simp

/-- the count of a block is the count of the pulled back colouring on an initial segment -/
theorem block_cnt {n k : Nat} {f inc : Nat → Nat} {c : Nat → Bool} (hf : permOK n f = true) (hk : k ≤ n)
    (hi : ∀ p, p < n → inc (f p) = if p < k then 1 else 0) :
    sm n (fun q => inc q * ind (c q)) = cnt k (fun p => c (f p)) := by
  rw [← perm_sm hf]
  show _ = sm k (fun p => ind (c (f p)))
  rw [← sm_lt hk (fun p => ind (c (f p)))]
  apply sm_congr; intro p hp
  rw [hi p hp]

/-! ### The 155 planes of AG(3,5) -/

theorem planesOK_ok : planesOK () = true := by native_decide
theorem planesM1_ok : planesM1 () = true := by native_decide
theorem planesM2_ok : planesM2 () = true := by native_decide

theorem plane_spec {k} (hk : k < 155) : affOK 3 3 (psiF k) = true ∧ permOK 125 (psiF k) = true ∧
    ∀ p, p < 125 → incPF k (psiF k p) = if p < 25 then 1 else 0 := by
  have h := allB_spec planesOK_ok k hk
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun p hp => by simpa using allB_spec h.2 p hp⟩

theorem arith3 : ∀ R, R < 126 → 6 * (R * R) + 25 * R + 155 * 154 ≤ 25 * (31 * R) → False := by decide

/-- some plane has at most 10 or at least 15 red points -/
theorem exists_unbalanced_plane (c : Nat → Bool) :
    ∃ k, k < 155 ∧ (cnt 25 (fun p => c (psiF k p)) ≤ 10 ∨ 15 ≤ cnt 25 (fun p => c (psiF k p))) := by
  apply Classical.byContradiction
  intro hn
  have hr : ∀ k, k < 155 → 11 ≤ cnt 25 (fun p => c (psiF k p)) ∧ cnt 25 (fun p => c (psiF k p)) ≤ 14 := by
    intro k hk
    apply Classical.byContradiction; intro h
    exact hn ⟨k, hk, by omega⟩
  have hb : ∀ k, k < 155 → sm 125 (fun q => incPF k q * ind (c q)) = cnt 25 (fun p => c (psiF k p)) := by
    intro k hk
    obtain ⟨_, h2, h3⟩ := plane_spec hk
    exact block_cnt h2 (by omega) h3
  have m1 := first_moment 155 125 31 incPF c (fun q hq => by simpa using allB_spec planesM1_ok q hq)
  have m2 := second_moment 155 125 6 25 incPF c
    (fun q hq r hr => by simpa using allB_spec (allB_spec planesM2_ok q hq) r hr)
  rw [sm_congr (fun k hk => hb k hk)] at m1
  rw [sm_congr (g := fun k => cnt 25 (fun p => c (psiF k p)) * cnt 25 (fun p => c (psiF k p)))
    (fun k hk => by rw [hb k hk])] at m2
  have key : sm 155 (fun k => cnt 25 (fun p => c (psiF k p)) * cnt 25 (fun p => c (psiF k p)) + 154)
      ≤ sm 155 (fun k => 25 * cnt 25 (fun p => c (psiF k p))) := by
    apply sm_le; intro k hk
    obtain ⟨h1, h2⟩ := hr k hk
    generalize cnt 25 (fun p => c (psiF k p)) = h at h1 h2
    have : h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  rw [sm_add, sm_const, sm_mul, m1, m2] at key
  exact arith3 _ (Nat.lt_succ_of_le (cnt_le 125 c)) key

/-! ### Plane colourings with at least 15 red points -/

theorem GsOK_ok : GsOK () = true := by native_decide

theorem plLinesOK_ok : plLinesOK () = true := by native_decide

theorem chk_ok : allB (2^25) chk = true := by native_decide

/-- the first `n` colours as a bit mask -/
def enc : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, c => ind (c 0) + 2 * enc n (fun p => c (p+1))

theorem enc_lt : ∀ n c, enc n c < 2^n := by
  intro n
  induction n with
  | zero => intro c; simp [enc]
  | succ n ih =>
    intro c; have := ih (fun p => c (p+1)); have h2 := ind_le (c 0)
    simp only [enc, Nat.pow_succ]; omega

theorem enc_bit : ∀ n c p, p < n → (enc n c).testBit p = c p := by
  intro n
  induction n with
  | zero => intro c p hp; omega
  | succ n ih =>
    intro c p hp
    have h2 := ind_le (c 0)
    match p with
    | 0 =>
      rw [Nat.testBit_zero]
      have e : enc (n+1) c % 2 = ind (c 0) := by simp only [enc]; omega
      rw [e]; cases c 0 <;> rfl
    | p+1 =>
      rw [Nat.testBit_succ]
      have : enc (n+1) c / 2 = enc n (fun p => c (p+1)) := by simp only [enc]; omega
      rw [this, ih _ p (by omega)]

theorem bitsProper_enc {c} (h : Proper 3 c) : bitsProper (enc 25 c) = true := by
  unfold bitsProper
  rw [List.all_eq_true]
  rintro ⟨a, d, l⟩ hl
  have h1 := (List.all_eq_true.mp plLinesOK_ok) _ hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨ha, hd⟩, hd0⟩, ht⟩ := h1
  have ht' : ∀ t, t < 5 → add 3 a d t < 25 ∧ l.testBit (add 3 a d t) = true := by
    intro t h5; have := allB_spec ht t h5; simpa using this
  have hbit : ∀ t, t < 5 → (enc 25 c &&& l).testBit (add 3 a d t) = c (add 3 a d t) := by
    intro t h5
    rw [Nat.testBit_and, enc_bit 25 c _ (ht' t h5).1, (ht' t h5).2, Bool.and_true]
  have h0 : ∀ b : Bool, (∀ t, t < 5 → c (add 3 a d t) = b) → False := by
    intro b hb
    -- the point `a` itself is `add 3 a d 0`
    have ea : add 3 a d 0 = a := by
      simp only [add]; omega
    apply h a ha d hd hd0
    intro t h5; rw [hb t h5, ← hb 0 (by omega), ea]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro e; apply h0 false; intro t h5; rw [← hbit t h5, e, Nat.zero_testBit]
  · intro e; apply h0 true; intro t h5; rw [← hbit t h5, e, (ht' t h5).2]

/-- hypothesis packaging the fifteen exhaustive searches -/
def AllCases : Prop := ∀ i, i < 15 → caseOK masks[i]! = true

theorem res3_of_big (H : AllCases) {c} (h : Proper 3 c) (hb : 15 ≤ cnt 25 c) : Res3 c := by
  have h1 := allB_spec chk_ok (enc 25 c) (enc_lt 25 c)
  have h2 : sm 25 (fun p => ind ((enc 25 c).testBit p)) = cnt 25 c :=
    sm_congr (fun p hp => by rw [enc_bit 25 c p hp])
  unfold chk at h1
  rw [if_pos (bitsProper_enc h), h2, if_pos hb] at h1
  split at h1
  · cases h1
  · rename_i i g _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hi, hg⟩, hm⟩ := h1
    have hG := allB_spec GsOK_ok g hg
    simp only [Bool.and_eq_true] at hG
    obtain ⟨⟨hA, hP⟩, hR⟩ := hG
    have h3 := case_sound (affOK_proper hA h) (m := masks[i]!) (by
      intro p hp
      have a1 := allB_spec hm p hp
      have a2 := allB_spec hR p hp
      simp only [beq_iff_eq] at a1; simp only [decide_eq_true_eq] at a2
      rw [enc_bit 25 c _ a2] at a1; exact a1) (H i hi)
    have h4 : cnt 125 (fun p => c (GF g p)) = cnt 125 c := perm_sm hP (fun q => ind (c q))
    exact ⟨by rw [← h4]; exact h3.1, onebad_map hA hP h3.2⟩

/-- **Every proper 2-colouring of AG(3,5) has colour classes of sizes 62 and 63, and all its points but at most
one lie on three critical lines.** -/
theorem res3 (H : AllCases) {c} (h : Proper 3 c) : Res3 c := by
  have big : ∀ c, Proper 3 c → ∀ k, k < 155 → 15 ≤ cnt 25 (fun p => c (psiF k p)) → Res3 c := by
    intro c h k hk hb
    obtain ⟨h1, h2, _⟩ := plane_spec hk
    have h3 := res3_of_big H (affOK_proper h1 h) hb
    have h4 : cnt 125 (fun p => c (psiF k p)) = cnt 125 c := perm_sm h2 (fun q => ind (c q))
    exact ⟨by rw [← h4]; exact h3.1, onebad_map h1 h2 h3.2⟩
  obtain ⟨k, hk, hs | hb⟩ := exists_unbalanced_plane c
  · have e1 := cnt_compl 25 (fun p => c (psiF k p))
    have e2 := cnt_compl 125 c
    have := big _ h.compl k hk (by omega)
    exact ⟨by have := this.1; omega, onebad_compl this.2⟩
  · exact big c h k hk hb

theorem cnt3 (H : AllCases) {c} (h : Proper 3 c) : cnt 125 c = 62 ∨ cnt 125 c = 63 := (res3 H h).1

theorem onebad3 (H : AllCases) {c} (h : Proper 3 c) : OneBad c := (res3 H h).2

end AG5
