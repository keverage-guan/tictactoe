import TicTacToe.Game

/-!
# Lines, sub-boards, threat-based wins and the Lifting Theorem

Sections 2 and 3 of the paper.
-/

namespace TicTacToe

universe u v
variable {I : Type u} {K : Type v}

theorem rev_ne (t : Fin 4) : Fin.rev t ≠ t := by revert t; decide

theorem IsLine.injective {L : Fin 4 → Cell I} (h : IsLine L) {s t : Fin 4} (e : L s = L t) :
    s = t := by
  obtain ⟨i, hi | hi⟩ := h.2
  · rw [← hi s, ← hi t, e]
  · have : Fin.rev s = Fin.rev t := by rw [← hi s, ← hi t, e]
    exact Fin.rev_inj.1 this

/-- The pullback `μ^* : Q^K → Q^I`. -/
def lift (μ : I → K) (w : Cell K) : Cell I := fun i => w (μ i)

/-- Membership in the sub-board `T_μ`. -/
def InT (μ : I → K) (c : Cell I) : Prop := ∃ w, c = lift μ w

theorem lift_injective {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {w w' : Cell K}
    (h : lift μ w = lift μ w') : w = w' := by
  funext k
  obtain ⟨i, rfl⟩ := hμ k
  exact congrFun h i

theorem IsLine.lift {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {L : Fin 4 → Cell K} (h : IsLine L) :
    IsLine (fun t => lift μ (L t)) := by
  refine ⟨fun i => h.1 (μ i), ?_⟩
  obtain ⟨k, hk⟩ := h.2
  obtain ⟨i, rfl⟩ := hμ k
  exact ⟨i, hk⟩

theorem HasLine.lift {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {S : List (Cell K)} {S' : List (Cell I)}
    (hS : ∀ c ∈ S, TicTacToe.lift μ c ∈ S') : HasLine S → HasLine S'
  | ⟨_, hL, h⟩ => ⟨_, hL.lift hμ, fun t => hS _ (h t)⟩

/-- Two coordinates of a line that agree at two distinct times agree always. -/
theorem coord_agree {f g : Fin 4 → Fin 4}
    (hf : (∀ t, f t = t) ∨ (∀ t, f t = Fin.rev t) ∨ (∃ c, ∀ t, f t = c))
    (hg : (∀ t, g t = t) ∨ (∀ t, g t = Fin.rev t) ∨ (∃ c, ∀ t, g t = c))
    {s t : Fin 4} (hst : s ≠ t) (h1 : f s = g s) (h2 : f t = g t) (r : Fin 4) : f r = g r := by
  rcases hf with hf | hf | ⟨c, hf⟩ <;> rcases hg with hg | hg | ⟨d, hg⟩ <;>
    simp only [hf, hg] at h1 h2 ⊢
  · exact absurd h1.symm (rev_ne s)
  · exact absurd (h1.trans h2.symm) hst
  · exact absurd h1 (rev_ne s)
  · exact absurd (Fin.rev_inj.1 (h1.trans h2.symm)) hst
  · exact absurd (h1.symm.trans h2) hst
  · exact absurd (Fin.rev_inj.1 (h1.symm.trans h2)) hst
  · exact h1

/-- Lemma 2.1(b): a line with two distinct cells in `T_μ` is the image of a line of `Q^K`. -/
theorem line_in_T {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {L : Fin 4 → Cell I} (h : IsLine L)
    {s t : Fin 4} (hst : s ≠ t) (hs : InT μ (L s)) (ht : InT μ (L t)) :
    ∃ L' : Fin 4 → Cell K, IsLine L' ∧ ∀ r, L r = lift μ (L' r) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have key : ∀ i j, μ i = μ j → ∀ r, L r i = L r j := fun i j hij r =>
    coord_agree (f := fun r => L r i) (g := fun r => L r j) (h.1 i) (h.1 j) hst
      (by simp [ha, lift, hij]) (by simp [hb, lift, hij]) r
  let σ : K → I := fun k => Classical.choose (hμ k)
  have hσ : ∀ k, μ (σ k) = k := fun k => Classical.choose_spec (hμ k)
  refine ⟨fun r k => L r (σ k), ⟨fun k => h.1 (σ k), ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := h.2
    refine ⟨μ i, ?_⟩
    have : ∀ r, L r (σ (μ i)) = L r i := key _ _ (hσ _)
    simpa only [this] using hi
  · intro r
    funext i
    exact (key _ _ (hσ (μ i)) r).symm

/-- O has no winning cell: no empty cell completes a line of O. -/
def Safe (X O : List (Cell I)) : Prop := ∀ c, c ∉ X → c ∉ O → ¬ HasLine (c :: O)

/-- `c` is a winning cell of X. -/
def WinCell (X O : List (Cell I)) (c : Cell I) : Prop := c ∉ X ∧ c ∉ O ∧ HasLine (c :: X)

/-- Definition 3.1. `Forced n X O`: X, to move, has a forced win that takes at most `n` moves
(a sequence of length `t` in the paper takes `t + 1` moves). -/
inductive Forced : Nat → List (Cell I) → List (Cell I) → Prop
  | last {n X O} (x a b) : x ∉ X → x ∉ O → Safe (x :: X) O →
      a ≠ b → WinCell (x :: X) O a → WinCell (x :: X) O b → Forced (n + 2) X O
  | step {n X O} (x o) : x ∉ X → x ∉ O → Safe (x :: X) O →
      WinCell (x :: X) O o → Forced n (x :: X) (o :: O) → Forced (n + 1) X O

/-- Definition 3.2, with a bound on the number of X moves. `single` and `pass`
are cases (a) and (b) of the paper. -/
inductive W : Nat → List (Cell I) → List (Cell I) → Prop
  | forced {n X O} : Forced n X O → W n X O
  | single {n X O} (y e) : y ∉ X → y ∉ O → Safe (y :: X) O →
      WinCell (y :: X) O e → W n (y :: X) (e :: O) → W (n + 1) X O
  | pass {n X O} (y) : y ∉ X → y ∉ O → Safe (y :: X) O →
      Forced n (y :: X) O →
      (∀ z, z ∉ y :: X → z ∉ O → W n (y :: X) (z :: O)) → W (n + 1) X O

/-- Definition 3.3. -/
def Isolated (μ : I → K) (q : Cell I) : Prop :=
  ¬ InT μ q ∧ ∀ L : Fin 4 → Cell I, IsLine L → ∀ s t, L s = q → ¬ InT μ (L t)

/-- The stones `E` of O outside `T_μ` cannot, together with one more cell and stones in `T_μ`,
fill a line that leaves `T_μ`. -/
structure Harmless (μ : I → K) (E : List (Cell I)) : Prop where
  out : ∀ c ∈ E, ¬ InT μ c
  noline : ∀ L : Fin 4 → Cell I, IsLine L → ∀ y, (∀ t, L t = y ∨ InT μ (L t) ∨ L t ∈ E) →
    ∃ s t, s ≠ t ∧ InT μ (L s) ∧ InT μ (L t)

/-- Pigeonhole: four distinct cells, at most one equal to `y` and at most one equal to `q`,
leave two others. -/
theorem two_left {L : Fin 4 → Cell I} (h : IsLine L) (y q : Cell I) (P : Cell I → Prop)
    (H : ∀ t, L t = y ∨ L t = q ∨ P (L t)) : ∃ s t, s ≠ t ∧ P (L s) ∧ P (L t) := by
  have inj : ∀ s t, L s = L t → s = t := fun s t => h.injective
  have hne : ∀ s t : Fin 4, s ≠ t → L s ≠ L t := fun s t hst e => hst (inj _ _ e)
  by_cases p0 : P (L 0) <;> by_cases p1 : P (L 1) <;> by_cases p2 : P (L 2) <;>
    by_cases p3 : P (L 3)
  all_goals first
    | exact ⟨0, 1, by decide, by assumption, by assumption⟩
    | exact ⟨0, 2, by decide, by assumption, by assumption⟩
    | exact ⟨0, 3, by decide, by assumption, by assumption⟩
    | exact ⟨1, 2, by decide, by assumption, by assumption⟩
    | exact ⟨1, 3, by decide, by assumption, by assumption⟩
    | exact ⟨2, 3, by decide, by assumption, by assumption⟩
    | skip
  all_goals
    exfalso
    have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3
    have n01 := hne 0 1 (by decide); have n02 := hne 0 2 (by decide)
    have n03 := hne 0 3 (by decide); have n12 := hne 1 2 (by decide)
    have n13 := hne 1 3 (by decide); have n23 := hne 2 3 (by decide)
    grind

theorem harmless_nil (μ : I → K) : Harmless μ ([] : List (Cell I)) where
  out := by simp
  noline L hL y H := two_left hL y y _ fun t => by
    rcases H t with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · simp at h

theorem harmless_single {μ : I → K} {q : Cell I} (hq : ¬ InT μ q) : Harmless μ [q] where
  out := by simpa using hq
  noline L hL y H := two_left hL y q _ fun t => by
    rcases H t with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl (by simpa using h))

theorem harmless_pair {μ : I → K} {z q : Cell I} (hz : ¬ InT μ z) (hq : Isolated μ q) :
    Harmless μ [z, q] where
  out := by simpa using ⟨hz, hq.1⟩
  noline L hL y H := by
    by_cases h : ∃ s, L s = q
    · obtain ⟨s, hs⟩ := h
      -- `q` is on the line, so no cell of `T` is, and at most three cells remain
      exfalso
      obtain ⟨a, b, hab, ha, hb⟩ := two_left hL y z (fun c => c = q) fun t => by
        rcases H t with h | h | h
        · exact .inl h
        · exact absurd h (hq.2 L hL s t hs)
        · rcases List.mem_cons.1 h with h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (by simpa using h))
      exact hab (hL.injective (ha.trans hb.symm))
    · refine two_left hL y z _ fun t => ?_
      rcases H t with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inr h')
      · rcases List.mem_cons.1 h' with h' | h'
        · exact .inr (.inl h')
        · exact absurd ⟨t, by simpa using h'⟩ h

/-- `(X', O')` is the image of `(X, O)` plus the extra O stones `E`. -/
structure Img (μ : I → K) (E : List (Cell I)) (X O : List (Cell K)) (X' O' : List (Cell I)) :
    Prop where
  x : ∀ c, c ∈ X' ↔ ∃ w ∈ X, c = lift μ w
  o : ∀ c, c ∈ O' ↔ (∃ w ∈ O, c = lift μ w) ∨ c ∈ E

section
variable {μ : I → K} {E : List (Cell I)} {X O : List (Cell K)} {X' O' : List (Cell I)}

theorem Img.consX (h : Img μ E X O X' O') (w : Cell K) :
    Img μ E (w :: X) O (lift μ w :: X') O' where
  x c := by simp [h.x]
  o := h.o

theorem Img.consO (h : Img μ E X O X' O') (w : Cell K) :
    Img μ E X (w :: O) X' (lift μ w :: O') where
  x := h.x
  o c := by simp [h.o, or_assoc]

theorem Img.consE (h : Img μ E X O X' O') (z : Cell I) : Img μ (z :: E) X O X' (z :: O') where
  x := h.x
  o c := by simp only [List.mem_cons, h.o]; grind

theorem Img.notX (hμ : ∀ k, ∃ i, μ i = k) (h : Img μ E X O X' O') (w : Cell K) :
    lift μ w ∉ X' ↔ w ∉ X := by
  rw [h.x]
  constructor
  · intro H hw; exact H ⟨w, hw, rfl⟩
  · rintro H ⟨w', hw', e⟩; exact H (lift_injective hμ e ▸ hw')

theorem Img.notO (hμ : ∀ k, ∃ i, μ i = k) (hE : Harmless μ E) (h : Img μ E X O X' O')
    (w : Cell K) : lift μ w ∉ O' ↔ w ∉ O := by
  rw [h.o]
  constructor
  · intro H hw; exact H (.inl ⟨w, hw, rfl⟩)
  · rintro H (⟨w', hw', e⟩ | he)
    · exact H (lift_injective hμ e ▸ hw')
    · exact hE.out _ he ⟨w, rfl⟩

/-- If O has no winning cell on `Q^K`, he has none on `Q^I`. -/
theorem Safe.lift (hμ : ∀ k, ∃ i, μ i = k) (hE : Harmless μ E) (h : Img μ E X O X' O')
    (hs : Safe X O) (hne : ∃ w, w ∉ X ∧ w ∉ O) : Safe X' O' := by
  rintro y hyX hyO ⟨L, hL, hm⟩
  have hm' : ∀ t, L t = y ∨ (∃ w ∈ O, L t = TicTacToe.lift μ w) ∨ L t ∈ E := fun t => by
    rcases List.mem_cons.1 (hm t) with h' | h'
    · exact .inl h'
    · exact .inr ((h.o _).1 h')
  obtain ⟨s, t, hst, hs', ht'⟩ := hE.noline L hL y fun t => by
    rcases hm' t with h' | ⟨w, _, h'⟩ | h'
    · exact .inl h'
    · exact .inr (.inl ⟨w, h'⟩)
    · exact .inr (.inr h')
  obtain ⟨L', hL', e⟩ := line_in_T hμ hL hst hs' ht'
  -- the whole line is in `T`
  have cells : ∀ t, L t = y ∨ L' t ∈ O := fun t => by
    rcases hm' t with h' | ⟨w, hw, h'⟩ | h'
    · exact .inl h'
    · exact .inr (lift_injective hμ ((e t).symm.trans h') ▸ hw)
    · exact absurd ⟨_, e t⟩ (hE.out _ h')
  by_cases hy : ∃ t, L t = y
  · obtain ⟨t0, h0⟩ := hy
    have hy' : y = TicTacToe.lift μ (L' t0) := h0.symm.trans (e t0)
    refine hs (L' t0) ((h.notX hμ _).1 (hy' ▸ hyX)) ((h.notO hμ hE _).1 (hy' ▸ hyO))
      ⟨L', hL', fun t => ?_⟩
    rcases cells t with h' | h'
    · exact List.mem_cons.2 (.inl (lift_injective hμ ((e t).symm.trans (h'.trans hy'))))
    · exact List.mem_cons.2 (.inr h')
  · obtain ⟨w, hwX, hwO⟩ := hne
    refine hs w hwX hwO ⟨L', hL', fun t => List.mem_cons.2 (.inr ?_)⟩
    exact (cells t).resolve_left fun h' => hy ⟨t, h'⟩

theorem WinCell.lift (hμ : ∀ k, ∃ i, μ i = k) (hE : Harmless μ E) (h : Img μ E X O X' O')
    {c : Cell K} (hc : WinCell X O c) : WinCell X' O' (lift μ c) := by
  refine ⟨(h.notX hμ _).2 hc.1, (h.notO hμ hE _).2 hc.2.1, HasLine.lift hμ ?_ hc.2.2⟩
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · simp
  · exact List.mem_cons.2 (.inr ((h.x _).2 ⟨w, hw, rfl⟩))

end

theorem XWins.of_winCell {X O : List (Cell I)} {c : Cell I} (n : Nat) (h : WinCell X O c) :
    XWins (n + 1) X O := ⟨c, h.1, h.2.1, .inl h.2.2⟩

theorem XWins.of_winCell_other {X O : List (Cell I)} {c y : Cell I} (n : Nat)
    (h : WinCell X O c) (hy : y ≠ c) : XWins (n + 1) X (y :: O) :=
  .of_winCell n ⟨h.1, by simpa using ⟨fun e => hy e.symm, h.2.1⟩, h.2.2⟩

theorem Forced.pos {n : Nat} {X O : List (Cell I)} (h : Forced n X O) : ∃ m, n = m + 2 := by
  induction h with
  | last => exact ⟨_, rfl⟩
  | step _ _ _ _ _ _ _ ih => obtain ⟨m, rfl⟩ := ih; exact ⟨m + 1, rfl⟩

theorem Forced.empty {n : Nat} {X O : List (Cell I)} (h : Forced n X O) :
    ∃ w, w ∉ X ∧ w ∉ O := by
  cases h with
  | last x a b h1 h2 => exact ⟨x, h1, h2⟩
  | step x o h1 h2 => exact ⟨x, h1, h2⟩

/-- A forced win on `Q^K` can be executed on `Q^I`, whatever harmless stones O has. -/
theorem Forced.lift {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {E : List (Cell I)}
    (hE : Harmless μ E) {n : Nat} {X O : List (Cell K)} (hF : Forced n X O) :
    ∀ {X' O' : List (Cell I)}, Img μ E X O X' O' → XWins n X' O' := by
  induction hF with
  | @last n X O x a b hxX hxO hs hab ha hb =>
    intro X' O' h
    have h' := h.consX x
    have hs' := hs.lift hμ hE h' ⟨a, ha.1, ha.2.1⟩
    have ha' := ha.lift hμ hE h'
    have hb' := hb.lift hμ hE h'
    refine ⟨TicTacToe.lift μ x, (h.notX hμ _).2 hxX, (h.notO hμ hE _).2 hxO,
      .inr ⟨⟨_, ha'.1, ha'.2.1⟩, fun y hyX hyO => ⟨hs' y hyX hyO, ?_⟩⟩⟩
    by_cases hya : y = TicTacToe.lift μ a
    · refine .of_winCell_other n hb' fun hyb => hab (lift_injective hμ (hya.symm.trans hyb))
    · exact .of_winCell_other n ha' hya
  | @step n X O x o hxX hxO hs ho hF ih =>
    intro X' O' h
    have h' := h.consX x
    have hs' := hs.lift hμ hE h' ⟨o, ho.1, ho.2.1⟩
    have ho' := ho.lift hμ hE h'
    refine ⟨TicTacToe.lift μ x, (h.notX hμ _).2 hxX, (h.notO hμ hE _).2 hxO,
      .inr ⟨⟨_, ho'.1, ho'.2.1⟩, fun y hyX hyO => ⟨hs' y hyX hyO, ?_⟩⟩⟩
    by_cases hyo : y = TicTacToe.lift μ o
    · subst hyo; exact ih (h'.consO o)
    · obtain ⟨m, rfl⟩ := hF.pos
      exact .of_winCell_other _ ho' hyo

/-- Theorem 3.4 (Lifting Theorem). `E` is empty or consists of one isolated stone of O. -/
theorem W.lift {μ : I → K} (hμ : ∀ k, ∃ i, μ i = k) {E : List (Cell I)}
    (hE : E = [] ∨ ∃ q, E = [q] ∧ Isolated μ q) {n : Nat} {X O : List (Cell K)} (hW : W n X O) :
    ∀ {X' O' : List (Cell I)}, Img μ E X O X' O' → XWins n X' O' := by
  have hE1 : Harmless μ E := by
    rcases hE with rfl | ⟨q, rfl, hq⟩
    · exact harmless_nil μ
    · exact harmless_single hq.1
  have hE2 : ∀ z, ¬ InT μ z → Harmless μ (z :: E) := by
    intro z hz
    rcases hE with rfl | ⟨q, rfl, hq⟩
    · exact harmless_single hz
    · exact harmless_pair hz hq
  induction hW with
  | forced hF => exact fun h => hF.lift hμ hE1 h
  | @single n X O x o hxX hxO hs ho hF ih =>
    intro X' O' h
    have h' := h.consX x
    have hs' := hs.lift hμ hE1 h' ⟨o, ho.1, ho.2.1⟩
    have ho' := ho.lift hμ hE1 h'
    refine ⟨TicTacToe.lift μ x, (h.notX hμ _).2 hxX, (h.notO hμ hE1 _).2 hxO,
      .inr ⟨⟨_, ho'.1, ho'.2.1⟩, fun y hyX hyO => ⟨hs' y hyX hyO, ?_⟩⟩⟩
    by_cases hyo : y = TicTacToe.lift μ o
    · subst hyo; exact ih (h'.consO o)
    · cases n with
      | zero => exact (ih (h'.consO o)).elim
      | succ m => exact .of_winCell_other _ ho' hyo
  | @pass n X O x hxX hxO hs hF _ ih =>
    intro X' O' h
    have h' := h.consX x
    obtain ⟨w, hwX, hwO⟩ := hF.empty
    have hs' := hs.lift hμ hE1 h' ⟨w, hwX, hwO⟩
    refine ⟨TicTacToe.lift μ x, (h.notX hμ _).2 hxX, (h.notO hμ hE1 _).2 hxO,
      .inr ⟨⟨_, (h'.notX hμ _).2 hwX, (h'.notO hμ hE1 _).2 hwO⟩,
        fun y hyX hyO => ⟨hs' y hyX hyO, ?_⟩⟩⟩
    by_cases hy : InT μ y
    · obtain ⟨z, rfl⟩ := hy
      exact ih z ((h'.notX hμ _).1 hyX) ((h'.notO hμ hE1 _).1 hyO) (h'.consO z)
    · exact hF.lift hμ (hE2 y hy) (h'.consE y)

end TicTacToe
