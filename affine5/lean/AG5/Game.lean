/-!
# Strong positional games and strategy stealing

A finite board `α`, and a monotone predicate `L S`: "the set `S` contains a winning line".
Two players alternately claim empty cells; the first to own a winning line wins.
`Wins L A B`: the player to move, who owns `A` against `B`, has a strategy to win.

* `first_player_wins_of_no_draw`: strategy stealing on boards without drawn final positions;
* `wins_of_lose`: strategy stealing on any board (the second player does not win);
* `first_player_wins_of_endgame`: the first player wins if no game can end in a draw without the player to move,
  four cells before the end, having had an immediate win.
-/
namespace AG5
variable {α : Type} [DecidableEq α]

/-- add the stone `x` -/
def put (S : α → Bool) (x : α) : α → Bool := fun y => if y = x then true else S y

/-- the cell `x` is empty -/
def Emp (A B : α → Bool) (x : α) : Prop := A x = false ∧ B x = false

/-- The player to move, owning `A` against `B`, can force a win: either some move completes a line, or some move `x`
is such that the game is not over, no reply `y` completes a line for the opponent, and he can force a win after every reply. -/
inductive Wins (L : (α → Bool) → Prop) : (α → Bool) → (α → Bool) → Prop
  | line {A B : α → Bool} (x : α) : Emp A B x → L (put A x) → Wins L A B
  | force {A B : α → Bool} (x : α) : Emp A B x → (∃ y, Emp (put A x) B y) →
      (∀ y, Emp (put A x) B y → ¬ L (put B y)) →
      (∀ y, Emp (put A x) B y → Wins L (put A x) (put B y)) → Wins L A B

def Sub (S T : α → Bool) : Prop := ∀ x, S x = true → T x = true
def Disj (A B : α → Bool) : Prop := ∀ x, A x = true → B x = false

theorem put_self (S : α → Bool) (x) : put S x x = true := by simp [put]
theorem put_sub (S : α → Bool) (x) : Sub S (put S x) := by intro y h; simp [put, h]
theorem put_false {S : α → Bool} {x y} (h : put S x y = false) : S y = false ∧ y ≠ x := by
  unfold put at h; split at h
  · cases h
  · exact ⟨h, by assumption⟩
theorem put_true {S : α → Bool} {x y} (h : put S x y = true) : S y = true ∨ y = x := by
  unfold put at h; split at h
  · right; assumption
  · left; exact h

variable {L : (α → Bool) → Prop}

omit [DecidableEq α] in
/-- if neither side has a line, some cell is still empty -/
theorem exists_empty (hL : ∀ S T, Sub S T → L S → L T) (hR : ∀ c : α → Bool, L c ∨ L (fun x => !c x))
    {A B : α → Bool} (hA : ¬ L A) (hB : ¬ L B) : ∃ y, Emp A B y := by
  apply Classical.byContradiction
  intro hn
  rcases hR A with h | h
  · exact hA h
  · apply hB
    apply hL _ _ _ h
    intro x hx
    cases e : B x with
    | true => rfl
    | false => exact absurd ⟨x, by simpa using hx, e⟩ hn

/-- an extra stone never hurts (on a board without drawn final positions) -/
theorem Wins.mono (hL : ∀ S T, Sub S T → L S → L T) (hR : ∀ c : α → Bool, L c ∨ L (fun x => !c x))
    {A B : α → Bool} (h : Wins L A B) :
    ∀ A', Sub A A' → Disj A' B → ¬ L A' → ¬ L B → Wins L A' B := by
  induction h with
  | @line A B x hx hl =>
    intro A' hs hd hA hB
    cases e : A' x with
    | false => exact .line x ⟨e, hx.2⟩ (hL _ _ (by
        intro y hy; rcases put_true hy with h | h
        · exact put_sub _ _ _ (hs y h)
        · subst h; exact put_self _ _) hl)
    | true => exact absurd (hL _ _ (by
        intro y hy; rcases put_true hy with h | h
        · exact hs y h
        · subst h; exact e) hl) hA
  | @force A B x hx _ hno _ ih =>
    intro A' hs hd hA hB
    -- the actual move: `x` if still available, otherwise anything
    have hz : ∃ z, Emp A' B z ∧ Sub (put A x) (put A' z) := by
      cases e : A' x with
      | false => exact ⟨x, ⟨e, hx.2⟩, by
          intro y hy; rcases put_true hy with h | h
          · exact put_sub _ _ _ (hs y h)
          · subst h; exact put_self _ _⟩
      | true =>
        obtain ⟨z, hz⟩ := exists_empty hL hR hA hB
        exact ⟨z, hz, by
          intro y hy; rcases put_true hy with h | h
          · exact put_sub _ _ _ (hs y h)
          · subst h; exact put_sub _ _ _ e⟩
    obtain ⟨z, hz, hsub⟩ := hz
    by_cases hw : L (put A' z)
    · exact .line z hz hw
    · have hem : ∀ y, Emp (put A' z) B y → Emp (put A x) B y := by
        intro y hy
        refine ⟨?_, hy.2⟩
        cases e : put A x y with
        | false => rfl
        | true => have := hsub y e; rw [hy.1] at this; cases this
      refine .force z hz (exists_empty hL hR hw hB) (fun y hy => hno y (hem y hy)) ?_
      intro y hy
      refine ih y (hem y hy) _ hsub ?_ hw (hno y (hem y hy))
      intro w hw'
      cases e : put B y w with
      | false => rfl
      | true =>
        rcases put_true e with h | h
        · rcases put_true hw' with h' | h'
          · rw [hd w h'] at h; cases h
          · subst h'; rw [hz.2] at h; cases h
        · subst h; rw [hy.1] at hw'; cases hw'

theorem filter_lt {β : Type} (p q : β → Bool) (x : β) (hq : q x = false) (hp : p x = true)
    (hs : ∀ y, q y = true → p y = true) : ∀ E : List β, x ∈ E → (E.filter q).length < (E.filter p).length := by
  have le : ∀ E : List β, (E.filter q).length ≤ (E.filter p).length := by
    intro E
    induction E with
    | nil => simp
    | cons a E ih =>
      cases e : q a with
      | true => simp [e, hs a e]; exact ih
      | false => cases e' : p a <;> simp [e, e'] <;> omega
  intro E
  induction E with
  | nil => intro h; cases h
  | cons a E ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl | h
    · have := le E; simp [hq, hp]; omega
    · have := ih h
      cases e : q a with
      | true => simp [e, hs a e]; exact this
      | false => cases e' : p a <;> simp [e, e'] <;> omega

/-- determinacy: without draws, the player to move wins, or every move of his lets the opponent win -/
theorem determined (hL : ∀ S T, Sub S T → L S → L T) (hR : ∀ c : α → Bool, L c ∨ L (fun x => !c x))
    (E : List α) (hE : ∀ x, x ∈ E) :
    ∀ k (A B : α → Bool), (E.filter fun x => !A x && !B x).length ≤ k → ¬ L A → ¬ L B →
      Wins L A B ∨ ∀ y, Emp A B y → ¬ L (put A y) ∧ Wins L B (put A y) := by
  intro k
  induction k with
  | zero =>
    intro A B hk hA hB
    obtain ⟨y, hy⟩ := exists_empty hL hR hA hB
    have : y ∈ E.filter fun x => !A x && !B x := by simp [hE y, hy.1, hy.2]
    have := List.length_pos_of_mem this
    omega
  | succ k ih =>
    intro A B hk hA hB
    by_cases h1 : ∃ x, Emp A B x ∧ L (put A x)
    · obtain ⟨x, hx, hl⟩ := h1; exact .inl (.line x hx hl)
    · by_cases h2 : ∃ x, Emp A B x ∧ ∀ y, Emp B (put A x) y → ¬ L (put B y) ∧ Wins L (put A x) (put B y)
      · obtain ⟨x, hx, h⟩ := h2
        have hl : ¬ L (put A x) := fun hl => h1 ⟨x, hx, hl⟩
        exact .inl (.force x hx (exists_empty hL hR hl hB) (fun y hy => (h y ⟨hy.2, hy.1⟩).1)
          (fun y hy => (h y ⟨hy.2, hy.1⟩).2))
      · right
        intro y hy
        have hl : ¬ L (put A y) := fun hl => h1 ⟨y, hy, hl⟩
        refine ⟨hl, ?_⟩
        rcases ih B (put A y) (by
          have := filter_lt (fun x => !A x && !B x) (fun x => !B x && !(put A y) x) y
            (by simp [put_self]) (by simp [hy.1, hy.2]) (by
              intro w hw
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
              exact ⟨(put_false hw.2).1, hw.1⟩) E (hE y)
          omega) hB hl with h | h
        · exact h
        · exact absurd ⟨y, hy, h⟩ h2

/-- **Strategy stealing.** On a finite non-empty board on which every 2-colouring has a monochromatic winning line,
the first player wins. -/
theorem first_player_wins_of_no_draw (hL : ∀ S T, Sub S T → L S → L T)
    (hR : ∀ c : α → Bool, L c ∨ L (fun x => !c x)) (E : List α) (hE : ∀ x, x ∈ E) (x0 : α) :
    Wins L (fun _ => false) (fun _ => false) := by
  have e0 : Emp (fun _ => false) (fun _ => false) x0 := ⟨rfl, rfl⟩
  by_cases h0 : L (put (fun _ => false) x0)
  · exact .line x0 e0 h0
  · have h1 : ¬ L (fun _ : α => false) := fun h => h0 (hL _ _ (put_sub _ _) h)
    rcases determined hL hR E hE _ _ _ (Nat.le_refl _) h1 h1 with h | h
    · exact h
    · refine .force x0 e0 (exists_empty hL hR h0 h1) (fun y _ => (h y ⟨rfl, rfl⟩).1) ?_
      intro y hy
      refine (h y ⟨rfl, rfl⟩).2.mono hL hR _ (fun _ h => by cases h) ?_ h0 (h y ⟨rfl, rfl⟩).1
      intro w hw
      rcases put_true hw with h' | h'
      · cases h'
      · subst h'
        have := (put_false hy.1).2
        unfold put; rw [if_neg (fun e => this e.symm)]

/-! ### Boards with drawn final positions -/

theorem Wins.emp {A B : α → Bool} (h : Wins L A B) : ∃ y, Emp A B y := by
  cases h with
  | line x hx _ => exact ⟨x, hx⟩
  | force x hx _ _ _ => exact ⟨x, hx⟩

theorem put_false_of {S : α → Bool} {x y} (h : S y = false) (hy : y ≠ x) : put S x y = false := by
  unfold put; rw [if_neg hy]; exact h

/-- if `A ⊆ A' ⊆ A ∪ {e}`, a cell outside `A ∪ {e}` is outside `A'` -/
theorem out_of {A A' : α → Bool} {e w} (hs : Sub A' (put A e)) (hw : A w = false) (hwe : w ≠ e) : A' w = false := by
  cases h : A' w with
  | false => rfl
  | true => have := hs w h; rw [put_false_of hw hwe] at this; cases this

/-- one extra stone never hurts, on any board -/
theorem Wins.mono1 (hL : ∀ S T, Sub S T → L S → L T) {A B : α → Bool} (h : Wins L A B) :
    ∀ A' e, Sub A A' → Sub A' (put A e) → Disj A' B → ¬ L A' → Wins L A' B := by
  induction h with
  | @line A B x hx hl =>
    intro A' e hs _ _ hA
    cases ex : A' x with
    | false => exact .line x ⟨ex, hx.2⟩ (hL _ _ (by
        intro y hy; rcases put_true hy with h | h
        · exact put_sub _ _ _ (hs y h)
        · subst h; exact put_self _ _) hl)
    | true => exact absurd (hL _ _ (by
        intro y hy; rcases put_true hy with h | h
        · exact hs y h
        · subst h; exact ex) hl) hA
  | @force A B x hx hex hno hw ih =>
    intro A' e hs hs' hd hA
    -- the actual move `z`, after which `put A x ⊆ put A' z ⊆ put A x ∪ {e'}` and the game goes on
    have hz : ∃ z e', Emp A' B z ∧ Sub (put A x) (put A' z) ∧ Sub (put A' z) (put (put A x) e') ∧
        ∃ w, Emp (put A' z) B w := by
      cases ex : A' x with
      | false =>
        refine ⟨x, e, ⟨ex, hx.2⟩, ?_, ?_, ?_⟩
        · intro y hy; rcases put_true hy with h | h
          · exact put_sub _ _ _ (hs y h)
          · subst h; exact put_self _ _
        · intro y hy; rcases put_true hy with h | h
          · rcases put_true (hs' y h) with h' | h'
            · exact put_sub _ _ _ (put_sub _ _ _ h')
            · subst h'; exact put_self _ _
          · subst h; exact put_sub _ _ _ (put_self _ _)
        · obtain ⟨y, hy⟩ := hex
          have ay := (put_false hy.1).1
          have yx := (put_false hy.1).2
          by_cases ye : y = e
          · -- `y` is the extra stone: take a cell that is still empty after the reply `y`
            obtain ⟨w, hw1, hw2⟩ := (hw y hy).emp
            have wy := (put_false hw2).2
            exact ⟨w, put_false_of (out_of hs' (put_false hw1).1 (ye ▸ wy)) (put_false hw1).2, (put_false hw2).1⟩
          · exact ⟨y, put_false_of (out_of hs' ay ye) yx, hy.2⟩
      | true =>
        -- `x` is the extra stone
        have xe : x = e := by
          rcases put_true (hs' x ex) with h | h
          · rw [hx.1] at h; cases h
          · exact h
        subst xe
        obtain ⟨y, hy⟩ := hex
        have ay := (put_false hy.1).1
        have yx := (put_false hy.1).2
        refine ⟨y, y, ⟨out_of hs' ay yx, hy.2⟩, ?_, ?_, ?_⟩
        · intro w hw'; rcases put_true hw' with h | h
          · exact put_sub _ _ _ (hs w h)
          · subst h; exact put_sub _ _ _ ex
        · intro w hw'; rcases put_true hw' with h | h
          · exact put_sub _ _ _ (hs' w h)
          · subst h; exact put_self _ _
        · obtain ⟨w, hw1, hw2⟩ := (hw y hy).emp
          exact ⟨w, put_false_of (out_of hs' (put_false hw1).1 (put_false hw1).2) (put_false hw2).2,
            (put_false hw2).1⟩
    obtain ⟨z, e', hz, hsub, hsub', hex'⟩ := hz
    by_cases hwin : L (put A' z)
    · exact .line z hz hwin
    · have hem : ∀ y, Emp (put A' z) B y → Emp (put A x) B y := by
        intro y hy
        refine ⟨?_, hy.2⟩
        cases e : put A x y with
        | false => rfl
        | true => have := hsub y e; rw [hy.1] at this; cases this
      refine .force z hz hex' (fun y hy => hno y (hem y hy)) ?_
      intro y hy
      refine ih y (hem y hy) _ e' hsub hsub' ?_ hwin
      intro w hw'
      cases e : put B y w with
      | false => rfl
      | true =>
        rcases put_true e with h | h
        · rcases put_true hw' with h' | h'
          · rw [hd w h'] at h; cases h
          · subst h'; rw [hz.2] at h; cases h
        · subst h; rw [hy.1] at hw'; cases hw'

/-- the player to move loses: there is a move, and after each of his moves the opponent can force a win -/
def Lose (L : (α → Bool) → Prop) (A B : α → Bool) : Prop :=
  (∃ y, Emp A B y) ∧ ∀ y, Emp A B y → ¬ L (put A y) ∧ Wins L B (put A y)

/-- **Strategy stealing**, on any board: if the second player could force a win, so could the first. -/
theorem wins_of_lose (hL : ∀ S T, Sub S T → L S → L T) :
    Lose L (fun _ => false) (fun _ => false) → Wins L (fun _ => false) (fun _ => false) := by
  rintro ⟨⟨x0, e0⟩, h⟩
  obtain ⟨h0, hw0⟩ := h x0 e0
  refine .force x0 e0 ?_ (fun y _ => (h y ⟨rfl, rfl⟩).1) ?_
  · obtain ⟨y, hy1, hy2⟩ := hw0.emp
    exact ⟨y, hy2, hy1⟩
  · intro y hy
    refine (h y ⟨rfl, rfl⟩).2.mono1 hL _ x0 (fun _ h => by cases h) (fun _ h => h) ?_ h0
    intro w hw
    rcases put_true hw with h' | h'
    · cases h'
    · subst h'
      have := (put_false hy.1).2
      unfold put; rw [if_neg (fun e => this e.symm)]

/-- a position in which neither player has a line, the player to move cannot force a win, and does not lose -/
def Draw (L : (α → Bool) → Prop) (A B : α → Bool) : Prop :=
  ¬ L A ∧ ¬ L B ∧ ¬ Wins L A B ∧ ¬ Lose L A B

/-- from a drawn position that is not final, some move leads to a drawn position -/
theorem Draw.step {A B : α → Bool} (h : Draw L A B) (he : ∃ y, Emp A B y) :
    ∃ x, Emp A B x ∧ Draw L B (put A x) := by
  obtain ⟨_, hB, hW, hLo⟩ := h
  have : ∃ x, Emp A B x ∧ ¬ (¬ L (put A x) ∧ Wins L B (put A x)) := by
    apply Classical.byContradiction; intro hn
    exact hLo ⟨he, fun y hy => Classical.byContradiction fun h' => hn ⟨y, hy, h'⟩⟩
  obtain ⟨x, hx, hnx⟩ := this
  have hl : ¬ L (put A x) := fun hl => hW (.line x hx hl)
  refine ⟨x, hx, hB, hl, fun hw => hnx ⟨hl, hw⟩, ?_⟩
  rintro ⟨⟨y, hy⟩, hy'⟩
  exact hW (.force x hx ⟨y, hy.2, hy.1⟩ (fun z hz => (hy' z ⟨hz.2, hz.1⟩).1)
    (fun z hz => (hy' z ⟨hz.2, hz.1⟩).2))

/-- the number of empty cells, counted along the list `E` -/
def emp (E : List α) (A B : α → Bool) : Nat := (E.filter fun x => !A x && !B x).length

omit [DecidableEq α] in
theorem emp_pos (E : List α) {A B : α → Bool} (h : 0 < emp E A B) : ∃ y, Emp A B y := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos h
  have := (List.mem_filter.mp hy).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨y, this.1, this.2⟩

omit [DecidableEq α] in
theorem emp_zero (E : List α) (hE : ∀ x, x ∈ E) {A B : α → Bool} (h : emp E A B = 0) :
    ∀ y, A y = true ∨ B y = true := by
  intro y
  apply Classical.byContradiction; intro hn
  have : y ∈ E.filter fun x => !A x && !B x := by
    refine List.mem_filter.mpr ⟨hE y, ?_⟩
    cases ha : A y <;> cases hb : B y <;> simp_all
  have := List.length_pos_of_mem this
  unfold emp at h; omega

theorem filter_drop (p : α → Bool) (x : α) (hp : p x = true) :
    ∀ l : List α, l.Nodup → x ∈ l → (l.filter fun y => p y && !decide (y = x)).length + 1 = (l.filter p).length := by
  intro l
  induction l with
  | nil => intro _ hx; cases hx
  | cons a l ih =>
    intro hl hx
    rw [List.nodup_cons] at hl
    by_cases hax : a = x
    · subst hax
      have : l.filter (fun y => p y && !decide (y = a)) = l.filter p :=
        List.filter_congr (fun y hy => by
          have : y ≠ a := fun e => hl.1 (e ▸ hy)
          simp [this])
      simp [hp, this]
    · have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hax
        · exact h
      have := ih hl.2 hx'
      by_cases hpa : p a = true
      · simp [hpa, hax]; omega
      · simp [hpa]; omega

theorem emp_put (E : List α) (hE : ∀ x, x ∈ E) (hnd : E.Nodup) {A B : α → Bool} {x} (hx : Emp A B x) :
    emp E B (put A x) + 1 = emp E A B := by
  unfold emp
  have : (E.filter fun y => !B y && !put A x y) = E.filter fun y => (!A y && !B y) && !decide (y = x) :=
    List.filter_congr (fun y _ => by unfold put; by_cases e : y = x <;> simp [e, Bool.and_comm])
  rw [this]
  exact filter_drop _ x (by simp [hx.1, hx.2]) E hnd (hE x)

/-- **The first player wins if no drawn game can end quietly.** Suppose that whenever the last four moves of a
game fill the board without completing a line, the player who made the first of them could instead have won at
once with the second or the fourth. Then the first player wins. -/
theorem first_player_wins_of_endgame (hL : ∀ S T, Sub S T → L S → L T) (E : List α) (hE : ∀ x, x ∈ E)
    (hnd : E.Nodup) (h4 : 4 ≤ E.length)
    (hend : ∀ (A B : α → Bool) (m1 m2 m3 m4 : α), m2 ≠ m4 →
      (∀ y, put (put B m2) m4 y = false → put (put A m1) m3 y = true) →
      ¬ L (put (put A m1) m3) → ¬ L (put (put B m2) m4) → L (put A m2) ∨ L (put A m4)) :
    Wins L (fun _ => false) (fun _ => false) := by
  apply Classical.byContradiction; intro hW
  -- a drawn position with four empty cells: play on through drawn positions to the end
  have last : ∀ A B, Draw L A B → emp E A B = 4 → False := by
    intro A B h0 e0
    obtain ⟨m1, x1, h1⟩ := h0.step (emp_pos E (by omega))
    have e1 := emp_put E hE hnd x1
    obtain ⟨m2, x2, h2⟩ := h1.step (emp_pos E (by omega))
    have e2 := emp_put E hE hnd x2
    obtain ⟨m3, x3, h3⟩ := h2.step (emp_pos E (by omega))
    have e3 := emp_put E hE hnd x3
    obtain ⟨m4, x4, h4⟩ := h3.step (emp_pos E (by omega))
    have e4 := emp_put E hE hnd x4
    have full := emp_zero E hE (show emp E (put (put A m1) m3) (put (put B m2) m4) = 0 by omega)
    have hm : m2 ≠ m4 := fun e => by
      have := x4.1; rw [← e, put_self] at this; cases this
    have hfull : ∀ y, put (put B m2) m4 y = false → put (put A m1) m3 y = true := by
      intro y hy
      rcases full y with h | h
      · exact h
      · rw [hy] at h; cases h
    rcases hend A B m1 m2 m3 m4 hm hfull h4.1 h4.2.1 with hl | hl
    · exact h0.2.2.1 (.line m2 ⟨(put_false x2.2).1, x2.1⟩ hl)
    · exact h0.2.2.1 (.line m4 ⟨(put_false (put_false x4.2).1).1, (put_false x4.1).1⟩ hl)
  have chain : ∀ n A B, Draw L A B → emp E A B = n + 4 → False := by
    intro n
    induction n with
    | zero => exact last
    | succ n ih =>
      intro A B h e
      obtain ⟨x, hx, h'⟩ := h.step (emp_pos E (by omega))
      exact ih _ _ h' (by have := emp_put E hE hnd hx; omega)
  have hnL : ¬ L (fun _ => false) := by
    intro hl
    obtain ⟨x, _⟩ := List.exists_mem_of_length_pos (show 0 < E.length by omega)
    exact hW (.line x ⟨rfl, rfl⟩ (hL _ _ (fun _ h => by cases h) hl))
  refine chain (E.length - 4) _ _ ⟨hnL, hnL, hW, fun hl => hW (wins_of_lose hL hl)⟩ ?_
  have : (E.filter fun x => !(fun _ => false : α → Bool) x && !(fun _ => false : α → Bool) x) = E :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  unfold emp; rw [this]; omega

end AG5
