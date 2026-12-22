import TicTacToe.Checker

/-!
# Soundness of the tree checker

If `tree` accepts, the position lies in `𝒲` (`tree_sound`).
-/

namespace TicTacToe

variable {m : Nat}

abbrev Valid (m : Nat) (l : List UInt16) : Prop := ∀ c ∈ l, valid m c = true

theorem mem_dec (hm : m ≤ 8) {l : List UInt16} (hl : Valid m l) {c : UInt16}
    (hc : valid m c = true) : dec m c ∈ l.map (dec m) ↔ c ∈ l := by
  constructor
  · intro h
    obtain ⟨d, hd, e⟩ := List.mem_map.1 h
    exact dec_inj hm (hl d hd) hc e ▸ hd
  · exact List.mem_map_of_mem

theorem Valid.cons {l : List UInt16} (hl : Valid m l) {c : UInt16} (hc : valid m c = true) :
    Valid m (c :: l) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact hl d hd

theorem p_ne {a b : UInt16} (h : mask a b ≠ 0) :
    p1 a (mask a b) ≠ p2 a (mask a b) ∧ p1 a (mask a b) ≠ p3 a (mask a b) ∧
      p2 a (mask a b) ≠ p3 a (mask a b) := pts_ne _ _ (mask_low a b) h

theorem safe_sound (hm : m ≤ 8) {X O : List UInt16} (hX : Valid m X) (hO : Valid m O)
    (h : safe X O = true) : Safe (X.map (dec m)) (O.map (dec m)) := by
  rintro c hcX hcO ⟨L, hL, hc⟩
  obtain ⟨s, t, hst, hs, ht⟩ := two_left hL c c (· ∈ O.map (dec m)) fun t => by
    rcases List.mem_cons.1 (hc t) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  obtain ⟨a, haO, ha⟩ := List.mem_map.1 hs
  obtain ⟨b, hbO, hb⟩ := List.mem_map.1 ht
  obtain ⟨hM, ⟨u1, h1⟩, ⟨u2, h2⟩, ⟨u3, h3⟩, -⟩ :=
    line_mask hm hL hst (hO a haO) (hO b hbO) ha.symm hb.symm
  obtain ⟨v1, v2, v3⟩ := valid_pts hm (hO a haO) (hO b hbO)
  obtain ⟨n12, n13, n23⟩ := p_ne hM
  have hok := List.all_eq_true.1 (List.all_eq_true.1 h a haO) b hbO
  have fO : ∀ p u, valid m p = true → L u = dec m p → p ∉ O → c = dec m p := by
    intro p u hp hu hpO
    rcases List.mem_cons.1 (hc u) with h | h
    · exact h.symm.trans hu
    · exact absurd ((mem_dec hm hO hp).1 (hu ▸ h)) hpO
  have fX : ∀ p u, valid m p = true → L u = dec m p → p ∉ O → p ∉ X := by
    intro p u hp hu hpO hpX
    exact hcX (fO p u hp hu hpO ▸ (mem_dec hm hX hp).2 hpX)
  have f2 : ∀ p q u v, valid m p = true → valid m q = true → L u = dec m p → L v = dec m q →
      p ∉ O → q ∉ O → p = q := fun p q u v hp hq hu hv hpO hqO =>
    dec_inj hm hp hq ((fO p u hp hu hpO).symm.trans (fO q v hq hv hqO))
  simp only [lineOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.contains_iff_mem, ← Bool.not_eq_true] at hok
  rcases hok with hok | (((((⟨x, y⟩ | ⟨x, y⟩) | ⟨x, y⟩) | ⟨x, y⟩) | ⟨x, y⟩) | ⟨x, y⟩)
  · exact hM hok
  · exact n12 (f2 _ _ _ _ v1 v2 h1 h2 x y)
  · exact n13 (f2 _ _ _ _ v1 v3 h1 h3 x y)
  · exact n23 (f2 _ _ _ _ v2 v3 h2 h3 x y)
  · exact fX _ _ v1 h1 x y
  · exact fX _ _ v2 h2 x y
  · exact fX _ _ v3 h3 x y

theorem winCell_sound (hm : m ≤ 8) {X O : List UInt16} (hX : Valid m X) (hO : Valid m O)
    {c : UInt16} (hc : valid m c = true) (h : winCell X O c = true) :
    WinCell (X.map (dec m)) (O.map (dec m)) (dec m c) := by
  simp only [winCell, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨h1, h2⟩, a, ha, ⟨⟨hM, q1⟩, q2⟩, q3⟩ := h
  refine ⟨fun h => h1 ((mem_dec hm hX hc).1 h), fun h => h2 ((mem_dec hm hO hc).1 h), ?_⟩
  obtain ⟨L, hL, hu⟩ := mask_line hm hc (hX a ha) hM
  refine ⟨L, hL, fun u => ?_⟩
  rcases hu u with e | e | e | e <;> rw [e]
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem q1)
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem q2)
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem q3)

/-! ### Forced wins, possibly after an extra non-critical stone `z` of O -/

/-- `O'` is `O` or `O` with the stone `z` added. -/
def Extra (z : Option (Cell (Fin m))) (O O' : List (Cell (Fin m))) : Prop :=
  ∀ c, c ∈ O' ↔ some c = z ∨ c ∈ O

/-- `z` lies on no line through two stones in `O`. -/
def Off (z : Option (Cell (Fin m))) (O : List (Cell (Fin m))) : Prop :=
  ∀ L : Fin 4 → Cell (Fin m), IsLine L → ∀ s t, s ≠ t → L s ∈ O → L t ∈ O → ∀ u, some (L u) ≠ z

theorem Safe.extra {z : Option (Cell (Fin m))} {X O O' : List (Cell (Fin m))} (h : Safe X O)
    (hE : Extra z O O') (hz : Off z O) : Safe X O' := by
  rintro c hcX hcO ⟨L, hL, hc⟩
  have hcO1 : c ∉ O := fun h => hcO ((hE c).2 (.inr h))
  have hc' : ∀ t, L t = c ∨ some (L t) = z ∨ L t ∈ O := fun t => by
    rcases List.mem_cons.1 (hc t) with h | h
    · exact .inl h
    · exact .inr ((hE _).1 h)
  obtain ⟨s, t, hst, hs, ht⟩ : ∃ s t, s ≠ t ∧ L s ∈ O ∧ L t ∈ O := by
    cases z with
    | none => exact two_left hL c c _ fun t => (hc' t).imp_right fun h => .inr (h.resolve_left (by simp))
    | some z => exact two_left hL c z _ fun t => by simpa using hc' t
  refine h c hcX hcO1 ⟨L, hL, fun u => ?_⟩
  rcases hc' u with h | h | h
  · exact List.mem_cons.2 (.inl h)
  · exact absurd h (hz L hL s t hst hs ht u)
  · exact List.mem_cons.2 (.inr h)

theorem WinCell.extra {z : Option (Cell (Fin m))} {X O O' : List (Cell (Fin m))}
    {c : Cell (Fin m)} (h : WinCell X O c) (hE : Extra z O O') (hz : some c ≠ z) :
    WinCell X O' c :=
  ⟨h.1, fun hc => ((hE c).1 hc).elim hz h.2.1, h.2.2⟩

theorem Off.mono {z : Option (Cell (Fin m))} {O O' : List (Cell (Fin m))} (h : Off z O')
    (hO : ∀ c ∈ O, c ∈ O') : Off z O :=
  fun L hL s t hst hs ht => h L hL s t hst (hO _ hs) (hO _ ht)

theorem forced_sound (hm : m ≤ 8) (z : Option (Cell (Fin m))) : ∀ (n : Nat) (X O s : List UInt16)
    (O' : List (Cell (Fin m))), Valid m X → Valid m O → Valid m s → forced n X O s = true →
    Extra z (O.map (dec m)) O' → (∀ c ∈ s, some (dec m c) ≠ z) →
    Off z ((replies s ++ O).map (dec m)) → Forced n (X.map (dec m)) O' := by
  intro n
  induction n with
  | zero => intro X O s O' _ _ _ h; simp [forced] at h
  | succ n ih =>
    intro X O s O' hX hO hs h hE hzs hoff
    match s, hs, h, hzs, hoff with
    | [], _, h, _, _ => simp [forced] at h
    | [_], _, h, _, _ => simp [forced] at h
    | x :: o :: s, hs, h, hzs, hoff =>
      have vx : valid m x = true := hs x (by simp)
      have vo : valid m o = true := hs o (by simp)
      have hX' := Valid.cons hX vx
      have zx := hzs x (by simp)
      have zo := hzs o (by simp)
      have offO : Off z (O.map (dec m)) := hoff.mono fun c hc => by
        rw [List.map_append]; exact List.mem_append_right _ hc
      unfold forced at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have a1 : dec m x ∉ X.map (dec m) := fun h => h1 ((mem_dec hm hX vx).1 h)
      have a2 : dec m x ∉ O' := fun h =>
        ((hE _).1 h).elim zx fun h => h2 ((mem_dec hm hO vx).1 h)
      have a3 : Safe (dec m x :: X.map (dec m)) O' := (safe_sound hm hX' hO h3).extra hE offO
      have a4 : WinCell (dec m x :: X.map (dec m)) O' (dec m o) :=
        (winCell_sound hm hX' hO vo h4).extra hE zo
      have step : forced n (x :: X) (o :: O) s = true → replies (x :: o :: s) = o :: replies s →
          Forced (n + 1) (X.map (dec m)) O' := by
        intro hf hr
        refine .step (dec m x) (dec m o) a1 a2 a3 a4 ?_
        refine ih (x :: X) (o :: O) s (dec m o :: O') hX' (hO.cons vo)
          (fun c hc => hs c (by simp [hc])) hf (fun c => ?_) (fun c hc => hzs c (by simp [hc])) ?_
        · simp only [List.map_cons, List.mem_cons, hE c]; grind
        · refine hoff.mono fun c hc => ?_
          rw [hr]
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons,
            List.cons_append] at hc ⊢
          grind
      match s, hs, h5, hzs, step with
      | [b], hs, h5, hzs, _ =>
        have vb : valid m b = true := hs b (by simp)
        simp only [Bool.and_eq_true, bne_iff_ne] at h5
        obtain ⟨⟨hn, hob⟩, h6⟩ := h5
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact .last (dec m x) (dec m o) (dec m b) a1 a2 a3 (fun e => hob (dec_inj hm vo vb e)) a4
          ((winCell_sound hm hX' hO vb h6).extra hE (hzs b (by simp)))
      | [], _, h5, _, step => exact step h5 rfl
      | _ :: _ :: _, _, h5, _, step => exact step h5 rfl

theorem forced_sound' (hm : m ≤ 8) {n : Nat} {X O s : List UInt16} (hX : Valid m X)
    (hO : Valid m O) (hs : Valid m s) (h : forced n X O s = true) :
    Forced n (X.map (dec m)) (O.map (dec m)) :=
  forced_sound hm none n X O s _ hX hO hs h (fun c => by simp) (by simp)
    (fun _ _ _ _ _ _ _ _ => by simp)

theorem valid_replies : ∀ {s : List UInt16}, Valid m s → Valid m (replies s)
  | [], _ => by simp [replies, Valid]
  | [_], _ => by simp [replies, Valid]
  | [_, o], h => by simpa [replies, Valid] using h o (by simp)
  | [_, _, _], _ => by simp [replies, Valid]
  | x :: o :: c :: d :: s, h => by
    have ih := valid_replies (s := c :: d :: s) fun e he => h e (by
      simp only [List.mem_cons] at he ⊢; exact .inr (.inr he))
    have : replies (x :: o :: c :: d :: s) = o :: replies (c :: d :: s) := rfl
    rw [this]
    exact Valid.cons ih (h o (by simp))

/-- Lemma 5.2: a reply `z` that is not critical does not disturb the reserve forced win. -/
theorem off_of_not_crit (hm : m ≤ 8) {O s : List UInt16} (hO : Valid m O) (hs : Valid m s)
    {z : UInt16} (hz : valid m z = true) (hzO : z ∉ O) (hzc : z ∉ crit O s) :
    (∀ c ∈ s, some (dec m c) ≠ some (dec m z)) ∧
      Off (some (dec m z)) ((replies s ++ O).map (dec m)) := by
  have hos : Valid m (replies s ++ O) := fun c hc => (List.mem_append.1 hc).elim
    (valid_replies hs c) (hO c)
  have rs : ∀ {s : List UInt16} {c}, c ∈ replies s → c ∈ s := by
    intro s
    induction s using replies.induct with
    | case1 => simp [replies]
    | case2 x o s hs ih =>
      intro c hc
      have : replies (x :: o :: s) = o :: replies s := by
        cases s with
        | nil => rfl
        | cons a s => cases s with
          | nil => exact absurd rfl (hs a)
          | cons => rfl
      rw [this] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · simp [ih hc]
    | case3 s h =>
      intro c hc
      match s, h, hc with
      | [], _, hc => simp [replies] at hc
      | [_], _, hc => simp [replies] at hc
      | x :: o :: s, h, _ => exact absurd rfl (h x o s)
  simp only [crit, List.mem_append, not_or] at hzc
  obtain ⟨hzs, hzl⟩ := hzc
  refine ⟨fun c hc e => hzs (dec_inj hm (hs c hc) hz (Option.some.inj e) ▸ hc), ?_⟩
  have hzos : z ∉ replies s ++ O := fun h =>
    (List.mem_append.1 h).elim (fun h => hzs (rs h)) hzO
  -- wlog `a < b`
  have key : ∀ L : Fin 4 → Cell (Fin m), IsLine L → ∀ s' t, s' ≠ t → ∀ a b, a ∈ replies s ++ O →
      b ∈ replies s ++ O → dec m a = L s' → dec m b = L t → a < b → ∀ u, L u ≠ dec m z := by
    intro L hL s' t hst a b ha hb ea eb hab u hu
    obtain ⟨hM, -, -, -, h⟩ := line_mask hm hL hst (hos a ha) (hos b hb) ea.symm eb.symm
    obtain ⟨v1, v2, v3⟩ := valid_pts hm (hos a ha) (hos b hb)
    refine hzl (List.mem_flatMap.2 ⟨a, List.mem_append.1 ha |> List.mem_append.2,
      List.mem_flatMap.2 ⟨b, hb, ?_⟩⟩)
    simp only [hab, if_true, beq_iff_eq, hM, if_false, List.mem_cons, List.not_mem_nil, or_false]
    rcases h u with e | e | e | e
    · exact absurd (dec_inj hm (hos a ha) hz (e.symm.trans hu) ▸ ha) hzos
    · exact .inl (dec_inj hm hz v1 (hu.symm.trans e))
    · exact .inr (.inl (dec_inj hm hz v2 (hu.symm.trans e)))
    · exact .inr (.inr (dec_inj hm hz v3 (hu.symm.trans e)))
  intro L hL s' t hst hs' ht u hu
  obtain ⟨a, ha, ea⟩ := List.mem_map.1 hs'
  obtain ⟨b, hb, eb⟩ := List.mem_map.1 ht
  have hab : a ≠ b := fun h => hst (hL.injective (by rw [← ea, ← eb, h]))
  rcases (show a < b ∨ b < a by bv_decide) with h | h
  · exact key L hL s' t hst a b ha hb ea eb h u (Option.some.inj hu)
  · exact key L hL t s' (Ne.symm hst) b a hb ha eb ea h u (Option.some.inj hu)

/-! ### Trees -/

theorem group_sound {A : Stream} {rec : List UInt16 → Nat → Option Nat} {O : List UInt16} {j : Nat}
    {P : List UInt16 → Prop}
    (hrec : ∀ z i e, valid m z = true → rec (z :: O) i = some e → P (z :: O)) :
    ∀ k i e seen r, (∀ z ∈ seen, P (z :: O)) → group A m rec O j k i e seen = some r →
      ∀ z ∈ r.2, P (z :: O) := by
  intro k
  induction k with
  | zero => intro i e seen r h hr; simp only [group, Option.some.injEq] at hr; subst hr; exact h
  | succ k ih =>
    intro i e seen r h hr
    simp only [group] at hr
    split at hr
    · rename_i hv
      split at hr
      · rename_i e' he
        refine ih _ _ _ _ (fun z hz => ?_) hr
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hrec _ _ _ hv he
        · exact h z hz
      · simp at hr
    · simp at hr

theorem groups_sound {A : Stream} {rec : List UInt16 → Nat → Option Nat} {O : List UInt16}
    {P : List UInt16 → Prop}
    (hrec : ∀ z i e, valid m z = true → rec (z :: O) i = some e → P (z :: O)) :
    ∀ g i seen r, (∀ z ∈ seen, P (z :: O)) → groups A m rec O g i seen = some r →
      ∀ z ∈ r.2, P (z :: O) := by
  intro g
  induction g with
  | zero => intro i seen r h hr; simp only [groups, Option.some.injEq] at hr; subst hr; exact h
  | succ g ih =>
    intro i seen r h hr
    simp only [groups] at hr
    split at hr
    · rename_i e seen' he
      exact ih _ _ _ (group_sound hrec _ _ _ _ _ h he) hr
    · simp at hr

/-- The tree checker is sound. -/
theorem tree_sound (hm : m ≤ 8) (A : Stream) : ∀ (n : Nat) (X O : List UInt16) (i e : Nat),
    Valid m X → Valid m O → tree A m n X O i = some e → W n (X.map (dec m)) (O.map (dec m)) := by
  intro n
  induction n with
  | zero => intro X O i e _ _ h; simp [tree] at h
  | succ n ih =>
    intro X O i e hX hO h
    unfold tree at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hf
        rw [Bool.and_eq_true, List.all_eq_true] at hf
        exact .forced (forced_sound' hm hX hO hf.1 hf.2)
      · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · rename_i hy
        simp only [Bool.not_eq_true', Bool.and_eq_true, ← Bool.not_eq_true,
          List.contains_iff_mem, Classical.not_not] at hy
        obtain ⟨⟨⟨vy, y1⟩, y2⟩, y3⟩ := hy
        generalize A.getD (i + 1) 0 = y at *
        have hX' := Valid.cons hX vy
        have b1 : dec m y ∉ X.map (dec m) := fun h => y1 ((mem_dec hm hX vy).1 h)
        have b2 : dec m y ∉ O.map (dec m) := fun h => y2 ((mem_dec hm hO vy).1 h)
        have b3 := safe_sound hm hX' hO y3
        split at h
        · split at h
          · rename_i he
            rw [Bool.and_eq_true] at he
            exact .single (dec m y) (dec m _) b1 b2 b3 (winCell_sound hm hX' hO he.1 he.2)
              (ih _ _ _ _ hX' (hO.cons he.1) h)
          · simp at h
        · split at h
          · simp at h
          · rename_i hf
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
              List.all_eq_true] at hf
            generalize readSeq A (A.getD (i + 3) 0).toNat (i + 4) = s at *
            obtain ⟨vs, hf⟩ := hf
            split at h
            · simp at h
            · rename_i e' seen hg
              split at h
              · rename_i hc
                have hseen := groups_sound (m := m)
                  (P := fun O' => W n ((y :: X).map (dec m)) (O'.map (dec m)))
                  (fun z i e vz hr => ih _ _ _ _ hX' (hO.cons vz) hr) _ _ _ _ (by simp) hg
                refine .pass (dec m y) b1 b2 b3 (forced_sound' hm hX' hO vs hf) fun z' z1 z2 => ?_
                obtain ⟨z, vz, rfl⟩ := dec_surj hm z'
                have z1' : z ∉ y :: X := fun h => z1 (List.mem_map_of_mem (f := dec m) h)
                have z2' : z ∉ O := fun h => z2 (List.mem_map_of_mem h)
                by_cases hzc : z ∈ crit O s
                · have := List.all_eq_true.1 hc z hzc
                  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
                  rcases this with ((h | h) | h) | h
                  · exact absurd h z1'
                  · exact absurd h z2'
                  · exact hseen z h
                  · exact .forced (forced_sound' hm hX' (hO.cons vz) vs h)
                · obtain ⟨c1, c2⟩ := off_of_not_crit hm hO vs vz z2' hzc
                  exact .forced (forced_sound hm (some (dec m z)) n (y :: X) O s _ hX' hO vs hf
                    (fun c => by simp) c1 c2)
              · simp at h

end TicTacToe
