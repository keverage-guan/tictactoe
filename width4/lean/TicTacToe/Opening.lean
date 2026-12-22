import TicTacToe.Compress

/-!
# The opening strategy (Table 1) and the reduction to the 68 items
-/

namespace TicTacToe

universe u

def wd (a b c d : Fin 4) : Word := fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d

instance : DecidableEq Word := fun f g =>
  decidable_of_iff (∀ k, f k = g k) ⟨funext, fun h _ => h ▸ rfl⟩

/-- A row of Table 1: O's reply `p`, X's second move `x`, and the exceptional replies with the
third moves of X. -/
structure Row where
  p : Word
  x : Word
  E : List (Word × Word)

/-- The designated fibre of each symbol of `p`: the first one where `x` is `0`, or, if there is
none, the first one. -/
def Row.big (r : Row) (k : Fin 4) : Bool :=
  let same := (List.finRange 4).filter fun l => r.p l == r.p k
  some k == ((same.find? fun l => r.x l == 0) <|> same.head?)

def Row.item (r : Row) : Item := ⟨[r.x, wd 0 0 0 0], [r.p], r.E.map Prod.fst, r.big, 23⟩
def Row.item3 (r : Row) (e : Word × Word) : Item :=
  ⟨[e.2, r.x, wd 0 0 0 0], [e.1, r.p], [], fun _ => true, 22⟩

def r0001 : Row := ⟨wd 0 0 0 1, wd 3 0 0 0, [(wd 1 0 0 0, wd 0 0 3 0), (wd 2 0 0 0, wd 0 0 3 0)]⟩
def r0003 : Row := ⟨wd 0 0 0 3, wd 0 0 3 0,
  [(wd 0 0 1 0, wd 0 3 0 0), (wd 0 0 2 0, wd 0 3 0 0), (wd 3 3 3 0, wd 3 3 0 3)]⟩
def r0011 : Row := ⟨wd 0 0 1 1, wd 0 0 1 0, [(wd 0 0 2 0, wd 0 1 1 0), (wd 0 0 3 0, wd 0 1 1 0)]⟩
def r0012 : Row := ⟨wd 0 0 1 2, wd 3 0 0 0, [(wd 1 0 0 0, wd 0 0 0 3), (wd 2 0 0 0, wd 0 0 0 3)]⟩
def r0013 : Row := ⟨wd 0 0 1 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r0033 : Row := ⟨wd 0 0 3 3, wd 0 3 0 0, [(wd 0 1 0 0, wd 0 0 0 3), (wd 0 2 0 0, wd 0 0 0 3)]⟩
def r0111 : Row := ⟨wd 0 1 1 1, wd 3 0 0 0, [(wd 1 0 0 0, wd 0 0 0 3), (wd 2 0 0 0, wd 0 0 0 3)]⟩
def r0112 : Row := ⟨wd 0 1 1 2, wd 3 0 0 0, [(wd 1 0 0 0, wd 0 0 0 3), (wd 2 0 0 0, wd 0 0 0 3)]⟩
def r0113 : Row := ⟨wd 0 1 1 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r0123 : Row := ⟨wd 0 1 2 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r0133 : Row := ⟨wd 0 1 3 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r0333 : Row := ⟨wd 0 3 3 3, wd 3 0 0 0, [(wd 1 0 0 0, wd 0 0 0 3), (wd 2 0 0 0, wd 0 0 0 3)]⟩
def r1111 : Row := ⟨wd 1 1 1 1, wd 0 0 0 1,
  [(wd 0 0 0 2, wd 0 0 1 1), (wd 0 0 0 3, wd 0 0 1 1), (wd 1 1 1 2, wd 0 0 1 1),
   (wd 1 1 1 3, wd 0 0 1 1), (wd 3 3 3 3, wd 0 0 1 1)]⟩
def r1112 : Row := ⟨wd 1 1 1 2, wd 0 3 3 0, [(wd 0 1 1 0, wd 0 1 3 0), (wd 0 2 2 0, wd 0 0 3 0)]⟩
def r1113 : Row := ⟨wd 1 1 1 3, wd 0 0 0 3,
  [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0), (wd 1 1 1 1, wd 0 0 1 2)]⟩
def r1122 : Row := ⟨wd 1 1 2 2, wd 0 3 0 3, [(wd 0 1 0 1, wd 0 0 0 3), (wd 0 2 0 2, wd 0 0 0 3)]⟩
def r1123 : Row := ⟨wd 1 1 2 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r1133 : Row := ⟨wd 1 1 3 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r1233 : Row := ⟨wd 1 2 3 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r1333 : Row := ⟨wd 1 3 3 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩
def r3333 : Row := ⟨wd 3 3 3 3, wd 0 0 0 3, [(wd 0 0 0 1, wd 0 0 3 0), (wd 0 0 0 2, wd 0 0 3 0)]⟩

/-- Table 1. -/
def rows : List Row := [r0001, r0003, r0011, r0012, r0013, r0033, r0111, r0112, r0113, r0123,
  r0133, r0333, r1111, r1112, r1113, r1122, r1123, r1133, r1233, r1333, r3333]

/-- All computer-checked facts about a row. -/
def RowOK (r : Row) : Prop := ItemOK.{u} r.item ∧ ∀ e ∈ r.E, ItemOK.{u} (r.item3 e)

/-- The moves of X in the table are legal, there is always room for O, and every symbol of `p`
has a designated fibre. -/
def Row.legal (r : Row) : Bool :=
  r.x != wd 0 0 0 0 && r.x != r.p &&
  (allWords.any fun w => !([r.x, wd 0 0 0 0, r.p].contains w)) &&
  (r.E.all fun e => !([r.x, wd 0 0 0 0, e.1, r.p].contains e.2) &&
    allWords.any fun w => !([e.2, r.x, wd 0 0 0 0, e.1, r.p].contains w)) &&
  (List.finRange 4).all fun k => (List.finRange 4).any fun l => r.p l == r.p k && r.big l

theorem rows_legal : ∀ r ∈ rows, r.legal = true := by
  have : rows.all Row.legal = true := by native_decide
  exact List.all_eq_true.1 this

section
variable {I : Type u}

/-- Three stones contain no line. -/
theorem no_line3 (a b c : Cell I) : ¬ HasLine [a, b, c] := by
  rintro ⟨L, hL, h⟩
  obtain ⟨s, t, hst, hs, ht⟩ := two_left hL a b (· = c) fun t => by simpa using h t
  exact hst (hL.injective (hs.trans ht.symm))

theorem no_line2 (a b : Cell I) : ¬ HasLine [a, b] := fun h =>
  no_line3 a b b (h.mono fun c hc => by simp at hc ⊢; exact hc)

theorem lift_mem {μ : I → Fin 4} (hμ : ∀ k, ∃ i, μ i = k) {l : List Word} {w : Word} :
    lift μ w ∈ l.map (lift μ) ↔ w ∈ l := by
  constructor
  · intro h; obtain ⟨z, hz, e⟩ := List.mem_map.1 h; exact lift_injective hμ e ▸ hz
  · exact List.mem_map_of_mem

/-- X wins against `p₁ = μ^* p̂₁` when the fibres other than the designated ones are singletons. -/
theorem row_win {r : Row} (hr : RowOK.{u} r) (hl : r.legal = true) {μ : I → Fin 4}
    (hμ : ∀ k, ∃ i, μ i = k)
    (hbig : ∀ k, r.big k = false → ∀ i j, μ i = k → μ j = k → i = j) :
    XWins 24 [fun _ => 0] [lift μ r.p] := by
  have z0 : ∀ μ : I → Fin 4, (fun _ => 0 : Cell I) = lift μ (wd 0 0 0 0) := fun μ => by
    funext i; simp only [lift]; generalize μ i = k; revert k; decide
  simp only [Row.legal, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hl
  obtain ⟨⟨⟨⟨l1, l2⟩, ⟨w, _, l3⟩⟩, l4⟩, _⟩ := hl
  refine ⟨lift μ r.x, ?_, ?_, .inr ⟨⟨lift μ w, ?_, ?_⟩, fun y hyX hyO => ⟨no_line2 _ _, ?_⟩⟩⟩
  · rw [z0 μ, List.mem_singleton]; exact fun h => l1 (lift_injective hμ h)
  · rw [List.mem_singleton]; exact fun h => l2 (lift_injective hμ h)
  · rw [z0 μ]
    refine mt (lift_mem hμ (l := [r.x, wd 0 0 0 0])).1 fun h => l3 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
  · refine mt (lift_mem hμ (l := [r.p])).1 fun h => l3 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
  · rw [z0 μ] at hyX ⊢
    rcases hr.1 μ hμ hbig y hyX hyO with h | ⟨e, he, μ', hμ', hw, rfl⟩
    · exact h
    · obtain ⟨⟨e, x3⟩, he', rfl⟩ := List.mem_map.1 he
      obtain ⟨m1, w', _, m2⟩ := l4 _ he'
      have hx : lift μ r.x = lift μ' r.x := (hw _ (by simp [Row.item])).symm
      have hp : lift μ r.p = lift μ' r.p := (hw _ (by simp [Row.item])).symm
      rw [← z0 μ, z0 μ', hx, hp]
      refine ⟨lift μ' x3, ?_, ?_, .inr ⟨⟨lift μ' w', ?_, ?_⟩,
        fun y hyX hyO => ⟨no_line3 _ _ _, ?_⟩⟩⟩
      · refine mt (lift_mem hμ' (l := [r.x, wd 0 0 0 0])).1 fun h => m1 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
      · refine mt (lift_mem hμ' (l := [e, r.p])).1 fun h => m1 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
      · refine mt (lift_mem hμ' (l := [x3, r.x, wd 0 0 0 0])).1 fun h => m2 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
      · refine mt (lift_mem hμ' (l := [e, r.p])).1 fun h => m2 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind
      · rcases hr.2 _ he' μ' hμ' (by simp [Row.item3]) y hyX hyO with h | ⟨_, h, _⟩
        · exact h
        · simp [Row.item3] at h

/-! ### The symmetry `1 ↔ 2` -/

def sw (t : Fin 4) : Fin 4 := match t with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
theorem sw_sw (t : Fin 4) : sw (sw t) = t := by revert t; decide
theorem sw_rev (t : Fin 4) : sw (Fin.rev t) = Fin.rev (sw t) := by revert t; decide

def swc (c : Cell I) : Cell I := fun i => sw (c i)
theorem swc_swc (c : Cell I) : swc (swc c) = c := funext fun _ => sw_sw _

theorem hasLine_sw {S : List (Cell I)} (h : HasLine (S.map swc)) : HasLine S := by
  obtain ⟨L, hL, hS⟩ := h
  refine ⟨fun t => swc (L (sw t)), ⟨fun i => ?_, ?_⟩, fun t => ?_⟩
  · rcases hL.1 i with h | h | ⟨c, h⟩
    · exact .inl fun t => by simp [swc, h, sw_sw]
    · exact .inr (.inl fun t => by simp [swc, h, sw_rev, sw_sw])
    · exact .inr (.inr ⟨sw c, fun t => by simp [swc, h]⟩)
  · obtain ⟨i, h | h⟩ := hL.2
    · exact ⟨i, .inl fun t => by simp [swc, h, sw_sw]⟩
    · exact ⟨i, .inr fun t => by simp [swc, h, sw_rev, sw_sw]⟩
  · obtain ⟨c, hc, e⟩ := List.mem_map.1 (hS (sw t))
    show swc (L (sw t)) ∈ S
    rw [← e, swc_swc]; exact hc

theorem hasLine_sw' {S : List (Cell I)} (h : HasLine S) : HasLine (S.map swc) := by
  refine hasLine_sw ?_
  simpa [Function.comp_def, swc_swc] using h

theorem mem_sw {S : List (Cell I)} {c : Cell I} : c ∈ S.map swc ↔ swc c ∈ S := by
  constructor
  · intro h; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h; rwa [swc_swc]
  · intro h; exact List.mem_map.2 ⟨_, h, swc_swc c⟩

theorem xwins_sw : ∀ (n : Nat) (X O : List (Cell I)), XWins n (X.map swc) (O.map swc) → XWins n X O
  | 0, _, _, h => h
  | n + 1, X, O, ⟨x, hX, hO, h⟩ => by
    have e : x :: X.map swc = (swc x :: X).map swc := by simp [swc_swc]
    refine ⟨swc x, mt mem_sw.2 hX, mt mem_sw.2 hO, ?_⟩
    rw [e] at h
    refine h.imp hasLine_sw fun ⟨⟨y, y1, y2⟩, h⟩ =>
      ⟨⟨swc y, mt mem_sw.2 y1, mt mem_sw.2 y2⟩, fun y hyX hyO => ?_⟩
    have := h (swc y) (by rw [mem_sw, swc_swc]; exact hyX) (by rw [mem_sw, swc_swc]; exact hyO)
    exact ⟨fun h => this.1 (by simpa using hasLine_sw' h), xwins_sw n _ _ (by simpa using this.2)⟩

/-! ### Choosing the four fibres -/

def Inj4 {α : Type u} (j : Fin 4 → α) : Prop := ∀ a b, j a = j b → a = b

theorem exists_not_mem {e : Fin 4 → I} (he : Inj4 e) {l : List I} (hl : l.length ≤ 3) :
    ∃ k, e k ∉ l := by
  apply Classical.byContradiction
  intro H
  have h : ∀ k, e k ∈ l := fun k => Classical.byContradiction fun h => H ⟨k, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have n01 := mt (he 0 1) (by decide); have n02 := mt (he 0 2) (by decide)
  have n03 := mt (he 0 3) (by decide); have n12 := mt (he 1 2) (by decide)
  have n13 := mt (he 1 3) (by decide); have n23 := mt (he 2 3) (by decide)
  match l, hl with
  | [], _ => simp at h0
  | [a], _ => simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1; grind
  | [a, b], _ => simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2; grind
  | [a, b, c], _ => simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3; grind

theorem extend {e : Fin 4 → I} (he : Inj4 e) : ∀ (d : Nat) (l : List I), l.Nodup →
    l.length + d = 4 → ∃ l' : List I, l'.Nodup ∧ l'.length = 4 ∧ ∀ x ∈ l, x ∈ l'
  | 0, l, hn, hl => ⟨l, hn, hl, fun _ h => h⟩
  | d + 1, l, hn, hl => by
    obtain ⟨k, hk⟩ := exists_not_mem he (l := l) (by omega)
    obtain ⟨l', h1, h2, h3⟩ := extend he d (e k :: l) (List.nodup_cons.2 ⟨hk, hn⟩)
      (by simp; omega)
    exact ⟨l', h1, h2, fun x hx => h3 x (by simp [hx])⟩

theorem exists_reps {e : Fin 4 → I} (he : Inj4 e) (p : Cell I) :
    ∃ j : Fin 4 → I, Inj4 j ∧ ∀ i, ∃ k, p (j k) = p i := by
  have : ∀ n, n ≤ 4 → ∃ l : List I, l.Nodup ∧ l.length ≤ n ∧
      ∀ i, (p i).1 < n → ∃ x ∈ l, p x = p i := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
      by_cases h : ∃ i, (p i).1 = n ∧ i ∉ l
      · obtain ⟨i, hi, hil⟩ := h
        refine ⟨i :: l, List.nodup_cons.2 ⟨hil, h1⟩, by simp; omega, fun i' hi' => ?_⟩
        by_cases h : (p i').1 = n
        · exact ⟨i, by simp, Fin.ext (hi.trans h.symm)⟩
        · obtain ⟨x, hx, e⟩ := h3 i' (by omega)
          exact ⟨x, by simp [hx], e⟩
      · refine ⟨l, h1, by omega, fun i' hi' => ?_⟩
        by_cases h' : (p i').1 = n
        · exact ⟨i', Classical.byContradiction fun hc => h ⟨i', h', hc⟩, rfl⟩
        · exact h3 i' (by omega)
  obtain ⟨l, h1, h2, h3⟩ := this 4 (by omega)
  obtain ⟨l', g1, g2, g3⟩ := extend he (4 - l.length) l h1 (by omega)
  refine ⟨fun k => l'[k.1]'(by omega), fun a b hab => ?_, fun i => ?_⟩
  · have := nodup_inj' g1 (i := ⟨a.1, by omega⟩) (j := ⟨b.1, by omega⟩) hab
    exact Fin.ext (by simpa using this)
  · obtain ⟨x, hx, e⟩ := h3 i (p i).2
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (g3 x hx)
    exact ⟨⟨n, by omega⟩, e⟩
where
  nodup_inj' {l : List I} (h : l.Nodup) {i j : Fin l.length} (e : l[i] = l[j]) : i = j := by
    have h' := List.pairwise_iff_getElem.1 h
    rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
    · exact absurd e (h' _ _ _ _ hij)
    · exact Fin.ext hij
    · exact absurd e.symm (h' _ _ _ _ hij)

/-- Up to the order of the fibres and the symmetry `1 ↔ 2`, every reply is in the table. -/
def classified (w : Word) : Bool :=
  w == wd 0 0 0 0 || rows.any fun r => allWords.any fun π =>
    ((List.finRange 4).all fun a => (List.finRange 4).all fun b => π a != π b || a == b) &&
      (((List.finRange 4).all fun k => w (π k) == r.p k) ||
        ((List.finRange 4).all fun k => w (π k) == sw (r.p k)))

theorem all_classified (w : Word) : classified w = true := by
  have : allWords.all classified = true := by native_decide
  exact List.all_eq_true.1 this w (mem_allWords w)

/-- X wins against any reply whose values at four distinct representatives are a row of the
table. -/
theorem win_of_reps {r : Row} (hr : RowOK.{u} r) (hl : r.legal = true) {j : Fin 4 → I}
    (hj : Inj4 j) {p : Cell I} (hp : ∀ i, ∃ k, p (j k) = p i) (hw : ∀ k, p (j k) = r.p k) :
    XWins 24 [fun _ => 0] [p] := by
  classical
  have hb : ∀ i, ∃ l, r.p l = p i ∧ r.big l = true := by
    intro i
    obtain ⟨k, hk⟩ := hp i
    simp only [Row.legal, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hl
    obtain ⟨l, _, h1, h2⟩ := hl.2 k (List.mem_finRange k)
    exact ⟨l, by rw [h1, ← hw, hk], h2⟩
  let μ : I → Fin 4 := fun i =>
    if h : ∃ k, j k = i then Classical.choose h else Classical.choose (hb i)
  have μj : ∀ k, μ (j k) = k := fun k => by
    have h : ∃ k', j k' = j k := ⟨k, rfl⟩
    simp only [μ, dif_pos h]
    exact hj _ _ (Classical.choose_spec h)
  have hpμ : p = lift μ r.p := by
    funext i
    by_cases h : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := h
      simp only [lift, μj, hw]
    · simp only [lift, μ, dif_neg h]
      exact (Classical.choose_spec (hb i)).1.symm
  rw [hpμ]
  refine row_win hr hl (fun k => ⟨j k, μj k⟩) fun k hk => ?_
  have : ∀ i, μ i = k → i = j k := by
    intro i hi
    by_cases h : ∃ k', j k' = i
    · obtain ⟨k', rfl⟩ := h
      rw [μj] at hi; rw [hi]
    · simp only [μ, dif_neg h] at hi
      have := (Classical.choose_spec (hb i)).2
      rw [hi, hk] at this
      exact absurd this (by simp)
  intro i i' hi hi'
  rw [this i hi, this i' hi']

/-- Theorem 1.1, given the 68 items. -/
theorem xwins_of_rows (hrows : ∀ r ∈ rows, RowOK.{u} r) {e : Fin 4 → I} (he : Inj4 e) :
    XWins 25 ([] : List (Cell I)) [] := by
  refine ⟨fun _ => 0, by simp, by simp, .inr ⟨⟨fun _ => 1, ?_, by simp⟩,
    fun p hp _ => ⟨fun h => no_line2 p p (h.mono fun c hc => by simpa using hc), ?_⟩⟩⟩
  · simp only [List.mem_singleton]
    intro h; exact absurd (congrFun h (e 0)) (by decide)
  · obtain ⟨j, hj, hpj⟩ := exists_reps he p
    have hc := all_classified fun k => p (j k)
    simp only [classified, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true, bne_iff_ne, List.mem_finRange, true_implies] at hc
    rcases hc with hc | ⟨r, hr, π, _, hπ, hc⟩
    · exfalso
      refine hp (List.mem_singleton.2 (funext fun i => ?_))
      obtain ⟨k, hk⟩ := hpj i
      have h0 : p (j k) = wd 0 0 0 0 k := congrFun hc k
      rw [← hk, h0]; clear hk h0; revert k; decide
    · have πinj : Inj4 π := fun a b hab => (hπ a b).resolve_left fun h => h hab
      have hj' : Inj4 fun k => j (π k) := fun a b hab => πinj _ _ (hj _ _ hab)
      have πsurj : ∀ k, ∃ a, π a = k := by
        intro k
        apply Classical.byContradiction
        intro H
        have h : ∀ a, π a ≠ k := fun a ha => H ⟨a, ha⟩
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        have n01 := mt (πinj 0 1) (by decide); have n02 := mt (πinj 0 2) (by decide)
        have n03 := mt (πinj 0 3) (by decide); have n12 := mt (πinj 1 2) (by decide)
        have n13 := mt (πinj 1 3) (by decide); have n23 := mt (πinj 2 3) (by decide)
        generalize π 0 = a at *; generalize π 1 = b at *
        generalize π 2 = c at *; generalize π 3 = d at *
        omega
      have hpj' : ∀ i, ∃ k, p (j (π k)) = p i := fun i => by
        obtain ⟨k, hk⟩ := hpj i
        obtain ⟨a, rfl⟩ := πsurj k
        exact ⟨a, hk⟩
      rcases hc with hc | hc
      · exact win_of_reps (hrows r hr) (rows_legal r hr) hj' hpj' hc
      · refine xwins_sw _ _ _ ?_
        have : XWins 24 [fun _ => 0] [swc p] :=
          win_of_reps (hrows r hr) (rows_legal r hr) hj'
            (fun i => by obtain ⟨k, hk⟩ := hpj' i; exact ⟨k, by simp [swc, hk]⟩)
            (fun k => by simp [swc, hc, sw_sw])
        exact this

end

end TicTacToe
