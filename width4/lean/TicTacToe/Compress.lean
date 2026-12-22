import TicTacToe.Sound

/-!
# Compression (Section 4 of the paper) and the check of one item

A quadruple `V = (V₁, …, V₄)` of subsets of `Q` is a 16-bit mask: bit `4k + v` says `v ∈ V_k`.
-/

namespace TicTacToe

universe u

abbrev Word := Cell (Fin 4)

def bit (V : UInt16) (k v : Fin 4) : Bool := V.toNat.testBit (4 * k.1 + v.1)

def pairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun k => (List.finRange 4).map fun v => (k, v)

theorem mem_pairs (p : Fin 4 × Fin 4) : p ∈ pairs := by
  obtain ⟨k, v⟩ := p; revert k v; decide

/-- The index set `K(V)`, as a list of columns `(k, v)` with `v ∈ V_k`. -/
def cols (V : UInt16) : List (Fin 4 × Fin 4) := pairs.filter fun p => bit V p.1 p.2

theorem mem_cols {V : UInt16} {p : Fin 4 × Fin 4} : p ∈ cols V ↔ bit V p.1 p.2 = true := by
  simp [cols, mem_pairs]

theorem cols_nodup (V : UInt16) : (cols V).Nodup :=
  List.Pairwise.filter _ (by decide : pairs.Nodup)

theorem nodup_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Fin l.length}
    (e : l[i] = l[j]) : i = j := by
  have h' := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
  · exact absurd e (h' _ _ _ _ hij)
  · exact Fin.ext hij
  · exact absurd e.symm (h' _ _ _ _ hij)

/-- Code of `π_V^* z`. -/
def liftCode (cs : List (Fin 4 × Fin 4)) (z : Word) : UInt16 := pack (cs.map fun p => U (z p.1))
/-- Code of `ρ_V`. -/
def rho (cs : List (Fin 4 × Fin 4)) : UInt16 := pack (cs.map fun p => U p.2)

theorem dec_pack_map (cs : List (Fin 4 × Fin 4)) (h : cs.length ≤ 8) (f : Fin 4 × Fin 4 → Fin 4) :
    valid cs.length (pack (cs.map fun p => U (f p))) = true ∧
      dec cs.length (pack (cs.map fun p => U (f p))) = fun i => f cs[i] := by
  have hd : ∀ d ∈ cs.map fun p => U (f p), d < 4 := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hd
    exact U_lt _
  constructor
  · simpa using valid_pack _ hd (by simpa using h)
  · refine dec_eq_iff.2 fun i => ?_
    rw [dig_pack _ hd (by simpa using h) _ (by omega)]
    simp [List.getD]

section
variable {I : Type u} {μ : I → Fin 4} {q : Cell I}

/-- `V` is the pattern of the reply `q` relative to `μ`. -/
def Pattern (μ : I → Fin 4) (q : Cell I) (V : UInt16) : Prop :=
  ∀ k v, bit V k v = true ↔ ∃ i, μ i = k ∧ q i = v

theorem exists_pattern (μ : I → Fin 4) (q : Cell I) : ∃ V, Pattern μ q V := by
  classical
  have build : ∀ (l : List (Fin 4 × Fin 4)), ∃ V : UInt16, ∀ k v, bit V k v = true ↔
      ((k, v) ∈ l ∧ ∃ i, μ i = k ∧ q i = v) := by
    intro l
    induction l with
    | nil => exact ⟨0, fun k v => by simp [bit]⟩
    | cons p l ih =>
      obtain ⟨V, hV⟩ := ih
      by_cases hp : ∃ i, μ i = p.1 ∧ q i = p.2
      · refine ⟨V ||| (1 <<< (UInt16.ofNat (4 * p.1.1 + p.2.1))), fun k v => ?_⟩
        have : bit (V ||| (1 <<< (UInt16.ofNat (4 * p.1.1 + p.2.1)))) k v = true ↔
            bit V k v = true ∨ (k, v) = p := by
          obtain ⟨a, b⟩ := p
          have e : bit (1 <<< (UInt16.ofNat (4 * a.1 + b.1))) k v = true ↔ (k, v) = (a, b) := by
            clear hV hp V
            revert a b k v; decide
          rw [← e]
          simp [bit]
        rw [this, hV, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨.inr h1, h2⟩
          · exact ⟨.inl rfl, hp⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact .inr h1
          · exact .inl ⟨h1, h2⟩
      · refine ⟨V, fun k v => ?_⟩
        rw [hV, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd h2 hp
          · exact ⟨h1, h2⟩
  obtain ⟨V, hV⟩ := build pairs
  exact ⟨V, fun k v => by rw [hV]; simp [mem_pairs]⟩

/-- The surjection `μ_q : I → K(V)` of Lemma 4.1. -/
theorem exists_nu {V : UInt16} (hV : Pattern μ q V) :
    ∃ ν : I → Fin (cols V).length, (∀ n, ∃ i, ν i = n) ∧ ∀ i, (cols V)[ν i] = (μ i, q i) := by
  have h : ∀ i, ∃ n : Fin (cols V).length, (cols V)[n] = (μ i, q i) := fun i => by
    have : (μ i, q i) ∈ cols V := mem_cols.2 ((hV _ _).2 ⟨i, rfl, rfl⟩)
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem this
    exact ⟨⟨n, hn⟩, e⟩
  refine ⟨fun i => Classical.choose (h i), fun n => ?_, fun i => Classical.choose_spec (h i)⟩
  have hn : (cols V)[n] ∈ cols V := List.getElem_mem _
  obtain ⟨i, h1, h2⟩ := (hV _ _).1 (mem_cols.1 hn)
  refine ⟨i, nodup_inj (cols_nodup V) ?_⟩
  exact (Classical.choose_spec (h i)).trans (Prod.ext h1 h2)

theorem lift_liftCode {V : UInt16} (h8 : (cols V).length ≤ 8) {ν : I → Fin (cols V).length}
    (hν : ∀ i, (cols V)[ν i] = (μ i, q i)) (z : Word) :
    lift ν (dec _ (liftCode (cols V) z)) = lift μ z := by
  funext i
  have := (dec_pack_map (cols V) h8 fun p => z p.1).2
  simp only [liftCode, lift, this, hν]

theorem lift_rho {V : UInt16} (h8 : (cols V).length ≤ 8) {ν : I → Fin (cols V).length}
    (hν : ∀ i, (cols V)[ν i] = (μ i, q i)) : lift ν (dec _ (rho (cols V))) = q := by
  funext i
  have := (dec_pack_map (cols V) h8 fun p => p.2).2
  simp only [rho, lift, this, hν]

theorem valid_liftCode {V : UInt16} (h8 : (cols V).length ≤ 8) (z : Word) :
    valid (cols V).length (liftCode (cols V) z) = true := (dec_pack_map _ h8 fun p => z p.1).1

theorem valid_rho {V : UInt16} (h8 : (cols V).length ≤ 8) :
    valid (cols V).length (rho (cols V)) = true := (dec_pack_map _ h8 fun p => p.2).1

theorem valid_liftCodes {V : UInt16} (h8 : (cols V).length ≤ 8) (X : List Word) :
    Valid (cols V).length (X.map (liftCode (cols V))) := by
  intro c hc
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hc
  exact valid_liftCode h8 z

theorem mem_lift_liftCode {V : UInt16} (h8 : (cols V).length ≤ 8) {ν : I → Fin (cols V).length}
    (hν : ∀ i, (cols V)[ν i] = (μ i, q i)) (X : List Word) (c : Cell I) :
    c ∈ X.map (lift μ) ↔
      ∃ w ∈ (X.map (liftCode (cols V))).map (dec (cols V).length), c = lift ν w := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hz), (lift_liftCode h8 hν z).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    exact List.mem_map.2 ⟨z, hz, (lift_liftCode h8 hν z).symm⟩

/-! ### Isolation -/

def allWords : List Word := (List.range 256).map fun n => dec 4 (UInt16.ofNat n)

theorem mem_allWords (w : Word) : w ∈ allWords := by
  obtain ⟨c, hc, rfl⟩ := dec_surj (by decide) w
  refine List.mem_map.2 ⟨c.toNat, List.mem_range.2 ?_, by simp⟩
  simp only [valid, maxCode, decide_eq_true_eq, UInt16.le_iff_toNat_le] at hc
  exact Nat.lt_succ_of_le hc

def row3 (V : UInt16) (k : Fin 4) : Bool :=
  (bit V k 0 && bit V k 1 && bit V k 2) || (bit V k 0 && bit V k 1 && bit V k 3) ||
  (bit V k 0 && bit V k 2 && bit V k 3) || (bit V k 1 && bit V k 2 && bit V k 3)

/-- Is `V` isolated? -/
def iso (V : UInt16) : Bool :=
  (List.finRange 4).any (row3 V) ||
    (let cs := cols V
     let r := rho cs
     decide (cs.length ≤ 8) && allWords.all fun z =>
       let c := liftCode cs z
       r != c && mask r c == 0)

/-- A reply taking three values on one fibre is isolated. -/
theorem isolated_of_three {i1 i2 i3 : I} (h2 : μ i1 = μ i2) (h3 : μ i1 = μ i3)
    (n12 : q i1 ≠ q i2) (n13 : q i1 ≠ q i3) (n23 : q i2 ≠ q i3) : Isolated μ q := by
  have hq : ¬ InT μ q := by rintro ⟨w, rfl⟩; exact n12 (by simp [lift, h2])
  refine ⟨hq, fun L hL s t hs ht => ?_⟩
  obtain ⟨w, hw⟩ := ht
  have e : ∀ i, (q i = s ∧ w (μ i) = t) ∨ (q i = Fin.rev s ∧ w (μ i) = Fin.rev t) ∨
      q i = w (μ i) := by
    intro i
    have a : q i = L s i := by rw [hs]
    have b : w (μ i) = L t i := by rw [hw]; rfl
    rcases hL.1 i with h | h | ⟨c, h⟩
    · exact .inl ⟨by rw [a, h], by rw [b, h]⟩
    · exact .inr (.inl ⟨by rw [a, h], by rw [b, h]⟩)
    · exact .inr (.inr (by rw [a, b, h, h]))
  have r := rev_ne t
  have e1 := e i1; have e2 := e i2; have e3 := e i3
  rw [← h2] at e2; rw [← h3] at e3
  grind

theorem iso_sound {V : UInt16} (hV : Pattern μ q V) (h : iso V = true) :
    Isolated μ q := by
  simp only [iso, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨k, _, h⟩ | h
  · have tr : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → bit V k a = true → bit V k b = true →
        bit V k c = true → Isolated μ q := by
      intro a b c ab ac bc ha hb hc
      obtain ⟨i, hi, rfl⟩ := (hV _ _).1 ha
      obtain ⟨j, hj, rfl⟩ := (hV _ _).1 hb
      obtain ⟨l, hl, rfl⟩ := (hV _ _).1 hc
      exact isolated_of_three (hi.trans hj.symm) (hi.trans hl.symm) ab ac bc
    simp only [row3, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩
    · exact tr 0 1 2 (by decide) (by decide) (by decide) a b c
    · exact tr 0 1 3 (by decide) (by decide) (by decide) a b c
    · exact tr 0 2 3 (by decide) (by decide) (by decide) a b c
    · exact tr 1 2 3 (by decide) (by decide) (by decide) a b c
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
      beq_iff_eq] at h
    obtain ⟨h8, h⟩ := h
    obtain ⟨ν, sν, hν⟩ := exists_nu hV
    have eq := lift_rho h8 hν
    have hq : ¬ InT μ q := by
      rintro ⟨w, hw⟩
      refine (h w (mem_allWords w)).1 (dec_inj h8 (valid_rho h8) (valid_liftCode h8 w) ?_)
      exact lift_injective sν (eq.trans (hw.trans (lift_liftCode h8 hν w).symm))
    refine ⟨hq, fun L hL s t hs ht => ?_⟩
    obtain ⟨w, hw⟩ := ht
    by_cases hst : s = t
    · subst hst; exact hq ⟨w, hs.symm.trans hw⟩
    · have a1 : L s = lift ν (dec _ (rho (cols V))) := hs.trans eq.symm
      have a2 : L t = lift ν (dec _ (liftCode (cols V) w)) := hw.trans (lift_liftCode h8 hν w).symm
      obtain ⟨L', hL', e⟩ := line_in_T sν hL hst ⟨_, a1⟩ ⟨_, a2⟩
      exact (line_mask h8 hL' hst (valid_rho h8) (valid_liftCode h8 w)
        (lift_injective sν ((e s).symm.trans a1))
        (lift_injective sν ((e t).symm.trans a2))).1 (h w (mem_allWords w)).2

/-! ### Winning trees -/

/-- `P[V] ∈ 𝒲`, for `P = (X, O)`. -/
def TreeOK (n : Nat) (X O : List Word) (V : UInt16) : Prop :=
  (cols V).length ≤ 8 ∧ W n ((X.map (liftCode (cols V))).map (dec (cols V).length))
    ((rho (cols V) :: O.map (liftCode (cols V))).map (dec (cols V).length))

/-- Lemma 4.1 with the Lifting Theorem, for `P[V] ∈ 𝒲`. -/
theorem TreeOK.wins {n : Nat} {X O : List Word} {V : UInt16} (hT : TreeOK n X O V)
    (hV : Pattern μ q V) : XWins n (X.map (lift μ)) (q :: O.map (lift μ)) := by
  obtain ⟨h8, hW⟩ := hT
  obtain ⟨ν, sν, hν⟩ := exists_nu hV
  refine hW.lift sν (.inl rfl) ⟨fun c => ?_, fun c => ?_⟩
  · exact mem_lift_liftCode h8 hν X c
  · rw [List.mem_cons, mem_lift_liftCode h8 hν O c]
    simp only [List.map_cons, List.mem_cons, exists_eq_or_imp, lift_rho h8 hν, List.not_mem_nil,
      or_false]

theorem InT_iff (hμ : ∀ k, ∃ i, μ i = k) (c : Cell I) :
    InT μ c ↔ ∀ i j, μ i = μ j → c i = c j := by
  constructor
  · rintro ⟨w, rfl⟩ i j h; simp [lift, h]
  · intro h
    refine ⟨fun k => c (Classical.choose (hμ k)), funext fun i => ?_⟩
    exact h _ _ (Classical.choose_spec (hμ (μ i))).symm

/-- The index set of `Q^{K₄}` itself. -/
def V0 : UInt16 := 0x1111

/-- Lemma 4.1 with the Lifting Theorem, for isolated `q`. -/
theorem pass_wins {n : Nat} {X O : List Word} (hμ : ∀ k, ∃ i, μ i = k)
    (hW : W n ((X.map (liftCode (cols V0))).map (dec (cols V0).length))
      ((O.map (liftCode (cols V0))).map (dec (cols V0).length)))
    (hq : Isolated μ q) : XWins n (X.map (lift μ)) (q :: O.map (lift μ)) := by
  have h8 : (cols V0).length ≤ 8 := by decide
  have hV : Pattern μ (fun _ => 0) V0 := by
    intro k v
    have : bit V0 k v = true ↔ v = 0 := by revert k v; decide
    rw [this]
    constructor
    · rintro rfl; obtain ⟨i, hi⟩ := hμ k; exact ⟨i, hi, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  obtain ⟨ν, sν, hν⟩ := exists_nu hV
  have hT : ∀ c, InT ν c → InT μ c := by
    intro c hc
    rw [InT_iff hμ]
    intro i j hij
    refine (InT_iff sν c).1 hc i j (nodup_inj (cols_nodup V0) ?_)
    exact (hν i).trans (by rw [hij]; exact (hν j).symm)
  have hq' : Isolated ν q :=
    ⟨fun h => hq.1 (hT _ h), fun L hL s t hs ht => hq.2 L hL s t hs (hT _ ht)⟩
  refine hW.lift sν (.inr ⟨q, rfl, hq'⟩) ⟨fun c => ?_, fun c => ?_⟩
  · exact mem_lift_liftCode h8 hν X c
  · rw [List.mem_cons, mem_lift_liftCode h8 hν O c, List.mem_singleton, or_comm]

end

/-! ### Items -/

/-- A position `(X, O)` on `Q^{K₄}` with O to move, the exceptional replies `E`, the fibres
allowed to have more than one element (the complement of `S`), and a bound on X's moves. -/
structure Item where
  X : List Word
  O : List Word
  E : List Word
  big : Fin 4 → Bool
  n : Nat

/-- The conclusion of Proposition 4.4. -/
def ItemOK (it : Item) : Prop :=
  ∀ {I : Type u} (μ : I → Fin 4), (∀ k, ∃ i, μ i = k) →
    (∀ k, it.big k = false → ∀ i j, μ i = k → μ j = k → i = j) →
    ∀ q, q ∉ it.X.map (lift μ) → q ∉ it.O.map (lift μ) →
      XWins it.n (it.X.map (lift μ)) (q :: it.O.map (lift μ)) ∨
      ∃ e ∈ it.E, ∃ μ' : I → Fin 4, (∀ k, ∃ i, μ' i = k) ∧
        (∀ w ∈ it.X ++ it.O, lift μ' w = lift μ w) ∧ q = lift μ' e

/-- `V` consists of the singletons `{w k}`. -/
def isWord (V : UInt16) (w : Word) : Bool := pairs.all fun p => bit V p.1 p.2 == (w p.1 == p.2)

def rowsNonempty (V : UInt16) : Bool :=
  (List.finRange 4).all fun k => (List.finRange 4).any fun v => bit V k v

def bigOk (it : Item) (V : UInt16) : Bool :=
  (List.finRange 4).all fun k => it.big k || (List.finRange 4).all fun v =>
    (List.finRange 4).all fun v' => !bit V k v || !bit V k v' || v == v'

/-- `V' ≤ V` (Definition 4.2), witnessed by the relabelling `(k, v) ↦ g k v` of the fibres:
`g k v` is a twin of `k`, and `V'` is the relabelled `V`. -/
def relOk (it : Item) (V V' : UInt16) (g : Fin 4 → Fin 4 → Fin 4) : Bool :=
  rowsNonempty V' &&
  (pairs.all fun p => !bit V p.1 p.2 || (it.X ++ it.O).all fun w => w (g p.1 p.2) == w p.1) &&
  pairs.all fun p => bit V' p.1 p.2 ==
    (List.finRange 4).any fun k => bit V k p.2 && g k p.2 == p.1

def coverV (it : Item) (good : UInt16 → Bool) (find : UInt16 → UInt16 × (Fin 4 → Fin 4 → Fin 4))
    (V : UInt16) : Bool :=
  good V || !rowsNonempty V || !bigOk it V || (it.X ++ it.O).any (isWord V) ||
    it.E.any (isWord V) ||
    (let r := find V
     relOk it V r.1 r.2 && (good r.1 || it.E.any (isWord r.1)))

def readTrees (A : Stream) (it : Item) : Nat → Nat → List UInt16 → Option (List UInt16)
  | 0, _, acc => some acc
  | k + 1, i, acc =>
    let V := A.getD i 0
    let cs := cols V
    if cs.length ≤ 8 then
      match tree A cs.length it.n (it.X.map (liftCode cs)) (rho cs :: it.O.map (liftCode cs)) (i + 1) with
      | some e => readTrees A it k e (V :: acc)
      | none => none
    else none

namespace Find
/-! Search for `V'` and `g` (nothing is proved about it; `relOk` checks the result). -/

def cls (it : Item) (k : Fin 4) : Fin 4 :=
  ((List.finRange 4).find? fun l => (it.X ++ it.O).all fun w => w l == w k).getD k

def counts (c : Array (Fin 4)) (V : UInt16) : Array Nat :=
  pairs.foldl (fun a p => if bit V p.1 p.2 then a.modify (4 * (c.getD p.1.1 0).1 + p.2.1) (· + 1) else a)
    (Array.replicate 16 0)

def key (a : Array Nat) : Nat := a.foldl (fun s x => 8 * s + x) 0

partial def search (T : Std.HashMap Nat UInt16) (a : Array Nat) (i : Nat) : Option UInt16 :=
  if i = 16 then T[key a]? else
    let rec go (c : Nat) : Option UInt16 :=
      if c = 0 then none else
        match search T (a.set! i c) (i + 1) with
        | some V => some V
        | none => go (c - 1)
    if a.getD i 0 = 0 then search T a (i + 1) else go (a.getD i 0)

def relabel (c : Array (Fin 4)) (V V' : UInt16) (k v : Fin 4) : Fin 4 :=
  let sel := fun (W : UInt16) => (List.finRange 4).filter fun l => c.getD l.1 0 == c.getD k.1 0 && bit W l v
  let B := sel V'
  let i := (sel V).findIdx (· == k)
  B.getD (min i (B.length - 1)) 0

def find (c : Array (Fin 4)) (T : Std.HashMap Nat UInt16) (V : UInt16) :
    UInt16 × (Fin 4 → Fin 4 → Fin 4) :=
  match search T (counts c V) 0 with
  | some V' => (V', relabel c V V')
  | none => (0, fun _ _ => 0)

end Find

def allV (_ : Unit) : List UInt16 := (List.range 65536).map UInt16.ofNat

/-- The whole check of an item: the pass tree, all winning trees, and the cover of all
patterns `V` by trees, isolated patterns and exceptional replies. -/
def Item.check (it : Item) (A : Stream) : Bool :=
  let cs := cols V0
  match tree A cs.length it.n (it.X.map (liftCode cs)) (it.O.map (liftCode cs)) 1 with
  | none => false
  | some e =>
    match readTrees A it (A.getD 0 0).toNat e [] with
    | none => false
    | some ts =>
      let is := (allV ()).filter fun V => rowsNonempty V && iso V
      let T := Std.HashSet.ofList ts
      let S := Std.HashSet.ofList is
      let c := ((List.finRange 4).map (Find.cls it)).toArray
      let ws := (allV ()).filter fun V => it.E.any (isWord V)
      let H := (ts ++ ws ++ is).foldl (fun H V => H.insertIfNew (Find.key (Find.counts c V)) V) (∅ : Std.HashMap Nat UInt16)
      (allV ()).all (coverV it (fun V => T.contains V || S.contains V) (Find.find c H))

theorem readTrees_sound (A : Stream) (it : Item) : ∀ k i acc ts,
    (∀ V ∈ acc, TreeOK it.n it.X it.O V) → readTrees A it k i acc = some ts →
      ∀ V ∈ ts, TreeOK it.n it.X it.O V := by
  intro k
  induction k with
  | zero => intro i acc ts h hr; simp only [readTrees, Option.some.injEq] at hr; subst hr; exact h
  | succ k ih =>
    intro i acc ts h hr
    simp only [readTrees] at hr
    split at hr
    · rename_i h8
      split at hr
      · rename_i e he
        refine ih _ _ _ (fun V hV => ?_) hr
        rcases List.mem_cons.1 hV with rfl | hV
        · exact ⟨h8, tree_sound h8 A _ _ _ _ _ (valid_liftCodes h8 _)
            ((valid_liftCodes h8 _).cons (valid_rho h8)) he⟩
        · exact h V hV
      · simp at hr
    · simp at hr

theorem isWord_iff {V : UInt16} {w : Word} :
    isWord V w = true ↔ ∀ k v, bit V k v = true ↔ w k = v := by
  simp only [isWord, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h k v; rw [h (k, v) (mem_pairs _)]; simp
  · intro h p _; rw [Bool.eq_iff_iff, h]; simp

theorem Pattern.eq_lift {I : Type u} {μ : I → Fin 4} {q : Cell I} {V : UInt16}
    (hV : Pattern μ q V) {w : Word} (h : isWord V w = true) : q = lift μ w := by
  funext i
  exact ((isWord_iff.1 h _ _).1 ((hV _ _).2 ⟨i, rfl, rfl⟩)).symm

/-- Lemma 4.3. -/
theorem relabel_pattern {I : Type u} {it : Item} {μ : I → Fin 4} {q : Cell I} {V V' : UInt16}
    {g : Fin 4 → Fin 4 → Fin 4} (hV : Pattern μ q V) (h : relOk it V V' g = true) :
    ∃ μ' : I → Fin 4, (∀ k, ∃ i, μ' i = k) ∧ Pattern μ' q V' ∧
      ∀ w ∈ it.X ++ it.O, lift μ' w = lift μ w := by
  simp only [relOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hP : Pattern (fun i => g (μ i) (q i)) q V' := by
    intro k v
    have := List.all_eq_true.1 h3 (k, v) (mem_pairs _)
    rw [beq_iff_eq] at this
    rw [this]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, hV _ _]
    constructor
    · rintro ⟨l, ⟨i, rfl, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨μ i, ⟨i, rfl, rfl⟩, h⟩
  refine ⟨_, fun k => ?_, hP, fun w hw => funext fun i => ?_⟩
  · have := List.all_eq_true.1 h1 k (List.mem_finRange k)
    obtain ⟨v, _, hv⟩ := List.any_eq_true.1 this
    obtain ⟨i, hi, _⟩ := (hP _ _).1 hv
    exact ⟨i, hi⟩
  · have := List.all_eq_true.1 h2 (μ i, q i) (mem_pairs _)
    rw [(hV (μ i) (q i)).2 ⟨i, rfl, rfl⟩] at this
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at this
    exact this w hw

/-- Proposition 4.4. -/
theorem Item.check_sound {it : Item} {A : Stream} (h : it.check A = true) : ItemOK.{u} it := by
  unfold Item.check at h
  dsimp only at h
  split at h
  · simp at h
  rename_i e he
  split at h
  · simp at h
  rename_i ts hts
  have hpass := tree_sound (by decide) A _ _ _ _ _ (valid_liftCodes (V := V0) (by decide) it.X)
    (valid_liftCodes (V := V0) (by decide) it.O) he
  have htree := readTrees_sound A it _ _ _ _ (by simp) hts
  intro I μ hμ hbig q hqX hqO
  have hgood : ∀ {μ' : I → Fin 4} {V : UInt16}, (∀ k, ∃ i, μ' i = k) → Pattern μ' q V →
      ((Std.HashSet.ofList ts).contains V || (Std.HashSet.ofList
        ((allV ()).filter fun V => rowsNonempty V && iso V)).contains V) = true →
      XWins it.n (it.X.map (lift μ')) (q :: it.O.map (lift μ')) := by
    intro μ' V hμ' hV hg
    rw [Bool.or_eq_true, Std.HashSet.contains_ofList, Std.HashSet.contains_ofList,
      List.contains_iff_mem, List.contains_iff_mem, List.mem_filter, Bool.and_eq_true] at hg
    rcases hg with hg | ⟨_, _, hg⟩
    · exact (htree V hg).wins hV
    · exact pass_wins hμ' hpass (iso_sound hV hg)
  obtain ⟨V, hV⟩ := exists_pattern μ q
  have hc := List.all_eq_true.1 h V (List.mem_map.2
    ⟨V.toNat, List.mem_range.2 V.toNat_lt, by simp⟩)
  simp only [coverV, Bool.or_eq_true (_ || _) _, Bool.not_eq_true'] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
  · exact .inl (hgood hμ hV hc)
  · exfalso
    rw [← Bool.not_eq_true] at hc
    refine hc (List.all_eq_true.2 fun k _ => List.any_eq_true.2 ?_)
    obtain ⟨i, hi⟩ := hμ k
    exact ⟨q i, List.mem_finRange _, (hV _ _).2 ⟨i, hi, rfl⟩⟩
  · exfalso
    rw [← Bool.not_eq_true] at hc
    refine hc (List.all_eq_true.2 fun k _ => ?_)
    cases hb : it.big k
    · simp only [Bool.false_or, List.all_eq_true]
      intro v _ v' _
      cases h1 : bit V k v
      · simp
      · cases h2 : bit V k v'
        · simp
        · obtain ⟨i, hi, rfl⟩ := (hV _ _).1 h1
          obtain ⟨j, hj, rfl⟩ := (hV _ _).1 h2
          simp [hbig k hb i j hi hj]
    · simp
  · exfalso
    obtain ⟨w, hw, h⟩ := List.any_eq_true.1 hc
    have e := hV.eq_lift h
    rcases List.mem_append.1 hw with hw | hw
    · exact hqX (List.mem_map.2 ⟨w, hw, e.symm⟩)
    · exact hqO (List.mem_map.2 ⟨w, hw, e.symm⟩)
  · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 hc
    exact .inr ⟨w, hw, μ, hμ, fun _ _ => rfl, hV.eq_lift h⟩
  · rw [Bool.and_eq_true, Bool.or_eq_true (_ || _) _] at hc
    obtain ⟨hr, hc⟩ := hc
    obtain ⟨μ', hμ', hV', hw⟩ := relabel_pattern hV hr
    rcases hc with hc | hc
    · left
      have e1 : it.X.map (lift μ) = it.X.map (lift μ') :=
        List.map_congr_left fun w h => (hw w (List.mem_append_left _ h)).symm
      have e2 : it.O.map (lift μ) = it.O.map (lift μ') :=
        List.map_congr_left fun w h => (hw w (List.mem_append_right _ h)).symm
      rw [e1, e2]
      exact hgood hμ' hV' hc
    · obtain ⟨w, hwE, h⟩ := List.any_eq_true.1 hc
      exact .inr ⟨w, hwE, μ', hμ', hw, hV'.eq_lift h⟩

end TicTacToe
