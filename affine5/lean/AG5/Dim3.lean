import AG5.Dim4
import AG5.Game
/-!
# The first player wins on AG(3,5)

* `three_critical`: in a 2-colouring of AG(3,5) without monochromatic line, every point but at most one lies on
  three lines whose other four points all have the opposite colour (and which meet only in that point);
* `wins_dim3`: hence a drawn game would end with a move that the opponent of its last mover could have
  answered by a win, which is impossible, and the first player wins (`first_player_wins_of_endgame`).
-/
namespace AG5

instance (m : Nat) : DecidableEq (Pt m) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext, fun h _ => h ▸ rfl⟩

/-- the set `S` contains an affine line of `F_5^m` -/
def HasLine (m : Nat) (S : Pt m → Bool) : Prop :=
  ∃ a d : Pt m, (∃ i, d i ≠ 0) ∧ ∀ t : Fin 5, S (fun i => a i + t * d i) = true

theorem hasLine_mono (m : Nat) : ∀ S T, Sub S T → HasLine m S → HasLine m T := by
  rintro S T hST ⟨a, d, hd, h⟩
  exact ⟨a, d, hd, fun t => hST _ (h t)⟩

/-! ### Coordinates -/

def code3 (x : Pt 3) : Nat := (x 0).val + 5 * (x 1).val + 25 * (x 2).val

theorem code3_add (a d : Pt 3) (t : Fin 5) :
    code3 (fun i => a i + t * d i) = add 3 (code3 a) (code3 d) t.val := by
  have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
  have k0 := (d 0).isLt; have k1 := (d 1).isLt; have k2 := (d 2).isLt
  simp only [code3, add, Fin.val_add, Fin.val_mul]
  have e0 : ((a 0).val + 5 * (a 1).val + 25 * (a 2).val) % 5 = (a 0).val := by omega
  have e1 : ((a 0).val + 5 * (a 1).val + 25 * (a 2).val) / 5 % 5 = (a 1).val := by omega
  have e2 : ((a 0).val + 5 * (a 1).val + 25 * (a 2).val) / 5 / 5 % 5 = (a 2).val := by omega
  have f0 : ((d 0).val + 5 * (d 1).val + 25 * (d 2).val) % 5 = (d 0).val := by omega
  have f1 : ((d 0).val + 5 * (d 1).val + 25 * (d 2).val) / 5 % 5 = (d 1).val := by omega
  have f2 : ((d 0).val + 5 * (d 1).val + 25 * (d 2).val) / 5 / 5 % 5 = (d 2).val := by omega
  rw [e0, e1, e2, f0, f1, f2]
  generalize t.val * (d 0).val = z0
  generalize t.val * (d 1).val = z1
  generalize t.val * (d 2).val = z2
  omega

theorem code3_lt (x : Pt 3) : code3 x < 125 := by
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
  simp only [code3]; omega

theorem dec_code3 (x : Pt 3) : dec 3 (code3 x) = x := by
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
  funext i; apply Fin.ext
  match i with
  | 0 => show ((x 0).val + 5 * (x 1).val + 25 * (x 2).val) / 1 % 5 = (x 0).val; omega
  | 1 => show ((x 0).val + 5 * (x 1).val + 25 * (x 2).val) / 5 % 5 = (x 1).val; omega
  | 2 => show ((x 0).val + 5 * (x 1).val + 25 * (x 2).val) / 25 % 5 = (x 2).val; omega

theorem code3_dec {n : Nat} (h : n < 125) : code3 (dec 3 n) = n := by
  show n / 1 % 5 + 5 * (n / 5 % 5) + 25 * (n / 25 % 5) = n; omega

theorem dec_ne_zero {d : Nat} (hd : d < 125) (hd0 : d ≠ 0) : ∃ i, dec 3 d i ≠ 0 := by
  apply Classical.byContradiction
  intro hz
  have hz : ∀ i : Fin 3, d / 5^i.val % 5 = 0 := by
    intro i
    apply Classical.byContradiction
    intro h; exact hz ⟨i, fun e => h (by simpa [dec] using congrArg Fin.val e)⟩
  have z0 : d / 1 % 5 = 0 := hz ⟨0, by decide⟩
  have z1 : d / 5 % 5 = 0 := hz ⟨1, by decide⟩
  have z2 : d / 25 % 5 = 0 := hz ⟨2, by decide⟩
  omega

/-- a colouring of AG(3,5) without monochromatic line is proper in coded form -/
theorem proper_of {c : Pt 3 → Bool} (h1 : ¬ HasLine 3 c) (h2 : ¬ HasLine 3 (fun x => !c x)) :
    Proper 3 (fun n => c (dec 3 n)) := by
  intro a _ d hd hd0 hm
  have hl : ∀ t : Fin 5, c (fun i => dec 3 a i + t * dec 3 d i) = c (dec 3 a) := by
    intro t; have := hm t.val t.isLt; simp only [dec_add] at this; exact this
  cases e : c (dec 3 a) with
  | true => exact h1 ⟨dec 3 a, dec 3 d, dec_ne_zero hd hd0, fun t => by rw [hl t, e]⟩
  | false => exact h2 ⟨dec 3 a, dec 3 d, dec_ne_zero hd hd0, fun t => by show (!c _) = true; rw [hl t, e]; rfl⟩

/-! ### Critical lines -/

/-- the point `p + t·d` -/
def pt (p d : Pt 3) (t : Fin 5) : Pt 3 := fun i => p i + t * d i

/-- the line through `p` in direction `d` is critical for `p`: its other four points have the other colour -/
def Critical (c : Pt 3 → Bool) (p d : Pt 3) : Prop :=
  (∃ i, d i ≠ 0) ∧ ∀ t : Fin 5, t ≠ 0 → c (pt p d t) ≠ c p

/-- `p` lies on three critical lines that meet only in `p` -/
def ThreeCritical (c : Pt 3 → Bool) (p : Pt 3) : Prop :=
  ∃ d1 d2 d3 : Pt 3, Critical c p d1 ∧ Critical c p d2 ∧ Critical c p d3 ∧
    ∀ s t : Fin 5, s ≠ 0 → t ≠ 0 → pt p d1 s ≠ pt p d2 t ∧ pt p d1 s ≠ pt p d3 t ∧ pt p d2 s ≠ pt p d3 t

theorem three_of_good {c : Pt 3 → Bool} {p : Pt 3} (h : Good (fun n => c (dec 3 n)) (code3 p)) :
    ThreeCritical c p := by
  obtain ⟨d1, d2, d3, g1, g2, g3, c1, c2, c3, a12, a13, a23⟩ := h
  have key : ∀ d (t : Fin 5), pt p (dec 3 d) t = dec 3 (add 3 (code3 p) d t.val) := by
    intro d t; rw [dec_add, dec_code3]; rfl
  have tv : ∀ t : Fin 5, t ≠ 0 → 1 ≤ t.val := fun t ht =>
    Nat.pos_of_ne_zero (fun e => ht (Fin.ext e))
  have crit : ∀ {d}, Dir d → CritC (fun n => c (dec 3 n)) (code3 p) d → Critical c p (dec 3 d) := by
    intro d g hc
    refine ⟨dec_ne_zero g.1 g.2, fun t ht => ?_⟩
    have := hc t.val (tv t ht) t.isLt
    simp only [dec_code3] at this
    rw [key]; exact this
  have apart : ∀ {d e}, ApartC (code3 p) d e → ∀ s t : Fin 5, s ≠ 0 → t ≠ 0 →
      pt p (dec 3 d) s ≠ pt p (dec 3 e) t := by
    intro d e ha s t hs ht heq
    have := congrArg code3 heq
    rw [key, key, code3_dec (add_lt 3 _ _ _), code3_dec (add_lt 3 _ _ _)] at this
    exact ha s.val t.val (tv s hs) s.isLt (tv t ht) t.isLt this
  exact ⟨_, _, _, crit g1 c1, crit g2 c2, crit g3 c3, fun s t hs ht =>
    ⟨apart a12 s t hs ht, apart a13 s t hs ht, apart a23 s t hs ht⟩⟩

/-- **Critical lines.** In a 2-colouring of AG(3,5) without monochromatic line, every point but at most one lies
on three lines that meet only in that point and whose other four points all have the opposite colour. -/
theorem three_critical (H : AllCases) {c : Pt 3 → Bool} (h1 : ¬ HasLine 3 c) (h2 : ¬ HasLine 3 (fun x => !c x))
    {u v : Pt 3} (hu : ¬ ThreeCritical c u) (hv : ¬ ThreeCritical c v) : u = v := by
  have := onebad3 H (proper_of h1 h2) (code3 u) (code3 v) (code3_lt u) (code3_lt v)
    (fun g => hu (three_of_good g)) (fun g => hv (three_of_good g))
  rw [← dec_code3 u, ← dec_code3 v, this]

/-! ### The endgame -/

theorem pick3 (p1 p2 p3 q1 q2 q3 : Prop) (h12 : ¬ (p1 ∧ p2)) (h13 : ¬ (p1 ∧ p3)) (h23 : ¬ (p2 ∧ p3))
    (k12 : ¬ (q1 ∧ q2)) (k13 : ¬ (q1 ∧ q3)) (k23 : ¬ (q2 ∧ q3)) :
    (¬ p1 ∧ ¬ q1) ∨ (¬ p2 ∧ ¬ q2) ∨ (¬ p3 ∧ ¬ q3) := by
  by_cases a1 : p1
  · by_cases b2 : q2
    · exact .inr (.inr ⟨fun h => h13 ⟨a1, h⟩, fun h => k23 ⟨b2, h⟩⟩)
    · exact .inr (.inl ⟨fun h => h12 ⟨a1, h⟩, b2⟩)
  · by_cases b1 : q1
    · by_cases a2 : p2
      · exact .inr (.inr ⟨fun h => h23 ⟨a2, h⟩, fun h => k13 ⟨b1, h⟩⟩)
      · exact .inr (.inl ⟨a2, fun h => k12 ⟨b1, h⟩⟩)
    · exact .inl ⟨a1, b1⟩

/-- If the cell `r` of the colour-`true` class lies on three critical lines, then among them is one whose other four
points all lie in `A`, unless `m1` or `m3` is on it: so `A ∪ {r}` contains a line. -/
theorem line_of_three {X O A : Pt 3 → Bool} {m1 m3 r : Pt 3} (hr : X r = true) (hT : ThreeCritical X r)
    (hXO : ∀ y, X y = false → O y = true) (hOA : ∀ y, O y = true → y ≠ m1 → y ≠ m3 → A y = true) :
    HasLine 3 (put A r) := by
  obtain ⟨d1, d2, d3, ⟨n1, k1⟩, ⟨n2, k2⟩, ⟨n3, k3⟩, ap⟩ := hT
  have line : ∀ d, (∃ i, d i ≠ 0) → (∀ t : Fin 5, t ≠ 0 → X (pt r d t) ≠ X r) →
      ¬ (∃ t : Fin 5, t ≠ 0 ∧ m1 = pt r d t) → ¬ (∃ t : Fin 5, t ≠ 0 ∧ m3 = pt r d t) → HasLine 3 (put A r) := by
    intro d hd hk h1 h3
    refine ⟨r, d, hd, fun t => ?_⟩
    by_cases t0 : t = 0
    · subst t0
      have : (fun i => r i + (0 : Fin 5) * d i) = r := by
        funext i; exact (show ∀ a b : Fin 5, a + 0 * b = a by decide) _ _
      rw [this]; exact put_self _ _
    · have hy : X (pt r d t) = false := by
        have := hk t t0; rw [hr] at this; cases e : X (pt r d t) <;> simp_all
      exact put_sub _ _ _ (hOA _ (hXO _ hy) (fun e => h1 ⟨t, t0, e.symm⟩) (fun e => h3 ⟨t, t0, e.symm⟩))
  have dj : ∀ b, ¬ ((∃ t : Fin 5, t ≠ 0 ∧ b = pt r d1 t) ∧ (∃ t : Fin 5, t ≠ 0 ∧ b = pt r d2 t)) ∧
      ¬ ((∃ t : Fin 5, t ≠ 0 ∧ b = pt r d1 t) ∧ (∃ t : Fin 5, t ≠ 0 ∧ b = pt r d3 t)) ∧
      ¬ ((∃ t : Fin 5, t ≠ 0 ∧ b = pt r d2 t) ∧ (∃ t : Fin 5, t ≠ 0 ∧ b = pt r d3 t)) := by
    intro b
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨⟨s, hs, es⟩, ⟨t, ht, et⟩⟩
    · exact (ap s t hs ht).1 (es ▸ et)
    · exact (ap s t hs ht).2.1 (es ▸ et)
    · exact (ap s t hs ht).2.2 (es ▸ et)
  obtain ⟨a12, a13, a23⟩ := dj m1
  obtain ⟨b12, b13, b23⟩ := dj m3
  rcases pick3 _ _ _ _ _ _ a12 a13 a23 b12 b13 b23 with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact line d1 n1 k1 h1 h3
  · exact line d2 n2 k2 h1 h3
  · exact line d3 n3 k3 h1 h3

/-- all points of AG(3,5), each once -/
def E3 : List (Pt 3) := (List.range 125).map (dec 3)

theorem mem_E3 (x : Pt 3) : x ∈ E3 :=
  List.mem_map.mpr ⟨code3 x, List.mem_range.mpr (code3_lt x), dec_code3 x⟩

theorem nodup_E3 : E3.Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hab e
  apply hab
  rw [← code3_dec (List.mem_range.mp ha), ← code3_dec (List.mem_range.mp hb), e]

/-- **The first player wins tic-tac-toe on AG(3,5).** -/
theorem wins_dim3 (H : AllCases) : Wins (HasLine 3) (fun _ => false) (fun _ => false) := by
  refine first_player_wins_of_endgame (hasLine_mono 3) E3 mem_E3 nodup_E3 (by rw [E3, List.length_map, List.length_range]; decide) ?_
  intro A B m1 m2 m3 m4 hm hfull hO hX
  -- the final colouring: `true` for the cells of the player who made the last move
  have hX' : ¬ HasLine 3 (fun y => !put (put B m2) m4 y) := fun hl => hO (hasLine_mono 3 _ _ (by
    intro y hy; exact hfull y (by simpa using hy)) hl)
  have hOA : ∀ y, put (put A m1) m3 y = true → y ≠ m1 → y ≠ m3 → A y = true := by
    intro y hy h1 h3
    rcases put_true hy with h | h
    · rcases put_true h with h' | h'
      · exact h'
      · exact absurd h' h1
    · exact absurd h h3
  by_cases g2 : ThreeCritical (put (put B m2) m4) m2
  · exact .inl (line_of_three (put_sub _ _ _ (put_self _ _)) g2 hfull hOA)
  · by_cases g4 : ThreeCritical (put (put B m2) m4) m4
    · exact .inr (line_of_three (put_self _ _) g4 hfull hOA)
    · exact absurd (three_critical H hX hX' g2 g4) hm

end AG5
