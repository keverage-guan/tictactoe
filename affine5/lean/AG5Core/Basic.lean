/-!
# Coordinates on F_5^m

Points of `F_5^m` are coded by natural numbers below `5^m` (base-5 digits).
`add m a d t` is the code of `a + t·d`.
-/
namespace AG5

/-- code of `a + t·d` in `F_5^m` -/
def add : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | m+1, a, d, t => (a % 5 + t * (d % 5)) % 5 + 5 * add m (a / 5) (d / 5) t

theorem add_lt : ∀ m a d t, add m a d t < 5^m := by
  intro m
  induction m with
  | zero => intro a d t; simp [add]
  | succ m ih =>
    intro a d t
    have h1 := ih (a / 5) (d / 5) t
    have h2 := Nat.mod_lt (a % 5 + t * (d % 5)) (show 5 > 0 by decide)
    simp only [add, Nat.pow_succ]
    generalize 5^m = M at *
    omega

/-- code of `a - b` -/
def sub : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m+1, a, b => (a % 5 + 4 * (b % 5)) % 5 + 5 * sub m (a / 5) (b / 5)

/-- A colouring of the coded points of `F_5^m` with no monochromatic line. -/
def Proper (m : Nat) (c : Nat → Bool) : Prop :=
  ∀ a, a < 5^m → ∀ d, d < 5^m → d ≠ 0 → ¬ (∀ t, t < 5 → c (add m a d t) = c a)

theorem Proper.compl {m c} (h : Proper m c) : Proper m (fun p => !c p) := by
  intro a ha d hd hd0 hm
  exact h a ha d hd hd0 (fun t ht => by simpa using hm t ht)

/-- bounded universal quantifier, compiled to a loop -/
def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => if f n then allB n f else false

theorem allB_spec {n f} (h : allB n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    unfold allB at h
    split at h
    · rename_i hf
      by_cases e : i = n
      · subst e; exact hf
      · exact ih h i (by omega)
    · cases h

/-- bounded existential quantifier, compiled to a loop -/
def anyB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => if f n then true else anyB n f

theorem anyB_spec {n f} (h : anyB n f = true) : ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => cases h
  | succ n ih =>
    unfold anyB at h
    split at h
    · exact ⟨n, by omega, by assumption⟩
    · obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, by omega, hf⟩

/-- sum of `f` over `0..n-1` -/
def sm : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sm n f + f n

theorem sm_congr {n f g} (h : ∀ i, i < n → f i = g i) : sm n f = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sm_le {n f g} (h : ∀ i, i < n → f i ≤ g i) : sm n f ≤ sm n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sm]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sm_add (n f g) : sm n (fun i => f i + g i) = sm n f + sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih]; omega

theorem sm_mul (n a f) : sm n (fun i => a * f i) = a * sm n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih, Nat.mul_add]

theorem sm_mul_right (n a f) : sm n (fun i => f i * a) = sm n f * a := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Nat.add_mul]

theorem sm_const (n a) : sm n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Nat.add_mul, Nat.one_mul]

theorem sm_swap (n k) (f : Nat → Nat → Nat) :
    sm n (fun i => sm k (fun j => f i j)) = sm k (fun j => sm n (fun i => f i j)) := by
  induction n with
  | zero => simp [sm, sm_const]
  | succ n ih => simp only [sm, ih, sm_add]

/-- indicator -/
def ind (b : Bool) : Nat := if b then 1 else 0

theorem ind_sq (b : Bool) : ind b * ind b = ind b := by cases b <;> rfl
theorem ind_le (b : Bool) : ind b ≤ 1 := by cases b <;> decide

/-- number of red points among the codes below `n` -/
def cnt (n : Nat) (c : Nat → Bool) : Nat := sm n (fun p => ind (c p))

theorem cnt_le (n c) : cnt n c ≤ n := by
  have := sm_le (n := n) (f := fun p => ind (c p)) (g := fun _ => 1) (fun i _ => ind_le _)
  rw [sm_const] at this; simpa [cnt] using this

theorem cnt_compl (n c) : cnt n (fun p => !c p) + cnt n c = n := by
  unfold cnt; rw [← sm_add, sm_congr (g := fun _ => 1), sm_const, Nat.mul_one]
  intro i _; show ind (!c i) + ind (c i) = 1; cases c i <;> rfl

theorem sm_diag (n : Nat) (x : Nat → Nat) (q : Nat) (hq : q < n) :
    sm n (fun r => if q = r then x r else 0) = x q := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sm]
    by_cases e : q = n
    · subst e
      rw [sm_congr (g := fun _ => 0), sm_const]
      · simp
      · intro i hi; simp; omega
    · rw [ih (by omega)]; simp [e]

theorem sm_eq_list (n f) : sm n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sm, ih, List.range_succ]

/-- **Second moment identity.** If blocks `k < K` with incidence `inc k q` satisfy
`Σ_k inc k q · inc k r = lam + mu·[q = r]`, then `Σ_k (Σ_q inc k q x q)² = lam R² + mu R` for 0/1 vectors `x`. -/
theorem second_moment (K n lam mu : Nat) (inc : Nat → Nat → Nat) (c : Nat → Bool)
    (hM : ∀ q, q < n → ∀ r, r < n → sm K (fun k => inc k q * inc k r) = lam + if q = r then mu else 0) :
    sm K (fun k => sm n (fun q => inc k q * ind (c q)) * sm n (fun q => inc k q * ind (c q)))
      = lam * (cnt n c * cnt n c) + mu * cnt n c := by
  have h1 : ∀ k, sm n (fun q => inc k q * ind (c q)) * sm n (fun q => inc k q * ind (c q))
      = sm n (fun q => sm n (fun r => (inc k q * inc k r) * (ind (c q) * ind (c r)))) := by
    intro k
    rw [← sm_mul_right]
    apply sm_congr; intro q _
    rw [← sm_mul]
    apply sm_congr; intro r _
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [sm_congr (fun k _ => h1 k), sm_swap]
  have h2 : ∀ q, q < n → sm K (fun k => sm n (fun r => (inc k q * inc k r) * (ind (c q) * ind (c r))))
      = lam * cnt n c * ind (c q) + mu * ind (c q) := by
    intro q hq
    rw [sm_swap]
    have h3 : ∀ r, r < n → sm K (fun k => (inc k q * inc k r) * (ind (c q) * ind (c r)))
        = (lam * ind (c q)) * ind (c r) + (if q = r then mu * (ind (c q) * ind (c r)) else 0) := by
      intro r hr
      rw [sm_mul_right, hM q hq r hr, Nat.add_mul]
      congr 1
      · simp only [Nat.mul_assoc]
      · split <;> simp
    rw [sm_congr h3, sm_add, sm_mul, sm_diag n (fun r => mu * (ind (c q) * ind (c r))) q hq, ind_sq]
    simp only [cnt, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [sm_congr h2, sm_add, sm_mul, sm_mul]
  simp only [cnt, Nat.mul_assoc]

theorem first_moment (K n nu : Nat) (inc : Nat → Nat → Nat) (c : Nat → Bool)
    (hM : ∀ q, q < n → sm K (fun k => inc k q) = nu) :
    sm K (fun k => sm n (fun q => inc k q * ind (c q))) = nu * cnt n c := by
  rw [sm_swap, cnt, ← sm_mul]
  apply sm_congr; intro q hq
  rw [sm_mul_right, hM q hq]

end AG5
