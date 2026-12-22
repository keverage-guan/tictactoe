import AG5.Dim3
import AG5.Case00
import AG5.Case01
import AG5.Case02
import AG5.Case03
import AG5.Case04
import AG5.Case05
import AG5.Case06
import AG5.Case07
import AG5.Case08
import AG5.Case09
import AG5.Case10
import AG5.Case11
import AG5.Case12
import AG5.Case13
import AG5.Case14
/-!
# Main results

* `first_player_wins`: the first player wins tic-tac-toe on AG(m,5) for every `m ≥ 3`;
* `first_player_wins_dim3`: the case `m = 3`, where drawn final positions exist;
* `three_critical_dim3`: in a 2-colouring of AG(3,5) without monochromatic line, every point but at most one lies
  on three lines that meet only in that point and whose other four points all have the opposite colour;
* `ramsey_dim4`: every 2-colouring of AG(m,5), `m ≥ 4`, has a monochromatic line;
* `proper_dim3`: AG(3,5) has a 2-colouring without one (so `AR_5(1;2) = 4`);
* `class_sizes_dim3`: in every such colouring of AG(3,5) the classes have 62 and 63 points.
-/
namespace AG5

attribute [local irreducible] caseOK in
theorem allCases : AllCases := by
  intro i hi
  match i, hi with
  | 0, _ => rw [show masks[0]! = 32470722 from rfl]; exact case00
  | 1, _ => rw [show masks[1]! = 32470384 from rfl]; exact case01
  | 2, _ => rw [show masks[2]! = 32470788 from rfl]; exact case02
  | 3, _ => rw [show masks[3]! = 32470658 from rfl]; exact case03
  | 4, _ => rw [show masks[4]! = 32470594 from rfl]; exact case04
  | 5, _ => rw [show masks[5]! = 32470352 from rfl]; exact case05
  | 6, _ => rw [show masks[6]! = 32470320 from rfl]; exact case06
  | 7, _ => rw [show masks[7]! = 32470289 from rfl]; exact case07
  | 8, _ => rw [show masks[8]! = 32470216 from rfl]; exact case08
  | 9, _ => rw [show masks[9]! = 32470128 from rfl]; exact case09
  | 10, _ => rw [show masks[10]! = 32469360 from rfl]; exact case10
  | 11, _ => rw [show masks[11]! = 32469255 from rfl]; exact case11
  | 12, _ => rw [show masks[12]! = 32466122 from rfl]; exact case12
  | 13, _ => rw [show masks[13]! = 32466009 from rfl]; exact case13
  | 14, _ => rw [show masks[14]! = 32459821 from rfl]; exact case14

/-- **AR_5(1;2) ≤ 4.** For `m ≥ 4` one of the two colour classes contains a line. -/
theorem ramsey_dim4 (m : Nat) (hm : 4 ≤ m) (c : Pt m → Bool) :
    HasLine m c ∨ HasLine m (fun x => !c x) := by
  obtain ⟨a, d, hd, h⟩ := dim_ge4 allCases m hm c
  cases e : c a with
  | true => exact .inl ⟨a, d, hd, fun t => by rw [h t, e]⟩
  | false => exact .inr ⟨a, d, hd, fun t => by show (!c _) = true; rw [h t, e]; rfl⟩

/-- the 62 non-zero squares of `F_125 = F_5[X]/(X³ + 1X² + 0X + 1)`, as a bit mask over the codes -/
def quadMask : Nat := 21040279239655669443224017482534316146

def quadCol (x : Pt 3) : Bool := quadMask.testBit (code3 x)

def quadOK : Bool :=
  allB 125 fun a => allB 125 fun d => decide (d = 0) ||
    !(allB 5 fun t => quadMask.testBit (add 3 a d t)) && !(allB 5 fun t => !quadMask.testBit (add 3 a d t))
theorem quadOK_ok : quadOK = true := by native_decide

theorem allB_of {n f} (h : ∀ i, i < n → f i = true) : allB n f = true := by
  induction n with
  | zero => rfl
  | succ n ih => unfold allB; rw [if_pos (h n (by omega))]; exact ih (fun i hi => h i (by omega))

/-- **AR_5(1;2) > 3.** AG(3,5) has a 2-colouring in which neither class contains a line. -/
theorem proper_dim3 : ∃ c : Pt 3 → Bool, ¬ HasLine 3 c ∧ ¬ HasLine 3 (fun x => !c x) := by
  have key : ∀ a d : Pt 3, (∃ i, d i ≠ 0) →
      (allB 5 fun t => quadMask.testBit (add 3 (code3 a) (code3 d) t)) = false ∧
      (allB 5 fun t => !quadMask.testBit (add 3 (code3 a) (code3 d) t)) = false := by
    intro a d ⟨i, hi⟩
    have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
    have k0 := (d 0).isLt; have k1 := (d 1).isLt; have k2 := (d 2).isLt
    have hd : code3 d ≠ 0 := by
      intro e; apply hi; apply Fin.ext
      simp only [code3] at e
      match i with
      | 0 => show (d 0).val = 0; omega
      | 1 => show (d 1).val = 0; omega
      | 2 => show (d 2).val = 0; omega
    have := allB_spec (allB_spec quadOK_ok (code3 a) (by simp only [code3]; omega)) (code3 d) (by simp only [code3]; omega)
    simpa [hd] using this
  refine ⟨quadCol, ?_, ?_⟩
  · rintro ⟨a, d, hd, h⟩
    have h1 := (key a d hd).1
    rw [allB_of (fun t ht => by
      have h2 : quadMask.testBit (code3 _) = true := h ⟨t, ht⟩
      rwa [code3_add] at h2)] at h1
    cases h1
  · rintro ⟨a, d, hd, h⟩
    have h1 := (key a d hd).2
    rw [allB_of (fun t ht => by
      have h2 : (!quadMask.testBit (code3 _)) = true := h ⟨t, ht⟩
      rwa [code3_add] at h2)] at h1
    cases h1

/-- colour classes of a proper colouring of AG(3,5), in coded form: `62 + 63` -/
theorem class_sizes_dim3 {c : Nat → Bool} (h : Proper 3 c) : cnt 125 c = 62 ∨ cnt 125 c = 63 :=
  cnt3 allCases h

/-- a list of all points -/
theorem all_points : ∀ m, ∃ E : List (Pt m), ∀ x, x ∈ E := by
  intro m
  induction m with
  | zero => exact ⟨[fun i => i.elim0], fun x => by simp; funext i; exact i.elim0⟩
  | succ m ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨(List.finRange 5).flatMap fun a => E.map fun x => (fun i => Fin.cases a x i : Pt (m+1)), ?_⟩
    intro x
    rw [List.mem_flatMap]
    refine ⟨x 0, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => x i.succ, hE _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- **Critical lines in AG(3,5).** In a 2-colouring of AG(3,5) in which neither class contains a line, every point
but at most one lies on three lines that meet only in that point and whose other four points all have the opposite
colour. -/
theorem three_critical_dim3 (c : Pt 3 → Bool) (h : ¬ HasLine 3 c ∧ ¬ HasLine 3 (fun x => !c x))
    (u v : Pt 3) (hu : ¬ ThreeCritical c u) (hv : ¬ ThreeCritical c v) : u = v :=
  three_critical allCases h.1 h.2 hu hv

/-- **The first player wins tic-tac-toe on AG(3,5).** -/
theorem first_player_wins_dim3 : Wins (HasLine 3) (fun _ => false) (fun _ => false) :=
  wins_dim3 allCases

/-- **The first player wins tic-tac-toe on AG(m,5) for every m ≥ 3.** -/
theorem first_player_wins (m : Nat) (hm : 3 ≤ m) :
    Wins (HasLine m) (fun _ => false) (fun _ => false) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm
  · exact first_player_wins_dim3
  obtain ⟨E, hE⟩ := all_points m
  exact first_player_wins_of_no_draw (hasLine_mono m) (ramsey_dim4 m hm) E hE (fun _ => 0)

end AG5

#print axioms AG5.first_player_wins
#print axioms AG5.three_critical_dim3
#print axioms AG5.ramsey_dim4
#print axioms AG5.proper_dim3
#print axioms AG5.class_sizes_dim3
