import TicTacToe.Opening

/-! Sanity check of the definition of `XWins`: it is not vacuous, since `4^1` is not a win. -/

namespace TicTacToe

theorem line_all {L : Fin 4 → Cell (Fin 1)} (h : IsLine L) (c : Cell (Fin 1)) : ∃ t, L t = c := by
  obtain ⟨i, h | h⟩ := h.2
  · exact ⟨c i, funext fun j => by rw [Subsingleton.elim j i, h]⟩
  · exact ⟨Fin.rev (c i), funext fun j => by rw [Subsingleton.elim j i, h, Fin.rev_rev]⟩

theorem no_win_aux : ∀ (n : Nat) (X O : List (Cell (Fin 1))), (∃ o ∈ O, o ∉ X) → ¬ XWins n X O
  | 0, _, _, _, h => h
  | n + 1, X, O, ⟨o, ho, hoX⟩, ⟨x, _, hxO, h⟩ => by
    have hox : o ∉ x :: X := by
      rw [List.mem_cons]; rintro (rfl | h)
      · exact hxO ho
      · exact hoX h
    rcases h with ⟨L, hL, hS⟩ | ⟨⟨y, h1, h2⟩, h⟩
    · obtain ⟨t, rfl⟩ := line_all hL o; exact hox (hS t)
    · exact no_win_aux n _ _ ⟨o, by simp [ho], hox⟩ (h y h1 h2).2

/-- X cannot force a win on `4^1`. -/
theorem no_win_one : ∀ n, ¬ XWins n ([] : List (Cell (Fin 1))) []
  | 0, h => h
  | n + 1, ⟨x, _, _, h⟩ => by
    rcases h with h | ⟨⟨y, h1, h2⟩, h⟩
    · exact no_line2 x x (h.mono fun c hc => by simpa using hc)
    · exact no_win_aux n _ _ ⟨y, by simp, h1⟩ (h y h1 h2).2

end TicTacToe
