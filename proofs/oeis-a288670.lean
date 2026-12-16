import OMAStatements.S_oeis_a288670

namespace BinaryLength

open OMA.S_oeis_a288670

/-- The scanner finishes this prefix without consulting the following word. -/
private def Closed (u : List Bool) := ∀ v, rewrite (u ++ v) = rewrite u ++ rewrite v

private theorem join {u v} (hu : Closed u) (hv : Closed v) : Closed (u ++ v) := by
  intro w
  rw [List.append_assoc, hu, hv, hu, List.append_assoc]

/-- Three successive closed prefixes suffice to advance the decomposition once. -/
private theorem blocks (n : ℕ) :
    Closed (word n) ∧ Closed (word (n+1)) ∧ Closed (word (n+2)) ∧
    word (n+3) = word n ++ word n ++ word (n+1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp [Closed, word, rewrite]
  | succ n ih =>
    obtain ⟨a, b, c, eqn⟩ := ih
    refine ⟨b, c, ?_, ?_⟩
    · rw [eqn]
      exact join (join a a) b
    · change rewrite (word (n+3)) = rewrite (word n) ++ rewrite (word n) ++ rewrite (word (n+1))
      rw [eqn, List.append_assoc, a, a, List.append_assoc]

theorem lengths : ∀ n, (word n).length = reference n
  | 0 | 1 | 2 => by simp [word, rewrite, reference]
  | n+3 => by
    rw [(blocks n).2.2.2, List.length_append, List.length_append, lengths n, lengths (n+1), reference]
    omega

end BinaryLength

theorem OMA.solution : type_of% @OMA.S_oeis_a288670.main := BinaryLength.lengths
