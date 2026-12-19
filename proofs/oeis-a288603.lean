import OMAStatements.S_oeis_a288603
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288603

theorem OMA.solution : type_of% @OMA.S_oeis_a288603.main := by
  have s (u v) : rewrite (u ++ true :: v) = rewrite u ++ rewrite (true :: v) := by
    induction u using rewrite.induct <;> (try cases ‹Bool›) <;> simp_all [rewrite]
  have t (c u v) : rewrite (c :: (u ++ true :: v)) = _ := s (c :: u) v
  have h n : ∃ x y, word (n+1) = false :: true :: (y ++ [true]) ∧ rewrite (true :: x) = true :: (x ++ true :: y) ∧ rewrite (true :: y) = true :: (x ++ [true]) ∧ reference (n+1) = y.length + 3 ∧ reference (n+2) = x.length + 4 ∧ reference (n+3) = x.length + y.length + 5 := by
    induction n
    · exact ⟨[false, false], [false], rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨x, y, w, a, b, _⟩ := ‹∃ _, _›
    exists x ++ true :: y, x ++ [true]
    rw [word, w]
    simp [t, a, b, rewrite, add_assoc, reference]
    omega
  rintro (_|n)
  · rfl
  obtain ⟨_, _, w, -, -, r, -⟩ := h n
  simp [w, r]
  omega
