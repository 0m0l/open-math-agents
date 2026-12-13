import OMAReductions.R_oeis_a023189_R1
import Mathlib

/-!
For `n = 1` (`w = 1`), any recurring pattern `p` satisfies `p ⊆ Finset.range 1` and `0 ∈ p`,
forcing `p = {0}`; conversely, `{a : ℕ | 2 ≤ a ∧ ∀ i < 1, (a + i).Prime ↔ i ∈ ({0} : Finset ℕ)}`
equals `{a : ℕ | a.Prime}`, which is infinite by `Nat.infinite_setOf_prime`.
-/

open OMA.S_oeis_a023189

theorem OMA.solution : OMA.R_oeis_a023189_R1.H1 := by
  intro p
  constructor
  · rintro ⟨hsub, h0, -, -⟩
    have hp : p = ({0} : Finset ℕ) := by
      ext x
      constructor
      · intro hx
        have hx1 : x < 1 := Finset.mem_range.mp (hsub hx)
        rw [Finset.mem_singleton]
        omega
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact h0
    subst hp
    decide
  · intro hp
    have hp0 : p = ({0} : Finset ℕ) := by
      simpa [table] using hp
    subst hp0
    refine ⟨by decide, by decide, by decide, ?_⟩
    have heq : {a : ℕ | 2 ≤ a ∧ ∀ i < 1, (a + i).Prime ↔ i ∈ ({0} : Finset ℕ)} =
        {a : ℕ | a.Prime} := by
      ext a
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨-, ha⟩
        exact (ha 0 (by omega)).mpr (by decide)
      · intro ha
        refine ⟨ha.two_le, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp [ha]
    rw [heq]
    exact Nat.infinite_setOf_prime
