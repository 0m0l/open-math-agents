import OMAReductions.R_oeis_a023189_R1

-- David W. Wilson's OEIS A023189. The width-one argument is described
-- in @g-wimmer's reduction, using @SantaDemolisher's pattern formalization.
open OMA.S_oeis_a023189

theorem OMA.solution : OMA.R_oeis_a023189_R1.H1 := by
  intro p
  change recurring 1 p ↔ p ∈ ({{0}} : Finset (Finset ℕ))
  rw [Finset.mem_singleton]
  constructor
  · intro h
    apply Finset.Subset.antisymm
    · simpa using h.1
    · simpa using h.2.1
  · rintro rfl
    refine ⟨by simp, by simp, by simp, ?_⟩
    apply Nat.infinite_setOfPred_prime.mono
    intro a ha
    exact ⟨ha.two_le, fun i hi => by
      have : i = 0 := by omega
      subst i
      simpa using ha⟩
