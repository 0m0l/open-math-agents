import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

lemma chk : ∀ p ∈ Finset.Icc 5 1000,
    (2 * p - 1).descFactorial (p - 1) / (p - 1).factorial % p ^ 5 ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  intro p _ h5 h1000
  have := chk p (Finset.mem_Icc.mpr ⟨h5, h1000⟩)
  rwa [← Nat.choose_eq_descFactorial_div_factorial] at this
