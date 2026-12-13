import OMAStatements.S_mo_346449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn _ A B hA _ htr
  refine le_trans ?_ htr
  set hS := OMA.S_mo_346449.schurHermitian hA B
  have hle : ∀ i, OMA.S_mo_346449.leastEigenvalue hm hS ≤ hS.eigenvalues i := by
    intro i
    unfold OMA.S_mo_346449.leastEigenvalue
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have htrace : (B * A⁻¹ * B.transpose).trace = ∑ i, hS.eigenvalues i := by
    rw [hS.trace_eq_sum_eigenvalues]
    simp
  have hsum : ∑ _i : Fin m, OMA.S_mo_346449.leastEigenvalue hm hS ≤ ∑ i, hS.eigenvalues i :=
    Finset.sum_le_sum fun i _ => hle i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [le_div_iff₀ (by exact_mod_cast hm), htrace]
  linarith
