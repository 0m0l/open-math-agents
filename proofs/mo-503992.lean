import OMAStatements.S_mo_503992
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  obtain ⟨p, q, hf, hq⟩ := h 1 0 (X 0) (HahnSeries.single (-(1:ℤ)) (1:ℂ)) (fun i => Fin.elim0 i)
    one_pos (by simp) (by simp [OMA.S_mo_503992.atInfinity]) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  have hX : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) (X 0 : MvPolynomial (Fin 2) ℂ) = 0 := by
    rw [weightedTotalDegree_coe _ _ (X_ne_zero 0)]
    simp [weightedTotalDegree, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [hX] at hq
  have hq0 : q = 0 := by
    by_contra hne
    rw [weightedTotalDegree_coe _ _ hne] at hq
    have h3 : ((weightedTotalDegree (![0, 1] : Fin 2 → ℕ) q : ℕ) : WithBot ℕ) +
        ((max (2 * 1) (2 * 0) : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := hq
    norm_cast at h3
  rw [hq0, add_zero] at hf
  have := congrArg (aeval (R := ℂ) ![(Polynomial.X : Polynomial ℂ), 0]) hf
  simp only [aeval_X, map_pow] at this
  have h2 := congrArg Polynomial.natDegree this
  rw [Polynomial.natDegree_pow] at h2
  simp at h2
  omega
