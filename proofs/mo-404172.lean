import OMAStatements.S_mo_404172

open scoped BigOperators
open Polynomial OMA.S_mo_404172

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk _ _ _ _ _ k' l' S
  have hk' : 0 < k' :=
    Nat.div_pos (Nat.gcd_le_left l hk) (Nat.gcd_pos_of_pos_left l hk)
  have hroot : IsPrimitiveRoot (root k') k' := Complex.isPrimitiveRoot_exp k' hk'.ne'
  have hmin : cyclotomic k' ℚ = minpoly ℚ (root k') :=
    cyclotomic_eq_minpoly_rat hroot hk'
  have hsum : S = aeval (root k') (phasePolynomial h l' k' q b) := by
    dsimp only [S, phasePolynomial]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_pow, aeval_X, root, ← Complex.exp_nat_mul, ← mul_div_assoc,
      mul_comm ((h * l' * a : ℕ) : ℂ)]
  refine ⟨?_, ?_⟩
  · rw [hsum, phaseRemainder, hmin, minpoly.aeval_modByMonic_minpoly]
  · rw [hsum, phaseRemainder, ne_eq, ne_eq,
      modByMonic_eq_zero_iff_dvd (cyclotomic.monic k' ℚ), hmin, minpoly.dvd_iff]
