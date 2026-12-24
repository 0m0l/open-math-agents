import OMAStatements.S_mo_218087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218087.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. 12 * lambda = delta <=> lambda = (1/12) * delta in Pic_Q
    intro V _ _ lam delta
    constructor
    · intro h; rw [← h, smul_smul]; norm_num
    · intro h; rw [h, smul_smul]; norm_num
  · -- 2. Uniqueness up to 12-torsion in Pic(M_{1,1})
    intro P _ L L' delta hL hL'
    rw [smul_sub, hL', hL, sub_self]
  · -- 3. Rational elliptic surface K^2=0, e=12, chi(O)=1 and general e=12k
    intro k K2 e
    exact ⟨by simp [K2, e], by norm_num⟩
  · -- 4. Discriminant q-expansion starts with 0 + 1 * q
    intro N p
    have hprod0 : (∏ m ∈ Finset.range N, (1 - Polynomial.X ^ (m + 1) : Polynomial ℤ) ^ 24).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_eq_one fun m _ ↦ ?_
      simp [Polynomial.eval_pow, Polynomial.eval_sub, zero_pow (Nat.succ_ne_zero m)]
    refine ⟨?_, ?_⟩
    · dsimp only [p]
      rw [Polynomial.coeff_X_mul_zero]
    · dsimp only [p]
      rw [Polynomial.coeff_X_mul, hprod0]
