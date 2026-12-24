import OMAStatements.S_mo_349436
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_349436

theorem OMA.solution : type_of% @OMA.S_mo_349436.main := by
  constructor
  · intro n P Q s c hPQ hQP hs
    have invR (q : ℝ) (hq : q ≠ 0) :
        Rmat P Q s c q * Smat P Q s c q = 1 := by
      have hd : (fun i => (s i * q ^ c i) * (s i * q ^ (-c i))) =
          (fun _ : Fin n => (1 : ℝ)) := by
        funext i
        rw [mul_mul_mul_comm, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, mul_one]
        rcases hs i with h | h <;> simp [h]
      unfold Rmat Smat
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQP,
        Matrix.one_mul, Matrix.mul_assoc P, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal, hd, Matrix.diagonal_one, Matrix.one_mul, hPQ]
    refine ⟨invR, ?_, ?_⟩
    · simpa [Rmat, Smat] using invR 1 one_ne_zero
    have lim (i j : Fin n) : Filter.Tendsto
        (fun ε : ℝ => (Rmat P Q s c (1 + ε) - Smat P Q s c (1 + ε)) i j / ε)
        (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Q s c i j)) := by
      have d : HasDerivAt (fun x : ℝ => Rmat P Q s c x i j - Smat P Q s c x i j)
          (Amat P Q s c i j) 1 := by
        unfold Rmat Smat Amat
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_sub_distrib]
        apply HasDerivAt.fun_sum
        intro k _
        have a := (hasDerivAt_zpow (c k) (1 : ℝ) (Or.inl one_ne_zero)).const_mul (s k)
        have b := (hasDerivAt_zpow (-c k) (1 : ℝ) (Or.inl one_ne_zero)).const_mul (s k)
        convert (((a.const_mul (P i k)).mul_const (Q k j)).sub
          ((b.const_mul (P i k)).mul_const (Q k j))) using 1
        · rfl
        · simp only [one_zpow, mul_one, Int.cast_neg]
          ring
      simpa only [Matrix.sub_apply, Rmat, Smat, one_zpow, sub_self, sub_zero,
        smul_eq_mul, div_eq_mul_inv, mul_comm] using d.tendsto_slope_zero
    refine ⟨lim, ?_⟩
    intro p q
    apply (lim p.1 q.1 |>.mul (lim p.2 q.2)).congr'
    exact Filter.Eventually.of_forall fun ε => by
      simp only [Matrix.sub_apply, Matrix.add_apply, kronecker, div_mul_div_comm, pow_two]
      ring
  · norm_num
