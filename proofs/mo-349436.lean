import OMAStatements.S_mo_349436
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_mo_349436

open OMA.S_mo_349436

private lemma rmat_mul_smat {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ)
    (hPP : P * Pinv = 1) (hPP' : Pinv * P = 1) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {q : ℝ} (hq : q ≠ 0) :
    Rmat P Pinv s c q * Smat P Pinv s c q = 1 := by
  unfold Rmat Smat
  have hdiag : Matrix.diagonal (fun i => s i * q ^ (c i)) *
      Matrix.diagonal (fun i => s i * q ^ (-c i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => s i * q ^ (c i) * (s i * q ^ (-c i))) = fun _ => (1 : ℝ) := by
      funext i
      have hs2 : s i * s i = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
      calc
        s i * q ^ (c i) * (s i * q ^ (-c i))
            = (s i * s i) * (q ^ (c i) * q ^ (-c i)) := by ring
        _ = 1 * q ^ (c i + -c i) := by rw [hs2, ← zpow_add₀ hq]
        _ = 1 := by simp
    rw [hfun, Matrix.diagonal_one]
  calc
    P * Matrix.diagonal (fun i => s i * q ^ (c i)) * Pinv *
        (P * Matrix.diagonal (fun i => s i * q ^ (-c i)) * Pinv)
        = P * Matrix.diagonal (fun i => s i * q ^ (c i)) * (Pinv * P) *
          Matrix.diagonal (fun i => s i * q ^ (-c i)) * Pinv := by
          simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal (fun i => s i * q ^ (c i)) *
          Matrix.diagonal (fun i => s i * q ^ (-c i))) * Pinv := by
          rw [hPP', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hPP]

private lemma rmat_one_sq {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ)
    (hPP : P * Pinv = 1) (hPP' : Pinv * P = 1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Rmat P Pinv s c 1 * Rmat P Pinv s c 1 = 1 := by
  have hS : Smat P Pinv s c 1 = Rmat P Pinv s c 1 := by
    have hfun : (fun i => s i * (1 : ℝ) ^ (-c i)) = (fun i => s i * (1 : ℝ) ^ (c i)) := by
      funext i; simp
    unfold Smat Rmat
    rw [hfun]
  calc
    Rmat P Pinv s c 1 * Rmat P Pinv s c 1
        = Rmat P Pinv s c 1 * Smat P Pinv s c 1 := congrArg (Rmat P Pinv s c 1 * ·) hS.symm
    _ = 1 := rmat_mul_smat P Pinv s c hPP hPP' hs one_ne_zero

private lemma tendsto_eigen_diff (s : ℝ) (k : ℤ) :
    Filter.Tendsto
      (fun ε : ℝ => (s * (1 + ε) ^ k - s * (1 + ε) ^ (-k)) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * s * (k : ℝ))) := by
  have h1 : HasDerivAt (fun ε : ℝ => (1 + ε) ^ k) (k : ℝ) 0 := by
    have hz : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * (1 : ℝ) ^ (k - 1)) (1 + 0) := by
      simpa using hasDerivAt_zpow k (1 : ℝ) (Or.inl one_ne_zero)
    have hadd : HasDerivAt (fun ε : ℝ => 1 + ε) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hcomp := hz.comp (0 : ℝ) hadd
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun ε : ℝ => (1 + ε) ^ (-k)) (-(k : ℝ)) 0 := by
    have hz : HasDerivAt (fun x : ℝ => x ^ (-k)) (((-k : ℤ) : ℝ) * (1 : ℝ) ^ (-k - 1)) (1 + 0) := by
      simpa using hasDerivAt_zpow (-k) (1 : ℝ) (Or.inl one_ne_zero)
    have hadd : HasDerivAt (fun ε : ℝ => 1 + ε) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hcomp := hz.comp (0 : ℝ) hadd
    simpa [Function.comp_def] using hcomp
  have h3 : HasDerivAt (fun ε : ℝ => s * (1 + ε) ^ k - s * (1 + ε) ^ (-k))
      (2 * s * (k : ℝ)) 0 := by
    have hsub := (h1.const_mul s).sub (h2.const_mul s)
    have hval : s * (k : ℝ) - s * -(k : ℝ) = 2 * s * (k : ℝ) := by ring
    rwa [hval] at hsub
  have hslope := hasDerivAt_iff_tendsto_slope.mp h3
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [slope_def_field, add_zero, one_zpow, sub_self, sub_zero]

private lemma entry_diff_eq {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (q : ℝ) (i j : Fin n) :
    (Rmat P Pinv s c q - Smat P Pinv s c q) i j =
      ∑ k : Fin n, P i k * Pinv k j * (s k * q ^ (c k) - s k * q ^ (-c k)) := by
  unfold Rmat Smat
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  ring

private lemma entry_amat_eq {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (i j : Fin n) :
    Amat P Pinv s c i j =
      ∑ k : Fin n, P i k * Pinv k j * (2 * s k * (c k : ℝ)) := by
  unfold Amat
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  ring

private lemma tendsto_first_order {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (i j : Fin n) :
    Filter.Tendsto
      (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Pinv s c i j)) := by
  have hEq : (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε) =
      fun ε => ∑ k : Fin n,
        P i k * Pinv k j * ((s k * (1 + ε) ^ (c k) - s k * (1 + ε) ^ (-c k)) / ε) := by
    funext ε
    rw [entry_diff_eq, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hEq, entry_amat_eq]
  apply tendsto_finsetSum
  intro k _
  exact (tendsto_eigen_diff (s k) (c k)).const_mul (P i k * Pinv k j)

private lemma tendsto_second_order {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (p q : Fin n × Fin n) :
    Filter.Tendsto
      (fun ε : ℝ =>
        ((kronecker (Rmat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε)) +
          kronecker (Smat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
          kronecker (Rmat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
          kronecker (Smat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε))) p q) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (kronecker (Amat P Pinv s c) (Amat P Pinv s c) p q)) := by
  have h1 := tendsto_first_order P Pinv s c p.1 q.1
  have h2 := tendsto_first_order P Pinv s c p.2 q.2
  have hmul := h1.mul h2
  refine hmul.congr fun ε => ?_
  simp only [kronecker, Matrix.add_apply, Matrix.sub_apply]
  ring

end OMA.P_mo_349436

theorem OMA.solution : type_of% @OMA.S_mo_349436.main := by
  refine ⟨fun n P Pinv s c hPP hPP' hs =>
    ⟨fun q hq => OMA.P_mo_349436.rmat_mul_smat P Pinv s c hPP hPP' hs hq,
     OMA.P_mo_349436.rmat_one_sq P Pinv s c hPP hPP' hs,
     OMA.P_mo_349436.tendsto_first_order P Pinv s c,
     OMA.P_mo_349436.tendsto_second_order P Pinv s c⟩,
    by norm_num⟩
