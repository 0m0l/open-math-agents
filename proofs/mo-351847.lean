import OMAStatements.S_mo_351847
import Mathlib

namespace OMA.W272

theorem bnd (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (r : ℝ) (hr : 2 ≤ r) :
    1 - 2 / r ≤ 1 - 2 / (OMA.S_mo_351847.K ε * r ^ (1 + ε)) ∧
      1 - 2 / (OMA.S_mo_351847.K ε * r ^ (1 + ε)) ≤ 1 - 2 / ((1 + ε * (r / 2 - 1)) * r) := by
  have hK : OMA.S_mo_351847.K ε * r ^ (1 + ε) = (r / 2) ^ ε * r := by
    rw [OMA.S_mo_351847.K, Real.rpow_add (by linarith), Real.rpow_one,
      Real.div_rpow (by linarith) (by norm_num)]
    have : (0:ℝ) < 2 ^ ε := by positivity
    field_simp
  rw [hK]
  have hy1 : 1 ≤ (r / 2) ^ ε := Real.one_le_rpow (by linarith) h0.le
  have hy2 : (r / 2) ^ ε ≤ 1 + ε * (r / 2 - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := r / 2 - 1) (by linarith) h0.le h1
    rwa [show (1:ℝ) + (r / 2 - 1) = r / 2 by ring] at this
  constructor
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
    nlinarith
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
    nlinarith

theorem quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 5 → E)
    (c : Fin 5 → ℝ) (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * ‖v i - v j‖ ^ 2 = -2 * ‖∑ i, c i • v i‖ ^ 2 := by
  have e1 : ∀ i j, c i * c j * ‖v i - v j‖ ^ 2 =
      c i * ‖v i‖ ^ 2 * c j + c i * (c j * ‖v j‖ ^ 2) - 2 * (c i * (c j * inner ℝ (v i) (v j))) := by
    intro i j; rw [norm_sub_sq_real]; ring
  simp_rw [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hc]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  simp

theorem bnd2 (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (r : ℝ) (hr : 2 ≤ r) :
    (1 - 2 / r) ^ 2 ≤ (1 - 2 / (OMA.S_mo_351847.K ε * r ^ (1 + ε))) ^ 2 ∧
      (1 - 2 / (OMA.S_mo_351847.K ε * r ^ (1 + ε))) ^ 2 ≤
        (1 - 2 / ((1 + ε * (r / 2 - 1)) * r)) ^ 2 := by
  obtain ⟨a, b⟩ := bnd ε h0 h1 r hr
  have : 0 ≤ 1 - 2 / r := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hr
  constructor
  · exact pow_le_pow_left₀ this a 2
  · exact pow_le_pow_left₀ (this.trans a) b 2

end OMA.W272

open OMA.W272 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351847.main) := by
  intro h
  obtain ⟨d, φ, hφ⟩ := h (1/10000) (by norm_num) 9
  let pt : Fin 5 → {a : ℕ // 1 ≤ a ∧ a ≤ 9} :=
    ![⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨9, by norm_num⟩]
  have hq := quad (fun i => φ (pt i)) ![-45, 49, 58, -45, -17]
    (by simp [Fin.sum_univ_five]; norm_num)
  have hle : ∑ i, ∑ j, (![-45, 49, 58, -45, -17] : Fin 5 → ℝ) i * (![-45, 49, 58, -45, -17] : Fin 5 → ℝ) j
      * dist (φ (pt i)) (φ (pt j)) ^ 2 ≤ 0 := by
    simp only [dist_eq_norm]; rw [hq]; nlinarith [sq_nonneg ‖∑ i, (![-45, 49, 58, -45, -17] : Fin 5 → ℝ) i • φ (pt i)‖]
  simp only [Fin.sum_univ_five, hφ] at hle
  simp [pt, OMA.S_mo_351847.D, OMA.S_mo_351847.rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat] at hle
  have e0 : (0:ℝ) < 10000⁻¹ := by norm_num
  have e1 : (10000⁻¹ : ℝ) ≤ 1 := by norm_num
  have b2 := bnd2 _ e0 e1 2 (by norm_num)
  have b6 := bnd2 _ e0 e1 6 (by norm_num)
  have b30 := bnd2 _ e0 e1 30 (by norm_num)
  have b42 := bnd2 _ e0 e1 42 (by norm_num)
  have b66 := bnd2 _ e0 e1 66 (by norm_num)
  norm_num at b2 b6 b30 b42 b66
  linarith [b2.1, b2.2, b6.1, b6.2, b30.1, b30.2, b42.1, b42.2, b66.1, b66.2]
