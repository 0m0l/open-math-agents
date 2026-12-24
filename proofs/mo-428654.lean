import OMAStatements.S_mo_428654
import Mathlib

-- Problem: mo-428654
-- Upstream: https://mathoverflow.net/questions/428654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_428654

theorem OMA.solution : type_of% @OMA.S_mo_428654.main := by
  intro n
  have unit (i : Fin n) : ‖stdBasis i‖ = 1 := by
    simp [stdBasis, EuclideanSpace.single]
  have recover (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2 := by
    rw [dist_zero_right, dist_eq_norm, norm_sub_sq_real, unit]
    unfold stdBasis
    rw [EuclideanSpace.inner_single_right]
    simp
  refine ⟨recover, ?_, ?_⟩
  · intro x y h e
    ext i
    rw [recover x i, recover y i, h, e i]
  intro R hR
  let K := 2 * (R + 1) ^ 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(K * (n + 1 : ℝ))⁻¹, by positivity, ?_⟩
  intro x y hx hy
  let D (z : EuclideanSpace ℝ (Fin n)) := (dist x z - dist y z) ^ 2
  let T := D 0 + ∑ i : Fin n, D (stdBasis i)
  have hT : 0 ≤ T := by unfold T D; positivity
  have bound (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 1) :
      (dist x z ^ 2 - dist y z ^ 2) ^ 2 ≤ (2 * (R + 1)) ^ 2 * D z := by
    rw [sq_sub_sq, mul_pow]
    unfold D
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    linarith [dist_le_norm_add_norm x z, dist_le_norm_add_norm y z]
  have coord (i : Fin n) : (x i - y i) ^ 2 ≤ K * T := by
    have le : D 0 + D (stdBasis i) ≤ T := by
      apply add_le_add_right
      exact Finset.single_le_sum (f := fun j => D (stdBasis j))
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le hK.le)
    let a := dist x 0 ^ 2 - dist y 0 ^ 2
    let b := dist x (stdBasis i) ^ 2 - dist y (stdBasis i) ^ 2
    have eq : x i - y i = (a - b) / 2 := by
      rw [recover x i, recover y i]
      unfold a b
      ring
    rw [eq]
    have ha : a ^ 2 ≤ (2 * (R + 1)) ^ 2 * D 0 := bound 0 (by simp)
    have hb : b ^ 2 ≤ (2 * (R + 1)) ^ 2 * D (stdBasis i) := bound _ (unit i).le
    unfold K
    linarith only [ha, hb, sq_nonneg (a + b)]
  change _ ≤ T
  rw [inv_mul_le_iff₀ (by positivity : 0 < K * (n + 1 : ℝ)), dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin n, K * T := Finset.sum_le_sum fun i _ => coord i
    _ = (n : ℝ) * (K * T) := by simp
    _ ≤ _ := by linarith [mul_nonneg hK.le hT]
