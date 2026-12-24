import OMAStatements.S_mo_428654

open OMA.S_mo_428654
open scoped RealInnerProductSpace

namespace OMA.P_mo_428654

theorem basis_norm {n : ℕ} (i : Fin n) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis]

theorem recover {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2 := by
  have hi : ⟪x, stdBasis i⟫ = x i := by
    simp [stdBasis, EuclideanSpace.inner_single_right]
  rw [dist_zero_right, dist_eq_norm, norm_sub_sq_real, hi, basis_norm]
  ring

theorem square_difference_bound {u v M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huM : u ≤ M) (hvM : v ≤ M) :
    ((u ^ 2 - v ^ 2) / 2) ^ 2 ≤ M ^ 2 * (u - v) ^ 2 := by
  have hM : 0 ≤ M := hu.trans huM
  have hav : 0 ≤ (u + v) / 2 := by positivity
  have hle : (u + v) / 2 ≤ M := by linarith
  calc
    ((u ^ 2 - v ^ 2) / 2) ^ 2 = ((u + v) / 2) ^ 2 * (u - v) ^ 2 := by ring
    _ ≤ M ^ 2 * (u - v) ^ 2 :=
      mul_le_mul_of_nonneg_right ((sq_le_sq₀ hav hM).2 hle) (sq_nonneg _)

theorem sub_square_bound (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

end OMA.P_mo_428654

open OMA.P_mo_428654

theorem OMA.solution : type_of% @OMA.S_mo_428654.main := by
  intro n
  refine ⟨recover, ?_, ?_⟩
  · intro x y h₀ hi
    apply PiLp.ext
    intro i
    rw [recover x i, recover y i, h₀, hi i]
  · intro R hR
    let K : ℝ := 2 * (R + 1) ^ 2 * ((n : ℝ) + 1)
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
    intro x y hx hy
    let a := (dist x 0 - dist y 0) ^ 2
    let b (i : Fin n) := (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2
    let S := a + ∑ i, b i
    have ha : 0 ≤ a := sq_nonneg _
    have hb (i : Fin n) : 0 ≤ b i := sq_nonneg _
    have hS : 0 ≤ S := add_nonneg ha (Finset.sum_nonneg fun i _ => hb i)
    have hdist (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ R) (i : Fin n) :
        dist z (stdBasis i) ≤ R + 1 := by
      calc
        dist z (stdBasis i) ≤ dist z 0 + dist 0 (stdBasis i) := dist_triangle _ _ _
        _ ≤ R + 1 := by simpa only [dist_zero_right, dist_zero_left, basis_norm]
          using add_le_add hz (le_refl (1 : ℝ))
    have hzero : ((dist x 0 ^ 2 - dist y 0 ^ 2) / 2) ^ 2 ≤ (R + 1) ^ 2 * a :=
      square_difference_bound dist_nonneg dist_nonneg
        (by rw [dist_zero_right]; linarith) (by rw [dist_zero_right]; linarith)
    have hcoord (i : Fin n) : (x i - y i) ^ 2 ≤ 2 * (R + 1) ^ 2 * S := by
      let A := (dist x 0 ^ 2 - dist y 0 ^ 2) / 2
      let B := (dist x (stdBasis i) ^ 2 - dist y (stdBasis i) ^ 2) / 2
      have heq : x i - y i = A - B := by
        dsimp [A, B]
        rw [recover x i, recover y i]
        ring
      have hi : B ^ 2 ≤ (R + 1) ^ 2 * b i :=
        square_difference_bound dist_nonneg dist_nonneg (hdist x hx i) (hdist y hy i)
      have hsum : b i ≤ ∑ j, b j :=
        Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
      calc
        (x i - y i) ^ 2 = (A - B) ^ 2 := by rw [heq]
        _ ≤ 2 * (A ^ 2 + B ^ 2) := sub_square_bound _ _
        _ ≤ 2 * ((R + 1) ^ 2 * a + (R + 1) ^ 2 * b i) :=
          mul_le_mul_of_nonneg_left (add_le_add hzero hi) (by norm_num)
        _ = 2 * (R + 1) ^ 2 * (a + b i) := by ring
        _ ≤ 2 * (R + 1) ^ 2 * S :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl a) hsum) (by positivity)
    change K⁻¹ * dist x y ^ 2 ≤ S
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀' hK).2
    calc
      dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        simp only [Real.dist_eq, sq_abs]
      _ ≤ ∑ _i : Fin n, 2 * (R + 1) ^ 2 * S :=
        Finset.sum_le_sum fun i _ => hcoord i
      _ = 2 * (R + 1) ^ 2 * (n : ℝ) * S := by simp; ring
      _ ≤ K * S := by
        dsimp [K]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
