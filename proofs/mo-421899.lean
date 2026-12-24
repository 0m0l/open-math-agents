import OMAStatements.S_mo_421899
import Mathlib

namespace OMA.P21899

open MeasureTheory

theorem norm_lb {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖c • w + ι y‖ := by
  have h := norm_add_sq_real (c • w) (ι y)
  rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero, mul_zero, add_zero] at h
  rw [← ι.norm_map y]
  have h2 : ‖ι y‖ ^ 2 ≤ ‖c • w + ι y‖ ^ 2 := by rw [h]; nlinarith [norm_nonneg (c • w)]
  nlinarith [norm_nonneg (ι y), norm_nonneg (c • w + ι y)]

theorem decay {n : ℕ} (K : ℝ) (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF : ∀ x, 0 ≤ F x)
    (hK : ∀ x, (1 + ‖x‖) ^ (n + 1) * F x ≤ K) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin n)) (hxy : ‖y‖ ≤ ‖x‖) :
    F x ≤ K * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by
  have hpos : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
  have hle : (1 + ‖y‖) ^ (n + 1) ≤ (1 + ‖x‖) ^ (n + 1) := by
    gcongr
  rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc F x * (1 + ‖y‖) ^ (n + 1) ≤ F x * (1 + ‖x‖) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hle (hF x)
    _ = (1 + ‖x‖) ^ (n + 1) * F x := by ring
    _ ≤ K := hK x

end OMA.P21899

open MeasureTheory OMA.P21899 in
theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (1 + ‖y‖) ^ (-((n : ℝ) + 1)) with hg
  have hgi : Integrable g := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  obtain ⟨K0, hK0⟩ : ∃ K, ∀ x, (1 + ‖x‖) ^ (n + 1) * ‖f x‖ ≤ K := by
    refine ⟨2 ^ (n + 1) * (Finset.Iic ((n + 1, 1) : ℕ × ℕ)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun x => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1)
      (n := 0) le_rfl (by norm_num) f x
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨K1, hK1⟩ : ∃ K, ∀ x, (1 + ‖x‖) ^ (n + 1) * ‖fderiv ℝ f x‖ ≤ K := by
    refine ⟨2 ^ (n + 1) * (Finset.Iic ((n + 1, 1) : ℕ × ℕ)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun x => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1)
      (n := 1) le_rfl le_rfl f x
    rwa [norm_iteratedFDeriv_one] at this
  have hb0 : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))), (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ) y,
      ‖f (b • w + ι y)‖ ≤ K0 * g y := by
    intro w ι hι b y
    exact decay K0 (fun x => ‖f x‖) (fun x => norm_nonneg _) hK0 _ y (norm_lb w ι hι b y)
  have hint : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))), (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ),
      Integrable (fun y => f (b • w + ι y)) := by
    intro w ι hι b
    refine Integrable.mono' (hgi.const_mul K0) ?_ (Filter.Eventually.of_forall (hb0 w ι hι b))
    exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
  refine ⟨⟨K0 * ∫ y, g y, ?_⟩, ⟨1, K1 * (∫ y, g y) + 1, one_pos, ?_, ?_⟩⟩
  · intro w _ ι hι b
    unfold OMA.S_mo_421899.radonTransform
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hgi.const_mul K0) (Filter.Eventually.of_forall
      (hb0 w ι hι b))
  · have : 0 ≤ ∫ y, g y := integral_nonneg (fun y => by positivity)
    have hK1 : 0 ≤ K1 := le_trans (by positivity) (hK1 0)
    positivity
  · intro w hw ι hι b b'
    unfold OMA.S_mo_421899.radonTransform
    rw [← integral_sub (hint w ι hι b') (hint w ι hι b), Real.rpow_one]
    have hpt : ∀ y, ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ (K1 * g y) * |b' - b| := by
      intro y
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K1 * g y)
        (s := segment ℝ (b • w + ι y) (b' • w + ι y))
        (fun x _ => f.differentiableAt) ?_ (convex_segment _ _)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      · have e : b' • w + ι y - (b • w + ι y) = (b' - b) • w := by rw [sub_smul]; abel
        rwa [e, norm_smul, hw, mul_one, Real.norm_eq_abs] at hmv
      · intro x hx
        rw [segment_eq_image'] at hx
        obtain ⟨θ, -, rfl⟩ := hx
        have e : b • w + ι y + θ • (b' • w + ι y - (b • w + ι y)) =
            (b + θ * (b' - b)) • w + ι y := by
          module
        beta_reduce
        rw [e]
        exact decay K1 (fun x => ‖fderiv ℝ f x‖) (fun x => norm_nonneg _) hK1 _ y (norm_lb w ι hι _ y)
    have hle := norm_integral_le_of_norm_le ((hgi.const_mul K1).mul_const |b' - b|)
      (Filter.Eventually.of_forall hpt)
    rw [integral_mul_const, integral_const_mul, Real.norm_eq_abs] at hle
    refine hle.trans ?_
    have : 0 ≤ |b' - b| := abs_nonneg _
    nlinarith
