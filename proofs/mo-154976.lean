import OMAStatements.S_mo_154976
import Mathlib

/-!
The orbit sum N x = sum over k of the norm of T^k x is an equivalent norm (between the norm and
C times the norm, C the sum of the operator norms of the powers). T is a contraction for it since
N (T x) is N x minus the term norm of x. Strict convexity of N comes from the term k = 0:
for two distinct points of the unit sphere of N, they are not on the same ray, so the norm of
their sum is strictly smaller than the sum of the norms, and the inequality stays strict after summing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_154976.main := by
  intro X _ _ _ _ T hS
  have hsum : ∀ x : X, Summable (fun k : ℕ => ‖(T ^ k) x‖) := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (T ^ k).le_opNorm x)
      (hS.mul_right ‖x‖)
  have hsm : ∀ (r : ℝ) (x : X),
      ∑' k : ℕ, ‖(T ^ k) (r • x)‖ = |r| * ∑' k : ℕ, ‖(T ^ k) x‖ := by
    intro r x
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hzero : ∑' k : ℕ, ‖(T ^ k) (0 : X)‖ = 0 := by simp
  refine ⟨fun x => ∑' k : ℕ, ‖(T ^ k) x‖, ∑' k : ℕ, ‖T ^ k‖, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · have h0 := (hsum x).le_tsum 0 (fun _ _ => norm_nonneg _)
      rw [pow_zero, one_apply_eq_self] at h0
      exact h0
    · show ∑' k : ℕ, ‖(T ^ k) x‖ ≤ (∑' k : ℕ, ‖T ^ k‖) * ‖x‖
      rw [← tsum_mul_right]
      exact (hsum x).tsum_le_tsum (fun k => (T ^ k).le_opNorm x) (hS.mul_right ‖x‖)
  · intro r x
    exact hsm r x
  · intro x y
    show ∑' k : ℕ, ‖(T ^ k) (x + y)‖ ≤ ∑' k : ℕ, ‖(T ^ k) x‖ + ∑' k : ℕ, ‖(T ^ k) y‖
    rw [← (hsum x).tsum_add (hsum y)]
    exact (hsum (x + y)).tsum_le_tsum (fun k => by rw [map_add]; exact norm_add_le _ _)
      ((hsum x).add (hsum y))
  · intro x y hx hy hxy
    change ∑' k : ℕ, ‖(T ^ k) x‖ = 1 at hx
    change ∑' k : ℕ, ‖(T ^ k) y‖ = 1 at hy
    show ∑' k : ℕ, ‖(T ^ k) ((1 / 2 : ℝ) • (x + y))‖ < 1
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [hzero] at hx
      norm_num at hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [hzero] at hy
      norm_num at hy
    have hns : ¬ SameRay ℝ x y := by
      rintro (h | h | ⟨r₁, r₂, hr₁, hr₂, h⟩)
      · exact hx0 h
      · exact hy0 h
      · have h1 := hsm r₁ x
        rw [h, hsm r₂ y, hx, hy, abs_of_pos hr₁, abs_of_pos hr₂] at h1
        have hr : r₁ = r₂ := by linarith
        rw [hr] at h
        exact hxy (smul_right_injective X hr₂.ne' h)
    have hlt := not_sameRay_iff_norm_add_lt.1 hns
    have key : ∑' k : ℕ, ‖(T ^ k) ((1 / 2 : ℝ) • (x + y))‖
        < ∑' k : ℕ, (1 / 2 : ℝ) * (‖(T ^ k) x‖ + ‖(T ^ k) y‖) := by
      refine Summable.tsum_lt_tsum (i := 0) ?_ ?_ (hsum _)
        (((hsum x).add (hsum y)).mul_left (1 / 2))
      · intro k
        show ‖(T ^ k) ((1 / 2 : ℝ) • (x + y))‖ ≤ (1 / 2 : ℝ) * (‖(T ^ k) x‖ + ‖(T ^ k) y‖)
        rw [map_smul, norm_smul, map_add, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      · show ‖(T ^ 0) ((1 / 2 : ℝ) • (x + y))‖ < (1 / 2 : ℝ) * (‖(T ^ 0) x‖ + ‖(T ^ 0) y‖)
        simp only [pow_zero, one_apply_eq_self]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_lt_mul_of_pos_left hlt (by norm_num)
    rw [tsum_mul_left, (hsum x).tsum_add (hsum y), hx, hy] at key
    linarith
  · intro x
    show ∑' k : ℕ, ‖(T ^ k) (T x)‖ ≤ ∑' k : ℕ, ‖(T ^ k) x‖
    have h1 : ∀ k : ℕ, (T ^ k) (T x) = (T ^ (k + 1)) x := fun k => by
      rw [pow_succ, mul_apply_eq_comp]
    simp_rw [h1]
    rw [(hsum x).tsum_eq_zero_add]
    have h2 := norm_nonneg ((T ^ 0) x)
    linarith
