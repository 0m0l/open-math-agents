import OMAStatements.S_mo_393960
import Mathlib

/-!
# A local two-polynomial obstruction to the Sidon inequality

Starting with two copies of an approximate bump at 1, iterate the map
(P(z), Q(z)) ↦ (P(z) + Q(qz), P(z) - Q(qz)). At each scale choose the
rotation q so the two peak regions are disjoint and fit in the next larger
neighborhood. Both uniform norms stay bounded by 2, while the sum of
the Euclidean lengths of the coefficient pairs grows by a factor of √2
at each step. This contradicts the Sidon inequality without using closure
under doubling.
-/

open Real Finset

namespace SidonBumps
open OMA.S_mo_393960

noncomputable def cap (ε : ℝ) (z : Circle) : ℝ :=
  ε + if dist (z : ℂ) 1 ≤ ε then 1 else 0

/-- A chord of length 3ε / 4 separates the two balls of radius ε / 4.
The triangle inequality also puts both balls in the ball of radius ε. -/
lemma split_cap (ε : ℝ) (pos : 0 < ε) (small : ε ≤ 1) :
    ∃ q : Circle, ∀ z, cap (ε / 4) z + cap (ε / 4) (q * z) ≤ cap ε z := by
  have shift : ∃ q : Circle, dist (q : ℂ) 1 = 3 * (ε / 4) := by
    apply intermediate_value_univ (1 : Circle) (-1)
      (show Continuous (fun z : Circle => dist (z : ℂ) 1) from
        continuous_subtype_val.dist continuous_const)
    norm_num [Set.mem_Icc, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by norm_num]
    constructor <;> linarith
  obtain ⟨q, hq⟩ := shift
  refine ⟨q, fun z => ?_⟩
  have d : dist ↑(q * z) (z : ℂ) = 3 * (ε / 4) := by
    rw [← hq, dist_eq_norm, Circle.coe_mul, ← sub_one_mul, norm_mul,
      Circle.norm_coe, mul_one, dist_eq_norm]
  have u := dist_triangle_right ↑(q * z) (z : ℂ) 1
  have v := dist_triangle_left (z : ℂ) 1 ↑(q * z)
  unfold cap
  split_ifs <;> linarith

noncomputable def poly (s : Finset ℤ) (a : ℤ → ℂ) : C(Circle, ℂ) :=
  ∑ k ∈ s, a k • character k

noncomputable def size (x y : ℂ) : ℝ := sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)

lemma char_norm (k : ℤ) (z : Circle) : ‖character k z‖ = 1 :=
  Circle.norm_coe (z ^ k)

/-- The induction allows an arbitrary final radius so that the preceding
step can work at a quarter of that radius. -/
lemma grow {E : Set ℤ} (bumps : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    (n : ℕ) (ε : ℝ) (pos : 0 < ε) (small : ε ≤ 1) :
    ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ a b : ℤ → ℂ,
      (sqrt 2) ^ n ≤ 2 * ∑ k ∈ s, size (a k) (b k) ∧
      ∀ z, ‖poly s a z‖ ≤ cap ε z ∧ ‖poly s b z‖ ≤ cap ε z := by
  classical
  induction n generalizing ε with
  | zero =>
    -- Uniform approximation preserves at least half the value at the peak.
    obtain ⟨δ, hδ, f, hf, _, peak, big, tail⟩ := bumps 1 (by simp) (ε / 2) (by positivity)
    obtain ⟨p, hp, near⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (by positivity)
    obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hp
    let a (k : ℤ) := if h : k ∈ s then c ⟨k, h⟩ else 0
    have eq : poly s a = p := by
      rw [poly, ← sum_coe_sort]
      simpa [a] using hc
    have close (z : Circle) : |‖f z‖ - ‖p z‖| < ε / 2 :=
      (abs_norm_sub_norm_le _ _).trans_lt (by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist z).trans_lt near)
    refine ⟨s, hs, a, a, ?_, ?_⟩
    · have one := (abs_lt.mp (close 1)).2
      rw [peak, norm_one] at one
      have h : ‖p 1‖ ≤ ∑ k ∈ s, size (a k) (a k) := by
        rw [← eq, poly, ContinuousMap.sum_apply]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k _
        simp [smul_eq_mul, char_norm]
        exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      rw [pow_zero]
      linarith
    · intro z
      rw [eq, and_self]
      have hz := (abs_lt.mp (close z)).1
      unfold cap
      split
      · linarith [(f.norm_coe_le_norm z).trans big]
      · rename_i h
        linarith [tail z (by rw [Circle.coe_one, ← dist_eq_norm]; linarith)]
  | succ n ih =>
    obtain ⟨q, cut⟩ := split_cap ε pos small
    obtain ⟨s, hs, a, b, mass, bd⟩ := ih (ε / 4) (by positivity) (by linarith)
    -- Rotating the second polynomial changes only the phases of its coefficients.
    let d (k : ℤ) := b k * character k q
    refine ⟨s, hs, fun k => a k + d k, fun k => a k - d k, ?_, ?_⟩
    · have step (k : ℤ) : size (a k + d k) (a k - d k) = sqrt 2 * size (a k) (b k) := by
        unfold size d
        rw [parallelogram_law_with_norm ℂ, norm_mul, char_norm, mul_one,
          sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp_rw [step]
      rw [← mul_sum, pow_succ', mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left mass (by positivity)
    · intro z
      have total := (add_le_add (bd z).1 (bd (q * z)).2).trans (cut z)
      have prod (k : ℤ) : character k (q * z) = character k q * character k z := by
        simp [character, mul_zpow]
      simpa [poly, d, ContinuousMap.sum_apply, prod, add_mul, sub_mul, mul_assoc,
        sum_add_distrib, sum_sub_distrib, smul_eq_mul] using
        And.intro ((norm_add_le _ _).trans total) ((norm_sub_le _ _).trans total)

end SidonBumps

open SidonBumps
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C, hC, h⟩, _, hb⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * C) one_lt_sqrt_two
  obtain ⟨s, sub, a, b, mass, bd⟩ := grow hb n 1 (by norm_num) le_rfl
  have bound (u : ℤ → ℂ) (hu : ∀ z, ‖poly s u z‖ ≤ cap 1 z) :
      (∑ k ∈ s, ‖u k‖) ≤ C * 2 := by
    apply (h s sub u).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro z
    apply (hu z).trans
    unfold cap
    split <;> norm_num
  -- Each Euclidean length is at most the sum of its two component norms.
  have top : (∑ k ∈ s, size (a k) (b k)) ≤ C * 2 + C * 2 := by
    apply le_trans _ (add_le_add (bound a fun z => (bd z).1) (bound b fun z => (bd z).2))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    exact sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [norm_nonneg (a k), norm_nonneg (b k)]⟩
  linarith
