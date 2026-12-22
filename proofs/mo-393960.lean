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

open Real Finset OMA.S_mo_393960

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C, hC, sidon⟩, _, bumps⟩
  let cap (ε : ℝ) (z : Circle) := ε + if dist (z : ℂ) 1 ≤ ε then 1 else 0
  let P (s : Finset ℤ) (a : ℤ → ℂ) := ∑ k ∈ s, a k • character k
  let L (x y : ℂ) := √(‖x‖ ^ 2 + ‖y‖ ^ 2)
  -- L measures the Euclidean length at one frequency. The factor 2
  -- allows us to lose half the height in approximating the first bump.
  have grow (n : ℕ) (ε : ℝ) (pos : 0 < ε) (small : ε ≤ 1) :
      ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ a b : ℤ → ℂ,
        (√2) ^ n ≤ 2 * ∑ k ∈ s, L (a k) (b k) ∧
        ∀ z, ‖P s a z‖ ≤ cap ε z ∧ ‖P s b z‖ ≤ cap ε z := by
    induction n generalizing ε with
    | zero =>
      obtain ⟨δ, lt, f, hf, _, peak, big, tail⟩ := bumps 1 (by simp) (ε / 2) (by positivity)
      obtain ⟨p, hp, near⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (by positivity)
      obtain ⟨s, hs, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hp
      -- Extend the finite coefficient vector to an integer-indexed function.
      obtain ⟨a, rfl⟩ := Subtype.val_injective.surjective_comp_right c
      have near' : ‖f - P s a‖ < ε / 2 := by
        unfold P
        rw [← dist_eq_norm, ← sum_coe_sort]
        exact near
      have close z := abs_lt.mp ((abs_norm_sub_norm_le (f z) (P s a z)).trans_lt
        ((f - P s a).norm_coe_le_norm z |>.trans_lt near'))
      refine ⟨s, hs, a, a, ?_, ?_⟩
      · have m := (close 1).2
        rw [peak, norm_one] at m
        have h : ‖P s a 1‖ ≤ ∑ k ∈ s, L (a k) (a k) := by
          unfold P
          rw [ContinuousMap.sum_apply]
          apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro k _
          simp [character, L]
          exact le_sqrt_of_sq_le (by nlinarith)
        rw [pow_zero]
        linarith
      · intro z
        rw [and_self]
        have hz := (close z).1
        unfold cap
        split
        · linarith [(f.norm_coe_le_norm z).trans big]
        · linarith [tail z (by rw [Circle.coe_one, ← dist_eq_norm]; linarith)]
    | succ n ih =>
      obtain ⟨s, hs, a, b, mass, bd⟩ := ih (ε / 4) (by positivity) (by linarith)
      -- A chord of length 3ε/4 separates the two balls of radius ε/4.
      -- The triangle inequality puts both inside the ball of radius ε.
      obtain ⟨q, hq⟩ := intermediate_value_univ (1 : Circle) (-1)
        (show Continuous (fun z : Circle => dist (z : ℂ) 1) by fun_prop)
        (show 3 * (ε / 4) ∈ _ from by
          norm_num [Set.mem_Icc, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by norm_num]
          constructor <;> linarith)
      dsimp only at hq
      -- Rotation multiplies each coefficient of the second polynomial by a unit.
      let d k := b k * character k q
      refine ⟨s, hs, a + d, a - d, ?_, ?_⟩
      · have scale k : L ((a + d) k) ((a - d) k) = √2 * L (a k) (b k) := by
          simp [L, d, parallelogram_law_with_norm ℂ, character, Circle.norm_coe,
            sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp_rw [scale]
        rw [← mul_sum, pow_succ', mul_left_comm (2 : ℝ)]
        gcongr
      · intro z
        have distq : dist ↑(q * z) (z : ℂ) = 3 * (ε / 4) := by
          simp [← hq, dist_eq_norm, ← sub_one_mul, Circle.norm_coe]
        have cut : cap (ε / 4) z + cap (ε / 4) (q * z) ≤ cap ε z := by
          have h₁ := dist_triangle_right ↑(q * z) (z : ℂ) 1
          have h₂ := dist_triangle_left (z : ℂ) 1 ↑(q * z)
          unfold cap
          split_ifs <;> linarith
        have u := (bd z).1
        have v := (bd (q * z)).2
        simpa [P, d, character, mul_zpow, add_mul, sub_mul, mul_assoc,
          sum_add_distrib, sum_sub_distrib] using
          And.intro ((norm_add_le_of_le u v).trans cut) ((norm_sub_le_of_le u v).trans cut)
  -- At radius 1 both polynomials have norm at most 2. The Sidon bound
  -- forces the sum of the pair lengths to be at most 4C at every depth.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * C) one_lt_sqrt_two
  obtain ⟨s, sub, a, b, mass, bd⟩ := grow n 1 (by norm_num) le_rfl
  have bound u (hu : ∀ z, ‖P s u z‖ ≤ cap 1 z) : (∑ k ∈ s, ‖u k‖) ≤ C * 2 := by
    apply (sidon s sub u).trans
    gcongr
    apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro z
    apply (hu z).trans
    unfold cap
    split <;> norm_num
  have h := add_le_add (bound a fun z => (bd z).1) (bound b fun z => (bd z).2)
  rw [← sum_add_distrib] at h
  have top : (∑ k ∈ s, L (a k) (b k)) ≤ C * 2 + C * 2 := by
    exact le_trans (sum_le_sum fun k _ => sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [norm_nonneg (a k), norm_nonneg (b k)]⟩) h
  linarith
