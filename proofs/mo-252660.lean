import OMAStatements.S_mo_252660

-- The positive-shell packing argument adapts @AndrewG179's proof in PR #174470.
import Mathlib
open OMA.S_mo_252660 Set MeasureTheory Metric
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_252660.main := by
  classical
  intro n d hd f hf hmono S h0 hsep
  let E (m : ℕ) := EuclideanSpace ℝ (Fin m)
  let shell (x : S) := ⌊‖(x : E n)‖ / d⌋₊
  have hlo (x : S) : (shell x : ℝ) * d ≤ ‖(x : E n)‖ :=
    (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hhi (x : S) : ‖(x : E n)‖ < ((shell x : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have weight (x : S) : f ‖(x : E n)‖ ≤ f ((shell x : ℝ) * d) := by
    by_cases hx : (x : E n) = 0
    · simp [shell, hx]
    have hx' : d ≤ ‖(x : E n)‖ := by
      simpa [dist_zero_right] using hsep x.property h0 hx
    have hk : 1 ≤ shell x := Nat.le_floor ((le_div_iff₀ hd).mpr (by simpa using hx'))
    have hk' : (1 : ℝ) ≤ shell x := by exact_mod_cast hk
    apply hmono _ hx' (hlo x)
    exact le_mul_of_one_le_left hd.le hk'
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let t := s.image shell
  rw [← Finset.sum_fiberwise_of_maps_to (t := t) (g := shell) (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply le_trans _ (ENNReal.sum_le_tsum t)
  apply Finset.sum_le_sum
  intro k hk
  let a := s.filter (fun i => shell i = k)
  have ha (x) (hx : x ∈ a) : shell x = k := (Finset.mem_filter.mp hx).2
  by_cases hk0 : k = 0
  · subst k
    have atOrigin (x : S) (hx : x ∈ a) : (x : E n) = 0 := by
      by_contra hne
      have far : d ≤ ‖(x : E n)‖ := by
        simpa [dist_zero_right] using hsep x.property h0 hne
      have near := hhi x
      rw [ha x hx] at near
      exact not_lt_of_ge far (by simpa using near)
    have hcard : a.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      Subtype.ext ((atOrigin x hx).trans (atOrigin y hy).symm)
    calc
      _ = ∑ _x ∈ a, ENNReal.ofReal (f 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [atOrigin x hx, norm_zero]
      _ ≤ _ := by
        rw [Finset.sum_const]
        simpa using nsmul_le_nsmul_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (f 0) from bot_le) hcard
  simp only [if_neg hk0]
  let r := d / 2
  let R := (2 * (k : ℝ) + 3) * r
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let b (x : S) := ball (x : E n) r
  have hdis : (a : Set S).PairwiseDisjoint b := by
    intro x _ y _ hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hdist := hsep x.property y.property (fun he => hne (Subtype.ext he))
    have h1 : dist z (x : E n) < r := hz
    have h2 : dist z (y : E n) < r := hz'
    have h3 := dist_triangle_left (x : E n) (y : E n) z
    rw [dist_comm z (x : E n), dist_comm z (y : E n)] at *
    dsimp [r] at *
    linarith
  have hsub : (⋃ x ∈ a, b x) ⊆ ball 0 R := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    have h1 : dist z (x : E n) < r := hz
    have h2 := hhi x
    rw [ha x hx] at h2
    have h3 := dist_triangle z (x : E n) 0
    rw [dist_zero_right, dist_zero_right] at h3
    change dist z 0 < R
    rw [dist_zero_right]
    dsimp [R,r] at *
    linarith
  have hv := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hv
  simp only [b, Measure.addHaar_ball_of_pos volume _ hr, Measure.addHaar_ball_of_pos volume _ hR, Finset.sum_const, nsmul_eq_mul] at hv
  have hunit : 0 < (volume (ball (0 : E n) 1)).toReal := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' (measure_ball_lt_top.ne)
  have hv' := ENNReal.toReal_mono (by finiteness) hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ENNReal.toReal_ofReal (pow_nonneg hR.le _), finrank_euclideanSpace, Fintype.card_fin] at hv'
  have hcard : (a.card : ℝ) ≤ (2 * (k : ℝ) + 3)^n := by
    dsimp only [R] at hv'
    rw [mul_pow] at hv'
    apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hr n) hunit)
    simpa only [mul_assoc] using hv'
  change (∑ x ∈ a, ENNReal.ofReal (f ‖(x : E n)‖)) ≤ _
  calc
    _ ≤ ∑ _x ∈ a, ENNReal.ofReal (f ((k : ℝ)*d)) := Finset.sum_le_sum fun x hx => ENNReal.ofReal_le_ofReal (by simpa [ha x hx] using weight x)
    _ = ENNReal.ofReal ((a.card : ℝ) * f ((k : ℝ)*d)) := by simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * (k : ℝ) + 3)^n) * f ((k : ℝ)*d)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (hf _ (by positivity)).le)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      congr 2
      simp [ENNReal.ofReal_add, ENNReal.ofReal_mul]
