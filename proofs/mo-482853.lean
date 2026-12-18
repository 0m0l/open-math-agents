import OMAStatements.S_mo_482853
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_482853.main := by
  intro E hEc hEconv n p hp hsum ν hν hνE hac X hXE hco i
  by_contra hi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hEconv.interior isOpen_interior hi
  set c : ℝ := f (X i) with hc
  -- almost every point is in the interior
  have hfr : ν (frontier E) = 0 := hac (Convex.addHaar_frontier volume hEconv)
  have h0 : ν (interior E)ᶜ = 0 := by
    refine measure_mono_null ?_ (measure_union_null hνE hfr)
    intro x hx
    by_cases hxE : x ∈ E
    · right
      exact ⟨subset_closure hxE, hx⟩
    · left; exact hxE
  have hin : ∀ᵐ x ∂ν, f x < c := by
    have h1 : ∀ᵐ x ∂ν, x ∈ interior E := by
      rw [ae_iff]; exact h0
    exact h1.mono fun x hx => hf x hx
  -- the hinge functions
  let φ : ℕ → OMA.S_mo_482853.Plane → ℝ := fun k x => max ((k : ℝ) * (f x - c) + 1) 0
  have hconv : ∀ k, ConvexOn ℝ Set.univ (φ k) := by
    intro k
    have haff : ConvexOn ℝ Set.univ (fun x : OMA.S_mo_482853.Plane => (k : ℝ) * (f x - c) + 1) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination (-(1 - (k : ℝ) * c)) * hab
    exact haff.sup (convexOn_const 0 convex_univ)
  have hφ0 : ∀ k x, 0 ≤ φ k x := fun k x => le_max_right _ _
  have hle : ∀ k : ℕ, p i ≤ ∫ x, φ k x ∂ν := by
    intro k
    refine le_trans ?_ (hco (φ k) (hconv k))
    have h1 : p i * φ k (X i) ≤ ∑ j, p j * φ k (X j) :=
      Finset.single_le_sum (f := fun j => p j * φ k (X j))
        (fun j _ => mul_nonneg (hp j).le (hφ0 k _)) (Finset.mem_univ i)
    have h2 : φ k (X i) = 1 := by
      simp only [φ, hc, sub_self, mul_zero, zero_add]
      exact max_eq_left zero_le_one
    rw [h2, mul_one] at h1
    exact h1
  have hcont : ∀ k, Continuous (φ k) := by
    intro k
    exact ((continuous_const.mul (f.continuous.sub continuous_const)).add continuous_const).max
      continuous_const
  have hlim : Filter.Tendsto (fun k : ℕ => ∫ x, φ k x ∂ν) Filter.atTop
      (nhds (∫ _x, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hcont k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      refine hin.mono fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 k x)]
      refine max_le ?_ zero_le_one
      have : (k : ℝ) * (f x - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith)
      linarith
    · refine hin.mono fun x hx => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c - f x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      symm
      apply max_eq_right
      have hpos : 0 < c - f x := by linarith
      have h1 : 1 < (N : ℝ) * (c - f x) := by
        rwa [div_lt_iff₀ hpos] at hN
      have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
  rw [integral_zero] at hlim
  have := ge_of_tendsto' hlim hle
  linarith [hp i]
