import OMAStatements.S_mo_379251
import Mathlib

open scoped BigOperators
open scoped BigOperators Topology
open MeasureTheory AddCircle Filter

private lemma weight_pos {d : ℕ} (r : Fin d → ℝ) (hr : ∀ k, 0 < r k) (i : Fin d → ℕ) :
    0 < ∏ k, r k ^ i k := Finset.prod_pos fun k _ => pow_pos (hr k) _

private lemma orth (n : ℤ) : (∫ x : UnitAddCircle, fourier n x ∂haarAddCircle) = if n = 0 then 1 else 0 := by
  classical
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using congrFun (fourierCoeff_fourier (T := 1) n) 0

private lemma charPow (n : ℕ) (x : UnitAddCircle) : (fourier 1 x)^n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]

private noncomputable def phase {d : ℕ} (n : Fin d → ℤ) (x : Fin d → UnitAddCircle) : ℂ := ∏ k, fourier (n k) (x k)

private lemma phaseInt {d : ℕ} (i j : Fin d → ℕ) :
    (∫ x, phase (fun k => (j k : ℤ) - i k) x ∂Measure.pi (fun _ => haarAddCircle)) = if j = i then 1 else 0 := by
  classical
  unfold phase
  rw [integral_fintype_prod_eq_prod]
  simp only [orth, sub_eq_zero, Nat.cast_inj]
  split_ifs with h
  · simp [h]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private lemma circleUnit (u : Circle) : ‖(u : ℂ)‖ = 1 := by exact Circle.norm_coe u

private lemma phaseNorm {d : ℕ} (n : Fin d → ℤ) (x : Fin d → UnitAddCircle) : ‖phase n x‖ = 1 := by simp [phase, norm_prod, circleUnit]

private lemma extractBound {d : ℕ} (a : (Fin d → ℕ) → ℂ) (ha : Summable (fun j => ‖a j‖)) (i : Fin d → ℕ) (M : ℝ)
    (hb : ∀ x : Fin d → UnitAddCircle, ‖∑' j, a j * phase (fun k => (j k : ℤ) - i k) x‖ ≤ M) : ‖a i‖ ≤ M := by
  classical
  let μ : Measure (Fin d → UnitAddCircle) := Measure.pi fun _ => haarAddCircle
  let g := fun (j : Fin d → ℕ) (x : Fin d → UnitAddCircle) => a j * phase (fun k => (j k : ℤ) - i k) x
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
  change ‖∫ x, ∑' j, g j x ∂μ‖ ≤ _ at h
  rw [integral_tsum] at h
  · have hh (j) : (∫ x, g j x ∂μ) = if j = i then a i else 0 := by
      dsimp only [g, μ]
      rw [integral_const_mul, phaseInt]
      split_ifs with e <;> simp_all
    simpa [hh] using h
  · intro j
    apply Continuous.aestronglyMeasurable
    unfold g phase
    fun_prop
  · have hn (j x) : ‖g j x‖ₑ = ENNReal.ofReal ‖a j‖ := by rw [← ofReal_norm]; simp only [g, norm_mul, phaseNorm, mul_one]
    simp only [hn, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg _) ha]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  classical
  intro d ρ f c M hρ hf hs hb i
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by simpa using hρ))
  have inner (r : Fin d → ℝ) (hr : ∀ k, 0 < r k) (hlt : ∀ k, r k < ρ k) : ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
    let a := fun j : Fin d → ℕ => c j * ∏ k, (r k : ℂ)^j k
    have ha := (hs (fun k => (r k : ℂ)) (by simpa [Real.norm_eq_abs, abs_of_pos, hr] using hlt)).summable.norm
    have e := extractBound (d := d) a ha i M
    have hb' : ‖a i‖ ≤ M := by
      apply e
      intro x
      let z := fun k => (r k : ℂ) * fourier 1 (x k)
      have hz : ∀ k, ‖z k‖ < ρ k := by simpa [z, norm_mul, Real.norm_eq_abs, abs_of_pos, hr, circleUnit] using hlt
      have H := (hs z hz).mul_right (phase (fun k => -(i k : ℤ)) x)
      have he (j : Fin d → ℕ) : (c j * ∏ k, z k ^ j k) * phase (fun k => -(i k : ℤ)) x = a j * phase (fun k => (j k : ℤ) - i k) x := by
        simp only [z, a, phase, sub_eq_add_neg, fourier_add, mul_pow, charPow, Finset.prod_mul_distrib]
        ring
      simp_rw [he] at H
      rw [H.tsum_eq, norm_mul, phaseNorm, mul_one]
      exact hb z hz
    simpa [a, norm_mul, norm_prod, Real.norm_eq_abs, abs_of_pos, hr] using hb'
  have H : ‖c i‖ * ∏ k, ρ k ^ i k ≤ M := by
    have hc : Continuous (fun t : ℝ => ‖c i‖ * ∏ k, (t * ρ k)^i k) := by fun_prop
    have ht := (hc.continuousAt (x := 1)).continuousWithinAt (s := Set.Iio 1) |>.tendsto
    simp only [one_mul] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hp
    exact inner _ (fun k => mul_pos hp (hρ k)) (fun k => by simpa using mul_lt_mul_of_pos_right ht (hρ k))
  have hp := weight_pos ρ hρ i
  apply le_of_mul_le_mul_right _ hp
  field_simp
  exact H.trans (le_mul_of_one_le_left hm (one_le_pow₀ (by linarith [Real.pi_gt_three])))
