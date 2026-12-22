import OMAStatements.S_mo_350384
import Mathlib

-- Problem: Anderson localization for Bernoulli potentials on half-line
-- Upstream: statements/mo-350384.lean (declaration OMA.S_mo_350384.main)
-- Credit: @taka12167
/-!
# Disproof: the encoded statement fails for a constant two-valued potential

`main` quantifies over every `F : Bool → ℝ`, including constant `F`. For
`F = fun _ => 0` the potential vanishes, and the half-line equation
`u(n+1) + u(n-1) + 0 = E u(n)` (with `u(-1) = 0`) has the conserved quantity
`u(n+1)^2 - E u(n+1) u(n) + u(n)^2 = u(0)^2`. An `l^2` solution tends to `0`,
so `u(0) = 0`, and then `u = 0` by the recurrence. Hence the eigenspan is `⊥`,
which is not dense in the nonzero space `l^2(N)`, for every configuration; since
the product measure is a probability measure, the a.e. statement fails.
-/

namespace OMA.D350384

open MeasureTheory

lemma tendsto_zero (u : lp (fun _ : ℕ => ℂ) 2) :
    Filter.Tendsto (fun n => u n) Filter.atTop (nhds 0) := by
  have hs : Summable (fun i => ‖u i‖ ^ (2:ENNReal).toReal) :=
    (lp.memℓp u).summable (by norm_num)
  have ht := hs.tendsto_atTop_zero
  simp only [ENNReal.toReal_ofNat] at ht
  have h2 : Filter.Tendsto (fun n => Real.sqrt (‖u n‖ ^ (2:ℝ))) Filter.atTop (nhds 0) := by
    simpa using ht.sqrt
  have h3 : (fun n => Real.sqrt (‖u n‖ ^ (2:ℝ))) = fun n => ‖u n‖ := by
    funext n
    rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
  rw [h3] at h2
  exact tendsto_zero_iff_norm_tendsto_zero.2 h2

lemma eq_zero (u : lp (fun _ : ℕ => ℂ) 2) (E : ℝ)
    (h : ∀ n : ℕ, u (n + 1) + (if n = 0 then 0 else u (n - 1)) + ((0:ℝ) : ℂ) * u n
      = (E : ℂ) * u n) : u = 0 := by
  have h0 : u 1 = (E : ℂ) * u 0 := by simpa using h 0
  have hrec : ∀ n : ℕ, u (n + 2) = (E : ℂ) * u (n + 1) - u n := by
    intro n
    have := h (n + 1)
    simp at this
    linear_combination this
  let Q : ℕ → ℂ := fun n => u (n + 1) ^ 2 - (E : ℂ) * u (n + 1) * u n + u n ^ 2
  have hQ : ∀ n, Q n = u 0 ^ 2 := by
    intro n
    induction n with
    | zero => simp only [Q, h0]; ring
    | succ k ih =>
      rw [← ih]
      simp only [Q]
      rw [hrec k]
      ring
  have ht := tendsto_zero u
  have ht1 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds 0) :=
    ht.comp (Filter.tendsto_add_atTop_nat 1)
  have hQt : Filter.Tendsto Q Filter.atTop (nhds 0) := by
    have := ((ht1.pow 2).sub ((ht1.const_mul (E : ℂ)).mul ht)).add (ht.pow 2)
    simpa [Q] using this
  have hc : Filter.Tendsto Q Filter.atTop (nhds (u 0 ^ 2)) := by
    have hQe : Q = fun _ => u 0 ^ 2 := funext hQ
    rw [hQe]; exact tendsto_const_nhds
  have hu0 : u 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (tendsto_nhds_unique hc hQt)
  have hall : ∀ n, u n = 0 ∧ u (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hu0, by rw [h0, hu0, mul_zero]⟩
    | succ k ih => exact ⟨ih.2, by rw [hrec k, ih.1, ih.2]; ring⟩
  ext n
  simp [(hall n).1]

end OMA.D350384

open MeasureTheory OMA.D350384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350384.main) := by
  intro hmain
  have hp : (1/2 : NNReal) ≤ 1 := by norm_num
  have h := hmain (1/2) hp (by norm_num) (by norm_num) (fun _ => 0)
  have : ∀ i : ℕ, IsProbabilityMeasure
      ((fun _ : ℕ => (PMF.bernoulli (1/2) hp).toMeasure) i) := fun _ => inferInstance
  have hne : (Measure.infinitePi
      (fun _ : ℕ => (PMF.bernoulli (1/2) hp).toMeasure)) ≠ 0 := by
    exact IsProbabilityMeasure.ne_zero _
  obtain ⟨ω, hω⟩ := h.exists
  have hbot : OMA.S_mo_350384.eigenspanHalf (fun n => (fun _ : Bool => (0:ℝ)) (ω n)) = ⊥ := by
    rw [OMA.S_mo_350384.eigenspanHalf, Submodule.span_eq_bot]
    rintro u ⟨E, hE⟩
    exact eq_zero u E hE
  rw [hbot] at hω
  have hcl := hω.closure_eq
  simp only [Submodule.bot_coe, closure_singleton] at hcl
  let e : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 0 1
  have he : e ≠ 0 := by
    intro h0
    have := congrArg (fun v : lp (fun _ : ℕ => ℂ) 2 => v 0) h0
    simp [e] at this
  have : e ∈ ({0} : Set (lp (fun _ : ℕ => ℂ) 2)) := by rw [hcl]; trivial
  exact he this
