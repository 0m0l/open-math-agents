import OMAStatements.S_mo_211296
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Filter

namespace OMA.SphereProof

open OMA.S_mo_211296

private theorem half_angle (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h : 2 * (x / 2) = x := by ring
  nlinarith [h ▸ (Real.cos_two_mul_eq_one_sub (x := x / 2))]

private theorem component_bound (x y : ℝ) :
    |Real.sin x * (1 - Real.cos y)| ≤ |x| * (y ^ 2 / 2) := by
  have hcos : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
  have hy : 1 - Real.cos y ≤ y ^ 2 / 2 := by
    rw [half_angle]
    nlinarith [Real.sin_sq_le_sq (x := y / 2)]
  rw [abs_mul, abs_of_nonneg hcos]
  exact mul_le_mul (Real.abs_sin_le_abs) hy hcos (abs_nonneg x)

private theorem distance_formula (t s : ℝ) :
    dist3 (F t s) (G t s) =
      Real.sqrt ((Real.sin t * (1 - Real.cos s)) ^ 2 +
                 (Real.sin s * (1 - Real.cos t)) ^ 2) := by
  unfold dist3 normSq3 F G
  congr 1
  ring

private theorem cubic_bound (t s : ℝ) :
    dist3 (F t s) (G t s) ≤ (1 / 2 : ℝ) * |s * t| * (|s| + |t|) := by
  let a := Real.sin t * (1 - Real.cos s)
  let b := Real.sin s * (1 - Real.cos t)
  rw [distance_formula]
  change Real.sqrt (a ^ 2 + b ^ 2) ≤ _
  calc
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
      calc
        Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt ((|a| + |b|) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
        _ = |a| + |b| := Real.sqrt_sq (by positivity)
    _ ≤ |t| * (s ^ 2 / 2) + |s| * (t ^ 2 / 2) :=
      add_le_add (component_bound t s) (component_bound s t)
    _ = _ := by
      rw [abs_mul, ← sq_abs s, ← sq_abs t]
      ring

private theorem sin_factor (x : ℝ) (hx : x ≠ 0) :
    Real.sin x = x * Real.sinc x := by
  rw [Real.sinc_of_ne_zero hx]
  field_simp

private theorem diagonal_limit :
    Tendsto (fun x : ℝ => dist3 (F x x) (G x x) / x ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt 2)) := by
  let f : ℝ → ℝ := fun x => Real.sqrt 2 / 2 * |Real.sinc x| * Real.sinc (x / 2) ^ 2
  have hs : Continuous (fun x : ℝ => Real.sinc (x / 2)) :=
    Real.continuous_sinc.comp (continuous_id.div_const 2)
  have hf : Continuous f :=
    (continuous_const.mul Real.continuous_sinc.abs).mul (hs.pow 2)
  have htwo : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hpos : 0 < Real.sqrt 2 := by positivity
    apply (eq_div_iff hpos.ne').2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hf0 : f 0 = 1 / Real.sqrt 2 := by
    simpa [f] using htwo
  have hlim : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hf0] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hxhalf : x / 2 ≠ 0 := by positivity
  have hdist : dist3 (F x x) (G x x) =
      Real.sqrt 2 * |Real.sin x| * (1 - Real.cos x) := by
    rw [distance_formula, ← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    ring
  change f x = _
  rw [hdist, half_angle, sin_factor x hx'.ne', sin_factor (x / 2) hxhalf,
    abs_mul, abs_of_pos hx']
  dsimp [f]
  field_simp [hx'.ne']

end OMA.SphereProof

open OMA.S_mo_211296 OMA.SphereProof

theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  refine ⟨?_, ?_, ?_, distance_formula, cubic_bound, diagonal_limit⟩
  · intro t s
    constructor
    · unfold normSq3 F
      change (Real.sin t * Real.cos s) ^ 2 + Real.sin s ^ 2 +
        (Real.cos t * Real.cos s) ^ 2 = 1
      linear_combination Real.cos s ^ 2 * Real.sin_sq_add_cos_sq t +
        Real.sin_sq_add_cos_sq s
    · unfold normSq3 G
      change Real.sin t ^ 2 + (Real.sin s * Real.cos t) ^ 2 +
        (Real.cos t * Real.cos s) ^ 2 = 1
      linear_combination Real.cos t ^ 2 * Real.sin_sq_add_cos_sq s +
        Real.sin_sq_add_cos_sq t
  · intro t
    simp [F, G]
  · intro s
    simp [F, G]
