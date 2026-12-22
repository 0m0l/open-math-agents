import OMAStatements.S_mo_416934

open OMA.S_mo_416934
open Filter Set
open scoped Topology

namespace OMA.P_mo_416934

lemma logd (t r : ℝ) (ht : t < 1) (hr : -1 < r) :
    deriv (fun s : ℝ => Real.log (radial t s)) r = -2 / (1 + r) := by
  have hn : 1 + r ≠ 0 := by linarith
  have ht0 : 1 - t ≠ 0 := by linarith
  have hc : 2 * (1 - t) ≠ 0 := by positivity
  have ha := (hasDerivAt_id r).const_add 1
  have hb := ha.pow 2
  have hd := (hasDerivAt_const r (2 * (1 - t))).div hb (pow_ne_zero 2 hn)
  have he := hd.log (div_ne_zero hc (pow_ne_zero 2 hn))
  change deriv (fun s : ℝ => Real.log (2 * (1 - t) / (1 + s)^2)) r = _
  change HasDerivAt (fun s : ℝ => Real.log (2 * (1 - t) / (1+s)^2)) _ r at he
  rw [he.deriv]
  change (0 * (1+r)^2 - 2*(1-t)*(2*(1+r)^1*1)) / ((1+r)^2)^2 /
    (2*(1-t)/(1+r)^2) = -2/(1+r)
  field_simp
  <;> ring

lemma ricci (t : ℝ) (z : ℂ) (ht : t < 1) :
    ricciCoefficient t z = 2 / (1 + Complex.normSq z)^2 := by
  let r := Complex.normSq z
  have hr : 0 ≤ r := Complex.normSq_nonneg z
  have hn : 1 + r ≠ 0 := by linarith
  unfold ricciCoefficient
  change -deriv (fun q : ℝ => q * deriv (fun s : ℝ => Real.log (radial t s)) q) r = _
  have he : (fun q : ℝ => q * deriv (fun s : ℝ => Real.log (radial t s)) q) =ᶠ[𝓝 r]
      (fun q : ℝ => (-2 * q) / (1 + q)) := by
    filter_upwards [Ioi_mem_nhds (show -1 < r by linarith)] with q hq
    rw [logd t q ht hq]
    ring
  rw [he.deriv_eq]
  have hd := ((hasDerivAt_id r).const_mul (-2 : ℝ)).div
    ((hasDerivAt_id r).const_add 1) hn
  change HasDerivAt (fun q : ℝ => (-2*q)/(1+q)) _ r at hd
  rw [hd.deriv]
  change -((-2*1*(1+r)-(-2*r)*1)/(1+r)^2) = 2 / (1+r)^2
  field_simp
  <;> ring

end OMA.P_mo_416934

theorem OMA.solution : type_of% @OMA.S_mo_416934.main := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hasDerivAt_inv hz
  · intro t z hz
    have h : Complex.normSq z ≠ 0 := mt Complex.normSq_eq_zero.mp hz
    have hp := Complex.normSq_nonneg z
    have hn : 1 + Complex.normSq z ≠ 0 := by linarith
    simp only [metricCoefficient, radial, Complex.normSq_inv, Complex.normSq_neg,
      pow_two, Complex.normSq_mul]
    field_simp
    <;> ring
  · intro t ht ht' z
    unfold metricCoefficient radial
    have := Complex.normSq_nonneg z
    positivity
  · intro t ht ht' z
    rw [OMA.P_mo_416934.ricci t z ht']
    unfold metricCoefficient radial
    have hd := (((hasDerivAt_id t).const_sub 1).const_mul 2).div_const
        ((1 + Complex.normSq z)^2)
    change HasDerivAt (fun s : ℝ => 2 * (1 - s) / (1+Complex.normSq z)^2)
      (2*(-1)/(1+Complex.normSq z)^2) t at hd
    have hh : 2 * (-1 : ℝ) / (1+Complex.normSq z)^2 =
        -(2 / (1+Complex.normSq z)^2) := by ring
    rw [hh] at hd
    exact hd
  · intro hc
    obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    let a : ℝ := max R 1 + 1
    have ha : 1 ≤ a := by dsimp [a]; linarith [le_max_right R (1 : ℝ)]
    have haR : R < a := by dsimp [a]; linarith [le_max_left R (1 : ℝ)]
    have hp : 0 < 2 * (a*a) := by positivity
    have hm : (a : ℂ) ∈ unitFramesAtOrigin := by
      refine ⟨1 - 1 / (2*(a*a)), ?_, ?_, ?_⟩
      · have h : 1 / (2*(a*a)) ≤ 1 := (div_le_iff₀ hp).2 (by nlinarith)
        linarith
      · have h : 0 < 1 / (2*(a*a)) := by positivity
        linarith
      · simp only [metricCoefficient, radial, Complex.normSq_zero, add_zero, one_pow,
          div_one, Complex.normSq_ofReal]
        field_simp
        <;> ring
    have hb := hR (a : ℂ) hm
    rw [Complex.norm_of_nonneg (by linarith : 0 ≤ a)] at hb
    linarith
