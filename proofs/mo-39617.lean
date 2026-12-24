import OMAStatements.S_mo_39617
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Piecewise
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

open OMA.S_mo_39617

open scoped InnerProductSpace

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projections on a unit normal are bounded by the squared chord length when both
tangent balls of radius `r` avoid the other end of the chord. -/
theorem normalChord {r : ℝ} (hr : 0 < r) {w n : E} (hn : ‖n‖ = 1)
    (hPlus : r ≤ ‖w + r • n‖) (hMinus : r ≤ ‖w - r • n‖) :
    2 * r * |⟪w, n⟫_ℝ| ≤ ‖w‖ ^ 2 := by
  have hp := pow_le_pow_left₀ hr.le hPlus 2
  have hm := pow_le_pow_left₀ hr.le hMinus 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, hn,
    real_inner_smul_right] at hp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, hn,
    real_inner_smul_right] at hm
  rcases le_total 0 ⟪w, n⟫_ℝ with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [hm]
  · rw [abs_of_nonpos h]
    nlinarith only [hp]

/-- Non-intersection of opposite tangent balls gives a joint bound on normal variation
and on the normal component of the chord. -/
theorem oppositeBallCenters {r : ℝ} (hr : 0 < r) {w n m : E}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hPlus : 2 * r ≤ ‖w + r • (n + m)‖)
    (hMinus : 2 * r ≤ ‖w - r • (n + m)‖) :
    r ^ 2 * ‖n - m‖ ^ 2 + 2 * r * |⟪w, n + m⟫_ℝ| ≤ ‖w‖ ^ 2 := by
  have hs : ‖n + m‖ ^ 2 + ‖n - m‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hn, hm]
    ring
  have hbalance := congrArg (fun s : ℝ => r ^ 2 * s) hs
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) hPlus 2
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) hMinus 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le,
    real_inner_smul_right] at hp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le,
    real_inner_smul_right] at hq
  rcases le_total 0 ⟪w, n + m⟫_ℝ with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [hq, hbalance]
  · rw [abs_of_nonpos h]
    nlinarith only [hp, hbalance]

end Slot7.MO39617

open Filter
open scoped Topology InnerProductSpace

namespace Slot7.MO39617

private theorem secondDeriv_nonneg {f f' : ℝ → ℝ} {t a : ℝ}
    (hD : ∀ᶠ s in 𝓝 t, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' a t)
    (hMin : IsLocalMin f t) : 0 ≤ a := by
  have hdf : deriv f =ᶠ[𝓝 t] f' := hD.mono fun _ h => h.deriv
  have hddf : deriv (deriv f) t = a := hdf.deriv_eq.trans h2.deriv
  have hFirst : deriv f t = 0 := by
    rw [hD.self_of_nhds.deriv]
    exact hMin.hasDerivAt_eq_zero hD.self_of_nhds
  by_contra! ha
  have hMax : IsLocalMax f t :=
    isLocalMax_of_deriv_deriv_neg (hddf.symm ▸ ha) hFirst hD.self_of_nhds.continuousAt
  have hConstant : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hMin, hMax] with s hs hs'
    exact le_antisymm hs' hs
  have hZero : deriv (deriv f) t = 0 := by
    rw [hConstant.deriv.deriv_eq]
    simp
  linarith only [hZero, hddf, ha]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem acceleration_towards_center {a v : ℝ → E} {t r : ℝ} {acc n : E}
    (hr : 0 < r) (hn : ‖n‖ = 1)
    (hD : ∀ᶠ s in 𝓝 t, HasDerivAt a (v s) s) (hV : HasDerivAt v acc t)
    (hBall : ∀ᶠ s in 𝓝 t, r ≤ ‖a s - (a t + r • n)‖) :
    r * ⟪n, acc⟫_ℝ ≤ ‖v t‖ ^ 2 := by
  let center := a t + r • n
  let f (s : ℝ) := ‖a s - center‖ ^ 2
  let df (s : ℝ) := 2 * ⟪a s - center, v s⟫_ℝ
  have hfD : ∀ᶠ s in 𝓝 t, HasDerivAt f (df s) s :=
    hD.mono fun _ h => (h.sub_const center).norm_sq
  have hfMin : IsLocalMin f t := by
    have hfAt : f t = r ^ 2 := by
      change ‖a t - (a t + r • n)‖ ^ 2 = r ^ 2
      rw [show a t - (a t + r • n) = -(r • n) by abel]
      simp [norm_smul, hn, abs_of_nonneg hr.le]
    filter_upwards [hBall] with s hs
    rw [hfAt]
    exact pow_le_pow_left₀ hr.le hs 2
  have hdfD := ((hD.self_of_nhds.sub_const center).inner ℝ hV).const_mul 2
  have hAt : a t - center = -(r • n) := by dsimp [center]; abel
  rw [hAt, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hdfD
  have hSecond := secondDeriv_nonneg hfD hdfD hfMin
  linarith only [hSecond]

/-- The acceleration of an ambient curve whose acceleration is normal is bounded by the
inverse common tangent-ball radius times the squared speed. -/
theorem normal_acceleration_bound {a v : ℝ → E} {t r : ℝ} {acc n : E}
    (hr : 0 < r) (hn : ‖n‖ = 1)
    (hD : ∀ᶠ s in 𝓝 t, HasDerivAt a (v s) s) (hV : HasDerivAt v acc t)
    (hPlus : ∀ᶠ s in 𝓝 t, r ≤ ‖a s - (a t + r • n)‖)
    (hMinus : ∀ᶠ s in 𝓝 t, r ≤ ‖a s - (a t - r • n)‖)
    (hNormal : ∃ k : ℝ, acc = k • n) :
    r * ‖acc‖ ≤ ‖v t‖ ^ 2 := by
  have hp := acceleration_towards_center hr hn hD hV hPlus
  have hm := acceleration_towards_center (n := -n) hr (by simpa using hn) hD hV
    (by simpa [sub_eq_add_neg] using hMinus)
  obtain ⟨k, rfl⟩ := hNormal
  simp [real_inner_smul_right, hn] at hp hm
  simp only [norm_smul, Real.norm_eq_abs, hn, mul_one]
  rcases le_total 0 k with h | h
  · simpa [abs_of_nonneg h] using hp
  · simpa [abs_of_nonpos h, mul_neg] using hm

end Slot7.MO39617

open Set MeasureTheory
open scoped InnerProductSpace Interval

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-sided energy identity for two paths with matching speeds on one smooth segment.
Retaining the endpoint terms lets the identity telescope across a break in one path. -/
theorem equalSpeed_energy_segment {l r : ℝ} {a b va vb aa : ℝ → E} (hlr : l ≤ r)
    (ha : ∀ t ∈ Ioo l r, HasDerivAt a (va t) t)
    (hb : ∀ t ∈ Ioo l r, HasDerivAt b (vb t) t)
    (hva : ∀ t ∈ Ioo l r, HasDerivAt va (aa t) t)
    (ca : ContinuousOn a (Icc l r)) (cb : ContinuousOn b (Icc l r))
    (cva : ContinuousOn va (Icc l r)) (cvb : ContinuousOn vb (Icc l r))
    (caa : ContinuousOn aa (Icc l r))
    (hspeed : ∀ t ∈ Icc l r, ‖va t‖ = ‖vb t‖) :
    (∫ t in l..r, ‖va t - vb t‖ ^ 2) =
      2 * (⟪va r, a r - b r⟫_ℝ - ⟪va l, a l - b l⟫_ℝ -
        ∫ t in l..r, ⟪aa t, a t - b t⟫_ℝ) := by
  have cvel : ContinuousOn (fun t => ⟪va t, va t - vb t⟫_ℝ) (Icc l r) :=
    cva.inner (cva.sub cvb)
  have cacc : ContinuousOn (fun t => ⟪aa t, a t - b t⟫_ℝ) (Icc l r) :=
    caa.inner (ca.sub cb)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (cva.inner (ca.sub cb))
    (fun t ht => (hva t ht).inner ℝ ((ha t ht).sub (hb t ht)))
    ((cvel.add cacc).intervalIntegrable_of_Icc hlr)
  simp only [Pi.sub_apply] at hftc
  rw [intervalIntegral.integral_add (cvel.intervalIntegrable_of_Icc hlr)
    (cacc.intervalIntegrable_of_Icc hlr)] at hftc
  have hEnergy : (∫ t in l..r, ‖va t - vb t‖ ^ 2) =
      2 * (∫ t in l..r, ⟪va t, va t - vb t⟫_ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change ‖va t - vb t‖ ^ 2 = 2 * ⟪va t, va t - vb t⟫_ℝ
    rw [uIcc_of_le hlr] at ht
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hspeed t ht]
    ring
  linarith only [hEnergy, hftc]

end Slot7.MO39617

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithmic derivative of the positive cosine ground state. -/
noncomputable def wirtingerWeight (k t : ℝ) : ℝ :=
  -k * Real.tan (k * (t - 1 / 2))

theorem hasDerivAt_wirtingerWeight {k t : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (wirtingerWeight k) (-(k ^ 2) - wirtingerWeight k t ^ 2) t := by
  have hlo := mul_le_mul_of_nonneg_left (show -(1 / 2 : ℝ) ≤ t - 1 / 2 by linarith [ht.1]) hk₀
  have hhi := mul_le_mul_of_nonneg_left (show t - 1 / 2 ≤ (1 / 2 : ℝ) by linarith [ht.2]) hk₀
  have hcos : Real.cos (k * (t - 1 / 2)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have harg : HasDerivAt (fun x : ℝ => k * (x - 1 / 2)) k t := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id t).sub_const (1 / 2)).const_mul k
  have h := ((Real.hasDerivAt_tan hcos).comp t harg).const_mul (-k)
  change HasDerivAt (wirtingerWeight k)
    (-k * ((1 / Real.cos (k * (t - 1 / 2)) ^ 2) * k)) t at h
  rw [← Real.inv_one_add_tan_sq hcos, one_div, inv_inv] at h
  convert h using 1
  unfold wirtingerWeight
  ring

/-- The ground-state estimate on one closed interval, with its boundary term retained. -/
theorem wirtinger_interval {w v : ℝ → E} {a b k : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hk₀ : 0 ≤ k) (hk₁ : k < Real.pi)
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t) :
    k ^ 2 * (∫ t in a..b, ‖w t‖ ^ 2) +
      (wirtingerWeight k b * ‖w b‖ ^ 2 - wirtingerWeight k a * ‖w a‖ ^ 2)
        ≤ ∫ t in a..b, ‖v t‖ ^ 2 := by
  let u := wirtingerWeight k
  let G := fun t => u t * ‖w t‖ ^ 2
  let G' := fun t => (-(k ^ 2) - u t ^ 2) * ‖w t‖ ^ 2 + u t * (2 * ⟪w t, v t⟫)
  have hu' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt u (-(k ^ 2) - u t ^ 2) t :=
    hasDerivAt_wirtingerWeight hk₀ hk₁ ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hu : ContinuousOn u (Icc a b) := fun t ht => (hu' t ht).continuousAt.continuousWithinAt
  have hGw : ContinuousOn (fun t => ‖w t‖ ^ 2) (Icc a b) := hw.norm.pow 2
  have hG : ContinuousOn G (Icc a b) := hu.mul hGw
  have hG' : ContinuousOn G' (Icc a b) :=
    ((continuousOn_const.sub (hu.pow 2)).mul hGw).add
      (hu.mul (continuousOn_const.mul (hw.inner (𝕜 := ℝ) hv)))
  have hderG (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt G (G' t) t :=
    (hu' t ⟨ht.1.le, ht.2.le⟩).mul (hd t ht).norm_sq
  have hG'int := hG'.intervalIntegrable_of_Icc (μ := volume) hab
  have hWint := (continuousOn_const.mul hGw : ContinuousOn
    (fun t => k ^ 2 * ‖w t‖ ^ 2) (Icc a b)).intervalIntegrable_of_Icc (μ := volume) hab
  have hVint := (hv.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hineq (t : ℝ) (_ : t ∈ Icc a b) :
      k ^ 2 * ‖w t‖ ^ 2 + G' t ≤ ‖v t‖ ^ 2 := by
    have hsq := sq_nonneg ‖v t - u t • w t‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (w t) (v t)] at hsq
    dsimp [G']
    nlinarith only [hsq]
  have h := intervalIntegral.integral_mono_on hab (hWint.add hG'int) hVint hineq
  rw [intervalIntegral.integral_add hWint hG'int] at h
  simp only [Pi.mul_apply, Pi.pow_apply] at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG hderG hG'int] at h
  exact h

/-- The Dirichlet estimate for two smooth pieces meeting continuously at one point. -/
theorem wirtinger_two_intervals {w v₁ v₂ : ℝ → E} {c k : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hk₀ : 0 ≤ k) (hk₁ : k < Real.pi)
    (hw : ContinuousOn w (Icc 0 1)) (hw₀ : w 0 = 0) (hw₁ : w 1 = 0)
    (hv₁ : ContinuousOn v₁ (Icc 0 c)) (hv₂ : ContinuousOn v₂ (Icc c 1))
    (hd₁ : ∀ t ∈ Ioo 0 c, HasDerivAt w (v₁ t) t)
    (hd₂ : ∀ t ∈ Ioo c 1, HasDerivAt w (v₂ t) t) :
    k ^ 2 * (∫ t in (0 : ℝ)..1, ‖w t‖ ^ 2) ≤
      (∫ t in 0..c, ‖v₁ t‖ ^ 2) + ∫ t in c..1, ‖v₂ t‖ ^ 2 := by
  have hwL : ContinuousOn w (Icc 0 c) :=
    hw.mono fun _ ht => ⟨ht.1, ht.2.trans hc₁⟩
  have hwR : ContinuousOn w (Icc c 1) :=
    hw.mono fun _ ht => ⟨hc₀.trans ht.1, ht.2⟩
  have hL := wirtinger_interval le_rfl hc₀ hc₁ hk₀ hk₁ hwL hv₁ hd₁
  have hR := wirtinger_interval hc₀ hc₁ le_rfl hk₀ hk₁ hwR hv₂ hd₂
  simp only [hw₀, hw₁, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero, zero_sub] at hL hR
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := fun t : ℝ => ‖w t‖ ^ 2)
    ((hwL.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hc₀)
    ((hwR.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hc₁), mul_add]
  linarith only [hL, hR]

/-- The sharp constant, obtained without evaluating the weight at its limiting singularities. -/
theorem wirtinger_two_intervals_sharp {w v₁ v₂ : ℝ → E} {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hw : ContinuousOn w (Icc 0 1)) (hw₀ : w 0 = 0) (hw₁ : w 1 = 0)
    (hv₁ : ContinuousOn v₁ (Icc 0 c)) (hv₂ : ContinuousOn v₂ (Icc c 1))
    (hd₁ : ∀ t ∈ Ioo 0 c, HasDerivAt w (v₁ t) t)
    (hd₂ : ∀ t ∈ Ioo c 1, HasDerivAt w (v₂ t) t) :
    Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, ‖w t‖ ^ 2) ≤
      (∫ t in 0..c, ‖v₁ t‖ ^ 2) + ∫ t in c..1, ‖v₂ t‖ ^ 2 := by
  let Q := ∫ t in (0 : ℝ)..1, ‖w t‖ ^ 2
  let D := (∫ t in 0..c, ‖v₁ t‖ ^ 2) + ∫ t in c..1, ‖v₂ t‖ ^ 2
  change Real.pi ^ 2 * Q ≤ D
  by_contra! h
  have hD : 0 ≤ D :=
    add_nonneg (intervalIntegral.integral_nonneg_of_forall hc₀ fun _ => sq_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hc₁ fun _ => sq_nonneg _)
  have hQ : 0 < Q :=
    pos_of_mul_pos_right (lt_of_le_of_lt hD h) (sq_nonneg _)
  have hx : D / Q < Real.pi ^ 2 :=
    (div_lt_iff₀ hQ).mpr h
  let x := (D / Q + Real.pi ^ 2) / 2
  have hx₀ : 0 ≤ x :=
    div_nonneg (add_nonneg (div_nonneg hD hQ.le) (sq_nonneg _)) (by norm_num)
  have hx₁ : x < Real.pi ^ 2 := by dsimp [x]; linarith
  have hsingle := wirtinger_two_intervals hc₀ hc₁ (Real.sqrt_nonneg x)
    ((Real.sqrt_lt hx₀ Real.pi_pos.le).mpr hx₁) hw hw₀ hw₁ hv₁ hv₂ hd₁ hd₂
  change Real.sqrt x ^ 2 * Q ≤ D at hsingle
  rw [Real.sq_sqrt hx₀] at hsingle
  have hstrict : D / Q < x := by dsimp [x]; linarith
  exact (not_lt_of_ge hsingle) ((div_lt_iff₀ hQ).mp hstrict)

end Slot7.MO39617

open Set MeasureTheory
open scoped InnerProductSpace Interval

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A one-sided energy comparison with one possible break in the competing path. -/
theorem equalSpeed_comparison {a b v u₁ u₂ acc : ℝ → E} {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : ∀ t ∈ Ioo 0 1, HasDerivAt a (v t) t)
    (hv : ∀ t ∈ Ioo 0 1, HasDerivAt v (acc t) t)
    (hb₁ : ∀ t ∈ Ioo 0 s, HasDerivAt b (u₁ t) t)
    (hb₂ : ∀ t ∈ Ioo s 1, HasDerivAt b (u₂ t) t)
    (ca : ContinuousOn a (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1))
    (cv : ContinuousOn v (Icc 0 1)) (cacc : ContinuousOn acc (Icc 0 1))
    (cu₁ : ContinuousOn u₁ (Icc 0 s)) (cu₂ : ContinuousOn u₂ (Icc s 1))
    (hspeed₁ : ∀ t ∈ Icc 0 s, ‖v t‖ = ‖u₁ t‖)
    (hspeed₂ : ∀ t ∈ Icc s 1, ‖v t‖ = ‖u₂ t‖)
    (hStart : a 0 = b 0) (hEnd : a 1 = b 1)
    (hRoom : ∀ t ∈ Ioo 0 1, a t ≠ b t →
      -2 * ⟪acc t, a t - b t⟫_ℝ < Real.pi ^ 2 * ‖a t - b t‖ ^ 2) :
    ∀ t ∈ Ioo 0 1, a t = b t := by
  have subL : Icc 0 s ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans hs₁⟩
  have subR : Icc s 1 ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨hs₀.trans ht.1, ht.2⟩
  have hiL : Ioo 0 s ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans_le hs₁⟩
  have hiR : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ⟨hs₀.trans_lt ht.1, ht.2⟩
  have hLeft := equalSpeed_energy_segment hs₀ (fun t ht => ha t (hiL ht)) hb₁
    (fun t ht => hv t (hiL ht)) (ca.mono subL) (cb.mono subL)
    (cv.mono subL) cu₁ (cacc.mono subL) hspeed₁
  have hRight := equalSpeed_energy_segment hs₁ (fun t ht => ha t (hiR ht)) hb₂
    (fun t ht => hv t (hiR ht)) (ca.mono subR) (cb.mono subR)
    (cv.mono subR) cu₂ (cacc.mono subR) hspeed₂
  simp only [hStart, hEnd, sub_self, inner_zero_right, sub_zero, zero_sub] at hLeft hRight
  let w (t : ℝ) := a t - b t
  have hw : ContinuousOn w (Icc 0 1) := ca.sub cb
  have hIntegrand : ContinuousOn (fun t => ⟪acc t, w t⟫_ℝ) (Icc 0 1) := cacc.inner hw
  have hJoin := intervalIntegral.integral_add_adjacent_intervals
    ((hIntegrand.mono subL).intervalIntegrable_of_Icc (μ := volume) hs₀)
    ((hIntegrand.mono subR).intervalIntegrable_of_Icc (μ := volume) hs₁)
  have hWirtinger := wirtinger_two_intervals_sharp hs₀ hs₁ hw (sub_eq_zero.mpr hStart)
    (sub_eq_zero.mpr hEnd) ((cv.mono subL).sub cu₁) ((cv.mono subR).sub cu₂)
    (fun t ht => (ha t (hiL ht)).sub (hb₁ t ht)) (fun t ht => (ha t (hiR ht)).sub (hb₂ t ht))
  intro t ht
  by_contra hne
  have hStrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const.mul hIntegrand) (continuousOn_const.mul (hw.norm.pow 2))
    (fun x hx => by
      by_cases hEq : a x = b x
      · simp [w, hEq]
      by_cases hOne : x = 1
      · subst x
        exact (hEq hEnd).elim
      exact (hRoom x ⟨hx.1, hx.2.lt_of_ne hOne⟩ hEq).le)
    ⟨t, ⟨ht.1.le, ht.2.le⟩, hRoom t ht hne⟩
  simp only [Pi.mul_apply, Pi.pow_apply] at hStrict
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hStrict
  simp only [Pi.sub_apply] at hWirtinger
  change (∫ x in (0 : ℝ)..s, ⟪acc x, w x⟫_ℝ) + ∫ x in s..1, ⟪acc x, w x⟫_ℝ =
    ∫ x in (0 : ℝ)..1, ⟪acc x, w x⟫_ℝ at hJoin
  change (∫ x in (0 : ℝ)..s, ‖v x - u₁ x‖ ^ 2) =
    2 * (⟪v s, w s⟫_ℝ - ∫ x in (0 : ℝ)..s, ⟪acc x, w x⟫_ℝ) at hLeft
  change (∫ x in s..(1 : ℝ), ‖v x - u₂ x‖ ^ 2) =
    2 * (-⟪v s, w s⟫_ℝ - ∫ x in s..(1 : ℝ), ⟪acc x, w x⟫_ℝ) at hRight
  linarith only [hLeft, hRight, hJoin, hStrict, hWirtinger]

end Slot7.MO39617

open Set Filter
open scoped Topology InnerProductSpace

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A normal-acceleration curve whose rolling radii strictly exceed its length divided by
`π` cannot have a distinct equal-speed competitor. The competitor may have one break. -/
theorem geodesic_prefix_unique {S : Set E} {a b : ℝ → E}
    {v u₁ u₂ acc : ℝ → E} {s c : ℝ}
    (hc : 0 < c) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : ∀ t ∈ Ioo 0 1, HasDerivAt a (v t) t)
    (hv : ∀ t ∈ Ioo 0 1, HasDerivAt v (acc t) t)
    (hb₁ : ∀ t ∈ Ioo 0 s, HasDerivAt b (u₁ t) t)
    (hb₂ : ∀ t ∈ Ioo s 1, HasDerivAt b (u₂ t) t)
    (ca : ContinuousOn a (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1))
    (cv : ContinuousOn v (Icc 0 1)) (cacc : ContinuousOn acc (Icc 0 1))
    (cu₁ : ContinuousOn u₁ (Icc 0 s)) (cu₂ : ContinuousOn u₂ (Icc s 1))
    (hspeed : ∀ t ∈ Icc 0 1, ‖v t‖ = c)
    (hspeed₁ : ∀ t ∈ Icc 0 s, ‖u₁ t‖ = c)
    (hspeed₂ : ∀ t ∈ Icc s 1, ‖u₂ t‖ = c)
    (hStart : a 0 = b 0) (hEnd : a 1 = b 1)
    (haMem : MapsTo a (Icc 0 1) S) (hbMem : MapsTo b (Icc 0 1) S)
    (hRoll : ∀ t ∈ Ioo 0 1, ∃ n r, ‖n‖ = 1 ∧ c / Real.pi < r ∧
      (∃ k : ℝ, acc t = k • n) ∧ RollingPair S (a t) n r) :
    ∀ t ∈ Ioo 0 1, a t = b t := by
  refine equalSpeed_comparison hs₀ hs₁ ha hv hb₁ hb₂ ca cb cv cacc cu₁ cu₂
    (fun t ht => (hspeed t ⟨ht.1, ht.2.trans hs₁⟩).trans (hspeed₁ t ht).symm)
    (fun t ht => (hspeed t ⟨hs₀.trans ht.1, ht.2⟩).trans (hspeed₂ t ht).symm)
    hStart hEnd ?_
  intro t ht hne
  obtain ⟨n, r, hn, hr, ⟨k, hk⟩, hBalls⟩ := hRoll t ht
  have hrPos : 0 < r := (div_pos hc Real.pi_pos).trans hr
  have hEvent : ∀ᶠ x in 𝓝 t, x ∈ Ioo 0 1 := isOpen_Ioo.mem_nhds ht
  have hBoth : ∀ᶠ x in 𝓝 t,
      r ≤ ‖a x - (a t + r • n)‖ ∧ r ≤ ‖a x - (a t - r • n)‖ :=
    hEvent.mono fun x hx => hBalls _ (haMem ⟨hx.1.le, hx.2.le⟩)
  have hAcc := normal_acceleration_bound hrPos hn (hEvent.mono ha) (hv t ht)
    (hBoth.mono fun _ h => h.1) (hBoth.mono fun _ h => h.2) ⟨k, hk⟩
  have hK : r * |k| ≤ c ^ 2 := by
    simpa [hk, norm_smul, Real.norm_eq_abs, hn, hspeed t ⟨ht.1.le, ht.2.le⟩] using hAcc
  let w := a t - b t
  obtain ⟨hPlus, hMinus⟩ := hBalls _ (hbMem ⟨ht.1.le, ht.2.le⟩)
  have hP : r ≤ ‖w + r • n‖ := by
    rw [show w + r • n = -(b t - (a t + r • n)) by dsimp [w]; abel, norm_neg]
    exact hPlus
  have hM : r ≤ ‖w - r • n‖ := by
    rw [show w - r • n = -(b t - (a t - r • n)) by dsimp [w]; abel, norm_neg]
    exact hMinus
  have hProduct := mul_le_mul hK (normalChord hrPos hn hP hM)
    (by positivity : 0 ≤ 2 * r * |⟪w, n⟫_ℝ|) (sq_nonneg c)
  have hScale : r ^ 2 * (-2 * ⟪acc t, w⟫_ℝ) ≤ c ^ 2 * ‖w‖ ^ 2 := by
    calc
      r ^ 2 * (-2 * ⟪acc t, w⟫_ℝ) ≤ r ^ 2 * (2 * |⟪acc t, w⟫_ℝ|) := by
        have h := mul_le_mul_of_nonneg_left (neg_le_abs ⟪acc t, w⟫_ℝ) (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_left (by simpa [mul_neg] using h) (sq_nonneg r)
      _ = r * |k| * (2 * r * |⟪w, n⟫_ℝ|) := by
        rw [hk, real_inner_smul_left, abs_mul, real_inner_comm n w]
        ring
      _ ≤ c ^ 2 * ‖w‖ ^ 2 := hProduct
  have hCR : c < r * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hr
  have hSq : c ^ 2 < r ^ 2 * Real.pi ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hCR) (by positivity : 0 < r * Real.pi + c)]
  have hW : 0 < ‖w‖ ^ 2 := by
    have hw : w ≠ 0 := sub_ne_zero.mpr hne
    exact pow_pos (norm_pos_iff.mpr hw) _
  have hFinal := hScale.trans_lt (mul_lt_mul_of_pos_right hSq hW)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  simpa [mul_assoc, w] using hFinal

end Slot7.MO39617

open Set Filter
open scoped Topology

namespace Slot7.MO39617

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem compare_longer {S : Set E} {n : E → E} {A B : ℝ}
    (hn : ∀ x ∈ S, ‖n x‖ = 1) (hB : 0 < B) (hAB : B ≤ A)
    (long : UnitSpeedSurfaceGeodesic S n A) (short : UnitSpeedSurfaceGeodesic S n B)
    (hp : long.pos 0 = short.pos 0) (hq : long.pos A = short.pos B)
    (hdistinct : long.vel 0 ≠ short.vel 0) :
    ∃ t ∈ Icc 0 A, ¬ ∃ r, (A + B) / (2 * Real.pi) < r ∧
      RollingPair S (long.pos t) (n (long.pos t)) r := by
  by_contra! hex
  let c : ℝ := (A + B) / 2
  let s : ℝ := B / c
  have hc : 0 < c := by dsimp [c]; linarith
  have hcA : c ≤ A := by dsimp [c]; linarith
  have hcB : B ≤ c := by dsimp [c]; linarith
  have hs : 0 < s := div_pos hB hc
  have hs₁ : s ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using hcB)
  have hcs : c * s = B := by dsimp [s]; field_simp
  have htotal : 2 * c = A + B := by dsimp [c]; ring
  let f (t : ℝ) := c * t
  let g (t : ℝ) := 2 * c - c * t
  have hfA : MapsTo f (Icc 0 1) (Icc 0 A) := by
    intro t ht
    exact ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans (by simpa using hcA)⟩
  have hfB : MapsTo f (Icc 0 s) (Icc 0 B) := by
    intro t ht
    exact ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hcs⟩
  have hgA : MapsTo g (Icc s 1) (Icc 0 A) := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left ht.2 hc.le
    have h2 := mul_le_mul_of_nonneg_left ht.1 hc.le
    change 0 ≤ 2*c-c*t ∧ 2*c-c*t ≤ A
    constructor <;> linarith only [h1, h2, hcs, hc, htotal]
  have hfD (t : ℝ) : HasDerivAt f c t := by
    simpa [f] using (hasDerivAt_id t).const_mul c
  have hgD (t : ℝ) : HasDerivAt g (-c) t := by
    simpa [g] using (hfD t).const_sub (2*c)
  let a := long.pos ∘ f
  let v (t : ℝ) := c • long.vel (f t)
  let acc (t : ℝ) := c ^ 2 • long.acc (f t)
  let bL := short.pos ∘ f
  let bR := long.pos ∘ g
  let b (t : ℝ) := if t ≤ s then bL t else bR t
  let u₁ (t : ℝ) := c • short.vel (f t)
  let u₂ (t : ℝ) := (-c) • long.vel (g t)
  have hGlue : bL s = bR s := by
    change short.pos (c*s) = long.pos (2*c-c*s)
    rw [hcs, htotal, add_sub_cancel_right]
    exact hq.symm
  have hbL : EqOn b bL (Icc 0 s) := fun _ ht => if_pos ht.2
  have hbR : EqOn b bR (Icc s 1) := by
    intro t ht
    obtain h | rfl := ht.1.lt_or_eq
    · exact if_neg (not_le_of_gt h)
    · exact (if_pos le_rfl).trans hGlue
  have halpha₁ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt a (v t) t :=
    (long.deriv_pos _ (hfA ht)).scomp t (hfD t)
  have halpha₂ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt v (acc t) t := by
    change HasDerivAt (c • fun x => long.vel (f x)) (acc t) t
    simpa [acc, Function.comp_def, smul_smul, pow_two] using
      ((long.deriv_vel _ (hfA ht)).scomp t (hfD t)).const_smul c
  have hbeta₁ (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt bL (u₁ t) t :=
    (short.deriv_pos _ (hfB ht)).scomp t (hfD t)
  have hbeta₂ (t : ℝ) (ht : t ∈ Icc s 1) : HasDerivAt bR (u₂ t) t :=
    (long.deriv_pos _ (hgA ht)).scomp t (hgD t)
  have halphaC : ContinuousOn a (Icc 0 1) := fun t ht => (halpha₁ t ht).continuousAt.continuousWithinAt
  have hvC : ContinuousOn v (Icc 0 1) := fun t ht => (halpha₂ t ht).continuousAt.continuousWithinAt
  have haccC : ContinuousOn acc (Icc 0 1) :=
    continuousOn_const.smul (long.cont_acc.comp (continuous_const_mul c).continuousOn hfA)
  have hbLC : ContinuousOn bL (Icc 0 s) := fun t ht => (hbeta₁ t ht).continuousAt.continuousWithinAt
  have hbRC : ContinuousOn bR (Icc s 1) := fun t ht => (hbeta₂ t ht).continuousAt.continuousWithinAt
  have hbC : ContinuousOn b (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc hs.le hs₁]
    exact ((hbLC.congr hbL).union_of_isClosed (hbRC.congr hbR) isClosed_Icc isClosed_Icc)
  have hShortVel : ContinuousOn short.vel (Icc 0 B) :=
    fun x hx => (short.deriv_vel x hx).continuousAt.continuousWithinAt
  have hLongVel : ContinuousOn long.vel (Icc 0 A) :=
    fun x hx => (long.deriv_vel x hx).continuousAt.continuousWithinAt
  have hu₁C : ContinuousOn u₁ (Icc 0 s) :=
    continuousOn_const.smul (hShortVel.comp (continuous_const_mul c).continuousOn hfB)
  have hu₂C : ContinuousOn u₂ (Icc s 1) :=
    continuousOn_const.smul
      (hLongVel.comp (continuous_const.sub (continuous_const_mul c)).continuousOn hgA)
  have hbD₁ (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt b (u₁ t) t :=
    (hbeta₁ t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht.2] with x hx; exact if_pos (mem_Iio.mp hx).le)
  have hbD₂ (t : ℝ) (ht : t ∈ Ioo s 1) : HasDerivAt b (u₂ t) t :=
    (hbeta₂ t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht.1] with x hx; exact if_neg (not_le_of_gt (mem_Ioi.mp hx)))
  have h0 : a 0 = b 0 := by simpa [a, b, bL, f, hs.le] using hp
  have h1 : a 1 = b 1 := by
    rw [hbR ⟨hs₁, le_rfl⟩]
    change long.pos (c*1) = long.pos (2*c-c*1)
    congr 1 <;> ring
  have bMem : MapsTo b (Icc 0 1) S := by
    intro t ht
    rcases le_total t s with h | h
    · rw [hbL ⟨ht.1, h⟩]
      exact short.in_surface (hfB ⟨ht.1, h⟩)
    · rw [hbR ⟨h, ht.2⟩]
      exact long.in_surface (hgA ⟨h, ht.2⟩)
  have hScale : c / Real.pi = (A+B)/(2*Real.pi) := by dsimp [c]; field_simp
  have hMatch := geodesic_prefix_unique hc hs.le hs₁
    (fun t ht => halpha₁ t ⟨ht.1.le, ht.2.le⟩) (fun t ht => halpha₂ t ⟨ht.1.le, ht.2.le⟩)
    hbD₁ hbD₂ halphaC hbC hvC haccC hu₁C hu₂C
    (fun t ht => by simp [v, norm_smul, abs_of_pos hc, long.unit_speed _ (hfA ht)])
    (fun t ht => by simp [u₁, norm_smul, abs_of_pos hc, short.unit_speed _ (hfB ht)])
    (fun t ht => by simp [u₂, norm_smul, abs_of_pos hc, long.unit_speed _ (hgA ht)])
    h0 h1 (long.in_surface.comp hfA) bMem (fun t ht => by
      have ht' := hfA ⟨ht.1.le, ht.2.le⟩
      obtain ⟨r, hr, hball⟩ := hex _ ht'
      obtain ⟨k, hk⟩ := long.normal_acc _ ht'
      refine ⟨n (a t), r, hn _ (long.in_surface ht'), hScale.symm ▸ hr, ⟨c^2*k, ?_⟩, hball⟩
      simp [a, acc, hk, smul_smul])
  have heq : bL =ᶠ[𝓝[>] (0 : ℝ)] a := by
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    exact (hbL ⟨ht.1.le, ht.2.le⟩).symm.trans (hMatch t ⟨ht.1, ht.2.trans_le hs₁⟩).symm
  have ha0 := ((halpha₁ 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt.congr_of_eventuallyEq heq
    (by simpa [a, bL, f] using hp.symm))
  have hb0 := (hbeta₁ 0 ⟨le_rfl, hs.le⟩).hasDerivWithinAt (s := Ioi (0 : ℝ))
  have heqVel := (ha0.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hb0.derivWithin (uniqueDiffWithinAt_Ioi 0))
  apply hdistinct
  exact (smul_right_injective E hc.ne') (by simpa [v, u₁, f] using heqVel)

/-- The original conclusion, stated via the equivalent two empty tangent-ball formulation. -/
theorem confluence_bound {S : Set E} {n : E → E} {A B : ℝ}
    (hn : ∀ x ∈ S, ‖n x‖ = 1) (hA : 0 < A) (hB : 0 < B)
    (a : UnitSpeedSurfaceGeodesic S n A) (b : UnitSpeedSurfaceGeodesic S n B)
    (hp : a.pos 0 = b.pos 0) (hq : a.pos A = b.pos B) (hd : a.vel 0 ≠ b.vel 0) :
    ∃ x, (x ∈ a.pos '' Icc 0 A ∨ x ∈ b.pos '' Icc 0 B) ∧
      ¬ ∃ r, (A + B) / (2 * Real.pi) < r ∧ RollingPair S x (n x) r := by
  rcases le_total B A with h | h
  · obtain ⟨t, ht, hh⟩ := compare_longer hn hB h a b hp hq hd
    exact ⟨a.pos t, Or.inl ⟨t, ht, rfl⟩, hh⟩
  · obtain ⟨t, ht, hh⟩ := compare_longer hn hA h b a hp.symm hq.symm (Ne.symm hd)
    exact ⟨b.pos t, Or.inr ⟨t, ht, rfl⟩, by simpa only [add_comm B A] using hh⟩

end Slot7.MO39617

theorem OMA.solution : type_of% @OMA.S_mo_39617.main := by
  intro S n A B hn hA hB a b hp hq hd
  exact Slot7.MO39617.confluence_bound hn hA hB a b hp hq hd
