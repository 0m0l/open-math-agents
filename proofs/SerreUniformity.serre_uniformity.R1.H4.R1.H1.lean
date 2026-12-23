import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H4_R1
import Mathlib

-- Step SerreUniformity.serre_uniformity.R1.H4.R1.H1: hypothesis H1 of reduction SerreUniformity.serre_uniformity.R1.H4.R1
-- Credit: @apullin (adapted `LSG.Weierstrass` zeta/sigma/quasi-periodicity sections below)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0ee60fac16109e09cc6b2b83ffbfee43c33b548/proofs/mo-390388.R1.H2.lean (via LTS Wiki)

/-
Parts adapted from Shawn Krisman, A Lean formalization of Waldschmidt's
subgroup theorem with period term for groups with elliptic factors,
https://hexagonmath.org/2611.00170v4,
https://github.com/telaviv/waldschmidt-subgroup-theorem at adcfce9.
The adapted sections are under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0 .
They were adapted to Lean v4.33.1 and combined into a standalone file.
-/

section Candidate2

-- LSG/Weierstrass/ZetaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `ζ` function

For a period pair `L` we define the Weierstrass zeta function as the lattice sum
`ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`.

In Lean the term for `ω = 0` is `1/(z - 0) + 1/0 + z/0² = 1/z` (junk value `1/0 = 0`), so we can
sum over the whole lattice.

## Main results
* `LSG.Weierstrass.hasSumLocallyUniformly_zeta`: the series converges locally uniformly on `ℂ`.
* `LSG.Weierstrass.differentiableOn_zeta`: `ζ` is holomorphic off the lattice.
* `LSG.Weierstrass.hasDerivAt_zeta`: `ζ' = -℘` off the lattice.
* `LSG.Weierstrass.zeta_neg`: `ζ` is odd.
-/

open Module Filter
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

/-- The summand of the Weierstrass `ζ` series: `1/(z - l) + 1/l + z/l²`. For `l = 0` it equals
`1/z`. -/
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring

/-- Bound on the summands for `‖z‖ < r ≤ ‖l‖/2`. -/
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr

/-- The Weierstrass `ζ` function `ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`. -/
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z

lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h

lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum

lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable

lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl

lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have hh := h1.inv hxl
    change HasDerivAt (fun y : ℂ => (y - l)⁻¹) (-(1 : ℂ) / (x - l) ^ 2) x at hh
    simpa only [one_div] using hh
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring

lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.2)

lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt

lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv

/-- `ζ` is holomorphic off the lattice. -/
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)

lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]

/-- `ζ' = -℘` off the lattice. -/
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm

/-- `ζ' = -℘` off the lattice. -/
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this

lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring

/-- `ζ` is odd. -/
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg

end LSG.Weierstrass

end FileBody
end Candidate2

section Candidate3

-- LSG/Weierstrass/SigmaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `σ` function

For a period pair `L` we define the Weierstrass sigma function as the Weierstrass product
`σ(z) = z ∏'_{ω ≠ 0} E(z/ω)`, `E(u) = (1 - u) exp (u + u²/2)`.

In Lean the factor for `ω = 0` is `E(z/0) = E 0 = 1`, so we take the product over the whole
lattice.

## Main results
* `LSG.Weierstrass.differentiable_sigma`: `σ` is entire.
* `LSG.Weierstrass.sigma_eq_zero_iff`: `σ z = 0 ↔ z ∈ L.lattice`.
* `LSG.Weierstrass.sigma_neg`: `σ` is odd.
* `LSG.Weierstrass.hasDerivAt_sigma_zero`: `σ'(0) = 1`.
* `LSG.Weierstrass.logDeriv_sigma`: `σ'/σ = ζ` off the lattice.
* `LSG.Weierstrass.deriv_sigma`: `σ' = ζ σ` off the lattice.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

/-! ### The elementary factor -/

/-- Weierstrass' elementary factor of genus two, `E(u) = (1 - u) exp (u + u²/2)`. -/
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)

@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]

@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]

lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]

lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop

/-- `E'(u) = -u² exp (u + u²/2)`. -/
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)

lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring

/-- The key estimate `‖E(u) - 1‖ ≤ 2‖u‖³` for `‖u‖ ≤ 1/2`. -/
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr

/-! ### Lattice bookkeeping -/

variable (L : PeriodPair)

/-- All but finitely many lattice points have norm at least `R`. -/
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le

lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)

/-- Bound on the factors of the product for `‖z‖ ≤ r` and `‖l‖ ≥ 2r`. -/
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp

lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl

/-! ### The product -/

/-- The product `∏'_{ω} E(z/ω)`, so that `σ(z) = z · sigmaProd L z`. -/
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)

/-- The Weierstrass sigma function `σ(z) = z ∏'_{ω ≠ 0} (1 - z/ω) exp (z/ω + z²/(2ω²))`. -/
def sigma (z : ℂ) : ℂ := z * sigmaProd L z

lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key

/-- The product is entire. -/
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)

/-- `σ` is entire. -/
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)

lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.2)

lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this

lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩

@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]

/-- The zeros of `σ` are exactly the lattice points. -/
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]

lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)

@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]

lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.2

lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq]
  congr 1 with l
  simp [neg_div, div_neg]

/-- `σ` is odd. -/
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]

/-- `σ'(0) = 1`. -/
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  change HasDerivAt (sigma L) (1 * sigmaProd L 0 + 0 * deriv (sigmaProd L) 0) 0 at this
  simpa using this

lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv

/-! ### Logarithmic derivative -/

lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h

lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp

lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]

lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl

lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl

/-- `σ'/σ = ζ` off the lattice. -/
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  change logDeriv (fun z => id z * sigmaProd L z) x = _
  rw [this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring

/-- `σ' = ζ σ` off the lattice. -/
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this

end LSG.Weierstrass

end FileBody
end Candidate3

section Candidate4

-- LSG/Weierstrass/SigmaQuasiPeriod.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `ζ` and `σ`

For `ω` in the period lattice, `ζ(z + ω) - ζ(z)` is a constant `η(ω)` (the quasi-period), since
its derivative `-℘(z + ω) + ℘(z)` vanishes on the connected open set `ℂ ∖ Λ`. Consequently
`σ(z + ω) = c · exp (η(ω) z) σ(z)`, and evaluating at `z = -ω/2` (using that `σ` is odd) gives
`σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` when `ω/2 ∉ Λ`.

## Main results
* `LSG.Weierstrass.eta`: the quasi-period map `η : ℂ → ℂ` (meaningful on the lattice).
* `LSG.Weierstrass.zeta_add_eta`: `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ`, `z ∉ Λ`.
* `LSG.Weierstrass.eta_add`: `η` is additive on `Λ`.
* `LSG.Weierstrass.eta_eq_two_mul_zeta_half`: `η(ω) = 2 ζ(ω/2)` if `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_of_half_notMem`: `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` if
  `ω ∈ Λ`, `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_ω₁`, `sigma_add_ω₂`: the two basis cases.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this

/-- The complement of the lattice is connected. -/
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)

lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)

lemma zero_mem_lattice : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem

lemma ne_zero_of_notMem_lattice {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 :=
  fun h ↦ hz (h ▸ zero_mem_lattice L)

/-- A function on `ℂ ∖ Λ` with vanishing derivative is constant there. -/
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw

/-! ### The quasi-periods of `ζ` -/

/-- The quasi-period `η(ω) = ζ(z + ω) - ζ(z)` (independent of `z ∉ Λ` when `ω ∈ Λ`); we use the
base point `z = ω₁/2`. -/
def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)

lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2

/-- `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ` and `z ∉ Λ`. -/
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this

@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]

/-- `η` is additive on the lattice. -/
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1

lemma eta_neg {ω : ℂ} (hω : ω ∈ L.lattice) : eta L (-ω) = -eta L ω := by
  have := eta_add L hω (neg_mem hω)
  rw [add_neg_cancel, eta_zero] at this
  linear_combination -this

lemma eta_sub {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω - ω') = eta L ω - eta L ω' := by
  rw [sub_eq_add_neg, eta_add L hω (neg_mem hω'), eta_neg L hω', sub_eq_add_neg]

lemma eta_zsmul {ω : ℂ} (hω : ω ∈ L.lattice) (n : ℤ) : eta L (n * ω) = n * eta L ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω
    push_cast at ih ⊢
    rw [add_mul, one_mul, eta_add L hn hω, ih]; ring
  | pred n ih =>
    have hn : (-(n : ℂ)) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (-(n : ℤ)) hω
    push_cast at ih ⊢
    rw [sub_mul, one_mul, eta_sub L hn hω, ih]; ring

/-- `η(ω) = 2 ζ(ω/2)` when `ω/2 ∉ Λ`. -/
lemma eta_eq_two_mul_zeta_half {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) :
    eta L ω = 2 * zeta L (ω / 2) := by
  have hm : -(ω / 2) ∉ L.lattice := fun h ↦ hω2 (by simpa using neg_mem h)
  have := zeta_add_eta L hω hm
  rw [show -(ω / 2) + ω = ω / 2 by ring, zeta_neg] at this
  linear_combination -this

/-! ### Quasi-periodicity of `σ` -/

lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt

/-- `σ(z + ω) = c · exp (η(ω) z) · σ(z)` for some constant `c`, for every `ω ∈ Λ`. -/
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring

/-- `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` for `ω ∈ Λ` with `ω/2 ∉ Λ`. -/
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring

lemma sigma_add_ω₁ (z : ℂ) :
    sigma L (z + L.ω₁) = -exp (eta L L.ω₁ * (z + L.ω₁ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z

lemma sigma_add_ω₂ (z : ℂ) :
    sigma L (z + L.ω₂) = -exp (eta L L.ω₂ * (z + L.ω₂ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z

/-- The inverse form: `σ(z - ω) = -exp (-η(ω) (z - ω/2)) σ(z)` for `ω ∈ Λ`, `ω/2 ∉ Λ`. -/
lemma sigma_sub_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z - ω) = -exp (-(eta L ω * (z - ω / 2))) * sigma L z := by
  have h := sigma_add_of_half_notMem L hω hω2 (z - ω)
  rw [sub_add_cancel, show z - ω + ω / 2 = z - ω / 2 by ring] at h
  have : exp (-(eta L ω * (z - ω / 2))) * exp (eta L ω * (z - ω / 2)) = 1 := by
    rw [← exp_add]; simp
  linear_combination exp (-(eta L ω * (z - ω / 2))) * h - sigma L (z - ω) * this

end LSG.Weierstrass

end FileBody
end Candidate4


noncomputable section

namespace OMA.EllipticPrimeTorsion

open Complex Filter Topology PeriodPair LSG.Weierstrass ModularForm
open scoped UpperHalfPlane Modular MatrixGroups Classical

private lemma analyticAt_dslope_of_analyticAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (dslope f x) x := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

private lemma hasDerivAt_weierstrassP' (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have hd : HasDerivAt ℘[L] (deriv ℘[L] z) z :=
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at hd

private lemma deriv_weierstrassP_at (L : PeriodPair) (z : ℂ) : deriv ℘[L] z = ℘'[L] z :=
  congrFun L.deriv_weierstrassP z

private lemma analyticAt_comp_add {f : ℂ → ℂ} {x c : ℂ} (hf : AnalyticAt ℂ f (x + c)) :
    AnalyticAt ℂ (fun z => f (z + c)) x :=
  AnalyticAt.comp (g := f) (f := fun z => z + c) hf (analyticAt_id.add analyticAt_const)

private lemma analyticAt_comp_sub {f : ℂ → ℂ} {x c : ℂ} (hf : AnalyticAt ℂ f (x - c)) :
    AnalyticAt ℂ (fun z => f (z - c)) x :=
  AnalyticAt.comp (g := f) (f := fun z => z - c) hf (analyticAt_id.sub analyticAt_const)

private lemma continuousAt_comp_add_left {f : ℂ → ℂ} {c x : ℂ} (hf : ContinuousAt f (c + x)) :
    ContinuousAt (fun h => f (c + h)) x :=
  ContinuousAt.comp (g := f) (f := fun h => c + h) hf (continuousAt_const.add continuousAt_id)

private lemma continuousAt_comp_add_right {f : ℂ → ℂ} {x c : ℂ} (hf : ContinuousAt f (x + c)) :
    ContinuousAt (fun z => f (z + c)) x :=
  ContinuousAt.comp (g := f) (f := fun z => z + c) hf (continuousAt_id.add continuousAt_const)

private lemma differentiableAt_comp_sub {f : ℂ → ℂ} {x c : ℂ} (hf : DifferentiableAt ℂ f (x - c)) :
    DifferentiableAt ℂ (fun w => f (w - c)) x :=
  DifferentiableAt.comp (g := f) (f := fun w => w - c) x hf (differentiableAt_id.sub_const c)

/-! ### Module 1: Removable singularities, `℘(z) - ℘(v)` via `σ`, zeros of `℘'` -/

private lemma iteratedDeriv_dslope_self {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    iteratedDeriv n (dslope f x) x = iteratedDeriv (n + 1) f x / (n + 1 : ℂ) := by
  have hg : AnalyticAt ℂ (dslope f x) x := analyticAt_dslope_of_analyticAt hf
  have hgc : ContDiffAt ℂ (n + 1) (dslope f x) x := hg.contDiffAt
  have heq : f = fun z => f x + (z - x) * dslope f x z := by
    ext z
    by_cases hz : z = x
    · subst hz; simp
    · simp only [dslope_of_ne _ hz, slope_def_field]
      field_simp [sub_ne_zero.mpr hz]
      ring
  have hadd : iteratedDeriv (n + 1) f x =
      iteratedDeriv (n + 1) (fun z => (z - x) * dslope f x z) x := by
    nth_rw 1 [heq]
    have h1 := iteratedDeriv_fun_add (n := n + 1) (f := fun _ : ℂ => f x)
      (g := fun z : ℂ => (z - x) * dslope f x z) (contDiffAt_const (c := f x))
      ((contDiffAt_id.sub (contDiffAt_const (c := x))).mul hgc)
    rw [h1, iteratedDeriv_const, if_neg (Nat.succ_ne_zero n), zero_add]
  have hmul := iteratedDeriv_fun_mul (n := n + 1) (f := fun z : ℂ => z - x) (g := dslope f x)
    (contDiffAt_id.sub (contDiffAt_const (c := x))) hgc
  have hlin : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ => z - x) x =
      if k = 1 then 1 else 0 := by
    intro k
    cases k with
    | zero => simp [iteratedDeriv_zero]
    | succ k =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun z : ℂ => z - x) = fun _ => (1 : ℂ) := by
        ext z; exact (hasDerivAt_id z |>.sub_const x).deriv
      rw [hd, iteratedDeriv_const]
      cases k <;> simp
  rw [hadd, hmul, Finset.sum_eq_single 1]
  · simp [hlin, Nat.choose_one_right]
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hne]
  · intro k _ hk
    simp [hlin k, hk]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma periodic_lattice_of_basis {L : PeriodPair} {f : ℂ → ℂ}
    (h1 : ∀ z, f (z + L.ω₁) = f z) (h2 : ∀ z, f (z + L.ω₂) = f z) :
    ∀ z, ∀ ω ∈ L.lattice, f (z + ω) = f z := by
  have h1n : ∀ z, f (z - L.ω₁) = f z := fun z => by
    simpa [sub_add_cancel] using (h1 (z - L.ω₁)).symm
  have h2n : ∀ z, f (z - L.ω₂) = f z := fun z => by
    simpa [sub_add_cancel] using (h2 (z - L.ω₂)).symm
  have hz1 : ∀ (m : ℤ) z, f (z + m * L.ω₁) = f z := fun m => by
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [show z + ((k + 1 : ℤ) : ℂ) * L.ω₁ = (z + (k : ℤ) * L.ω₁) + L.ω₁ by push_cast; ring, h1, ih]
    | pred k ih =>
      intro z
      rw [show z + ((-k - 1 : ℤ) : ℂ) * L.ω₁ = (z + ((-k : ℤ) : ℂ) * L.ω₁) - L.ω₁ by push_cast; ring, h1n, ih]
  have hz2 : ∀ (n : ℤ) z, f (z + n * L.ω₂) = f z := fun n => by
    induction n using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [show z + ((k + 1 : ℤ) : ℂ) * L.ω₂ = (z + (k : ℤ) * L.ω₂) + L.ω₂ by push_cast; ring, h2, ih]
    | pred k ih =>
      intro z
      rw [show z + ((-k - 1 : ℤ) : ℂ) * L.ω₂ = (z + ((-k : ℤ) : ℂ) * L.ω₂) - L.ω₂ by push_cast; ring, h2n, ih]
  intro z ω hω
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  rw [← add_assoc, hz2 n, hz1 m]

private lemma const_of_differentiable_periodic {L : PeriodPair} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper : ∀ z, ∀ ω ∈ L.lattice, f (z + ω) = f z) (z w : ℂ) :
    f z = f w :=
  hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous hper).isBounded z w

private lemma sigmaProd_zero (L : PeriodPair) : sigmaProd L 0 = 1 := by
  simp [sigmaProd, weierstrassFactor]

private lemma analyticAt_sigma (L : PeriodPair) (z : ℂ) : AnalyticAt ℂ (sigma L) z :=
  (differentiable_sigma L).analyticAt z

private lemma analyticAt_sigmaProd (L : PeriodPair) (z : ℂ) : AnalyticAt ℂ (sigmaProd L) z :=
  (differentiable_sigmaProd L).analyticAt z

private lemma analyticAt_update_of_deriv_zero {N D : ℂ → ℂ} {x : ℂ}
    (hN : AnalyticAt ℂ N x) (hD : AnalyticAt ℂ D x) (hDx : D x ≠ 0)
    (h0 : N x = 0) (h1 : deriv N x = 0) :
    ∃ c : ℂ, AnalyticAt ℂ (fun z => if z = x then c else N z / ((z - x) ^ 2 * D z)) x := by
  have hd : AnalyticAt ℂ (dslope N x) x := analyticAt_dslope_of_analyticAt hN
  have hd0 : dslope N x x = 0 := by rw [dslope_same, h1]
  have hdd : AnalyticAt ℂ (dslope (dslope N x) x) x := analyticAt_dslope_of_analyticAt hd
  refine ⟨dslope (dslope N x) x x / D x, ?_⟩
  refine (hdd.div hD hDx).congr ?_
  filter_upwards with z
  by_cases hz : z = x
  · subst hz; simp
  · simp only [hz, ↓reduceIte, Pi.div_apply, dslope_of_ne _ hz, slope_def_field, h0, hd0, sub_zero]
    field_simp [sub_ne_zero.mpr hz]

private lemma analyticAt_update_zero_of_three_zeros {N D : ℂ → ℂ} {x : ℂ}
    (hN : AnalyticAt ℂ N x) (hD : AnalyticAt ℂ D x) (hDx : D x ≠ 0)
    (h0 : N x = 0) (h1 : deriv N x = 0) (h2 : iteratedDeriv 2 N x = 0) :
    AnalyticAt ℂ (fun z => if z = x then 0 else N z / ((z - x) ^ 2 * D z)) x := by
  have hd : AnalyticAt ℂ (dslope N x) x := analyticAt_dslope_of_analyticAt hN
  have hd0 : dslope N x x = 0 := by rw [dslope_same, h1]
  have hdd : AnalyticAt ℂ (dslope (dslope N x) x) x := analyticAt_dslope_of_analyticAt hd
  have hdd0 : dslope (dslope N x) x x = 0 := by
    have h1' := iteratedDeriv_dslope_self hd 0
    have h2' := iteratedDeriv_dslope_self hN 1
    simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, zero_add, div_one] at h1' h2'
    rw [h1', h2', h2, zero_div]
  refine (hdd.div hD hDx).congr ?_
  filter_upwards with z
  by_cases hz : z = x
  · subst hz; simp only [↓reduceIte, Pi.div_apply, hdd0, zero_div]
  · simp only [hz, ↓reduceIte, Pi.div_apply, dslope_of_ne _ hz, slope_def_field, h0, hd0, sub_zero]
    field_simp [sub_ne_zero.mpr hz]

private lemma weierstrassP_sub_eq_sigma (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u - ℘[L] v = -(sigma L (u + v) * sigma L (u - v) / (sigma L u ^ 2 * sigma L v ^ 2)) := by
  let f : ℂ → ℂ := fun z =>
    ℘[L] z + sigma L (z + v) * sigma L (z - v) / (sigma L z ^ 2 * sigma L v ^ 2)
  have hf_per_basis : ∀ {ω : ℂ}, ω ∈ L.lattice → ω / 2 ∉ L.lattice → ∀ z, f (z + ω) = f z := by
    intro ω hω hω2 z
    dsimp [f]
    rw [L.weierstrassP_add_coe z ⟨ω, hω⟩]
    congr 1
    rw [show z + ω + v = (z + v) + ω by ring, show z + ω - v = (z - v) + ω by ring,
      sigma_add_of_half_notMem L hω hω2 (z + v),
      sigma_add_of_half_notMem L hω hω2 (z - v),
      sigma_add_of_half_notMem L hω hω2 z]
    have hE : Complex.exp (eta L ω * (z + v + ω / 2)) * Complex.exp (eta L ω * (z - v + ω / 2)) =
        Complex.exp (eta L ω * (z + ω / 2)) ^ 2 := by
      rw [← Complex.exp_add, sq, ← Complex.exp_add]; congr 1; ring
    have hE0 : Complex.exp (eta L ω * (z + ω / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
    have hnum : (-Complex.exp (eta L ω * (z + v + ω / 2)) * sigma L (z + v)) *
        (-Complex.exp (eta L ω * (z - v + ω / 2)) * sigma L (z - v)) =
        Complex.exp (eta L ω * (z + ω / 2)) ^ 2 * (sigma L (z + v) * sigma L (z - v)) := by
      linear_combination sigma L (z + v) * sigma L (z - v) * hE
    have hden : (-Complex.exp (eta L ω * (z + ω / 2)) * sigma L z) ^ 2 * sigma L v ^ 2 =
        Complex.exp (eta L ω * (z + ω / 2)) ^ 2 * (sigma L z ^ 2 * sigma L v ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hE0]
  have hf_per : ∀ z, ∀ ω ∈ L.lattice, f (z + ω) = f z :=
    periodic_lattice_of_basis
      (hf_per_basis L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice)
      (hf_per_basis L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice)
  let N : ℂ → ℂ := fun z =>
    (℘[L - (0 : ℂ)] z * z ^ 2 + 1) * (sigmaProd L z ^ 2 * sigma L v ^ 2) +
    sigma L (z + v) * sigma L (z - v)
  let D : ℂ → ℂ := fun z => sigmaProd L z ^ 2 * sigma L v ^ 2
  have hN_an : AnalyticAt ℂ N 0 := by
    have h1 := L.analyticAt_weierstrassPExcept 0
    have h2 := analyticAt_sigmaProd L 0
    have h3 : AnalyticAt ℂ (fun z : ℂ => sigma L (z + v)) 0 :=
      analyticAt_comp_add (analyticAt_sigma L (0 + v))
    have h4 : AnalyticAt ℂ (fun z : ℂ => sigma L (z - v)) 0 :=
      analyticAt_comp_sub (analyticAt_sigma L (0 - v))
    exact (((h1.mul (analyticAt_id.pow 2)).add analyticAt_const).mul
      ((h2.pow 2).mul analyticAt_const)).add (h3.mul h4)
  have hD_an : AnalyticAt ℂ D 0 :=
    ((analyticAt_sigmaProd L 0).pow 2).mul analyticAt_const
  have hD0 : D 0 ≠ 0 := by
    simp only [D, sigmaProd_zero, one_pow, one_mul]
    exact pow_ne_zero 2 (sigma_ne_zero L hv)
  have hN0 : N 0 = 0 := by
    simp only [N, zero_pow two_ne_zero, mul_zero, zero_add, one_mul, sigmaProd_zero, one_pow,
      zero_sub, sigma_neg]
    ring
  have hN_even : ∀ z, N (-z) = N z := by
    intro z
    have hp_even : ℘[L - (0 : ℂ)] (-z) = ℘[L - (0 : ℂ)] z := by
      simpa using L.weierstrassPExcept_neg 0 z
    have hsp_even : sigmaProd L (-z) = sigmaProd L z := sigmaProd_neg L z
    simp only [N, hp_even, hsp_even, neg_sq]
    rw [show -z + v = -(z - v) by ring, show -z - v = -(z + v) by ring, sigma_neg, sigma_neg]
    ring
  have hN1 : deriv N 0 = 0 := by
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have hN0' : HasDerivAt N (deriv N (-0)) (-0) := by simpa using hN_an.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ => N (-z)) (deriv N 0 * (-1)) 0 := by
      simpa [Function.comp_def, neg_zero] using hN0'.comp 0 hneg
    have heq_f : (fun z : ℂ => N (-z)) = N := funext hN_even
    rw [heq_f] at hcomp
    have huniq := hcomp.unique hN_an.differentiableAt.hasDerivAt
    linear_combination -huniq / 2
  obtain ⟨c, hc_an⟩ := analyticAt_update_of_deriv_zero hN_an hD_an hD0 hN0 hN1
  let F : ℂ → ℂ := fun z => if z ∈ L.lattice then c else f z
  have hF_per : ∀ z, ∀ ω ∈ L.lattice, F (z + ω) = F z := by
    intro z ω hω
    dsimp [F]
    have hiff : z + ω ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hω
    by_cases hz : z ∈ L.lattice
    · simp [hz, hiff.mpr hz]
    · simp [hz, mt hiff.mp hz, hf_per z ω hω]
  have hF_diff_zero : DifferentiableAt ℂ F 0 := by
    have hev : F =ᶠ[𝓝 0] (fun z => if z = 0 then c else N z / ((z - 0) ^ 2 * D z)) := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [F, L.lattice.zero_mem]
      · have hzn : z ∉ L.lattice := fun h => hz ⟨h, hz0⟩
        simp only [F, hzn, ↓reduceIte, hz0, sub_zero, f, N, D]
        have hwp : ℘[L] z = ℘[L - (0 : ℂ)] z + 1 / z ^ 2 := by
          have := L.weierstrassPExcept_def (0 : L.lattice) z
          simp only [ZeroMemClass.coe_zero, sub_zero] at this
          rw [this]; ring
        have hsig : sigma L z = z * sigmaProd L z := rfl
        have hsp_ne : sigmaProd L z ≠ 0 := fun hsp =>
          sigma_ne_zero L hzn (by simp [hsig, hsp])
        have hsv_ne : sigma L v ≠ 0 := sigma_ne_zero L hv
        rw [hwp, hsig]
        field_simp [hz0, hsp_ne, hsv_ne]
    exact hc_an.differentiableAt.congr_of_eventuallyEq hev
  have hF_diff : Differentiable ℂ F := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have heq : F = fun w => F (w - z) := by
        ext w; simpa [sub_add_cancel] using hF_per (w - z) z hz
      rw [heq]
      exact differentiableAt_comp_sub (by simpa [sub_self] using hF_diff_zero)
    · have hev : F =ᶠ[𝓝 z] f := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
        exact if_neg hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have h1 := (L.analyticOnNhd_weierstrassP z hz).differentiableAt
      have h2 := ((differentiable_sigma L).comp (differentiable_id.add_const v)) z
      have h3 := ((differentiable_sigma L).comp (differentiable_id.sub_const v)) z
      have h4 := ((differentiable_sigma L) z).pow 2 |>.mul_const (sigma L v ^ 2)
      exact h1.add ((h2.mul h3).div h4 (mul_ne_zero (pow_ne_zero 2 (sigma_ne_zero L hz))
        (pow_ne_zero 2 (sigma_ne_zero L hv))))
  have hconst := const_of_differentiable_periodic hF_diff hF_per u v
  simp only [F, hu, hv, ↓reduceIte, f, sub_self, sigma_coe L ⟨0, L.lattice.zero_mem⟩,
    mul_zero, zero_div, add_zero] at hconst
  linear_combination hconst

private lemma weierstrassP_eq_iff (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u = ℘[L] v ↔ u - v ∈ L.lattice ∨ u + v ∈ L.lattice := by
  have h := weierstrassP_sub_eq_sigma L hu hv
  have hden : sigma L u ^ 2 * sigma L v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sigma_ne_zero L hu)) (pow_ne_zero 2 (sigma_ne_zero L hv))
  rw [← sub_eq_zero, h, neg_eq_zero, div_eq_zero_iff]
  simp [hden, mul_eq_zero, sigma_eq_zero_iff, or_comm]

private lemma derivWeierstrassP_eq_sigma (L : PeriodPair) {v : ℂ} (hv : v ∉ L.lattice) :
    ℘'[L] v = -(sigma L (2 * v) / sigma L v ^ 4) := by
  have hev : (fun z => ℘[L] z - ℘[L] v) =ᶠ[𝓝 v]
      (fun z => -(sigma L (z + v) * sigma L (z - v) / (sigma L z ^ 2 * sigma L v ^ 2))) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hv] with z hz
    exact weierstrassP_sub_eq_sigma L hz hv
  have hL : HasDerivAt (fun z => ℘[L] z - ℘[L] v) (℘'[L] v) v :=
    (hasDerivAt_weierstrassP' L hv).sub_const _
  have h1 : HasDerivAt (fun z => sigma L (z + v)) (deriv (sigma L) (v + v)) v :=
    (hasDerivAt_sigma L (v + v)).comp_add_const v v
  have h2 : HasDerivAt (fun z => sigma L (z - v)) 1 v := by
    have := (hasDerivAt_sigma L (v - v)).comp_sub_const v v
    rwa [sub_self, deriv_sigma_zero] at this
  have hden_ne : sigma L v ^ 2 * sigma L v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sigma_ne_zero L hv)) (pow_ne_zero 2 (sigma_ne_zero L hv))
  have hden := ((hasDerivAt_sigma L v).fun_pow 2).mul_const (sigma L v ^ 2)
  have hR := ((h1.fun_mul h2).fun_div hden hden_ne).fun_neg
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  simp only [sub_self, sigma_coe L ⟨0, L.lattice.zero_mem⟩, mul_zero, zero_mul, sub_zero,
    mul_one, show v + v = 2 * v by ring] at heq
  rw [heq]
  have hs := sigma_ne_zero L hv
  field_simp [hs]
  ring

private lemma derivWeierstrassP_eq_zero_iff (L : PeriodPair) {v : ℂ} (hv : v ∉ L.lattice) :
    ℘'[L] v = 0 ↔ 2 * v ∈ L.lattice := by
  rw [derivWeierstrassP_eq_sigma L hv, neg_eq_zero, div_eq_zero_iff]
  simp [pow_ne_zero 4 (sigma_ne_zero L hv), sigma_eq_zero_iff]

private lemma derivWeierstrassP_second (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have hrel : ∀ w ∉ L.lattice, ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have hw_ev : (fun t => ℘'[L] t ^ 2) =ᶠ[𝓝 w] (fun t => 4 * ℘[L] t ^ 3 - L.g₂ * ℘[L] t - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with t ht
      exact L.derivWeierstrassP_sq t ht
    have h1 := ((L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt).pow 2
    have hp := hasDerivAt_weierstrassP' L hw
    have h2 := ((hp.pow 3).const_mul 4 |>.sub (hp.const_mul L.g₂)).sub_const L.g₃
    have hu := (h1.congr_of_eventuallyEq hw_ev.symm).unique h2
    linear_combination hu / 2
  have hdd := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have hzero : deriv ℘'[L] z - (6 * ℘[L] z ^ 2 - L.g₂ / 2) = 0 := by
    by_cases hpz : ℘'[L] z ≠ 0
    · exact (mul_eq_zero.mp (hrel z hz)).resolve_left hpz
    · push_neg at hpz
      have hfreq : ∃ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 := by
        by_contra hnf
        rw [Filter.not_frequently] at hnf
        push_neg at hnf
        have hev0 : ℘'[L] =ᶠ[𝓝 z] 0 := by
          filter_upwards [eventually_nhdsWithin_iff.mp hnf] with w hw
          by_cases h : w = z
          · subst h; exact hpz
          · exact hw h
        have hconst : ∀ w ∉ L.lattice, ℘'[L] w = 0 := fun w hw =>
          (L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (isConnected_compl_lattice L).isPreconnected hz
            (hev0.filter_mono nhdsWithin_le_nhds).frequently) hw
        have h13 : L.ω₁ / 3 ∉ L.lattice := fun hm => by
          have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 3) (β := 0)).mp
            (by convert hm using 1; push_cast; ring)
          norm_num at this
        have h23 := (derivWeierstrassP_eq_zero_iff L h13).mp (hconst _ h13)
        have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 2 / 3) (β := 0)).mp
          (by convert h23 using 1; push_cast; ring)
        norm_num at this
      have hcont : ContinuousAt (fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) z :=
        (L.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt.sub
          ((((L.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2).const_mul 6).sub continuousAt_const)
      by_contra hne
      have hev_ne := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).eventually_ne hne
      have hmem : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
      obtain ⟨w, hw1, hw2, hw3⟩ := (hfreq.and_eventually (hev_ne.and hmem)).exists
      exact (mul_eq_zero.mp (hrel w hw3)).elim hw1 hw2
  exact (sub_eq_zero.mp hzero) ▸ hdd

private lemma derivWeierstrassP_third (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (deriv ℘'[L]) (12 * ℘[L] z * ℘'[L] z) z := by
  have hev : deriv ℘'[L] =ᶠ[𝓝 z] (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact (derivWeierstrassP_second L hw).deriv
  have hp := hasDerivAt_weierstrassP' L hz
  have hR : HasDerivAt (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) (12 * ℘[L] z * ℘'[L] z) z := by
    have hraw := ((hp.fun_pow 2).const_mul 6).sub_const (L.g₂ / 2)
    rw [show 6 * ((2 : ℕ) * ℘[L] z ^ (2 - 1) * ℘'[L] z) = 12 * ℘[L] z * ℘'[L] z by norm_num; ring] at hraw
    exact hraw
  exact hR.congr_of_eventuallyEq hev

/-! ### Module 2: Short curve, discriminant ≠ 0, addition law, uniformization -/

private def shortCurve (g₂ g₃ : ℂ) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -g₂ / 4
  a₆ := -g₃ / 4

private lemma shortCurve_Δ (g₂ g₃ : ℂ) :
    (shortCurve g₂ g₃).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma half_periods_distinct (L : PeriodPair) :
    let h₁ := L.ω₁ / 2
    let h₂ := L.ω₂ / 2
    let h₃ := (L.ω₁ + L.ω₂) / 2
    h₁ ∉ L.lattice ∧ h₂ ∉ L.lattice ∧ h₃ ∉ L.lattice ∧
    ℘[L] h₁ ≠ ℘[L] h₂ ∧ ℘[L] h₂ ≠ ℘[L] h₃ ∧ ℘[L] h₃ ≠ ℘[L] h₁ ∧
    ℘[L] h₁ + ℘[L] h₂ + ℘[L] h₃ = 0 ∧
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  dsimp only
  have h1 : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have h2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have h3 : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := fun hm => by
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1 / 2)).mp
      (by convert hm using 1; push_cast; ring)
    norm_num at this
  have h12 : ℘[L] (L.ω₁ / 2) ≠ ℘[L] (L.ω₂ / 2) := by
    rw [ne_eq, weierstrassP_eq_iff L h1 h2]
    rintro (hm | hm)
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := -1 / 2)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1 / 2)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
  have h23 : ℘[L] (L.ω₂ / 2) ≠ ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [ne_eq, weierstrassP_eq_iff L h2 h3]
    rintro (hm | hm)
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := -1 / 2) (β := 0)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
  have h31 : ℘[L] ((L.ω₁ + L.ω₂) / 2) ≠ ℘[L] (L.ω₁ / 2) := by
    rw [ne_eq, weierstrassP_eq_iff L h3 h1]
    rintro (hm | hm)
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 0) (β := 1 / 2)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
    · have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1) (β := 1 / 2)).mp
        (by convert hm using 1; push_cast; ring)
      norm_num at this
  set e₁ := ℘[L] (L.ω₁ / 2)
  set e₂ := ℘[L] (L.ω₂ / 2)
  set e₃ := ℘[L] ((L.ω₁ + L.ω₂) / 2)
  have hr1 : 4 * e₁ ^ 3 - L.g₂ * e₁ - L.g₃ = 0 := by
    have hd := (derivWeierstrassP_eq_zero_iff L h1).mpr (by ring_nf; exact L.ω₁_mem_lattice)
    have hsq := L.derivWeierstrassP_sq (L.ω₁ / 2) h1
    rw [hd] at hsq; linear_combination -hsq
  have hr2 : 4 * e₂ ^ 3 - L.g₂ * e₂ - L.g₃ = 0 := by
    have hd := (derivWeierstrassP_eq_zero_iff L h2).mpr (by ring_nf; exact L.ω₂_mem_lattice)
    have hsq := L.derivWeierstrassP_sq (L.ω₂ / 2) h2
    rw [hd] at hsq; linear_combination -hsq
  have hr3 : 4 * e₃ ^ 3 - L.g₂ * e₃ - L.g₃ = 0 := by
    have hd := (derivWeierstrassP_eq_zero_iff L h3).mpr
      (by ring_nf; exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
    have hsq := L.derivWeierstrassP_sq ((L.ω₁ + L.ω₂) / 2) h3
    rw [hd] at hsq; linear_combination -hsq
  have hg2_12 : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - L.g₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hr1 - hr2 : (e₁ - e₂) * _ = 0)).resolve_left
      (sub_ne_zero.mpr h12)
  have hg2_23 : 4 * (e₂ ^ 2 + e₂ * e₃ + e₃ ^ 2) - L.g₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hr2 - hr3 : (e₂ - e₃) * _ = 0)).resolve_left
      (sub_ne_zero.mpr h23)
  have hsum : e₁ + e₂ + e₃ = 0 :=
    (mul_eq_zero.mp (by linear_combination hg2_12 - hg2_23 :
      4 * (e₁ - e₃) * (e₁ + e₂ + e₃) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h31.symm))
  have hg2 : L.g₂ = -4 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
    linear_combination -hg2_12 + 4 * (e₁ + e₂) * hsum
  have hg3 : L.g₃ = 4 * e₁ * e₂ * e₃ := by
    linear_combination -hr1 - e₁ * hg2 + 4 * e₁ ^ 2 * hsum
  have hdisc_ne : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
    rw [show L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 by
      rw [hg2, hg3, he3]; ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h31)))
  exact ⟨h1, h2, h3, h12, h23, h31, hsum, hdisc_ne⟩

private instance isElliptic_shortCurve_period (L : PeriodPair) :
    (shortCurve L.g₂ L.g₃).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortCurve_Δ]
  exact (half_periods_distinct L).2.2.2.2.2.2.2

private lemma weierstrassP_add_analyticAt_zero (L : PeriodPair) {v : ℂ}
    (hv : v ∉ L.lattice)
    (hnbhd_0 : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ¬ (z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice)) :
    AnalyticAt ℂ (fun z =>
      if z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice then 0
      else ℘[L] (z + v) + ℘[L] z + ℘[L] v -
        ((℘'[L] z - ℘'[L] v) / (2 * (℘[L] z - ℘[L] v))) ^ 2) 0 := by
  let P₀ : ℂ → ℂ := fun z => ℘[L - (0 : ℂ)] z * z ^ 2 + 1
  let Q₀ : ℂ → ℂ := fun z => ℘'[L - (0 : ℂ)] z * z ^ 3 - 2
  let A₀ : ℂ → ℂ := fun z => 2 * (P₀ z - ℘[L] v * z ^ 2)
  let B₀ : ℂ → ℂ := fun z => Q₀ z - ℘'[L] v * z ^ 3
  let S₀ : ℂ → ℂ := fun z => ℘[L] (z + v) * z ^ 2 + P₀ z + ℘[L] v * z ^ 2
  let N₀ : ℂ → ℂ := fun z => S₀ z * A₀ z ^ 2 - B₀ z ^ 2
  let D₀ : ℂ → ℂ := fun z => A₀ z ^ 2
  have hpE : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticAt_weierstrassPExcept 0
  have hdpE : AnalyticAt ℂ ℘'[L - (0 : ℂ)] 0 := L.analyticAt_derivWeierstrassPExcept 0
  have hpwv : AnalyticAt ℂ (fun z => ℘[L] (z + v)) 0 :=
    analyticAt_comp_add (L.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv))
  have hsq : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 0 := analyticAt_id.pow 2
  have hcu : AnalyticAt ℂ (fun z : ℂ => z ^ 3) 0 := analyticAt_id.pow 3
  have hP₀ : AnalyticAt ℂ P₀ 0 := (hpE.mul hsq).add analyticAt_const
  have hQ₀ : AnalyticAt ℂ Q₀ 0 := (hdpE.mul hcu).sub analyticAt_const
  have hA₀ : AnalyticAt ℂ A₀ 0 := analyticAt_const.mul (hP₀.sub (analyticAt_const.mul hsq))
  have hB₀ : AnalyticAt ℂ B₀ 0 := hQ₀.sub (analyticAt_const.mul hcu)
  have hS₀ : AnalyticAt ℂ S₀ 0 := ((hpwv.mul hsq).add hP₀).add (analyticAt_const.mul hsq)
  have hN₀ : AnalyticAt ℂ N₀ 0 := (hS₀.mul (hA₀.pow 2)).sub (hB₀.pow 2)
  have hD₀ : AnalyticAt ℂ D₀ 0 := hA₀.pow 2
  have hP₀_0 : P₀ 0 = 1 := by simp [P₀]
  have hQ₀_0 : Q₀ 0 = -2 := by simp [Q₀]
  have hA₀_0 : A₀ 0 = 2 := by simp [A₀, hP₀_0]
  have hB₀_0 : B₀ 0 = -2 := by simp [B₀, hQ₀_0]
  have hS₀_0 : S₀ 0 = 1 := by simp [S₀, hP₀_0]
  have hD₀_0 : D₀ 0 ≠ 0 := by simp [D₀, hA₀_0]
  have hN₀_0 : N₀ 0 = 0 := by simp [N₀, hS₀_0, hA₀_0, hB₀_0]
  have hP₀_d1 : deriv P₀ 0 = 0 := by
    simpa [P₀] using ((hpE.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_pow 2 0)).add_const 1).deriv
  have hQ₀_d1 : deriv Q₀ 0 = 0 := by
    simpa [Q₀] using ((hdpE.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_pow 3 0)).sub_const 2).deriv
  have hS₀_d1 : deriv S₀ 0 = 0 := by
    simpa [S₀, hP₀_d1] using (((hpwv.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_pow 2 0)).fun_add
      hP₀.differentiableAt.hasDerivAt).fun_add ((hasDerivAt_pow 2 0).const_mul (℘[L] v))).deriv
  have hA₀_d1 : deriv A₀ 0 = 0 := by
    simpa [A₀, hP₀_d1] using ((hP₀.differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_pow 2 0).const_mul (℘[L] v))).const_mul 2).deriv
  have hB₀_d1 : deriv B₀ 0 = 0 := by
    simpa [B₀, hQ₀_d1] using (hQ₀.differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_pow 3 0).const_mul (℘'[L] v))).deriv
  have hN₀_d1 : deriv N₀ 0 = 0 := by
    simpa [N₀, hS₀_d1, hA₀_d1, hB₀_d1] using
      ((hS₀.differentiableAt.hasDerivAt.fun_mul (hA₀.differentiableAt.hasDerivAt.fun_pow 2)).fun_sub
        (hB₀.differentiableAt.hasDerivAt.fun_pow 2)).deriv
  have hcd2 : ContDiffAt ℂ 2 (fun z : ℂ => z ^ 2) 0 := hsq.contDiffAt
  have hcd3 : ContDiffAt ℂ 2 (fun z : ℂ => z ^ 3) 0 := hcu.contDiffAt
  have hP₀_d2 : iteratedDeriv 2 P₀ 0 = 0 := by
    have h1 := iteratedDeriv_fun_add (n := 2) (hpE.contDiffAt.mul hcd2) (contDiffAt_const (c := (1 : ℂ)))
    have hm := iteratedDeriv_fun_mul (n := 2) hpE.contDiffAt hcd2
    change iteratedDeriv 2 (fun z => ℘[L - (0 : ℂ)] z * z ^ 2 + 1) 0 = 0
    rw [h1, iteratedDeriv_const, if_neg two_ne_zero, add_zero, hm]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ, iteratedDeriv_zero]
  have hQ₀_d2 : iteratedDeriv 2 Q₀ 0 = 0 := by
    have h1 := iteratedDeriv_fun_sub (n := 2) (hdpE.contDiffAt.mul hcd3) (contDiffAt_const (c := (2 : ℂ)))
    have hm := iteratedDeriv_fun_mul (n := 2) hdpE.contDiffAt hcd3
    change iteratedDeriv 2 (fun z => ℘'[L - (0 : ℂ)] z * z ^ 3 - 2) 0 = 0
    rw [h1, iteratedDeriv_const, if_neg two_ne_zero, sub_zero, hm]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ, iteratedDeriv_zero]
  have hS₀_d2 : iteratedDeriv 2 S₀ 0 = 4 * ℘[L] v := by
    have hconst2 : ContDiffAt ℂ 2 (fun z : ℂ => ℘[L] v * z ^ 2) 0 := (contDiffAt_const (c := ℘[L] v)).mul hcd2
    have h1 := iteratedDeriv_fun_add (n := 2) ((hpwv.contDiffAt.mul hcd2).add hP₀.contDiffAt) hconst2
    have h2 := iteratedDeriv_fun_add (n := 2) (hpwv.contDiffAt.mul hcd2) hP₀.contDiffAt
    have hm := iteratedDeriv_fun_mul (n := 2) hpwv.contDiffAt hcd2
    change iteratedDeriv 2 (fun z => (℘[L] (z + v) * z ^ 2 + P₀ z) + ℘[L] v * z ^ 2) 0 = _
    rw [h1, h2, hm, hP₀_d2]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have hA₀_d2 : iteratedDeriv 2 A₀ 0 = -4 * ℘[L] v := by
    have hconst2 : ContDiffAt ℂ 2 (fun z : ℂ => ℘[L] v * z ^ 2) 0 := (contDiffAt_const (c := ℘[L] v)).mul hcd2
    have hsub := iteratedDeriv_fun_sub (n := 2) hP₀.contDiffAt hconst2
    change iteratedDeriv 2 (fun z => 2 * (P₀ z - ℘[L] v * z ^ 2)) 0 = _
    rw [iteratedDeriv_const_mul _ (hP₀.contDiffAt.sub hconst2), hsub, hP₀_d2]
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have hB₀_d2 : iteratedDeriv 2 B₀ 0 = 0 := by
    have hconst3 : ContDiffAt ℂ 2 (fun z : ℂ => ℘'[L] v * z ^ 3) 0 := (contDiffAt_const (c := ℘'[L] v)).mul hcd3
    have hsub := iteratedDeriv_fun_sub (n := 2) hQ₀.contDiffAt hconst3
    change iteratedDeriv 2 (fun z => Q₀ z - ℘'[L] v * z ^ 3) 0 = 0
    rw [hsub, hQ₀_d2]
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hN₀_d2 : iteratedDeriv 2 N₀ 0 = 0 := by
    have hsub := iteratedDeriv_fun_sub (n := 2)
      (hS₀.contDiffAt.mul (hA₀.contDiffAt.mul hA₀.contDiffAt))
      (hB₀.contDiffAt.mul hB₀.contDiffAt)
    have hm1 := iteratedDeriv_fun_mul (n := 2) hS₀.contDiffAt (hA₀.contDiffAt.mul hA₀.contDiffAt)
    have hmA := iteratedDeriv_fun_mul (n := 2) hA₀.contDiffAt hA₀.contDiffAt
    have hmB := iteratedDeriv_fun_mul (n := 2) hB₀.contDiffAt hB₀.contDiffAt
    have heq : N₀ = fun z => S₀ z * (A₀ z * A₀ z) - B₀ z * B₀ z := by ext z; simp [N₀, sq]
    rw [heq, hsub, hm1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, show Nat.choose 2 1 = 2 by rfl,
      Nat.cast_one, Nat.cast_ofNat, one_mul, iteratedDeriv_zero, iteratedDeriv_one,
      hmA, hmB]
    have hda2 : deriv (fun z => A₀ z * A₀ z) 0 = 0 := by
      simpa [hA₀_d1] using (hA₀.differentiableAt.hasDerivAt.fun_mul hA₀.differentiableAt.hasDerivAt).deriv
    simp [hS₀_0, hA₀_0, hB₀_0, hS₀_d1, hA₀_d1, hB₀_d1, hS₀_d2, hA₀_d2, hB₀_d2, hda2]
    ring
  have hlim := analyticAt_update_zero_of_three_zeros hN₀ hD₀ hD₀_0 hN₀_0 hN₀_d1 hN₀_d2
  refine hlim.congr ?_
  filter_upwards [hnbhd_0] with z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [L.lattice.zero_mem]
  · have hnb : ¬ (z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice) := hz hz0
    have hzn : z ∉ L.lattice := fun h => hnb (Or.inl h)
    have hne : ℘[L] z - ℘[L] v ≠ 0 := by
      rw [sub_ne_zero, ne_eq, weierstrassP_eq_iff L hzn hv]
      exact fun h => h.elim (fun hm => hnb (Or.inr (Or.inl hm))) (fun hm => hnb (Or.inr (Or.inr hm)))
    have hwp : ℘[L] z = ℘[L - (0 : ℂ)] z + 1 / z ^ 2 := by
      have := L.weierstrassPExcept_def (0 : L.lattice) z
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      rw [this]; ring
    have hdwp : ℘'[L] z = ℘'[L - (0 : ℂ)] z - 2 / z ^ 3 := by
      have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      rw [this]; ring
    have hP0_eq : P₀ z = z ^ 2 * ℘[L] z := by simp only [P₀, hwp]; field_simp [hz0]
    have hQ0_eq : Q₀ z = z ^ 3 * ℘'[L] z := by simp only [Q₀, hdwp]; field_simp [hz0]
    simp only [hz0, hnb, ↓reduceIte, sub_zero, N₀, D₀, S₀, A₀, B₀, hP0_eq, hQ0_eq]
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hz0, hne, h2_ne]

private lemma weierstrassP_add_analyticAt_neg_v (L : PeriodPair) {v : ℂ}
    (hv : v ∉ L.lattice) (h2v : 2 * v ∉ L.lattice)
    (hnbhd_negv : ∀ᶠ z in 𝓝 (-v), z ≠ -v → ¬ (z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice)) :
    AnalyticAt ℂ (fun z =>
      if z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice then 0
      else ℘[L] (z + v) + ℘[L] z + ℘[L] v -
        ((℘'[L] z - ℘'[L] v) / (2 * (℘[L] z - ℘[L] v))) ^ 2) (-v) := by
  have hnv : -v ∉ L.lattice := fun hm => hv (by simpa using L.lattice.neg_mem hm)
  have h2v_ne : ℘'[L] v ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hv).mp h2v
  let P₁ : ℂ → ℂ := fun h => ℘[L - (0 : ℂ)] h * h ^ 2 + 1
  let A₁ : ℂ → ℂ := fun h => dslope ℘[L] (-v) (h - v)
  let B₁ : ℂ → ℂ := fun h => P₁ h + (℘[L] (h - v) + ℘[L] v) * h ^ 2
  let C₁ : ℂ → ℂ := fun h => ℘'[L] (h - v) - ℘'[L] v
  let N₁ : ℂ → ℂ := fun h => 4 * A₁ h ^ 2 * B₁ h - C₁ h ^ 2
  let D₁ : ℂ → ℂ := fun h => 4 * A₁ h ^ 2
  have hp_nv : AnalyticAt ℂ ℘[L] (-v) := L.analyticOnNhd_weierstrassP (-v) hnv
  have hdp_nv : AnalyticAt ℂ ℘'[L] (-v) := L.analyticOnNhd_derivWeierstrassP (-v) hnv
  have hpE : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticAt_weierstrassPExcept 0
  have hshift_nv : (0 : ℂ) - v = -v := zero_sub v
  have hA₁ : AnalyticAt ℂ A₁ 0 :=
    analyticAt_comp_sub (f := dslope ℘[L] (-v)) (by rw [hshift_nv]; exact analyticAt_dslope_of_analyticAt hp_nv)
  have hsq : AnalyticAt ℂ (fun h : ℂ => h ^ 2) 0 := analyticAt_id.pow 2
  have hP₁ : AnalyticAt ℂ P₁ 0 := (hpE.mul hsq).add analyticAt_const
  have hp_s : AnalyticAt ℂ (fun h => ℘[L] (h - v)) 0 :=
    analyticAt_comp_sub (f := ℘[L]) (by rwa [hshift_nv])
  have hdp_s : AnalyticAt ℂ (fun h => ℘'[L] (h - v)) 0 :=
    analyticAt_comp_sub (f := ℘'[L]) (by rwa [hshift_nv])
  have hB₁ : AnalyticAt ℂ B₁ 0 := hP₁.add ((hp_s.add analyticAt_const).mul hsq)
  have hC₁ : AnalyticAt ℂ C₁ 0 := hdp_s.sub analyticAt_const
  have hN₁ : AnalyticAt ℂ N₁ 0 := ((analyticAt_const.mul (hA₁.pow 2)).mul hB₁).sub (hC₁.pow 2)
  have hD₁ : AnalyticAt ℂ D₁ 0 := analyticAt_const.mul (hA₁.pow 2)
  have hA₁_0 : A₁ 0 = -℘'[L] v := by
    simp [A₁, dslope_same, deriv_weierstrassP_at L (-v), L.derivWeierstrassP_neg]
  have hB₁_0 : B₁ 0 = 1 := by simp [B₁, P₁]
  have hC₁_0 : C₁ 0 = -2 * ℘'[L] v := by simp [C₁, L.derivWeierstrassP_neg]; ring
  have hD₁_0 : D₁ 0 ≠ 0 := by
    simp only [D₁, hA₁_0]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (neg_ne_zero.mpr h2v_ne))
  have hN₁_0 : N₁ 0 = 0 := by simp [N₁, hA₁_0, hB₁_0, hC₁_0]; ring
  have hiter_sub : ∀ (f : ℂ → ℂ) (k : ℕ),
      iteratedDeriv k (fun h => f (h - v)) 0 = iteratedDeriv k f (-v) := by
    intro f k
    simpa using congrFun (iteratedDeriv_comp_sub_const k f v) 0
  have hp_d2 : iteratedDeriv 2 ℘[L] (-v) = 6 * ℘[L] v ^ 2 - L.g₂ / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv ℘[L] =ᶠ[𝓝 (-v)] ℘'[L] := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hnv] with w hw
      exact deriv_weierstrassP_at L w
    rw [hev.deriv_eq, (derivWeierstrassP_second L hnv).deriv, L.weierstrassP_neg]
  have hp_d3 : iteratedDeriv 3 ℘[L] (-v) = -12 * ℘[L] v * ℘'[L] v := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv ℘[L] =ᶠ[𝓝 (-v)] ℘'[L] := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hnv] with w hw
      exact deriv_weierstrassP_at L w
    have hev' : deriv (deriv ℘[L]) =ᶠ[𝓝 (-v)] deriv ℘'[L] := hev.deriv
    rw [hev'.deriv_eq, (derivWeierstrassP_third L hnv).deriv, L.weierstrassP_neg,
      L.derivWeierstrassP_neg]
    ring
  have hA₁_d1 : deriv A₁ 0 = (6 * ℘[L] v ^ 2 - L.g₂ / 2) / 2 := by
    have := hiter_sub (dslope ℘[L] (-v)) 1
    simp only [iteratedDeriv_one] at this
    rw [show A₁ = fun h => dslope ℘[L] (-v) (h - v) from rfl, this]
    have hds := iteratedDeriv_dslope_self hp_nv 1
    simp only [iteratedDeriv_one] at hds
    rw [hds, hp_d2]
    norm_num
  have hA₁_d2 : iteratedDeriv 2 A₁ 0 = -4 * ℘[L] v * ℘'[L] v := by
    rw [show A₁ = fun h => dslope ℘[L] (-v) (h - v) from rfl, hiter_sub]
    rw [iteratedDeriv_dslope_self hp_nv 2, hp_d3]
    norm_num; ring
  have hP₁_d1 : deriv P₁ 0 = 0 := by
    simpa [P₁] using ((hpE.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_pow 2 0)).add_const 1).deriv
  have hB₁_d1 : deriv B₁ 0 = 0 := by
    simpa [B₁, hP₁_d1] using (hP₁.differentiableAt.hasDerivAt.fun_add
      ((hp_s.differentiableAt.hasDerivAt.add_const (℘[L] v)).fun_mul (hasDerivAt_pow 2 0))).deriv
  have hcd2 : ContDiffAt ℂ 2 (fun h : ℂ => h ^ 2) 0 := hsq.contDiffAt
  have hP₁_d2 : iteratedDeriv 2 P₁ 0 = 0 := by
    have h1 := iteratedDeriv_fun_add (n := 2) (hpE.contDiffAt.mul hcd2) (contDiffAt_const (c := (1 : ℂ)))
    have hm := iteratedDeriv_fun_mul (n := 2) hpE.contDiffAt hcd2
    change iteratedDeriv 2 (fun z => ℘[L - (0 : ℂ)] z * z ^ 2 + 1) 0 = 0
    rw [h1, iteratedDeriv_const, if_neg two_ne_zero, add_zero, hm]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ, iteratedDeriv_zero]
  have hB₁_d2 : iteratedDeriv 2 B₁ 0 = 4 * ℘[L] v := by
    have hadd := iteratedDeriv_fun_add (n := 2) hP₁.contDiffAt
      ((hp_s.contDiffAt.add (contDiffAt_const (c := ℘[L] v))).mul hcd2)
    have hm := iteratedDeriv_fun_mul (n := 2)
      (hp_s.contDiffAt.add (contDiffAt_const (c := ℘[L] v))) hcd2
    change iteratedDeriv 2 (fun h => P₁ h + (℘[L] (h - v) + ℘[L] v) * h ^ 2) 0 = _
    rw [hadd, hP₁_d2, hm]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ, iteratedDeriv_zero, L.weierstrassP_neg]
    ring
  have hC₁_d1 : deriv C₁ 0 = 6 * ℘[L] v ^ 2 - L.g₂ / 2 := by
    have h1 : HasDerivAt (fun h => ℘'[L] (h - v)) (6 * ℘[L] (-v) ^ 2 - L.g₂ / 2) 0 :=
      (by simpa [zero_sub] using derivWeierstrassP_second L hnv : HasDerivAt ℘'[L] _ (0 - v)).comp_sub_const 0 v
    simpa [C₁, L.weierstrassP_neg] using (h1.sub_const (℘'[L] v)).deriv
  have hC₁_d2 : iteratedDeriv 2 C₁ 0 = -12 * ℘[L] v * ℘'[L] v := by
    have hsub := iteratedDeriv_fun_sub (n := 2) hdp_s.contDiffAt (contDiffAt_const (c := ℘'[L] v))
    change iteratedDeriv 2 (fun h => ℘'[L] (h - v) - ℘'[L] v) 0 = _
    rw [hsub, iteratedDeriv_const, if_neg two_ne_zero, sub_zero, hiter_sub,
      iteratedDeriv_succ, iteratedDeriv_one, (derivWeierstrassP_third L hnv).deriv,
      L.weierstrassP_neg, L.derivWeierstrassP_neg]
    ring
  have hN₁_d1 : deriv N₁ 0 = 0 := by
    have hd := (((hA₁.differentiableAt.hasDerivAt.fun_pow 2).const_mul 4).fun_mul
      hB₁.differentiableAt.hasDerivAt).fun_sub (hC₁.differentiableAt.hasDerivAt.fun_pow 2)
    rw [hd.deriv]
    simp [hA₁_0, hB₁_0, hC₁_0, hA₁_d1, hB₁_d1, hC₁_d1]; ring
  have hN₁_d2 : iteratedDeriv 2 N₁ 0 = 0 := by
    have heq : N₁ = fun h => 4 * (B₁ h * (A₁ h * A₁ h)) - C₁ h * C₁ h := by
      ext h; simp [N₁]; ring
    have hsub := iteratedDeriv_fun_sub (n := 2)
      ((contDiffAt_const (c := (4 : ℂ))).mul (hB₁.contDiffAt.mul (hA₁.contDiffAt.mul hA₁.contDiffAt)))
      (hC₁.contDiffAt.mul hC₁.contDiffAt)
    have hm1 := iteratedDeriv_fun_mul (n := 2) hB₁.contDiffAt (hA₁.contDiffAt.mul hA₁.contDiffAt)
    have hmA := iteratedDeriv_fun_mul (n := 2) hA₁.contDiffAt hA₁.contDiffAt
    have hmC := iteratedDeriv_fun_mul (n := 2) hC₁.contDiffAt hC₁.contDiffAt
    have hdA2 : deriv (fun h => A₁ h * A₁ h) 0 = 2 * A₁ 0 * deriv A₁ 0 := by
      have := (hA₁.differentiableAt.hasDerivAt.fun_mul hA₁.differentiableAt.hasDerivAt).deriv
      rw [this]; ring
    rw [heq, hsub, iteratedDeriv_const_mul _ (hB₁.contDiffAt.mul (hA₁.contDiffAt.mul hA₁.contDiffAt)), hm1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, show Nat.choose 2 1 = 2 by rfl,
      Nat.cast_one, Nat.cast_ofNat, one_mul, iteratedDeriv_zero, iteratedDeriv_one,
      hmA, hmC, hdA2]
    simp only [iteratedDeriv_zero, iteratedDeriv_one,
      show iteratedDeriv 0 A₁ 0 = A₁ 0 from rfl,
      show iteratedDeriv 0 C₁ 0 = C₁ 0 from rfl,
      show iteratedDeriv 0 (fun x => A₁ x ^ 2) 0 = A₁ 0 ^ 2 from rfl,
      show iteratedDeriv 1 A₁ 0 = deriv A₁ 0 from congrFun iteratedDeriv_one 0,
      show iteratedDeriv 1 C₁ 0 = deriv C₁ 0 from congrFun iteratedDeriv_one 0,
      hA₁_0, hB₁_0, hC₁_0, hA₁_d1, hB₁_d1, hC₁_d1, hA₁_d2, hB₁_d2, hC₁_d2]
    have h0sq : ∀ f : ℂ → ℂ, iteratedDeriv 0 f 0 = f 0 := fun _ => rfl
    simp only [h0sq, hA₁_0]; ring
  have hlim := analyticAt_update_zero_of_three_zeros hN₁ hD₁ hD₁_0 hN₁_0 hN₁_d1 hN₁_d2
  have hlim_shift : AnalyticAt ℂ (fun z => (fun h => if h = 0 then 0 else N₁ h / ((h - 0) ^ 2 * D₁ h)) (z + v)) (-v) :=
    analyticAt_comp_add (f := fun h => if h = 0 then 0 else N₁ h / ((h - 0) ^ 2 * D₁ h))
      (by rwa [neg_add_cancel])
  refine hlim_shift.congr ?_
  filter_upwards [hnbhd_negv] with z hz
  by_cases hznv : z = -v
  · subst hznv; simp [L.lattice.zero_mem]
  · have hnb : ¬ (z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice) := hz hznv
    have hzn : z ∉ L.lattice := fun h => hnb (Or.inl h)
    have hzv_ne : z + v ≠ 0 := fun h => hznv (eq_neg_of_add_eq_zero_left h)
    have hne : ℘[L] z - ℘[L] v ≠ 0 := by
      rw [sub_ne_zero, ne_eq, weierstrassP_eq_iff L hzn hv]
      exact fun h => h.elim (fun hm => hnb (Or.inr (Or.inl hm))) (fun hm => hnb (Or.inr (Or.inr hm)))
    have hwp : ℘[L] (z + v) = ℘[L - (0 : ℂ)] (z + v) + 1 / (z + v) ^ 2 := by
      have := L.weierstrassPExcept_def (0 : L.lattice) (z + v)
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      rw [this]; ring
    have hA_val : A₁ (z + v) = (℘[L] z - ℘[L] v) / (z + v) := by
      simp only [A₁, show z + v - v = z by ring, dslope_of_ne _ hznv, slope_def_field,
        L.weierstrassP_neg, show z - -v = z + v by ring]
    simp only [hnb, hzv_ne, ↓reduceIte, sub_zero, N₁, D₁, B₁, C₁, P₁,
      show z + v - v = z by ring, hA_val, hwp]
    field_simp [hzv_ne, hne]
    ring

private lemma weierstrassP_add_of_not_two_tors (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (h2v : 2 * v ∉ L.lattice)
    (huv : u + v ∉ L.lattice) (huv' : u - v ∉ L.lattice) :
    ℘[L] (u + v) + ℘[L] u + ℘[L] v =
      ((℘'[L] u - ℘'[L] v) / (2 * (℘[L] u - ℘[L] v))) ^ 2 := by
  let H : ℂ → ℂ := fun z =>
    ℘[L] (z + v) + ℘[L] z + ℘[L] v - ((℘'[L] z - ℘'[L] v) / (2 * (℘[L] z - ℘[L] v))) ^ 2
  have hH_per_basis : ∀ {ω : ℂ}, ω ∈ L.lattice → ∀ z, H (z + ω) = H z := by
    intro ω hω z
    simp only [H, show z + ω + v = (z + v) + ω by ring,
      L.weierstrassP_add_coe _ ⟨ω, hω⟩, L.derivWeierstrassP_add_coe _ ⟨ω, hω⟩]
  have hH_per : ∀ z, ∀ ω ∈ L.lattice, H (z + ω) = H z :=
    periodic_lattice_of_basis (hH_per_basis L.ω₁_mem_lattice) (hH_per_basis L.ω₂_mem_lattice)
  let bad (z : ℂ) : Prop := z ∈ L.lattice ∨ z - v ∈ L.lattice ∨ z + v ∈ L.lattice
  have hnv : -v ∉ L.lattice := fun hm => hv (by simpa using L.lattice.neg_mem hm)
  have h2v_ne : ℘'[L] v ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hv).mp h2v
  have hH_an_good : ∀ z, ¬ bad z → AnalyticAt ℂ H z := by
    intro z hz
    simp only [bad, not_or] at hz
    obtain ⟨hz0, hzm, hzp⟩ := hz
    have hne : ℘[L] z - ℘[L] v ≠ 0 := by
      rw [sub_ne_zero, ne_eq, weierstrassP_eq_iff L hz0 hv]
      exact fun h => h.elim hzm hzp
    have h1 : AnalyticAt ℂ (fun w : ℂ => ℘[L] (w + v)) z :=
      analyticAt_comp_add (L.analyticOnNhd_weierstrassP (z + v) hzp)
    have h2 := L.analyticOnNhd_weierstrassP z hz0
    have h3 := L.analyticOnNhd_derivWeierstrassP z hz0
    exact ((h1.add h2).add analyticAt_const).sub
      (((h3.sub analyticAt_const).div (analyticAt_const.mul (h2.sub analyticAt_const))
        (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne)).pow 2)
  have hnbhd_0 : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ¬ bad z := by
    have ha : (fun z : ℂ => z - v) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 0 :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simpa using hnv)
    have hb : (fun z : ℂ => z + v) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 0 :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
        (by simpa using hv)
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0, ha, hb] with z hz0 hzm hzp hne
    rintro (h | h | h)
    · exact hz0 ⟨h, hne⟩
    · exact hzm h
    · exact hzp h
  have hnbhd_v : ∀ᶠ z in 𝓝 v, z ≠ v → ¬ bad z := by
    have ha : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v := L.isClosed_lattice.isOpen_compl.mem_nhds hv
    have hb : (fun z : ℂ => z + v) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
        (by simpa [two_mul] using h2v)
    have hc : ∀ᶠ z in 𝓝 v, z - v ∉ (L.lattice : Set ℂ) \ {0} :=
      ((continuous_id.sub (continuous_const (y := v))).tendsto v).eventually
        (show ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (v - v) by rw [sub_self]; exact L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [ha, hb, hc] with z hz0 hzp hzm hne
    rintro (h | h | h)
    · exact hz0 h
    · exact hzm ⟨h, sub_ne_zero.mpr hne⟩
    · exact hzp h
  have hnbhd_negv : ∀ᶠ z in 𝓝 (-v), z ≠ -v → ¬ bad z := by
    have ha : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (-v) := L.isClosed_lattice.isOpen_compl.mem_nhds hnv
    have hb : (fun z : ℂ => z - v) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (-v) :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by
          show -v - v ∉ L.lattice
          intro hm
          exact h2v (by simpa [show -(-v - v) = 2 * v by ring] using L.lattice.neg_mem hm))
    have hc : ∀ᶠ z in 𝓝 (-v), z + v ∉ (L.lattice : Set ℂ) \ {0} :=
      ((continuous_id.add (continuous_const (y := v))).tendsto (-v)).eventually
        (show ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (-v + v) by rw [neg_add_cancel]; exact L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [ha, hb, hc] with z hz0 hzm hzp hne
    rintro (h | h | h)
    · exact hz0 h
    · exact hzm h
    · exact hzp ⟨h, fun he => hne (eq_neg_of_add_eq_zero_left he)⟩
  have hv_ext : ∃ cv : ℂ, AnalyticAt ℂ (fun z => if bad z then cv else H z) v := by
    let numL := dslope ℘'[L] v
    let denL := fun z => 2 * dslope ℘[L] v z
    have hnum_an : AnalyticAt ℂ numL v := analyticAt_dslope_of_analyticAt (L.analyticOnNhd_derivWeierstrassP v hv)
    have hden_an : AnalyticAt ℂ denL v :=
      analyticAt_const.mul (analyticAt_dslope_of_analyticAt (L.analyticOnNhd_weierstrassP v hv))
    have hden_ne : denL v ≠ 0 := by
      show 2 * dslope ℘[L] v v ≠ 0
      rw [dslope_same, deriv_weierstrassP_at]
      exact mul_ne_zero two_ne_zero h2v_ne
    let Gv : ℂ → ℂ := fun z => ℘[L] (z + v) + ℘[L] z + ℘[L] v - (numL z / denL z) ^ 2
    have hGv_an : AnalyticAt ℂ Gv v := by
      have h1 : AnalyticAt ℂ (fun z : ℂ => ℘[L] (z + v)) v :=
        analyticAt_comp_add (L.analyticOnNhd_weierstrassP (v + v) (by simpa [two_mul] using h2v))
      have h2 := L.analyticOnNhd_weierstrassP v hv
      exact ((h1.add h2).add analyticAt_const).sub ((hnum_an.div hden_an hden_ne).pow 2)
    refine ⟨Gv v, hGv_an.congr ?_⟩
    filter_upwards [hnbhd_v] with z hz
    by_cases hzv : z = v
    · subst hzv
      have : bad z := Or.inr (Or.inl (by simp [L.lattice.zero_mem]))
      simp [this]
    · have hnb : ¬ bad z := hz hzv
      simp only [hnb, ↓reduceIte, H, Gv, numL, denL, dslope_of_ne _ hzv, slope_def_field]
      congr 2
      field_simp [sub_ne_zero.mpr hzv]
  have h0_ext : AnalyticAt ℂ (fun z => if bad z then 0 else H z) 0 :=
    weierstrassP_add_analyticAt_zero L hv hnbhd_0
  have hnv_ext : AnalyticAt ℂ (fun z => if bad z then 0 else H z) (-v) :=
    weierstrassP_add_analyticAt_neg_v L hv h2v hnbhd_negv
  obtain ⟨cv, hcv_an⟩ := hv_ext
  let Hext' : ℂ → ℂ := fun z =>
    if z ∈ L.lattice then 0
    else if z + v ∈ L.lattice then 0
    else if z - v ∈ L.lattice then cv
    else H z
  have hHext_per : ∀ z, ∀ ω ∈ L.lattice, Hext' (z + ω) = Hext' z := by
    intro z ω hω
    simp only [Hext', L.lattice.add_mem_iff_left hω,
      show z + ω + v = (z + v) + ω by ring,
      show z + ω - v = (z - v) + ω by ring, hH_per z ω hω]
  have hHext_diff : Differentiable ℂ Hext' := by
    intro z
    by_cases h1 : z ∈ L.lattice
    · have heq : Hext' = fun w => Hext' (w - z) := by
        ext w; simpa [sub_add_cancel] using hHext_per (w - z) z h1
      rw [heq]
      refine differentiableAt_comp_sub (x := z) (c := z) ?_
      rw [sub_self]
      refine h0_ext.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [hnbhd_0] with w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [Hext', bad, L.lattice.zero_mem]
      · have hnb := hw hw0
        have hw1 : w ∉ L.lattice := fun h => hnb (Or.inl h)
        have hw2 : w + v ∉ L.lattice := fun h => hnb (Or.inr (Or.inr h))
        have hw3 : w - v ∉ L.lattice := fun h => hnb (Or.inr (Or.inl h))
        simp [Hext', hnb, hw1, hw2, hw3]
    · by_cases h2 : z + v ∈ L.lattice
      · have heq : Hext' = fun w => Hext' (w - (z + v)) := by
          ext w; simpa [sub_add_cancel] using hHext_per (w - (z + v)) (z + v) h2
        rw [heq]
        refine differentiableAt_comp_sub (x := z) (c := z + v) ?_
        rw [show z - (z + v) = -v by ring]
        refine hnv_ext.differentiableAt.congr_of_eventuallyEq ?_
        filter_upwards [hnbhd_negv] with w hw
        by_cases hwnv : w = -v
        · subst hwnv; simp [Hext', bad, hnv, L.lattice.zero_mem]
        · have hnb := hw hwnv
          have hw1 : w ∉ L.lattice := fun h => hnb (Or.inl h)
          have hw2 : w + v ∉ L.lattice := fun h => hnb (Or.inr (Or.inr h))
          have hw3 : w - v ∉ L.lattice := fun h => hnb (Or.inr (Or.inl h))
          simp [Hext', hnb, hw1, hw2, hw3]
      · by_cases h3 : z - v ∈ L.lattice
        · have heq : Hext' = fun w => Hext' (w - (z - v)) := by
            ext w; simpa [sub_add_cancel] using hHext_per (w - (z - v)) (z - v) h3
          rw [heq]
          refine differentiableAt_comp_sub (x := z) (c := z - v) ?_
          rw [show z - (z - v) = v by ring]
          refine hcv_an.differentiableAt.congr_of_eventuallyEq ?_
          filter_upwards [hnbhd_v] with w hw
          by_cases hwv : w = v
          · subst hwv
            have h2vn : w + w ∉ L.lattice := by simpa [two_mul] using h2v
            simp [Hext', bad, hv, h2vn, L.lattice.zero_mem]
          · have hnb := hw hwv
            have hw1 : w ∉ L.lattice := fun h => hnb (Or.inl h)
            have hw2 : w + v ∉ L.lattice := fun h => hnb (Or.inr (Or.inr h))
            have hw3 : w - v ∉ L.lattice := fun h => hnb (Or.inr (Or.inl h))
            simp [Hext', hnb, hw1, hw2, hw3]
        · have hnb : ¬ bad z := by simp [bad, h1, h2, h3]
          have hopen : IsOpen {w : ℂ | ¬ bad w} := by
            have : {w : ℂ | ¬ bad w} = (L.lattice : Set ℂ)ᶜ ∩ ((fun w : ℂ => w - v) ⁻¹' (L.lattice : Set ℂ)ᶜ) ∩
                ((fun w : ℂ => w + v) ⁻¹' (L.lattice : Set ℂ)ᶜ) := by
              ext w; simp [bad, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, not_or, and_assoc]
            rw [this]
            exact (L.isClosed_lattice.isOpen_compl.inter
              (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const))).inter
              (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const))
          refine (hH_an_good z hnb).differentiableAt.congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds hnb] with w hw
          simp only [Set.mem_setOf_eq, bad, not_or] at hw
          simp [Hext', hw.1, hw.2.1, hw.2.2]
  have hconst := const_of_differentiable_periodic hHext_diff hHext_per u 0
  simp only [Hext', hu, huv, huv', L.lattice.zero_mem, ↓reduceIte] at hconst
  exact sub_eq_zero.mp hconst

private lemma weierstrassP_add (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (huv : u + v ∉ L.lattice) (huv' : u - v ∉ L.lattice) :
    ℘[L] (u + v) + ℘[L] u + ℘[L] v =
      ((℘'[L] u - ℘'[L] v) / (2 * (℘[L] u - ℘[L] v))) ^ 2 := by
  by_cases h2v : 2 * v ∉ L.lattice
  · exact weierstrassP_add_of_not_two_tors L hu hv h2v huv huv'
  · push_neg at h2v
    by_cases h2u : 2 * u ∉ L.lattice
    · have := weierstrassP_add_of_not_two_tors L hv hu h2u
        (by rwa [add_comm]) (fun hm => huv' (by simpa using L.lattice.neg_mem hm))
      rw [add_comm v u] at this
      rw [show ℘[L] (u + v) + ℘[L] u + ℘[L] v = ℘[L] (u + v) + ℘[L] v + ℘[L] u by ring, this]
      congr 1
      rw [← neg_sub (℘'[L] u), ← neg_sub (℘[L] u), mul_neg, neg_div_neg_eq]
    · push_neg at h2u
      -- Both u and v are distinct half-periods! Their sum is the 3rd half-period!
      have hpu : ℘'[L] u = 0 := (derivWeierstrassP_eq_zero_iff L hu).mpr h2u
      have hpv : ℘'[L] v = 0 := (derivWeierstrassP_eq_zero_iff L hv).mpr h2v
      rw [hpu, hpv, sub_self, zero_div, zero_pow two_ne_zero]
      -- Identify ℘(u), ℘(v), ℘(u+v) with the 3 distinct roots e₁, e₂, e₃ of 4X³ - g₂X - g₃!
      have hpuv : ℘'[L] (u + v) = 0 := (derivWeierstrassP_eq_zero_iff L huv).mpr
        (by rw [mul_add]; exact L.lattice.add_mem h2u h2v)
      have hru : 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ = 0 := by
        have := L.derivWeierstrassP_sq u hu; rw [hpu] at this; linear_combination -this
      have hrv : 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ = 0 := by
        have := L.derivWeierstrassP_sq v hv; rw [hpv] at this; linear_combination -this
      have hruv : 4 * ℘[L] (u + v) ^ 3 - L.g₂ * ℘[L] (u + v) - L.g₃ = 0 := by
        have := L.derivWeierstrassP_sq (u + v) huv; rw [hpuv] at this; linear_combination -this
      have hd1 : ℘[L] u ≠ ℘[L] v := fun h =>
        ((weierstrassP_eq_iff L hu hv).mp h).elim huv' huv
      have hd2 : ℘[L] u ≠ ℘[L] (u + v) := fun h =>
        ((weierstrassP_eq_iff L hu huv).mp h).elim
          (fun hm => hv (by simpa [show -(u - (u + v)) = v by ring] using L.lattice.neg_mem hm))
          (fun hm => hv (by simpa [show u + (u + v) - 2 * u = v by ring] using L.lattice.sub_mem hm h2u))
      have hd3 : ℘[L] v ≠ ℘[L] (u + v) := fun h =>
        ((weierstrassP_eq_iff L hv huv).mp h).elim
          (fun hm => hu (by simpa [show -(v - (u + v)) = u by ring] using L.lattice.neg_mem hm))
          (fun hm => hu (by simpa [show v + (u + v) - 2 * v = u by ring] using L.lattice.sub_mem hm h2v))
      have h12 : 4 * (℘[L] u ^ 2 + ℘[L] u * ℘[L] v + ℘[L] v ^ 2) - L.g₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hru - hrv : (℘[L] u - ℘[L] v) * _ = 0)).resolve_left
          (sub_ne_zero.mpr hd1)
      have h23 : 4 * (℘[L] v ^ 2 + ℘[L] v * ℘[L] (u + v) + ℘[L] (u + v) ^ 2) - L.g₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hrv - hruv : (℘[L] v - ℘[L] (u + v)) * _ = 0)).resolve_left
          (sub_ne_zero.mpr hd3)
      exact (mul_eq_zero.mp (by linear_combination h12 - h23 :
        4 * (℘[L] u - ℘[L] (u + v)) * (℘[L] (u + v) + ℘[L] u + ℘[L] v) = 0)).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd2))

private lemma derivWeierstrassP_add (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (huv : u + v ∉ L.lattice) (huv' : u - v ∉ L.lattice) :
    let W := (shortCurve L.g₂ L.g₃).toAffine
    let ℓ := (℘'[L] u - ℘'[L] v) / (2 * (℘[L] u - ℘[L] v))
    ℘'[L] (u + v) / 2 = W.addY (℘[L] u) (℘[L] v) (℘'[L] u / 2) ℓ := by
  dsimp only
  let W := (shortCurve L.g₂ L.g₃).toAffine
  let S : Set ℂ := ((L.lattice : Set ℂ) ∪ ((· + v) ⁻¹' (L.lattice : Set ℂ)) ∪
    ((· - v) ⁻¹' (L.lattice : Set ℂ)))ᶜ
  have hmem_S : ∀ z, z ∈ S ↔ z ∉ L.lattice ∧ z + v ∉ L.lattice ∧ z - v ∉ L.lattice := by
    intro z; simp [S, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, and_assoc]
  have hS_cnt : Sᶜ.Countable := by
    rw [compl_compl]
    have hc := countable_lattice L
    refine (hc.union ?_).union ?_
    · have : (· + v) ⁻¹' (L.lattice : Set ℂ) = (· - v) '' (L.lattice : Set ℂ) := by
        ext z; constructor
        · intro hz; exact ⟨z + v, hz, by ring⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [this]; exact hc.image _
    · have : (· - v) ⁻¹' (L.lattice : Set ℂ) = (· + v) '' (L.lattice : Set ℂ) := by
        ext z; constructor
        · intro hz; exact ⟨z - v, hz, by ring⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [this]; exact hc.image _
  have hS_conn : IsConnected S := by
    simpa only [compl_compl] using
      hS_cnt.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  let lhs : ℂ → ℂ := fun z => ℘'[L] (z + v) / 2
  let ell : ℂ → ℂ := fun z => (℘'[L] z - ℘'[L] v) / (2 * (℘[L] z - ℘[L] v))
  let rhs : ℂ → ℂ := fun z => W.addY (℘[L] z) (℘[L] v) (℘'[L] z / 2) (ell z)
  have hsq_eq : ∀ z ∈ S, lhs z ^ 2 = rhs z ^ 2 := by
    intro z hz
    obtain ⟨hz0, hzp, hzm⟩ := (hmem_S z).mp hz
    have hx3 : ℘[L] (z + v) = W.addX (℘[L] z) (℘[L] v) (ell z) := by
      have ha := weierstrassP_add L hz0 hv hzp hzm
      simp only [W, shortCurve, WeierstrassCurve.Affine.addX, ell]
      linear_combination ha
    have hneq : ℘[L] z ≠ ℘[L] v := fun h => ((weierstrassP_eq_iff L hz0 hv).mp h).elim hzm hzp
    have heq1 : W.Equation (℘[L] z) (℘'[L] z / 2) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      have := L.derivWeierstrassP_sq z hz0
      simp only [W, shortCurve]; linear_combination this / 4
    have heq2 : W.Equation (℘[L] v) (℘'[L] v / 2) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      have := L.derivWeierstrassP_sq v hv
      simp only [W, shortCurve]; linear_combination this / 4
    have hadd_eq : W.Equation (W.addX (℘[L] z) (℘[L] v) (ell z))
        (W.addY (℘[L] z) (℘[L] v) (℘'[L] z / 2) (ell z)) := by
      have hslope : W.slope (℘[L] z) (℘[L] v) (℘'[L] z / 2) (℘'[L] v / 2) = ell z := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hneq]
        simp only [ell]; field_simp [sub_ne_zero.mpr hneq]
      rw [← hslope]
      exact WeierstrassCurve.Affine.equation_add heq1 heq2 (fun h => hneq h.1)
    have h3 : (℘'[L] (z + v) / 2) ^ 2 =
        W.addX (℘[L] z) (℘[L] v) (ell z) ^ 3 + (-L.g₂ / 4) * W.addX (℘[L] z) (℘[L] v) (ell z) + (-L.g₃ / 4) := by
      rw [← hx3]
      have := L.derivWeierstrassP_sq (z + v) hzp
      linear_combination this / 4
    rw [WeierstrassCurve.Affine.equation_iff] at hadd_eq
    change (℘'[L] (z + v) / 2) ^ 2 = W.addY (℘[L] z) (℘[L] v) (℘'[L] z / 2) (ell z) ^ 2
    have ha1 : W.a₁ = 0 := rfl
    have ha2 : W.a₂ = 0 := rfl
    have ha3 : W.a₃ = 0 := rfl
    have ha4 : W.a₄ = -L.g₂ / 4 := rfl
    have ha6 : W.a₆ = -L.g₃ / 4 := rfl
    rw [ha1, ha2, ha3, ha4, ha6] at hadd_eq
    linear_combination h3 - hadd_eq
  have han_lhs : AnalyticOnNhd ℂ lhs S := fun z hz => by
    obtain ⟨_, hzp, _⟩ := (hmem_S z).mp hz
    exact (analyticAt_comp_add (L.analyticOnNhd_derivWeierstrassP (z + v) hzp)).div_const (c := 2)
  have han_rhs : AnalyticOnNhd ℂ rhs S := fun z hz => by
    obtain ⟨hz0, hzp, hzm⟩ := (hmem_S z).mp hz
    have hne : ℘[L] z - ℘[L] v ≠ 0 := by
      rw [sub_ne_zero, ne_eq, weierstrassP_eq_iff L hz0 hv]; exact fun h => h.elim hzm hzp
    have hp := L.analyticOnNhd_weierstrassP z hz0
    have hdp := L.analyticOnNhd_derivWeierstrassP z hz0
    have hell : AnalyticAt ℂ ell z :=
      (hdp.sub analyticAt_const).div (analyticAt_const.mul (hp.sub analyticAt_const))
        (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne)
    have hsub1 : AnalyticAt ℂ (fun w => ell w ^ 2 - ℘[L] w - ℘[L] v - ℘[L] w) z :=
      (((hell.pow 2).sub hp).sub analyticAt_const).sub hp
    have hsum1 : AnalyticAt ℂ (fun w => -(ell w * (ell w ^ 2 - ℘[L] w - ℘[L] v - ℘[L] w) + ℘'[L] w / 2)) z :=
      ((hell.mul hsub1).add (hdp.div_const (c := 2))).neg
    simpa [rhs, W, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] using hsum1
  have hprod0 : ∀ z ∈ S, (lhs z - rhs z) * (lhs z + rhs z) = 0 := fun z hz => by
    linear_combination hsq_eq z hz
  have hdich : (∀ z ∈ S, lhs z = rhs z) ∨ (∀ z ∈ S, lhs z = -rhs z) := by
    by_cases h1 : ∀ z ∈ S, lhs z - rhs z = 0
    · left; exact fun z hz => sub_eq_zero.mp (h1 z hz)
    · right
      push_neg at h1
      obtain ⟨z₀, hz₀S, hz₀ne⟩ := h1
      have hopen : IsOpen {z ∈ S | lhs z - rhs z ≠ 0} := by
        have hS_open : IsOpen S := by
          have : S = (L.lattice : Set ℂ)ᶜ ∩ ((fun z : ℂ => z + v) ⁻¹' (L.lattice : Set ℂ)ᶜ) ∩
              ((fun z : ℂ => z - v) ⁻¹' (L.lattice : Set ℂ)ᶜ) := by
            ext z; simp [S, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, not_or, and_assoc]
          rw [this]
          exact (L.isClosed_lattice.isOpen_compl.inter
            (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const))).inter
            (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const))
        refine isOpen_iff_mem_nhds.mpr fun z ⟨hzS, hzne⟩ => ?_
        have hc := ((han_lhs z hzS).sub (han_rhs z hzS)).continuousAt
        filter_upwards [hS_open.mem_nhds hzS, hc.tendsto.eventually_ne hzne] with w hw1 hw2
        exact ⟨hw1, hw2⟩
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, lhs z + rhs z = 0 := by
        have hmem_ev : ∀ᶠ w in 𝓝[≠] z₀, w ∈ S ∧ lhs w - rhs w ≠ 0 := nhdsWithin_le_nhds (hopen.mem_nhds ⟨hz₀S, hz₀ne⟩)
        refine (hmem_ev.mono fun w ⟨hwS, hwne⟩ =>
          (mul_eq_zero.mp (hprod0 w hwS)).resolve_left hwne).frequently
      intro z hz
      exact eq_neg_of_add_eq_zero_left
        ((han_lhs.add han_rhs).eqOn_zero_of_preconnected_of_frequently_eq_zero
          hS_conn.isPreconnected hz₀S hfreq hz)
  rcases hdich with hpos | hneg
  · exact hpos u ((hmem_S u).mpr ⟨hu, huv, huv'⟩)
  · exfalso
    have hnv : -v ∉ L.lattice := fun hm => hv (by simpa using L.lattice.neg_mem hm)
    have hlim_l : Tendsto (fun h : ℂ => h ^ 3 * lhs (-v + h)) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hdpE : Tendsto (fun h : ℂ => ℘'[L - (0 : ℂ)] h * h ^ 3) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto ℘'[L - (0 : ℂ)] (𝓝[≠] 0) (𝓝 (℘'[L - (0 : ℂ)] 0)) :=
          (L.analyticAt_derivWeierstrassPExcept 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun h : ℂ => h ^ 3) (𝓝[≠] 0) (𝓝 0) := by
          simpa using ((continuous_pow 3).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have ht : Tendsto (fun h : ℂ => (℘'[L - (0 : ℂ)] h * h ^ 3 - 2) / 2) (𝓝[≠] 0) (𝓝 (-1)) := by
        convert (hdpE.sub_const 2).div_const 2 using 1; norm_num
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      simp only [lhs, show -v + h + v = h by ring]
      have hdwp := L.derivWeierstrassPExcept_def (0 : L.lattice) h
      simp only [ZeroMemClass.coe_zero, sub_zero] at hdwp
      rw [hdwp]; field_simp [hh']; ring
    have hlim_x3 : Tendsto (fun h : ℂ => h ^ 2 * ℘[L] h) (𝓝[≠] 0) (𝓝 1) := by
      have hpE : Tendsto (fun h : ℂ => ℘[L - (0 : ℂ)] h * h ^ 2 + 1) (𝓝[≠] 0) (𝓝 1) := by
        have h1 : Tendsto ℘[L - (0 : ℂ)] (𝓝[≠] 0) (𝓝 0) := by
          simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun h : ℂ => h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.mul h2).add_const 1
      refine hpE.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      have hwp := L.weierstrassPExcept_def (0 : L.lattice) h
      simp only [ZeroMemClass.coe_zero, sub_zero] at hwp
      rw [hwp]; field_simp [hh']; ring
    have hlim_p0 : Tendsto (fun h : ℂ => h ^ 2 * ℘[L] (-v + h)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℂ => h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun h : ℂ => ℘[L] (-v + h)) (𝓝[≠] 0) (𝓝 (℘[L] (-v))) := by
        simpa [add_zero] using (continuousAt_comp_add_left (f := ℘[L]) (c := -v) (x := 0)
          (by simpa [add_zero] using (L.analyticOnNhd_weierstrassP (-v) hnv).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have hlim_y0 : Tendsto (fun h : ℂ => h ^ 3 * (℘'[L] (-v + h) / 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℂ => h ^ 3) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 3).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun h : ℂ => ℘'[L] (-v + h) / 2) (𝓝[≠] 0) (𝓝 (℘'[L] (-v) / 2)) := by
        simpa [add_zero] using ((continuousAt_comp_add_left (f := ℘'[L]) (c := -v) (x := 0)
          (by simpa [add_zero] using (L.analyticOnNhd_derivWeierstrassP (-v) hnv).continuousAt)).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have hlim_ell : Tendsto (fun h : ℂ => h * ell (-v + h)) (𝓝[≠] 0) (𝓝 1) := by
      by_cases h2v : 2 * v ∉ L.lattice
      · have h2v_ne : ℘'[L] v ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hv).mp h2v
        have hnum : Tendsto (fun h : ℂ => ℘'[L] (-v + h) - ℘'[L] v) (𝓝[≠] 0) (𝓝 (-2 * ℘'[L] v)) := by
          have hc : Tendsto (fun h : ℂ => ℘'[L] (-v + h)) (𝓝[≠] 0) (𝓝 (℘'[L] (-v))) := by
            simpa [add_zero] using (continuousAt_comp_add_left (f := ℘'[L]) (c := -v) (x := 0)
              (by simpa [add_zero] using (L.analyticOnNhd_derivWeierstrassP (-v) hnv).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          convert hc.sub_const (℘'[L] v) using 1
          rw [L.derivWeierstrassP_neg]; ring
        have hden : Tendsto (fun h : ℂ => 2 * dslope ℘[L] (-v) (-v + h)) (𝓝[≠] 0) (𝓝 (-2 * ℘'[L] v)) := by
          have hc : Tendsto (fun h : ℂ => dslope ℘[L] (-v) (-v + h)) (𝓝[≠] 0) (𝓝 (dslope ℘[L] (-v) (-v))) := by
            simpa [add_zero] using (continuousAt_comp_add_left (f := dslope ℘[L] (-v)) (c := -v) (x := 0)
              (by simpa [add_zero] using (analyticAt_dslope_of_analyticAt (L.analyticOnNhd_weierstrassP (-v) hnv)).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          convert hc.const_mul 2 using 1
          rw [dslope_same, deriv_weierstrassP_at, L.derivWeierstrassP_neg]; ring
        have hne : (-2 * ℘'[L] v : ℂ) ≠ 0 := mul_ne_zero (by norm_num) h2v_ne
        have ht : Tendsto (fun h : ℂ => (℘'[L] (-v + h) - ℘'[L] v) / (2 * dslope ℘[L] (-v) (-v + h))) (𝓝[≠] 0) (𝓝 1) := by
          have := hnum.div hden hne
          rw [div_self hne] at this
          exact this
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh' : h ≠ 0 := hh
        have hne_nv : -v + h ≠ -v := fun he => hh' (by linear_combination he)
        simp only [ell, dslope_of_ne _ hne_nv, slope_def_field, L.weierstrassP_neg,
          show -v + h - -v = h by ring]
        field_simp [hh']
      · push_neg at h2v
        have hpv : ℘'[L] v = 0 := (derivWeierstrassP_eq_zero_iff L hv).mpr h2v
        have hddv_ne : 6 * ℘[L] v ^ 2 - L.g₂ / 2 ≠ 0 := by
          intro hz
          have hsq := L.derivWeierstrassP_sq v hv
          rw [hpv] at hsq
          have : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 0 := by
            have h1 : L.g₂ = 12 * ℘[L] v ^ 2 := by linear_combination -2 * hz
            have h2 : L.g₃ = -8 * ℘[L] v ^ 3 := by linear_combination hsq - ℘[L] v * h1
            rw [h1, h2]; ring
          exact (half_periods_distinct L).2.2.2.2.2.2.2 this
        have hnum : Tendsto (fun h : ℂ => dslope ℘'[L] (-v) (-v + h)) (𝓝[≠] 0) (𝓝 (6 * ℘[L] v ^ 2 - L.g₂ / 2)) := by
          have hc : Tendsto (fun h : ℂ => dslope ℘'[L] (-v) (-v + h)) (𝓝[≠] 0) (𝓝 (dslope ℘'[L] (-v) (-v))) := by
            simpa [add_zero] using (continuousAt_comp_add_left (f := dslope ℘'[L] (-v)) (c := -v) (x := 0)
              (by simpa [add_zero] using (analyticAt_dslope_of_analyticAt (L.analyticOnNhd_derivWeierstrassP (-v) hnv)).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          simpa [dslope_same, (derivWeierstrassP_second L hnv).deriv, L.weierstrassP_neg] using hc
        have hden : Tendsto (fun h : ℂ => 2 * dslope (dslope ℘[L] (-v)) (-v) (-v + h)) (𝓝[≠] 0) (𝓝 (6 * ℘[L] v ^ 2 - L.g₂ / 2)) := by
          have hdd := analyticAt_dslope_of_analyticAt (analyticAt_dslope_of_analyticAt (L.analyticOnNhd_weierstrassP (-v) hnv))
          have hc : Tendsto (fun h : ℂ => dslope (dslope ℘[L] (-v)) (-v) (-v + h)) (𝓝[≠] 0)
              (𝓝 (dslope (dslope ℘[L] (-v)) (-v) (-v))) := by
            simpa [add_zero] using (continuousAt_comp_add_left (f := dslope (dslope ℘[L] (-v)) (-v)) (c := -v) (x := 0)
              (by simpa [add_zero] using hdd.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          convert hc.const_mul 2 using 1
          have h1 := iteratedDeriv_dslope_self (L.analyticOnNhd_weierstrassP (-v) hnv) 1
          rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, L.deriv_weierstrassP] at h1
          rw [show dslope (dslope ℘[L] (-v)) (-v) (-v) = deriv (dslope ℘[L] (-v)) (-v) from dslope_same _ _,
            h1, (derivWeierstrassP_second L hnv).deriv, L.weierstrassP_neg]
          norm_num; ring
        have ht : Tendsto (fun h : ℂ => dslope ℘'[L] (-v) (-v + h) / (2 * dslope (dslope ℘[L] (-v)) (-v) (-v + h))) (𝓝[≠] 0) (𝓝 1) := by
          have := hnum.div hden hddv_ne
          rw [div_self hddv_ne] at this
          exact this
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh' : h ≠ 0 := hh
        have hne_nv : -v + h ≠ -v := fun he => hh' (by linear_combination he)
        simp only [ell, hpv, sub_zero, dslope_of_ne _ hne_nv, slope_def_field,
          L.derivWeierstrassP_neg, neg_zero, L.weierstrassP_neg,
          dslope_same, deriv_weierstrassP_at L (-v), show -v + h - -v = h by ring]
        field_simp [hh']
    have hnbhd : ∀ᶠ h in 𝓝[≠] (0 : ℂ), -v + h ∈ S := by
      have ha : ∀ᶠ h in 𝓝 (0 : ℂ), -v + h ∉ L.lattice :=
        (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hnv)
      by_cases h2v : 2 * v ∉ L.lattice
      · have hb : ∀ᶠ h in 𝓝 (0 : ℂ), -v + h - v ∉ L.lattice :=
          (L.isClosed_lattice.isOpen_compl.preimage ((continuous_const.add continuous_id).sub continuous_const)).mem_nhds
            (by
              show -v + 0 - v ∉ L.lattice
              intro hm; exact h2v (by have := L.lattice.neg_mem hm; rwa [show -(-v + 0 - v) = 2 * v by ring] at this))
        filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
          hb.filter_mono nhdsWithin_le_nhds,
          nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with h hh h1 h2 h3
        have hh' : h ≠ 0 := hh
        have h3' : h ∉ (L.lattice : Set ℂ) \ {0} := h3
        exact (hmem_S (-v + h)).mpr ⟨h1, by simpa [show -v + h + v = h by ring] using fun hm => h3' ⟨hm, hh'⟩, h2⟩
      · push_neg at h2v
        filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
          nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with h hh h1 h3
        have hh' : h ≠ 0 := hh
        have h3' : h ∉ (L.lattice : Set ℂ) \ {0} := h3
        refine (hmem_S (-v + h)).mpr ⟨h1,
          by simpa [show -v + h + v = h by ring] using fun hm => h3' ⟨hm, hh'⟩,
          by
            rw [show -v + h - v = h - 2 * v by ring]
            intro hm
            exact h3' ⟨by simpa using L.lattice.add_mem hm h2v, hh'⟩⟩
    have hlim_r : Tendsto (fun h : ℂ => h ^ 3 * rhs (-v + h)) (𝓝[≠] 0) (𝓝 (-1)) := by
      have ht : Tendsto (fun h : ℂ => -((h * ell (-v + h)) * (h ^ 2 * ℘[L] h - h ^ 2 * ℘[L] (-v + h)) + h ^ 3 * (℘'[L] (-v + h) / 2))) (𝓝[≠] 0) (𝓝 (-1)) := by
        convert ((hlim_ell.mul (hlim_x3.sub hlim_p0)).add hlim_y0).neg using 1; norm_num
      refine ht.congr' ?_
      filter_upwards [hnbhd] with h hS'
      obtain ⟨h1, h2, h3⟩ := (hmem_S (-v + h)).mp hS'
      have ha := weierstrassP_add L h1 hv h2 h3
      simp only [show -v + h + v = h by ring] at ha
      have hx3 : (ell (-v + h)) ^ 2 - ℘[L] (-v + h) - ℘[L] v = ℘[L] h := by
        simp only [ell]; linear_combination -ha
      have hdiff : ell (-v + h) ^ 2 - 0 - 0 - ℘[L] (-v + h) - ℘[L] v - ℘[L] (-v + h) =
          ℘[L] h - ℘[L] (-v + h) := by linear_combination hx3
      simp only [rhs, W, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      have hdiff2 : ell (-v + h) ^ 2 - ℘[L] (-v + h) - ℘[L] v - ℘[L] (-v + h) = ℘[L] h - ℘[L] (-v + h) := by
        linear_combination hx3
      rw [show (℘'[L] (-v + h) - ℘'[L] v) / (2 * (℘[L] (-v + h) - ℘[L] v)) = ell (-v + h) from rfl] at *
      rw [hdiff2]; ring
    have hcontra : Tendsto (fun h : ℂ => h ^ 3 * lhs (-v + h)) (𝓝[≠] 0) (𝓝 1) := by
      have ht := hlim_r.neg; rw [neg_neg] at ht
      refine ht.congr' ?_
      filter_upwards [hnbhd] with h hS'
      rw [hneg (-v + h) hS']; ring
    have := tendsto_nhds_unique hlim_l hcontra
    norm_num at this

private lemma weierstrassP_double (L : PeriodPair) {u : ℂ}
    (hu : u ∉ L.lattice) (h2u : 2 * u ∉ L.lattice) :
    let W := (shortCurve L.g₂ L.g₃).toAffine
    let ℓ := (3 * ℘[L] u ^ 2 + (-L.g₂ / 4)) / ℘'[L] u
    ℘[L] (u + u) = W.addX (℘[L] u) (℘[L] u) ℓ ∧
    ℘'[L] (u + u) / 2 = W.addY (℘[L] u) (℘[L] u) (℘'[L] u / 2) ℓ := by
  dsimp only
  let W := (shortCurve L.g₂ L.g₃).toAffine
  let ℓ := (3 * ℘[L] u ^ 2 + (-L.g₂ / 4)) / ℘'[L] u
  have hp'_ne : ℘'[L] u ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hu).mp h2u
  have hell_eq : ℓ = (6 * ℘[L] u ^ 2 - L.g₂ / 2) / (2 * ℘'[L] u) := by
    simp only [ℓ]; field_simp [hp'_ne]; ring
  have hlim_ell : Tendsto (fun z : ℂ => (℘'[L] z - ℘'[L] u) / (2 * (℘[L] z - ℘[L] u))) (𝓝[≠] u) (𝓝 ℓ) := by
    rw [hell_eq]
    have hnum := (analyticAt_dslope_of_analyticAt (L.analyticOnNhd_derivWeierstrassP u hu)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
    have hden : Tendsto (fun z => 2 * dslope ℘[L] u z) (𝓝[≠] u) (𝓝 (2 * dslope ℘[L] u u)) :=
      ((analyticAt_dslope_of_analyticAt (L.analyticOnNhd_weierstrassP u hu)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))).const_mul 2
    have hne : 2 * dslope ℘[L] u u ≠ 0 := by
      rw [dslope_same, deriv_weierstrassP_at]; exact mul_ne_zero two_ne_zero hp'_ne
    have ht := hnum.div hden hne
    rw [dslope_same, dslope_same, (derivWeierstrassP_second L hu).deriv,
      deriv_weierstrassP_at] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ u := hz
    rw [Pi.div_apply, dslope_of_ne _ hz', dslope_of_ne _ hz', slope_def_field, slope_def_field]
    field_simp [sub_ne_zero.mpr hz']
  have hlim_p : Tendsto ℘[L] (𝓝[≠] u) (𝓝 (℘[L] u)) :=
    (L.analyticOnNhd_weierstrassP u hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dp : Tendsto ℘'[L] (𝓝[≠] u) (𝓝 (℘'[L] u)) :=
    (L.analyticOnNhd_derivWeierstrassP u hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_p2 : Tendsto (fun z => ℘[L] (z + u)) (𝓝[≠] u) (𝓝 (℘[L] (u + u))) :=
    (continuousAt_comp_add_right (L.analyticOnNhd_weierstrassP (u + u) (by simpa [two_mul] using h2u)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dp2 : Tendsto (fun z => ℘'[L] (z + u) / 2) (𝓝[≠] u) (𝓝 (℘'[L] (u + u) / 2)) :=
    ((continuousAt_comp_add_right (L.analyticOnNhd_derivWeierstrassP (u + u) (by simpa [two_mul] using h2u)).continuousAt).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
  have hnbhd : ∀ᶠ z in 𝓝[≠] u, z ∉ L.lattice ∧ z + u ∉ L.lattice ∧ z - u ∉ L.lattice := by
    have h1 : ∀ᶠ z in 𝓝[≠] u, z ∉ L.lattice := nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hu)
    have h2 : ∀ᶠ z in 𝓝[≠] u, z + u ∉ L.lattice := nhdsWithin_le_nhds ((L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add (continuous_const (y := u)))).mem_nhds (by simpa [two_mul] using h2u))
    have h3 : ∀ᶠ z in 𝓝[≠] u, z - u ∉ L.lattice := by
      have := ((continuous_id.sub (continuous_const (y := u))).tendsto u).eventually
        (by change (L.lattice : Set ℂ)ᶜ ∪ {0} ∈ 𝓝 (u - u); rw [sub_self]; simpa [Set.diff_eq, Set.compl_inter] using L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with z hz hzm hm
      rcases hzm with hc | hc
      · exact hc hm
      · exact hz (sub_eq_zero.mp hc)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  constructor
  · have hL := hlim_p2
    have hR := ((hlim_ell.pow 2).sub hlim_p).sub_const (℘[L] u)
    have heq := tendsto_nhds_unique hL (hR.congr' (hnbhd.mono fun z ⟨h1, h2, h3⟩ => by
      have := weierstrassP_add L h1 hu h2 h3; linear_combination -this))
    simp only [W, shortCurve, WeierstrassCurve.Affine.addX]
    linear_combination heq
  · have hL := hlim_dp2
    have hR : Tendsto (fun z => -(((℘'[L] z - ℘'[L] u) / (2 * (℘[L] z - ℘[L] u))) *
        ((((℘'[L] z - ℘'[L] u) / (2 * (℘[L] z - ℘[L] u))) ^ 2 - ℘[L] z - ℘[L] u) - ℘[L] z) + ℘'[L] z / 2))
        (𝓝[≠] u) (𝓝 (W.addY (℘[L] u) (℘[L] u) (℘'[L] u / 2) ℓ)) := by
      simp only [W, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
      simpa using ((hlim_ell.mul (((hlim_ell.pow 2).sub hlim_p).sub_const (℘[L] u) |>.sub hlim_p)).add (hlim_dp.div_const 2)).neg
    exact tendsto_nhds_unique hL (hR.congr' (hnbhd.mono fun z ⟨h1, h2, h3⟩ => by
      have := derivWeierstrassP_add L h1 hu h2 h3
      simp only [W, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] at this ⊢
      linear_combination -this))

private lemma weierstrassP_surj (L : PeriodPair) (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  by_contra hno
  push_neg at hno
  let F : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hF_per : ∀ z, ∀ ω ∈ L.lattice, F (z + ω) = F z := by
    intro z ω hω
    simp only [F, L.lattice.add_mem_iff_left hω, L.weierstrassP_add_coe z ⟨ω, hω⟩]
  have hF_diff0 : DifferentiableAt ℂ F 0 := by
    let g : ℂ → ℂ := fun z => z ^ 2 / (℘[L - (0 : ℂ)] z * z ^ 2 + 1 - x * z ^ 2)
    have hg_an : AnalyticAt ℂ g 0 := by
      have hpE := L.analyticAt_weierstrassPExcept 0
      refine (analyticAt_id.pow 2).div (((hpE.mul (analyticAt_id.pow 2)).add analyticAt_const).sub (analyticAt_const.mul (analyticAt_id.pow 2))) (by simp)
    refine hg_an.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [F, g, L.lattice.zero_mem]
    · have hzn : z ∉ L.lattice := fun h => hz ⟨h, hz0⟩
      have hwp : ℘[L] z = ℘[L - (0 : ℂ)] z + 1 / z ^ 2 := by
        have := L.weierstrassPExcept_def (0 : L.lattice) z
        simp only [ZeroMemClass.coe_zero, sub_zero] at this
        rw [this]; ring
      simp only [F, hzn, ↓reduceIte, g, hwp]
      have hne : ℘[L - (0 : ℂ)] z + 1 / z ^ 2 - x ≠ 0 := by
        rw [← hwp]; exact sub_ne_zero.mpr (hno z hzn)
      field_simp [hz0, hne]
  have hF_diff : Differentiable ℂ F := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have heq : F = fun w => F (w - z) := by
        ext w; simpa [sub_add_cancel] using hF_per (w - z) z hz
      rw [heq]; exact differentiableAt_comp_sub (by simpa [sub_self] using hF_diff0)
    · have hev : F =ᶠ[𝓝 z] (fun w => (℘[L] w - x)⁻¹) := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw; exact if_neg hw
      exact (((L.analyticOnNhd_weierstrassP z hz).differentiableAt.sub_const x).inv
        (sub_ne_zero.mpr (hno z hz))).congr_of_eventuallyEq hev
  have h0 := const_of_differentiable_periodic hF_diff hF_per (L.ω₁ / 2) 0
  simp only [F, L.ω₁_div_two_notMem_lattice, L.lattice.zero_mem, ↓reduceIte, inv_eq_zero] at h0
  exact hno (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice (sub_eq_zero.mp h0)

private lemma shortCurve_nonsingular_of_mem (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    (shortCurve L.g₂ L.g₃).toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2) := by
  have heq : (shortCurve L.g₂ L.g₃).toAffine.Equation (℘[L] z) (℘'[L] z / 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have := L.derivWeierstrassP_sq z hz
    simp only [shortCurve]; linear_combination this / 4
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular
    (W := (shortCurve L.g₂ L.g₃).toAffine)).mp heq

private def uniformizationMap (L : PeriodPair) (z : ℂ) :
    (shortCurve L.g₂ L.g₃).toAffine.Point :=
  if hz : z ∈ L.lattice then 0
  else WeierstrassCurve.Affine.Point.some _ _ (shortCurve_nonsingular_of_mem L hz)

private lemma uniformizationMap_add_lattice (L : PeriodPair) (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    uniformizationMap L (z + ω) = uniformizationMap L z := by
  unfold uniformizationMap
  have hiff : z + ω ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hω
  by_cases hz : z ∈ L.lattice
  · simp [hz, hiff.mpr hz]
  · simp only [hz, mt hiff.mp hz, ↓reduceDIte]
    congr 1
    · exact L.weierstrassP_add_coe z ⟨ω, hω⟩
    · rw [L.derivWeierstrassP_add_coe z ⟨ω, hω⟩]

private lemma uniformizationMap_neg (L : PeriodPair) (z : ℂ) :
    uniformizationMap L (-z) = -uniformizationMap L z := by
  unfold uniformizationMap
  by_cases hz : z ∈ L.lattice
  · simp [hz, L.lattice.neg_mem hz]
  · have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
    simp only [hz, hnz, ↓reduceDIte, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    · exact L.weierstrassP_neg z
    · simp only [shortCurve, WeierstrassCurve.Affine.negY, L.derivWeierstrassP_neg]; ring

private lemma uniformizationMap_add (L : PeriodPair) (u v : ℂ) :
    uniformizationMap L (u + v) = uniformizationMap L u + uniformizationMap L v := by
  by_cases hu : u ∈ L.lattice
  · rw [show uniformizationMap L u = 0 by simp [uniformizationMap, hu], zero_add, add_comm, uniformizationMap_add_lattice L v hu]
  by_cases hv : v ∈ L.lattice
  · rw [show uniformizationMap L v = 0 by simp [uniformizationMap, hv], add_zero, uniformizationMap_add_lattice L u hv]
  by_cases huv : u + v ∈ L.lattice
  · have hneg : v = -u + (u + v) := by ring
    rw [show uniformizationMap L (u + v) = 0 by simp [uniformizationMap, huv],
      hneg, uniformizationMap_add_lattice L (-u) huv, uniformizationMap_neg L u, add_neg_cancel]
  by_cases huv' : u - v ∈ L.lattice
  · -- Then u ≡ v mod L.lattice, so doubling case!
    have h2u : 2 * u ∉ L.lattice := fun h => huv (by
      have : u + v = 2 * u - (u - v) := by ring
      rw [this]; exact L.lattice.sub_mem h huv')
    have hu_eq : u = v + (u - v) := by ring
    have hdouble : uniformizationMap L (u + u) = uniformizationMap L u + uniformizationMap L u := by
      have hp'_ne : ℘'[L] u ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hu).mp h2u
      have hy_ne : ℘'[L] u / 2 ≠ (shortCurve L.g₂ L.g₃).toAffine.negY (℘[L] u) (℘'[L] u / 2) := by
        simp only [shortCurve, WeierstrassCurve.Affine.negY]; intro h
        exact hp'_ne (by linear_combination h)
      unfold uniformizationMap
      rw [dif_neg (by simpa [two_mul] using h2u), dif_neg hu,
        WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
      have hd := weierstrassP_double L hu h2u
      have hsl : (shortCurve L.g₂ L.g₃).toAffine.slope (℘[L] u) (℘[L] u) (℘'[L] u / 2) (℘'[L] u / 2) =
          (3 * ℘[L] u ^ 2 + (-L.g₂ / 4)) / ℘'[L] u := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
        simp only [shortCurve, WeierstrassCurve.Affine.negY]; field_simp [hp'_ne]; ring
      congr 1
      · exact hd.1.trans (by rw [← hsl])
      · exact hd.2.trans (by rw [← hsl])
    rw [show u + v = (u + u) - (u - v) by ring,
      show (u + u) - (u - v) = (u + u) + (-(u - v)) by ring,
      uniformizationMap_add_lattice L (u + u) (L.lattice.neg_mem huv'),
      hdouble,
      show v = u + (-(u - v)) by ring,
      uniformizationMap_add_lattice L u (L.lattice.neg_mem huv')]
  · -- General case: ℘(u) ≠ ℘(v)
    have hx_ne : ℘[L] u ≠ ℘[L] v := fun h =>
      ((weierstrassP_eq_iff L hu hv).mp h).elim huv' huv
    unfold uniformizationMap
    rw [dif_neg huv, dif_neg hu, dif_neg hv, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
    have hsl : (shortCurve L.g₂ L.g₃).toAffine.slope (℘[L] u) (℘[L] v) (℘'[L] u / 2) (℘'[L] v / 2) =
        (℘'[L] u - ℘'[L] v) / (2 * (℘[L] u - ℘[L] v)) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      field_simp [sub_ne_zero.mpr hx_ne]
    have ha := weierstrassP_add L hu hv huv huv'
    have hd := derivWeierstrassP_add L hu hv huv huv'
    congr 1
    · rw [hsl]; simp only [shortCurve, WeierstrassCurve.Affine.addX]; linear_combination ha
    · rw [hsl]; exact hd

private def uniformizationAddEquiv (L : PeriodPair) :
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ (shortCurve L.g₂ L.g₃).toAffine.Point :=
  let φ : (ℂ ⧸ L.lattice.toAddSubgroup) →+ (shortCurve L.g₂ L.g₃).toAffine.Point :=
    QuotientAddGroup.lift L.lattice.toAddSubgroup
      { toFun := uniformizationMap L
        map_zero' := by simp [uniformizationMap, L.lattice.zero_mem]
        map_add' := uniformizationMap_add L }
      (fun ω hω => by simp [uniformizationMap, show ω ∈ L.lattice from hω])
  AddEquiv.ofBijective φ ⟨(by
    rw [injective_iff_map_eq_zero]
    intro q
    refine QuotientAddGroup.induction_on q fun z hz => ?_
    change uniformizationMap L z = 0 at hz
    unfold uniformizationMap at hz
    split_ifs at hz with h
    · exact (QuotientAddGroup.eq_zero_iff z).mpr h),
    (by
    intro P
    cases P with
    | zero => exact ⟨0, map_zero φ⟩
    | some x y h =>
      obtain ⟨z, hz, rfl⟩ := weierstrassP_surj L x
      have hsq : y ^ 2 = (℘'[L] z / 2) ^ 2 := by
        have heq := (WeierstrassCurve.Affine.equation_iff (℘[L] z) y).mp h.1
        have hdp := L.derivWeierstrassP_sq z hz
        simp only [shortCurve] at heq; linear_combination heq - hdp / 4
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · refine ⟨QuotientAddGroup.mk z, ?_⟩
        change uniformizationMap L z = _
        simp [uniformizationMap, hz]
      · refine ⟨QuotientAddGroup.mk (-z), ?_⟩
        have hnz : -z ∉ L.lattice := fun hm => hz (by simpa using L.lattice.neg_mem hm)
        change uniformizationMap L (-z) = _
        simp only [uniformizationMap, hnz, ↓reduceDIte]
        congr 1
        · exact L.weierstrassP_neg z
        · rw [L.derivWeierstrassP_neg]; ring)⟩

end OMA.EllipticPrimeTorsion



namespace OMA.EllipticPrimeTorsion

open Complex Filter Topology PeriodPair LSG.Weierstrass ModularForm EisensteinSeries
open scoped UpperHalfPlane Modular MatrixGroups Classical

/-! ### Module 3: Modular `j`-invariant surjectivity and lattice matching `(g₂, g₃)` -/

private def tauPeriodPair (τ : ℍ) : PeriodPair where
  ω₁ := (τ : ℂ)
  ω₂ := 1
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * (τ : ℂ) + (g 1 : ℂ) = 0 := by
      simpa [Fin.sum_univ_two, Complex.real_smul] using hg
    have him : g 0 * τ.im = 0 := by
      have := congrArg Complex.im hsum
      simpa using this
    have hg0 : g 0 = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    have hg1 : g 1 = 0 := by
      have := congrArg Complex.re hsum
      simpa [hg0] using this
    intro i; fin_cases i <;> assumption

private lemma tauPeriodPair_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (tauPeriodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let e : (Fin 2 → ℤ) ≃ (tauPeriodPair τ).lattice :=
    { toFun := fun v => ⟨v 0 * (τ : ℂ) + v 1,
        PeriodPair.mem_lattice.mpr ⟨v 0, v 1, by simp [tauPeriodPair]⟩⟩
      invFun := fun w =>
        let h := PeriodPair.mem_lattice.mp w.2
        ![Classical.choose h, Classical.choose (Classical.choose_spec h)]
      left_inv := fun v => by
        dsimp only
        set hw : v 0 * (τ : ℂ) + v 1 ∈ (tauPeriodPair τ).lattice :=
          PeriodPair.mem_lattice.mpr ⟨v 0, v 1, by simp [tauPeriodPair]⟩
        set h := PeriodPair.mem_lattice.mp hw
        set m := Classical.choose h
        set n := Classical.choose (Classical.choose_spec h)
        have hspec : (m : ℂ) * (τ : ℂ) + (n : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) := by
          simpa [tauPeriodPair, m, n] using Classical.choose_spec (Classical.choose_spec h)
        have him : ((m : ℝ) - (v 0 : ℝ)) * τ.im = 0 := by
          have := congrArg Complex.im hspec
          simp at this
          rcases this with h0 | hi
          · rw [show (m : ℝ) = (v 0 : ℝ) by exact_mod_cast h0, sub_self, zero_mul]
          · exact absurd hi τ.im_ne_zero
        have h0 : m = v 0 := by
          have : (m : ℝ) = (v 0 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right τ.im_ne_zero)
          exact_mod_cast this
        have h1 : n = v 1 := by
          have := congrArg Complex.re hspec
          simp [h0] at this; exact_mod_cast this
        ext i; fin_cases i <;> simp [m, n, h0, h1]
      right_inv := fun w => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (Classical.choose_spec (PeriodPair.mem_lattice.mp w.2))
        simpa [tauPeriodPair] using hspec }
  have hG : (tauPeriodPair τ).G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [PeriodPair.G, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    simp [e, eisSummand, zpow_neg, zpow_natCast]
  rw [hG, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ]
  have hE : ModularForm.E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := by
    change (1 / 2 : ℂ) * eisensteinSeriesSIF (N := 1) 0 k τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ
    rw [eisensteinSeriesSIF_apply]
  rw [hE]
  ring

private lemma tauPeriodPair_g₂ (τ : ℍ) :
    (tauPeriodPair τ).g₂ = (4 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 * E₄ τ := by
  rw [PeriodPair.g₂, tauPeriodPair_G τ (by norm_num) ⟨2, rfl⟩]
  have hz4 : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four
  have hcast : ((4 : ℕ) : ℂ) = 4 := by norm_num
  change 60 * (2 * riemannZeta 4 * E (by norm_num : 3 ≤ 4) τ) = _
  rw [hz4]; ring

private lemma tauPeriodPair_g₃ (τ : ℍ) :
    (tauPeriodPair τ).g₃ = (8 / 27 : ℂ) * (Real.pi : ℂ) ^ 6 * E₆ τ := by
  rw [PeriodPair.g₃, tauPeriodPair_G τ (by norm_num) ⟨3, rfl⟩]
  have hz6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
    have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
    norm_num [hb6, Nat.factorial] at h
    linear_combination h
  change 140 * (2 * riemannZeta 6 * E (by norm_num : 3 ≤ 6) τ) = _
  rw [hz6]; ring

private def jFun (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

private lemma jFun_eq_g (τ : ℍ) :
    jFun τ = 1728 * (tauPeriodPair τ).g₂ ^ 3 /
      ((tauPeriodPair τ).g₂ ^ 3 - 27 * (tauPeriodPair τ).g₃ ^ 2) := by
  have hpi : (Real.pi : ℂ) ^ 12 ≠ 0 := pow_ne_zero 12 (by exact_mod_cast Real.pi_ne_zero)
  have hden : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := by
    have := discriminant_ne_zero τ
    rw [discriminant_eq_E₄_cube_sub_E₆_sq τ] at this
    exact fun h => this (by simp [h])
  have hA : (tauPeriodPair τ).g₂ ^ 3 = (64 / 27 : ℂ) * (Real.pi : ℂ) ^ 12 * E₄ τ ^ 3 := by
    rw [tauPeriodPair_g₂]; ring
  have hB : (tauPeriodPair τ).g₂ ^ 3 - 27 * (tauPeriodPair τ).g₃ ^ 2 =
      (64 / 27 : ℂ) * (Real.pi : ℂ) ^ 12 * (E₄ τ ^ 3 - E₆ τ ^ 2) := by
    rw [tauPeriodPair_g₂, tauPeriodPair_g₃]; ring
  have hfac : (64 / 27 : ℂ) * (Real.pi : ℂ) ^ 12 ≠ 0 := mul_ne_zero (by norm_num) hpi
  rw [jFun, discriminant_eq_E₄_cube_sub_E₆_sq τ, hB, hA]
  field_simp [hden, hfac]

private lemma jFun_smul (g : SL(2, ℤ)) (τ : ℍ) : jFun (g • τ) = jFun τ := by
  have hg : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE4_s : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] g) τ = E₄ τ := congrFun (E₄.slash_action_eq' _ hg) τ
  have hΔ_s : (discriminant ∣[(12 : ℤ)] g) τ = discriminant τ := congrFun (CuspForm.discriminant.slash_action_eq' _ hg) τ
  have hE4 := (ModularForm.slash_action_eq'_iff 4 E₄ g τ).mp hE4_s
  have hΔ := (ModularForm.slash_action_eq'_iff 12 discriminant g τ).mp hΔ_s
  have hE4' : E₄ (g • τ) = (UpperHalfPlane.denom g τ) ^ (4 : ℤ) * E₄ τ := by
    simpa [UpperHalfPlane.denom] using hE4
  have hΔ' : discriminant (g • τ) = (UpperHalfPlane.denom g τ) ^ (12 : ℤ) * discriminant τ := by
    simpa [UpperHalfPlane.denom] using hΔ
  have hd : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  simp only [jFun, hE4', hΔ']
  have hd12 : (UpperHalfPlane.denom g τ) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero 12 hd
  have hpow : ((UpperHalfPlane.denom g τ) ^ (4 : ℤ)) ^ 3 = (UpperHalfPlane.denom g τ) ^ (12 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [mul_pow, hpow, mul_div_mul_left _ _ hd12]

private lemma jFun_continuous : Continuous jFun := by
  have h1 : Continuous (E₄ : ℍ → ℂ) := E₄.holo'.continuous
  have h2 : Continuous (discriminant : ℍ → ℂ) := CuspForm.discriminant.holo'.continuous
  exact (h1.pow 3).div h2 discriminant_ne_zero

private lemma jFun_tendsto_atImInfty : Tendsto (fun τ : ℍ => ‖jFun τ‖) UpperHalfPlane.atImInfty atTop := by
  have hE4_lim : Tendsto (E₄ : ℍ → ℂ) UpperHalfPlane.atImInfty (𝓝 1) := by
    have hq := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    have hval : UpperHalfPlane.valueAtInfty E₄ = 1 := by
      have h0 := UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      rw [h0] at hq; exact hq
    obtain ⟨c, hc, hbig⟩ := ModularFormClass.exp_decay_sub_atImInfty' E₄
    rw [hval] at hbig
    have ht0 : Tendsto (fun τ : ℍ => Real.exp (-c * τ.im)) UpperHalfPlane.atImInfty (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have him : Tendsto (fun τ : ℍ => τ.im) UpperHalfPlane.atImInfty atTop := tendsto_comap
      exact (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).comp him
    have hsub : Tendsto (fun τ : ℍ => E₄ τ - 1) UpperHalfPlane.atImInfty (𝓝 0) :=
      hbig.trans_tendsto ht0
    simpa using hsub.add_const 1
  have hΔ_lim : Tendsto (fun τ : ℍ => ‖discriminant τ‖) UpperHalfPlane.atImInfty (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [norm_zero] using discriminant_isZeroAtImInfty.norm,
      Eventually.of_forall fun τ => norm_pos_iff.mpr (discriminant_ne_zero τ)⟩
  have hE4_n : Tendsto (fun τ : ℍ => ‖E₄ τ ^ 3‖) UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa using (hE4_lim.pow 3).norm
  have hinv : Tendsto (fun τ : ℍ => ‖discriminant τ‖⁻¹) UpperHalfPlane.atImInfty atTop :=
    tendsto_inv_nhdsGT_zero.comp hΔ_lim
  simpa [jFun, norm_div, div_eq_mul_inv] using hE4_n.pos_mul_atTop one_pos hinv

private lemma jFun_surjective : Function.Surjective jFun := by
  have hrange_eq : Set.range jFun = (jFun ∘ UpperHalfPlane.ofComplex) '' {z : ℂ | 0 < z.im} := by
    ext w; constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ, τ.im_pos, by simp [UpperHalfPlane.ofComplex_apply]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]⟩
  have hopen : IsOpen (Set.range jFun) := by
    rw [hrange_eq]
    have hdiff : DifferentiableOn ℂ (jFun ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} := by
      have h1 : DifferentiableOn ℂ (E₄ ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
        UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'
      have h2 : DifferentiableOn ℂ (discriminant ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
        UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
      exact (h1.pow 3).div h2 fun z hz => by
        change discriminant (UpperHalfPlane.ofComplex z) ≠ 0
        exact discriminant_ne_zero _
    have han : AnalyticOnNhd ℂ (jFun ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
      hdiff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hconv : Convex ℝ {z : ℂ | 0 < z.im} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy
      · have hax : 0 < a * x.im := mul_pos ha' hx
        have hby : 0 ≤ b * y.im := mul_nonneg hb hy.le
        linarith
    rcases han.is_constant_or_isOpen hconv.isPreconnected with ⟨c, hc⟩ | ho
    · exfalso
      have hbdd : ∀ τ : ℍ, ‖jFun τ‖ ≤ ‖c‖ := fun τ => by
        have := hc (z := (τ : ℂ)) τ.im_pos
        simp [UpperHalfPlane.ofComplex_apply] at this
        rw [this]
      have hev := (jFun_tendsto_atImInfty.eventually_gt_atTop ‖c‖)
      obtain ⟨τ, hτ⟩ := hev.exists
      linarith [hbdd τ]
    · exact ho _ (Set.Subset.refl _) UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hclosed : IsClosed (Set.range jFun) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu hlim
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto u hlim).subset_closedBall 0
    have hM' : ∀ n, ‖u n‖ ≤ max M 1 := fun n => by
      have := hM (Set.mem_range_self n)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hev := jFun_tendsto_atImInfty.eventually_gt_atTop (max M 1)
    rw [UpperHalfPlane.atImInfty, eventually_comap, eventually_atTop] at hev
    obtain ⟨Y, hY⟩ := hev
    have hex_fd : ∀ n, ∃ τ ∈ ModularGroup.truncatedFundamentalDomain Y, jFun τ = u n := by
      intro n
      obtain ⟨τ₀, hτ₀⟩ := hu n
      obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ₀
      refine ⟨g • τ₀, ⟨hg, ?_⟩, by rw [jFun_smul, hτ₀]⟩
      by_contra hlt
      push_neg at hlt
      have hgt := hY (g • τ₀).im hlt.le (g • τ₀) rfl
      rw [jFun_smul, hτ₀] at hgt
      linarith [hM' n]
    choose τ hτ_mem hτ_eq using hex_fd
    obtain ⟨τ₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (ModularGroup.isCompact_truncatedFundamentalDomain Y).tendsto_subseq hτ_mem
    refine ⟨τ₀, tendsto_nhds_unique ((jFun_continuous.tendsto τ₀).comp hφ_lim) ?_⟩
    exact (hlim.comp hφ_mono.tendsto_atTop).congr fun n => (hτ_eq (φ n)).symm
  have hne : (Set.range jFun).Nonempty := ⟨jFun UpperHalfPlane.I, UpperHalfPlane.I, rfl⟩
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne)

private def scalePeriodPair (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : c * ∑ i, g i • ![L.ω₁, L.ω₂] i = 0 := by
      rw [Finset.mul_sum]
      convert hg using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp [Complex.real_smul] <;> ring
    have := (mul_eq_zero.mp hsum).resolve_left hc
    exact Fintype.linearIndependent_iff.mp L.indep g this

private lemma scalePeriodPair_G (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    (scalePeriodPair L c hc).G k = c⁻¹ ^ k * L.G k := by
  let e : L.lattice ≃ (scalePeriodPair L c hc).lattice :=
    { toFun := fun l => ⟨c * l.1, by
        obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp l.2
        exact PeriodPair.mem_lattice.mpr ⟨m, n, by simp [scalePeriodPair]; linear_combination c * h⟩⟩
      invFun := fun l => ⟨c⁻¹ * l.1, by
        obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp l.2
        refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
        simp only [scalePeriodPair] at h
        have := congrArg (c⁻¹ * ·) h
        field_simp [hc] at this ⊢; linear_combination this⟩
      left_inv := fun l => Subtype.ext (by field_simp [hc])
      right_inv := fun l => Subtype.ext (by field_simp [hc]) }
  rw [PeriodPair.G, PeriodPair.G,
    ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [e, Equiv.coe_fn_mk, zero_sub, mul_pow, inv_pow, mul_inv]

private lemma exists_periodPair_g₂_g₃ (g₂ g₃ : ℂ) (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃ := by
  by_cases hg2 : g₂ = 0
  · subst hg2
    have hg3 : g₃ ≠ 0 := fun h => hΔ (by simp [h])
    obtain ⟨τ, hτ⟩ := jFun_surjective 0
    have hE4 : E₄ τ = 0 := by
      rw [jFun, div_eq_zero_iff] at hτ
      exact eq_zero_of_pow_eq_zero (hτ.resolve_right (discriminant_ne_zero τ))
    have hLg2 : (tauPeriodPair τ).g₂ = 0 := by rw [tauPeriodPair_g₂, hE4, mul_zero]
    have hLg3 : (tauPeriodPair τ).g₃ ≠ 0 := fun h =>
      (half_periods_distinct (tauPeriodPair τ)).2.2.2.2.2.2.2 (by simp [hLg2, h])
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((tauPeriodPair τ).g₃ / g₃) (by norm_num : 0 < 6)
    have hc_ne : c ≠ 0 := fun h => by
      rw [h, zero_pow (by norm_num)] at hc
      exact (div_ne_zero hLg3 hg3) hc.symm
    refine ⟨scalePeriodPair (tauPeriodPair τ) c hc_ne, ?_, ?_⟩
    · rw [PeriodPair.g₂, scalePeriodPair_G, show 60 * (c⁻¹ ^ 4 * (tauPeriodPair τ).G 4) =
        c⁻¹ ^ 4 * (tauPeriodPair τ).g₂ by simp [PeriodPair.g₂]; ring, hLg2, mul_zero]
    · rw [PeriodPair.g₃, scalePeriodPair_G,
        show 140 * (c⁻¹ ^ 6 * (tauPeriodPair τ).G 6) = c⁻¹ ^ 6 * (tauPeriodPair τ).g₃ by
          simp [PeriodPair.g₃]; ring, inv_pow, hc]
      field_simp [hLg3, hg3]
  · by_cases hg3 : g₃ = 0
    · subst hg3
      obtain ⟨τ, hτ⟩ := jFun_surjective 1728
      rw [jFun_eq_g] at hτ
      have hdisc := (half_periods_distinct (tauPeriodPair τ)).2.2.2.2.2.2.2
      have hLg3 : (tauPeriodPair τ).g₃ = 0 := by
        have h1 := (div_eq_iff hdisc).mp hτ
        have h2 : (tauPeriodPair τ).g₃ ^ 2 = 0 := by linear_combination h1 / (1728 * 27)
        exact eq_zero_of_pow_eq_zero h2
      have hLg2 : (tauPeriodPair τ).g₂ ≠ 0 := fun h => hdisc (by simp [h, hLg3])
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((tauPeriodPair τ).g₂ / g₂) (by norm_num : 0 < 4)
      have hc_ne : c ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num)] at hc
        exact (div_ne_zero hLg2 hg2) hc.symm
      refine ⟨scalePeriodPair (tauPeriodPair τ) c hc_ne, ?_, ?_⟩
      · rw [PeriodPair.g₂, scalePeriodPair_G,
          show 60 * (c⁻¹ ^ 4 * (tauPeriodPair τ).G 4) = c⁻¹ ^ 4 * (tauPeriodPair τ).g₂ by
            simp [PeriodPair.g₂]; ring, inv_pow, hc]
        field_simp [hLg2, hg2]
      · rw [PeriodPair.g₃, scalePeriodPair_G,
          show 140 * (c⁻¹ ^ 6 * (tauPeriodPair τ).G 6) = c⁻¹ ^ 6 * (tauPeriodPair τ).g₃ by
            simp [PeriodPair.g₃]; ring, hLg3, mul_zero]
    · obtain ⟨τ, hτ⟩ := jFun_surjective (1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2))
      rw [jFun_eq_g] at hτ
      have hdisc := (half_periods_distinct (tauPeriodPair τ)).2.2.2.2.2.2.2
      have hratio : (tauPeriodPair τ).g₂ ^ 3 * g₃ ^ 2 = g₂ ^ 3 * (tauPeriodPair τ).g₃ ^ 2 := by
        field_simp [hdisc, hΔ] at hτ
        linear_combination -hτ / 27
      have hLg2 : (tauPeriodPair τ).g₂ ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num), zero_mul] at hratio
        exact mul_ne_zero (pow_ne_zero 3 hg2) (pow_ne_zero 2 (fun h3 => hdisc (by simp [h, h3]))) hratio.symm
      have hLg3 : (tauPeriodPair τ).g₃ ≠ 0 := fun h => by
        rw [h, zero_pow two_ne_zero, mul_zero] at hratio
        exact mul_ne_zero (pow_ne_zero 3 hLg2) (pow_ne_zero 2 hg3) hratio
      set a := (tauPeriodPair τ).g₂ / g₂
      set b := (tauPeriodPair τ).g₃ / g₃
      have ha_ne : a ≠ 0 := div_ne_zero hLg2 hg2
      have hb_ne : b ≠ 0 := div_ne_zero hLg3 hg3
      have hab : a ^ 3 = b ^ 2 := by
        simp only [a, b]; field_simp [hg2, hg3]; exact hratio
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) two_pos
      have hc_ne : c ≠ 0 := fun h => by
        rw [h, zero_pow two_ne_zero] at hc
        exact (div_ne_zero hb_ne ha_ne) hc.symm
      have hc4 : c ^ 4 = a := by
        calc c ^ 4 = (c ^ 2) ^ 2 := by ring
          _ = (b / a) ^ 2 := by rw [hc]
          _ = b ^ 2 / a ^ 2 := by ring
          _ = a ^ 3 / a ^ 2 := by rw [hab]
          _ = a := by field_simp [ha_ne]
      have hc6 : c ^ 6 = b := by
        calc c ^ 6 = c ^ 4 * c ^ 2 := by ring
          _ = a * (b / a) := by rw [hc4, hc]
          _ = b := by field_simp [ha_ne]
      refine ⟨scalePeriodPair (tauPeriodPair τ) c hc_ne, ?_, ?_⟩
      · rw [PeriodPair.g₂, scalePeriodPair_G,
          show 60 * (c⁻¹ ^ 4 * (tauPeriodPair τ).G 4) = c⁻¹ ^ 4 * (tauPeriodPair τ).g₂ by
            simp [PeriodPair.g₂]; ring, inv_pow, hc4]
        simp only [a]; field_simp [hLg2, hg2]
      · rw [PeriodPair.g₃, scalePeriodPair_G,
          show 140 * (c⁻¹ ^ 6 * (tauPeriodPair τ).G 6) = c⁻¹ ^ 6 * (tauPeriodPair τ).g₃ by
            simp [PeriodPair.g₃]; ring, inv_pow, hc6]
        simp only [b]; field_simp [hLg3, hg3]

/-! ### Module 4: Complex `p`-torsion cardinality `= p²` -/

private lemma card_torsionBy_quotient_lattice (L : PeriodPair) (p : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy (ℂ ⧸ L.lattice.toAddSubgroup) (p : ℤ)) = p ^ 2 := by
  have hp_pos : (0 : ℕ) < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  let f : Fin p × Fin p → AddSubgroup.torsionBy (ℂ ⧸ L.lattice.toAddSubgroup) (p : ℤ) :=
    fun ⟨a, b⟩ => ⟨QuotientAddGroup.mk (((a.1 : ℂ) / p) * L.ω₁ + ((b.1 : ℂ) / p) * L.ω₂), by
      simp only [AddSubgroup.torsionBy, AddSubgroup.mem_mk, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply]
      change (p : ℤ) • (QuotientAddGroup.mk _ : ℂ ⧸ L.lattice.toAddSubgroup) = 0
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      refine PeriodPair.mem_lattice.mpr ⟨a.1, b.1, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_natCast]
      field_simp [hp_ne]⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have hsub := congrArg Subtype.val heq
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at hsub
      rw [QuotientAddGroup.eq_iff_sub_mem] at hsub
      let α : ℚ := ((a₁.1 : ℚ) - a₂.1) / p
      let β : ℚ := ((b₁.1 : ℚ) - b₂.1) / p
      have hm : (α : ℂ) * L.ω₁ + (β : ℂ) * L.ω₂ ∈ L.lattice := by
        change _ ∈ L.lattice.toAddSubgroup
        convert hsub using 1
        simp only [α, β]; push_cast; ring
      have ⟨hd1, hd2⟩ := PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp hm
      have hdvd1 : (p : ℤ) ∣ (a₁.1 : ℤ) - a₂.1 := by
        have hα : α = (α.num : ℚ) := by
          calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
            _ = (α.num : ℚ) := by rw [hd1, Nat.cast_one, div_one]
        have heq_q : ((a₁.1 : ℚ) - a₂.1) = (α.num : ℚ) * p :=
          (div_eq_iff (by exact_mod_cast NeZero.ne p : (p : ℚ) ≠ 0)).mp hα
        have heq_z : (a₁.1 : ℤ) - a₂.1 = α.num * (p : ℤ) := by exact_mod_cast heq_q
        exact ⟨α.num, by linarith⟩
      have hdvd2 : (p : ℤ) ∣ (b₁.1 : ℤ) - b₂.1 := by
        have hβ : β = (β.num : ℚ) := by
          calc β = (β.num : ℚ) / (β.den : ℚ) := (Rat.num_div_den β).symm
            _ = (β.num : ℚ) := by rw [hd2, Nat.cast_one, div_one]
        have heq_q : ((b₁.1 : ℚ) - b₂.1) = (β.num : ℚ) * p :=
          (div_eq_iff (by exact_mod_cast NeZero.ne p : (p : ℚ) ≠ 0)).mp hβ
        have heq_z : (b₁.1 : ℤ) - b₂.1 = β.num * (p : ℤ) := by exact_mod_cast heq_q
        exact ⟨β.num, by linarith⟩
      have ha : a₁.1 = a₂.1 := by
        obtain ⟨k, hk⟩ := hdvd1
        have := a₁.isLt; have := a₂.isLt
        have : - (p : ℤ) < (a₁.1 : ℤ) - a₂.1 ∧ (a₁.1 : ℤ) - a₂.1 < p := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      have hb : b₁.1 = b₂.1 := by
        obtain ⟨k, hk⟩ := hdvd2
        have := b₁.isLt; have := b₂.isLt
        have : - (p : ℤ) < (b₁.1 : ℤ) - b₂.1 ∧ (b₁.1 : ℤ) - b₂.1 < p := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · rintro ⟨q, hq⟩
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      simp only [AddSubgroup.torsionBy, AddSubgroup.mem_mk, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply] at hq
      change (p : ℤ) • (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = 0 at hq
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hq
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hq
      simp only [zsmul_eq_mul, Int.cast_natCast] at hmn
      refine ⟨⟨⟨(m % p).toNat, by
          have : 0 ≤ m % p := Int.emod_nonneg m (by omega)
          have : m % p < p := Int.emod_lt_of_pos m (by omega)
          omega⟩,
        ⟨(n % p).toNat, by
          have : 0 ≤ n % p := Int.emod_nonneg n (by omega)
          have : n % p < p := Int.emod_lt_of_pos n (by omega)
          omega⟩⟩, ?_⟩
      apply Subtype.ext
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk z
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have hz : z = (m / p : ℂ) * L.ω₁ + (n / p : ℂ) * L.ω₂ := by
        have := congrArg ((p : ℂ)⁻¹ * ·) hmn
        field_simp [hp_ne] at this ⊢; linear_combination -this
      have hm_eq : ((m % p).toNat : ℤ) = m % p := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
      have hn_eq : ((n % p).toNat : ℤ) = n % p := Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
      refine PeriodPair.mem_lattice.mpr ⟨-(m / p), -(n / p), ?_⟩
      rw [hz]
      have hdm : ((m % p).toNat : ℂ) - m = -((m / p : ℤ) : ℂ) * p := by
        have : (m % p) + p * (m / p) = m := Int.emod_add_mul_ediv m p
        have h' : (m % p).toNat + p * (m / p) = m := by rw [hm_eq]; exact this
        have h'' : ((m % p).toNat : ℂ) + (p : ℂ) * ((m / p : ℤ) : ℂ) = (m : ℂ) := by exact_mod_cast h'
        linear_combination h''
      have hdn : ((n % p).toNat : ℂ) - n = -((n / p : ℤ) : ℂ) * p := by
        have : (n % p) + p * (n / p) = n := Int.emod_add_mul_ediv n p
        have h' : (n % p).toNat + p * (n / p) = n := by rw [hn_eq]; exact this
        have h'' : ((n % p).toNat : ℂ) + (p : ℂ) * ((n / p : ℤ) : ℂ) = (n : ℂ) := by exact_mod_cast h'
        linear_combination h''
      field_simp [hp_ne]
      push_cast
      linear_combination -(hdm * L.ω₁ + hdn * L.ω₂)
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, sq]

private lemma variableChange_equation_iff {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    let x' := (x - C.r) / (C.u : F) ^ 2
    let y' := (y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3
    (C • W).toAffine.Equation x' y' ↔ W.toAffine.Equation x y := by
  dsimp only
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆]
  have hrel : ((y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3) ^ 2 +
      ((C.u⁻¹ : Fˣ) * (W.a₁ + 2 * C.s)) * ((x - C.r) / (C.u : F) ^ 2) *
        ((y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3) +
      ((C.u⁻¹ : Fˣ) ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) *
        ((y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3) -
      (((x - C.r) / (C.u : F) ^ 2) ^ 3 +
        ((C.u⁻¹ : Fˣ) ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) *
          ((x - C.r) / (C.u : F) ^ 2) ^ 2 +
        ((C.u⁻¹ : Fˣ) ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t)) * ((x - C.r) / (C.u : F) ^ 2) +
        (C.u⁻¹ : Fˣ) ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁)) =
      (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) / (C.u : F) ^ 6 := by
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  rw [← sub_eq_zero, ← sub_eq_zero (a := y ^ 2 + W.a₁ * x * y + W.a₃ * y), hrel,
    div_eq_zero_iff]
  simp [pow_ne_zero 6 hu]

private def variableChangeAddEquiv {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  haveI : (C • W).IsElliptic := inferInstance
  let tx (x : F) : F := (x - C.r) / (C.u : F) ^ 2
  let ty (x y : F) : F := (y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3
  let hns : ∀ x y, W.toAffine.Nonsingular x y → (C • W).toAffine.Nonsingular (tx x) (ty x y) :=
    fun x y h => (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
      ((variableChange_equation_iff C W x y).mpr h.1)
  let f : W.toAffine.Point → (C • W).toAffine.Point := fun P => match P with
    | 0 => 0
    | .some x y h => .some (tx x) (ty x y) (hns x y h)
  let hneg_y : ∀ x y, (C • W).toAffine.negY (tx x) (ty x y) = ty x (W.toAffine.negY x y) := by
    intro x y
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₃, tx, ty, Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  let htx_inj : ∀ x₁ x₂, tx x₁ = tx x₂ ↔ x₁ = x₂ := by
    intro x₁ x₂
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [tx, div_left_inj' (pow_ne_zero 2 hu), sub_left_inj]
  let hty_inj : ∀ x y₁ y₂, ty x y₁ = ty x y₂ ↔ y₁ = y₂ := by
    intro x y₁ y₂
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [ty, div_left_inj' (pow_ne_zero 3 hu), sub_left_inj]
  have hf_add : ∀ P Q, f (P + Q) = f P + f Q := by
    intro P Q
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => change f Q = 0 + f Q; rw [zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => change f (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) = f (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0; rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl rfl]
          simp only [f]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (hneg_y x₁ y₂).symm]
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hxy' : ¬ (tx x₁ = tx x₂ ∧ ty x₁ y₁ = (C • W).toAffine.negY (tx x₂) (ty x₂ y₂)) := by
            rintro ⟨hx, hy⟩
            have hx' := (htx_inj x₁ x₂).mp hx; subst hx'
            rw [hneg_y] at hy
            exact hxy ⟨rfl, (hty_inj x₁ y₁ _).mp hy⟩
          simp only [f]
          rw [WeierstrassCurve.Affine.Point.add_some hxy']
          have hslope : (C • W).toAffine.slope (tx x₁) (tx x₂) (ty x₁ y₁) (ty x₂ y₂) =
              (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) / (C.u : F) := by
            by_cases hx : x₁ = x₂
            · subst hx
              have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
              have hy2 : y₁ = y₂ := by
                have h1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
                have h2 := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
                have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
                  simp only [WeierstrassCurve.Affine.negY]; linear_combination h1 - h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
              subst hy2
              have hy' : ty x₁ y₁ ≠ (C • W).toAffine.negY (tx x₁) (ty x₁ y₁) :=
                fun h => hxy' ⟨rfl, h⟩
              have hden_lhs : ty x₁ y₁ - (C • W).toAffine.negY (tx x₁) (ty x₁ y₁) =
                  (y₁ - W.toAffine.negY x₁ y₁) / (C.u : F) ^ 3 := by
                simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
                  WeierstrassCurve.variableChange_a₃, tx, ty, Units.val_inv_eq_inv_val]
                field_simp [hu]; ring
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
                WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', hden_lhs]
              simp only [WeierstrassCurve.variableChange_a₁,
                WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
                WeierstrassCurve.variableChange_a₄, tx, ty, Units.val_inv_eq_inv_val]
              have hne_d : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
              field_simp [hu, hne_d]
              simp only [WeierstrassCurve.Affine.negY]
              ring
            · have hx' : tx x₁ ≠ tx x₂ := mt (htx_inj x₁ x₂).mp hx
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
                WeierstrassCurve.Affine.slope_of_X_ne hx']
              simp only [tx, ty]
              field_simp [hu, sub_ne_zero.mpr hx]; ring
          set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
          congr 1
          · rw [hslope]; simp only [WeierstrassCurve.Affine.addX,
              WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
              tx, Units.val_inv_eq_inv_val]
            field_simp [hu]; ring
          · rw [hslope]; simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
              WeierstrassCurve.variableChange_a₃, tx, ty, Units.val_inv_eq_inv_val]
            field_simp [hu]; ring
  let g : (C • W).toAffine.Point → W.toAffine.Point := fun P => match P with
    | 0 => 0
    | .some x' y' h' =>
      let x := (C.u : F) ^ 2 * x' + C.r
      let y := (C.u : F) ^ 3 * y' + C.s * (C.u : F) ^ 2 * x' + C.t
      .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular).mp
        ((variableChange_equation_iff C W x y).mp (by
          have htx : tx x = x' := by simp [tx, x]
          have hty : ty x y = y' := by simp [ty, x, y]; field_simp [C.u.ne_zero]; ring
          rw [show (x - C.r) / (C.u : F) ^ 2 = tx x from rfl, show (y - C.s * (x - C.r) - C.t) / (C.u : F) ^ 3 = ty x y from rfl, htx, hty]; exact h'.1)))
  { toFun := f
    invFun := g
    left_inv := fun P => by
      cases P with
      | zero => rfl
      | some x y h =>
        simp only [f, g]
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        congr 1
        · simp [tx]; field_simp [hu]; ring
        · simp [tx, ty]; field_simp [hu]; ring
    right_inv := fun P => by
      cases P with
      | zero => rfl
      | some x' y' h' =>
        simp only [f, g]
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        congr 1
        · simp [tx]
        · simp [tx, ty]; field_simp [hu]; ring
    map_add' := hf_add }

private lemma card_torsionBy_complex (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy (E.baseChange ℂ).toAffine.Point (p : ℤ)) = p ^ 2 := by
  let W : WeierstrassCurve ℂ := E.baseChange ℂ
  haveI : W.IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr (by change IsUnit (E.map (algebraMap ℚ ℂ)).Δ; rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map (algebraMap ℚ ℂ))
  obtain ⟨C, hshort⟩ := WeierstrassCurve.exists_variableChange_isShortNF W
  haveI : (C • W).IsShortNF := hshort
  haveI : (C • W).IsElliptic := inferInstance
  let g₂ := -4 * (C • W).a₄
  let g₃ := -4 * (C • W).a₆
  have heqW : C • W = shortCurve g₂ g₃ := by
    ext
    · exact hshort.a₁
    · exact hshort.a₂
    · exact hshort.a₃
    · simp [shortCurve, g₂]
    · simp [shortCurve, g₃]
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
    rw [← shortCurve_Δ, ← heqW]
    exact (C • W).isUnit_Δ.ne_zero
  obtain ⟨L, hLg2, hLg3⟩ := exists_periodPair_g₂_g₃ g₂ g₃ hΔ
  have hCW : C • W = shortCurve L.g₂ L.g₃ := by rw [heqW, hLg2, hLg3]
  have heq1 : W.toAffine.Point ≃+ (shortCurve L.g₂ L.g₃).toAffine.Point :=
    (variableChangeAddEquiv C W).trans (by rw [hCW])
  have heq2 : (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ W.toAffine.Point :=
    (uniformizationAddEquiv L).trans heq1.symm
  have htors : AddSubgroup.torsionBy (ℂ ⧸ L.lattice.toAddSubgroup) (p : ℤ) ≃
      AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) :=
    { toFun := fun x => ⟨heq2 x.1, by
        change (p : ℤ) • heq2 x.1 = 0
        rw [← map_zsmul, show (p : ℤ) • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun y => ⟨heq2.symm y.1, by
        change (p : ℤ) • heq2.symm y.1 = 0
        rw [← map_zsmul, show (p : ℤ) • y.1 = 0 from y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (heq2.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (heq2.apply_symm_apply y.1) }
  rw [← Nat.card_congr htors]
  exact card_torsionBy_quotient_lattice L p

/-! ### Module 5: Transcendental-shift descent from `ℂ` to `AlgebraicClosure ℚ` -/

private lemma transcendental_add_nat {x : ℂ} (hx : Transcendental ℚ x) (n : ℕ) :
    Transcendental ℚ (x + (n : ℂ)) := by
  intro ⟨f, hf_ne, hfeval⟩
  apply hx
  refine ⟨f.comp (Polynomial.X + Polynomial.C (n : ℚ)), ?_, ?_⟩
  · intro heq
    have : (f.comp (Polynomial.X + Polynomial.C (n : ℚ))).comp (Polynomial.X - Polynomial.C (n : ℚ)) = f := by
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.sub_comp]
    rw [heq, Polynomial.zero_comp] at this
    exact hf_ne this.symm
  · simpa [Polynomial.aeval_comp] using hfeval

private lemma card_torsionBy_algClosure (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) = p ^ 2 := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)
  let mapPt := WeierstrassCurve.Affine.Point.map (W' := E) ι
  have hcardC : Nat.card (AddSubgroup.torsionBy (E.baseChange ℂ).toAffine.Point (p : ℤ)) = p ^ 2 :=
    card_torsionBy_complex E p
  haveI : Finite (AddSubgroup.torsionBy (E.baseChange ℂ).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardC]; exact pow_ne_zero 2 (NeZero.ne p))
  let f : AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) →
      AddSubgroup.torsionBy (E.baseChange ℂ).toAffine.Point (p : ℤ) :=
    fun ⟨P, hP⟩ => ⟨mapPt P, by
      change (p : ℤ) • mapPt P = 0
      rw [← map_zsmul, show (p : ℤ) • P = 0 from hP, map_zero]⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ heq
      exact Subtype.ext (WeierstrassCurve.Affine.Point.map_injective (W' := E) ι (congrArg Subtype.val heq))
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨⟨0, AddSubgroup.zero_mem _⟩, Subtype.ext (map_zero mapPt)⟩
      | some x y hns =>
        -- Step 1: Show x is algebraic over ℚ by transcendental shift
        have hx_alg : IsAlgebraic ℚ x := by
          by_contra hx_tr
          let L₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({x} : Set ℂ)
          let L₂ : IntermediateField L₁ ℂ := IntermediateField.adjoin L₁ ({y} : Set ℂ)
          have hL₁_x : x ∈ L₁ := IntermediateField.subset_adjoin ℚ {x} rfl
          have hL₂_x : x ∈ L₂ := show (algebraMap L₁ ℂ ⟨x, hL₁_x⟩ : ℂ) ∈ L₂ from L₂.algebraMap_mem ⟨x, hL₁_x⟩
          have hL₂_y : y ∈ L₂ := IntermediateField.subset_adjoin L₁ {y} rfl
          -- Polynomial equation satisfied by y over L₁
          let qpoly : Polynomial L₁ :=
            Polynomial.X ^ 2 +
              Polynomial.C (algebraMap ℚ L₁ E.a₁ * ⟨x, hL₁_x⟩ + algebraMap ℚ L₁ E.a₃) * Polynomial.X -
              Polynomial.C (⟨x, hL₁_x⟩ ^ 3 + algebraMap ℚ L₁ E.a₂ * ⟨x, hL₁_x⟩ ^ 2 +
                algebraMap ℚ L₁ E.a₄ * ⟨x, hL₁_x⟩ + algebraMap ℚ L₁ E.a₆)
          have hy_alg_L₁ : IsAlgebraic L₁ y := by
            refine ⟨qpoly, ?_, ?_⟩
            · intro hq
              have := congrArg (fun p : Polynomial L₁ => p.coeff 2) hq
              simp [qpoly, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this
            · have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
              simp only [qpoly, Polynomial.aeval_sub, Polynomial.aeval_add, Polynomial.aeval_mul,
                Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C]
              simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
              change y ^ 2 + (algebraMap ℚ ℂ E.a₁ * x + algebraMap ℚ ℂ E.a₃) * y -
                (x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆) = 0
              linear_combination heq
          haveI : Algebra.IsAlgebraic L₁ L₂ :=
            IntermediateField.isAlgebraic_adjoin_simple hy_alg_L₁.isIntegral
          -- Lift point P to E(L₂)
          let x₂ : L₂ := ⟨x, hL₂_x⟩
          let y₂ : L₂ := ⟨y, hL₂_y⟩
          haveI : (E.baseChange L₂).IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr (by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map (algebraMap ℚ L₂))
          have hns₂ : (E.baseChange L₂).toAffine.Nonsingular x₂ y₂ := by
            refine (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ?_
            rw [WeierstrassCurve.Affine.equation_iff]
            apply L₂.val.injective
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
            simpa [WeierstrassCurve.Affine.equation_iff, x₂, y₂] using heq
          let P₂ : (E.baseChange L₂).toAffine.Point := .some x₂ y₂ hns₂
          have hP₂_tors : (p : ℤ) • P₂ = 0 := by
            let emb : L₂ →ₐ[ℚ] ℂ :=
              { toRingHom := L₂.val.toRingHom
                commutes' := fun q => by rfl }
            apply WeierstrassCurve.Affine.Point.map_injective (W' := E) (f := emb)
            rw [map_zsmul, map_zero]
            have : WeierstrassCurve.Affine.Point.map (W' := E) emb P₂ =
                WeierstrassCurve.Affine.Point.some x y hns := by
              change WeierstrassCurve.Affine.Point.map (W' := E) emb (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) = _
              rw [WeierstrassCurve.Affine.Point.map_some]; rfl
            rw [this]; exact hP
          -- For each n : ℕ, build σ_n : L₂ →ₐ[ℚ] ℂ sending x₂ ↦ x + n
          have hex_pt : ∀ n : ℕ, ∃ Q : AddSubgroup.torsionBy (E.baseChange ℂ).toAffine.Point (p : ℤ),
              ∃ yn hQ, Q.1 = WeierstrassCurve.Affine.Point.some (x + (n : ℂ)) yn hQ := by
            intro n
            have hxn_tr : Transcendental ℚ (x + (n : ℂ)) := transcendental_add_nat hx_tr n
            -- Isomorphism RatFunc ℚ ≃ₐ[ℚ] L₁ mapping X ↦ x, and hom RatFunc ℚ →ₐ[ℚ] ℂ mapping X ↦ x + n
            have hinj_x : Function.Injective (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] ℂ) := by
              rw [injective_iff_map_eq_zero]
              intro g hg
              by_contra hne
              exact hx_tr ⟨g, hne, hg⟩
            have hinj_xn : Function.Injective (Polynomial.aeval (x + (n : ℂ)) : Polynomial ℚ →ₐ[ℚ] ℂ) := by
              rw [injective_iff_map_eq_zero]
              intro g hg
              by_contra hne
              exact hxn_tr ⟨g, hne, hg⟩
            have hφx : nonZeroDivisors (Polynomial ℚ) ≤ (nonZeroDivisors ℂ).comap (Polynomial.aeval x).toRingHom :=
              fun g hg => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => mem_nonZeroDivisors_iff_ne_zero.mp hg (hinj_x (by simpa [map_zero] using h)))
            let e₁ : RatFunc ℚ →ₐ[ℚ] ℂ :=
              (RatFunc.liftRingHom (Polynomial.aeval x).toRingHom hφx).toRatAlgHom
            let e₂ : RatFunc ℚ →ₐ[ℚ] ℂ :=
              (RatFunc.liftRingHom (Polynomial.aeval (x + (n : ℂ))).toRingHom (fun g hg =>
                mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => mem_nonZeroDivisors_iff_ne_zero.mp hg (hinj_xn (by simpa [map_zero] using h))))).toRatAlgHom
            have he₁_X : e₁ RatFunc.X = x := by
              change RatFunc.liftRingHom (Polynomial.aeval x).toRingHom _ RatFunc.X = x
              rw [show (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X by simp]
              exact (RatFunc.liftRingHom_algebraMap (Polynomial.aeval x).toRingHom _ Polynomial.X).trans (by simp)
            have he₂_X : e₂ RatFunc.X = x + (n : ℂ) := by
              change RatFunc.liftRingHom (Polynomial.aeval (x + (n : ℂ))).toRingHom _ RatFunc.X = x + (n : ℂ)
              rw [show (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X by simp]
              exact (RatFunc.liftRingHom_algebraMap (Polynomial.aeval (x + (n : ℂ))).toRingHom _ Polynomial.X).trans (by simp)
            have hrange : e₁.range = L₁.toSubalgebra := by
              apply le_antisymm
              · rintro _ ⟨r, rfl⟩
                induction r using RatFunc.induction_on with
                | _ a b hb =>
                  change RatFunc.liftRingHom (Polynomial.aeval x).toRingHom _
                    (algebraMap (Polynomial ℚ) (RatFunc ℚ) a / algebraMap (Polynomial ℚ) (RatFunc ℚ) b) ∈ L₁
                  rw [map_div₀]
                  have ha_eq : RatFunc.liftRingHom (Polynomial.aeval x).toRingHom hφx
                      (algebraMap (Polynomial ℚ) (RatFunc ℚ) a) = Polynomial.aeval x a :=
                    RatFunc.liftRingHom_algebraMap (Polynomial.aeval x).toRingHom hφx a
                  have hb_eq : RatFunc.liftRingHom (Polynomial.aeval x).toRingHom hφx
                      (algebraMap (Polynomial ℚ) (RatFunc ℚ) b) = Polynomial.aeval x b :=
                    RatFunc.liftRingHom_algebraMap (Polynomial.aeval x).toRingHom hφx b
                  rw [ha_eq, hb_eq]
                  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]
                  exact L₁.div_mem
                    (L₁.sum_mem fun i _ => L₁.mul_mem (L₁.algebraMap_mem _) (L₁.pow_mem hL₁_x i))
                    (L₁.sum_mem fun i _ => L₁.mul_mem (L₁.algebraMap_mem _) (L₁.pow_mem hL₁_x i))
              · have hsub : L₁ ≤ e₁.fieldRange := by
                  rw [IntermediateField.adjoin_le_iff]
                  rintro _ rfl
                  exact ⟨RatFunc.X, he₁_X⟩
                intro z hz
                exact hsub hz
            let eL₁ : L₁ ≃ₐ[ℚ] RatFunc ℚ :=
              ((AlgEquiv.ofInjective e₁ e₁.toRingHom.injective).trans
                (Subalgebra.equivOfEq e₁.range L₁.toSubalgebra hrange)).symm
            let τ₁ : L₁ →ₐ[ℚ] ℂ := e₂.comp eL₁.toAlgHom
            have hτ₁_x : τ₁ ⟨x, hL₁_x⟩ = x + (n : ℂ) := by
              have hx_eq : eL₁ ⟨x, hL₁_x⟩ = RatFunc.X := by
                apply eL₁.symm.injective
                rw [eL₁.symm_apply_apply]
                apply Subtype.ext
                exact he₁_X.symm
              change e₂ (eL₁ ⟨x, hL₁_x⟩) = x + (n : ℂ)
              rw [hx_eq, he₂_X]
            -- Extend τ₁ to σ_n : L₂ →ₐ[ℚ] ℂ using IsAlgClosed.lift
            letI : Algebra L₁ ℂ := τ₁.toRingHom.toAlgebra
            haveI : Module.IsTorsionFree L₁ L₂ := ⟨fun r hr => fun a b hab => by
              have hr' : (algebraMap L₁ L₂ r : L₂) ≠ 0 := by
                intro h0; exact hr.ne_zero ((algebraMap L₁ L₂).injective (by simpa using h0))
              exact mul_left_cancel₀ hr' (by simpa [Algebra.smul_def] using hab)⟩
            let σ_L₁ : L₂ →ₐ[L₁] ℂ := IsAlgClosed.lift (R := L₁) (S := L₂) (M := ℂ)
            let σ : L₂ →ₐ[ℚ] ℂ :=
              { toRingHom := σ_L₁.toRingHom
                commutes' := fun q => by
                  have h := σ_L₁.commutes (algebraMap ℚ L₁ q)
                  simpa [RingHom.algebraMap_toAlgebra, τ₁.commutes] using h }
            have hσ_x : σ x₂ = x + (n : ℂ) := by
              have : x₂ = algebraMap L₁ L₂ ⟨x, hL₁_x⟩ := rfl
              rw [this]
              change σ_L₁ (algebraMap L₁ L₂ ⟨x, hL₁_x⟩) = _
              rw [σ_L₁.commutes]
              exact hτ₁_x
            let Qpt := WeierstrassCurve.Affine.Point.map (W' := E) σ P₂
            have hQtors : (p : ℤ) • Qpt = 0 := by
              rw [← map_zsmul, hP₂_tors, map_zero]
            have hQns : (E.baseChange ℂ).toAffine.Nonsingular (x + (n : ℂ)) (σ y₂) := by
              rw [← hσ_x]
              exact (E.toAffine.baseChange_nonsingular σ.injective ..).mpr hns₂
            refine ⟨⟨Qpt, hQtors⟩, σ y₂, hQns, ?_⟩
            simpa [Qpt, P₂, hσ_x] using WeierstrassCurve.Affine.Point.map_some σ hns₂
          choose Q yn hQ hQeq using hex_pt
          have hQ_inj : Function.Injective Q := by
            intro m n hmn
            have h := congrArg Subtype.val hmn
            rw [hQeq m, hQeq n] at h
            simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
            have : (m : ℂ) = (n : ℂ) := add_left_cancel h.1
            exact_mod_cast this
          exact (Infinite.of_injective Q hQ_inj).not_finite inferInstance
        -- Step 2: y is also algebraic over ℚ
        have hy_alg : IsAlgebraic ℚ y := by
          have h1 : IsAlgebraic ℚ (algebraMap ℚ ℂ E.a₁ * x + algebraMap ℚ ℂ E.a₃) :=
            ((isAlgebraic_algebraMap _).mul hx_alg).add (isAlgebraic_algebraMap _)
          have h2 : IsAlgebraic ℚ (x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 +
              algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆) :=
            (((hx_alg.pow 3).add ((isAlgebraic_algebraMap _).mul (hx_alg.pow 2))).add
              ((isAlgebraic_algebraMap _).mul hx_alg)).add (isAlgebraic_algebraMap _)
          let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {x}
          have hxK : x ∈ K := IntermediateField.subset_adjoin ℚ {x} rfl
          haveI : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin_simple hx_alg.isIntegral
          let q : Polynomial K :=
            Polynomial.X ^ 2 +
              Polynomial.C (algebraMap ℚ K E.a₁ * ⟨x, hxK⟩ + algebraMap ℚ K E.a₃) * Polynomial.X -
              Polynomial.C (⟨x, hxK⟩ ^ 3 + algebraMap ℚ K E.a₂ * ⟨x, hxK⟩ ^ 2 +
                algebraMap ℚ K E.a₄ * ⟨x, hxK⟩ + algebraMap ℚ K E.a₆)
          have hyK : IsAlgebraic K y := by
            refine ⟨q, ?_, ?_⟩
            · intro hq
              have := congrArg (fun r : Polynomial K => r.coeff 2) hq
              simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this
            · have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
              simp only [q, Polynomial.aeval_sub, Polynomial.aeval_add, Polynomial.aeval_mul,
                Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C]
              simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
              change y ^ 2 + (algebraMap ℚ ℂ E.a₁ * x + algebraMap ℚ ℂ E.a₃) * y -
                (x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆) = 0
              linear_combination heq
          exact (isIntegral_trans (R := ℚ) (A := K) y hyK.isIntegral).isAlgebraic
        -- Step 3: Lift algebraic x, y ∈ ℂ to x₀, y₀ ∈ AlgebraicClosure ℚ via ι
        have hlift : ∀ z : ℂ, IsAlgebraic ℚ z → ∃ w : AlgebraicClosure ℚ, ι w = z := by
          intro z hz
          have hm := minpoly.ne_zero hz.isIntegral
          have hsp : ((minpoly ℚ z).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
            IsAlgClosed.splits _
          have hmap : ((minpoly ℚ z).map (algebraMap ℚ (AlgebraicClosure ℚ))).map ι.toRingHom =
              (minpoly ℚ z).map (algebraMap ℚ ℂ) := by
            rw [Polynomial.map_map, show ι.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
              algebraMap ℚ ℂ from ι.comp_algebraMap]
          have hroots : z ∈ ((minpoly ℚ z).map (algebraMap ℚ ℂ)).roots :=
            (Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mpr
              (by rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval ℚ z)
          rw [← hmap, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree ι.injective
            (Polynomial.Splits.natDegree_eq_card_roots hsp).symm] at hroots
          obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp hroots
          exact ⟨w, hw⟩
        obtain ⟨x₀, hx₀⟩ := hlift x hx_alg
        obtain ⟨y₀, hy₀⟩ := hlift y hy_alg
        haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr (by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map (algebraMap ℚ (AlgebraicClosure ℚ)))
        have hns₀ : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x₀ y₀ := by
          refine (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ?_
          rw [WeierstrassCurve.Affine.equation_iff]
          apply ι.injective
          have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
          simpa [WeierstrassCurve.Affine.equation_iff, hx₀, hy₀] using heq
        let P₀ : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point := .some x₀ y₀ hns₀
        have hmapP₀ : mapPt P₀ = .some x y hns := by
          change WeierstrassCurve.Affine.Point.map (W' := E) ι (WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀) = _
          rw [WeierstrassCurve.Affine.Point.map_some]; simp only [hx₀, hy₀]
        have hP₀_tors : (p : ℤ) • P₀ = 0 := by
          apply WeierstrassCurve.Affine.Point.map_injective (W' := E) ι
          rw [map_zsmul, map_zero, hmapP₀]; exact hP
        exact ⟨⟨P₀, hP₀_tors⟩, Subtype.ext hmapP₀⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij)]
  exact hcardC

end OMA.EllipticPrimeTorsion

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H4_R1.H1 := by
  intro E _ p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact OMA.EllipticPrimeTorsion.card_torsionBy_algClosure E p

