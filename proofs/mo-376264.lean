import OMAStatements.S_mo_376264
import Mathlib

/-!
# Disproof of `mo-376264`

We refute `mo-376264` in dimension `N = 3` (and in fact the same construction refutes uniform
`C^{1,δ}(B_1^+)` regularity for every `N ≥ 3` and every `α > 0`): given any open parameter range
`(a, b) ⊆ (0, ∞)`, pick `α ∈ (a, b)` with `α > 0` and `α ≠ 1`, and set `ε_m = 1 / (m + 4) → 0`.

1. **1D singular-drift boundary-layer profile.** Define
     `v_{α,ε}(y) = (ε^α / (1 - α)) * ((y + ε)^{1 - α} - ε^{1 - α})`.
   On `{y > -ε}`, `v_{α,ε}` is `C^∞`, vanishes at `y = 0`, has derivative
     `v'_{α,ε}(y) = (ε / (y + ε))^α ∈ (0, 1]`   for `y ≥ 0`
   (so `0 ≤ v_{α,ε}(y) ≤ y` on `[0, ∞)` by the mean value theorem), and satisfies the exact
   homogeneous singular-drift ODE
     `v''_{α,ε}(y) + (α / (y + ε)) v'_{α,ε}(y) = 0`.
2. **Localized smooth solution on `B_2^+`.** Multiply `v_{α,ε_m}(x_3)` by the radial polynomial
   cutoff `ψ(x) = (1 / 200) (4 - |x|²)²`:
     `u^m(x) := ψ(x) v_{α,ε_m}(x_3)`.
   Since `closure(B_2^+) ⊆ {x ∈ ℝ³ : x_3 > -ε_m / 2}`, `u^m` is `C^∞` up to `∂(B_2^+)` and
   satisfies `u^m = 0` on `∂(B_2^+)` (`v_{α,ε_m}(0) = 0` on `{x_3 = 0}` and `ψ = 0` on `{|x| = 2}`).
   Moreover, on `B_2^+`, `|∇u^m(x)| ≤ √((16/50)² + (16/50)² + (20/50)²) < 1`.
3. **Uniformly bounded source `f^m`.** Because the singular drift cancels the `v''_{α,ε_m}` term,
   the commutator right-hand side is
     `f^m(x) = -((5 |x|² - 12) / 50) v_{α,ε_m}(x_3) + (1 / 25) x_3 (4 - |x|²) v'_{α,ε_m}(x_3)`
     `         + α ((1 / 50) x_3 (4 - |x|²) v_{α,ε_m}(x_3)) / (x_3 + ε_m)`.
   Using `0 ≤ v_{α,ε_m}(x_3) ≤ 2` and `x_3 / (x_3 + ε_m) ≤ 1`, we obtain `|f^m(x)| ≤ 4 + α`
   uniformly across `x ∈ B_2^+` and `m ∈ ℕ`.
4. **Blowup of every `C^{1,δ}(B_1^+)` seminorm.** Evaluating along the vertical axis at
   `y_m = (0, 0, ε_m / 2)` and `z_m = (0, 0, 3 ε_m / 2)` in `B_1^+` gives `‖y_m - z_m‖ = ε_m`, while
     `∂_{x_3} u^m(y_m) - ∂_{x_3} u^m(z_m) = (2 / 25) ((2/3)^α - (2/5)^α) + O(ε_m²)`.
   Dividing by `ε_m^δ` sends the `C^{1,δ}(B_1^+)` difference quotient to `+∞` as `m → ∞` for every
   `δ > 0`.
-/

namespace OMA.P_mo_376264

open scoped Topology ContDiff
open Filter

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma exists_good_alpha {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ α : ℝ, a < α ∧ α < b ∧ 0 < α ∧ α ≠ 1 := by
  by_cases hmid : (a + b) / 2 = 1
  · refine ⟨(a + 3 * b) / 4, by linarith, by linarith, by linarith, ?_⟩
    intro h1
    linarith
  · exact ⟨(a + b) / 2, by linarith, by linarith, by linarith, hmid⟩

private noncomputable def epsSeq (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 4)

private lemma epsSeq_pos (m : ℕ) : 0 < epsSeq m := by
  unfold epsSeq
  positivity

private lemma epsSeq_le_quarter (m : ℕ) : epsSeq m ≤ 1 / 4 := by
  unfold epsSeq
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => 1 / (((m + 3 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    h1.comp (tendsto_add_atTop_nat 3)
  refine h2.congr fun m => ?_
  unfold epsSeq
  push_cast
  ring

private lemma tendsto_epsSeq_rpow {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => (epsSeq m) ^ δ) atTop (𝓝 0) := by
  simpa [Real.zero_rpow hδ.ne'] using tendsto_epsSeq.rpow_const (Or.inr hδ.le)

/-! ## Section 1: 1D boundary-layer profile -/

private noncomputable def vProf (α ε y : ℝ) : ℝ :=
  ε ^ α / (1 - α) * ((y + ε) ^ (1 - α) - ε ^ (1 - α))

private noncomputable def vDeriv (α ε y : ℝ) : ℝ :=
  ε ^ α * (y + ε) ^ (-α)

private noncomputable def vDeriv2 (α ε y : ℝ) : ℝ :=
  -α * ε ^ α * (y + ε) ^ (-α - 1)

private lemma vProf_zero (α ε : ℝ) : vProf α ε 0 = 0 := by
  simp [vProf]

private lemma hasDerivAt_vProf {α ε y : ℝ} (hα1 : α ≠ 1) (hy : 0 < y + ε) :
    HasDerivAt (vProf α ε) (vDeriv α ε y) y := by
  unfold vProf vDeriv
  have hshift : HasDerivAt (fun s : ℝ => s + ε) 1 y :=
    (hasDerivAt_id y).add_const ε
  have hrpow := hshift.rpow_const (p := 1 - α) (Or.inl hy.ne')
  have hsub := hrpow.sub_const (ε ^ (1 - α))
  have hmul := hsub.const_mul (ε ^ α / (1 - α))
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  refine hmul.congr_deriv ?_
  have hexp : (1 - α) - 1 = -α := by ring
  rw [hexp]
  field_simp [hne]

private lemma hasDerivAt_vProf_shift {α ε a t : ℝ} (hα1 : α ≠ 1) (hy : 0 < a + t + ε) :
    HasDerivAt (fun s : ℝ => vProf α ε (a + s)) (vDeriv α ε (a + t)) t := by
  unfold vProf vDeriv
  have hshift : HasDerivAt (fun s : ℝ => a + s + ε) 1 t :=
    ((hasDerivAt_id t).const_add a).add_const ε
  have hrpow := hshift.rpow_const (p := 1 - α) (Or.inl hy.ne')
  have hsub := hrpow.sub_const (ε ^ (1 - α))
  have hmul := hsub.const_mul (ε ^ α / (1 - α))
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  refine hmul.congr_deriv ?_
  have hexp : (1 - α) - 1 = -α := by ring
  rw [hexp]
  field_simp [hne]

private lemma hasDerivAt_vDeriv_shift {α ε a t : ℝ} (hy : 0 < a + t + ε) :
    HasDerivAt (fun s : ℝ => vDeriv α ε (a + s)) (vDeriv2 α ε (a + t)) t := by
  unfold vDeriv vDeriv2
  have hshift : HasDerivAt (fun s : ℝ => a + s + ε) 1 t :=
    ((hasDerivAt_id t).const_add a).add_const ε
  have hrpow := hshift.rpow_const (p := -α) (Or.inl hy.ne')
  have hmul := hrpow.const_mul (ε ^ α)
  exact hmul.congr_deriv (by ring)

private lemma vProf_ode {α ε y : ℝ} (hy : 0 < y + ε) :
    vDeriv2 α ε y + α * vDeriv α ε y / (y + ε) = 0 := by
  unfold vDeriv2 vDeriv
  rw [Real.rpow_sub_one hy.ne' (-α)]
  ring

private lemma vDeriv_bounds {α ε y : ℝ} (hα0 : 0 < α) (hε : 0 < ε) (hy : 0 ≤ y) :
    0 ≤ vDeriv α ε y ∧ vDeriv α ε y ≤ 1 := by
  have hyε : 0 < y + ε := by linarith
  refine ⟨by unfold vDeriv; positivity, ?_⟩
  have hrewrite : vDeriv α ε y = (ε / (y + ε)) ^ α := by
    unfold vDeriv
    rw [Real.div_rpow hε.le hyε.le α, div_eq_mul_inv, Real.rpow_neg hyε.le α]
  rw [hrewrite]
  have hle1 : ε / (y + ε) ≤ 1 := (div_le_one hyε).mpr (by linarith)
  exact Real.rpow_le_one (by positivity) hle1 hα0.le

private lemma vProf_bounds {α ε y : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) (hy : 0 ≤ y) :
    0 ≤ vProf α ε y ∧ vProf α ε y ≤ y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [vProf_zero]
  · have hcont : ContinuousOn (vProf α ε) (Set.Icc 0 y) := by
      intro s hs
      have hsε : 0 < s + ε := by linarith [hs.1]
      exact (hasDerivAt_vProf hα1 hsε).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (vProf α ε) (vDeriv α ε) hypos hcont
      (fun s hs => hasDerivAt_vProf hα1 (by linarith [hs.1]))
    rw [vProf_zero, sub_zero, sub_zero] at hslope
    have hcb := vDeriv_bounds hα0 hε hc.1.le
    have hvy : vProf α ε y = vDeriv α ε c * y := by
      field_simp [hypos.ne'] at hslope ⊢
      linarith
    rw [hvy]
    exact ⟨mul_nonneg hcb.1 hypos.le, by nlinarith [hcb.2]⟩

private lemma vDeriv_scale {α ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    vDeriv α ε (c * ε) = (1 / (1 + c)) ^ α := by
  unfold vDeriv
  have h1c : 0 < 1 + c := by linarith
  have heq : c * ε + ε = (1 + c) * ε := by ring
  rw [heq, Real.mul_rpow h1c.le hε.le, mul_comm ((1 + c) ^ (-α)), ← mul_assoc,
    ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, one_mul,
    one_div, Real.inv_rpow h1c.le, Real.rpow_neg h1c.le]

/-! ## Section 2: 3D polynomial cutoff and candidate solution -/

private noncomputable def normSq3 (x : E3) : ℝ :=
  x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2

private lemma norm_sq_eq_normSq3 (x : E3) : ‖x‖ ^ 2 = normSq3 x := by
  unfold normSq3
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

private noncomputable def cutoff (x : E3) : ℝ :=
  (1 / 200 : ℝ) * (4 - normSq3 x) ^ 2

private noncomputable def uCand (α ε : ℝ) (x : E3) : ℝ :=
  cutoff x * vProf α ε (x.ofLp 2)

private noncomputable def fCand (α ε : ℝ) (x : E3) : ℝ :=
  -((5 * normSq3 x - 12) / 50) * vProf α ε (x.ofLp 2) +
  (1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2) +
  α * ((1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2)) / (x.ofLp 2 + ε)

private lemma ofLp0_line0 (x : E3) (t : ℝ) :
    (x + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = x.ofLp 0 + t := by simp

private lemma ofLp1_line1 (x : E3) (t : ℝ) :
    (x + t • EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 = x.ofLp 1 + t := by simp

private lemma ofLp2_line0 (x : E3) (t : ℝ) :
    (x + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 2 = x.ofLp 2 := by simp

private lemma ofLp2_line1 (x : E3) (t : ℝ) :
    (x + t • EuclideanSpace.single 1 (1 : ℝ)).ofLp 2 = x.ofLp 2 := by simp

private lemma ofLp2_line2 (x : E3) (t : ℝ) :
    (x + t • EuclideanSpace.single 2 (1 : ℝ)).ofLp 2 = x.ofLp 2 + t := by simp

private lemma normSq3_line0 (x : E3) (t : ℝ) :
    normSq3 (x + t • EuclideanSpace.single 0 (1 : ℝ)) =
      (x.ofLp 0 + t) ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  unfold normSq3
  simp

private lemma normSq3_line1 (x : E3) (t : ℝ) :
    normSq3 (x + t • EuclideanSpace.single 1 (1 : ℝ)) =
      x.ofLp 0 ^ 2 + (x.ofLp 1 + t) ^ 2 + x.ofLp 2 ^ 2 := by
  unfold normSq3
  simp

private lemma normSq3_line2 (x : E3) (t : ℝ) :
    normSq3 (x + t • EuclideanSpace.single 2 (1 : ℝ)) =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + (x.ofLp 2 + t) ^ 2 := by
  unfold normSq3
  simp

private lemma hasDerivAt_poly_cutoff (a c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / 200 : ℝ) * (4 - ((a + s) ^ 2 + c)) ^ 2)
      (-(1 / 50 : ℝ) * (a + t) * (4 - ((a + t) ^ 2 + c))) t := by
  have h1 : HasDerivAt (fun s : ℝ => a + s) 1 t := (hasDerivAt_id t).const_add a
  have h2 := ((h1.pow 2).add_const c).const_sub (4 : ℝ)
  have h3 := (h2.pow 2).const_mul (1 / 200 : ℝ)
  exact h3.congr_deriv (by dsimp only [Pi.pow_apply]; push_cast; ring)

private lemma hasDerivAt_poly_cutoff_deriv (a c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(1 / 50 : ℝ) * (a + s) * (4 - ((a + s) ^ 2 + c)))
      (-(1 / 50 : ℝ) * (4 - ((a + t) ^ 2 + c)) + (1 / 25 : ℝ) * (a + t) ^ 2) t := by
  have h1 := ((hasDerivAt_id t).const_add a).const_mul (-(1 / 50 : ℝ))
  have h2 := ((((hasDerivAt_id t).const_add a).pow 2).add_const c).const_sub (4 : ℝ)
  have h3 := h1.mul h2
  exact h3.congr_deriv (by dsimp only [Pi.pow_apply, id_eq]; push_cast; ring)

private lemma coordDeriv_uCand_0 (α ε : ℝ) (x : E3) :
    OMA.S_mo_376264.coordDeriv (uCand α ε) 0 x =
      -(1 / 50 : ℝ) * x.ofLp 0 * (4 - normSq3 x) * vProf α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv
  have hfun : (fun t : ℝ => uCand α ε (x + t • EuclideanSpace.single 0 (1 : ℝ))) =
      fun t : ℝ => ((1 / 200 : ℝ) * (4 - ((x.ofLp 0 + t) ^ 2 + (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2))) ^ 2) *
        vProf α ε (x.ofLp 2) := by
    ext t
    unfold uCand cutoff
    rw [normSq3_line0, ofLp2_line0]
    ring
  rw [hfun]
  have hd := (hasDerivAt_poly_cutoff (x.ofLp 0) (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) 0).mul_const
    (vProf α ε (x.ofLp 2))
  exact hd.deriv.trans (by unfold normSq3; ring)

private lemma coordDeriv_uCand_1 (α ε : ℝ) (x : E3) :
    OMA.S_mo_376264.coordDeriv (uCand α ε) 1 x =
      -(1 / 50 : ℝ) * x.ofLp 1 * (4 - normSq3 x) * vProf α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv
  have hfun : (fun t : ℝ => uCand α ε (x + t • EuclideanSpace.single 1 (1 : ℝ))) =
      fun t : ℝ => ((1 / 200 : ℝ) * (4 - ((x.ofLp 1 + t) ^ 2 + (x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2))) ^ 2) *
        vProf α ε (x.ofLp 2) := by
    ext t
    unfold uCand cutoff
    rw [normSq3_line1, ofLp2_line1]
    ring
  rw [hfun]
  have hd := (hasDerivAt_poly_cutoff (x.ofLp 1) (x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2) 0).mul_const
    (vProf α ε (x.ofLp 2))
  exact hd.deriv.trans (by unfold normSq3; ring)

private lemma coordDeriv_uCand_2 {α ε : ℝ} (hα1 : α ≠ 1) {x : E3} (hx : 0 < x.ofLp 2 + ε) :
    OMA.S_mo_376264.coordDeriv (uCand α ε) 2 x =
      -(1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2) +
      cutoff x * vDeriv α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv
  have hfun : (fun t : ℝ => uCand α ε (x + t • EuclideanSpace.single 2 (1 : ℝ))) =
      fun t : ℝ => ((1 / 200 : ℝ) * (4 - ((x.ofLp 2 + t) ^ 2 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ^ 2) *
        vProf α ε (x.ofLp 2 + t) := by
    ext t
    unfold uCand cutoff
    rw [normSq3_line2, ofLp2_line2]
    ring
  rw [hfun]
  have hc := hasDerivAt_poly_cutoff (x.ofLp 2) (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) 0
  have hv := hasDerivAt_vProf_shift hα1 (a := x.ofLp 2) (t := 0) (by linarith)
  have hprod := hc.mul hv
  exact hprod.deriv.trans (by simp only [add_zero]; unfold cutoff normSq3; ring)

private lemma coordDeriv2_uCand_0 (α ε : ℝ) (x : E3) :
    OMA.S_mo_376264.coordDeriv2 (uCand α ε) 0 x =
      (-(1 / 50 : ℝ) * (4 - normSq3 x) + (1 / 25 : ℝ) * x.ofLp 0 ^ 2) * vProf α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv2
  have hfun : (fun t : ℝ => OMA.S_mo_376264.coordDeriv (uCand α ε) 0
        (x + t • EuclideanSpace.single 0 (1 : ℝ))) =
      fun t : ℝ => (-(1 / 50 : ℝ) * (x.ofLp 0 + t) *
        (4 - ((x.ofLp 0 + t) ^ 2 + (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)))) * vProf α ε (x.ofLp 2) := by
    ext t
    rw [coordDeriv_uCand_0, normSq3_line0, ofLp0_line0, ofLp2_line0]
    ring
  rw [hfun]
  have hd := (hasDerivAt_poly_cutoff_deriv (x.ofLp 0) (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) 0).mul_const
    (vProf α ε (x.ofLp 2))
  exact hd.deriv.trans (by unfold normSq3; ring)

private lemma coordDeriv2_uCand_1 (α ε : ℝ) (x : E3) :
    OMA.S_mo_376264.coordDeriv2 (uCand α ε) 1 x =
      (-(1 / 50 : ℝ) * (4 - normSq3 x) + (1 / 25 : ℝ) * x.ofLp 1 ^ 2) * vProf α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv2
  have hfun : (fun t : ℝ => OMA.S_mo_376264.coordDeriv (uCand α ε) 1
        (x + t • EuclideanSpace.single 1 (1 : ℝ))) =
      fun t : ℝ => (-(1 / 50 : ℝ) * (x.ofLp 1 + t) *
        (4 - ((x.ofLp 1 + t) ^ 2 + (x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2)))) * vProf α ε (x.ofLp 2) := by
    ext t
    rw [coordDeriv_uCand_1, normSq3_line1, ofLp1_line1, ofLp2_line1]
    ring
  rw [hfun]
  have hd := (hasDerivAt_poly_cutoff_deriv (x.ofLp 1) (x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2) 0).mul_const
    (vProf α ε (x.ofLp 2))
  exact hd.deriv.trans (by unfold normSq3; ring)

private lemma coordDeriv2_uCand_2 {α ε : ℝ} (hα1 : α ≠ 1) {x : E3} (hx : 0 < x.ofLp 2 + ε) :
    OMA.S_mo_376264.coordDeriv2 (uCand α ε) 2 x =
      (-(1 / 50 : ℝ) * (4 - normSq3 x) + (1 / 25 : ℝ) * x.ofLp 2 ^ 2) * vProf α ε (x.ofLp 2) -
      (1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2) +
      cutoff x * vDeriv2 α ε (x.ofLp 2) := by
  unfold OMA.S_mo_376264.coordDeriv2
  let g : ℝ → ℝ := fun t =>
    (-(1 / 50 : ℝ) * (x.ofLp 2 + t) * (4 - ((x.ofLp 2 + t) ^ 2 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)))) *
      vProf α ε (x.ofLp 2 + t) +
    ((1 / 200 : ℝ) * (4 - ((x.ofLp 2 + t) ^ 2 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ^ 2) *
      vDeriv α ε (x.ofLp 2 + t)
  have hev : (fun t : ℝ => OMA.S_mo_376264.coordDeriv (uCand α ε) 2
        (x + t • EuclideanSpace.single 2 (1 : ℝ))) =ᶠ[𝓝 0] g := by
    have hneg : -(x.ofLp 2 + ε) / 2 < (0 : ℝ) := by linarith
    have hmem : {t : ℝ | -(x.ofLp 2 + ε) / 2 < t} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const continuous_id).mem_nhds hneg
    filter_upwards [hmem] with t ht
    change -(x.ofLp 2 + ε) / 2 < t at ht
    have htpos : 0 < (x + t • EuclideanSpace.single 2 (1 : ℝ)).ofLp 2 + ε := by
      rw [ofLp2_line2]
      linarith
    rw [coordDeriv_uCand_2 hα1 htpos]
    unfold g cutoff
    rw [normSq3_line2, ofLp2_line2]
    ring
  have hd1a := hasDerivAt_poly_cutoff_deriv (x.ofLp 2) (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) 0
  have hd1b := hasDerivAt_vProf_shift hα1 (a := x.ofLp 2) (t := 0) (by linarith)
  have hd2a := hasDerivAt_poly_cutoff (x.ofLp 2) (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) 0
  have hd2b := hasDerivAt_vDeriv_shift (ε := ε) (α := α) (a := x.ofLp 2) (t := 0) (by linarith)
  have hdg : HasDerivAt g _ 0 := (hd1a.mul hd1b).add (hd2a.mul hd2b)
  have hd := hdg.congr_of_eventuallyEq hev
  exact hd.deriv.trans (by simp only [add_zero]; unfold cutoff normSq3; ring)

/-! ## Section 3: Smoothness, PDE satisfaction, boundary condition, and uniform bounds -/

private lemma closure_halfBall_subset (R : ℝ) :
    closure (OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) R) ⊆
      {x : E3 | ‖x‖ ≤ R ∧ 0 ≤ x.ofLp 2} := by
  refine closure_minimal ?_ ?_
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous)

private lemma isOpen_halfBall (R : ℝ) :
    IsOpen (OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous)

private lemma uCand_smooth {α ε : ℝ} (hε : 0 < ε) :
    OMA.S_mo_376264.SmoothUpToBoundary (le_rfl : 3 ≤ 3) 2 (uCand α ε) := by
  let U : Set E3 := {x : E3 | -ε / 2 < x.ofLp 2}
  have hp0 : ContDiff ℝ ∞ (fun x : E3 => x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun x : E3 => x.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun x : E3 => x.ofLp 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hns : ContDiff ℝ ∞ normSq3 := ((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2)
  have hcut : ContDiff ℝ ∞ cutoff :=
    contDiff_const.mul ((contDiff_const.sub hns).pow 2)
  refine ⟨U, isOpen_lt continuous_const hp2.continuous, ?_, ?_⟩
  · intro x hx
    have hcl := closure_halfBall_subset 2 hx
    change -ε / 2 < x.ofLp 2
    linarith [hcl.2]
  · have hshift : ContDiffOn ℝ ∞ (fun x : E3 => x.ofLp 2 + ε) U :=
      (hp2.add contDiff_const).contDiffOn
    have hrpow : ContDiffOn ℝ ∞ (fun x : E3 => (x.ofLp 2 + ε) ^ (1 - α)) U :=
      hshift.rpow_const_of_ne fun x hx => by
        change -ε / 2 < x.ofLp 2 at hx
        linarith
    have hv : ContDiffOn ℝ ∞ (fun x : E3 => vProf α ε (x.ofLp 2)) U :=
      contDiffOn_const.mul (hrpow.sub contDiffOn_const)
    exact hcut.contDiffOn.mul hv

private lemma uCand_pde {α ε : ℝ} (hα1 : α ≠ 1) (hε : 0 < ε) :
    ∀ x ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 2,
      -OMA.S_mo_376264.laplacian (uCand α ε) x -
        α * OMA.S_mo_376264.coordDeriv (uCand α ε) 2 x / (x.ofLp 2 + ε) =
        fCand α ε x := by
  intro x hx
  have hx2 : 0 < x.ofLp 2 := hx.2
  have hxpos : 0 < x.ofLp 2 + ε := by linarith
  unfold OMA.S_mo_376264.laplacian
  rw [Fin.sum_univ_three, coordDeriv2_uCand_0, coordDeriv2_uCand_1,
    coordDeriv2_uCand_2 hα1 hxpos, coordDeriv_uCand_2 hα1 hxpos]
  have hv2 : vDeriv2 α ε (x.ofLp 2) = -(α * vDeriv α ε (x.ofLp 2) / (x.ofLp 2 + ε)) :=
    eq_neg_of_add_eq_zero_left (vProf_ode (α := α) hxpos)
  rw [hv2]
  unfold fCand cutoff normSq3
  field_simp [hxpos.ne']
  ring

private lemma uCand_boundary (α ε : ℝ) :
    ∀ x ∈ frontier (OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 2), uCand α ε x = 0 := by
  intro x hx
  rw [frontier, Set.mem_sdiff, (isOpen_halfBall 2).interior_eq] at hx
  have hcl := closure_halfBall_subset 2 hx.1
  have hnot : ¬ (‖x‖ < 2 ∧ 0 < x.ofLp 2) := hx.2
  by_cases hnorm : ‖x‖ < 2
  · have hx2 : x.ofLp 2 = 0 := by
      have hle : x.ofLp 2 ≤ 0 := not_lt.mp fun hp => hnot ⟨hnorm, hp⟩
      linarith [hcl.2]
    unfold uCand
    rw [hx2, vProf_zero, mul_zero]
  · have hnorm_eq : ‖x‖ = 2 := le_antisymm hcl.1 (not_lt.mp hnorm)
    have hns4 : normSq3 x = 4 := by
      rw [← norm_sq_eq_normSq3, hnorm_eq]
      norm_num
    unfold uCand cutoff
    rw [hns4]
    ring

private lemma uCand_isSolution {α ε : ℝ} (hα1 : α ≠ 1) (hε : 0 < ε) :
    OMA.S_mo_376264.IsHalfBallSolution (le_rfl : 3 ≤ 3) α ε (uCand α ε) (fCand α ε) :=
  ⟨uCand_smooth hε, uCand_pde hα1 hε, uCand_boundary α ε⟩

private lemma uCand_grad_le_one {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ∀ x ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 2,
      ‖OMA.S_mo_376264.gradVec (uCand α ε) x‖ ≤ 1 := by
  intro x hx
  have hx2pos : 0 < x.ofLp 2 := hx.2
  have hxpos : 0 < x.ofLp 2 + ε := by linarith
  have hns_lt4 : normSq3 x < 4 := by
    have hlt : ‖x‖ ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hx.1 (norm_nonneg x) (by norm_num)
    linarith [norm_sq_eq_normSq3 x]
  have hns_nonneg : 0 ≤ normSq3 x := by unfold normSq3; positivity
  have hx0_le : |x.ofLp 0| ≤ 2 := by
    have : x.ofLp 0 ^ 2 ≤ 2 ^ 2 := by
      unfold normSq3 at hns_lt4
      nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    exact (sq_le_sq.mp this).trans_eq (by norm_num)
  have hx1_le : |x.ofLp 1| ≤ 2 := by
    have : x.ofLp 1 ^ 2 ≤ 2 ^ 2 := by
      unfold normSq3 at hns_lt4
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 2)]
    exact (sq_le_sq.mp this).trans_eq (by norm_num)
  have hx2_le : x.ofLp 2 ≤ 2 := by
    have : x.ofLp 2 ^ 2 ≤ 2 ^ 2 := by
      unfold normSq3 at hns_lt4
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have habs : |x.ofLp 2| ≤ 2 := (sq_le_sq.mp this).trans_eq (by norm_num)
    exact (le_abs_self _).trans habs
  have hvb := vProf_bounds hα0 hα1 hε hx2pos.le
  have hdb := vDeriv_bounds hα0 hε hx2pos.le
  have hv_le2 : vProf α ε (x.ofLp 2) ≤ 2 := hvb.2.trans hx2_le
  have hd0_abs : |OMA.S_mo_376264.coordDeriv (uCand α ε) 0 x| ≤ 16 / 50 := by
    rw [coordDeriv_uCand_0, abs_mul, abs_mul, abs_mul]
    have h1 : |-(1 / 50 : ℝ)| = 1 / 50 := by norm_num
    have h2 : |4 - normSq3 x| = 4 - normSq3 x := abs_of_nonneg (by linarith)
    have h3 : |vProf α ε (x.ofLp 2)| = vProf α ε (x.ofLp 2) := abs_of_nonneg hvb.1
    rw [h1, h2, h3]
    have hp0 : |x.ofLp 0| * (4 - normSq3 x) ≤ 8 := by nlinarith [abs_nonneg (x.ofLp 0)]
    nlinarith
  have hd1_abs : |OMA.S_mo_376264.coordDeriv (uCand α ε) 1 x| ≤ 16 / 50 := by
    rw [coordDeriv_uCand_1, abs_mul, abs_mul, abs_mul]
    have h1 : |-(1 / 50 : ℝ)| = 1 / 50 := by norm_num
    have h2 : |4 - normSq3 x| = 4 - normSq3 x := abs_of_nonneg (by linarith)
    have h3 : |vProf α ε (x.ofLp 2)| = vProf α ε (x.ofLp 2) := abs_of_nonneg hvb.1
    rw [h1, h2, h3]
    have hp1 : |x.ofLp 1| * (4 - normSq3 x) ≤ 8 := by nlinarith [abs_nonneg (x.ofLp 1)]
    nlinarith
  have hd2_abs : |OMA.S_mo_376264.coordDeriv (uCand α ε) 2 x| ≤ 20 / 50 := by
    rw [coordDeriv_uCand_2 hα1 hxpos]
    unfold cutoff
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have h1 : |-(1 / 50 : ℝ)| = 1 / 50 := by norm_num
    have h2 : |x.ofLp 2| = x.ofLp 2 := abs_of_nonneg hx2pos.le
    have h3 : |4 - normSq3 x| = 4 - normSq3 x := abs_of_nonneg (by linarith)
    have h4 : |vProf α ε (x.ofLp 2)| = vProf α ε (x.ofLp 2) := abs_of_nonneg hvb.1
    have h5 : |(1 / 200 : ℝ)| = 1 / 200 := by norm_num
    have h6 : |(4 - normSq3 x) ^ 2| = (4 - normSq3 x) ^ 2 := abs_of_nonneg (sq_nonneg _)
    have h7 : |vDeriv α ε (x.ofLp 2)| = vDeriv α ε (x.ofLp 2) := abs_of_nonneg hdb.1
    rw [h1, h2, h3, h4, h5, h6, h7]
    have hp2 : x.ofLp 2 * (4 - normSq3 x) ≤ 8 := by nlinarith
    have hsq16 : (4 - normSq3 x) ^ 2 ≤ 16 := by nlinarith
    nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp only [OMA.S_mo_376264.gradVec, Fin.sum_univ_three, Real.norm_eq_abs]
  have hsq0 : |OMA.S_mo_376264.coordDeriv (uCand α ε) 0 x| ^ 2 ≤ (16 / 50 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hd0_abs 2
  have hsq1 : |OMA.S_mo_376264.coordDeriv (uCand α ε) 1 x| ^ 2 ≤ (16 / 50 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hd1_abs 2
  have hsq2 : |OMA.S_mo_376264.coordDeriv (uCand α ε) 2 x| ^ 2 ≤ (20 / 50 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hd2_abs 2
  linarith

private lemma fCand_bounded {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ∀ x ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 2,
      |fCand α ε x| ≤ 4 + α := by
  intro x hx
  have hx2pos : 0 < x.ofLp 2 := hx.2
  have hxpos : 0 < x.ofLp 2 + ε := by linarith
  have hns_lt4 : normSq3 x < 4 := by
    have hlt : ‖x‖ ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hx.1 (norm_nonneg x) (by norm_num)
    linarith [norm_sq_eq_normSq3 x]
  have h4ns : 0 < 4 - normSq3 x := by linarith
  have hns_nonneg : 0 ≤ normSq3 x := by unfold normSq3; positivity
  have hx2_le : x.ofLp 2 ≤ 2 := by
    have : x.ofLp 2 ^ 2 ≤ 2 ^ 2 := by
      unfold normSq3 at hns_lt4
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact (le_abs_self _).trans ((sq_le_sq.mp this).trans_eq (by norm_num))
  have hvb := vProf_bounds hα0 hα1 hε hx2pos.le
  have hdb := vDeriv_bounds hα0 hε hx2pos.le
  have hv_le2 : vProf α ε (x.ofLp 2) ≤ 2 := hvb.2.trans hx2_le
  have hp2 : x.ofLp 2 * (4 - normSq3 x) ≤ 8 := by nlinarith
  have ht1 : |-((5 * normSq3 x - 12) / 50) * vProf α ε (x.ofLp 2)| ≤ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hvb.1]
    have hmid : |(5 * normSq3 x - 12) / 50| ≤ 12 / 50 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  have ht2 : |(1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2)| ≤ 1 := by
    have hnonneg : 0 ≤ (1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2) := by
      have : 0 ≤ vDeriv α ε (x.ofLp 2) := hdb.1
      positivity
    rw [abs_of_nonneg hnonneg]
    nlinarith
  have ht3 : |α * ((1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2)) /
      (x.ofLp 2 + ε)| ≤ α := by
    have hnonneg : 0 ≤ α * ((1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2)) /
        (x.ofLp 2 + ε) := by
      have : 0 ≤ vProf α ε (x.ofLp 2) := hvb.1
      positivity
    rw [abs_of_nonneg hnonneg]
    rw [div_le_iff₀ hxpos]
    have hprod : (1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2) ≤ x.ofLp 2 + ε := by
      have hvx : (4 - normSq3 x) * vProf α ε (x.ofLp 2) ≤ 8 := by nlinarith
      nlinarith
    nlinarith
  unfold fCand
  have htri1 := abs_add_le
    (-((5 * normSq3 x - 12) / 50) * vProf α ε (x.ofLp 2) +
      (1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2))
    (α * ((1 / 50 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vProf α ε (x.ofLp 2)) / (x.ofLp 2 + ε))
  have htri2 := abs_add_le
    (-((5 * normSq3 x - 12) / 50) * vProf α ε (x.ofLp 2))
    ((1 / 25 : ℝ) * x.ofLp 2 * (4 - normSq3 x) * vDeriv α ε (x.ofLp 2))
  linarith

/-! ## Section 4: Blowup of the Hölder seminorm on `B_1^+` -/

private noncomputable def axisPt (t : ℝ) : E3 :=
  t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma axisPt_norm (t : ℝ) (ht : 0 ≤ t) : ‖axisPt t‖ = t := by
  unfold axisPt
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, EuclideanSpace.norm_eq]
  simp

private lemma axisPt_mem_halfBall1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    axisPt t ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 1 := by
  refine ⟨?_, ?_⟩
  · rw [axisPt_norm t ht0.le]
    exact ht1
  · simp [axisPt, ht0]

private lemma axisPt_dist (t₁ t₂ : ℝ) : ‖axisPt t₁ - axisPt t₂‖ = |t₁ - t₂| := by
  unfold axisPt
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq]
  simp

private lemma coordDeriv2_axisPt {α ε t : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(OMA.S_mo_376264.coordDeriv (uCand α ε) 2 (axisPt t)) -
      (2 / 25 : ℝ) * vDeriv α ε t| ≤ 2 * t ^ 2 := by
  have htpos : 0 < (axisPt t).ofLp 2 + ε := by
    simp [axisPt]
    linarith
  rw [coordDeriv_uCand_2 hα1 htpos]
  have hns : normSq3 (axisPt t) = t ^ 2 := by
    unfold normSq3 axisPt
    simp
  have hx2 : (axisPt t).ofLp 2 = t := by simp [axisPt]
  unfold cutoff
  rw [hns, hx2]
  have hvb := vProf_bounds hα0 hα1 hε ht0
  have hdb := vDeriv_bounds hα0 hε ht0
  have hsplit : (-(1 / 50 : ℝ) * t * (4 - t ^ 2) * vProf α ε t +
      (1 / 200 : ℝ) * (4 - t ^ 2) ^ 2 * vDeriv α ε t) - (2 / 25 : ℝ) * vDeriv α ε t =
      -(1 / 50 : ℝ) * (4 - t ^ 2) * (t * vProf α ε t) -
      (1 / 200 : ℝ) * (t ^ 2 * (8 - t ^ 2)) * vDeriv α ε t := by
    ring
  rw [hsplit, abs_le]
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
  have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have htv_nonneg : 0 ≤ t * vProf α ε t := mul_nonneg ht0 hvb.1
  have htv_le : t * vProf α ε t ≤ t ^ 2 := by nlinarith [hvb.2]
  have hA_nonneg : 0 ≤ (4 - t ^ 2) * (t * vProf α ε t) := by nlinarith
  have hA_le : (4 - t ^ 2) * (t * vProf α ε t) ≤ 4 * t ^ 2 := by nlinarith
  have hB_nonneg : 0 ≤ t ^ 2 * (8 - t ^ 2) := by nlinarith
  have hB_le : t ^ 2 * (8 - t ^ 2) ≤ 8 * t ^ 2 := by nlinarith
  have hC_nonneg : 0 ≤ (t ^ 2 * (8 - t ^ 2)) * vDeriv α ε t := mul_nonneg hB_nonneg hdb.1
  have hC_le : (t ^ 2 * (8 - t ^ 2)) * vDeriv α ε t ≤ 8 * t ^ 2 := by nlinarith [hdb.2]
  constructor <;> linarith

private lemma norm_gradVec_sub_ge_coord2 (u : E3 → ℝ) (y z : E3) :
    |OMA.S_mo_376264.coordDeriv u 2 y - OMA.S_mo_376264.coordDeriv u 2 z| ≤
      ‖OMA.S_mo_376264.gradVec u y - OMA.S_mo_376264.gradVec u z‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  simp only [OMA.S_mo_376264.gradVec, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change (OMA.S_mo_376264.coordDeriv u 2 y - OMA.S_mo_376264.coordDeriv u 2 z) ^ 2 ≤
    (OMA.S_mo_376264.coordDeriv u 0 y - OMA.S_mo_376264.coordDeriv u 0 z) ^ 2 +
    (OMA.S_mo_376264.coordDeriv u 1 y - OMA.S_mo_376264.coordDeriv u 1 z) ^ 2 +
    (OMA.S_mo_376264.coordDeriv u 2 y - OMA.S_mo_376264.coordDeriv u 2 z) ^ 2
  nlinarith [sq_nonneg (OMA.S_mo_376264.coordDeriv u 0 y - OMA.S_mo_376264.coordDeriv u 0 z),
    sq_nonneg (OMA.S_mo_376264.coordDeriv u 1 y - OMA.S_mo_376264.coordDeriv u 1 z)]

private theorem not_hasUniformC1HolderEstimate {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ¬ OMA.S_mo_376264.HasUniformC1HolderEstimate (le_rfl : 3 ≤ 3) α := by
  intro hEst
  let uSeq : ℕ → E3 → ℝ := fun m => uCand α (epsSeq m)
  let fSeq : ℕ → E3 → ℝ := fun m => fCand α (epsSeq m)
  obtain ⟨δ, hδ0, _hδ1, C₁, hC₁, hHolder⟩ := hEst uSeq fSeq epsSeq
    epsSeq_pos
    tendsto_epsSeq
    (fun m => uCand_isSolution hα1 (epsSeq_pos m))
    (fun m => uCand_grad_le_one hα0 hα1 (epsSeq_pos m))
    ⟨4 + α, by linarith, fun m => fCand_bounded hα0 hα1 (epsSeq_pos m)⟩
  let η : ℝ := (2 / 3 : ℝ) ^ α - (2 / 5 : ℝ) ^ α
  have hη : 0 < η := by
    unfold η
    exact sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hα0)
  have hmem1 : ∀ᶠ m : ℕ in atTop, epsSeq m < Real.sqrt (η / 250) :=
    tendsto_epsSeq.eventually (gt_mem_nhds (Real.sqrt_pos.mpr (by positivity)))
  have hmem2 : ∀ᶠ m : ℕ in atTop, (epsSeq m) ^ δ < (η / 25) / (C₁ + 1) :=
    (tendsto_epsSeq_rpow hδ0).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm1, hm2⟩ := (hmem1.and hmem2).exists
  have hεpos : 0 < epsSeq m := epsSeq_pos m
  have hεq : epsSeq m ≤ 1 / 4 := epsSeq_le_quarter m
  let t₁ : ℝ := (1 / 2 : ℝ) * epsSeq m
  let t₂ : ℝ := (3 / 2 : ℝ) * epsSeq m
  have ht₁_def : t₁ = (1 / 2 : ℝ) * epsSeq m := rfl
  have ht₂_def : t₂ = (3 / 2 : ℝ) * epsSeq m := rfl
  have hym : axisPt t₁ ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 1 :=
    axisPt_mem_halfBall1 (by linarith) (by linarith)
  have hzm : axisPt t₂ ∈ OMA.S_mo_376264.halfBall (le_rfl : 3 ≤ 3) 1 :=
    axisPt_mem_halfBall1 (by linarith) (by linarith)
  have hyz_ne : axisPt t₁ ≠ axisPt t₂ := by
    intro heq
    have hd := axisPt_dist t₁ t₂
    rw [heq, sub_self, norm_zero] at hd
    have : t₁ = t₂ := sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
    linarith
  have hbound := hHolder m (axisPt t₁) hym (axisPt t₁) hym (axisPt t₁) hym (axisPt t₂) hzm hyz_ne
  have hb1 := coordDeriv2_axisPt (t := t₁) hα0 hα1 hεpos (by linarith) (by linarith)
  have hb2 := coordDeriv2_axisPt (t := t₂) hα0 hα1 hεpos (by linarith) (by linarith)
  have hv1 : vDeriv α (epsSeq m) t₁ = (2 / 3 : ℝ) ^ α := by
    have hs := vDeriv_scale (α := α) hεpos (c := 1 / 2) (by norm_num)
    rw [ht₁_def]
    convert hs using 2
    norm_num
  have hv2 : vDeriv α (epsSeq m) t₂ = (2 / 5 : ℝ) ^ α := by
    have hs := vDeriv_scale (α := α) hεpos (c := 3 / 2) (by norm_num)
    rw [ht₂_def]
    convert hs using 2
    norm_num
  rw [hv1] at hb1
  rw [hv2] at hb2
  have hsq_lt : (epsSeq m) ^ 2 < η / 250 := (Real.lt_sqrt hεpos.le).mp hm1
  have hdiff_ge : η / 25 ≤
      OMA.S_mo_376264.coordDeriv (uSeq m) 2 (axisPt t₁) -
      OMA.S_mo_376264.coordDeriv (uSeq m) 2 (axisPt t₂) := by
    have h1 := (abs_le.mp hb1).1
    have h2 := (abs_le.mp hb2).2
    have ht1sq : t₁ ^ 2 = (1 / 4 : ℝ) * (epsSeq m) ^ 2 := by rw [ht₁_def]; ring
    have ht2sq : t₂ ^ 2 = (9 / 4 : ℝ) * (epsSeq m) ^ 2 := by rw [ht₂_def]; ring
    unfold uSeq η at *
    linarith
  have hgrad_ge : η / 25 ≤
      ‖OMA.S_mo_376264.gradVec (uSeq m) (axisPt t₁) -
        OMA.S_mo_376264.gradVec (uSeq m) (axisPt t₂)‖ := by
    have habs : η / 25 ≤ |OMA.S_mo_376264.coordDeriv (uSeq m) 2 (axisPt t₁) -
        OMA.S_mo_376264.coordDeriv (uSeq m) 2 (axisPt t₂)| :=
      hdiff_ge.trans (le_abs_self _)
    exact habs.trans (norm_gradVec_sub_ge_coord2 (uSeq m) (axisPt t₁) (axisPt t₂))
  have hdist_eq : ‖axisPt t₁ - axisPt t₂‖ = epsSeq m := by
    rw [axisPt_dist]
    have hsub : t₁ - t₂ = -epsSeq m := by linarith
    rw [hsub, abs_neg, abs_of_pos hεpos]
  have hquot_gt : C₁ + 1 <
      ‖OMA.S_mo_376264.gradVec (uSeq m) (axisPt t₁) -
        OMA.S_mo_376264.gradVec (uSeq m) (axisPt t₂)‖ /
      ‖axisPt t₁ - axisPt t₂‖ ^ δ := by
    rw [hdist_eq]
    have hrpow_pos : 0 < (epsSeq m) ^ δ := Real.rpow_pos_of_pos hεpos δ
    have hstep1 : C₁ + 1 < (η / 25) / (epsSeq m) ^ δ := by
      rw [lt_div_iff₀ hrpow_pos]
      have hm2' := (lt_div_iff₀ (by positivity : 0 < C₁ + 1)).mp hm2
      linarith
    exact hstep1.trans_le (div_le_div_of_nonneg_right hgrad_ge hrpow_pos.le)
  have hnonneg1 : 0 ≤ |uSeq m (axisPt t₁)| := abs_nonneg _
  have hnonneg2 : 0 ≤ ‖OMA.S_mo_376264.gradVec (uSeq m) (axisPt t₁)‖ := norm_nonneg _
  linarith

theorem not_main :
    ¬ (∀ (N : ℕ) (hN : 3 ≤ N),
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
        ∀ α : ℝ, a < α → α < b → OMA.S_mo_376264.HasUniformC1HolderEstimate hN α) := by
  intro hmain
  obtain ⟨a, b, ha, hab, hRange⟩ := hmain 3 le_rfl
  obtain ⟨α, haα, hαb, hα0, hα1⟩ := exists_good_alpha ha hab
  exact not_hasUniformC1HolderEstimate hα0 hα1 (hRange α haα hαb)

end OMA.P_mo_376264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376264.main) :=
  OMA.P_mo_376264.not_main
