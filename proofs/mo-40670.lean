import OMAStatements.S_mo_40670

/-!
# Disproof for mo-40670

We refute `OMA.S_mo_40670.main` by exhibiting the connected compact complex surface
`X = ℂ² / (2πℤ[i])²` (complex 2-torus `T4`) and the explicit smooth (real-analytic) function
`σ(z₁, z₂) = cos(x₁) cos(x₂) + (1/2) cos(2 x₁)`:

1. Writing `f = ρ + (1/2) σ`, the PDE `∂̄∂ρ ∧ ∂̄∂ρ + ∂̄∂ρ ∧ ∂̄∂σ + ∂̄∂σ ∧ ∂̄∂σ = 0` is algebraically
   equivalent to `det H(f) = -(3/4) det H(σ) = -(3/64) D(x₁, x₂)`, where
   `D(x₁, x₂) = cos²(x₁) + cos²(x₂) - 1 + 2 cos(x₁)(2 cos²(x₁) - 1) cos(x₂)`.
2. Completing the square gives
   `D(x₁, x₂) = (cos(x₂) - m(x₁))² - sin²(x₁) - cos²(x₁)(2 cos²(x₁) - 1)²`
   with `m(x₁) = -cos(x₁)(2 cos²(x₁) - 1) ∈ [-1, 1]`. Hence:
   - Every point of `U₋ = {D < 0}` connects via an explicit 2-segment path in `U₋` (modulo `2π`)
     to `(π, 0, 0, 0) ∈ U₋`.
   - Whenever `D(x₁, x₂) = 0`, we have `∇D(x₁, x₂) ≠ 0`.
3. On `U₋`, `det H(f) > 0` implies `Δ₄ f = 4 (f_{11̄} + f_{22̄}) ≠ 0`; by connectedness of `U₋`
   and replacing `f` with `-f` if necessary, `Δ₄ f > 0` everywhere on `U₋`.
4. By compactness of `T4`, `f` attains a global maximum at some `z₀`. At `z₀`, `∇f(z₀) = 0`,
   `Δ₄ f(z₀) ≤ 0`, and `det H(f)(z₀) ≥ 0`, forcing `D(z₀) = 0`. Since `∇D(z₀) ≠ 0`, an explicit
   4D Euclidean ball `B_r(q) ⊂ U₋` touches `z₀` on its boundary, and a radial Hopf barrier
   `W(z) = f(z) + ε (exp(-α ‖z - q‖₂²) - exp(-α r²))` yields a strictly positive directional
   derivative at `z₀`, contradicting `∇f(z₀) = 0`.
-/

open scoped ContDiff
open OMA.S_mo_40670

namespace OMA.P_mo_40670

/-! ### Part 1: Complex 2-torus `T4` as a connected compact complex surface -/

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private abbrev S1 : Type := AddCircle (2 * Real.pi)
private abbrev T4 : Type := (S1 × S1) × (S1 × S1)

private noncomputable def proj (z : ℂ × ℂ) : T4 :=
  (((z.1.re : S1), (z.1.im : S1)), ((z.2.re : S1), (z.2.im : S1)))

private lemma coe_S1_surj : Function.Surjective (fun x : ℝ => (x : S1)) :=
  QuotientAddGroup.mk_surjective

private lemma proj_surjective : Function.Surjective proj := by
  intro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  obtain ⟨x1, rfl⟩ := coe_S1_surj a1
  obtain ⟨y1, rfl⟩ := coe_S1_surj b1
  obtain ⟨x2, rfl⟩ := coe_S1_surj a2
  obtain ⟨y2, rfl⟩ := coe_S1_surj b2
  exact ⟨(⟨x1, y1⟩, ⟨x2, y2⟩), rfl⟩

private lemma coe_S1_eq_iff (x y : ℝ) :
    (x : S1) = (y : S1) ↔ ∃ k : ℤ, y - x = k * (2 * Real.pi) := by
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (k : ℝ) * (2 * Real.pi) = -x + y := by simpa [zsmul_eq_mul] using hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul]
    linarith

private lemma coe_S1_inj_on_Ioo (a : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (a - 1) (a + 1)) (hy : y ∈ Set.Ioo (a - 1) (a + 1))
    (hxy : (x : S1) = (y : S1)) : x = y := by
  obtain ⟨k, hk⟩ := (coe_S1_eq_iff x y).mp hxy
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlt : |y - x| < 2 := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith
    rw [← hk] at h2
    linarith
  subst hk0
  simp at hk
  linarith

private lemma Ioo_subset_Ico_pi (a : ℝ) :
    Set.Ioo (a - 1) (a + 1) ⊆ Set.Ico (a - Real.pi) (a - Real.pi + 2 * Real.pi) := by
  intro x hx
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private noncomputable def circleChart (a : ℝ) : OpenPartialHomeomorph S1 ℝ where
  toFun t := (AddCircle.equivIco (2 * Real.pi) (a - Real.pi) t).1
  invFun x := (x : S1)
  source := (fun x : ℝ => (x : S1)) '' Set.Ioo (a - 1) (a + 1)
  target := Set.Ioo (a - 1) (a + 1)
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    have hico : x ∈ Set.Ico (a - Real.pi) (a - Real.pi + 2 * Real.pi) := Ioo_subset_Ico_pi a hx
    rw [AddCircle.equivIco_coe_eq hico]
    exact hx
  map_target' := fun x hx => ⟨x, hx, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    have hico : x ∈ Set.Ico (a - Real.pi) (a - Real.pi + 2 * Real.pi) := Ioo_subset_Ico_pi a hx
    rw [AddCircle.equivIco_coe_eq hico]
  right_inv' := by
    intro x hx
    have hico : x ∈ Set.Ico (a - Real.pi) (a - Real.pi + 2 * Real.pi) := Ioo_subset_Ico_pi a hx
    rw [AddCircle.equivIco_coe_eq hico]
  open_source := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    have hopen_src : IsOpen ((fun x : ℝ => (x : S1)) '' Set.Ioo (a - 1) (a + 1)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    rw [continuousOn_open_iff hopen_src]
    intro U hU
    have heq :
        ((fun t : S1 => (AddCircle.equivIco (2 * Real.pi) (a - Real.pi) t).1) ⁻¹' U) ∩
          ((fun x : ℝ => (x : S1)) '' Set.Ioo (a - 1) (a + 1)) =
        (fun x : ℝ => (x : S1)) '' (U ∩ Set.Ioo (a - 1) (a + 1)) := by
      ext t
      constructor
      · rintro ⟨htU, ⟨x, hx, rfl⟩⟩
        have hico := Ioo_subset_Ico_pi a hx
        simp only [Set.mem_preimage, AddCircle.equivIco_coe_eq hico] at htU
        exact ⟨x, ⟨htU, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxI⟩, rfl⟩
        have hico := Ioo_subset_Ico_pi a hxI
        refine ⟨?_, ⟨x, hxI, rfl⟩⟩
        simp only [Set.mem_preimage, AddCircle.equivIco_coe_eq hico]
        exact hxU
    rw [Set.inter_comm, heq]
    exact QuotientAddGroup.isOpenMap_coe _ (hU.inter isOpen_Ioo)
  continuousOn_invFun := continuous_quotient_mk'.continuousOn

private noncomputable def real4ToComplex2 : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₜ (ℂ × ℂ) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr Complex.equivRealProdCLM.symm.toHomeomorph

private noncomputable def torusChart (z : ℂ × ℂ) : OpenPartialHomeomorph T4 (ℂ × ℂ) :=
  (((circleChart z.1.re).prod (circleChart z.1.im)).prod
    ((circleChart z.2.re).prod (circleChart z.2.im))).trans real4ToComplex2.toOpenPartialHomeomorph

private lemma torusChart_symm_apply (z w : ℂ × ℂ) : (torusChart z).symm w = proj w := by
  rfl

private lemma mem_torusChart_target (z : ℂ × ℂ) : z ∈ (torusChart z).target := by
  have h1 : z.1.re ∈ Set.Ioo (z.1.re - 1) (z.1.re + 1) := ⟨by linarith, by linarith⟩
  have h2 : z.1.im ∈ Set.Ioo (z.1.im - 1) (z.1.im + 1) := ⟨by linarith, by linarith⟩
  have h3 : z.2.re ∈ Set.Ioo (z.2.re - 1) (z.2.re + 1) := ⟨by linarith, by linarith⟩
  have h4 : z.2.im ∈ Set.Ioo (z.2.im - 1) (z.2.im + 1) := ⟨by linarith, by linarith⟩
  simp [torusChart, circleChart, real4ToComplex2, h1, h2, h3, h4]

private lemma proj_mem_torusChart_source (z : ℂ × ℂ) : proj z ∈ (torusChart z).source := by
  rw [← torusChart_symm_apply z z]
  exact (torusChart z).map_target (mem_torusChart_target z)

private lemma torusChart_proj_self (z : ℂ × ℂ) : torusChart z (proj z) = z := by
  rw [← torusChart_symm_apply z z]
  exact (torusChart z).right_inv (mem_torusChart_target z)

private noncomputable instance torusChartedSpace : ChartedSpace (ℂ × ℂ) T4 where
  atlas := Set.range torusChart
  chartAt p := torusChart (Classical.choose (proj_surjective p))
  mem_chart_source p := by
    have h := Classical.choose_spec (proj_surjective p)
    have hm := proj_mem_torusChart_source (Classical.choose (proj_surjective p))
    rwa [h] at hm
  chart_mem_atlas p := ⟨_, rfl⟩

private lemma real_eq_of_coe_S1_eq_and_abs_lt {a b : ℝ} (h : (a : S1) = (b : S1))
    (hlt : |b - a| < 1) : a = b := by
  obtain ⟨k, hk⟩ := (coe_S1_eq_iff a b).mp h
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith
    rw [← hk] at h2
    linarith
  subst hk0
  simp at hk
  linarith

private lemma torusChart_transition_contDiffOn (z₁ z₂ : ℂ × ℂ) :
    ContDiffOn ℂ (∞ : WithTop ℕ∞) ((torusChart z₁).symm.trans (torusChart z₂))
      ((torusChart z₁).symm.trans (torusChart z₂)).source := by
  let f := (torusChart z₁).symm.trans (torusChart z₂)
  have hopen : IsOpen f.source := f.open_source
  intro w₀ hw₀
  have hcont : ContinuousAt f w₀ := f.continuousOn.continuousAt (hopen.mem_nhds hw₀)
  have hdiff_cont : ContinuousAt (fun w : ℂ × ℂ => (f w - w) - (f w₀ - w₀)) w₀ :=
    (hcont.sub continuousAt_id).sub continuousAt_const
  have hnhds : {w : ℂ × ℂ | w ∈ f.source ∧ (f w - w) - (f w₀ - w₀) ∈ Metric.ball (0 : ℂ × ℂ) 1} ∈ nhds w₀ :=
    Filter.inter_mem (hopen.mem_nhds hw₀)
      (hdiff_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp)))
  have hev : (fun w : ℂ × ℂ => f w) =ᶠ[nhds w₀] (fun w : ℂ × ℂ => w + (f w₀ - w₀)) := by
    filter_upwards [hnhds] with w ⟨hw_src, hw_ball⟩
    have hw_norm : ‖(f w - w) - (f w₀ - w₀)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hproj_w : proj (f w) = proj w := by
      have h1 : f w = torusChart z₂ (proj w) := by
        simp [f, OpenPartialHomeomorph.trans_apply, torusChart_symm_apply]
      have h2 : proj w ∈ (torusChart z₂).source := by
        have := hw_src.2
        simpa [f, torusChart_symm_apply] using this
      rw [h1, ← torusChart_symm_apply z₂, (torusChart z₂).left_inv h2]
    have hproj_w0 : proj (f w₀) = proj w₀ := by
      have h1 : f w₀ = torusChart z₂ (proj w₀) := by
        simp [f, OpenPartialHomeomorph.trans_apply, torusChart_symm_apply]
      have h2 : proj w₀ ∈ (torusChart z₂).source := by
        have := hw₀.2
        simpa [f, torusChart_symm_apply] using this
      rw [h1, ← torusChart_symm_apply z₂, (torusChart z₂).left_inv h2]
    have hS1_1r : (((f w - w).1.re : ℝ) : S1) = (((f w₀ - w₀).1.re : ℝ) : S1) := by
      have h1 := congr_arg (fun p : T4 => p.1.1) hproj_w
      have h2 := congr_arg (fun p : T4 => p.1.1) hproj_w0
      simp only [proj] at h1 h2
      have hsub1 : (((f w).1.re - w.1.re : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h1, sub_self]
      have hsub2 : (((f w₀).1.re - w₀.1.re : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h2, sub_self]
      simpa using hsub1.trans hsub2.symm
    have hS1_1i : (((f w - w).1.im : ℝ) : S1) = (((f w₀ - w₀).1.im : ℝ) : S1) := by
      have h1 := congr_arg (fun p : T4 => p.1.2) hproj_w
      have h2 := congr_arg (fun p : T4 => p.1.2) hproj_w0
      simp only [proj] at h1 h2
      have hsub1 : (((f w).1.im - w.1.im : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h1, sub_self]
      have hsub2 : (((f w₀).1.im - w₀.1.im : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h2, sub_self]
      simpa using hsub1.trans hsub2.symm
    have hS1_2r : (((f w - w).2.re : ℝ) : S1) = (((f w₀ - w₀).2.re : ℝ) : S1) := by
      have h1 := congr_arg (fun p : T4 => p.2.1) hproj_w
      have h2 := congr_arg (fun p : T4 => p.2.1) hproj_w0
      simp only [proj] at h1 h2
      have hsub1 : (((f w).2.re - w.2.re : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h1, sub_self]
      have hsub2 : (((f w₀).2.re - w₀.2.re : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h2, sub_self]
      simpa using hsub1.trans hsub2.symm
    have hS1_2i : (((f w - w).2.im : ℝ) : S1) = (((f w₀ - w₀).2.im : ℝ) : S1) := by
      have h1 := congr_arg (fun p : T4 => p.2.2) hproj_w
      have h2 := congr_arg (fun p : T4 => p.2.2) hproj_w0
      simp only [proj] at h1 h2
      have hsub1 : (((f w).2.im - w.2.im : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h1, sub_self]
      have hsub2 : (((f w₀).2.im - w₀.2.im : ℝ) : S1) = 0 := by
        rw [QuotientAddGroup.mk_sub, h2, sub_self]
      simpa using hsub1.trans hsub2.symm
    have hn1 : ‖((f w - w) - (f w₀ - w₀)).1‖ < 1 := (le_max_left _ _).trans_lt hw_norm
    have hn2 : ‖((f w - w) - (f w₀ - w₀)).2‖ < 1 := (le_max_right _ _).trans_lt hw_norm
    have e1r : (f w - w).1.re = (f w₀ - w₀).1.re := by
      refine real_eq_of_coe_S1_eq_and_abs_lt hS1_1r ?_
      have hle := Complex.abs_re_le_norm ((f w - w) - (f w₀ - w₀)).1
      rw [abs_sub_comm]
      exact hle.trans_lt hn1
    have e1i : (f w - w).1.im = (f w₀ - w₀).1.im := by
      refine real_eq_of_coe_S1_eq_and_abs_lt hS1_1i ?_
      have hle := Complex.abs_im_le_norm ((f w - w) - (f w₀ - w₀)).1
      rw [abs_sub_comm]
      exact hle.trans_lt hn1
    have e2r : (f w - w).2.re = (f w₀ - w₀).2.re := by
      refine real_eq_of_coe_S1_eq_and_abs_lt hS1_2r ?_
      have hle := Complex.abs_re_le_norm ((f w - w) - (f w₀ - w₀)).2
      rw [abs_sub_comm]
      exact hle.trans_lt hn2
    have e2i : (f w - w).2.im = (f w₀ - w₀).2.im := by
      refine real_eq_of_coe_S1_eq_and_abs_lt hS1_2i ?_
      have hle := Complex.abs_im_le_norm ((f w - w) - (f w₀ - w₀)).2
      rw [abs_sub_comm]
      exact hle.trans_lt hn2
    have hdiff_eq : f w - w = f w₀ - w₀ :=
      Prod.ext (Complex.ext e1r e1i) (Complex.ext e2r e2i)
    calc f w = w + (f w - w) := by abel
      _ = w + (f w₀ - w₀) := by rw [hdiff_eq]
  have hcd : ContDiffAt ℂ (∞ : WithTop ℕ∞) (fun w : ℂ × ℂ => w + (f w₀ - w₀)) w₀ :=
    contDiffAt_id.add contDiffAt_const
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private instance torusHasGroupoid :
    HasGroupoid T4 (contDiffGroupoid (∞ : WithTop ℕ∞) (modelWithCornersSelf ℂ (ℂ × ℂ))) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
  rcases he₁ with ⟨z₁, rfl⟩
  rcases he₂ with ⟨z₂, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
      torusChart_transition_contDiffOn z₁ z₂
  · have hsym : ((torusChart z₁).symm.trans (torusChart z₂)).symm =
        (torusChart z₂).symm.trans (torusChart z₁) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, hsym] using
      torusChart_transition_contDiffOn z₂ z₁

private instance torusIsManifold :
    IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) (∞ : WithTop ℕ∞) T4 :=
  ⟨⟩

/-! ### Part 2: Counterexample potential `σ` and its exact complex Hessian determinant -/

private noncomputable def S (z : ℂ × ℂ) : ℝ :=
  Real.cos z.1.re * Real.cos z.2.re + (1 / 2) * Real.cos (2 * z.1.re)

private noncomputable def D (x₁ x₂ : ℝ) : ℝ :=
  Real.cos x₁ ^ 2 + Real.cos x₂ ^ 2 - 1 +
    2 * Real.cos x₁ * (2 * Real.cos x₁ ^ 2 - 1) * Real.cos x₂

private lemma S_periodic {z w : ℂ × ℂ} (h : proj z = proj w) : S z = S w := by
  have h1 := congr_arg (fun p : T4 => p.1.1) h
  have h2 := congr_arg (fun p : T4 => p.2.1) h
  simp only [proj] at h1 h2
  obtain ⟨k1, hk1⟩ := (coe_S1_eq_iff z.1.re w.1.re).mp h1
  obtain ⟨k2, hk2⟩ := (coe_S1_eq_iff z.2.re w.2.re).mp h2
  have hw1 : w.1.re = z.1.re + k1 * (2 * Real.pi) := by linarith
  have hw2 : w.2.re = z.2.re + k2 * (2 * Real.pi) := by linarith
  have hc1 : Real.cos w.1.re = Real.cos z.1.re := by
    rw [hw1, Real.cos_add_int_mul_two_pi]
  have hc2 : Real.cos w.2.re = Real.cos z.2.re := by
    rw [hw2, Real.cos_add_int_mul_two_pi]
  have hc21 : Real.cos (2 * w.1.re) = Real.cos (2 * z.1.re) := by
    have : 2 * w.1.re = 2 * z.1.re + ((2 * k1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    rw [this, Real.cos_add_int_mul_two_pi]
  simp [S, hc1, hc2, hc21]

private noncomputable def σT4 (p : T4) : ℝ := S (Classical.choose (proj_surjective p))

private lemma σT4_proj (z : ℂ × ℂ) : σT4 (proj z) = S z :=
  S_periodic (Classical.choose_spec (proj_surjective (proj z)))

private noncomputable def Lx1 : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private noncomputable def Ly1 : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private noncomputable def Lx2 : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private noncomputable def Ly2 : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private lemma contDiff_S : ContDiff ℝ (∞ : WithTop ℕ∞) S := by
  have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => z.1.re) := Lx1.contDiff
  have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => z.2.re) := Lx2.contDiff
  exact ((Real.contDiff_cos.comp hx1).mul (Real.contDiff_cos.comp hx2)).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hx1)))

private lemma isSmooth_σT4 : IsSmoothOnSurface σT4 := by
  rintro e ⟨z₀, rfl⟩
  have heq : σT4 ∘ (torusChart z₀).symm = S := by
    funext w
    simp [torusChart_symm_apply, σT4_proj]
  rw [heq]
  exact contDiff_S.contDiffOn

private lemma hasFDerivAt_S (z : ℂ × ℂ) :
    HasFDerivAt S
      ((-(Real.sin z.1.re * Real.cos z.2.re + Real.sin (2 * z.1.re))) • Lx1 +
       (-(Real.cos z.1.re * Real.sin z.2.re)) • Lx2) z := by
  have hx1 : HasFDerivAt (fun w : ℂ × ℂ => w.1.re) Lx1 z := Lx1.hasFDerivAt
  have hx2 : HasFDerivAt (fun w : ℂ × ℂ => w.2.re) Lx2 z := Lx2.hasFDerivAt
  have hc1 : HasFDerivAt (fun w : ℂ × ℂ => Real.cos w.1.re) ((-Real.sin z.1.re) • Lx1) z := by
    change HasFDerivAt (Real.cos ∘ fun w : ℂ × ℂ => w.1.re) _ z
    exact (Real.hasDerivAt_cos z.1.re).comp_hasFDerivAt z hx1
  have hc2 : HasFDerivAt (fun w : ℂ × ℂ => Real.cos w.2.re) ((-Real.sin z.2.re) • Lx2) z := by
    change HasFDerivAt (Real.cos ∘ fun w : ℂ × ℂ => w.2.re) _ z
    exact (Real.hasDerivAt_cos z.2.re).comp_hasFDerivAt z hx2
  have h2x1 : HasFDerivAt (fun w : ℂ × ℂ => 2 * w.1.re) ((2 : ℝ) • Lx1) z :=
    hx1.const_mul 2
  have hc21 : HasFDerivAt (fun w : ℂ × ℂ => Real.cos (2 * w.1.re))
      ((-Real.sin (2 * z.1.re)) • ((2 : ℝ) • Lx1)) z := by
    change HasFDerivAt (Real.cos ∘ fun w : ℂ × ℂ => 2 * w.1.re) _ z
    exact (Real.hasDerivAt_cos (2 * z.1.re)).comp_hasFDerivAt z h2x1
  have hterm1 := hc1.fun_mul hc2
  have hterm2 := hc21.const_mul (1 / 2 : ℝ)
  refine (hterm1.fun_add hterm2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [smul_eq_mul]
  ring

private lemma fderiv_S_eX1 (z : ℂ × ℂ) :
    fderiv ℝ S z eX1 = -(Real.sin z.1.re * Real.cos z.2.re + Real.sin (2 * z.1.re)) := by
  rw [(hasFDerivAt_S z).fderiv]
  simp [Lx1, Lx2, eX1]

private lemma fderiv_S_eY1 (z : ℂ × ℂ) : fderiv ℝ S z eY1 = 0 := by
  rw [(hasFDerivAt_S z).fderiv]
  simp [Lx1, Lx2, eY1]

private lemma fderiv_S_eX2 (z : ℂ × ℂ) :
    fderiv ℝ S z eX2 = -(Real.cos z.1.re * Real.sin z.2.re) := by
  rw [(hasFDerivAt_S z).fderiv]
  simp [Lx1, Lx2, eX2]

private lemma fderiv_S_eY2 (z : ℂ × ℂ) : fderiv ℝ S z eY2 = 0 := by
  rw [(hasFDerivAt_S z).fderiv]
  simp [Lx1, Lx2, eY2]

private lemma ddbarWedge_S_S (z : ℂ × ℂ) :
    ddbarWedge S S z = D z.1.re z.2.re / 8 := by
  have hx1 : HasFDerivAt (fun w : ℂ × ℂ => w.1.re) Lx1 z := Lx1.hasFDerivAt
  have hx2 : HasFDerivAt (fun w : ℂ × ℂ => w.2.re) Lx2 z := Lx2.hasFDerivAt
  have hd1 : HasFDerivAt (fun w : ℂ × ℂ => fderiv ℝ S w eX1)
      ((-(Real.cos z.1.re * Real.cos z.2.re + 2 * Real.cos (2 * z.1.re))) • Lx1 +
       (Real.sin z.1.re * Real.sin z.2.re) • Lx2) z := by
    have heq : (fun w : ℂ × ℂ => fderiv ℝ S w eX1) =
        (fun w : ℂ × ℂ => -(Real.sin w.1.re * Real.cos w.2.re + Real.sin (2 * w.1.re))) := by
      funext w; exact fderiv_S_eX1 w
    rw [heq]
    have hs1 : HasFDerivAt (fun w : ℂ × ℂ => Real.sin w.1.re) ((Real.cos z.1.re) • Lx1) z := by
      change HasFDerivAt (Real.sin ∘ fun w : ℂ × ℂ => w.1.re) _ z
      exact (Real.hasDerivAt_sin z.1.re).comp_hasFDerivAt z hx1
    have hc2 : HasFDerivAt (fun w : ℂ × ℂ => Real.cos w.2.re) ((-Real.sin z.2.re) • Lx2) z := by
      change HasFDerivAt (Real.cos ∘ fun w : ℂ × ℂ => w.2.re) _ z
      exact (Real.hasDerivAt_cos z.2.re).comp_hasFDerivAt z hx2
    have hs21 : HasFDerivAt (fun w : ℂ × ℂ => Real.sin (2 * w.1.re))
        ((Real.cos (2 * z.1.re)) • ((2 : ℝ) • Lx1)) z := by
      change HasFDerivAt (Real.sin ∘ fun w : ℂ × ℂ => 2 * w.1.re) _ z
      exact (Real.hasDerivAt_sin (2 * z.1.re)).comp_hasFDerivAt z (hx1.const_mul 2)
    refine (((hs1.fun_mul hc2).fun_add hs21).fun_neg).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
    ring
  have hd2 : HasFDerivAt (fun w : ℂ × ℂ => fderiv ℝ S w eX2)
      ((Real.sin z.1.re * Real.sin z.2.re) • Lx1 +
       (-(Real.cos z.1.re * Real.cos z.2.re)) • Lx2) z := by
    have heq : (fun w : ℂ × ℂ => fderiv ℝ S w eX2) =
        (fun w : ℂ × ℂ => -(Real.cos w.1.re * Real.sin w.2.re)) := by
      funext w; exact fderiv_S_eX2 w
    rw [heq]
    have hc1 : HasFDerivAt (fun w : ℂ × ℂ => Real.cos w.1.re) ((-Real.sin z.1.re) • Lx1) z := by
      change HasFDerivAt (Real.cos ∘ fun w : ℂ × ℂ => w.1.re) _ z
      exact (Real.hasDerivAt_cos z.1.re).comp_hasFDerivAt z hx1
    have hs2 : HasFDerivAt (fun w : ℂ × ℂ => Real.sin w.2.re) ((Real.cos z.2.re) • Lx2) z := by
      change HasFDerivAt (Real.sin ∘ fun w : ℂ × ℂ => w.2.re) _ z
      exact (Real.hasDerivAt_sin z.2.re).comp_hasFDerivAt z hx2
    refine ((hc1.fun_mul hs2).fun_neg).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
    ring
  have hy1 : (fun w : ℂ × ℂ => fderiv ℝ S w eY1) = fun _ => 0 := by funext w; exact fderiv_S_eY1 w
  have hy2 : (fun w : ℂ × ℂ => fderiv ℝ S w eY2) = fun _ => 0 := by funext w; exact fderiv_S_eY2 w
  have d_x1x1 : dirDeriv2 S eX1 eX1 z =
      -(Real.cos z.1.re * Real.cos z.2.re + 2 * Real.cos (2 * z.1.re)) := by
    rw [dirDeriv2, hd1.fderiv]; simp [Lx1, Lx2, eX1]
  have d_x1x2 : dirDeriv2 S eX1 eX2 z = Real.sin z.1.re * Real.sin z.2.re := by
    rw [dirDeriv2, hd1.fderiv]; simp [Lx1, Lx2, eX2]
  have d_x1y2 : dirDeriv2 S eX1 eY2 z = 0 := by
    rw [dirDeriv2, hd1.fderiv]; simp [Lx1, Lx2, eY2]
  have d_x2x2 : dirDeriv2 S eX2 eX2 z = -(Real.cos z.1.re * Real.cos z.2.re) := by
    rw [dirDeriv2, hd2.fderiv]; simp [Lx1, Lx2, eX2]
  have d_y1y1 : dirDeriv2 S eY1 eY1 z = 0 := by simp [dirDeriv2, hy1]
  have d_y1y2 : dirDeriv2 S eY1 eY2 z = 0 := by simp [dirDeriv2, hy1]
  have d_y1x2 : dirDeriv2 S eY1 eX2 z = 0 := by simp [dirDeriv2, hy1]
  have d_y2y2 : dirDeriv2 S eY2 eY2 z = 0 := by simp [dirDeriv2, hy2]
  simp only [ddbarWedge, hess11, hess22, hess12Re, hess12Im,
    d_x1x1, d_x1x2, d_x1y2, d_x2x2, d_y1y1, d_y1y2, d_y1x2, d_y2y2, D]
  have hcos2 : Real.cos (2 * z.1.re) = 2 * Real.cos z.1.re ^ 2 - 1 := Real.cos_two_mul z.1.re
  have hsc1 : Real.sin z.1.re ^ 2 = 1 - Real.cos z.1.re ^ 2 := Real.sin_sq z.1.re
  have hsc2 : Real.sin z.2.re ^ 2 = 1 - Real.cos z.2.re ^ 2 := Real.sin_sq z.2.re
  rw [hcos2]
  nlinarith [hsc1, hsc2]

/-! ### Part 3: Algebraic properties of `D(x₁, x₂)` (connectedness of `U₋` and regularity of `{D = 0}`) -/

private noncomputable def mD (x : ℝ) : ℝ := -Real.cos x * (2 * Real.cos x ^ 2 - 1)

private lemma mD_mem_Icc (x : ℝ) : mD x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have h2 : |Real.cos (2 * x)| ≤ 1 := Real.abs_cos_le_one (2 * x)
  have heq : mD x = -(Real.cos x * Real.cos (2 * x)) := by
    rw [Real.cos_two_mul]
    simp [mD]
  rw [Set.mem_Icc, ← abs_le, heq, abs_neg, abs_mul]
  calc |Real.cos x| * |Real.cos (2 * x)| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma D_sq_form (x₁ x₂ : ℝ) :
    D x₁ x₂ = (Real.cos x₂ - mD x₁) ^ 2 - Real.sin x₁ ^ 2 - Real.cos x₁ ^ 2 * (2 * Real.cos x₁ ^ 2 - 1) ^ 2 := by
  simp only [D, mD]
  have hsc : Real.sin x₁ ^ 2 + Real.cos x₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq x₁
  nlinarith

private lemma rad_pos (x : ℝ) :
    0 < Real.sin x ^ 2 + Real.cos x ^ 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 := by
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  by_contra hle
  push Not at hle
  have hs0 : Real.sin x = 0 := by nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.cos x * (2 * Real.cos x ^ 2 - 1))]
  have hc2 : Real.cos x ^ 2 = 1 := by nlinarith
  have hpos : Real.cos x ^ 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 = 1 := by rw [hc2]; norm_num
  nlinarith [sq_nonneg (Real.sin x)]

private noncomputable def dD_dx1 (x₁ x₂ : ℝ) : ℝ :=
  -Real.sin x₁ * (2 * Real.cos x₁ + 2 * (6 * Real.cos x₁ ^ 2 - 1) * Real.cos x₂)

private noncomputable def dD_dx2 (x₁ x₂ : ℝ) : ℝ :=
  -2 * Real.sin x₂ * (Real.cos x₂ + Real.cos x₁ * (2 * Real.cos x₁ ^ 2 - 1))

private lemma gradD_ne_zero_of_D_eq_zero {x₁ x₂ : ℝ} (hD : D x₁ x₂ = 0) :
    0 < dD_dx1 x₁ x₂ ^ 2 + dD_dx2 x₁ x₂ ^ 2 := by
  by_contra hle
  push Not at hle
  have hg1 : dD_dx1 x₁ x₂ = 0 := by nlinarith [sq_nonneg (dD_dx1 x₁ x₂), sq_nonneg (dD_dx2 x₁ x₂)]
  have hg2 : dD_dx2 x₁ x₂ = 0 := by nlinarith [sq_nonneg (dD_dx1 x₁ x₂), sq_nonneg (dD_dx2 x₁ x₂)]
  have hsc1 : Real.sin x₁ ^ 2 + Real.cos x₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq x₁
  have hsc2 : Real.sin x₂ ^ 2 + Real.cos x₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq x₂
  simp only [dD_dx2] at hg2
  rcases mul_eq_zero.mp hg2 with h2s | hc2eq
  · have hs2 : Real.sin x₂ = 0 := by linarith
    have hc2sq : Real.cos x₂ ^ 2 = 1 := by nlinarith
    simp only [dD_dx1] at hg1
    rcases mul_eq_zero.mp hg1 with hs1 | hlin1
    · have hs1' : Real.sin x₁ = 0 := by linarith
      have hc1sq : Real.cos x₁ ^ 2 = 1 := by nlinarith
      simp only [D] at hD
      have h12 : 1 + 2 * Real.cos x₁ * Real.cos x₂ = 0 := by
        nlinarith [hD, hc1sq, hc2sq]
      have hprod : (2 * Real.cos x₁ * Real.cos x₂) ^ 2 = 4 := by
        linear_combination 4 * Real.cos x₁ ^ 2 * hc2sq + 4 * hc1sq
      nlinarith
    · simp only [D] at hD
      have hD' : Real.cos x₁ * (Real.cos x₁ + 2 * (2 * Real.cos x₁ ^ 2 - 1) * Real.cos x₂) = 0 := by
        linear_combination hD - hc2sq
      rcases mul_eq_zero.mp hD' with hc1_0 | hq
      · rw [hc1_0] at hlin1
        have : Real.cos x₂ = 0 := by linarith
        nlinarith
      · have ha : Real.cos x₁ * Real.cos x₂ + (6 * Real.cos x₁ ^ 2 - 1) = 0 := by
          linear_combination (Real.cos x₂ / 2) * hlin1 - (6 * Real.cos x₁ ^ 2 - 1) * hc2sq
        have hb : Real.cos x₁ * Real.cos x₂ + 2 * (2 * Real.cos x₁ ^ 2 - 1) = 0 := by
          linear_combination Real.cos x₂ * hq - 2 * (2 * Real.cos x₁ ^ 2 - 1) * hc2sq
        nlinarith [sq_nonneg (Real.cos x₁)]
  · have hDsq := D_sq_form x₁ x₂
    have hdiff : Real.cos x₂ - mD x₁ = 0 := by simp [mD]; linarith
    rw [hD, hdiff] at hDsq
    have hrpos := rad_pos x₁
    linarith

private lemma D_taylor_bound (x₁ x₂ h₁ h₂ : ℝ) :
    D (x₁ + h₁) (x₂ + h₂) ≤ D x₁ x₂ + dD_dx1 x₁ x₂ * h₁ + dD_dx2 x₁ x₂ * h₂ + 70 * (h₁ ^ 2 + h₂ ^ 2) := by
  let g : ℝ → ℝ := fun t => D (x₁ + t * h₁) (x₂ + t * h₂)
  let g' : ℝ → ℝ := fun t =>
    dD_dx1 (x₁ + t * h₁) (x₂ + t * h₂) * h₁ + dD_dx2 (x₁ + t * h₁) (x₂ + t * h₂) * h₂
  let g'' : ℝ → ℝ := fun t =>
    let a := x₁ + t * h₁
    let b := x₂ + t * h₂
    (-Real.cos a * (2 * Real.cos a + 2 * (6 * Real.cos a ^ 2 - 1) * Real.cos b) +
      Real.sin a ^ 2 * (2 + 24 * Real.cos a * Real.cos b)) * h₁ ^ 2 +
    4 * Real.sin a * Real.sin b * (6 * Real.cos a ^ 2 - 1) * h₁ * h₂ +
    (-2 * Real.cos b * (Real.cos b + Real.cos a * (2 * Real.cos a ^ 2 - 1)) +
      2 * Real.sin b ^ 2) * h₂ ^ 2
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => x₁ + s * h₁) h₁ t := by
      simpa using ((hasDerivAt_id t).mul_const h₁).const_add x₁
    have hb : HasDerivAt (fun s : ℝ => x₂ + s * h₂) h₂ t := by
      simpa using ((hasDerivAt_id t).mul_const h₂).const_add x₂
    have hc1 := (Real.hasDerivAt_cos _).comp t ha
    have hc2 := (Real.hasDerivAt_cos _).comp t hb
    have ht1 := ((hc1.fun_pow 2).fun_add (hc2.fun_pow 2)).sub_const 1
    have ht2a := (hc1.const_mul 2).fun_mul (((hc1.fun_pow 2).const_mul 2).sub_const 1)
    have ht2 := ht2a.fun_mul hc2
    refine (ht1.fun_add ht2).congr_deriv ?_
    simp only [Function.comp_apply, g', dD_dx1, dD_dx2, Nat.cast_ofNat]
    ring
  have hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => x₁ + s * h₁) h₁ t := by
      simpa using ((hasDerivAt_id t).mul_const h₁).const_add x₁
    have hb : HasDerivAt (fun s : ℝ => x₂ + s * h₂) h₂ t := by
      simpa using ((hasDerivAt_id t).mul_const h₂).const_add x₂
    have hc1 := (Real.hasDerivAt_cos _).comp t ha
    have hs1 := (Real.hasDerivAt_sin _).comp t ha
    have hc2 := (Real.hasDerivAt_cos _).comp t hb
    have hs2 := (Real.hasDerivAt_sin _).comp t hb
    have hd1 : HasDerivAt (fun s => dD_dx1 (x₁ + s * h₁) (x₂ + s * h₂) * h₁)
        ((-Real.cos (x₁ + t * h₁) * (2 * Real.cos (x₁ + t * h₁) +
            2 * (6 * Real.cos (x₁ + t * h₁) ^ 2 - 1) * Real.cos (x₂ + t * h₂)) +
          Real.sin (x₁ + t * h₁) ^ 2 * (2 + 24 * Real.cos (x₁ + t * h₁) * Real.cos (x₂ + t * h₂))) * h₁ ^ 2 +
          2 * Real.sin (x₁ + t * h₁) * Real.sin (x₂ + t * h₂) * (6 * Real.cos (x₁ + t * h₁) ^ 2 - 1) * h₁ * h₂) t := by
      have hf1 := hs1.neg
      have hf2 := (hc1.const_mul 2).fun_add ((((hc1.fun_pow 2).const_mul 6).sub_const 1).const_mul 2 |>.fun_mul hc2)
      refine ((hf1.fun_mul hf2).mul_const h₁).congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply, Nat.cast_ofNat]
      ring
    have hd2 : HasDerivAt (fun s => dD_dx2 (x₁ + s * h₁) (x₂ + s * h₂) * h₂)
        (2 * Real.sin (x₁ + t * h₁) * Real.sin (x₂ + t * h₂) * (6 * Real.cos (x₁ + t * h₁) ^ 2 - 1) * h₁ * h₂ +
          (-2 * Real.cos (x₂ + t * h₂) * (Real.cos (x₂ + t * h₂) +
              Real.cos (x₁ + t * h₁) * (2 * Real.cos (x₁ + t * h₁) ^ 2 - 1)) +
            2 * Real.sin (x₂ + t * h₂) ^ 2) * h₂ ^ 2) t := by
      have hf1 := hs2.const_mul (-2)
      have hf2 := hc2.fun_add (hc1.fun_mul (((hc1.fun_pow 2).const_mul 2).sub_const 1))
      refine ((hf1.fun_mul hf2).mul_const h₂).congr_deriv ?_
      simp only [Function.comp_apply, Nat.cast_ofNat]
      ring
    refine (hd1.fun_add hd2).congr_deriv ?_
    simp only [g'']
    ring
  have hg''_le : ∀ t : ℝ, g'' t ≤ 140 * (h₁ ^ 2 + h₂ ^ 2) := by
    intro t
    let ca := Real.cos (x₁ + t * h₁)
    let sa := Real.sin (x₁ + t * h₁)
    let cb := Real.cos (x₂ + t * h₂)
    let sb := Real.sin (x₂ + t * h₂)
    have hca : ca ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x₁ + t * h₁), sq_nonneg sa]
    have hsa : sa ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x₁ + t * h₁), sq_nonneg ca]
    have hcb : cb ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x₂ + t * h₂), sq_nonneg sb]
    have hsb : sb ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x₂ + t * h₂), sq_nonneg cb]
    have h11 : -ca * (2 * ca + 2 * (6 * ca ^ 2 - 1) * cb) + sa ^ 2 * (2 + 24 * ca * cb) ≤ 60 := by
      have hcacb : |ca * cb| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      have hcacb_le := abs_le.mp hcacb
      have hc3b : -(1 : ℝ) ≤ ca ^ 3 * cb := by
        have h1 : |ca ^ 3 * cb| ≤ 1 := by
          rw [abs_mul, abs_pow]
          exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
            (abs_nonneg _) (Real.abs_cos_le_one _)
        exact (abs_le.mp h1).1
      nlinarith [sq_nonneg ca, sq_nonneg sa]
    have h22 : -2 * cb * (cb + ca * (2 * ca ^ 2 - 1)) + 2 * sb ^ 2 ≤ 20 := by
      have hca2 : |2 * ca ^ 2 - 1| ≤ 1 := by rw [← Real.cos_two_mul]; exact Real.abs_cos_le_one _
      have hprod : |cb * (ca * (2 * ca ^ 2 - 1))| ≤ 1 := by
        rw [abs_mul, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (by positivity)
          (mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) hca2)
      nlinarith [(abs_le.mp hprod).1, sq_nonneg cb]
    have h12 : |4 * sa * sb * (6 * ca ^ 2 - 1)| ≤ 30 := by
      have h6 : |6 * ca ^ 2 - 1| ≤ 7 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ca]
      have hss : |sa * sb| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
      have hrew : 4 * sa * sb * (6 * ca ^ 2 - 1) = 4 * (sa * sb) * (6 * ca ^ 2 - 1) := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul hss h6 (abs_nonneg _) zero_le_one
      linarith
    have hcross : 4 * sa * sb * (6 * ca ^ 2 - 1) * h₁ * h₂ ≤ 15 * (h₁ ^ 2 + h₂ ^ 2) := by
      have h1 : 4 * sa * sb * (6 * ca ^ 2 - 1) * h₁ * h₂ ≤ |4 * sa * sb * (6 * ca ^ 2 - 1) * h₁ * h₂| :=
        le_abs_self _
      have h2 : |4 * sa * sb * (6 * ca ^ 2 - 1) * h₁ * h₂| =
          |4 * sa * sb * (6 * ca ^ 2 - 1)| * (|h₁| * |h₂|) := by simp [abs_mul, mul_assoc]
      have h3 : 2 * (|h₁| * |h₂|) ≤ h₁ ^ 2 + h₂ ^ 2 := by
        have := sq_nonneg (|h₁| - |h₂|)
        rw [sub_sq, sq_abs, sq_abs] at this
        linarith
      have hmul : |4 * sa * sb * (6 * ca ^ 2 - 1)| * (|h₁| * |h₂|) ≤ 30 * (|h₁| * |h₂|) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      linarith
    change (-ca * (2 * ca + 2 * (6 * ca ^ 2 - 1) * cb) + sa ^ 2 * (2 + 24 * ca * cb)) * h₁ ^ 2 +
      4 * sa * sb * (6 * ca ^ 2 - 1) * h₁ * h₂ +
      (-2 * cb * (cb + ca * (2 * ca ^ 2 - 1)) + 2 * sb ^ 2) * h₂ ^ 2 ≤ 140 * (h₁ ^ 2 + h₂ ^ 2)
    nlinarith [sq_nonneg h₁, sq_nonneg h₂]
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t - g' 0 ≤ 140 * t * (h₁ ^ 2 + h₂ ^ 2) := by
    let ψ : ℝ → ℝ := fun s => g' s - g' 0 - 140 * s * (h₁ ^ 2 + h₂ ^ 2)
    have hψd : ∀ s : ℝ, HasDerivAt ψ (g'' s - 140 * (h₁ ^ 2 + h₂ ^ 2)) s := by
      intro s
      have h1 := (hg' s).sub_const (g' 0)
      have h2 : HasDerivAt (fun u : ℝ => 140 * u * (h₁ ^ 2 + h₂ ^ 2)) (140 * (h₁ ^ 2 + h₂ ^ 2)) s := by
        refine (((hasDerivAt_id s).const_mul 140).mul_const (h₁ ^ 2 + h₂ ^ 2)).congr_deriv ?_; ring
      exact h1.fun_sub h2
    have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact fun s _ => (hψd s).continuousAt.continuousWithinAt
      · exact fun s _ => (hψd s).differentiableAt.differentiableWithinAt
      · intro s _; rw [(hψd s).deriv]; linarith [hg''_le s]
    intro t ht
    have hle := hψ_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [ψ, sub_self, mul_zero, zero_mul] at hle
    linarith
  -- Apply monotone derivative bound to φ(t) = g(t) - g(0) - g'(0)*t - 70*t²*(h₁²+h₂²)
  let φ : ℝ → ℝ := fun t => g t - g 0 - g' 0 * t - 70 * t ^ 2 * (h₁ ^ 2 + h₂ ^ 2)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (g' t - g' 0 - 140 * t * (h₁ ^ 2 + h₂ ^ 2)) t := by
    intro t _
    have h1 := ((hg t).sub_const (g 0)).fun_sub ((hasDerivAt_id t).const_mul (g' 0))
    have h2 : HasDerivAt (fun s : ℝ => 70 * s ^ 2 * (h₁ ^ 2 + h₂ ^ 2))
        (140 * t * (h₁ ^ 2 + h₂ ^ 2)) t := by
      refine ((((hasDerivAt_id t).fun_pow 2).const_mul 70).mul_const (h₁ ^ 2 + h₂ ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      ring
    refine (h1.fun_sub h2).congr_deriv ?_
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφ_deriv t (interior_subset ht)).deriv]
      linarith [hlip t (interior_subset ht)]
  have h10 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [φ, g, g', zero_mul, add_zero, mul_zero, sub_zero, one_mul, one_pow, mul_one] at h10
  linarith

/-! ### Part 4: Real 4D Laplacian, second-derivative maximum test, and Hopf barrier -/

private noncomputable def lap4 (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  dirDeriv2 u eX1 eX1 z + dirDeriv2 u eY1 eY1 z + dirDeriv2 u eX2 eX2 z + dirDeriv2 u eY2 eY2 z

private lemma lap4_eq_four_trace (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) :
    lap4 u z = 4 * (hess11 u z + hess22 u z) := by
  simp only [lap4, hess11, hess22]
  ring

private def sqNorm4 (z : ℂ × ℂ) : ℝ :=
  z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2

private lemma sqNorm4_nonneg (z : ℂ × ℂ) : 0 ≤ sqNorm4 z := by
  unfold sqNorm4; positivity

private lemma sqNorm4_eq_zero {z : ℂ × ℂ} : sqNorm4 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold sqNorm4 at h
    have h1r : z.1.re = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h1i : z.1.im = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h2r : z.2.re = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h2i : z.2.im = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    exact Prod.ext (Complex.ext h1r h1i) (Complex.ext h2r h2i)
  · rintro rfl; simp [sqNorm4]

private lemma norm_le_sqrt_sqNorm4 (z : ℂ × ℂ) : ‖z‖ ^ 2 ≤ sqNorm4 z := by
  have h1 : ‖z.1‖ ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖z.2‖ ^ 2 = z.2.re ^ 2 + z.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Prod.norm_def]
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq, h1]; unfold sqNorm4; nlinarith [sq_nonneg z.2.re, sq_nonneg z.2.im]
  · rw [heq, h2]; unfold sqNorm4; nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im]

private lemma contDiff_fderiv_inf {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ u) :=
  hu.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)

private lemma dirDeriv2_add {u v : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) v) (a b z : ℂ × ℂ) :
    dirDeriv2 (fun w => u w + v w) a b z = dirDeriv2 u a b z + dirDeriv2 v a b z := by
  have hfu : ∀ w, fderiv ℝ (fun x => u x + v x) w a = fderiv ℝ u w a + fderiv ℝ v w a := by
    intro w
    rw [fderiv_fun_add (hu.differentiable (by simp) w) (hv.differentiable (by simp) w)]
    rfl
  simp only [dirDeriv2, hfu]
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ u w a) z :=
    ((contDiff_fderiv_inf hu).differentiable (by simp) z).clm_apply (differentiableAt_const a)
  have hd2 : DifferentiableAt ℝ (fun w => fderiv ℝ v w a) z :=
    ((contDiff_fderiv_inf hv).differentiable (by simp) z).clm_apply (differentiableAt_const a)
  rw [fderiv_fun_add hd1 hd2]
  rfl

private lemma dirDeriv2_const_mul {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (c : ℝ) (a b z : ℂ × ℂ) :
    dirDeriv2 (fun w => c * u w) a b z = c * dirDeriv2 u a b z := by
  have hfu : ∀ w, fderiv ℝ (fun x => c * u x) w a = c * fderiv ℝ u w a := by
    intro w
    rw [fderiv_const_mul (hu.differentiable (by simp) w)]
    rfl
  simp only [dirDeriv2, hfu]
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ u w a) z :=
    ((contDiff_fderiv_inf hu).differentiable (by simp) z).clm_apply (differentiableAt_const a)
  rw [fderiv_const_mul hd1]
  rfl

private lemma dirDeriv2_neg {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (a b z : ℂ × ℂ) :
    dirDeriv2 (fun w => -u w) a b z = -dirDeriv2 u a b z := by
  have h := dirDeriv2_const_mul hu (-1) a b z
  simpa using h

private lemma dirDeriv2_symm {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (a b z : ℂ × ℂ) : dirDeriv2 u a b z = dirDeriv2 u b a z := by
  have h2 : ContDiffAt ℝ 2 u z := (hu.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := h2.isSymmSndFDerivAt (by norm_num)
  have heq : ∀ x y, dirDeriv2 u x y z = fderiv ℝ (fderiv ℝ u) z y x := by
    intro x y
    unfold dirDeriv2
    have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (contDiff_fderiv_inf hu).differentiable (by simp) z
    have hcomp : HasFDerivAt (fun w => fderiv ℝ u w x)
        ((ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp z hdf.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [heq a b, heq b a]
  exact hsym.eq b a

private lemma dirDeriv2_bilinear_expand {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (z : ℂ × ℂ) (u1 v1 u2 v2 : ℝ) :
    let w : ℂ × ℂ := (⟨u1, v1⟩, ⟨u2, v2⟩)
    dirDeriv2 u w w z =
      u1 ^ 2 * dirDeriv2 u eX1 eX1 z + v1 ^ 2 * dirDeriv2 u eY1 eY1 z +
      u2 ^ 2 * dirDeriv2 u eX2 eX2 z + v2 ^ 2 * dirDeriv2 u eY2 eY2 z +
      2 * u1 * v1 * dirDeriv2 u eX1 eY1 z + 2 * u1 * u2 * dirDeriv2 u eX1 eX2 z +
      2 * u1 * v2 * dirDeriv2 u eX1 eY2 z + 2 * v1 * u2 * dirDeriv2 u eY1 eX2 z +
      2 * v1 * v2 * dirDeriv2 u eY1 eY2 z + 2 * u2 * v2 * dirDeriv2 u eX2 eY2 z := by
  intro w
  have hw : w = u1 • eX1 + v1 • eY1 + u2 • eX2 + v2 • eY2 := by
    apply Prod.ext <;> apply Complex.ext <;> simp [w, eX1, eY1, eX2, eY2]
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (contDiff_fderiv_inf hu).differentiable (by simp) z
  have hB : ∀ x y, dirDeriv2 u x y z = fderiv ℝ (fderiv ℝ u) z y x := by
    intro x y
    unfold dirDeriv2
    have hcomp : HasFDerivAt (fun p => fderiv ℝ u p x)
        ((ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp z hdf.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have hsym := fun a b => dirDeriv2_symm hu a b z
  simp only [hB] at hsym ⊢
  rw [hw]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsym eY1 eX1, hsym eX2 eX1, hsym eY2 eX1, hsym eX2 eY1, hsym eY2 eY1, hsym eY2 eX2]
  ring

private lemma dirDeriv2_nonpos_of_isLocalMax {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    {z₀ : ℂ × ℂ} (hmax : IsLocalMax u z₀) (v : ℂ × ℂ) : dirDeriv2 u v v z₀ ≤ 0 := by
  let g : ℝ → ℝ := fun t => u (z₀ + t • v)
  let g' : ℝ → ℝ := fun t => fderiv ℝ u (z₀ + t • v) v
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z₀ + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add z₀
  have hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
    (hu.differentiable (by simp) (z₀ + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg2 : HasDerivAt g' (dirDeriv2 u v v z₀) 0 := by
    have hd : DifferentiableAt ℝ (fun w => fderiv ℝ u w v) (z₀ + (0 : ℝ) • v) := by
      simpa using ((contDiff_fderiv_inf hu).differentiable (by simp) z₀).clm_apply (differentiableAt_const v)
    have hcomp : HasDerivAt g' (fderiv ℝ (fun w => fderiv ℝ u w v) (z₀ + (0 : ℝ) • v) v) 0 := by
      change HasDerivAt ((fun w => fderiv ℝ u w v) ∘ fun s : ℝ => z₀ + s • v) _ 0
      exact hd.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    exact hcomp.congr_deriv (by simp [dirDeriv2])
  have hgmax : IsLocalMax g 0 := by
    have htend : Filter.Tendsto (fun t : ℝ => z₀ + t • v) (nhds 0) (nhds z₀) := by
      have h := (hline 0).continuousAt.tendsto
      simpa using h
    change ∀ᶠ t in nhds (0 : ℝ), u (z₀ + t • v) ≤ u (z₀ + (0 : ℝ) • v)
    simp only [zero_smul, add_zero]
    exact htend.eventually hmax
  have hg'0 : g' 0 = 0 := by
    rw [← (hg1 0).deriv]
    exact hgmax.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hlim : Filter.Tendsto (fun t : ℝ => (g' t - g' 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (dirDeriv2 u v v z₀)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hg2).mono_left
      (nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx))
    exact h0.congr (fun t => by simp [div_eq_inv_mul])
  have hev_g' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g' t := by
    have h1 := hlim.eventually (Ioi_mem_nhds hpos)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htp
    rw [hg'0, sub_zero, div_pos_iff_of_pos_right htp] at ht
    exact ht
  have hev_max : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g t ≤ g 0 :=
    hgmax.filter_mono nhdsWithin_le_nhds
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_g' hev_max
  obtain ⟨δ₁, hδ₁, h1⟩ := hev_g'
  obtain ⟨δ₂, hδ₂, h2⟩ := hev_max
  let ε := min δ₁ δ₂ / 2
  have hε : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have hmono : StrictMonoOn g (Set.Icc 0 ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    · exact fun t _ => (hg1 t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg1 t).deriv]
      have hdist : t ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        have hε1 : ε < δ₁ := by dsimp only [ε]; linarith [min_le_left δ₁ δ₂]
        exact ht.2.trans hε1
      exact h1 ⟨hdist, ht.1⟩
  have hgt : g 0 < g ε := hmono ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε
  have hle : g ε ≤ g 0 := h2 ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    dsimp only [ε]
    linarith [min_le_right δ₁ δ₂], hε⟩
  linarith

private lemma complex_hess_at_localMax {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    {z₀ : ℂ × ℂ} (hmax : IsLocalMax u z₀) :
    lap4 u z₀ ≤ 0 ∧
    0 ≤ hess11 u z₀ * hess22 u z₀ - (hess12Re u z₀ ^ 2 + hess12Im u z₀ ^ 2) := by
  have hform : ∀ u1 v1 u2 v2 : ℝ,
      hess11 u z₀ * (u1 ^ 2 + v1 ^ 2) + hess22 u z₀ * (u2 ^ 2 + v2 ^ 2) +
        2 * hess12Re u z₀ * (u1 * u2 + v1 * v2) + 2 * hess12Im u z₀ * (u1 * v2 - v1 * u2) ≤ 0 := by
    intro u1 v1 u2 v2
    have h1 := dirDeriv2_nonpos_of_isLocalMax hu hmax (⟨u1, v1⟩, ⟨u2, v2⟩)
    have h2 := dirDeriv2_nonpos_of_isLocalMax hu hmax (⟨-v1, u1⟩, ⟨-v2, u2⟩)
    rw [dirDeriv2_bilinear_expand hu z₀ u1 v1 u2 v2] at h1
    rw [dirDeriv2_bilinear_expand hu z₀ (-v1) u1 (-v2) u2] at h2
    simp only [hess11, hess22, hess12Re, hess12Im]
    linarith
  have h11 : hess11 u z₀ ≤ 0 := by simpa using hform 1 0 0 0
  have h22 : hess22 u z₀ ≤ 0 := by simpa using hform 0 0 1 0
  refine ⟨?_, ?_⟩
  · rw [lap4_eq_four_trace]; linarith
  · by_cases h22z : hess22 u z₀ = 0
    · -- If hess22 = 0, then hess12Re = hess12Im = 0
      have hre0 : hess12Re u z₀ = 0 := by
        by_contra hne
        have hpos : 0 < hess12Re u z₀ ^ 2 := sq_pos_of_ne_zero hne
        have h11ge : -(|hess11 u z₀| + 1) ≤ hess11 u z₀ := by
          linarith [neg_abs_le (hess11 u z₀)]
        have hdenom : 0 < |hess11 u z₀| + 1 := by positivity
        let s := hess12Re u z₀ / (|hess11 u z₀| + 1)
        have hfs := hform s 0 1 0
        rw [h22z] at hfs
        have hssq : -(|hess11 u z₀| + 1) * s ^ 2 ≤ hess11 u z₀ * s ^ 2 :=
          mul_le_mul_of_nonneg_right h11ge (sq_nonneg s)
        have hcalc : -(|hess11 u z₀| + 1) * s ^ 2 + 2 * hess12Re u z₀ * s =
            hess12Re u z₀ ^ 2 / (|hess11 u z₀| + 1) := by
          simp only [s]; field_simp [hdenom.ne']; ring
        have hpos2 : 0 < hess12Re u z₀ ^ 2 / (|hess11 u z₀| + 1) := div_pos hpos hdenom
        linarith
      have him0 : hess12Im u z₀ = 0 := by
        by_contra hne
        have hpos : 0 < hess12Im u z₀ ^ 2 := sq_pos_of_ne_zero hne
        have hdenom : 0 < |hess11 u z₀| + 1 := by positivity
        have h11ge : -(|hess11 u z₀| + 1) ≤ hess11 u z₀ := by
          linarith [neg_abs_le (hess11 u z₀)]
        let s := hess12Im u z₀ / (|hess11 u z₀| + 1)
        have hfs := hform s 0 0 1
        rw [h22z] at hfs
        have hssq : -(|hess11 u z₀| + 1) * s ^ 2 ≤ hess11 u z₀ * s ^ 2 :=
          mul_le_mul_of_nonneg_right h11ge (sq_nonneg s)
        have hcalc : -(|hess11 u z₀| + 1) * s ^ 2 + 2 * hess12Im u z₀ * s =
            hess12Im u z₀ ^ 2 / (|hess11 u z₀| + 1) := by
          simp only [s]; field_simp [hdenom.ne']; ring
        have hpos2 : 0 < hess12Im u z₀ ^ 2 / (|hess11 u z₀| + 1) := div_pos hpos hdenom
        linarith
      rw [h22z, hre0, him0]; norm_num
    · have h22lt : hess22 u z₀ < 0 := lt_of_le_of_ne h22 h22z
      have hf := hform (hess22 u z₀) 0 (-hess12Re u z₀) (-hess12Im u z₀)
      have heq :
          hess11 u z₀ * (hess22 u z₀ ^ 2 + 0 ^ 2) +
            hess22 u z₀ * ((-hess12Re u z₀) ^ 2 + (-hess12Im u z₀) ^ 2) +
            2 * hess12Re u z₀ * (hess22 u z₀ * (-hess12Re u z₀) + 0 * (-hess12Im u z₀)) +
            2 * hess12Im u z₀ * (hess22 u z₀ * (-hess12Im u z₀) - 0 * (-hess12Re u z₀)) =
          hess22 u z₀ * (hess11 u z₀ * hess22 u z₀ - (hess12Re u z₀ ^ 2 + hess12Im u z₀ ^ 2)) := by
        ring
      rw [heq] at hf
      nlinarith

private lemma lap4_exp_barrier (q : ℂ × ℂ) (α r : ℝ) (z : ℂ × ℂ) :
    lap4 (fun w => Real.exp (-α * sqNorm4 (w - q)) - Real.exp (-α * r ^ 2)) z =
      (4 * α ^ 2 * sqNorm4 (z - q) - 8 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
  let h : ℂ × ℂ → ℝ := fun w => Real.exp (-α * sqNorm4 (w - q)) - Real.exp (-α * r ^ 2)
  have hgrad : ∀ w : ℂ × ℂ,
      HasFDerivAt h
        ((-2 * α * Real.exp (-α * sqNorm4 (w - q))) •
          ((w.1.re - q.1.re) • Lx1 + (w.1.im - q.1.im) • Ly1 +
           (w.2.re - q.2.re) • Lx2 + (w.2.im - q.2.im) • Ly2)) w := by
    intro w
    have h1 : HasFDerivAt (fun x : ℂ × ℂ => x.1.re - q.1.re) Lx1 w := Lx1.hasFDerivAt.sub_const _
    have h2 : HasFDerivAt (fun x : ℂ × ℂ => x.1.im - q.1.im) Ly1 w := Ly1.hasFDerivAt.sub_const _
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => x.2.re - q.2.re) Lx2 w := Lx2.hasFDerivAt.sub_const _
    have h4 : HasFDerivAt (fun x : ℂ × ℂ => x.2.im - q.2.im) Ly2 w := Ly2.hasFDerivAt.sub_const _
    have hsq : HasFDerivAt (fun x : ℂ × ℂ => sqNorm4 (x - q))
        ((2 * (w.1.re - q.1.re)) • Lx1 + (2 * (w.1.im - q.1.im)) • Ly1 +
         (2 * (w.2.re - q.2.re)) • Lx2 + (2 * (w.2.im - q.2.im)) • Ly2) w := by
      have h12 := (h1.fun_mul h1).fun_add (h2.fun_mul h2)
      have h34 := (h3.fun_mul h3).fun_add (h4.fun_mul h4)
      have hsum : (fun x : ℂ × ℂ => sqNorm4 (x - q)) =
          (fun x : ℂ × ℂ => ((x.1.re - q.1.re) * (x.1.re - q.1.re) + (x.1.im - q.1.im) * (x.1.im - q.1.im)) +
            ((x.2.re - q.2.re) * (x.2.re - q.2.re) + (x.2.im - q.2.im) * (x.2.im - q.2.im))) := by
        funext x; simp [sqNorm4]; ring
      rw [hsum]
      refine (h12.fun_add h34).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [smul_eq_mul]
      ring
    have hexp : HasFDerivAt (fun x : ℂ × ℂ => Real.exp (-α * sqNorm4 (x - q)))
        (Real.exp (-α * sqNorm4 (w - q)) •
          ((-α) • ((2 * (w.1.re - q.1.re)) • Lx1 + (2 * (w.1.im - q.1.im)) • Ly1 +
            (2 * (w.2.re - q.2.re)) • Lx2 + (2 * (w.2.im - q.2.im)) • Ly2))) w := by
      change HasFDerivAt (Real.exp ∘ fun x : ℂ × ℂ => -α * sqNorm4 (x - q)) _ w
      exact (Real.hasDerivAt_exp (-α * sqNorm4 (w - q))).comp_hasFDerivAt w (hsq.const_mul (-α))
    refine (hexp.sub_const (Real.exp (-α * r ^ 2))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
    ring
  have hdir : ∀ (e : ℂ × ℂ) (L : (ℂ × ℂ) →L[ℝ] ℝ),
      (∀ w, fderiv ℝ h w e = -2 * α * (L w - L q) * Real.exp (-α * sqNorm4 (w - q))) →
      L e = 1 →
      (∀ w, fderiv ℝ (fun x => Real.exp (-α * sqNorm4 (x - q))) w e =
        -2 * α * (L w - L q) * Real.exp (-α * sqNorm4 (w - q))) →
      dirDeriv2 h e e z =
        (4 * α ^ 2 * (L z - L q) ^ 2 - 2 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
    intro e L hfe hLe hexp_e
    have hEq : (fun w => fderiv ℝ h w e) =
        (fun w => (-2 * α * (L w - L q)) * Real.exp (-α * sqNorm4 (w - q))) := by
      funext w; exact hfe w
    unfold dirDeriv2
    rw [hEq]
    have ha : HasFDerivAt (fun w => -2 * α * (L w - L q)) ((-2 * α) • L) z :=
      (L.hasFDerivAt.sub_const (L q)).const_mul (-2 * α)
    have hb : DifferentiableAt ℝ (fun w => Real.exp (-α * sqNorm4 (w - q))) z := by
      have hd := (hgrad z).differentiableAt
      have heq2 : (fun w => Real.exp (-α * sqNorm4 (w - q))) =
          (fun w => h w + Real.exp (-α * r ^ 2)) := by funext w; simp [h]
      rw [heq2]
      exact hd.add (differentiableAt_const _)
    have hprod := ha.fun_mul hb.hasFDerivAt
    rw [hprod.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hLe, hexp_e z]
    ring
  have hfe_exp : ∀ (e : ℂ × ℂ) (w : ℂ × ℂ),
      fderiv ℝ (fun x => Real.exp (-α * sqNorm4 (x - q))) w e = fderiv ℝ h w e := by
    intro e w
    have heq2 : (fun x => Real.exp (-α * sqNorm4 (x - q))) =
        (fun x => h x + Real.exp (-α * r ^ 2)) := by funext x; simp [h]
    rw [heq2, fderiv_add_const]
  have d1 : dirDeriv2 h eX1 eX1 z = (4 * α ^ 2 * (z.1.re - q.1.re) ^ 2 - 2 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
    refine hdir eX1 Lx1 (fun w => by rw [(hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eX1]; ring)
      (by simp [Lx1, eX1]) (fun w => by rw [hfe_exp, (hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eX1]; ring)
  have d2 : dirDeriv2 h eY1 eY1 z = (4 * α ^ 2 * (z.1.im - q.1.im) ^ 2 - 2 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
    refine hdir eY1 Ly1 (fun w => by rw [(hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eY1]; ring)
      (by simp [Ly1, eY1]) (fun w => by rw [hfe_exp, (hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eY1]; ring)
  have d3 : dirDeriv2 h eX2 eX2 z = (4 * α ^ 2 * (z.2.re - q.2.re) ^ 2 - 2 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
    refine hdir eX2 Lx2 (fun w => by rw [(hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eX2]; ring)
      (by simp [Lx2, eX2]) (fun w => by rw [hfe_exp, (hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eX2]; ring)
  have d4 : dirDeriv2 h eY2 eY2 z = (4 * α ^ 2 * (z.2.im - q.2.im) ^ 2 - 2 * α) * Real.exp (-α * sqNorm4 (z - q)) := by
    refine hdir eY2 Ly2 (fun w => by rw [(hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eY2]; ring)
      (by simp [Ly2, eY2]) (fun w => by rw [hfe_exp, (hgrad w).fderiv]; simp [Lx1, Ly1, Lx2, Ly2, eY2]; ring)
  change dirDeriv2 h eX1 eX1 z + dirDeriv2 h eY1 eY1 z + dirDeriv2 h eX2 eX2 z + dirDeriv2 h eY2 eY2 z = _
  rw [d1, d2, d3, d4]
  simp only [sqNorm4, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
  ring

private lemma hopf_contradiction {G : ℂ × ℂ → ℝ} (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    {z₀ q : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hdist : sqNorm4 (z₀ - q) = r ^ 2)
    (hmax : ∀ z : ℂ × ℂ, G z ≤ G z₀)
    (hsubh : ∀ z : ℂ × ℂ, sqNorm4 (z - q) < r ^ 2 → 0 < lap4 G z) : False := by
  have hgrad0 : fderiv ℝ G z₀ = 0 :=
    IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)
  let S_in : Set (ℂ × ℂ) := {z | sqNorm4 (z - q) = (r / 2) ^ 2}
  let K : Set (ℂ × ℂ) := {z | (r / 2) ^ 2 ≤ sqNorm4 (z - q) ∧ sqNorm4 (z - q) ≤ r ^ 2}
  have hcont_sq : Continuous (fun z : ℂ × ℂ => sqNorm4 (z - q)) := by
    have h1 : Continuous (fun z : ℂ × ℂ => (z - q).1.re) := Lx1.continuous.comp (continuous_id.sub continuous_const)
    have h2 : Continuous (fun z : ℂ × ℂ => (z - q).1.im) := Ly1.continuous.comp (continuous_id.sub continuous_const)
    have h3 : Continuous (fun z : ℂ × ℂ => (z - q).2.re) := Lx2.continuous.comp (continuous_id.sub continuous_const)
    have h4 : Continuous (fun z : ℂ × ℂ => (z - q).2.im) := Ly2.continuous.comp (continuous_id.sub continuous_const)
    exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2)
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_le continuous_const hcont_sq).inter (isClosed_le hcont_sq continuous_const)
    have hsub : K ⊆ Metric.closedBall q r := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - q‖ ^ 2 ≤ r ^ 2 := (norm_le_sqrt_sqNorm4 (z - q)).trans hz.2
      nlinarith [norm_nonneg (z - q)]
    exact (isCompact_closedBall q r).of_isClosed_subset hclosed hsub
  have hSin_compact : IsCompact S_in := by
    have hclosed : IsClosed S_in := isClosed_eq hcont_sq continuous_const
    have hsub : S_in ⊆ K := fun z hz => ⟨hz.ge, by rw [hz]; nlinarith⟩
    exact hK_compact.of_isClosed_subset hclosed hsub
  have hSin_nonempty : S_in.Nonempty := by
    refine ⟨q + (r / 2) • eX1, ?_⟩
    simp [S_in, sqNorm4, eX1]
  obtain ⟨z_in, hz_in, hmax_in⟩ := hSin_compact.exists_isMaxOn hSin_nonempty hG.continuous.continuousOn
  have hlt_in : G z_in < G z₀ := by
    have hle := hmax z_in
    by_contra hge
    have heq : G z_in = G z₀ := le_antisymm hle (not_lt.mp hge)
    have hloc : IsLocalMax G z_in := Filter.Eventually.of_forall (fun z => (hmax z).trans_eq heq.symm)
    have hlap_le := (complex_hess_at_localMax hG hloc).1
    have hlap_pos := hsubh z_in (by rw [show sqNorm4 (z_in - q) = (r / 2) ^ 2 from hz_in]; nlinarith)
    linarith
  let α : ℝ := 9 / r ^ 2
  have hα_pos : 0 < α := by positivity
  let bar : ℂ × ℂ → ℝ := fun z => Real.exp (-α * sqNorm4 (z - q)) - Real.exp (-α * r ^ 2)
  have hbar_in : 0 < Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2) := by
    have hlt : -α * r ^ 2 < -α * (r / 2) ^ 2 := by nlinarith [sq_pos_of_pos hr]
    linarith [Real.exp_lt_exp.mpr hlt]
  let ε : ℝ := (G z₀ - G z_in) / (2 * (Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let W : ℂ × ℂ → ℝ := fun z => G z + ε * bar z
  have hbar_cd : ContDiff ℝ (∞ : WithTop ℕ∞) bar := by
    have hsq_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => sqNorm4 (z - q)) := by
      have hsub : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => z - q) :=
        contDiff_id.sub contDiff_const
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => (Lx1 (z - q)) ^ 2) :=
        (Lx1.contDiff.comp hsub).pow 2
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => (Ly1 (z - q)) ^ 2) :=
        (Ly1.contDiff.comp hsub).pow 2
      have h3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => (Lx2 (z - q)) ^ 2) :=
        (Lx2.contDiff.comp hsub).pow 2
      have h4 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ × ℂ => (Ly2 (z - q)) ^ 2) :=
        (Ly2.contDiff.comp hsub).pow 2
      have heq : (fun z : ℂ × ℂ => sqNorm4 (z - q)) =
          (fun z : ℂ × ℂ => ((Lx1 (z - q)) ^ 2 + (Ly1 (z - q)) ^ 2) + ((Lx2 (z - q)) ^ 2 + (Ly2 (z - q)) ^ 2)) := by
        funext z; simp [sqNorm4, Lx1, Ly1, Lx2, Ly2]; ring
      rw [heq]
      exact (h1.add h2).add (h3.add h4)
    exact (Real.contDiff_exp.comp (contDiff_const.mul hsq_cd)).sub contDiff_const
  have hW_cd : ContDiff ℝ (∞ : WithTop ℕ∞) W := hG.add (contDiff_const.mul hbar_cd)
  have hWz0 : W z₀ = G z₀ := by simp [W, bar, hdist]
  have hK_ne : K.Nonempty := ⟨z₀, by rw [hdist]; nlinarith, hdist.le⟩
  obtain ⟨z_star, hz_star, hW_max⟩ := hK_compact.exists_isMaxOn hK_ne hW_cd.continuous.continuousOn
  have hW_le_z0 : ∀ z ∈ K, W z ≤ W z₀ := by
    intro z hz
    have h1 : W z ≤ W z_star := hW_max hz
    -- Show z_star must be on the outer sphere sqNorm4 (z_star - q) = r²
    by_cases hout : sqNorm4 (z_star - q) = r ^ 2
    · have hWstar : W z_star = G z_star := by simp [W, bar, hout]
      linarith [hmax z_star, hWz0]
    · exfalso
      by_cases hin : sqNorm4 (z_star - q) = (r / 2) ^ 2
      · have hGz : G z_star ≤ G z_in := hmax_in hin
        let d : ℝ := Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)
        have hd_ne : d ≠ 0 := hbar_in.ne'
        have hbar_val : bar z_star = d := by simp [bar, hin, d]
        have hWstar : W z_star = G z_star + (G z₀ - G z_in) / 2 := by
          rw [show W z_star = G z_star + ε * bar z_star from rfl, hbar_val]
          change G z_star + ((G z₀ - G z_in) / (2 * d)) * d = G z_star + (G z₀ - G z_in) / 2
          field_simp [hd_ne]
        have hWz0_le : W z₀ ≤ W z_star := hW_max ⟨by rw [hdist]; nlinarith, hdist.le⟩
        linarith
      · -- Interior point of K: (r/2)² < sqNorm4 (z_star - q) < r²
        have hgt_in : (r / 2) ^ 2 < sqNorm4 (z_star - q) := lt_of_le_of_ne hz_star.1 (Ne.symm hin)
        have hlt_out : sqNorm4 (z_star - q) < r ^ 2 := lt_of_le_of_ne hz_star.2 hout
        have hopen_int : IsOpen {w : ℂ × ℂ | (r / 2) ^ 2 < sqNorm4 (w - q) ∧ sqNorm4 (w - q) < r ^ 2} :=
          (isOpen_lt continuous_const hcont_sq).inter (isOpen_lt hcont_sq continuous_const)
        have hloc_W : IsLocalMax W z_star := by
          rw [IsLocalMax, IsMaxFilter, Filter.eventually_iff_exists_mem]
          refine ⟨{w : ℂ × ℂ | (r / 2) ^ 2 < sqNorm4 (w - q) ∧ sqNorm4 (w - q) < r ^ 2},
            hopen_int.mem_nhds ⟨hgt_in, hlt_out⟩, fun w hw => hW_max ⟨hw.1.le, hw.2.le⟩⟩
        have hlap_le := (complex_hess_at_localMax hW_cd hloc_W).1
        have hlap_W : lap4 W z_star = lap4 G z_star + ε * lap4 bar z_star := by
          simp only [lap4, W]
          rw [dirDeriv2_add hG (contDiff_const.mul hbar_cd),
              dirDeriv2_add hG (contDiff_const.mul hbar_cd),
              dirDeriv2_add hG (contDiff_const.mul hbar_cd),
              dirDeriv2_add hG (contDiff_const.mul hbar_cd),
              dirDeriv2_const_mul hbar_cd, dirDeriv2_const_mul hbar_cd,
              dirDeriv2_const_mul hbar_cd, dirDeriv2_const_mul hbar_cd]
          ring
        have hlap_bar : 0 < lap4 bar z_star := by
          rw [lap4_exp_barrier q α r z_star]
          apply mul_pos _ (Real.exp_pos _)
          have hαr : α * r ^ 2 = 9 := by simp only [α]; field_simp [hr.ne']
          have h1 : 4 * α ^ 2 * (r / 2) ^ 2 = 9 * α := by
            calc 4 * α ^ 2 * (r / 2) ^ 2 = α * (α * r ^ 2) := by ring
              _ = α * 9 := by rw [hαr]
              _ = 9 * α := by ring
          nlinarith [sq_pos_of_pos hα_pos]
        have hlap_G := hsubh z_star hlt_out
        nlinarith
  -- Compute right derivative of t ↦ W (z₀ + t • (q - z₀)) at t = 0
  let v := q - z₀
  let ψ : ℝ → ℝ := fun t => W (z₀ + t • v)
  have hψ_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), z₀ + t • v ∈ K := by
    intro t ht
    have hsub : z₀ + t • v - q = (1 - t) • (z₀ - q) := by
      simp only [v]; module
    have hsq : sqNorm4 (z₀ + t • v - q) = (1 - t) ^ 2 * r ^ 2 := by
      rw [hsub, ← hdist]
      simp only [sqNorm4, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have ht1 : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have ht2 : 1 - t ≤ 1 := by linarith [ht.1]
    have hsq1 : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
    have hsq2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hsq]; nlinarith [sq_pos_of_pos hr]
    · rw [hsq]; nlinarith [sq_pos_of_pos hr]
  have hψ_deriv : HasDerivAt ψ (2 * ε * α * r ^ 2 * Real.exp (-α * r ^ 2)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    have hdG : HasDerivAt (fun t : ℝ => G (z₀ + t • v)) 0 0 := by
      have hfG : HasFDerivAt G (fderiv ℝ G z₀) (z₀ + (0 : ℝ) • v) := by
        simpa using (hG.differentiable (by simp) z₀).hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => G (z₀ + t • v)) (fderiv ℝ G z₀ v) 0 :=
        hfG.comp_hasDerivAt 0 hline
      exact hcomp.congr_deriv (by simp [hgrad0])
    have hsq_eq : ∀ t : ℝ, sqNorm4 (z₀ + t • v - q) = (1 - t) ^ 2 * r ^ 2 := by
      intro t
      have hsub : z₀ + t • v - q = (1 - t) • (z₀ - q) := by simp only [v]; module
      rw [hsub, ← hdist]
      simp only [sqNorm4, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hdbar : HasDerivAt (fun t : ℝ => bar (z₀ + t • v))
        (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)) 0 := by
      have heq : (fun t : ℝ => bar (z₀ + t • v)) =
          (fun t : ℝ => Real.exp (-α * ((1 - t) ^ 2 * r ^ 2)) - Real.exp (-α * r ^ 2)) := by
        funext t; dsimp only [bar]; rw [hsq_eq t]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
      have h2 := ((h1.fun_pow 2).mul_const (r ^ 2)).const_mul (-α)
      refine (h2.exp.sub_const _).congr_deriv ?_
      simp only [sub_zero, one_pow, one_mul, Nat.cast_ofNat]
      ring
    refine (hdG.fun_add (hdbar.const_mul ε)).congr_deriv ?_
    ring
  have hpos_d : 0 < 2 * ε * α * r ^ 2 * Real.exp (-α * r ^ 2) := by
    have := Real.exp_pos (-α * r ^ 2)
    positivity
  have hlim : Filter.Tendsto (fun t : ℝ => (ψ t - ψ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * ε * α * r ^ 2 * Real.exp (-α * r ^ 2))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx))
    exact h0.congr (fun t => by simp [div_eq_inv_mul])
  have hev := hlim.eventually (Ioi_mem_nhds hpos_d)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let t0 := min (δ / 2) (1 / 2)
  have ht0_pos : 0 < t0 := lt_min (half_pos hδ) (by norm_num)
  have ht0_ball : t0 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
    linarith [min_le_left (δ / 2) (1 / 2)]
  have hgt0 : 0 < (ψ t0 - ψ 0) / t0 := hδ_prop ⟨ht0_ball, ht0_pos⟩
  rw [div_pos_iff_of_pos_right ht0_pos] at hgt0
  have hle0 : ψ t0 ≤ ψ 0 := by
    have hmem := hψ_mem t0 ⟨ht0_pos.le, min_le_right _ _⟩
    simpa [ψ] using hW_le_z0 _ hmem
  linarith

/-! ### Part 5: Putting everything together to refute `OMA.S_mo_40670.main` -/

private lemma lap4_pos_on_U_neg {G : ℂ × ℂ → ℝ} (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hper : ∀ z w, proj z = proj w → G z = G w)
    (hdet : ∀ z, hess11 G z * hess22 G z - (hess12Re G z ^ 2 + hess12Im G z ^ 2) =
      -(3 / 64) * D z.1.re z.2.re)
    (href : 0 < lap4 G ((Real.pi : ℂ), (0 : ℂ))) :
    ∀ z : ℂ × ℂ, D z.1.re z.2.re < 0 → 0 < lap4 G z := by
  have hlap_cont : Continuous (lap4 G) := by
    have h2 : ∀ a b, Continuous (dirDeriv2 G a b) := fun a b => by
      have hd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => fderiv ℝ G w a) :=
        (contDiff_fderiv_inf hG).clm_apply contDiff_const
      exact (contDiff_fderiv_inf hd1).continuous.clm_apply continuous_const
    exact (((h2 eX1 eX1).add (h2 eY1 eY1)).add (h2 eX2 eX2)).add (h2 eY2 eY2)
  have hlap_ne : ∀ z : ℂ × ℂ, D z.1.re z.2.re < 0 → lap4 G z ≠ 0 := by
    intro z hDz hzero
    have hsum : hess11 G z + hess22 G z = 0 := by
      rw [lap4_eq_four_trace] at hzero; linarith
    have hprod : 0 < hess11 G z * hess22 G z := by
      have hd := hdet z
      nlinarith [sq_nonneg (hess12Re G z), sq_nonneg (hess12Im G z)]
    have h22 : hess22 G z = -hess11 G z := by linarith
    rw [h22] at hprod
    nlinarith [sq_nonneg (hess11 G z)]
  have hlap_per : ∀ z w, proj z = proj w → lap4 G z = lap4 G w := by
    intro z w hzw
    have h1 := congr_arg (fun p : T4 => p.1.1) hzw
    have h2 := congr_arg (fun p : T4 => p.1.2) hzw
    have h3 := congr_arg (fun p : T4 => p.2.1) hzw
    have h4 := congr_arg (fun p : T4 => p.2.2) hzw
    simp only [proj] at h1 h2 h3 h4
    have hshift : ∀ u : ℂ × ℂ, G (u + (w - z)) = G u := by
      intro u
      apply hper
      have hcoord : ∀ a b c : ℝ, (a : S1) = (b : S1) → ((c + (b - a) : ℝ) : S1) = (c : S1) := by
        intro a b c hab
        rw [coe_S1_eq_iff] at hab ⊢
        obtain ⟨k, hk⟩ := hab
        exact ⟨-k, by push_cast; linarith⟩
      exact Prod.ext
        (Prod.ext (hcoord _ _ _ h1) (hcoord _ _ _ h2))
        (Prod.ext (hcoord _ _ _ h3) (hcoord _ _ _ h4))
    have hd_shift : ∀ a b, dirDeriv2 G a b w = dirDeriv2 G a b z := by
      intro a b
      have hfd1 : ∀ u, fderiv ℝ G (u + (w - z)) a = fderiv ℝ G u a := by
        intro u
        have hc : HasFDerivAt (fun x => G (x + (w - z))) (fderiv ℝ G (u + (w - z))) u := by
          have h := (hG.differentiable (by simp) (u + (w - z))).hasFDerivAt.comp u
            ((hasFDerivAt_id u).add_const (w - z))
          exact h.congr_fderiv (ContinuousLinearMap.comp_id _)
        have hc2 : HasFDerivAt (fun x => G (x + (w - z))) (fderiv ℝ G u) u := by
          have heq : (fun x => G (x + (w - z))) = G := funext hshift
          rw [heq]; exact (hG.differentiable (by simp) u).hasFDerivAt
        rw [hc.unique hc2]
      have hd2 : HasFDerivAt (fun u => fderiv ℝ G (u + (w - z)) a)
          (fderiv ℝ (fun x => fderiv ℝ G x a) (z + (w - z))) z := by
        have hdf : DifferentiableAt ℝ (fun x => fderiv ℝ G x a) (z + (w - z)) :=
          ((contDiff_fderiv_inf hG).differentiable (by simp) _).clm_apply (differentiableAt_const a)
        have h := hdf.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (w - z))
        exact h.congr_fderiv (ContinuousLinearMap.comp_id _)
      have hd2' : HasFDerivAt (fun u => fderiv ℝ G (u + (w - z)) a)
          (fderiv ℝ (fun x => fderiv ℝ G x a) z) z := by
        have heq : (fun u => fderiv ℝ G (u + (w - z)) a) = (fun u => fderiv ℝ G u a) := funext hfd1
        rw [heq]
        exact (((contDiff_fderiv_inf hG).differentiable (by simp) z).clm_apply (differentiableAt_const a)).hasFDerivAt
      have heq_fd := hd2.unique hd2'
      have hzw_add : z + (w - z) = w := add_sub_cancel z w
      rw [hzw_add] at heq_fd
      exact congr_arg (fun L => L b) heq_fd
    simp [lap4, hd_shift]
  -- Helper: if continuous γ : [0,1] → ℂ×ℂ lies in U_neg and lap4 G (γ 1) > 0, then lap4 G (γ 0) > 0
  have hpath : ∀ γ : ℝ → ℂ × ℂ, ContinuousOn γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, D (γ t).1.re (γ t).2.re < 0) →
      0 < lap4 G (γ 1) → 0 < lap4 G (γ 0) := by
    intro γ hγc hγD h1
    by_contra hle
    push Not at hle
    have h0 : lap4 G (γ 0) < 0 := lt_of_le_of_ne hle (hlap_ne _ (hγD 0 ⟨le_rfl, zero_le_one⟩))
    have hcont : ContinuousOn (fun t => lap4 G (γ t)) (Set.Icc 0 1) :=
      hlap_cont.comp_continuousOn hγc
    have h0mem : (0 : ℝ) ∈ Set.Icc (lap4 G (γ 0)) (lap4 G (γ 1)) := ⟨h0.le, h1.le⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hcont h0mem
    exact hlap_ne _ (hγD t ht) htz
  intro z hDz
  -- Shift z.2.re by 2πk into [-π, π]
  let k : ℤ := ⌊(z.2.re + Real.pi) / (2 * Real.pi)⌋
  let x2' : ℝ := z.2.re - k * (2 * Real.pi)
  have hx2'_mem : x2' ∈ Set.Icc (-Real.pi) Real.pi := by
    have h1 := Int.floor_le ((z.2.re + Real.pi) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((z.2.re + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    exact ⟨by linarith, by linarith⟩
  let z' : ℂ × ℂ := (z.1, ⟨x2', z.2.im⟩)
  have hproj_z : proj z = proj z' := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [proj, z']
    rw [coe_S1_eq_iff]
    exact ⟨-k, by dsimp only [x2']; push_cast; ring⟩
  rw [hlap_per z z' hproj_z]
  have hDz' : D z.1.re x2' < 0 := by
    have hcos : Real.cos x2' = Real.cos z.2.re := by
      have : x2' = z.2.re + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [x2']; push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    simpa [D, hcos] using hDz
  -- Path 2: curve β_± from (x₁, 0, ±arccos(mD x₁), 0) to (π, 0, 0, 0)
  have hspine : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      0 < lap4 G ((z.1.re : ℂ), ((s * Real.arccos (mD z.1.re) : ℝ) : ℂ)) := by
    intro s hs
    let β : ℝ → ℂ × ℂ := fun t =>
      (((1 - t) * z.1.re + t * Real.pi : ℝ), ((s * Real.arccos (mD ((1 - t) * z.1.re + t * Real.pi)) : ℝ) : ℂ))
    have hβ0 : β 0 = ((z.1.re : ℂ), ((s * Real.arccos (mD z.1.re) : ℝ) : ℂ)) := by simp [β]
    have hβ1 : β 1 = ((Real.pi : ℂ), (0 : ℂ)) := by
      have hm : mD Real.pi = 1 := by simp [mD]; norm_num
      simp [β, hm]
    rw [← hβ0]
    apply hpath β
    · have hlin : Continuous (fun t : ℝ => (1 - t) * z.1.re + t * Real.pi) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
      have hm_cont : Continuous mD :=
        (Real.continuous_cos.neg).mul ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const)
      exact ((Complex.continuous_ofReal.comp hlin).prodMk
        (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_arccos.comp (hm_cont.comp hlin))))).continuousOn
    · intro t _
      let ξ := (1 - t) * z.1.re + t * Real.pi
      have hcos_b : Real.cos (s * Real.arccos (mD ξ)) = mD ξ := by
        rcases hs with rfl | rfl
        · simpa using Real.cos_arccos (mD_mem_Icc ξ).1 (mD_mem_Icc ξ).2
        · simpa [Real.cos_neg] using Real.cos_arccos (mD_mem_Icc ξ).1 (mD_mem_Icc ξ).2
      change D ξ (s * Real.arccos (mD ξ)) < 0
      rw [D_sq_form, hcos_b, sub_self, zero_pow two_ne_zero]
      linarith [rad_pos ξ]
    · rw [hβ1]; exact href
  -- Path 1: linear segment from z' to (z.1.re, 0, ±arccos(mD z.1.re), 0)
  by_cases hx2_nonneg : 0 ≤ x2'
  · let x2_star := Real.arccos (mD z.1.re)
    let γ : ℝ → ℂ × ℂ := fun t =>
      (⟨z.1.re, (1 - t) * z.1.im⟩, ⟨(1 - t) * x2' + t * x2_star, (1 - t) * z.2.im⟩)
    have hγ0 : γ 0 = z' := by apply Prod.ext <;> apply Complex.ext <;> simp [γ, z']
    have hγ1 : γ 1 = ((z.1.re : ℂ), ((1 * Real.arccos (mD z.1.re) : ℝ) : ℂ)) := by
      apply Prod.ext <;> apply Complex.ext <;> simp [γ, x2_star]
    rw [← hγ0]
    apply hpath γ
    · have h1 : Continuous (fun t : ℝ => (⟨z.1.re, (1 - t) * z.1.im⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk ((continuous_const.sub continuous_id).mul continuous_const))
      have h2 : Continuous (fun t : ℝ => (⟨(1 - t) * x2' + t * x2_star, (1 - t) * z.2.im⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)).prodMk ((continuous_const.sub continuous_id).mul continuous_const))
      exact (h1.prodMk h2).continuousOn
    · intro t ht
      let u := (1 - t) * x2' + t * x2_star
      have hu_mem : u ∈ Set.Icc 0 Real.pi := by
        have hst : x2_star ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        exact ⟨by nlinarith [ht.1, ht.2, hx2_nonneg, hst.1], by nlinarith [ht.1, ht.2, hx2'_mem.2, hst.2]⟩
      have hcos_star : Real.cos x2_star = mD z.1.re :=
        Real.cos_arccos (mD_mem_Icc z.1.re).1 (mD_mem_Icc z.1.re).2
      have hsq_le : (Real.cos u - mD z.1.re) ^ 2 ≤ (Real.cos x2' - mD z.1.re) ^ 2 := by
        have hst : x2_star ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hx2_pi : x2' ∈ Set.Icc 0 Real.pi := ⟨hx2_nonneg, hx2'_mem.2⟩
        rcases le_total x2' x2_star with hle | hle
        · have h1 : x2' ≤ u := by nlinarith [ht.1, ht.2]
          have h2 : u ≤ x2_star := by nlinarith [ht.1, ht.2]
          have hc1 := Real.strictAntiOn_cos.antitoneOn hx2_pi hu_mem h1
          have hc2 := Real.strictAntiOn_cos.antitoneOn hu_mem hst h2
          rw [hcos_star] at hc2
          nlinarith
        · have h1 : x2_star ≤ u := by nlinarith [ht.1, ht.2]
          have h2 : u ≤ x2' := by nlinarith [ht.1, ht.2]
          have hc1 := Real.strictAntiOn_cos.antitoneOn hst hu_mem h1
          have hc2 := Real.strictAntiOn_cos.antitoneOn hu_mem hx2_pi h2
          rw [hcos_star] at hc1
          nlinarith
      change D z.1.re u < 0
      rw [D_sq_form]
      rw [D_sq_form] at hDz'
      linarith
    · rw [hγ1]; exact hspine 1 (Or.inl rfl)
  · push Not at hx2_nonneg
    let x2_star := -Real.arccos (mD z.1.re)
    let γ : ℝ → ℂ × ℂ := fun t =>
      (⟨z.1.re, (1 - t) * z.1.im⟩, ⟨(1 - t) * x2' + t * x2_star, (1 - t) * z.2.im⟩)
    have hγ0 : γ 0 = z' := by apply Prod.ext <;> apply Complex.ext <;> simp [γ, z']
    have hγ1 : γ 1 = ((z.1.re : ℂ), (((-1 : ℝ) * Real.arccos (mD z.1.re) : ℝ) : ℂ)) := by
      apply Prod.ext <;> apply Complex.ext <;> simp [γ, x2_star]
    rw [← hγ0]
    apply hpath γ
    · have h1 : Continuous (fun t : ℝ => (⟨z.1.re, (1 - t) * z.1.im⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk ((continuous_const.sub continuous_id).mul continuous_const))
      have h2 : Continuous (fun t : ℝ => (⟨(1 - t) * x2' + t * x2_star, (1 - t) * z.2.im⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)).prodMk ((continuous_const.sub continuous_id).mul continuous_const))
      exact (h1.prodMk h2).continuousOn
    · intro t ht
      let u := (1 - t) * x2' + t * x2_star
      have hst_neg : -x2_star ∈ Set.Icc 0 Real.pi := by
        simp only [x2_star, neg_neg]
        exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hu_neg : -u ∈ Set.Icc 0 Real.pi := by
        exact ⟨by nlinarith [ht.1, ht.2, hx2_nonneg, hst_neg.1],
               by nlinarith [ht.1, ht.2, hx2'_mem.1, hst_neg.2]⟩
      have hx2_neg : -x2' ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hx2'_mem.1]⟩
      have hcos_star : Real.cos (-x2_star) = mD z.1.re := by
        simpa [x2_star] using Real.cos_arccos (mD_mem_Icc z.1.re).1 (mD_mem_Icc z.1.re).2
      have hsq_le : (Real.cos u - mD z.1.re) ^ 2 ≤ (Real.cos x2' - mD z.1.re) ^ 2 := by
        rw [← Real.cos_neg u, ← Real.cos_neg x2']
        rcases le_total (-x2') (-x2_star) with hle | hle
        · have h1 : -x2' ≤ -u := by nlinarith [ht.1, ht.2]
          have h2 : -u ≤ -x2_star := by nlinarith [ht.1, ht.2]
          have hc1 := Real.strictAntiOn_cos.antitoneOn hx2_neg hu_neg h1
          have hc2 := Real.strictAntiOn_cos.antitoneOn hu_neg hst_neg h2
          rw [hcos_star] at hc2
          nlinarith
        · have h1 : -x2_star ≤ -u := by nlinarith [ht.1, ht.2]
          have h2 : -u ≤ -x2' := by nlinarith [ht.1, ht.2]
          have hc1 := Real.strictAntiOn_cos.antitoneOn hst_neg hu_neg h1
          have hc2 := Real.strictAntiOn_cos.antitoneOn hu_neg hx2_neg h2
          rw [hcos_star] at hc1
          nlinarith
      change D z.1.re u < 0
      rw [D_sq_form]
      rw [D_sq_form] at hDz'
      linarith
    · rw [hγ1]; exact hspine (-1) (Or.inr rfl)

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_40670.main) := by
  intro hmain
  obtain ⟨ρ, hρ_smooth, hρ_pde⟩ := hmain T4 σT4 isSmooth_σT4
  let R : ℂ × ℂ → ℝ := fun z => ρ (proj z)
  have hR_cd : ContDiff ℝ (∞ : WithTop ℕ∞) R := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    have hchart : torusChart z₀ ∈ atlas (ℂ × ℂ) T4 := ⟨z₀, rfl⟩
    have hcdOn := hρ_smooth (torusChart z₀) hchart
    have hcdAt := hcdOn.contDiffAt ((torusChart z₀).open_target.mem_nhds (mem_torusChart_target z₀))
    have heq : ρ ∘ (torusChart z₀).symm = R := by
      funext w; simp [R, torusChart_symm_apply]
    rwa [heq] at hcdAt
  have hR_pde : ∀ z : ℂ × ℂ,
      ddbarWedge R R z + ddbarWedge R S z + ddbarWedge S S z = 0 := by
    intro z
    have hchart : torusChart z ∈ atlas (ℂ × ℂ) T4 := ⟨z, rfl⟩
    have hpde := hρ_pde (torusChart z) hchart z (mem_torusChart_target z)
    have h1 : ρ ∘ (torusChart z).symm = R := by
      funext w; simp [R, torusChart_symm_apply]
    have h2 : σT4 ∘ (torusChart z).symm = S := by
      funext w; simp [S, torusChart_symm_apply, σT4_proj]
    rwa [h1, h2] at hpde
  let F : ℂ × ℂ → ℝ := fun z => R z + (1 / 2) * S z
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := hR_cd.add (contDiff_const.mul contDiff_S)
  have hF_det : ∀ z : ℂ × ℂ,
      hess11 F z * hess22 F z - (hess12Re F z ^ 2 + hess12Im F z ^ 2) =
        -(3 / 64) * D z.1.re z.2.re := by
    intro z
    have hh11 : hess11 F z = hess11 R z + (1 / 2) * hess11 S z := by
      simp only [hess11, F]
      rw [dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_const_mul contDiff_S, dirDeriv2_const_mul contDiff_S]
      ring
    have hh22 : hess22 F z = hess22 R z + (1 / 2) * hess22 S z := by
      simp only [hess22, F]
      rw [dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_const_mul contDiff_S, dirDeriv2_const_mul contDiff_S]
      ring
    have hh12r : hess12Re F z = hess12Re R z + (1 / 2) * hess12Re S z := by
      simp only [hess12Re, F]
      rw [dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_const_mul contDiff_S, dirDeriv2_const_mul contDiff_S]
      ring
    have hh12i : hess12Im F z = hess12Im R z + (1 / 2) * hess12Im S z := by
      simp only [hess12Im, F]
      rw [dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_add hR_cd (contDiff_const.mul contDiff_S),
          dirDeriv2_const_mul contDiff_S, dirDeriv2_const_mul contDiff_S]
      ring
    have hcomp : ddbarWedge F F z + (3 / 4) * ddbarWedge S S z =
        ddbarWedge R R z + ddbarWedge R S z + ddbarWedge S S z := by
      simp only [ddbarWedge, hh11, hh22, hh12r, hh12i]
      ring
    have h0 := hR_pde z
    rw [← hcomp, ddbarWedge_S_S z] at h0
    simp only [ddbarWedge] at h0
    linarith
  have hF_per : ∀ z w, proj z = proj w → F z = F w := by
    intro z w hzw
    simp only [F, R, hzw, S_periodic hzw]
  -- At p_ref = (π, 0), D(π, 0) = -1 < 0, so lap4 F p_ref ≠ 0
  have hD_ref : D Real.pi 0 = -1 := by simp [D]; norm_num
  have hlap_ref_ne : lap4 F ((Real.pi : ℂ), (0 : ℂ)) ≠ 0 := by
    intro h0
    have hsum : hess11 F ((Real.pi : ℂ), (0 : ℂ)) + hess22 F ((Real.pi : ℂ), (0 : ℂ)) = 0 := by
      rw [lap4_eq_four_trace] at h0; linarith
    have hd := hF_det ((Real.pi : ℂ), (0 : ℂ))
    simp only [Complex.ofReal_re, Complex.zero_re, hD_ref] at hd
    have h22 : hess22 F ((Real.pi : ℂ), (0 : ℂ)) = -hess11 F ((Real.pi : ℂ), (0 : ℂ)) := by linarith
    rw [h22] at hd
    nlinarith [sq_nonneg (hess11 F ((Real.pi : ℂ), (0 : ℂ))),
      sq_nonneg (hess12Re F ((Real.pi : ℂ), (0 : ℂ))),
      sq_nonneg (hess12Im F ((Real.pi : ℂ), (0 : ℂ)))]
  -- Choose sign so G = ±F has lap4 G (π, 0) > 0
  have hexG : ∃ G : ℂ × ℂ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) G ∧
      (∀ z w, proj z = proj w → G z = G w) ∧
      (∀ z, hess11 G z * hess22 G z - (hess12Re G z ^ 2 + hess12Im G z ^ 2) =
        -(3 / 64) * D z.1.re z.2.re) ∧
      0 < lap4 G ((Real.pi : ℂ), (0 : ℂ)) := by
    rcases lt_or_gt_of_ne hlap_ref_ne with hneg | hpos
    · refine ⟨fun z => -F z, hF_cd.neg, fun z w h => by simp [hF_per z w h], ?_, ?_⟩
      · intro z
        simp only [hess11, hess22, hess12Re, hess12Im, dirDeriv2_neg hF_cd]
        have := hF_det z
        simp only [hess11, hess22, hess12Re, hess12Im] at this
        linarith
      · simp only [lap4, dirDeriv2_neg hF_cd]
        simp only [lap4] at hneg
        linarith
    · exact ⟨F, hF_cd, hF_per, hF_det, hpos⟩
  obtain ⟨G, hG_cd, hG_per, hG_det, hG_ref⟩ := hexG
  have hG_subh : ∀ z : ℂ × ℂ, D z.1.re z.2.re < 0 → 0 < lap4 G z :=
    lap4_pos_on_U_neg hG_cd hG_per hG_det hG_ref
  -- G descends to a continuous function on compact T4, so G attains a global maximum at some z₀
  let gT4 : T4 → ℝ := fun p => G (Classical.choose (proj_surjective p))
  have hgT4_proj : ∀ z, gT4 (proj z) = G z := fun z =>
    hG_per _ _ (Classical.choose_spec (proj_surjective (proj z)))
  have hgT4_cont : Continuous gT4 := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨z, rfl⟩ := proj_surjective p
    have hcont_at : ContinuousAt (gT4 ∘ (torusChart z).symm) (torusChart z (proj z)) := by
      rw [torusChart_proj_self z]
      have heq : gT4 ∘ (torusChart z).symm = G := by
        funext w; simp [torusChart_symm_apply, hgT4_proj]
      rw [heq]; exact hG_cd.continuous.continuousAt
    have hchart_c : ContinuousAt (torusChart z) (proj z) :=
      (torusChart z).continuousOn.continuousAt
        ((torusChart z).open_source.mem_nhds (proj_mem_torusChart_source z))
    have hcomp := hcont_at.comp hchart_c
    refine hcomp.congr ?_
    filter_upwards [(torusChart z).open_source.mem_nhds (proj_mem_torusChart_source z)] with q hq
    simp only [Function.comp_apply, (torusChart z).left_inv hq]
  obtain ⟨p₀, _, hp₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hgT4_cont.continuousOn
  obtain ⟨z₀, rfl⟩ := proj_surjective p₀
  have hz₀_max : ∀ z : ℂ × ℂ, G z ≤ G z₀ := by
    intro z
    rw [← hgT4_proj z, ← hgT4_proj z₀]
    exact hp₀_max (Set.mem_univ _)
  have hloc₀ : IsLocalMax G z₀ := Filter.Eventually.of_forall hz₀_max
  obtain ⟨hlap₀, hdet₀⟩ := complex_hess_at_localMax hG_cd hloc₀
  have hD₀_le : D z₀.1.re z₀.2.re ≤ 0 := by
    have := hG_det z₀
    linarith
  have hD₀_eq : D z₀.1.re z₀.2.re = 0 := by
    by_contra hne
    have hlt : D z₀.1.re z₀.2.re < 0 := lt_of_le_of_ne hD₀_le hne
    linarith [hG_subh z₀ hlt]
  -- Construct an explicit 4D Euclidean ball B_r(q) ⊆ {D < 0} touching z₀
  let gx := dD_dx1 z₀.1.re z₀.2.re
  let gy := dD_dx2 z₀.1.re z₀.2.re
  have hgrad_pos : 0 < gx ^ 2 + gy ^ 2 := gradD_ne_zero_of_D_eq_zero hD₀_eq
  let L := Real.sqrt (gx ^ 2 + gy ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hgrad_pos
  have hL_sq : L ^ 2 = gx ^ 2 + gy ^ 2 := Real.sq_sqrt hgrad_pos.le
  let v : ℂ × ℂ := (((-gx / L : ℝ) : ℂ), ((-gy / L : ℝ) : ℂ))
  have hv_sq : sqNorm4 v = 1 := by
    simp only [sqNorm4, v, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hL_pos.ne']
    linarith [hL_sq]
  let r : ℝ := L / 200
  have hr_pos : 0 < r := by positivity
  let q : ℂ × ℂ := z₀ + r • v
  have hdist₀ : sqNorm4 (z₀ - q) = r ^ 2 := by
    have hsub : z₀ - q = (-r) • v := by simp only [q]; module
    rw [hsub]
    simp only [sqNorm4, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have : ((-r) * v.1.re) ^ 2 + ((-r) * v.1.im) ^ 2 + ((-r) * v.2.re) ^ 2 + ((-r) * v.2.im) ^ 2 =
        r ^ 2 * sqNorm4 v := by simp only [sqNorm4]; ring
    rw [this, hv_sq, mul_one]
  have hball_sub : ∀ z : ℂ × ℂ, sqNorm4 (z - q) < r ^ 2 → 0 < lap4 G z := by
    intro z hz
    apply hG_subh z
    let h := z - z₀
    have hsq_pos : 0 < sqNorm4 h := by
      by_contra hle
      push Not at hle
      have h0 : sqNorm4 h = 0 := le_antisymm hle (sqNorm4_nonneg h)
      have hz0 : z = z₀ := sub_eq_zero.mp (sqNorm4_eq_zero.mp h0)
      rw [hz0, hdist₀] at hz
      exact lt_irrefl _ hz
    have hzq : z - q = h - r • v := by simp only [h, q]; abel
    have hexpand : sqNorm4 (h - r • v) =
        sqNorm4 h - 2 * r * (h.1.re * (-gx / L) + h.2.re * (-gy / L)) + r ^ 2 := by
      have : sqNorm4 (h - r • v) =
          sqNorm4 h - 2 * r * (h.1.re * v.1.re + h.1.im * v.1.im + h.2.re * v.2.re + h.2.im * v.2.im) +
            r ^ 2 * sqNorm4 v := by
        simp only [sqNorm4, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [this, hv_sq, mul_one]
      simp [v]
    rw [hzq, hexpand] at hz
    have hdot : gx * h.1.re + gy * h.2.re < -(L / (2 * r)) * sqNorm4 h := by
      have h1 : sqNorm4 h < 2 * r * (-(gx * h.1.re + gy * h.2.re) / L) := by
        have hrew : h.1.re * (-gx / L) + h.2.re * (-gy / L) = -(gx * h.1.re + gy * h.2.re) / L := by ring
        rw [hrew] at hz
        linarith
      have h2 : L * sqNorm4 h < 2 * r * -(gx * h.1.re + gy * h.2.re) := by
        have hmul := mul_lt_mul_of_pos_left h1 hL_pos
        have hrhs : L * (2 * r * (-(gx * h.1.re + gy * h.2.re) / L)) =
            2 * r * -(gx * h.1.re + gy * h.2.re) := by field_simp [hL_pos.ne']
        linarith
      have h3 : (L / (2 * r)) * sqNorm4 h < -(gx * h.1.re + gy * h.2.re) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hLr : L / (2 * r) = 100 := by simp only [r]; field_simp [hL_pos.ne']; ring
    have htay := D_taylor_bound z₀.1.re z₀.2.re h.1.re h.2.re
    have hadd1 : z₀.1.re + h.1.re = z.1.re := by simp [h]
    have hadd2 : z₀.2.re + h.2.re = z.2.re := by simp [h]
    rw [hadd1, hadd2, hD₀_eq, zero_add] at htay
    have h12_le : h.1.re ^ 2 + h.2.re ^ 2 ≤ sqNorm4 h := by
      unfold sqNorm4; nlinarith [sq_nonneg h.1.im, sq_nonneg h.2.im]
    rw [hLr] at hdot
    change D z.1.re z.2.re < 0
    linarith
  exact hopf_contradiction hG_cd hr_pos hdist₀ hz₀_max hball_sub

end OMA.P_mo_40670

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40670.main) := OMA.P_mo_40670.disproof_main
