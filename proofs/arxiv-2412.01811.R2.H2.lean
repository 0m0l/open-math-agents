import OMAReductions.R_arxiv_2412_01811_R2
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Proof of `arxiv-2412.01811.R2.H2` (Bertini transverse hyperplane section theorem)

Given a nonconstant holomorphic map `f : C → X` from a compact connected Riemann surface `C`
to a compact connected complex manifold `X` with a very ample system `s : Fin d → LocalSection n X`
of sections of `L^m`, we construct `coeff : Fin d → ℂ` such that `h = combine s coeff` has a
finite zero locus `Z = {x : C | atPoint h (f x) = 0}` with nonvanishing differential at every
`x ∈ Z`.

## Proof outline
1. **Local holomorphic representation:** Around each `x₀ : C`, pulling back `f` and `s i` to
   `ℂ ≃ Coordinates 1` yields a holomorphic curve `φ : ℂ → Coordinates n` and holomorphic vector
   `g : ℂ → (Fin d → ℂ)` on an open neighborhood `V₀ ⊆ ℂ` of `z₀ = chartAt x₀ x₀ 0`. By the
   nonvanishing line-bundle cocycle `L`, for `y` near `x₀` we have `atPoint h (f y) = 0 ↔
   ∑ i, coeff i * g z i = 0`, and at any zero `y`, `mfderiv (h (f y) ∘ chartAt (f y) ∘ f) y = 0 ↔
   ∑ i, coeff i * deriv (fun w => g w i) z = 0`.
2. **Finiteness of critical points:** The set where `f` is locally constant is clopen in `C`
   (by `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), hence empty since `f` is
   nonconstant and `C` is connected. Thus `deriv φ` is not identically zero on any chart ball,
   so `Crit = {x : C | mfderiv f x = 0}` is closed and discrete in compact `C`, hence finite.
3. **Measure-zero bad coefficients:**
   - For each `x ∈ Crit`, `{coeff | atPoint (combine s coeff) (f x) = 0}` is a proper `ℝ`-subspace
     of `Fin d → ℂ` (since some `atPoint (s j) (f x) ≠ 0`), hence has Lebesgue measure zero.
   - For each `x₀ ∉ Crit`, very ampleness gives `j₁ ≠ j₂` with `det [[g_{j₁}, g_{j₂}], [g'_{j₁}, g'_{j₂}]] ≠ 0`
     on an open ball `B ∋ z₀`. Solving the 2×2 linear system by Cramer's rule expresses the bad
     coefficients over `B` as the image of the measure-zero set `{v | v j₁ ∈ B ∧ v j₂ = 0}` under
     a `ℂ`-differentiable (hence `ℝ`-differentiable) map `F : (Fin d → ℂ) → (Fin d → ℂ)`, which
     has measure zero by `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`.
   - Covering `C \ Crit` by countably many such neighborhoods (`TopologicalSpace.isOpen_iUnion_countable`)
     yields a measure-zero total bad set, so some `coeff : Fin d → ℂ` avoids it.
4. **Finiteness of `Z`:** For this `coeff`, `Z` is closed in compact `C`, and nonvanishing
   derivative at every `x ∈ Z` forces every `x ∈ Z` to be isolated, so `Z` is finite.
-/

namespace OMA.P_arxiv_2412_01811_R2_H2

open Set Filter Topology MeasureTheory OMA.S_arxiv_2412_01811
open scoped Manifold ContDiff BigOperators

/-! ### Part 1: Basic linear-equivalence and complex-differentiation helpers -/

private noncomputable def e1 : ℂ ≃L[ℂ] Coordinates 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

private lemma e1_apply (z : ℂ) (i : Fin 1) : e1 z i = z := rfl

private lemma e1_symm_apply (w : Coordinates 1) : e1.symm w = w 0 := rfl

private lemma e1_eq_self (w : Coordinates 1) : e1 (w 0) = w := by
  ext i; fin_cases i; rfl

private lemma hasDerivAt_isolated_zero {g : ℂ → ℂ} {z₀ c : ℂ}
    (hg : HasDerivAt g c z₀) (hg0 : g z₀ = 0) (hc : c ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hg
  have hlim : Tendsto (fun z => (z - z₀)⁻¹ * g z) (𝓝[≠] z₀) (𝓝 c) := by
    convert hg using 1
    ext z
    simp [slope_def_field, hg0, div_eq_inv_mul]
  have hne : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀)⁻¹ * g z ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds hc)
  filter_upwards [hne] with z hz hgz
  exact hz (by simp [hgz])

private lemma deriv_eq_zero_iff_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {z : ℂ} :
    deriv g z = 0 ↔ fderiv ℂ g z = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 : w = w • (1 : ℂ) := by simp
    have h2 : fderiv ℂ g z 1 = 0 := h
    rw [h1, map_smul, h2, smul_zero]
    rfl
  · intro h
    change fderiv ℂ g z 1 = 0
    rw [h]
    rfl

private lemma volume_ker_eval_eq_zero {d : ℕ} (v : Fin d → ℂ) (hv : v ≠ 0) :
    volume {c : Fin d → ℂ | ∑ i : Fin d, c i * v i = 0} = 0 := by
  let L : (Fin d → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun c => ∑ i : Fin d, c i * v i
      map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  have hne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    apply hv
    ext j
    have hmem : Pi.single j (1 : ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    have h0 : L (Pi.single j (1 : ℂ)) = 0 := hmem
    simpa [L, Pi.single_apply] using h0
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hne_top

private lemma volume_coord_zero_eq_zero {d : ℕ} (j : Fin d) :
    volume {v : Fin d → ℂ | v j = 0} = 0 := by
  have hne : (Pi.single j (1 : ℂ) : Fin d → ℂ) ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  have h := volume_ker_eval_eq_zero (Pi.single j (1 : ℂ)) hne
  convert h using 2
  ext v
  simp [Pi.single_apply]

/-! ### Part 2: 2×2 Cramer's rule measure-zero lemma -/

private lemma volume_bad_cramer_eq_zero {d : ℕ} {B : Set ℂ} (hB : IsOpen B)
    {g : ℂ → Fin d → ℂ} (hg : DifferentiableOn ℂ g B)
    {j₁ j₂ : Fin d} (hj : j₁ ≠ j₂)
    (hdet : ∀ z ∈ B,
      g z j₁ * deriv (fun w => g w j₂) z - g z j₂ * deriv (fun w => g w j₁) z ≠ 0) :
    volume {c : Fin d → ℂ | ∃ z ∈ B,
      (∑ i : Fin d, c i * g z i = 0) ∧
      (∑ i : Fin d, c i * deriv (fun w => g w i) z = 0)} = 0 := by
  let g' : ℂ → Fin d → ℂ := fun z i => deriv (fun w => g w i) z
  have hg_i : ∀ i : Fin d, DifferentiableOn ℂ (fun z => g z i) B := fun i =>
    (differentiableOn_pi.mp hg) i
  have hg'_i : ∀ i : Fin d, DifferentiableOn ℂ (fun z => g' z i) B := fun i => by
    have han : AnalyticOnNhd ℂ (fun z => g z i) B :=
      (Complex.analyticOnNhd_iff_differentiableOn hB).mpr (hg_i i)
    exact han.deriv.differentiableOn
  let rest : Finset (Fin d) := (Finset.univ.erase j₁).erase j₂
  have hj₁_not : j₁ ∉ rest := by simp [rest]
  have hj₂_not : j₂ ∉ rest := by simp [rest]
  have huniv : Finset.univ = insert j₁ (insert j₂ rest) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_erase, true_iff]
    by_cases h1 : i = j₁
    · exact Or.inl h1
    · by_cases h2 : i = j₂
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  let Δ : ℂ → ℂ := fun z => g z j₁ * g' z j₂ - g z j₂ * g' z j₁
  let R₁ : (Fin d → ℂ) → ℂ := fun v => - ∑ i ∈ rest, v i * g (v j₁) i
  let R₂ : (Fin d → ℂ) → ℂ := fun v => - ∑ i ∈ rest, v i * g' (v j₁) i
  let F : (Fin d → ℂ) → (Fin d → ℂ) := fun v i =>
    if i = j₁ then (R₁ v * g' (v j₁) j₂ - R₂ v * g (v j₁) j₂) / Δ (v j₁)
    else if i = j₂ then (g (v j₁) j₁ * R₂ v - g' (v j₁) j₁ * R₁ v) / Δ (v j₁)
    else v i
  let S : Set (Fin d → ℂ) := {v : Fin d → ℂ | v j₁ ∈ B ∧ v j₂ = 0}
  have hS_zero : volume S = 0 :=
    measure_mono_null (fun v hv => hv.2) (volume_coord_zero_eq_zero j₂)
  have hF_diffC : DifferentiableOn ℂ F S := by
    rw [differentiableOn_pi]
    intro i
    have hcoord : ∀ k : Fin d, DifferentiableOn ℂ (fun v : Fin d → ℂ => v k) S := fun k =>
      (differentiable_apply k).differentiableOn
    have hcomp_g : ∀ k : Fin d, DifferentiableOn ℂ (fun v : Fin d → ℂ => g (v j₁) k) S := fun k =>
      (hg_i k).comp (hcoord j₁) (fun v hv => hv.1)
    have hcomp_g' : ∀ k : Fin d, DifferentiableOn ℂ (fun v : Fin d → ℂ => g' (v j₁) k) S := fun k =>
      (hg'_i k).comp (hcoord j₁) (fun v hv => hv.1)
    have hR₁ : DifferentiableOn ℂ R₁ S := by
      refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun k _ => ?_)
      exact (hcoord k).mul (hcomp_g k)
    have hR₂ : DifferentiableOn ℂ R₂ S := by
      refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun k _ => ?_)
      exact (hcoord k).mul (hcomp_g' k)
    have hΔ : DifferentiableOn ℂ (fun v => Δ (v j₁)) S :=
      ((hcomp_g j₁).mul (hcomp_g' j₂)).sub ((hcomp_g j₂).mul (hcomp_g' j₁))
    have hΔ_ne : ∀ v ∈ S, Δ (v j₁) ≠ 0 := fun v hv => hdet (v j₁) hv.1
    by_cases h1 : i = j₁
    · simp only [F, h1, ↓reduceIte, div_eq_mul_inv]
      exact ((hR₁.fun_mul (hcomp_g' j₂)).fun_sub (hR₂.fun_mul (hcomp_g j₂))).fun_mul
        (hΔ.fun_inv hΔ_ne)
    · by_cases h2 : i = j₂
      · simp only [F, h2, hj.symm, ↓reduceIte, div_eq_mul_inv]
        exact (((hcomp_g j₁).fun_mul hR₂).fun_sub ((hcomp_g' j₁).fun_mul hR₁)).fun_mul
          (hΔ.fun_inv hΔ_ne)
      · simp only [F, h1, h2, ↓reduceIte]
        exact hcoord i
  have hF_diffR : DifferentiableOn ℝ F S := hF_diffC.restrictScalars ℝ
  have himg_zero : volume (F '' S) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hF_diffR hS_zero
  refine measure_mono_null ?_ himg_zero
  rintro c ⟨z, hzB, h1, h2⟩
  let v : Fin d → ℂ := Function.update (Function.update c j₁ z) j₂ 0
  have hvS : v ∈ S := by
    refine ⟨?_, ?_⟩
    · simp [v, hj]
      exact hzB
    · simp [v]
  refine ⟨v, hvS, ?_⟩
  have hv_j₁ : v j₁ = z := by simp [v, hj]
  have hv_rest : ∀ i ∈ rest, v i = c i := by
    intro i hi
    have hi₂ : i ≠ j₂ := (Finset.mem_erase.mp hi).1
    have hi₁ : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [v, hi₁, hi₂]
  have hsum1 : c j₁ * g z j₁ + c j₂ * g z j₂ = R₁ v := by
    have hsplit : ∑ i : Fin d, c i * g z i =
        c j₁ * g z j₁ + (c j₂ * g z j₂ + ∑ i ∈ rest, c i * g z i) := by
      rw [huniv, Finset.sum_insert (by simp [hj, hj₁_not]),
        Finset.sum_insert hj₂_not]
    have hR1eq : R₁ v = - ∑ i ∈ rest, c i * g z i := by
      dsimp only [R₁]
      rw [hv_j₁]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hv_rest i hi]
    rw [hsplit] at h1
    rw [hR1eq]
    linear_combination h1
  have hsum2 : c j₁ * g' z j₁ + c j₂ * g' z j₂ = R₂ v := by
    have hsplit : ∑ i : Fin d, c i * g' z i =
        c j₁ * g' z j₁ + (c j₂ * g' z j₂ + ∑ i ∈ rest, c i * g' z i) := by
      rw [huniv, Finset.sum_insert (by simp [hj, hj₁_not]),
        Finset.sum_insert hj₂_not]
    have hR2eq : R₂ v = - ∑ i ∈ rest, c i * g' z i := by
      dsimp only [R₂]
      rw [hv_j₁]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hv_rest i hi]
    rw [hsplit] at h2
    rw [hR2eq]
    linear_combination h2
  have hΔz : Δ z ≠ 0 := hdet z hzB
  ext i
  by_cases hi₁ : i = j₁
  · subst hi₁
    simp only [F, ↓reduceIte, hv_j₁]
    rw [div_eq_iff hΔz]
    dsimp only [Δ]
    linear_combination g' z j₂ * hsum1.symm - g z j₂ * hsum2.symm
  · by_cases hi₂ : i = j₂
    · subst hi₂
      simp only [F, hi₁, ↓reduceIte, hv_j₁]
      rw [div_eq_iff hΔz]
      dsimp only [Δ]
      linear_combination g z j₁ * hsum2.symm - g' z j₁ * hsum1.symm
    · simp only [F, hi₁, hi₂, ↓reduceIte]
      simp [v, hi₁, hi₂]

/-! ### Part 3: Local manifold chart helpers -/

private lemma chartAt_open_target_mem {C : Type} [TopologicalSpace C] [ChartedSpace (Coordinates 1) C]
    {x₀ : C} {W : Set C} (hW : IsOpen W) :
    IsOpen {z : ℂ | e1 z ∈ (chartAt (Coordinates 1) x₀).target ∧
      (chartAt (Coordinates 1) x₀).symm (e1 z) ∈ W} := by
  let c := chartAt (Coordinates 1) x₀
  have h1 : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hW
  exact h1.preimage e1.continuous

private lemma mdiffAt_chart {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates k) M] [IsManifold (ComplexModel k) ω M]
    (x₀ x : M) (hx : x ∈ (chartAt (Coordinates k) x₀).source) :
    MDifferentiableAt (ComplexModel k) (ComplexModel k) (chartAt (Coordinates k) x₀) x :=
  ((contMDiffOn_chart (I := ComplexModel k) (n := ω) (x := x₀)).mdifferentiableOn
    (by simp)).mdifferentiableAt
    ((chartAt (Coordinates k) x₀).open_source.mem_nhds hx)

private lemma mdiffAt_chart_symm {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates k) M] [IsManifold (ComplexModel k) ω M]
    (x₀ : M) {y : Coordinates k} (hy : y ∈ (chartAt (Coordinates k) x₀).target) :
    MDifferentiableAt (ComplexModel k) (ComplexModel k) (chartAt (Coordinates k) x₀).symm y :=
  ((contMDiffOn_chart_symm (I := ComplexModel k) (n := ω) (x := x₀)).mdifferentiableOn
    (by simp)).mdifferentiableAt
    ((chartAt (Coordinates k) x₀).open_target.mem_nhds hy)

section ManifoldHelpers

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X]
variable {C : Type} [TopologicalSpace C]
  [ChartedSpace (Coordinates 1) C] [IsManifold (ComplexModel 1) ω C]

private lemma chartAt_symm_mdifferentiableAt (x₀ : C) {z : ℂ}
    (hz : e1 z ∈ (chartAt (Coordinates 1) x₀).target) :
    MDifferentiableAt 𝓘(ℂ, ℂ) (ComplexModel 1)
      (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z := by
  have h1 := mdiffAt_chart_symm x₀ hz
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) (ComplexModel 1) e1 z :=
    e1.differentiableAt.mdifferentiableAt
  exact h1.comp z h2

private lemma localCurve_differentiableAt {f : C → X}
    (hf : MDifferentiable (ComplexModel 1) (ComplexModel n) f)
    (x₀ : C) (p₀ : X) {z : ℂ}
    (hz : e1 z ∈ (chartAt (Coordinates 1) x₀).target)
    (hfz : f ((chartAt (Coordinates 1) x₀).symm (e1 z)) ∈ (chartAt (Coordinates n) p₀).source) :
    DifferentiableAt ℂ
      (fun w => chartAt (Coordinates n) p₀ (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))) z := by
  have h1 := chartAt_symm_mdifferentiableAt x₀ hz
  have h2 : MDifferentiableAt (ComplexModel 1) (ComplexModel n) f
      ((chartAt (Coordinates 1) x₀).symm (e1 z)) := hf _
  have h3 := mdiffAt_chart p₀ _ hfz
  exact ((h3.comp _ h2).comp z h1).differentiableAt

private lemma mfderiv_eq_zero_iff_deriv_localCurve_eq_zero {f : C → X}
    (hf : MDifferentiable (ComplexModel 1) (ComplexModel n) f)
    (x₀ y : C) (hy : y ∈ (chartAt (Coordinates 1) x₀).source)
    (hfy : f y ∈ (chartAt (Coordinates n) (f x₀)).source) :
    mfderiv (ComplexModel 1) (ComplexModel n) f y = 0 ↔
      deriv (fun w => chartAt (Coordinates n) (f x₀)
        (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))) (chartAt (Coordinates 1) x₀ y 0) = 0 := by
  let p₀ := f x₀
  let z := chartAt (Coordinates 1) x₀ y 0
  have hz_eq : e1 z = chartAt (Coordinates 1) x₀ y := e1_eq_self _
  have hz_tgt : e1 z ∈ (chartAt (Coordinates 1) x₀).target := by
    rw [hz_eq]; exact (chartAt (Coordinates 1) x₀).map_source hy
  have hsymm_z : (chartAt (Coordinates 1) x₀).symm (e1 z) = y := by
    rw [hz_eq]; exact (chartAt (Coordinates 1) x₀).left_inv hy
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) (ComplexModel 1)
      (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z :=
    chartAt_symm_mdifferentiableAt x₀ hz_tgt
  have hchartX_mdiff : MDifferentiableAt (ComplexModel n) (ComplexModel n)
      (chartAt (Coordinates n) p₀) (f y) :=
    mdiffAt_chart p₀ (f y) hfy
  -- The derivative of the local curve equals mfderiv (chart_p₀) ∘ mfderiv f ∘ mfderiv (chart_x₀.symm ∘ e1)
  have hcomp : mfderiv 𝓘(ℂ, ℂ) (ComplexModel n)
      (fun w => chartAt (Coordinates n) p₀ (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))) z =
      (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y)).comp
        ((mfderiv (ComplexModel 1) (ComplexModel n) f y).comp
          (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z)) := by
    have h1 := mfderiv_comp z (I := 𝓘(ℂ, ℂ)) (I' := ComplexModel 1) (I'' := ComplexModel n)
      (g := chartAt (Coordinates n) p₀ ∘ f)
      (f := fun w => (chartAt (Coordinates 1) x₀).symm (e1 w))
      (by rw [hsymm_z]; exact hchartX_mdiff.comp y (hf y)) hsymm_mdiff
    have h2 := mfderiv_comp y (I := ComplexModel 1) (I' := ComplexModel n) (I'' := ComplexModel n)
      (g := chartAt (Coordinates n) p₀) (f := f) hchartX_mdiff (hf y)
    rw [hsymm_z] at h1
    change mfderiv 𝓘(ℂ, ℂ) (ComplexModel n)
      ((chartAt (Coordinates n) p₀ ∘ f) ∘
        (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w))) z = _
    rw [h1, h2]
    rfl
  -- Both chart differentials are invertible
  have hchartX_inj : Function.Injective
      (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y)) := by
    have hinv_mdiff : MDifferentiableAt (ComplexModel n) (ComplexModel n)
        (chartAt (Coordinates n) p₀).symm (chartAt (Coordinates n) p₀ (f y)) :=
      mdiffAt_chart_symm p₀ ((chartAt (Coordinates n) p₀).map_source hfy)
    have hcomp_id : (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀).symm
          (chartAt (Coordinates n) p₀ (f y))).comp
        (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y)) =
        ContinuousLinearMap.id ℂ (TangentSpace (ComplexModel n) (f y)) := by
      rw [← mfderiv_comp (f y) hinv_mdiff hchartX_mdiff]
      have hev : ((chartAt (Coordinates n) p₀).symm ∘ chartAt (Coordinates n) p₀) =ᶠ[𝓝 (f y)] id := by
        filter_upwards [(chartAt (Coordinates n) p₀).open_source.mem_nhds hfy] with u hu
        exact (chartAt (Coordinates n) p₀).left_inv hu
      rw [hev.mfderiv_eq, mfderiv_id]
    intro v₁ v₂ hveq
    have hv1 : (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀).symm
        (chartAt (Coordinates n) p₀ (f y)))
        ((mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y)) v₁) = v₁ :=
      congrArg (fun L => L v₁) hcomp_id
    have hv2 : (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀).symm
        (chartAt (Coordinates n) p₀ (f y)))
        ((mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y)) v₂) = v₂ :=
      congrArg (fun L => L v₂) hcomp_id
    rw [← hv1, ← hv2, hveq]
  have hchartC_surj : Function.Surjective
      (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) := by
    have hinv_mdiff : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ)
        (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y :=
      e1.symm.differentiableAt.mdifferentiableAt.comp y (mdiffAt_chart x₀ y hy)
    have hcomp_id : (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1)
          (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z).comp
        (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ)
          (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y) =
        ContinuousLinearMap.id ℂ (TangentSpace (ComplexModel 1) y) := by
      have hcomp' := mfderiv_comp y (I := ComplexModel 1) (I' := 𝓘(ℂ, ℂ)) (I'' := ComplexModel 1)
        (g := fun w => (chartAt (Coordinates 1) x₀).symm (e1 w))
        (f := fun u => e1.symm (chartAt (Coordinates 1) x₀ u))
        (by
          have : e1.symm (chartAt (Coordinates 1) x₀ y) = z := rfl
          rw [this]; exact hsymm_mdiff) hinv_mdiff
      have : e1.symm (chartAt (Coordinates 1) x₀ y) = z := rfl
      rw [this] at hcomp'
      rw [← hcomp']
      have hev : ((fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) ∘
          (fun u => e1.symm (chartAt (Coordinates 1) x₀ u))) =ᶠ[𝓝 y] id := by
        filter_upwards [(chartAt (Coordinates 1) x₀).open_source.mem_nhds hy] with u hu
        simp [(chartAt (Coordinates 1) x₀).left_inv hu]
      rw [hev.mfderiv_eq, mfderiv_id]
    intro v
    refine ⟨(mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ)
      (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y) v, ?_⟩
    exact congrArg (fun L => L v) hcomp_id
  have hmf_eq : mfderiv 𝓘(ℂ, ℂ) (ComplexModel n)
      (fun w => chartAt (Coordinates n) p₀ (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))) z =
      fderiv ℂ (fun w => chartAt (Coordinates n) p₀ (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))) z :=
    mfderiv_eq_fderiv
  rw [deriv_eq_zero_iff_fderiv_eq_zero]
  rw [← hmf_eq, hcomp]
  constructor
  · intro h0
    refine ContinuousLinearMap.ext fun u => ?_
    change (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y))
      ((mfderiv (ComplexModel 1) (ComplexModel n) f y)
        ((mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) u)) = 0
    rw [h0]
    exact map_zero _
  · intro h0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hchartC_surj v
    apply hchartX_inj
    have hw : (mfderiv (ComplexModel n) (ComplexModel n) (chartAt (Coordinates n) p₀) (f y))
        ((mfderiv (ComplexModel 1) (ComplexModel n) f y)
          ((mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) w)) = 0 :=
      congrArg (fun L => L w) h0
    exact hw.trans (map_zero _).symm

private lemma mfderiv_scalar_eq_zero_iff_deriv_eq_zero {F : C → ℂ}
    (x₀ y : C) (hy : y ∈ (chartAt (Coordinates 1) x₀).source)
    (hF : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) F y) :
    mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) F y = 0 ↔
      deriv (fun w => F ((chartAt (Coordinates 1) x₀).symm (e1 w))) (chartAt (Coordinates 1) x₀ y 0) = 0 := by
  let z := chartAt (Coordinates 1) x₀ y 0
  have hz_eq : e1 z = chartAt (Coordinates 1) x₀ y := e1_eq_self _
  have hz_tgt : e1 z ∈ (chartAt (Coordinates 1) x₀).target := by
    rw [hz_eq]; exact (chartAt (Coordinates 1) x₀).map_source hy
  have hsymm_z : (chartAt (Coordinates 1) x₀).symm (e1 z) = y := by
    rw [hz_eq]; exact (chartAt (Coordinates 1) x₀).left_inv hy
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) (ComplexModel 1)
      (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z :=
    chartAt_symm_mdifferentiableAt x₀ hz_tgt
  have hcomp : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun w => F ((chartAt (Coordinates 1) x₀).symm (e1 w))) z =
      (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) F y).comp
        (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) := by
    have h1 := mfderiv_comp z (I := 𝓘(ℂ, ℂ)) (I' := ComplexModel 1) (I'' := 𝓘(ℂ, ℂ))
      (g := F) (f := fun w => (chartAt (Coordinates 1) x₀).symm (e1 w))
      (by rw [hsymm_z]; exact hF) hsymm_mdiff
    rw [hsymm_z] at h1
    exact h1
  have hchartC_surj : Function.Surjective
      (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) := by
    have hinv_mdiff : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ)
        (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y :=
      e1.symm.differentiableAt.mdifferentiableAt.comp y (mdiffAt_chart x₀ y hy)
    have hcomp_id : (mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1)
          (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z).comp
        (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ)
          (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y) =
        ContinuousLinearMap.id ℂ (TangentSpace (ComplexModel 1) y) := by
      have hcomp' := mfderiv_comp y (I := ComplexModel 1) (I' := 𝓘(ℂ, ℂ)) (I'' := ComplexModel 1)
        (g := fun w => (chartAt (Coordinates 1) x₀).symm (e1 w))
        (f := fun u => e1.symm (chartAt (Coordinates 1) x₀ u))
        (by
          have : e1.symm (chartAt (Coordinates 1) x₀ y) = z := rfl
          rw [this]; exact hsymm_mdiff) hinv_mdiff
      have : e1.symm (chartAt (Coordinates 1) x₀ y) = z := rfl
      rw [this] at hcomp'
      rw [← hcomp']
      have hev : ((fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) ∘
          (fun u => e1.symm (chartAt (Coordinates 1) x₀ u))) =ᶠ[𝓝 y] id := by
        filter_upwards [(chartAt (Coordinates 1) x₀).open_source.mem_nhds hy] with u hu
        simp [(chartAt (Coordinates 1) x₀).left_inv hu]
      rw [hev.mfderiv_eq, mfderiv_id]
    intro v
    refine ⟨(mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ)
      (fun u => e1.symm (chartAt (Coordinates 1) x₀ u)) y) v, ?_⟩
    exact congrArg (fun L => L v) hcomp_id
  have hmf_eq : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun w => F ((chartAt (Coordinates 1) x₀).symm (e1 w))) z =
      fderiv ℂ (fun w => F ((chartAt (Coordinates 1) x₀).symm (e1 w))) z :=
    mfderiv_eq_fderiv
  rw [deriv_eq_zero_iff_fderiv_eq_zero, ← hmf_eq, hcomp]
  constructor
  · intro h0
    refine ContinuousLinearMap.ext fun u => ?_
    change (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) F y)
      ((mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) u) = 0
    rw [h0]
    rfl
  · intro h0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hchartC_surj v
    have hw : (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) F y)
        ((mfderiv 𝓘(ℂ, ℂ) (ComplexModel 1) (fun w => (chartAt (Coordinates 1) x₀).symm (e1 w)) z) w) = 0 :=
      congrArg (fun L => L w) h0
    exact hw

/-! ### Part 4: Finiteness of the critical set of a nonconstant holomorphic curve -/

private lemma crit_finite [T2Space X] [ConnectedSpace C] [CompactSpace C] {f : C → X}
    (hf : MDifferentiable (ComplexModel 1) (ComplexModel n) f)
    (hnc : ∃ x y : C, f x ≠ f y) :
    {x : C | mfderiv (ComplexModel 1) (ComplexModel n) f x = 0}.Finite := by
  let Crit : Set C := {x : C | mfderiv (ComplexModel 1) (ComplexModel n) f x = 0}
  -- First show f is nowhere locally constant
  let LocConst : Set C := {x : C | ∀ᶠ y in 𝓝 x, f y = f x}
  have hLC_open : IsOpen LocConst := by
    rw [isOpen_iff_eventually]
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 y, f w = f x := eventually_eventually_nhds.mpr hx
    filter_upwards [h1] with y hy
    have hxy : f y = f x := hy.self_of_nhds
    filter_upwards [hy] with w hw
    exact hw.trans hxy.symm
  have hLC_closed : IsClosed LocConst := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    by_contra h
    -- If x₀ ∈ closure LocConst, pick a ball in chart x₀ meeting LocConst
    let W₀ : Set C := (chartAt (Coordinates 1) x₀).source ∩
      f ⁻¹' (chartAt (Coordinates n) (f x₀)).source
    have hW₀_open : IsOpen W₀ :=
      (chartAt (Coordinates 1) x₀).open_source.inter
        ((chartAt (Coordinates n) (f x₀)).open_source.preimage hf.continuous)
    have hx₀_W₀ : x₀ ∈ W₀ :=
      ⟨mem_chart_source _ x₀, mem_chart_source _ (f x₀)⟩
    let V₀ : Set ℂ := {z : ℂ | e1 z ∈ (chartAt (Coordinates 1) x₀).target ∧
      (chartAt (Coordinates 1) x₀).symm (e1 z) ∈ W₀}
    have hV₀_open : IsOpen V₀ := chartAt_open_target_mem hW₀_open
    let z₀ : ℂ := chartAt (Coordinates 1) x₀ x₀ 0
    have hz₀_V₀ : z₀ ∈ V₀ := by
      refine ⟨?_, ?_⟩
      · rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).map_source hx₀_W₀.1
      · rw [e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]; exact hx₀_W₀
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV₀_open z₀ hz₀_V₀
    let B : Set ℂ := Metric.ball z₀ r
    let N₀ : Set C := W₀ ∩ (fun y => chartAt (Coordinates 1) x₀ y 0) ⁻¹' B
    have hN₀_open : IsOpen N₀ := by
      have hcont : ContinuousOn (fun y => chartAt (Coordinates 1) x₀ y 0) W₀ :=
        ((continuous_apply 0).comp_continuousOn (chartAt (Coordinates 1) x₀).continuousOn).mono
          Set.inter_subset_left
      exact hcont.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    have hx₀_N₀ : x₀ ∈ N₀ := ⟨hx₀_W₀, Metric.mem_ball_self hr_pos⟩
    have hmeet : (N₀ ∩ LocConst).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply h
      refine ⟨N₀, fun y hyN hyLC => ?_, hN₀_open, hx₀_N₀⟩
      exact Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hyN, hyLC⟩
    obtain ⟨y₁, ⟨hy₁_W₀, hy₁_B⟩, hy₁_LC⟩ := hmeet
    let φ : ℂ → Coordinates n :=
      fun z => chartAt (Coordinates n) (f x₀) (f ((chartAt (Coordinates 1) x₀).symm (e1 z)))
    have hφ_diff : DifferentiableOn ℂ φ B := fun z hz =>
      (localCurve_differentiableAt hf x₀ (f x₀) (hball_sub hz).1 (hball_sub hz).2.2).differentiableWithinAt
    have hφ_an : AnalyticOnNhd ℂ φ B :=
      (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hφ_diff
    let z₁ : ℂ := chartAt (Coordinates 1) x₀ y₁ 0
    have hφ_ev_const : ∀ᶠ z in 𝓝 z₁, φ z - φ z₁ = 0 := by
      have hsymm_cont : ContinuousAt (fun z => (chartAt (Coordinates 1) x₀).symm (e1 z)) z₁ :=
        (((chartAt (Coordinates 1) x₀).continuousOn_symm.continuousAt
          ((chartAt (Coordinates 1) x₀).open_target.mem_nhds
            (hball_sub hy₁_B).1)).comp e1.continuous.continuousAt)
      have hsymm_z₁ : (chartAt (Coordinates 1) x₀).symm (e1 z₁) = y₁ := by
        rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).left_inv hy₁_W₀.1
      have hpre := hsymm_cont.eventually (hsymm_z₁ ▸ hy₁_LC)
      filter_upwards [hpre] with z hz
      simp [φ, hz, hsymm_z₁]
    have hφ_eq_zero : Set.EqOn (fun z => φ z - φ z₁) 0 B :=
      (hφ_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball z₀ r).isPreconnected hy₁_B
        (Filter.Eventually.frequently (hφ_ev_const.filter_mono nhdsWithin_le_nhds))
    -- Hence f is constant on N₀, contradicting x₀ ∉ LocConst!
    apply hx₀
    filter_upwards [hN₀_open.mem_nhds hx₀_N₀] with y hyN
    have hy_eq : φ (chartAt (Coordinates 1) x₀ y 0) = φ z₀ := by
      have h1 : φ (chartAt (Coordinates 1) x₀ y 0) - φ z₁ = 0 := hφ_eq_zero hyN.2
      have h2 : φ z₀ - φ z₁ = 0 := hφ_eq_zero (Metric.mem_ball_self hr_pos)
      rw [sub_eq_zero] at h1 h2
      exact h1.trans h2.symm
    have hφy : φ (chartAt (Coordinates 1) x₀ y 0) = chartAt (Coordinates n) (f x₀) (f y) := by
      simp [φ, e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hyN.1.1]
    have hφz₀ : φ z₀ = chartAt (Coordinates n) (f x₀) (f x₀) := by
      simp [φ, z₀, e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]
    rw [hφy, hφz₀] at hy_eq
    exact (chartAt (Coordinates n) (f x₀)).injOn hyN.1.2 hx₀_W₀.2 hy_eq
  have hLC_empty : LocConst = ∅ := by
    rcases isClopen_iff.mp ⟨hLC_closed, hLC_open⟩ with h | h
    · exact h
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnc
      -- If LocConst = univ, then {w | f w = f x} is clopen
      have hfib_clopen : IsClopen {w : C | f w = f x} := by
        constructor
        · exact isClosed_singleton.preimage hf.continuous
        · rw [isOpen_iff_eventually]
          intro w hw
          have hwLC : w ∈ LocConst := h ▸ Set.mem_univ w
          filter_upwards [hwLC] with u hu
          exact hu.trans hw
      have hfib_univ : {w : C | f w = f x} = Set.univ :=
        hfib_clopen.eq_univ ⟨x, rfl⟩
      have : y ∈ {w : C | f w = f x} := hfib_univ ▸ Set.mem_univ y
      exact hxy this.symm
  -- Now show every x₀ : C has an open neighborhood N₀ with N₀ ∩ Crit ⊆ {x₀}
  -- AND Crit is closed!
  have hlocal : ∀ x₀ : C, ∃ N₀ : Set C, IsOpen N₀ ∧ x₀ ∈ N₀ ∧
      (x₀ ∉ Crit → Disjoint N₀ Crit) ∧ (N₀ ∩ Crit ⊆ {x₀}) := by
    intro x₀
    let W₀ : Set C := (chartAt (Coordinates 1) x₀).source ∩
      f ⁻¹' (chartAt (Coordinates n) (f x₀)).source
    have hW₀_open : IsOpen W₀ :=
      (chartAt (Coordinates 1) x₀).open_source.inter
        ((chartAt (Coordinates n) (f x₀)).open_source.preimage hf.continuous)
    have hx₀_W₀ : x₀ ∈ W₀ :=
      ⟨mem_chart_source _ x₀, mem_chart_source _ (f x₀)⟩
    let V₀ : Set ℂ := {z : ℂ | e1 z ∈ (chartAt (Coordinates 1) x₀).target ∧
      (chartAt (Coordinates 1) x₀).symm (e1 z) ∈ W₀}
    have hV₀_open : IsOpen V₀ := chartAt_open_target_mem hW₀_open
    let z₀ : ℂ := chartAt (Coordinates 1) x₀ x₀ 0
    have hz₀_V₀ : z₀ ∈ V₀ := by
      refine ⟨?_, ?_⟩
      · rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).map_source hx₀_W₀.1
      · rw [e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]; exact hx₀_W₀
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV₀_open z₀ hz₀_V₀
    let B : Set ℂ := Metric.ball z₀ r
    let φ : ℂ → Coordinates n :=
      fun z => chartAt (Coordinates n) (f x₀) (f ((chartAt (Coordinates 1) x₀).symm (e1 z)))
    have hφ_diff : DifferentiableOn ℂ φ B := fun z hz =>
      (localCurve_differentiableAt hf x₀ (f x₀) (hball_sub hz).1 (hball_sub hz).2.2).differentiableWithinAt
    have hφ_an : AnalyticOnNhd ℂ φ B :=
      (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hφ_diff
    -- deriv φ is not identically zero on B (else φ is constant on B, so x₀ ∈ LocConst)
    have hderiv_not_zero : ∃ z₁ ∈ B, deriv φ z₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hconst : ∀ z ∈ B, φ z = φ z₀ := fun z hz =>
        (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero (hφ_diff.restrictScalars ℝ)
          (fun w hw => by
            have hdiffC : DifferentiableAt ℂ φ w :=
              (hφ_diff w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
            have h1 : fderivWithin ℝ φ B w = (fderiv ℂ φ w).restrictScalars ℝ := by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
              exact (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
            rw [h1]
            have h2 : fderiv ℂ φ w = 0 := deriv_eq_zero_iff_fderiv_eq_zero.mp (hall w hw)
            rw [h2]; rfl)
          hz (Metric.mem_ball_self hr_pos)
      have hx₀_LC : x₀ ∈ LocConst := by
        let N₀ : Set C := W₀ ∩ (fun y => chartAt (Coordinates 1) x₀ y 0) ⁻¹' B
        have hN₀_open : IsOpen N₀ :=
          (((continuous_apply 0).comp_continuousOn (chartAt (Coordinates 1) x₀).continuousOn).mono
            Set.inter_subset_left).isOpen_inter_preimage hW₀_open Metric.isOpen_ball
        filter_upwards [hN₀_open.mem_nhds ⟨hx₀_W₀, Metric.mem_ball_self hr_pos⟩] with y hyN
        have h1 := hconst (chartAt (Coordinates 1) x₀ y 0) hyN.2
        have hφy : φ (chartAt (Coordinates 1) x₀ y 0) = chartAt (Coordinates n) (f x₀) (f y) := by
          simp [φ, e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hyN.1.1]
        have hφz₀ : φ z₀ = chartAt (Coordinates n) (f x₀) (f x₀) := by
          simp [φ, z₀, e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]
        rw [hφy, hφz₀] at h1
        exact (chartAt (Coordinates n) (f x₀)).injOn hyN.1.2 hx₀_W₀.2 h1
      rw [hLC_empty] at hx₀_LC
      exact hx₀_LC
    -- So z₀ is not a limit point of {z ∈ B | deriv φ z = 0}
    have hnot_freq : ¬ ∃ᶠ z in 𝓝[≠] z₀, deriv φ z = 0 := by
      intro hfreq
      have hzero := hφ_an.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball z₀ r).isPreconnected (Metric.mem_ball_self hr_pos) hfreq
      obtain ⟨z₁, hz₁B, hz₁ne⟩ := hderiv_not_zero
      exact hz₁ne (hzero hz₁B)
    rw [Filter.not_frequently] at hnot_freq
    have hball_ne : ∃ δ > 0, δ ≤ r ∧ ∀ z ∈ Metric.ball z₀ δ, z ≠ z₀ → deriv φ z ≠ 0 := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot_freq
      obtain ⟨ε, hε, hP⟩ := hnot_freq
      refine ⟨min ε r, lt_min hε hr_pos, min_le_right _ _, fun z hz hne => ?_⟩
      exact hP (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)) hne
    obtain ⟨δ, hδ_pos, hδ_le, hδ_ne⟩ := hball_ne
    let N₀ : Set C := W₀ ∩ (fun y => chartAt (Coordinates 1) x₀ y 0) ⁻¹' Metric.ball z₀ δ
    have hN₀_open : IsOpen N₀ :=
      (((continuous_apply 0).comp_continuousOn (chartAt (Coordinates 1) x₀).continuousOn).mono
        Set.inter_subset_left).isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    have hx₀_N₀ : x₀ ∈ N₀ := ⟨hx₀_W₀, Metric.mem_ball_self hδ_pos⟩
    have hsub_sing : N₀ ∩ Crit ⊆ {x₀} := by
      rintro y ⟨⟨hyW, hyB⟩, hyCrit⟩
      by_contra hne
      have hz_ne : chartAt (Coordinates 1) x₀ y 0 ≠ z₀ := by
        intro heq
        apply hne
        have heq' : chartAt (Coordinates 1) x₀ y = chartAt (Coordinates 1) x₀ x₀ := by
          rw [← e1_eq_self (chartAt (Coordinates 1) x₀ y),
            ← e1_eq_self (chartAt (Coordinates 1) x₀ x₀), heq]
        exact (chartAt (Coordinates 1) x₀).injOn hyW.1 hx₀_W₀.1 heq'
      have hd0 : deriv φ (chartAt (Coordinates 1) x₀ y 0) = 0 :=
        (mfderiv_eq_zero_iff_deriv_localCurve_eq_zero hf x₀ y hyW.1 hyW.2).mp hyCrit
      exact hδ_ne _ hyB hz_ne hd0
    refine ⟨N₀, hN₀_open, hx₀_N₀, ?_, hsub_sing⟩
    intro hx₀_not
    rw [Set.disjoint_left]
    intro y hyN hyCrit
    have hy_eq : y = x₀ := hsub_sing ⟨hyN, hyCrit⟩
    exact hx₀_not (hy_eq ▸ hyCrit)
  -- Crit is closed in compact C, hence compact, and covered by open sets meeting Crit in ≤ 1 point
  have hCrit_closed : IsClosed Crit := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    obtain ⟨N₀, hN₀_open, hx₀_N₀, hdisj, _⟩ := hlocal x₀
    exact ⟨N₀, fun y hyN hyCrit => Set.disjoint_left.mp (hdisj hx₀) hyN hyCrit, hN₀_open, hx₀_N₀⟩
  have hCrit_compact : IsCompact Crit := hCrit_closed.isCompact
  choose N hN_open hN_mem _ hN_sub using hlocal
  obtain ⟨t, ht⟩ := hCrit_compact.elim_finite_subcover N hN_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hN_mem x⟩)
  refine (t.finite_toSet).subset fun x hxCrit => ?_
  have hxU := ht hxCrit
  simp only [Set.mem_iUnion] at hxU
  obtain ⟨y, hy_t, hxNy⟩ := hxU
  have hxy : x = y := hN_sub y ⟨hxNy, hxCrit⟩
  exact hxy ▸ hy_t

/-! ### Part 5: Main theorem (`OMA.R_arxiv_2412_01811_R2.H2`) -/

private theorem bertini_transverse_hyperplane
    [T2Space X] [SecondCountableTopology C] [ConnectedSpace C] [CompactSpace C]
    (U : X → Set X) (L : Transition n X)
    (hU : IsTrivializingCover (n := n) U)
    (hL : IsLineBundleTransition U L)
    (m d : ℕ) (s : Fin d → LocalSection n X)
    (_hm : 0 < m) (_hd : 0 < d)
    (hVA : IsVeryAmpleSystem U L m s)
    (f : C → X) (hf : MDifferentiable (ComplexModel 1) (ComplexModel n) f)
    (hnc : ∃ x y : C, f x ≠ f y) :
    ∃ coeff : Fin d → ℂ,
      let h := combine s coeff
      let Z := {x : C | atPoint h (f x) = 0}
      Z.Finite ∧
      ∀ x ∈ Z,
        mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun y =>
          h (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0 := by
  let Crit : Set C := {x : C | mfderiv (ComplexModel 1) (ComplexModel n) f x = 0}
  have hCrit_fin : Crit.Finite := crit_finite hf hnc
  -- Helper: transition identity for combine s coeff
  have hcomb_trans : ∀ (coeff : Fin d → ℂ) (a b : X) (p : X), p ∈ U a ∩ U b →
      combine s coeff a (chartAt (Coordinates n) a p) =
        L a b (chartAt (Coordinates n) a p) ^ m *
          combine s coeff b (chartAt (Coordinates n) b p) := by
    intro coeff a b p hp
    simp only [combine, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hVA.1 i).2 a b p hp]
    ring
  -- Helper: local section g_x0(z) and bad-coefficient characterization
  have hgood_nbhd : ∀ x₀ : C, x₀ ∉ Crit →
      ∃ N₀ : Set C, IsOpen N₀ ∧ x₀ ∈ N₀ ∧
        ∃ Bad₀ : Set (Fin d → ℂ), volume Bad₀ = 0 ∧
          ∀ coeff : Fin d → ℂ, coeff ∉ Bad₀ →
            ∀ y ∈ N₀, atPoint (combine s coeff) (f y) = 0 →
              mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun w =>
                combine s coeff (f y) (chartAt (Coordinates n) (f y) (f w))) y ≠ 0 := by
    intro x₀ hx₀_notCrit
    let p₀ := f x₀
    let W₀ : Set C := (chartAt (Coordinates 1) x₀).source ∩ f ⁻¹' (U p₀)
    have hW₀_open : IsOpen W₀ :=
      (chartAt (Coordinates 1) x₀).open_source.inter ((hU p₀).1.preimage hf.continuous)
    have hx₀_W₀ : x₀ ∈ W₀ := ⟨mem_chart_source _ x₀, (hU p₀).2.1⟩
    let V₀ : Set ℂ := {z : ℂ | e1 z ∈ (chartAt (Coordinates 1) x₀).target ∧
      (chartAt (Coordinates 1) x₀).symm (e1 z) ∈ W₀}
    have hV₀_open : IsOpen V₀ := chartAt_open_target_mem hW₀_open
    let z₀ : ℂ := chartAt (Coordinates 1) x₀ x₀ 0
    have hz₀_V₀ : z₀ ∈ V₀ := by
      refine ⟨?_, ?_⟩
      · rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).map_source hx₀_W₀.1
      · rw [e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]; exact hx₀_W₀
    let φ : ℂ → Coordinates n :=
      fun z => chartAt (Coordinates n) p₀ (f ((chartAt (Coordinates 1) x₀).symm (e1 z)))
    let g : ℂ → Fin d → ℂ := fun z i => s i p₀ (φ z)
    have hφ_diff : DifferentiableOn ℂ φ V₀ := fun z hz =>
      (localCurve_differentiableAt hf x₀ p₀ hz.1 ((hU p₀).2.2 hz.2.2)).differentiableWithinAt
    have hφ_maps : Set.MapsTo φ V₀ (chartAt (Coordinates n) p₀ '' U p₀) := fun z hz =>
      ⟨f ((chartAt (Coordinates 1) x₀).symm (e1 z)), hz.2.2, rfl⟩
    have hg_diff : DifferentiableOn ℂ g V₀ := by
      rw [differentiableOn_pi]
      intro i
      exact ((hVA.1 i).1 p₀).comp hφ_diff hφ_maps
    -- Since x₀ ∉ Crit, deriv φ z₀ ≠ 0
    have hφ'_ne : deriv φ z₀ ≠ 0 := by
      intro h0
      exact hx₀_notCrit
        ((mfderiv_eq_zero_iff_deriv_localCurve_eq_zero hf x₀ x₀ hx₀_W₀.1
          ((hU p₀).2.2 hx₀_W₀.2)).mpr h0)
    -- Very ampleness at p₀ gives j₁ and injective ratio differential
    obtain ⟨j₁, hj₁_ne, hj₁_inj⟩ := hVA.2.1 p₀
    have hφz₀ : φ z₀ = chartAt (Coordinates n) p₀ p₀ := by
      simp [φ, p₀, z₀, e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1]
    have hgz₀_j₁ : g z₀ j₁ ≠ 0 := by
      simpa [g, hφz₀, atPoint] using hj₁_ne
    -- Differentiability of ratio map at φ z₀ = chartAt p₀ p₀
    let ratio : Coordinates n → Fin d → ℂ := fun w i => s i p₀ w / s j₁ p₀ w
    have hopen_im : IsOpen (chartAt (Coordinates n) p₀ '' U p₀) := by
      have h1 := (chartAt (Coordinates n) p₀).isOpen_image_iff_of_subset_source (hU p₀).2.2
      exact h1.mpr (hU p₀).1
    have hmem_im : chartAt (Coordinates n) p₀ p₀ ∈ chartAt (Coordinates n) p₀ '' U p₀ :=
      ⟨p₀, (hU p₀).2.1, rfl⟩
    have hratio_diff : DifferentiableAt ℂ ratio (chartAt (Coordinates n) p₀ p₀) := by
      rw [differentiableAt_pi]
      intro i
      have hsi := ((hVA.1 i).1 p₀).differentiableAt (hopen_im.mem_nhds hmem_im)
      have hsj := ((hVA.1 j₁).1 p₀).differentiableAt (hopen_im.mem_nhds hmem_im)
      simp only [ratio, div_eq_mul_inv]
      exact hsi.fun_mul (hsj.fun_inv hj₁_ne)
    have hφ_diff_z₀ : DifferentiableAt ℂ φ z₀ := hφ_diff.differentiableAt (hV₀_open.mem_nhds hz₀_V₀)
    have hchain : deriv (ratio ∘ φ) z₀ = fderiv ℂ ratio (chartAt (Coordinates n) p₀ p₀) (deriv φ z₀) := by
      have hratio_at : HasFDerivAt ratio (fderiv ℂ ratio (φ z₀)) (φ z₀) :=
        hφz₀.symm ▸ hratio_diff.hasFDerivAt
      rw [← hφz₀]
      exact (hratio_at.comp_hasDerivAt z₀ hφ_diff_z₀.hasDerivAt).deriv
    have hratio'_ne : deriv (ratio ∘ φ) z₀ ≠ 0 := by
      rw [hchain]
      intro h0
      apply hφ'_ne
      exact hj₁_inj (h0.trans (map_zero _).symm)
    have hex_j₂ : ∃ j₂ : Fin d, deriv (fun z => g z j₂ / g z j₁) z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hratio'_ne
      have hcomp_diff : DifferentiableAt ℂ (ratio ∘ φ) z₀ :=
        (hφz₀ ▸ hratio_diff).comp z₀ hφ_diff_z₀
      ext j₂
      have h1 : deriv (ratio ∘ φ) z₀ j₂ = deriv (fun z => (ratio ∘ φ) z j₂) z₀ := by
        have hproj : HasDerivAt ((ContinuousLinearMap.proj (R := ℂ) j₂) ∘ (ratio ∘ φ))
            ((ContinuousLinearMap.proj (R := ℂ) j₂) (deriv (ratio ∘ φ) z₀)) z₀ :=
          (ContinuousLinearMap.proj (R := ℂ) j₂).hasFDerivAt.comp_hasDerivAt z₀ hcomp_diff.hasDerivAt
        exact hproj.deriv.symm
      rw [h1]
      exact hall j₂
    obtain ⟨j₂, hj₂_ne⟩ := hex_j₂
    have hg_diff_z₀ : ∀ i, DifferentiableAt ℂ (fun z => g z i) z₀ := fun i =>
      ((differentiableOn_pi.mp hg_diff) i).differentiableAt (hV₀_open.mem_nhds hz₀_V₀)
    have hquot_deriv : deriv (fun z => g z j₂ / g z j₁) z₀ =
        (deriv (fun z => g z j₂) z₀ * g z₀ j₁ - g z₀ j₂ * deriv (fun z => g z j₁) z₀) /
          (g z₀ j₁) ^ 2 :=
      ((hg_diff_z₀ j₂).hasDerivAt.div (hg_diff_z₀ j₁).hasDerivAt hgz₀_j₁).deriv
    have hdet_z₀ : g z₀ j₁ * deriv (fun z => g z j₂) z₀ -
        g z₀ j₂ * deriv (fun z => g z j₁) z₀ ≠ 0 := by
      intro h0
      apply hj₂_ne
      rw [hquot_deriv]
      have hnum : deriv (fun z => g z j₂) z₀ * g z₀ j₁ - g z₀ j₂ * deriv (fun z => g z j₁) z₀ = 0 := by
        linear_combination h0
      rw [hnum, zero_div]
    have hj_ne : j₁ ≠ j₂ := by
      rintro rfl
      apply hdet_z₀
      ring
    -- Continuity of det on V₀ yields an open ball B ⊆ V₀ around z₀ where det ≠ 0
    have hdet_cont : ContinuousOn
        (fun z => g z j₁ * deriv (fun w => g w j₂) z - g z j₂ * deriv (fun w => g w j₁) z) V₀ := by
      have hg1_an : AnalyticOnNhd ℂ (fun z => g z j₁) V₀ :=
        (Complex.analyticOnNhd_iff_differentiableOn hV₀_open).mpr ((differentiableOn_pi.mp hg_diff) j₁)
      have hg2_an : AnalyticOnNhd ℂ (fun z => g z j₂) V₀ :=
        (Complex.analyticOnNhd_iff_differentiableOn hV₀_open).mpr ((differentiableOn_pi.mp hg_diff) j₂)
      exact ((hg1_an.continuousOn.mul hg2_an.deriv.continuousOn).sub
        (hg2_an.continuousOn.mul hg1_an.deriv.continuousOn))
    have hopen_det : IsOpen {z ∈ V₀ |
        g z j₁ * deriv (fun w => g w j₂) z - g z j₂ * deriv (fun w => g w j₁) z ≠ 0} :=
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne
    obtain ⟨r, hr_pos, hB_sub⟩ := Metric.isOpen_iff.mp hopen_det z₀ ⟨hz₀_V₀, hdet_z₀⟩
    let B : Set ℂ := Metric.ball z₀ r
    have hB_V₀ : B ⊆ V₀ := fun z hz => (hB_sub hz).1
    have hB_det : ∀ z ∈ B,
        g z j₁ * deriv (fun w => g w j₂) z - g z j₂ * deriv (fun w => g w j₁) z ≠ 0 :=
      fun z hz => (hB_sub hz).2
    let Bad₀ : Set (Fin d → ℂ) := {c : Fin d → ℂ | ∃ z ∈ B,
      (∑ i : Fin d, c i * g z i = 0) ∧
      (∑ i : Fin d, c i * deriv (fun w => g w i) z = 0)}
    have hBad₀_zero : volume Bad₀ = 0 :=
      volume_bad_cramer_eq_zero Metric.isOpen_ball (hg_diff.mono hB_V₀) hj_ne hB_det
    let N₀ : Set C := W₀ ∩ (fun y => chartAt (Coordinates 1) x₀ y 0) ⁻¹' B
    have hN₀_open : IsOpen N₀ :=
      (((continuous_apply 0).comp_continuousOn (chartAt (Coordinates 1) x₀).continuousOn).mono
        Set.inter_subset_left).isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    have hx₀_N₀ : x₀ ∈ N₀ := ⟨hx₀_W₀, Metric.mem_ball_self hr_pos⟩
    refine ⟨N₀, hN₀_open, hx₀_N₀, Bad₀, hBad₀_zero, ?_⟩
    intro coeff hcoeff_notBad y ⟨hyW₀, hyB⟩ hy_zero hmf0
    apply hcoeff_notBad
    let z := chartAt (Coordinates 1) x₀ y 0
    have hzB : z ∈ B := hyB
    have hzV₀ : z ∈ V₀ := hB_V₀ hzB
    have hsymm_z : (chartAt (Coordinates 1) x₀).symm (e1 z) = y := by
      rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).left_inv hyW₀.1
    -- 1) ∑ i, coeff i * g z i = 0
    have hsum0 : ∑ i : Fin d, coeff i * g z i = 0 := by
      have htr := hcomb_trans coeff p₀ (f y) (f y) ⟨hyW₀.2, (hU (f y)).2.1⟩
      have hgz : ∑ i : Fin d, coeff i * g z i = combine s coeff p₀ (chartAt (Coordinates n) p₀ (f y)) := by
        simp [g, φ, hsymm_z, combine]
      rw [hgz, htr]
      change L p₀ (f y) (chartAt (Coordinates n) p₀ (f y)) ^ m * atPoint (combine s coeff) (f y) = 0
      rw [hy_zero, mul_zero]
    -- 2) ∑ i, coeff i * deriv (fun w => g w i) z = 0 via product rule on transition function
    let F_y : C → ℂ := fun w => combine s coeff (f y) (chartAt (Coordinates n) (f y) (f w))
    have hF_y_mdiff : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) F_y y := by
      have hopen_im_y : IsOpen (chartAt (Coordinates n) (f y) '' U (f y)) :=
        ((chartAt (Coordinates n) (f y)).isOpen_image_iff_of_subset_source (hU (f y)).2.2).mpr
          (hU (f y)).1
      have hmem_im_y : chartAt (Coordinates n) (f y) (f y) ∈ chartAt (Coordinates n) (f y) '' U (f y) :=
        ⟨f y, (hU (f y)).2.1, rfl⟩
      have hcomb_diff : DifferentiableAt ℂ (combine s coeff (f y)) (chartAt (Coordinates n) (f y) (f y)) :=
        DifferentiableAt.fun_sum fun i _ =>
          (differentiableAt_const _).mul (((hVA.1 i).1 (f y)).differentiableAt (hopen_im_y.mem_nhds hmem_im_y))
      have hchart_mdiff : MDifferentiableAt (ComplexModel n) (ComplexModel n)
          (chartAt (Coordinates n) (f y)) (f y) :=
        mdiffAt_chart (f y) (f y) (mem_chart_source _ (f y))
      exact (hcomb_diff.mdifferentiableAt.comp (f y) hchart_mdiff).comp y (hf y)
    have hFy_deriv0 : deriv (fun w => F_y ((chartAt (Coordinates 1) x₀).symm (e1 w))) z = 0 :=
      (mfderiv_scalar_eq_zero_iff_deriv_eq_zero x₀ y hyW₀.1 hF_y_mdiff).mp hmf0
    -- Local transition identity near z: ∑ i, coeff i * g w i = (L p₀ (f y) (φ w))^m * F_y (chart.symm (e1 w))
    have hprod_ev : (fun w => ∑ i : Fin d, coeff i * g w i) =ᶠ[𝓝 z]
        (fun w => L p₀ (f y) (φ w) ^ m * F_y ((chartAt (Coordinates 1) x₀).symm (e1 w))) := by
      let W₁ : Set C := W₀ ∩ f ⁻¹' (U (f y))
      have hW₁_open : IsOpen W₁ := hW₀_open.inter ((hU (f y)).1.preimage hf.continuous)
      have hy_W₁ : y ∈ W₁ := ⟨hyW₀, (hU (f y)).2.1⟩
      let V₁ : Set ℂ := {w : ℂ | e1 w ∈ (chartAt (Coordinates 1) x₀).target ∧
        (chartAt (Coordinates 1) x₀).symm (e1 w) ∈ W₁}
      have hV₁_open : IsOpen V₁ := chartAt_open_target_mem hW₁_open
      have hz_V₁ : z ∈ V₁ := ⟨hzV₀.1, hsymm_z ▸ hy_W₁⟩
      filter_upwards [hV₁_open.mem_nhds hz_V₁] with w hw
      have htr := hcomb_trans coeff p₀ (f y) (f ((chartAt (Coordinates 1) x₀).symm (e1 w)))
        ⟨hw.2.1.2, hw.2.2⟩
      simpa [g, φ, F_y, combine] using htr
    -- Differentiability of both factors at z
    have hL_diff : DifferentiableAt ℂ (fun w => L p₀ (f y) (φ w) ^ m) z := by
      have hopen_inter : IsOpen (chartAt (Coordinates n) p₀ '' (U p₀ ∩ U (f y))) :=
        ((chartAt (Coordinates n) p₀).isOpen_image_iff_of_subset_source
          (Set.inter_subset_left.trans (hU p₀).2.2)).mpr ((hU p₀).1.inter (hU (f y)).1)
      have hmem_inter : φ z ∈ chartAt (Coordinates n) p₀ '' (U p₀ ∩ U (f y)) :=
        ⟨f y, ⟨hyW₀.2, (hU (f y)).2.1⟩, by simp [φ, hsymm_z]⟩
      have hL_at : DifferentiableAt ℂ (L p₀ (f y)) (φ z) :=
        (hL.1 p₀ (f y)).differentiableAt (hopen_inter.mem_nhds hmem_inter)
      have hφ_at : DifferentiableAt ℂ φ z := hφ_diff.differentiableAt (hV₀_open.mem_nhds hzV₀)
      exact (hL_at.comp z hφ_at).pow m
    have hFy_diff : DifferentiableAt ℂ (fun w => F_y ((chartAt (Coordinates 1) x₀).symm (e1 w))) z := by
      have h1 := chartAt_symm_mdifferentiableAt x₀ hzV₀.1
      have h2 : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) F_y
          ((chartAt (Coordinates 1) x₀).symm (e1 z)) := hsymm_z.symm ▸ hF_y_mdiff
      exact (h2.comp z h1).differentiableAt
    have hFy_z : F_y ((chartAt (Coordinates 1) x₀).symm (e1 z)) = 0 := by
      rw [hsymm_z]; exact hy_zero
    have hderiv_prod : deriv (fun w => ∑ i : Fin d, coeff i * g w i) z = 0 := by
      rw [hprod_ev.deriv_eq]
      have hmul := (hL_diff.hasDerivAt.fun_mul hFy_diff.hasDerivAt).deriv
      rw [hmul, hFy_z, hFy_deriv0, mul_zero, mul_zero, add_zero]
    have hderiv_sum : deriv (fun w => ∑ i : Fin d, coeff i * g w i) z =
        ∑ i : Fin d, coeff i * deriv (fun w => g w i) z := by
      have hterms : ∀ i : Fin d, HasDerivAt (fun w => coeff i * g w i)
          (coeff i * deriv (fun w => g w i) z) z := fun i =>
        (((differentiableOn_pi.mp hg_diff) i).differentiableAt
          (hV₀_open.mem_nhds hzV₀)).hasDerivAt.const_mul (coeff i)
      exact (HasDerivAt.fun_sum fun i _ => hterms i).deriv
    exact ⟨z, hzB, hsum0, hderiv_sum.symm.trans hderiv_prod⟩
  -- Cover C \ Crit by countably many such open neighborhoods
  choose N hN_open hN_mem Bad hBad_zero hBad_spec using fun x : {x : C // x ∉ Crit} =>
    hgood_nbhd x.1 x.2
  obtain ⟨T, hT_count, hT_cover⟩ := TopologicalSpace.isOpen_iUnion_countable N hN_open
  let BadCrit : Set (Fin d → ℂ) :=
    ⋃ x ∈ Crit, {c : Fin d → ℂ | atPoint (combine s c) (f x) = 0}
  let BadNonCrit : Set (Fin d → ℂ) := ⋃ x ∈ T, Bad x
  have hBadCrit_zero : volume BadCrit = 0 := by
    refine (measure_biUnion_null_iff hCrit_fin.countable).mpr fun x _ => ?_
    obtain ⟨j, hj_ne, _⟩ := hVA.2.1 (f x)
    have hv_ne : (fun i => atPoint (s i) (f x)) ≠ 0 := fun h0 =>
      hj_ne (congrFun h0 j)
    exact volume_ker_eval_eq_zero _ hv_ne
  have hBadNonCrit_zero : volume BadNonCrit = 0 :=
    (measure_biUnion_null_iff hT_count).mpr fun x _ => hBad_zero x
  have hBad_zero_total : volume (BadCrit ∪ BadNonCrit) = 0 :=
    measure_union_null hBadCrit_zero hBadNonCrit_zero
  have hex_good : ∃ coeff : Fin d → ℂ, coeff ∉ BadCrit ∪ BadNonCrit := by
    by_contra hall
    push Not at hall
    have huniv : BadCrit ∪ BadNonCrit = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hpos : volume (Set.univ : Set (Fin d → ℂ)) ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty
    exact hpos (huniv ▸ hBad_zero_total)
  obtain ⟨coeff, hcoeff⟩ := hex_good
  refine ⟨coeff, ?_⟩
  let h := combine s coeff
  let Z := {x : C | atPoint h (f x) = 0}
  have htrans : ∀ x ∈ Z,
      mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun y =>
        h (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0 := by
    intro x hxZ
    have hx_notCrit : x ∉ Crit := by
      intro hxCrit
      exact hcoeff (Or.inl (Set.mem_biUnion hxCrit hxZ))
    have hx_in : x ∈ ⋃ y : {y : C // y ∉ Crit}, N y :=
      Set.mem_iUnion.mpr ⟨⟨x, hx_notCrit⟩, hN_mem ⟨x, hx_notCrit⟩⟩
    rw [← hT_cover] at hx_in
    simp only [Set.mem_iUnion] at hx_in
    obtain ⟨x₀, hx₀T, hxNx₀⟩ := hx_in
    have hcoeff_notBad : coeff ∉ Bad x₀ := fun hb =>
      hcoeff (Or.inr (Set.mem_biUnion hx₀T hb))
    exact hBad_spec x₀ coeff hcoeff_notBad x hxNx₀ hxZ
  refine ⟨?_, htrans⟩
  -- Deduce Z.Finite: Z is closed in compact C and every x ∈ Z is isolated
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    let p₀ := f x₀
    let W₀ : Set C := f ⁻¹' (U p₀)
    have hW₀_open : IsOpen W₀ := (hU p₀).1.preimage hf.continuous
    have hcont : ContinuousOn (fun y => h p₀ (chartAt (Coordinates n) p₀ (f y))) W₀ := by
      have hopen_im : IsOpen (chartAt (Coordinates n) p₀ '' U p₀) :=
        ((chartAt (Coordinates n) p₀).isOpen_image_iff_of_subset_source (hU p₀).2.2).mpr (hU p₀).1
      have hcomb_cont : ContinuousOn (h p₀) (chartAt (Coordinates n) p₀ '' U p₀) :=
        continuousOn_finsetSum _ fun i _ =>
          continuousOn_const.mul ((hVA.1 i).1 p₀).continuousOn
      have hchart_cont : ContinuousOn (fun y => chartAt (Coordinates n) p₀ (f y)) W₀ :=
        ((chartAt (Coordinates n) p₀).continuousOn.comp hf.continuous.continuousOn
          (fun y hy => (hU p₀).2.2 hy))
      exact hcomb_cont.comp hchart_cont (fun y hy => ⟨f y, hy, rfl⟩)
    let O : Set C := W₀ ∩ (fun y => h p₀ (chartAt (Coordinates n) p₀ (f y))) ⁻¹' {c : ℂ | c ≠ 0}
    have hO_open : IsOpen O := hcont.isOpen_inter_preimage hW₀_open isOpen_ne
    refine ⟨O, ?_, hO_open, (hU p₀).2.1, hx₀⟩
    intro y ⟨hyW₀, hyne⟩ hyZ
    apply hyne
    dsimp only [h]
    rw [hcomb_trans coeff p₀ (f y) (f y) ⟨hyW₀, (hU (f y)).2.1⟩]
    change L p₀ (f y) (chartAt (Coordinates n) p₀ (f y)) ^ m * atPoint h (f y) = 0
    rw [hyZ, mul_zero]
  have hZ_iso : ∀ x₀ ∈ Z, ∃ O : Set C, IsOpen O ∧ x₀ ∈ O ∧ O ∩ Z ⊆ {x₀} := by
    intro x₀ hx₀Z
    let p₀ := f x₀
    let W₀ : Set C := (chartAt (Coordinates 1) x₀).source ∩ f ⁻¹' (U p₀)
    have hW₀_open : IsOpen W₀ :=
      (chartAt (Coordinates 1) x₀).open_source.inter ((hU p₀).1.preimage hf.continuous)
    have hx₀_W₀ : x₀ ∈ W₀ := ⟨mem_chart_source _ x₀, (hU p₀).2.1⟩
    let F_x₀ : C → ℂ := fun y => h p₀ (chartAt (Coordinates n) p₀ (f y))
    have hF_mdiff : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) F_x₀ x₀ := by
      have hopen_im : IsOpen (chartAt (Coordinates n) p₀ '' U p₀) :=
        ((chartAt (Coordinates n) p₀).isOpen_image_iff_of_subset_source (hU p₀).2.2).mpr (hU p₀).1
      have hmem_im : chartAt (Coordinates n) p₀ p₀ ∈ chartAt (Coordinates n) p₀ '' U p₀ :=
        ⟨p₀, (hU p₀).2.1, rfl⟩
      have hcomb_diff : DifferentiableAt ℂ (h p₀) (chartAt (Coordinates n) p₀ p₀) :=
        DifferentiableAt.fun_sum fun i _ =>
          (differentiableAt_const _).mul (((hVA.1 i).1 p₀).differentiableAt (hopen_im.mem_nhds hmem_im))
      have hchart_mdiff : MDifferentiableAt (ComplexModel n) (ComplexModel n)
          (chartAt (Coordinates n) p₀) p₀ :=
        mdiffAt_chart p₀ p₀ (mem_chart_source _ p₀)
      exact (hcomb_diff.mdifferentiableAt.comp p₀ hchart_mdiff).comp x₀ (hf x₀)
    let z₀ : ℂ := chartAt (Coordinates 1) x₀ x₀ 0
    have hderiv_ne : deriv (fun w => F_x₀ ((chartAt (Coordinates 1) x₀).symm (e1 w))) z₀ ≠ 0 := by
      intro h0
      exact htrans x₀ hx₀Z
        ((mfderiv_scalar_eq_zero_iff_deriv_eq_zero x₀ x₀ hx₀_W₀.1 hF_mdiff).mpr h0)
    have hF_diff_z₀ : DifferentiableAt ℂ (fun w => F_x₀ ((chartAt (Coordinates 1) x₀).symm (e1 w))) z₀ := by
      have hz₀_tgt : e1 z₀ ∈ (chartAt (Coordinates 1) x₀).target := by
        rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).map_source hx₀_W₀.1
      have hsymm_z₀ : (chartAt (Coordinates 1) x₀).symm (e1 z₀) = x₀ := by
        rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1
      have hF_at : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) F_x₀
          ((chartAt (Coordinates 1) x₀).symm (e1 z₀)) := hsymm_z₀.symm ▸ hF_mdiff
      exact (hF_at.comp z₀ (chartAt_symm_mdifferentiableAt x₀ hz₀_tgt)).differentiableAt
    have hF_z₀ : F_x₀ ((chartAt (Coordinates 1) x₀).symm (e1 z₀)) = 0 := by
      have hsymm_z₀ : (chartAt (Coordinates 1) x₀).symm (e1 z₀) = x₀ := by
        rw [e1_eq_self]; exact (chartAt (Coordinates 1) x₀).left_inv hx₀_W₀.1
      rw [hsymm_z₀]; exact hx₀Z
    have hev_ne := hasDerivAt_isolated_zero hF_diff_z₀.hasDerivAt hF_z₀ hderiv_ne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
    obtain ⟨δ, hδ_pos, hδ_ne⟩ := hev_ne
    let O : Set C := W₀ ∩ (fun y => chartAt (Coordinates 1) x₀ y 0) ⁻¹' Metric.ball z₀ δ
    have hO_open : IsOpen O :=
      (((continuous_apply 0).comp_continuousOn (chartAt (Coordinates 1) x₀).continuousOn).mono
        Set.inter_subset_left).isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    refine ⟨O, hO_open, ⟨hx₀_W₀, Metric.mem_ball_self hδ_pos⟩, ?_⟩
    rintro y ⟨⟨hyW₀, hyB⟩, hyZ⟩
    by_contra hne
    have hz_ne : chartAt (Coordinates 1) x₀ y 0 ≠ z₀ := by
      intro heq
      apply hne
      have heq' : chartAt (Coordinates 1) x₀ y = chartAt (Coordinates 1) x₀ x₀ := by
        rw [← e1_eq_self (chartAt (Coordinates 1) x₀ y),
          ← e1_eq_self (chartAt (Coordinates 1) x₀ x₀), heq]
      exact (chartAt (Coordinates 1) x₀).injOn hyW₀.1 hx₀_W₀.1 heq'
    have hFy_zero : F_x₀ ((chartAt (Coordinates 1) x₀).symm (e1 (chartAt (Coordinates 1) x₀ y 0))) = 0 := by
      rw [e1_eq_self, (chartAt (Coordinates 1) x₀).left_inv hyW₀.1]
      dsimp only [F_x₀, h]
      rw [hcomb_trans coeff p₀ (f y) (f y) ⟨hyW₀.2, (hU (f y)).2.1⟩]
      change L p₀ (f y) (chartAt (Coordinates n) p₀ (f y)) ^ m * atPoint h (f y) = 0
      rw [hyZ, mul_zero]
    exact hδ_ne (Metric.mem_ball.mp hyB) hz_ne hFy_zero
  -- Compact + discrete → finite!
  classical
  have hZ_compact : IsCompact Z := hZ_closed.isCompact
  let O_fun : {x : C // x ∈ Z} → Set C := fun x => (hZ_iso x.1 x.2).choose
  have hO_open : ∀ x : {x : C // x ∈ Z}, IsOpen (O_fun x) := fun x =>
    (hZ_iso x.1 x.2).choose_spec.1
  obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover O_fun hO_open
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hZ_iso x hx).choose_spec.2.1⟩)
  refine ((t.image Subtype.val).finite_toSet).subset fun x hxZ => ?_
  have hxU := ht hxZ
  simp only [Set.mem_iUnion] at hxU
  obtain ⟨y, hy_t, hxOy⟩ := hxU
  have hxy : x = y.1 := (hZ_iso y.1 y.2).choose_spec.2.2 ⟨hxOy, hxZ⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy_t, hxy.symm⟩)

end ManifoldHelpers

end OMA.P_arxiv_2412_01811_R2_H2

theorem OMA.solution : OMA.R_arxiv_2412_01811_R2.H2 := by
  intro n _ X _ _ _ _ _ _ _ U L hU hL m d s hm hd hVA C _ _ _ _ _ _ _ f hf hnc
  exact OMA.P_arxiv_2412_01811_R2_H2.bertini_transverse_hyperplane U L hU hL m d s hm hd hVA f hf hnc
