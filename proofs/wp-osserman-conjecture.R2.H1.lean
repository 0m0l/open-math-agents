import OMAReductions.R_wp_osserman_conjecture_R2

namespace OMA.P_wp_osserman_conjecture_R2_H1

open OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2
open Manifold Filter Topology
open scoped Manifold ContDiff BigOperators

private lemma coordDeriv_congr {f h : Model 2 → ℝ} {x : Model 2} {l : Fin 2}
    (hfh : f =ᶠ[𝓝 x] h) : coordinateDerivative l f x = coordinateDerivative l h x := by
  unfold coordinateDerivative
  rw [hfh.fderiv_eq]

private lemma coordDeriv_add {f h : Model 2 → ℝ} {x : Model 2} {l : Fin 2}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative l (fun y => f y + h y) x =
      coordinateDerivative l f x + coordinateDerivative l h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_add hf hh, ContinuousLinearMap.add_apply]

private lemma coordDeriv_sub {f h : Model 2 → ℝ} {x : Model 2} {l : Fin 2}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative l (fun y => f y - h y) x =
      coordinateDerivative l f x - coordinateDerivative l h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sub hf hh, ContinuousLinearMap.sub_apply]

private lemma coordDeriv_mul {f h : Model 2 → ℝ} {x : Model 2} {l : Fin 2}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative l (fun y => f y * h y) x =
      coordinateDerivative l f x * h x + f x * coordinateDerivative l h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_mul hf hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma coordDeriv_const_mul {f : Model 2 → ℝ} {c : ℝ} {x : Model 2} {l : Fin 2}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDerivative l (fun y => c * f y) x = c * coordinateDerivative l f x := by
  unfold coordinateDerivative
  rw [fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Model 2 → ℝ} {x : Model 2}
    {l : Fin 2} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordinateDerivative l (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, coordinateDerivative l (f a) x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum hf, ContinuousLinearMap.sum_apply]

private lemma coordDeriv_comm {f : Model 2 → ℝ} {x : Model 2} (i j : Fin 2)
    (hf : ContDiffAt ℝ 2 f x) :
    coordinateDerivative i (coordinateDerivative j f) x =
      coordinateDerivative j (coordinateDerivative i f) x := by
  have hsymm : (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
      (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have h1 : coordinateDerivative i (coordinateDerivative j f) x =
      (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) := by
    unfold coordinateDerivative
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev : (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ (fderiv ℝ f) := rfl
    rw [hev, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hdiff]
    simp
  have h2 : coordinateDerivative j (coordinateDerivative i f) x =
      (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) := by
    unfold coordinateDerivative
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev : (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ f) := rfl
    rw [hev, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hdiff]
    simp
  rw [h1, h2, hsymm]

private lemma chartMetric_symm {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (x : Model 2) (i j : Fin 2) :
    chartMetric g p x i j = chartMetric g p x j i :=
  g.symm _ _ _

private lemma model2_eq_sum (u : Model 2) :
    u = ∑ i : Fin 2, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_two, EuclideanSpace.single_apply]

private lemma chartMetric_quad_eq {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (x u : Model 2) :
    ∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j =
      g.inner ((chartAt (Model 2) p).symm x)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x u)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x u) := by
  let inv := (chartAt (Model 2) p).symm
  let D := mfderiv (𝓡 2) (𝓡 2) inv x
  let e0 : TangentSpace (𝓡 2) x := EuclideanSpace.single 0 1
  let e1 : TangentSpace (𝓡 2) x := EuclideanSpace.single 1 1
  have hsum : (u : TangentSpace (𝓡 2) x) = u 0 • e0 + u 1 • e1 := by
    have h := model2_eq_sum u
    rw [Fin.sum_univ_two] at h
    exact h
  have hu : D (u : TangentSpace (𝓡 2) x) = u 0 • D e0 + u 1 • D e1 := by
    calc D (u : TangentSpace (𝓡 2) x) = D (u 0 • e0 + u 1 • e1) := congrArg D hsum
      _ = u 0 • D e0 + u 1 • D e1 := by rw [D.map_add, D.map_smul, D.map_smul]
  change ∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j =
    g.inner (inv x) (D (u : TangentSpace (𝓡 2) x)) (D (u : TangentSpace (𝓡 2) x))
  rw [hu]
  simp only [map_add, ContinuousLinearMap.add_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, chartMetric, inv, D, e0, e1]
  ring

private lemma chartMetric_posDef {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) {u : Model 2} (hu : u ≠ 0) :
    0 < ∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j := by
  rw [chartMetric_quad_eq]
  refine g.pos _ _ ?_
  intro hzero
  apply hu
  let e := chartAt (Model 2) p
  have hinv_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := contMDiffOn_chart_symm
  have he_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source := contMDiffOn_chart
  have hinv_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm x :=
    (hinv_on x hx).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (e.open_target.mem_nhds hx)
  have he_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e (e.symm x) :=
    (he_on (e.symm x) (e.map_target hx)).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt (e.open_source.mem_nhds (e.map_target hx))
  have hcomp : mfderiv (𝓡 2) (𝓡 2) (e ∘ e.symm) x =
      (mfderiv (𝓡 2) (𝓡 2) e (e.symm x)).comp (mfderiv (𝓡 2) (𝓡 2) e.symm x) :=
    mfderiv_comp x he_diff hinv_diff
  have hid : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hderiv_id : mfderiv (𝓡 2) (𝓡 2) (e ∘ e.symm) x =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x) := by
    rw [hid.mfderiv_eq, mfderiv_id]
  have happly := congrArg
    (fun L : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x => L (u : TangentSpace (𝓡 2) x))
    (hderiv_id.symm.trans hcomp)
  change u = mfderiv (𝓡 2) (𝓡 2) e (e.symm x) (mfderiv (𝓡 2) (𝓡 2) e.symm x u) at happly
  rw [hzero, map_zero] at happly
  exact happly

private lemma chartMetric_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => chartMetric g p y i j) x := by
  let e := chartAt (Model 2) p
  have hinv_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := contMDiffOn_chart_symm
  have htm_on : ContMDiffOn (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target)
      (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    hinv_on.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
  have hvec : ∀ k : Fin 2, ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y : Model 2 => (Bundle.TotalSpace.mk' (Model 2) (e.symm y)
        (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single k 1)) :
        TangentBundle (𝓡 2) M)) x := by
    intro k
    let p₀ : TangentBundle (𝓡 2) (Model 2) :=
      Bundle.TotalSpace.mk' (Model 2) x (EuclideanSpace.single k 1)
    have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Model 2) → Model 2) ⁻¹' e.target) :=
      e.open_target.preimage (FiberBundle.continuous_proj (Model 2) (TangentSpace (𝓡 2) (M := Model 2)))
    have htm_at : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞
        (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target) p₀ :=
      (htm_on p₀ hx).contMDiffAt (hopen.mem_nhds hx)
    have hsec : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
        (fun y : Model 2 => (Bundle.TotalSpace.mk' (Model 2) y (EuclideanSpace.single k 1) :
          TangentBundle (𝓡 2) (Model 2))) x := by
      rw [ContMDiffAt, Bundle.contMDiffWithinAt_totalSpace]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      simpa using contMDiffWithinAt_const (c := EuclideanSpace.single k (1 : ℝ))
    have hcomp := htm_at.comp x hsec
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    change Bundle.TotalSpace.mk' (Model 2) (e.symm y)
      (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single k 1)) =
      Bundle.TotalSpace.mk' (Model 2) (e.symm y)
        (mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target y (EuclideanSpace.single k 1))
    rw [mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffOn y hy)
      ((hinv_on y hy).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (e.open_target.mem_nhds hy))]
  have hclm : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (e.symm y)
        (g.inner (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single j 1)))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
    · exact (g.contMDiff (e.symm x)).comp x ((hinv_on x hx).contMDiffAt (e.open_target.mem_nhds hx))
    · exact hvec i
    · exact hvec j
  have hmdiff : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => chartMetric g p y i j) x :=
    (Bundle.contMDiffWithinAt_totalSpace.mp hclm).2
  exact contMDiffAt_iff_contDiffAt.mp hmdiff

private lemma g00_pos {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) : 0 < chartMetric g p x 0 0 := by
  have h := chartMetric_posDef g p hx (u := EuclideanSpace.single 0 1) (by
    intro heq
    have := congrArg (fun v : Model 2 => v 0) heq
    simp [EuclideanSpace.single_apply] at this)
  simpa [Fin.sum_univ_two, EuclideanSpace.single_apply] using h

private lemma det_pos {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) :
    0 < chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2 := by
  have h00 := g00_pos g p hx
  let u : Model 2 := chartMetric g p x 0 1 • EuclideanSpace.single 0 1 -
    chartMetric g p x 0 0 • EuclideanSpace.single 1 1
  have hu : u ≠ 0 := by
    intro heq
    have h1 := congrArg (fun v : Model 2 => v 1) heq
    simp [u, EuclideanSpace.single_apply] at h1
    linarith
  have hq := chartMetric_posDef g p hx hu
  have hsym := chartMetric_symm g p x 1 0
  have hcalc : ∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j =
      chartMetric g p x 0 0 *
        (chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2) := by
    simp only [Fin.sum_univ_two, u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [hsym]
    ring
  rw [hcalc] at hq
  nlinarith

private lemma chartMetric_inv_mul {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) :
    chartMetric g p x * (chartMetric g p x)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  have hsym := chartMetric_symm g p x 1 0
  have hd := det_pos g p hx
  rw [hsym]
  nlinarith

private lemma chartMetric_mul_inv {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) :
    (chartMetric g p x)⁻¹ * chartMetric g p x = 1 := by
  refine Matrix.nonsing_inv_mul _ ?_
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  have hsym := chartMetric_symm g p x 1 0
  have hd := det_pos g p hx
  rw [hsym]
  nlinarith

private lemma chartMetric_inv_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => ((chartMetric g p y)⁻¹) a b) x := by
  have hd0 : (chartMetric g p x).det ≠ 0 := by
    rw [Matrix.det_fin_two, chartMetric_symm g p x 1 0]
    have hd := det_pos g p hx
    nlinarith
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => (chartMetric g p y).det) x := by
    have heq : (fun y => (chartMetric g p y).det) =
        fun y => chartMetric g p y 0 0 * chartMetric g p y 1 1 -
          chartMetric g p y 0 1 * chartMetric g p y 1 0 := by
      ext y; exact Matrix.det_fin_two _
    rw [heq]
    exact ((chartMetric_contDiffAt g p hx 0 0).mul (chartMetric_contDiffAt g p hx 1 1)).sub
      ((chartMetric_contDiffAt g p hx 0 1).mul (chartMetric g p |> fun _ => chartMetric_contDiffAt g p hx 1 0))
  have hadj_cd : ContDiffAt ℝ ∞ (fun y => (Matrix.adjugate (chartMetric g p y)) a b) x := by
    fin_cases a <;> fin_cases b
    · simpa [Matrix.adjugate_fin_two] using chartMetric_contDiffAt g p hx 1 1
    · simpa [Matrix.adjugate_fin_two] using (chartMetric_contDiffAt g p hx 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (chartMetric_contDiffAt g p hx 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using chartMetric_contDiffAt g p hx 0 0
  have hformula : (fun y => ((chartMetric g p y)⁻¹) a b) =
      fun y => (chartMetric g p y).det⁻¹ * (Matrix.adjugate (chartMetric g p y)) a b := by
    ext y
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hformula]
  exact (hdet_cd.inv hd0).mul hadj_cd

private lemma coordDeriv_contDiffAt_two {f : Model 2 → ℝ} {x : Model 2}
    (hf : ContDiffAt ℝ ∞ f x) (l : Fin 2) :
    ContDiffAt ℝ 2 (coordinateDerivative l f) x := by
  have h3 : ContDiffAt ℝ (2 + 1) f x := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := h3.fderiv_right le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).contDiff.contDiffAt.comp x h1

private lemma christoffel_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (a i j : Fin 2) :
    ContDiffAt ℝ 2 (fun y => christoffel (chartMetric g p) y a i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun b _ => ?_)
  refine ((chartMetric_inv_contDiffAt g p hx a b).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mul ?_
  have hcd : ∀ r s l : Fin 2, ContDiffAt ℝ 2 (coordinateDerivative l (fun y => chartMetric g p y r s)) x :=
    fun r s l => coordDeriv_contDiffAt_two (chartMetric_contDiffAt g p hx r s) l
  exact ((hcd j b i).add (hcd i b j)).sub (hcd i j b)

private lemma metric_compat {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (l i j : Fin 2) :
    coordinateDerivative l (fun y => chartMetric g p y i j) x =
      ∑ b : Fin 2, (christoffel (chartMetric g p) x b l i * chartMetric g p x b j +
        christoffel (chartMetric g p) x b l j * chartMetric g p x i b) := by
  let G := chartMetric g p x
  have hmul : ∀ r s : Fin 2, ∑ b : Fin 2, G r b * G⁻¹ b s = if r = s then 1 else 0 := by
    intro r s
    have h := congrFun (congrFun (chartMetric_inv_mul g p hx) r) s
    simpa [Matrix.mul_apply, Matrix.one_apply, G] using h
  have hlower : ∀ u v w : Fin 2,
      ∑ b : Fin 2, G u b * christoffel (chartMetric g p) x b v w =
        (1 / 2 : ℝ) * (coordinateDerivative v (fun y => chartMetric g p y w u) x +
          coordinateDerivative w (fun y => chartMetric g p y v u) x -
          coordinateDerivative u (fun y => chartMetric g p y v w) x) := by
    intro u v w
    unfold christoffel
    simp only [Fin.sum_univ_two, G]
    have h00 := hmul u 0
    have h01 := hmul u 1
    simp only [Fin.sum_univ_two, G] at h00 h01
    fin_cases u <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at h00 h01 ⊢ <;>
      linear_combination
        (1 / 2 : ℝ) * (coordinateDerivative v (fun y => chartMetric g p y w 0) x +
          coordinateDerivative w (fun y => chartMetric g p y v 0) x -
          coordinateDerivative 0 (fun y => chartMetric g p y v w) x) * h00 +
        (1 / 2 : ℝ) * (coordinateDerivative v (fun y => chartMetric g p y w 1) x +
          coordinateDerivative w (fun y => chartMetric g p y v 1) x -
          coordinateDerivative 1 (fun y => chartMetric g p y v w) x) * h01
  have h1 := hlower j l i
  have h2 := hlower i l j
  have hsym1 : ∀ y, chartMetric g p y i j = chartMetric g p y j i := fun y => chartMetric_symm g p y i j
  have hsym2 : ∀ y, chartMetric g p y l j = chartMetric g p y j l := fun y => chartMetric_symm g p y l j
  have hsym3 : ∀ y, chartMetric g p y l i = chartMetric g p y i l := fun y => chartMetric_symm g p y l i
  have hsum1 : ∑ b : Fin 2, christoffel (chartMetric g p) x b l i * G b j =
      ∑ b : Fin 2, G j b * christoffel (chartMetric g p) x b l i := by
    refine Finset.sum_congr rfl fun b _ => by dsimp [G]; rw [chartMetric_symm g p x b j, mul_comm]
  have hsum2 : ∑ b : Fin 2, christoffel (chartMetric g p) x b l j * G i b =
      ∑ b : Fin 2, G i b * christoffel (chartMetric g p) x b l j := by
    refine Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [Finset.sum_add_distrib, hsum1, hsum2, h1, h2]
  have heq1 : (fun y => chartMetric g p y i j) = (fun y => chartMetric g p y j i) := funext hsym1
  have heq2 : (fun y => chartMetric g p y l j) = (fun y => chartMetric g p y j l) := funext hsym2
  have heq3 : (fun y => chartMetric g p y l i) = (fun y => chartMetric g p y i l) := funext hsym3
  rw [heq1, heq2, heq3]
  ring

private lemma curvature_lower_skew {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (a k i j : Fin 2) :
    ∑ c : Fin 2, chartMetric g p x a c * curvature (chartMetric g p) x c i j k +
      ∑ c : Fin 2, chartMetric g p x k c * curvature (chartMetric g p) x c i j a = 0 := by
  let U := (chartAt (Model 2) p).target
  have hU : U ∈ 𝓝 x := (chartAt (Model 2) p).open_target.mem_nhds hx
  have hg_diff : ∀ r s : Fin 2, DifferentiableAt ℝ (fun y => chartMetric g p y r s) x :=
    fun r s => (chartMetric_contDiffAt g p hx r s).differentiableAt (by simp)
  have hgam_diff : ∀ c r s : Fin 2, DifferentiableAt ℝ (fun y => christoffel (chartMetric g p) y c r s) x :=
    fun c r s => (christoffel_contDiffAt g p hx c r s).differentiableAt (by simp)
  have hderiv : ∀ l m : Fin 2,
      coordinateDerivative l (coordinateDerivative m (fun y => chartMetric g p y a k)) x =
        ∑ c : Fin 2,
          (coordinateDerivative l (fun y => christoffel (chartMetric g p) y c m a) x * chartMetric g p x c k +
           christoffel (chartMetric g p) x c m a * coordinateDerivative l (fun y => chartMetric g p y c k) x +
           (coordinateDerivative l (fun y => christoffel (chartMetric g p) y c m k) x * chartMetric g p x a c +
            christoffel (chartMetric g p) x c m k * coordinateDerivative l (fun y => chartMetric g p y a c) x)) := by
    intro l m
    have hEq : coordinateDerivative m (fun y => chartMetric g p y a k) =ᶠ[𝓝 x]
        fun y => ∑ c : Fin 2, (christoffel (chartMetric g p) y c m a * chartMetric g p y c k +
          christoffel (chartMetric g p) y c m k * chartMetric g p y a c) := by
      filter_upwards [hU] with y hy
      exact metric_compat g p hy m a k
    rw [coordDeriv_congr hEq, coordDeriv_sum Finset.univ]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hm1 : DifferentiableAt ℝ (fun y => christoffel (chartMetric g p) y c m a * chartMetric g p y c k) x :=
        (hgam_diff c m a).mul (hg_diff c k)
      have hm2 : DifferentiableAt ℝ (fun y => christoffel (chartMetric g p) y c m k * chartMetric g p y a c) x :=
        (hgam_diff c m k).mul (hg_diff a c)
      rw [coordDeriv_add hm1 hm2,
        coordDeriv_mul (hgam_diff c m a) (hg_diff c k),
        coordDeriv_mul (hgam_diff c m k) (hg_diff a c)]
    · intro c _
      exact ((hgam_diff c m a).mul (hg_diff c k)).add ((hgam_diff c m k).mul (hg_diff a c))
  have hcomm : coordinateDerivative i (coordinateDerivative j (fun y => chartMetric g p y a k)) x -
      coordinateDerivative j (coordinateDerivative i (fun y => chartMetric g p y a k)) x = 0 := by
    have hcd2 : ContDiffAt ℝ 2 (fun y => chartMetric g p y a k) x :=
      (chartMetric_contDiffAt g p hx a k).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    rw [coordDeriv_comm i j hcd2, sub_self]
  rw [hderiv i j, hderiv j i] at hcomm
  -- Substitute metric_compat into the derivative of g terms inside hcomm
  have hmc : ∀ l r s : Fin 2,
      coordinateDerivative l (fun y => chartMetric g p y r s) x =
        ∑ b : Fin 2, (christoffel (chartMetric g p) x b l r * chartMetric g p x b s +
          christoffel (chartMetric g p) x b l s * chartMetric g p x r b) :=
    fun l r s => metric_compat g p hx l r s
  have hsym : chartMetric g p x 1 0 = chartMetric g p x 0 1 := chartMetric_symm g p x 1 0
  have hcsym : ∀ c : Fin 2, christoffel (chartMetric g p) x c 1 0 =
      christoffel (chartMetric g p) x c 0 1 := by
    intro c
    unfold christoffel
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq : (fun y => chartMetric g p y 1 0) = (fun y => chartMetric g p y 0 1) :=
      funext fun y => chartMetric_symm g p y 1 0
    rw [heq]
    ring
  unfold curvature
  simp only [hmc, Fin.sum_univ_two] at hcomm ⊢
  fin_cases a <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one] at hcomm ⊢ <;>
    simp only [hsym, hcsym 0, hcsym 1] at hcomm ⊢ <;>
    linear_combination hcomm

private noncomputable def gaussCurv (g : Model 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Model 2) : ℝ :=
  (∑ c : Fin 2, g x 0 c * curvature g x c 0 1 1) /
    (g x 0 0 * g x 1 1 - g x 0 1 ^ 2)

private lemma curvature_2d {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (a i j k : Fin 2) :
    curvature (chartMetric g p) x a i j k =
      gaussCurv (chartMetric g p) x *
        ((if a = i then 1 else 0) * chartMetric g p x j k -
         (if a = j then 1 else 0) * chartMetric g p x i k) := by
  let G := chartMetric g p x
  let R := curvature (chartMetric g p) x
  let K := gaussCurv (chartMetric g p) x
  have hdet : G 0 0 * G 1 1 - G 0 1 ^ 2 ≠ 0 := ne_of_gt (det_pos g p hx)
  have hsym : G 1 0 = G 0 1 := chartMetric_symm g p x 1 0
  have hR_ij : ∀ c u v w : Fin 2, R c u v w = - R c v u w := by
    intro c u v w
    unfold R curvature
    simp only [Fin.sum_univ_two]
    ring
  have hlow : ∀ u w p1 p2 : Fin 2,
      ∑ c : Fin 2, G u c * R c p1 p2 w =
        K * (G u p1 * G w p2 - G u p2 * G w p1) := by
    intro u w p1 p2
    by_cases hp : p1 = p2
    · subst hp
      have hzero : ∀ c, R c p1 p1 w = 0 := fun c => by linarith [hR_ij c p1 p1 w]
      simp [hzero]
    · by_cases huw : u = w
      · subst huw
        have hsk := curvature_lower_skew g p hx u u p1 p2
        have hzero : ∑ c : Fin 2, G u c * R c p1 p2 u = 0 := by linarith [hsk]
        rw [hzero]
        ring
      · have h0101 : ∑ c : Fin 2, G 0 c * R c 0 1 1 = K * (G 0 0 * G 1 1 - G 0 1 ^ 2) := by
          unfold K gaussCurv G R
          exact (div_mul_cancel₀ _ hdet).symm
        have hsk_0101 : ∑ c : Fin 2, G 0 c * R c 0 1 1 + ∑ c : Fin 2, G 1 c * R c 0 1 0 = 0 :=
          curvature_lower_skew g p hx 0 1 0 1
        have hflip : ∀ u' w' : Fin 2,
            ∑ c : Fin 2, G u' c * R c 1 0 w' = - ∑ c : Fin 2, G u' c * R c 0 1 w' := by
          intro u' w'
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hR_ij c 1 0 w', mul_neg]
        fin_cases u <;> fin_cases w <;> fin_cases p1 <;> fin_cases p2
        all_goals dsimp only [Fin.zero_eta, Fin.mk_one] at hp huw ⊢
        all_goals try exact absurd rfl hp
        all_goals try exact absurd rfl huw
        · -- (0, 1, 0, 1)
          change ∑ c, G 0 c * R c 0 1 1 = K * (G 0 0 * G 1 1 - G 0 1 * G 1 0)
          rw [h0101, hsym]; ring
        · -- (0, 1, 1, 0)
          change ∑ c, G 0 c * R c 1 0 1 = K * (G 0 1 * G 1 0 - G 0 0 * G 1 1)
          rw [hflip 0 1, h0101, hsym]; ring
        · -- (1, 0, 0, 1)
          change ∑ c, G 1 c * R c 0 1 0 = K * (G 1 0 * G 0 1 - G 1 1 * G 0 0)
          have h1001 : ∑ c : Fin 2, G 1 c * R c 0 1 0 = - ∑ c : Fin 2, G 0 c * R c 0 1 1 := by
            linarith [hsk_0101]
          rw [h1001, h0101, hsym]; ring
        · -- (1, 0, 1, 0)
          change ∑ c, G 1 c * R c 1 0 0 = K * (G 1 1 * G 0 0 - G 1 0 * G 0 1)
          have h1001 : ∑ c : Fin 2, G 1 c * R c 0 1 0 = - ∑ c : Fin 2, G 0 c * R c 0 1 1 := by
            linarith [hsk_0101]
          rw [hflip 1 0, h1001, h0101, hsym]; ring
  -- Recover R a i j k by multiplying hlow on the left by G⁻¹
  have hinv := chartMetric_mul_inv g p hx
  have hinv_entry : ∀ r s : Fin 2, ∑ u : Fin 2, G⁻¹ r u * G u s = if r = s then 1 else 0 := by
    intro r s
    have h := congrFun (congrFun hinv r) s
    simpa [Matrix.mul_apply, Matrix.one_apply, G] using h
  have hsum : R a i j k = ∑ u : Fin 2, G⁻¹ a u * (∑ c : Fin 2, G u c * R c i j k) := by
    have h0 := hinv_entry a 0
    have h1 := hinv_entry a 1
    simp only [Fin.sum_univ_two] at h0 h1 ⊢
    fin_cases a <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at h0 h1 ⊢ <;>
      linear_combination - R 0 i j k * h0 - R 1 i j k * h1
  change R a i j k = K * ((if a = i then 1 else 0) * G j k - (if a = j then 1 else 0) * G i k)
  rw [hsum]
  simp only [hlow]
  have hi := hinv_entry a i
  have hj := hinv_entry a j
  have hki : G k i = G i k := chartMetric_symm g p x k i
  have hkj : G k j = G j k := chartMetric_symm g p x k j
  simp only [Fin.sum_univ_two] at hi hj ⊢
  rw [hki, hkj]
  linear_combination K * G j k * hi - K * G i k * hj

private lemma charpoly_fin_two_coeff_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly.coeff 1 = -(M 0 0 + M 1 1) := by
  rw [Matrix.charpoly_fin_two]
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Matrix.trace_fin_two]

private lemma jacobi_charpoly_coeff_one {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) {u : Model 2}
    (hu : (∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j) = 1) :
    (jacobi (chartMetric g p) x u).charpoly.coeff 1 = - gaussCurv (chartMetric g p) x := by
  rw [charpoly_fin_two_coeff_one]
  unfold jacobi
  simp only [curvature_2d g p hx, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul,
    sub_zero, zero_sub]
  simp only [Fin.sum_univ_two] at hu
  have hsym := chartMetric_symm g p x 1 0
  rw [hsym] at hu ⊢
  linear_combination - gaussCurv (chartMetric g p) x * hu

private lemma covariantCurvature_const_K {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (c : ℝ)
    (hK : ∀ y ∈ (chartAt (Model 2) p).target, gaussCurv (chartMetric g p) y = c)
    {x : Model 2} (hx : x ∈ (chartAt (Model 2) p).target) (a l i j k : Fin 2) :
    covariantCurvature (chartMetric g p) x a l i j k = 0 := by
  have hU : (chartAt (Model 2) p).target ∈ 𝓝 x := (chartAt (Model 2) p).open_target.mem_nhds hx
  have hR_eq : (fun y => curvature (chartMetric g p) y a i j k) =ᶠ[𝓝 x]
      fun y => c * ((if a = i then (1 : ℝ) else 0) * chartMetric g p y j k -
        (if a = j then (1 : ℝ) else 0) * chartMetric g p y i k) := by
    filter_upwards [hU] with y hy
    rw [curvature_2d g p hy, hK y hy]
  have hg_diff : ∀ r s : Fin 2, DifferentiableAt ℝ (fun y => chartMetric g p y r s) x :=
    fun r s => (chartMetric_contDiffAt g p hx r s).differentiableAt (by simp)
  have hd : coordinateDerivative l (fun y => curvature (chartMetric g p) y a i j k) x =
      c * ((if a = i then (1 : ℝ) else 0) * coordinateDerivative l (fun y => chartMetric g p y j k) x -
        (if a = j then (1 : ℝ) else 0) * coordinateDerivative l (fun y => chartMetric g p y i k) x) := by
    rw [coordDeriv_congr hR_eq, coordDeriv_const_mul]
    · rw [coordDeriv_sub ((hg_diff j k).const_mul _) ((hg_diff i k).const_mul _),
        coordDeriv_const_mul (hg_diff j k), coordDeriv_const_mul (hg_diff i k)]
    · exact ((hg_diff j k).const_mul _).sub ((hg_diff i k).const_mul _)
  unfold covariantCurvature
  rw [hd, metric_compat g p hx l j k, metric_compat g p hx l i k]
  simp only [curvature_2d g p hx, hK x hx, Fin.sum_univ_two]
  have hsym := chartMetric_symm g p x 1 0
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, one_mul, zero_mul,
      sub_zero, zero_sub] <;>
    (try rw [hsym]) <;>
    ring

private lemma sectionalNumerator_const_K {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (c : ℝ)
    {x : Model 2} (hK : gaussCurv (chartMetric g p) x = c)
    (hx : x ∈ (chartAt (Model 2) p).target) (u v : Model 2) :
    sectionalNumerator (chartMetric g p) x u v =
      c * ((chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2) *
        (u 0 * v 1 - u 1 * v 0) ^ 2) := by
  unfold sectionalNumerator
  simp only [curvature_2d g p hx, hK, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
    one_mul, zero_mul, sub_zero, zero_sub]
  have hsym := chartMetric_symm g p x 1 0
  rw [hsym]
  ring

private lemma det_ne_zero_of_linIndep {u v : Model 2}
    (hli : LinearIndependent ℝ (![u, v] : Fin 2 → Model 2)) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hdet
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · have hu : u = 0 := by ext k; fin_cases k <;> assumption
      have hne : (![u, v] : Fin 2 → Model 2) 0 ≠ 0 := hli.ne_zero 0
      exact hne hu
    · have hv0 : v 0 = 0 := by
        have hmul : u 1 * v 0 = 0 := by rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        exact (mul_eq_zero.mp hmul).resolve_left hu1
      have hcomb : v 1 • (![u, v] : Fin 2 → Model 2) 0 + (-u 1) • (![u, v] : Fin 2 → Model 2) 1 = 0 := by
        ext k
        fin_cases k <;> simp [hu0, hv0] <;> ring
      have hcoef := Fintype.linearIndependent_iff.mp hli ![v 1, -u 1] (by
        simpa [Fin.sum_univ_two] using hcomb) 1
      simp at hcoef
      exact hu1 hcoef
  · have hcomb : (-v 0) • (![u, v] : Fin 2 → Model 2) 0 + u 0 • (![u, v] : Fin 2 → Model 2) 1 = 0 := by
      ext k
      fin_cases k
      · simp; ring
      · simp; linarith
    have hcoef := Fintype.linearIndependent_iff.mp hli ![-v 0, u 0] (by
      simpa [Fin.sum_univ_two] using hcomb) 1
    simp at hcoef
    exact hu0 hcoef

theorem main : H1 := by
  intro M _ _ _ _ _ _ g hOss
  obtain ⟨P, hP⟩ := hOss
  let c : ℝ := - P.coeff 1
  have hK_const : ∀ (p : M), ∀ x ∈ (chartAt (Model 2) p).target,
      gaussCurv (chartMetric g p) x = c := by
    intro p x hx
    have h00 : 0 < chartMetric g p x 0 0 := g00_pos g p hx
    let u : Model 2 := (1 / Real.sqrt (chartMetric g p x 0 0)) • EuclideanSpace.single 0 1
    have hu : (∑ i : Fin 2, ∑ j : Fin 2, u i * u j * chartMetric g p x i j) = 1 := by
      simp only [Fin.sum_univ_two, u, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      have hsq : Real.sqrt (chartMetric g p x 0 0) * Real.sqrt (chartMetric g p x 0 0) =
          chartMetric g p x 0 0 := Real.mul_self_sqrt (le_of_lt h00)
      have hne : Real.sqrt (chartMetric g p x 0 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h00)
      field_simp [hne]
      linarith
    have hchar := congrArg (fun q => q.coeff 1) (hP p x hx u hu)
    rw [jacobi_charpoly_coeff_one g p hx hu] at hchar
    linarith [hchar]
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · right
    refine ⟨fun p x hx a l i j k => covariantCurvature_const_K g p c (hK_const p) hx a l i j k,
      Or.inr fun p x hx u v hli => ?_⟩
    rw [sectionalNumerator_const_K g p c (hK_const p x hx) hx u v]
    have hdet : 0 < chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2 :=
      det_pos g p hx
    have huv : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero (det_ne_zero_of_linIndep hli)
    have hprod : 0 < (chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2) *
        (u 0 * v 1 - u 1 * v 0) ^ 2 := mul_pos hdet huv
    nlinarith
  · left
    intro p x hx a i j k
    rw [curvature_2d g p hx, hK_const p x hx, hc_zero, zero_mul]
  · right
    refine ⟨fun p x hx a l i j k => covariantCurvature_const_K g p c (hK_const p) hx a l i j k,
      Or.inl fun p x hx u v hli => ?_⟩
    rw [sectionalNumerator_const_K g p c (hK_const p x hx) hx u v]
    have hdet : 0 < chartMetric g p x 0 0 * chartMetric g p x 1 1 - chartMetric g p x 0 1 ^ 2 :=
      det_pos g p hx
    have huv : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero (det_ne_zero_of_linIndep hli)
    exact mul_pos hc_pos (mul_pos hdet huv)

end OMA.P_wp_osserman_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2.H1 := OMA.P_wp_osserman_conjecture_R2_H1.main
