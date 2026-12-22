import OMAReductions.R_mo_133797_R1
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

section

open scoped ContinuousMap

lemma liftCircle {B : Type} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] (f : C(B, Circle)) (b : B) :
    ∃ g : C(B, ℝ), Circle.exp ∘ g = f := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f b)
  obtain ⟨g, hg, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f b r hr
  exact ⟨g, hg.2⟩
end

section

open Filter Topology Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E₁ H₁} {J : ModelWithCorners 𝕜 E₂ H₂}
  {K : ModelWithCorners 𝕜 E₃ H₃}
  {A D X : Type*} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]
  [ChartedSpace H₁ A] [ChartedSpace H₂ D] [ChartedSpace H₃ X]
  {n : WithTop ℕ∞}

lemma localDiffeomorphAt_congr_near {f g : A → D} {x : A}
    (hf : IsLocalDiffeomorphAt I J n f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨φ, hx, he⟩ := hf
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hfg
  let r := φ.toOpenPartialHomeomorph.restrOpen U ho
  let ψ : PartialDiffeomorph I J A D n :=
    { toPartialEquiv := r.toPartialEquiv
      open_source := r.open_source
      open_target := r.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.mono fun _ h => h.1
      contMDiffOn_invFun := φ.contMDiffOn_invFun.mono fun _ h => h.1 }
  refine ⟨ψ, ⟨hx, hxU⟩, ?_⟩
  intro y hy
  exact (hU hy.2).symm.trans (he hy.1)

lemma localDiffeomorph_of_continuous_lift {p : D → X} {f : A → X} {g : A → D}
    (hp : IsLocalDiffeomorph J K n p)
    (hf : IsLocalDiffeomorph I K n f) (hg : Continuous g) (h : p ∘ g = f) :
    IsLocalDiffeomorph I J n g := by
  subst f
  intro x
  have hpx := hp (g x)
  apply localDiffeomorphAt_congr_near
    (IsLocalDiffeomorphAt.comp (K := J) (P := D) (hf x) hpx.localInverse_isLocalDiffeomorphAt)
  exact hpx.localInverse_eventuallyEq_left.comp_tendsto (hg.tendsto x)
end

section

open scoped Manifold ContDiff Topology

lemma localDiffeomorph_prodMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {H H' G G' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace G] [TopologicalSpace G']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' G'}
    {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace N] [TopologicalSpace N']
    [ChartedSpace H M] [ChartedSpace H' M'] [ChartedSpace G N] [ChartedSpace G' N']
    {n : WithTop ℕ∞} {f : M → M'} {g : N → N'}
    (hf : IsLocalDiffeomorph I I' n f) (hg : IsLocalDiffeomorph J J' n g) :
    IsLocalDiffeomorph (I.prod J) (I'.prod J') n (Prod.map f g) := by
  intro x
  obtain ⟨φ, hφx, hφ⟩ := hf x.1
  obtain ⟨ψ, hψx, hψ⟩ := hg x.2
  let r : PartialDiffeomorph (I.prod J) (I'.prod J') (M × N) (M' × N') n :=
    { toPartialEquiv := φ.toPartialEquiv.prod ψ.toPartialEquiv
      open_source := φ.open_source.prod ψ.open_source
      open_target := φ.open_target.prod ψ.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.prodMap ψ.contMDiffOn_toFun
      contMDiffOn_invFun := φ.contMDiffOn_invFun.prodMap ψ.contMDiffOn_invFun }
  refine ⟨r, ⟨hφx, hψx⟩, ?_⟩
  intro y hy
  exact Prod.ext (hφ hy.1) (hψ hy.2)
end

section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace TorusLifting

private lemma smooth_angle_germ {F : Circle → ℝ} {z : Circle}
    (hc : ContinuousAt F z) (h : Circle.exp ∘ F =ᶠ[𝓝 z] id) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ F z := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let D : Circle → ℂ := fun w => (w : ℂ) / (z : ℂ)
  have hD : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ D z :=
    (show ContDiff ℝ ∞ (fun u : ℂ => u / (z : ℂ)) from contDiff_id.div_const _).contMDiff.contMDiffAt.comp z contMDiff_coe_sphere.contMDiffAt
  have hd : D z = 1 := by simp [D]
  have hlog : ContDiffAt ℝ ∞ Complex.log (D z) :=
    (Complex.contDiffAt_log (x := D z) (n := ∞) (by rw [hd]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
  have hcand : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun w => F z + (Complex.log (D w)).im) z :=
    contMDiffAt_const.add (Complex.imCLM.contMDiff.contMDiffAt.comp z (hlog.contMDiffAt.comp z hD))
  apply hcand.congr_of_eventuallyEq
  have hsz : ∀ᶠ w in 𝓝 z, F w - F z ∈ Ioo (-Real.pi) Real.pi :=
    (hc.sub continuousAt_const).tendsto (by simpa using
      (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))
  have hz : Circle.exp (F z) = z := h.eq_of_nhds
  filter_upwards [hsz, h] with w hw he
  change Circle.exp (F w) = w at he
  have hD' : D w = (Circle.exp (F w - F z) : ℂ) := by
    simp [D, Circle.exp_sub, he, hz]
  change F w = F z + (Complex.log (D w)).im
  rw [hD', Complex.log_im, Circle.arg_exp hw.1 hw.2.le]
  abel

theorem circle_exp_localDiff : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  intro t
  obtain ⟨e, ht, he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph t
  have hinv : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm e.target := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply smooth_angle_germ (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz))
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    simpa only [he, Function.comp_apply, id_eq] using e.right_inv hw
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := hinv }, ht, ?_⟩
  · change ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (e : ℝ → Circle) e.source
    rw [← he]
    exact contMDiff_circleExp.contMDiffOn
  · intro y _
    exact congrFun he y

end TorusLifting
end

section

open scoped Manifold ContDiff

namespace TorusLifting

noncomputable def torusCoordBridge :
    Diffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))) (𝓡 4)
      (ℝ × ℝ × ℝ × ℝ) (EuclideanSpace ℝ (Fin 4)) ∞ := by
  let e : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ)]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ × ℝ)]
  exact e.toDiffeomorph

end TorusLifting
end

section
open OMA.S_mo_133797
open scoped Manifold ContDiff Topology ContinuousMap

namespace TorusLifting

abbrev FourReals := ℝ × ℝ × ℝ × ℝ
noncomputable abbrev FourRealModel := (𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))))

theorem lift_standard_torus
    (bridge : Diffeomorph FourRealModel (𝓡 4) FourReals (EuclideanSpace ℝ (Fin 4)) ∞) :
    OMA.R_mo_133797_R1.H2 := by
  intro B _ _ _ sc h
  letI := sc
  letI : LocallyPathConnectedSpace B :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) B
  obtain ⟨f, hinj, hlocal⟩ := h
  let b : B := Classical.arbitrary B
  have fc := hlocal.contMDiff.continuous
  obtain ⟨g₁,h₁⟩ := liftCircle ⟨fun x => (f x).1, fc.fst⟩ b
  obtain ⟨g₂,h₂⟩ := liftCircle ⟨fun x => (f x).2.1, fc.snd.fst⟩ b
  obtain ⟨g₃,h₃⟩ := liftCircle ⟨fun x => (f x).2.2.1, fc.snd.snd.fst⟩ b
  obtain ⟨g₄,h₄⟩ := liftCircle ⟨fun x => (f x).2.2.2, fc.snd.snd.snd⟩ b
  let g : C(B, FourReals) := g₁.prodMk (g₂.prodMk (g₃.prodMk g₄))
  let p : FourReals → Torus4 := Prod.map Circle.exp (Prod.map Circle.exp (Prod.map Circle.exp Circle.exp))
  have heq : p ∘ g = f := by
    funext x
    exact Prod.ext (congrFun h₁ x) (Prod.ext (congrFun h₂ x) (Prod.ext (congrFun h₃ x) (congrFun h₄ x)))
  have pg : IsLocalDiffeomorph FourRealModel TorusModel ∞ p :=
    localDiffeomorph_prodMap circle_exp_localDiff (localDiffeomorph_prodMap circle_exp_localDiff
      (localDiffeomorph_prodMap circle_exp_localDiff circle_exp_localDiff))
  have gi : Function.Injective g := (heq ▸ hinj : Function.Injective (p ∘ g)).of_comp
  have gl := localDiffeomorph_of_continuous_lift pg hlocal g.continuous heq
  refine ⟨bridge ∘ g, bridge.injective.comp gi, ?_⟩
  intro x
  exact IsLocalDiffeomorphAt.comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
    (gl x) (bridge.isLocalDiffeomorph (g x))

end TorusLifting
end

theorem OMA.solution : OMA.R_mo_133797_R1.H2 :=
  TorusLifting.lift_standard_torus TorusLifting.torusCoordBridge

