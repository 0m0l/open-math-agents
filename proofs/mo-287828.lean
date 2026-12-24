import OMAStatements.S_mo_287828
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Mo287828Disproof

open OMA.S_mo_287828
open scoped Manifold ContDiff BigOperators Topology Matrix

private lemma smoothVF_at_iff {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (X : VF n N) (p : N) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun q => Bundle.TotalSpace.mk' (Euc n) q (X q)) p ↔
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n) ∞
      (fun q => tangentCoordChange (𝓡 n) q p q (X q)) p :=
  Bundle.contMDiffAt_section p

private lemma chart_smoothAt {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (p : N) {q : N} (hq : q ∈ (chartAt (Euc n) p).source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n) ∞ (chartAt (Euc n) p) q :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hq

private lemma chart_symm_smoothAt {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (p : N) {x : Euc n} (hx : x ∈ (chartAt (Euc n) p).target) :
    ContMDiffAt 𝓘(ℝ, Euc n) (𝓡 n) ∞ (chartAt (Euc n) p).symm x :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx

private lemma smoothAt_tangentCoordChange {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (x y q : N) (hqx : q ∈ (chartAt (Euc n) x).source)
    (hqy : q ∈ (chartAt (Euc n) y).source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n) ∞ (tangentCoordChange (𝓡 n) x y) q := by
  have hqx' : q ∈ (extChartAt (𝓡 n) x).source := by simpa using hqx
  have hqy' : q ∈ (extChartAt (𝓡 n) y).source := by simpa using hqy
  have hmem : extChartAt (𝓡 n) x q ∈
      ((extChartAt (𝓡 n) x).symm ≫ extChartAt (𝓡 n) y).source := by
    refine ⟨(extChartAt (𝓡 n) x).map_source hqx', ?_⟩
    change (chartAt (Euc n) x).symm ((chartAt (Euc n) x) q) ∈ (extChartAt (𝓡 n) y).source
    rwa [(chartAt (Euc n) x).left_inv hqx]
  have hsrc_eq : ((extChartAt (𝓡 n) x).symm ≫ extChartAt (𝓡 n) y).source =
      ((chartAt (Euc n) x).symm.trans (chartAt (Euc n) y)).source := by
    ext u; simp [extChartAt]
  have hopen_src : IsOpen (((extChartAt (𝓡 n) x).symm ≫ extChartAt (𝓡 n) y).source) :=
    hsrc_eq ▸ ((chartAt (Euc n) x).symm.trans (chartAt (Euc n) y)).open_source
  have : IsManifold (𝓡 n) (∞ + 1) N := by
    have heq : (∞ : ℕ∞ω) + 1 = ∞ := by simp
    rw [heq]; infer_instance
  have hcd : ContDiffAt ℝ ∞
      (fderivWithin ℝ (extChartAt (𝓡 n) y ∘ (extChartAt (𝓡 n) x).symm) (Set.range (𝓡 n)))
      (extChartAt (𝓡 n) x q) :=
    (contDiffOn_fderiv_coord_change (I := 𝓡 n) (n := ∞)
      (achart (Euc n) x) (achart (Euc n) y)).contDiffAt (hopen_src.mem_nhds hmem)
  exact hcd.contMDiffAt.comp q (contMDiffAt_extChartAt' (I := 𝓡 n) hqx)

private lemma mfderiv_chart_apply {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (p q : N) (hq : q ∈ (chartAt (Euc n) p).source) (v : TangentSpace (𝓡 n) q) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q v =
      tangentCoordChange (𝓡 n) q p q v := by
  have hch : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q :=
    (chart_smoothAt p hq).mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q : Euc n →L[ℝ] Euc n) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 n) q (chartAt (Euc n) p))
        (Set.range (𝓡 n)) (extChartAt (𝓡 n) q q) := if_pos hch
  change (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q : Euc n →L[ℝ] Euc n) v = _
  rw [hdef]
  simp only [writtenInExtChartAt, tangentCoordChange_def, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply, Function.comp_def, id_eq]
  rfl

private lemma mfderiv_chart_symm_apply {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (p q : N) (hq : q ∈ (chartAt (Euc n) p).source) (w : Euc n) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q) w =
      tangentCoordChange (𝓡 n) p q q w := by
  have hsy : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q) :=
    (chart_symm_smoothAt p ((chartAt (Euc n) p).map_source hq)).mdifferentiableAt (by simp)
  have hleft : (chartAt (Euc n) p).symm (chartAt (Euc n) p q) = q :=
    (chartAt (Euc n) p).left_inv hq
  have hdef : (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q) :
      Euc n →L[ℝ] Euc n) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 n) (chartAt (Euc n) p q)
        (chartAt (Euc n) p).symm) (Set.range (𝓡 n))
        (extChartAt (𝓡 n) (chartAt (Euc n) p q) (chartAt (Euc n) p q)) := if_pos hsy
  change (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q) :
    Euc n →L[ℝ] Euc n) w = _
  rw [hdef, tangentCoordChange_def]
  simp only [writtenInExtChartAt, hleft, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_def, id_eq]
  rfl

private lemma chart_mfderiv_equiv {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (p q : N) (hq : q ∈ (chartAt (Euc n) p).source) :
    (∀ v : TangentSpace (𝓡 n) q,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q v) : Euc n) = v) ∧
    (∀ w : Euc n,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p).symm (chartAt (Euc n) p q) w) : Euc n) = w) := by
  have hqp : q ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact hq
  have hqq : q ∈ (extChartAt (𝓡 n) q).source := mem_extChartAt_source q
  refine ⟨fun v => ?_, fun w => ?_⟩
  · exact (congr_arg _ (mfderiv_chart_apply p q hq v)).trans
      ((mfderiv_chart_symm_apply p q hq _).trans
        ((tangentCoordChange_comp (I := 𝓡 n) (w := q) (x := p) (y := q) (z := q) (v := v)
          ⟨⟨hqq, hqp⟩, hqq⟩).trans (tangentCoordChange_self hqq)))
  · exact (congr_arg _ (mfderiv_chart_symm_apply p q hq w)).trans
      ((mfderiv_chart_apply p q hq _).trans
        ((tangentCoordChange_comp (I := 𝓡 n) (w := p) (x := q) (y := p) (z := q) (v := w)
          ⟨⟨hqp, hqq⟩, hqp⟩).trans (tangentCoordChange_self hqp)))

private lemma isSmoothVF_zero {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] :
    IsSmoothVF (fun p : N => (0 : TangentSpace (𝓡 n) p)) := by
  intro p
  rw [smoothVF_at_iff]
  exact (contMDiffAt_const (c := (0 : Euc n))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => map_zero (tangentCoordChange (𝓡 n) q p q))

private lemma isSmoothVF_add {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X Y : VF n N} (hX : IsSmoothVF X) (hY : IsSmoothVF Y) :
    IsSmoothVF (fun p => X p + Y p) := by
  intro p
  rw [smoothVF_at_iff]
  exact (((smoothVF_at_iff X p).mp (hX p)).add
    ((smoothVF_at_iff Y p).mp (hY p))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => map_add (tangentCoordChange (𝓡 n) q p q) (X q) (Y q))

private lemma isSmoothVF_sub {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X Y : VF n N} (hX : IsSmoothVF X) (hY : IsSmoothVF Y) :
    IsSmoothVF (fun p => X p - Y p) := by
  intro p
  rw [smoothVF_at_iff]
  exact (((smoothVF_at_iff X p).mp (hX p)).sub
    ((smoothVF_at_iff Y p).mp (hY p))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => map_sub (tangentCoordChange (𝓡 n) q p q) (X q) (Y q))

private lemma isSmoothVF_smul {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {f : N → ℝ} {X : VF n N}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hX : IsSmoothVF X) :
    IsSmoothVF (fun p => f p • X p) := by
  intro p
  rw [smoothVF_at_iff]
  exact ((hf p).smul ((smoothVF_at_iff X p).mp (hX p))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => map_smul (tangentCoordChange (𝓡 n) q p q) (f q) (X q))

private lemma isSmoothVF_sum {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {ι : Type} (s : Finset ι) (X : ι → VF n N)
    (hX : ∀ i ∈ s, IsSmoothVF (X i)) :
    IsSmoothVF (fun p => ∑ i ∈ s, X i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (isSmoothVF_zero (n := n) (N := N))
  | insert i s his ih =>
    have h1 := hX i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hX j (Finset.mem_insert_of_mem hj)
    convert isSmoothVF_add h1 h2 using 1
    ext p; exact Finset.sum_insert his

private lemma isSmoothVF_lie {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X Y : VF n N} (hX : IsSmoothVF X) (hY : IsSmoothVF Y) :
    IsSmoothVF (lieBracket X Y) :=
by
  have hle : minSmoothness ℝ ((⊤ : ℕ∞) + 1) ≤ (⊤ : ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : IsManifold (𝓡 n) (((⊤ : ℕ∞) : ℕ∞ω) + 1) N := by
    have heq : (((⊤ : ℕ∞) : ℕ∞ω) + 1) = ∞ := by simp
    rw [heq]; infer_instance
  have : IsManifold (𝓡 n) (minSmoothness ℝ 2) N :=
    IsManifold.of_le (n := ∞) (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ 2))
  exact ContDiff.mlieBracket_vectorField (I := 𝓡 n) (m := ⊤) (n := ⊤) hX hY hle

private lemma chart_dirDeriv_eq {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (X : VF n N) {f : N → ℝ} {p : N}
    (hf : ∀ q ∈ (chartAt (Euc n) p).source, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q)
    (q : N) (hq : q ∈ (chartAt (Euc n) p).source) :
    dirDeriv X f q =
      fderiv ℝ (f ∘ (chartAt (Euc n) p).symm) (chartAt (Euc n) p q)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) q (X q)) := by
  let e := chartAt (Euc n) p
  have heq : f =ᶠ[𝓝 q] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    simp [e, (chartAt (Euc n) p).left_inv hz]
  have hchart : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) e q :=
    (chart_smoothAt p hq).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡 n) e.symm (e q) :=
    (chart_symm_smoothAt p (e.map_source hq)).mdifferentiableAt (by simp)
  have hfq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm (e q)) := by
    rw [e.left_inv hq]; exact (hf q hq).mdifferentiableAt (by simp)
  have hfc : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e q) :=
    hfq.comp (e q) hsymm
  unfold dirDeriv
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (X q) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((f ∘ e.symm) ∘ e) q (X q) := by rw [heq.mfderiv_eq]; rfl
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((f ∘ e.symm) ∘ e) q (X q) =
      mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e q) (mfderiv (𝓡 n) (𝓡 n) e q (X q)) :=
    DFunLike.congr_fun (mfderiv_comp q hfc hchart) (X q)
  exact h1.trans (h2.trans (by rw [mfderiv_eq_fderiv]; rfl))

private lemma chart_vf_smooth {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X : VF n N} (hX : IsSmoothVF X) (p : N) :
    ContDiffOn ℝ ∞
      (fun x => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p) ((chartAt (Euc n) p).symm x)
        (X ((chartAt (Euc n) p).symm x)))
      (chartAt (Euc n) p).target := by
  intro x hx
  let q := (chartAt (Euc n) p).symm x
  have hq : q ∈ (chartAt (Euc n) p).source := (chartAt (Euc n) p).map_target hx
  have hsec : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n) ∞
      (fun z => tangentCoordChange (𝓡 n) z p z (X z)) q := by
    have h1 := (smoothVF_at_iff X q).mp (hX q)
    have h2 := smoothAt_tangentCoordChange q p q (mem_chart_source (Euc n) q) hq
    refine (h2.clm_apply h1).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc n) p).open_source.mem_nhds hq,
      (chartAt (Euc n) q).open_source.mem_nhds (mem_chart_source (Euc n) q)] with z hzp hzq
    have hzq' : z ∈ (extChartAt (𝓡 n) q).source := by rw [extChartAt_source]; exact hzq
    have hzp' : z ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact hzp
    exact (tangentCoordChange_comp (I := 𝓡 n) (w := z) (x := q) (y := p) (z := z) (v := X z)
      ⟨⟨mem_extChartAt_source z, hzq'⟩, hzp'⟩).symm
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡 n) ∞ (chartAt (Euc n) p).symm x :=
    chart_symm_smoothAt p hx
  have hcomp : ContDiffAt ℝ ∞
      (fun y => tangentCoordChange (𝓡 n) ((chartAt (Euc n) p).symm y) p
        ((chartAt (Euc n) p).symm y) (X ((chartAt (Euc n) p).symm y))) x :=
    (hsec.comp x hsymm).contDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(chartAt (Euc n) p).open_target.mem_nhds hx] with y hy
  exact mfderiv_chart_apply p _ ((chartAt (Euc n) p).map_target hy) _

private lemma chart_fn_smoothAt {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {f : N → ℝ} {p : N} {x : Euc n} (hx : x ∈ (chartAt (Euc n) p).target)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ((chartAt (Euc n) p).symm x)) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt (Euc n) p).symm) x :=
  (hf.comp x (chart_symm_smoothAt p hx)).contDiffAt

private lemma chart_fn_smooth {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {f : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : N) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt (Euc n) p).symm) (chartAt (Euc n) p p) :=
  chart_fn_smoothAt ((chartAt (Euc n) p).map_source (mem_chart_source (Euc n) p)) (hf _)

private lemma dirDeriv_smoothAt {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X : VF n N} {f : N → ℝ} {U : Set N} {p : N}
    (hX : IsSmoothVF X) (hU : IsOpen U) (hpU : p ∈ U)
    (hf : ∀ q ∈ U, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (dirDeriv X f) p := by
  let e := chartAt (Euc n) p
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  have hep : e p ∈ e.target := e.map_source hp
  let F : Euc n → ℝ := f ∘ e.symm
  let Xc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (X (e.symm x))
  have hF : ContDiffAt ℝ ∞ F (e p) :=
    chart_fn_smoothAt hep (by rw [e.left_inv hp]; exact hf p hpU)
  have hdF : ContDiffAt ℝ ∞ (fderiv ℝ F) (e p) := hF.fderiv_right (m := ∞) (by simp)
  have hXc : ContDiffAt ℝ ∞ Xc (e p) :=
    (chart_vf_smooth hX p).contDiffAt (e.open_target.mem_nhds hep)
  have hval : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => fderiv ℝ F (e q) (Xc (e q))) p :=
    ((hdF.clm_apply hXc).contMDiffAt).comp p (chart_smoothAt p hp)
  refine hval.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp, hU.mem_nhds hpU] with q hq hqU
  have heq : f =ᶠ[𝓝 q] F ∘ e := by
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    simp [F, e, (chartAt (Euc n) p).left_inv hz]
  have hchart : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) e q :=
    (chart_smoothAt p hq).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡 n) e.symm (e q) :=
    (chart_symm_smoothAt p (e.map_source hq)).mdifferentiableAt (by simp)
  have hfq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm (e q)) := by
    rw [e.left_inv hq]; exact (hf q hqU).mdifferentiableAt (by simp)
  have hfc : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) F (e q) := hfq.comp (e q) hsymm
  have hXcq : Xc (e q) = mfderiv (𝓡 n) (𝓡 n) e q (X q) := by
    dsimp only [Xc]; rw [e.left_inv hq]
  dsimp only [dirDeriv]
  rw [hXcq]
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (X q) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((f ∘ e.symm) ∘ e) q (X q) := by rw [heq.mfderiv_eq]; rfl
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((f ∘ e.symm) ∘ e) q (X q) =
      mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e q) (mfderiv (𝓡 n) (𝓡 n) e q (X q)) :=
    DFunLike.congr_fun (mfderiv_comp q hfc hchart) (X q)
  exact h1.trans (h2.trans (by rw [mfderiv_eq_fderiv]; rfl))

private lemma dirDeriv_smooth {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X : VF n N} {f : N → ℝ} (hX : IsSmoothVF X) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (dirDeriv X f) := fun p =>
  dirDeriv_smoothAt hX isOpen_univ (Set.mem_univ p) (fun q _ => hf q)

private lemma clm_inverse_eq {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hRL : ∀ u, R (L u) = u) (hLR : ∀ w, L (R w) = w) :
    L.inverse = R := by
  let eqv : E ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse L R hRL hLR
  change ContinuousLinearMap.inverse (eqv : E →L[ℝ] F) = R
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

private lemma chart_lieBracket_eq {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (X Y : VF n N) (p : N) :
    let e := chartAt (Euc n) p
    let Xc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (X (e.symm x))
    let Yc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (Y (e.symm x))
    mfderiv (𝓡 n) (𝓡 n) e p (lieBracket X Y p) =
      fderiv ℝ Yc (e p) (Xc (e p)) - fderiv ℝ Xc (e p) (Yc (e p)) := by
  intro e Xc Yc
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  have hep : e p ∈ e.target := e.map_source hp
  unfold lieBracket
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  have hinv_p : (mfderiv (𝓡 n) 𝓘(ℝ, Euc n) (extChartAt (𝓡 n) p) p).inverse =
      mfderiv (𝓡 n) (𝓡 n) e.symm (e p) := by
    obtain ⟨h1, h2⟩ := chart_mfderiv_equiv p p hp
    exact @clm_inverse_eq (Euc n) (Euc n) _ _ _ _
      (mfderiv (𝓡 n) 𝓘(ℝ, Euc n) (extChartAt (𝓡 n) p) p)
      (mfderiv (𝓡 n) (𝓡 n) e.symm (e p)) h1 h2
  let pZ : VF n N → Euc n → Euc n := fun Z =>
    VectorField.mpullbackWithin 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm Z (Set.range (𝓡 n))
  have hpull : ∀ Z : VF n N,
      pZ Z =ᶠ[𝓝 (e p)] fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (Z (e.symm x)) := by
    intro Z
    filter_upwards [e.open_target.mem_nhds hep] with y hy
    have hq : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨h1, h2⟩ := chart_mfderiv_equiv p (e.symm y) hq
    have hinv_y : (mfderiv 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm y).inverse =
        mfderiv (𝓡 n) (𝓡 n) e (e.symm y) :=
      @clm_inverse_eq (Euc n) (Euc n) _ _ _ _
        (mfderiv 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) e (e.symm y))
        (fun w => by
          have hw := h2 w
          have hfn : ∀ z : Euc n, z = y →
              (mfderiv (𝓡 n) (𝓡 n) e (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm z w) : Euc n) =
                mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
                  (mfderiv 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm y w) := by
            rintro _ rfl; rfl
          exact (hfn (e (e.symm y)) (e.right_inv hy)).symm.trans hw)
        (fun u => by
          have hu := h1 u
          have hfn : ∀ z : Euc n, z = y →
              (mfderiv (𝓡 n) (𝓡 n) e.symm z (mfderiv (𝓡 n) (𝓡 n) e (e.symm y) u) : Euc n) =
                mfderiv 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm y
                  (mfderiv (𝓡 n) (𝓡 n) e (e.symm y) u) := by
            rintro _ rfl; rfl
          exact (hfn (e (e.symm y)) (e.right_inv hy)).symm.trans hu)
    dsimp only [pZ]
    rw [VectorField.mpullbackWithin_apply]
    have hrng : Set.range (𝓡 n) = (Set.univ : Set (Euc n)) := Set.range_id
    change (mfderivWithin 𝓘(ℝ, Euc n) (𝓡 n) (extChartAt (𝓡 n) p).symm (Set.range (𝓡 n)) y).inverse
      (Z (e.symm y)) = _
    rw [hrng, mfderivWithin_univ, hinv_y]; rfl
  set v := VectorField.lieBracketWithin ℝ (pZ X) (pZ Y)
    ((extChartAt (𝓡 n) p).symm ⁻¹' Set.univ ∩ Set.range (𝓡 n)) (extChartAt (𝓡 n) p p)
  have hcancel : mfderiv (𝓡 n) (𝓡 n) e p
      ((mfderiv (𝓡 n) 𝓘(ℝ, Euc n) (extChartAt (𝓡 n) p) p).inverse v) = v := by
    rw [hinv_p]
    exact (chart_mfderiv_equiv p p hp).2 v
  rw [hcancel]
  have hs_univ : (extChartAt (𝓡 n) p).symm ⁻¹' (Set.univ : Set N) ∩ Set.range (𝓡 n) =
      (Set.univ : Set (Euc n)) := by simp [modelWithCornersSelf_coe]
  have hv_eq : v = fderiv ℝ (pZ Y) (e p) (pZ X (e p)) - fderiv ℝ (pZ X) (e p) (pZ Y (e p)) := by
    change VectorField.lieBracketWithin ℝ (pZ X) (pZ Y)
      ((extChartAt (𝓡 n) p).symm ⁻¹' Set.univ ∩ Set.range (𝓡 n)) (e p) = _
    rw [hs_univ, VectorField.lieBracketWithin_eq]
    simp only [fderivWithin_univ]
  rw [hv_eq, (hpull Y).fderiv_eq, (hpull X).fderiv_eq,
    (hpull X).self_of_nhds, (hpull Y).self_of_nhds]

private lemma dirDeriv_lieBracket {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X Y : VF n N} {f : N → ℝ}
    (hX : IsSmoothVF X) (hY : IsSmoothVF Y) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : N) :
    dirDeriv (lieBracket X Y) f p =
      dirDeriv X (dirDeriv Y f) p - dirDeriv Y (dirDeriv X f) p := by
  let e := chartAt (Euc n) p
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  have hep : e p ∈ e.target := e.map_source hp
  let F : Euc n → ℝ := f ∘ e.symm
  let Xc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (X (e.symm x))
  let Yc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (Y (e.symm x))
  have hF : ContDiffAt ℝ ∞ F (e p) := chart_fn_smooth hf p
  have hXc : ContDiffAt ℝ ∞ Xc (e p) :=
    (chart_vf_smooth hX p).contDiffAt (e.open_target.mem_nhds hep)
  have hYc : ContDiffAt ℝ ∞ Yc (e p) :=
    (chart_vf_smooth hY p).contDiffAt (e.open_target.mem_nhds hep)
  have hXcp : Xc (e p) = mfderiv (𝓡 n) (𝓡 n) e p (X p) := by
    dsimp only [Xc]; rw [e.left_inv hp]
  have hYcp : Yc (e p) = mfderiv (𝓡 n) (𝓡 n) e p (Y p) := by
    dsimp only [Yc]; rw [e.left_inv hp]
  have hXY : dirDeriv X (dirDeriv Y f) p =
      fderiv ℝ (fderiv ℝ F) (e p) (Xc (e p)) (Yc (e p)) +
        fderiv ℝ F (e p) (fderiv ℝ Yc (e p) (Xc (e p))) := by
    rw [chart_dirDeriv_eq X (fun q _ => dirDeriv_smooth hY hf q) p hp, ← hXcp]
    have heq : dirDeriv Y f ∘ e.symm =ᶠ[𝓝 (e p)] fun x => fderiv ℝ F x (Yc x) := by
      filter_upwards [e.open_target.mem_nhds hep] with x hx
      have hq : e.symm x ∈ e.source := e.map_target hx
      change dirDeriv Y f (e.symm x) = fderiv ℝ F x (Yc x)
      exact (chart_dirDeriv_eq Y (p := p) (fun z _ => hf z) (e.symm x) hq).trans (by dsimp only [F, Yc]; rw [e.right_inv hx])
    rw [heq.fderiv_eq]
    have hdF : DifferentiableAt ℝ (fderiv ℝ F) (e p) :=
      (hF.fderiv_right (m := (1 : ℕ∞)) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))).differentiableAt (by simp)
    have hdY : DifferentiableAt ℝ Yc (e p) := hYc.differentiableAt (by simp)
    have hclm : fderiv ℝ (fun x => fderiv ℝ F x (Yc x)) (e p) (Xc (e p)) =
        fderiv ℝ F (e p) (fderiv ℝ Yc (e p) (Xc (e p))) +
          fderiv ℝ (fderiv ℝ F) (e p) (Xc (e p)) (Yc (e p)) :=
      DFunLike.congr_fun (hdF.hasFDerivAt.clm_apply hdY.hasFDerivAt).fderiv (Xc (e p))
    rw [hclm, add_comm]
  have hYX : dirDeriv Y (dirDeriv X f) p =
      fderiv ℝ (fderiv ℝ F) (e p) (Yc (e p)) (Xc (e p)) +
        fderiv ℝ F (e p) (fderiv ℝ Xc (e p) (Yc (e p))) := by
    rw [chart_dirDeriv_eq Y (fun q _ => dirDeriv_smooth hX hf q) p hp, ← hYcp]
    have heq : dirDeriv X f ∘ e.symm =ᶠ[𝓝 (e p)] fun x => fderiv ℝ F x (Xc x) := by
      filter_upwards [e.open_target.mem_nhds hep] with x hx
      have hq : e.symm x ∈ e.source := e.map_target hx
      change dirDeriv X f (e.symm x) = fderiv ℝ F x (Xc x)
      exact (chart_dirDeriv_eq X (p := p) (fun z _ => hf z) (e.symm x) hq).trans (by dsimp only [F, Xc]; rw [e.right_inv hx])
    rw [heq.fderiv_eq]
    have hdF : DifferentiableAt ℝ (fderiv ℝ F) (e p) :=
      (hF.fderiv_right (m := (1 : ℕ∞)) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ Xc (e p) := hXc.differentiableAt (by simp)
    have hclm : fderiv ℝ (fun x => fderiv ℝ F x (Xc x)) (e p) (Yc (e p)) =
        fderiv ℝ F (e p) (fderiv ℝ Xc (e p) (Yc (e p))) +
          fderiv ℝ (fderiv ℝ F) (e p) (Yc (e p)) (Xc (e p)) :=
      DFunLike.congr_fun (hdF.hasFDerivAt.clm_apply hdX.hasFDerivAt).fderiv (Yc (e p))
    rw [hclm, add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ F) (e p) (Xc (e p)) (Yc (e p)) =
      fderiv ℝ (fderiv ℝ F) (e p) (Yc (e p)) (Xc (e p)) :=
    hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ 2)) (Xc (e p)) (Yc (e p))
  rw [chart_dirDeriv_eq (lieBracket X Y) (fun q _ => hf q) p hp,
    chart_lieBracket_eq X Y p, map_sub, hXY, hYX, hsymm]
  ring

private lemma lieBracket_pi_related_zero {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    {π : N → M} (hπ : ContMDiff (𝓡 nN) (𝓡 nM) ∞ π)
    {X U : VF nN N} (hX : IsSmoothVF X) (hU : IsVerticalVF nM π U)
    {ξ : VF nM M} (hξ : IsSmoothVF ξ)
    (hrel : ∀ q, mfderiv (𝓡 nN) (𝓡 nM) π q (X q) = ξ (π q)) (p : N) :
    IsVertical nM π p (lieBracket X U p) := by
  let eN := chartAt (Euc nN) p
  let eM := chartAt (Euc nM) (π p)
  have hp : p ∈ eN.source := mem_chart_source (Euc nN) p
  have hep : eN p ∈ eN.target := eN.map_source hp
  have hπp : π p ∈ eM.source := mem_chart_source (Euc nM) (π p)
  let P : Euc nN → Euc nM := eM ∘ π ∘ eN.symm
  let Xc : Euc nN → Euc nN := fun x => mfderiv (𝓡 nN) (𝓡 nN) eN (eN.symm x) (X (eN.symm x))
  let Uc : Euc nN → Euc nN := fun x => mfderiv (𝓡 nN) (𝓡 nN) eN (eN.symm x) (U (eN.symm x))
  let Ξc : Euc nM → Euc nM := fun y => mfderiv (𝓡 nM) (𝓡 nM) eM (eM.symm y) (ξ (eM.symm y))
  have hopen : ∀ᶠ x in 𝓝 (eN p), x ∈ eN.target ∧ π (eN.symm x) ∈ eM.source := by
    have h1 := eN.open_target.mem_nhds hep
    have hc1 : ContinuousAt π (eN.symm (eN p)) := by
      rw [eN.left_inv hp]; exact (hπ p).continuousAt
    have hcont : ContinuousAt (π ∘ eN.symm) (eN p) :=
      ContinuousAt.comp (g := π) (f := eN.symm) hc1 (chart_symm_smoothAt p hep).continuousAt
    have hpm : π (eN.symm (eN p)) ∈ eM.source := by rwa [eN.left_inv hp]
    exact Filter.inter_mem h1 (hcont.preimage_mem_nhds (eM.open_source.mem_nhds hpm))
  have hP : ContDiffAt ℝ ∞ P (eN p) := by
    have hs1 : ContMDiffAt 𝓘(ℝ, Euc nN) (𝓡 nN) ∞ eN.symm (eN p) := chart_symm_smoothAt p hep
    have hs2 : ContMDiffAt (𝓡 nN) (𝓡 nM) ∞ π (eN.symm (eN p)) := by
      rw [eN.left_inv hp]; exact hπ p
    have hs3 : ContMDiffAt (𝓡 nM) 𝓘(ℝ, Euc nM) ∞ eM (π (eN.symm (eN p))) := by
      rw [eN.left_inv hp]; exact chart_smoothAt (π p) hπp
    exact ((hs3.comp _ hs2).comp _ hs1).contDiffAt
  have hXc : ContDiffAt ℝ ∞ Xc (eN p) :=
    (chart_vf_smooth hX p).contDiffAt (eN.open_target.mem_nhds hep)
  have hUc : ContDiffAt ℝ ∞ Uc (eN p) :=
    (chart_vf_smooth hU.1 p).contDiffAt (eN.open_target.mem_nhds hep)
  have hΞc : ContDiffAt ℝ ∞ Ξc (P (eN p)) := by
    have hPp : P (eN p) = eM (π p) := by dsimp only [P, Function.comp_apply]; rw [eN.left_inv hp]
    rw [hPp]
    exact (chart_vf_smooth hξ (π p)).contDiffAt (eM.open_target.mem_nhds (eM.map_source hπp))
  have hrel_chart : ∀ᶠ x in 𝓝 (eN p),
      fderiv ℝ P x (Xc x) = Ξc (P x) ∧ fderiv ℝ P x (Uc x) = 0 := by
    filter_upwards [hopen] with x ⟨hx, hπx⟩
    set q := eN.symm x
    have hq : q ∈ eN.source := eN.map_target hx
    have hchN : MDifferentiableAt (𝓡 nN) 𝓘(ℝ, Euc nN) eN q :=
      (chart_smoothAt p hq).mdifferentiableAt (by simp)
    have hsyN : MDifferentiableAt 𝓘(ℝ, Euc nN) (𝓡 nN) eN.symm x :=
      (chart_symm_smoothAt p hx).mdifferentiableAt (by simp)
    have hchM : MDifferentiableAt (𝓡 nM) 𝓘(ℝ, Euc nM) eM (π q) :=
      (chart_smoothAt (π p) hπx).mdifferentiableAt (by simp)
    have hπq : MDifferentiableAt (𝓡 nN) (𝓡 nM) π q := (hπ q).mdifferentiableAt (by simp)
    have hdP : ∀ v : TangentSpace (𝓡 nN) q,
        fderiv ℝ P x (mfderiv (𝓡 nN) (𝓡 nN) eN q v) =
          mfderiv (𝓡 nM) (𝓡 nM) eM (π q) (mfderiv (𝓡 nN) (𝓡 nM) π q v) := by
      intro v
      have hcomp := mfderiv_comp q hchM hπq
      have hmd' : MDifferentiableAt 𝓘(ℝ, Euc nN) 𝓘(ℝ, Euc nM) P (eN q) := by
        rw [eN.right_inv hx]; exact (hchM.comp q hπq).comp x hsyN
      have hev : eM ∘ π =ᶠ[𝓝 q] P ∘ eN := by
        filter_upwards [eN.open_source.mem_nhds hq] with z hz
        simp [P, eN.left_inv hz]
      have hcomp2 := mfderiv_comp q hmd' hchN
      rw [← hev.mfderiv_eq, hcomp] at hcomp2
      have hval : mfderiv 𝓘(ℝ, Euc nN) 𝓘(ℝ, Euc nM) P (eN q) (mfderiv (𝓡 nN) (𝓡 nN) eN q v) =
          mfderiv (𝓡 nM) (𝓡 nM) eM (π q) (mfderiv (𝓡 nN) (𝓡 nM) π q v) :=
        DFunLike.congr_fun hcomp2.symm v
      rw [eN.right_inv hx, mfderiv_eq_fderiv] at hval
      exact hval
    refine ⟨?_, ?_⟩
    · dsimp only [Xc, Ξc, P, Function.comp_apply]
      rw [hdP, hrel q, eM.left_inv hπx]
    · dsimp only [Uc]
      have hu0 : mfderiv (𝓡 nN) (𝓡 nM) π q (U q) = 0 := hU.2 q
      rw [hdP, hu0, map_zero]; rfl
  have hdP1 : DifferentiableAt ℝ (fderiv ℝ P) (eN p) :=
    (hP.fderiv_right (m := (1 : ℕ∞))
      (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))).differentiableAt
      (by simp)
  have hrhs : fderiv ℝ (Ξc ∘ P) (eN p) (Uc (eN p)) = 0 := by
    rw [fderiv_comp (eN p) (hΞc.differentiableAt (by simp)) (hP.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, (hrel_chart.self_of_nhds).2, map_zero]
  have hd1 : fderiv ℝ (fderiv ℝ P) (eN p) (Uc (eN p)) (Xc (eN p)) +
      fderiv ℝ P (eN p) (fderiv ℝ Xc (eN p) (Uc (eN p))) = 0 := by
    have h : fderiv ℝ (fun x => fderiv ℝ P x (Xc x)) (eN p) (Uc (eN p)) =
        fderiv ℝ P (eN p) (fderiv ℝ Xc (eN p) (Uc (eN p))) +
          fderiv ℝ (fderiv ℝ P) (eN p) (Uc (eN p)) (Xc (eN p)) :=
      DFunLike.congr_fun
        (hdP1.hasFDerivAt.clm_apply (hXc.differentiableAt (by simp)).hasFDerivAt).fderiv (Uc (eN p))
    have hfe : (fun x => fderiv ℝ P x (Xc x)) =ᶠ[𝓝 (eN p)] (Ξc ∘ P) :=
      hrel_chart.mono fun _ hh => hh.1
    rw [add_comm, ← h, hfe.fderiv_eq, hrhs]
  have hd2 : fderiv ℝ (fderiv ℝ P) (eN p) (Xc (eN p)) (Uc (eN p)) +
      fderiv ℝ P (eN p) (fderiv ℝ Uc (eN p) (Xc (eN p))) = 0 := by
    have h : fderiv ℝ (fun x => fderiv ℝ P x (Uc x)) (eN p) (Xc (eN p)) =
        fderiv ℝ P (eN p) (fderiv ℝ Uc (eN p) (Xc (eN p))) +
          fderiv ℝ (fderiv ℝ P) (eN p) (Xc (eN p)) (Uc (eN p)) :=
      DFunLike.congr_fun
        (hdP1.hasFDerivAt.clm_apply (hUc.differentiableAt (by simp)).hasFDerivAt).fderiv (Xc (eN p))
    have hfe : (fun x => fderiv ℝ P x (Uc x)) =ᶠ[𝓝 (eN p)] fun _ => (0 : Euc nM) :=
      hrel_chart.mono fun _ hh => hh.2
    rw [add_comm, ← h, hfe.fderiv_eq, fderiv_const_apply]; rfl
  have hsymm : fderiv ℝ (fderiv ℝ P) (eN p) (Uc (eN p)) (Xc (eN p)) =
      fderiv ℝ (fderiv ℝ P) (eN p) (Xc (eN p)) (Uc (eN p)) :=
    hP.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ 2)) _ _
  have hbr : fderiv ℝ P (eN p) (mfderiv (𝓡 nN) (𝓡 nN) eN p (lieBracket X U p)) = 0 := by
    rw [chart_lieBracket_eq X U p, map_sub]
    have hsub := congr_arg₂ (· - ·) hd2 hd1
    rw [hsymm, sub_zero] at hsub
    simpa [add_sub_add_left_eq_sub] using hsub
  have heM_eq := (chart_mfderiv_equiv (π p) (π p) hπp).1
  have hzero_eM : mfderiv (𝓡 nM) (𝓡 nM) eM (π p)
      (mfderiv (𝓡 nN) (𝓡 nM) π p (lieBracket X U p)) = 0 := by
    have hchN : MDifferentiableAt (𝓡 nN) 𝓘(ℝ, Euc nN) eN p :=
      (chart_smoothAt p hp).mdifferentiableAt (by simp)
    have hchM : MDifferentiableAt (𝓡 nM) 𝓘(ℝ, Euc nM) eM (π p) :=
      (chart_smoothAt (π p) hπp).mdifferentiableAt (by simp)
    have hπp' : MDifferentiableAt (𝓡 nN) (𝓡 nM) π p := (hπ p).mdifferentiableAt (by simp)
    have hev : eM ∘ π =ᶠ[𝓝 p] P ∘ eN := by
      filter_upwards [eN.open_source.mem_nhds hp] with z hz; simp [P, eN.left_inv hz]
    have hdP0 : MDifferentiableAt 𝓘(ℝ, Euc nN) 𝓘(ℝ, Euc nM) P (eN p) :=
      (hP.contMDiffAt).mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp p hchM hπp'
    have hc2 := mfderiv_comp p hdP0 hchN
    rw [← hev.mfderiv_eq, hc1] at hc2
    have hval : mfderiv (𝓡 nM) (𝓡 nM) eM (π p) (mfderiv (𝓡 nN) (𝓡 nM) π p (lieBracket X U p)) =
        mfderiv 𝓘(ℝ, Euc nN) 𝓘(ℝ, Euc nM) P (eN p)
          (mfderiv (𝓡 nN) (𝓡 nN) eN p (lieBracket X U p)) :=
      DFunLike.congr_fun hc2 (lieBracket X U p)
    rw [hval, mfderiv_eq_fderiv]
    exact hbr
  have happ := heM_eq (mfderiv (𝓡 nN) (𝓡 nM) π p (lieBracket X U p))
  rw [hzero_eM, map_zero] at happ
  exact happ.symm

private lemma localMax_dirDeriv_zero_and_second_nonpos {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {f : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {p : N} (hmax : ∀ q : N, f q ≤ f p) :
    (∀ Z : VF n N, dirDeriv Z f p = 0) ∧
    (∀ U : VF n N, IsSmoothVF U → dirDeriv U (dirDeriv U f) p ≤ 0) := by
  let e := chartAt (Euc n) p
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  have hep : e p ∈ e.target := e.map_source hp
  let F : Euc n → ℝ := f ∘ e.symm
  have hF : ContDiffAt ℝ ∞ F (e p) := chart_fn_smooth hf p
  have hFmax : IsLocalMax F (e p) := by
    filter_upwards [e.open_target.mem_nhds hep] with x _
    dsimp only [F, Function.comp_apply]
    rw [e.left_inv hp]
    exact hmax (e.symm x)
  have hdF0 : fderiv ℝ F (e p) = 0 := hFmax.fderiv_eq_zero
  refine ⟨fun Z => ?_, fun U hU => ?_⟩
  · rw [chart_dirDeriv_eq Z (fun q _ => hf q) p hp, hdF0]; rfl
  · let Uc : Euc n → Euc n := fun x => mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (U (e.symm x))
    have hUc : ContDiffAt ℝ ∞ Uc (e p) :=
      (chart_vf_smooth hU p).contDiffAt (e.open_target.mem_nhds hep)
    have hUcp : Uc (e p) = mfderiv (𝓡 n) (𝓡 n) e p (U p) := by
      dsimp only [Uc]; rw [e.left_inv hp]
    have h2 : dirDeriv U (dirDeriv U f) p =
        fderiv ℝ (fderiv ℝ F) (e p) (Uc (e p)) (Uc (e p)) := by
      rw [chart_dirDeriv_eq U (fun q _ => dirDeriv_smooth hU hf q) p hp, ← hUcp]
      have heq : dirDeriv U f ∘ e.symm =ᶠ[𝓝 (e p)] fun x => fderiv ℝ F x (Uc x) := by
        filter_upwards [e.open_target.mem_nhds hep] with x hx
        have hq : e.symm x ∈ e.source := e.map_target hx
        change dirDeriv U f (e.symm x) = fderiv ℝ F x (Uc x)
        exact (chart_dirDeriv_eq U (p := p) (fun z _ => hf z) (e.symm x) hq).trans (by dsimp only [F, Uc]; rw [e.right_inv hx])
      rw [heq.fderiv_eq]
      have hdF : DifferentiableAt ℝ (fderiv ℝ F) (e p) :=
        (hF.fderiv_right (m := (1 : ℕ∞)) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))).differentiableAt (by simp)
      have hdU : DifferentiableAt ℝ Uc (e p) := hUc.differentiableAt (by simp)
      have hclm : fderiv ℝ (fun x => fderiv ℝ F x (Uc x)) (e p) (Uc (e p)) =
          fderiv ℝ F (e p) (fderiv ℝ Uc (e p) (Uc (e p))) +
            fderiv ℝ (fderiv ℝ F) (e p) (Uc (e p)) (Uc (e p)) :=
        DFunLike.congr_fun (hdF.hasFDerivAt.clm_apply hdU.hasFDerivAt).fderiv (Uc (e p))
      rw [hclm, hdF0]; simp
    rw [h2]
    set v := Uc (e p)
    let γ : ℝ → Euc n := fun t => e p + t • v
    let g : ℝ → ℝ := F ∘ γ
    have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have h0 : γ 0 = e p := by simp [γ]
    have hgmax : IsLocalMax g 0 := by
      have hcont : ContinuousAt γ 0 := hγ.continuous.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (h0 ▸ hFmax)] with t ht
      simpa [g, h0] using ht
    have hg_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ F (γ t) v) t := by
      have hevF : ∀ᶠ x in 𝓝 (e p), DifferentiableAt ℝ F x := by
        filter_upwards [e.open_target.mem_nhds hep] with x hx
        exact (chart_fn_smoothAt hx (hf _)).differentiableAt (by simp)
      filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (h0 ▸ hevF)] with t ht
      have hγt : HasDerivAt γ v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (e p)
      exact ht.hasFDerivAt.comp_hasDerivAt t hγt
    have hg'' : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) (e p) v v) 0 := by
      have heq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ F (γ t) v :=
        hg_deriv.mono fun _ ht => ht.deriv
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hdF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (e p)) (e p) :=
        ((hF.fderiv_right (m := (1 : ℕ∞)) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))).differentiableAt (by simp)).hasFDerivAt
      have hγ0 : HasDerivAt γ v 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (e p)
      have hdF' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (e p)) (γ 0) := by
        rwa [h0]
      have hcomp : HasDerivAt (fun t => fderiv ℝ F (γ t))
          (fderiv ℝ (fderiv ℝ F) (e p) v) 0 := hdF'.comp_hasDerivAt 0 hγ0
      simpa using hcomp.clm_apply (hasDerivAt_const 0 v)
    by_contra hpos
    push Not at hpos
    have hd0 : deriv g 0 = 0 := by simp [(hg_deriv.self_of_nhds).deriv, h0, hdF0]
    have hsl : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv g t := by
      have hlim := hg''.tendsto_slope_zero_right
      have hev := hlim.eventually (lt_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
      have ht' : 0 < t⁻¹ * deriv g t := by simpa [hd0, smul_eq_mul] using ht
      have hmul := mul_pos ht0 ht'
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at hmul
    obtain ⟨δ1, hδ1, hsl1⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl)
    obtain ⟨δ2, hδ2, hmax2⟩ := Metric.eventually_nhds_iff.mp hgmax
    obtain ⟨δ3, hδ3, hder3⟩ := Metric.eventually_nhds_iff.mp hg_deriv
    let δ : ℝ := min δ1 (min δ2 δ3) / 2
    have hm : 0 < min δ1 (min δ2 δ3) := lt_min hδ1 (lt_min hδ2 hδ3)
    have hδ : 0 < δ := half_pos hm
    have hδ_lt1 : δ < δ1 := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
    have hδ_lt2 : δ < δ2 :=
      lt_of_lt_of_le (half_lt_self hm) ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_lt3 : δ < δ3 :=
      lt_of_lt_of_le (half_lt_self hm) ((min_le_right _ _).trans (min_le_right _ _))
    have hcont_on : ContinuousOn g (Set.Icc 0 δ) := fun t ht =>
      (hder3 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 hδ_lt3)).continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ g (Set.Ioo 0 δ) := fun t ht =>
      (hder3 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact lt_trans ht.2 hδ_lt3)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope g hδ hcont_on hdiff_on
    have hcpos : 0 < deriv g c := hsl1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 hδ_lt1) hc.1
    have hle : g δ ≤ g 0 := hmax2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδ_lt2)
    have hgt : 0 < g δ - g 0 := by
      rw [hmvt, sub_zero, lt_div_iff₀ hδ, zero_mul] at hcpos
      exact hcpos
    linarith only [hle, hgt]

private lemma exists_smooth_cutoff {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {U : Set N} {f : N → ℝ} {p : N} (hU : IsOpen U) (hpU : p ∈ U)
    (hf : ∀ q ∈ U, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q) :
    ∃ g : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ g =ᶠ[𝓝 p] f := by
  let eN := chartAt (Euc n) p
  have hp : p ∈ eN.source := mem_chart_source (Euc n) p
  have hep : eN p ∈ eN.target := eN.map_source hp
  have hopen : IsOpen (eN.target ∩ eN.symm ⁻¹' U) :=
    eN.continuousOn_invFun.isOpen_inter_preimage eN.open_target hU
  have hmem0 : eN p ∈ eN.target ∩ eN.symm ⁻¹' U :=
    ⟨hep, by change eN.symm (eN p) ∈ U; rwa [eN.left_inv hp]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (eN p) hmem0
  let bm : ContDiffBump (eN p) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by linarith only [hδ]
      rIn_lt_rOut := by linarith only [hδ] }
  have hcb : Metric.closedBall (eN p) (δ / 2) ⊆ eN.target := fun x hx =>
    (hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
      (half_lt_self hδ)))).1
  have hKc : IsClosed (eN.symm '' Metric.closedBall (eN p) (δ / 2)) :=
    ((isCompact_closedBall (eN p) (δ / 2)).image_of_continuousOn
      (eN.continuousOn_invFun.mono hcb)).isClosed
  classical
  let g : N → ℝ := fun q => if q ∈ eN.source then bm (eN q) * f q else 0
  refine ⟨g, fun q => ?_, ?_⟩
  · by_cases hq : q ∈ eN.source ∧ eN q ∈ Metric.ball (eN p) δ
    · have hbm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => bm (eN z)) q :=
        bm.contDiff.contDiffAt.contMDiffAt.comp q (chart_smoothAt p hq.1)
      have hqU : q ∈ U := by
        have := (hball hq.2).2
        change eN.symm (eN q) ∈ U at this
        rwa [eN.left_inv hq.1] at this
      refine (hbm.mul (hf q hqU)).congr_of_eventuallyEq ?_
      filter_upwards [eN.open_source.mem_nhds hq.1] with z hz
      simp [g, if_pos hz]
    · have hqK : q ∉ eN.symm '' Metric.closedBall (eN p) (δ / 2) := by
        rintro ⟨x, hx, rfl⟩
        apply hq
        refine ⟨eN.map_target (hcb hx), ?_⟩
        rw [eN.right_inv (hcb hx)]
        exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hδ))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with z hz
      dsimp only [g]
      split_ifs with hzs
      · have hb0 : bm (eN z) = 0 := by
          by_contra hne
          have hm : eN z ∈ Metric.ball (eN p) (δ / 2) := bm.support_eq ▸ hne
          exact hz ⟨eN z, Metric.ball_subset_closedBall hm, eN.left_inv hzs⟩
        rw [hb0, zero_mul]
      · rfl
  · have hc : ContinuousAt eN p := (chart_smoothAt p hp).continuousAt
    have hd4 : 0 < δ / 4 := by linarith only [hδ]
    filter_upwards [eN.open_source.mem_nhds hp,
      hc.preimage_mem_nhds (Metric.ball_mem_nhds (eN p) hd4)] with z hzs hzb
    have hbm1 : bm (eN z) = 1 := bm.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb)
    simp [g, if_pos hzs, hbm1]

private lemma exists_smooth_vf_eq {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    (p : N) (v : TangentSpace (𝓡 n) p) :
    ∃ X : VF n N, IsSmoothVF X ∧ X p = v := by
  let e := chartAt (Euc n) p
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let b' : ContDiffBump (e p) :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith only [hr]
      rIn_lt_rOut := by linarith only [hr] }
  let K' : Set N := e.symm '' Metric.closedBall (e p) (r / 2)
  have hcb_sub : Metric.closedBall (e p) (r / 2) ⊆ e.target := fun x hx =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr)))
  have hK'_closed : IsClosed K' :=
    ((isCompact_closedBall (e p) (r / 2)).image_of_continuousOn
      (e.continuousOn_invFun.mono hcb_sub)).isClosed
  let w0 : Euc n := mfderiv (𝓡 n) (𝓡 n) e p v
  classical
  let X : VF n N := fun q =>
    if q ∈ e.source then b' (e q) • mfderiv (𝓡 n) (𝓡 n) e.symm (e q) w0 else 0
  have hXp : X p = v := by
    have hr4 : 0 ≤ r / 4 := by linarith only [hr]
    have hb1 : b' (e p) = 1 := b'.one_of_mem_closedBall (Metric.mem_closedBall_self hr4)
    have hif : X p = b' (e p) • mfderiv (𝓡 n) (𝓡 n) e.symm (e p) w0 := by dsimp only [X]; exact if_pos hp
    rw [hif, hb1, one_smul]
    exact (chart_mfderiv_equiv p p hp).1 v
  refine ⟨X, fun q => ?_, hXp⟩
  rw [smoothVF_at_iff]
  by_cases hq : q ∈ e.source
  · have hb_sm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => b' (e z)) q :=
      b'.contDiff.contDiffAt.contMDiffAt.comp q (chart_smoothAt p hq)
    have htc := smoothAt_tangentCoordChange p q q hq (mem_chart_source (Euc n) q)
    refine (hb_sm.smul (htc.clm_apply (contMDiffAt_const (c := w0)))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hq,
      (chartAt (Euc n) q).open_source.mem_nhds (mem_chart_source (Euc n) q)] with z hzp hzq
    have hXz : X z = b' (e z) • mfderiv (𝓡 n) (𝓡 n) e.symm (e z) w0 := if_pos hzp
    have hsm : tangentCoordChange (𝓡 n) z q z (X z) =
        b' (e z) • tangentCoordChange (𝓡 n) z q z (mfderiv (𝓡 n) (𝓡 n) e.symm (e z) w0) := by
      rw [hXz]; exact (tangentCoordChange (𝓡 n) z q z).map_smul _ _
    change tangentCoordChange (𝓡 n) z q z (X z) = _
    rw [hsm]
    congr 1
    have hzp' : z ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact hzp
    have hzq' : z ∈ (extChartAt (𝓡 n) q).source := by rw [extChartAt_source]; exact hzq
    exact (congr_arg (tangentCoordChange (𝓡 n) z q z) (mfderiv_chart_symm_apply p z hzp w0)).trans
      (tangentCoordChange_comp (I := 𝓡 n) (w := p) (x := z) (y := q) (z := z) (v := w0)
        ⟨⟨hzp', mem_extChartAt_source z⟩, hzq'⟩)
  · have hqK : q ∉ K' := by
      rintro ⟨x, hx, rfl⟩
      exact hq (e.map_target (hcb_sub hx))
    refine (contMDiffAt_const (c := (0 : Euc n))).congr_of_eventuallyEq ?_
    filter_upwards [hK'_closed.isOpen_compl.mem_nhds hqK] with z hz
    have hXz : X z = 0 := by
      by_cases hzs : z ∈ e.source
      · have hif : X z = b' (e z) • mfderiv (𝓡 n) (𝓡 n) e.symm (e z) w0 := if_pos hzs
        have hb0 : b' (e z) = 0 := by
          by_contra hne
          have hmem : e z ∈ Metric.ball (e p) (r / 2) := b'.support_eq ▸ hne
          exact hz ⟨e z, Metric.ball_subset_closedBall hmem, e.left_inv hzs⟩
        rw [hif, hb0, zero_smul]; rfl
      · exact if_neg hzs
    change tangentCoordChange (𝓡 n) z q z (X z) = 0
    rw [hXz]; exact (tangentCoordChange (𝓡 n) z q z).map_zero

private lemma gram_schmidt_onb {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ u w, B u w = B w u)
    (hpos : ∀ u, u ≠ 0 → 0 < B u u) (W : Submodule ℝ V)
    {k : ℕ} (b : Module.Basis (Fin k) ℝ W) :
    ∃ e : Fin k → V, (∀ i, e i ∈ W) ∧
      (∀ i j : Fin k, B (e i) (e j) = if i = j then 1 else 0) := by
  induction k generalizing W with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let W' : Submodule ℝ W := Submodule.span ℝ (Set.range fun i : Fin k => b i.castSucc)
    have hli : LinearIndependent ℝ (fun i : Fin k => b i.castSucc) :=
      b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective k)
    let b' : Module.Basis (Fin k) ℝ (W'.map W.subtype) :=
      (Module.Basis.span hli).map (W'.equivMapOfInjective W.subtype W.injective_subtype)
    obtain ⟨e', he'W, he'on⟩ := ih (W'.map W.subtype) b'
    have he'in : ∀ i : Fin k, e' i ∈ W := fun i => by
      obtain ⟨u, _, hu⟩ := he'W i; exact hu ▸ u.2
    let u0 : V := (b (Fin.last k)).1 - ∑ i : Fin k, B (b (Fin.last k)).1 (e' i) • e' i
    have hu0W : u0 ∈ W := W.sub_mem (b (Fin.last k)).2
      (W.sum_mem fun i _ => W.smul_mem _ (he'in i))
    have hu0_orth : ∀ j : Fin k, B u0 (e' j) = 0 := fun j => by
      simp only [u0, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, he'on, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    have hu0_ne : u0 ≠ 0 := by
      intro h0
      have hmem : b (Fin.last k) ∈ W' := by
        have hsum : (b (Fin.last k)).1 = ∑ i : Fin k, B (b (Fin.last k)).1 (e' i) • e' i :=
          sub_eq_zero.mp h0
        have hsumW' : ∑ i : Fin k, B (b (Fin.last k)).1 (e' i) • e' i ∈ W'.map W.subtype :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he'W i)
        rw [← hsum] at hsumW'
        obtain ⟨w, hw, hweq⟩ := hsumW'
        have : w = b (Fin.last k) := Subtype.ext hweq
        rwa [← this]
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hrel : ∑ i : Fin (k + 1), (Fin.lastCases (-1 : ℝ) c : Fin (k + 1) → ℝ) i • b i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, neg_one_smul, hc, add_neg_cancel]
      have hlast := Fintype.linearIndependent_iff.mp b.linearIndependent _ hrel (Fin.last k)
      simp at hlast
    let r : ℝ := Real.sqrt (B u0 u0)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (hpos u0 hu0_ne)
    let uk : V := r⁻¹ • u0
    have huk_norm : B uk uk = 1 := by
      have hsq : r * r = B u0 u0 := Real.mul_self_sqrt (le_of_lt (hpos u0 hu0_ne))
      simp only [uk, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hrpos]
      linarith only [hsq]
    refine ⟨Fin.lastCases uk e', fun i => Fin.lastCases (motive := fun j => (Fin.lastCases uk e' : Fin (k + 1) → V) j ∈ W) (by simpa using W.smul_mem _ hu0W) (fun j => by simpa using he'in j) i, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [huk_norm]
      · simp [uk, hu0_orth j', (Fin.castSucc_lt_last j').ne']
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hsym,
          if_neg (Fin.castSucc_lt_last i').ne]
        simp [uk, hu0_orth i']
      · simp [he'on i' j', Fin.castSucc_inj]

private lemma vert_horiz_decomp {nM k : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p)) (p : N) :
    let Vp : Submodule ℝ (TangentSpace (𝓡 (nM + k)) p) :=
      LinearMap.ker (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p).toLinearMap
    Module.finrank ℝ Vp = k ∧
    ∀ v : TangentSpace (𝓡 (nM + k)) p,
      ∃! u : TangentSpace (𝓡 (nM + k)) p,
        IsVertical nM π p u ∧ IsHorizontal nM gN π p (v - u) := by
  intro Vp
  have : FiniteDimensional ℝ (TangentSpace (𝓡 (nM + k)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (nM + k)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 nM) (π p)) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc nM))
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p).toLinearMap
  have hrng : Module.finrank ℝ
      (LinearMap.range (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p).toLinearMap) = nM := by
    rw [LinearMap.range_eq_top.mpr (hsurj p)]
    exact (LinearEquiv.ofTop _ rfl).finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have htot : Module.finrank ℝ (TangentSpace (𝓡 (nM + k)) p) = nM + k :=
    finrank_euclideanSpace_fin (𝕜 := ℝ)
  have hdim : Module.finrank ℝ Vp = k := by
    change _ + Module.finrank ℝ Vp = _ at hrn; omega
  refine ⟨hdim, fun v => ?_⟩
  let b : Module.Basis (Fin k) ℝ Vp := (Module.finBasis ℝ Vp).reindex (finCongr hdim)
  obtain ⟨e, heV, heon⟩ := gram_schmidt_onb (gN.inner p) (gN.symm p) (gN.pos p) Vp b
  let u : TangentSpace (𝓡 (nM + k)) p := ∑ i : Fin k, gN.inner p v (e i) • e i
  have huV : IsVertical nM π p u := Vp.sum_mem fun i _ => Vp.smul_mem _ (heV i)
  have hbe : ∀ w ∈ Vp, w = ∑ i : Fin k, gN.inner p w (e i) • e i := by
    have hli : LinearIndependent ℝ (fun i : Fin k => (⟨e i, heV i⟩ : Vp)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hv0 : ∑ i : Fin k, c i • e i = 0 := by
        have := congr_arg Subtype.val hc
        rwa [AddSubmonoidClass.coe_finsetSum] at this
      have h0 : gN.inner p (∑ i : Fin k, c i • e i) (e j) = 0 := by
        rw [hv0, map_zero, LinearMap.zero_apply]
      simpa [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        heon, mul_ite] using h0
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · intro w hw
      have hsub : Subsingleton Vp := Module.finrank_zero_iff.mp hdim
      have hw0 : w = 0 :=
        congr_arg Subtype.val (show (⟨w, hw⟩ : Vp) = 0 from Subsingleton.elim _ _)
      simp [hw0]
    · have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
      let be : Module.Basis (Fin k) ℝ Vp :=
        basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
      have hbe_coe : ∀ i : Fin k, (be i).1 = e i := fun i => by
        simp [be, coe_basisOfLinearIndependentOfCardEqFinrank]
      intro w hw
      have hrep : (∑ i : Fin k, be.repr ⟨w, hw⟩ i • e i) = w := by
        have h := congr_arg Subtype.val (be.sum_repr ⟨w, hw⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h
        simpa only [SetLike.val_smul, hbe_coe] using h
      have hcoef : ∀ j : Fin k, gN.inner p w (e j) = be.repr ⟨w, hw⟩ j := fun j => by
        have hgw : gN.inner p w (e j) = gN.inner p (∑ i : Fin k, be.repr ⟨w, hw⟩ i • e i) (e j) := by rw [hrep]
        rw [hgw, _root_.map_sum (gN.inner p), LinearMap.sum_apply]
        have hsum_eq : (∑ i : Fin k, gN.inner p (be.repr ⟨w, hw⟩ i • e i) (e j)) =
            ∑ i : Fin k, be.repr ⟨w, hw⟩ i * (if i = j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => by
            rw [(gN.inner p).map_smul, LinearMap.smul_apply, smul_eq_mul, heon i j]
        rw [hsum_eq]; simp
      exact hrep.symm.trans (Finset.sum_congr rfl fun j _ => by rw [hcoef j])
  have hvh : IsHorizontal nM gN π p (v - u) := by
    have hvu : ∀ j : Fin k, gN.inner p (v - u) (e j) = 0 := fun j => by
      rw [(gN.inner p).map_sub, LinearMap.sub_apply]
      have hue : gN.inner p u (e j) = gN.inner p v (e j) := by
        dsimp only [u]
        rw [_root_.map_sum (gN.inner p), LinearMap.sum_apply]
        have hs : (∑ i : Fin k, gN.inner p (gN.inner p v (e i) • e i) (e j)) =
            ∑ i : Fin k, gN.inner p v (e i) * (if i = j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => by
            rw [(gN.inner p).map_smul, LinearMap.smul_apply, smul_eq_mul, heon i j]
        rw [hs]; simp
      rw [hue, sub_self]
    intro w hw
    rw [hbe w hw, _root_.map_sum (gN.inner p (v - u))]
    exact Finset.sum_eq_zero fun j _ => by
      rw [(gN.inner p (v - u)).map_smul, hvu j, smul_eq_mul, mul_zero]
  refine ⟨u, ⟨huV, hvh⟩, fun u' ⟨hu'V, hu'h⟩ => ?_⟩
  by_contra hne
  have hdiffV : IsVertical nM π p (u' - u) := Vp.sub_mem hu'V huV
  have hdiffH : gN.inner p (u' - u) (u' - u) = 0 := by
    have h3 : gN.inner p ((v - u) - (v - u')) (u' - u) = 0 := by
      rw [(gN.inner p).map_sub, LinearMap.sub_apply, hvh _ hdiffV, hu'h _ hdiffV, sub_self]
    simpa [sub_sub_sub_cancel_left] using h3
  exact (ne_of_gt (gN.pos p (u' - u) (sub_ne_zero.mpr hne))) hdiffH

private noncomputable def vertProj (nM k : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    (X : VF (nM + k) N) : VF (nM + k) N :=
  fun p => Classical.choose ((vert_horiz_decomp gN hsurj p).2 (X p))

private noncomputable def horizProj (nM k : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    (X : VF (nM + k) N) : VF (nM + k) N :=
  fun p => X p - vertProj nM k gN hsurj X p

private lemma vertProj_spec {nM k : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    (X : VF (nM + k) N) (p : N) :
    IsVertical nM π p (vertProj nM k gN hsurj X p) ∧
    IsHorizontal nM gN π p (horizProj nM k gN hsurj X p) :=
  (Classical.choose_spec ((vert_horiz_decomp gN hsurj p).2 (X p))).1

private lemma vertProj_eq_of_vert {nM k : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    {X : VF (nM + k) N} {p : N} (u : TangentSpace (𝓡 (nM + k)) p)
    (huV : IsVertical nM π p u) (huH : IsHorizontal nM gN π p (X p - u)) :
    vertProj nM k gN hsurj X p = u :=
  ((Classical.choose_spec ((vert_horiz_decomp gN hsurj p).2 (X p))).2 u ⟨huV, huH⟩).symm

private lemma smooth_matrix_det {n d : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {A : N → Matrix (Fin d) (Fin d) ℝ} {p : N}
    (hA : ∀ i j, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => A q i j) p) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => (A q).det) p := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun a _ => hA (σ a) a)

private lemma smooth_matrix_inv_entry {n d : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {A : N → Matrix (Fin d) (Fin d) ℝ} {p : N}
    (hA : ∀ i j, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => A q i j) p)
    (hdet : (A p).det ≠ 0) (i j : Fin d) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => (A q)⁻¹ i j) p := by
  have hd : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => (A q).det) p := smooth_matrix_det hA
  have hadj : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => (A q).adjugate i j) p := by
    simp only [Matrix.adjugate_apply]
    refine smooth_matrix_det fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contMDiffAt_const
    · simp only [Matrix.updateRow_ne ha]
      exact hA a b
  have hd_inv : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => ((A q).det)⁻¹) p :=
    ((contDiffAt_inv ℝ hdet).contMDiffAt).comp p hd
  have hinv_eq : (fun q => (A q)⁻¹ i j) =ᶠ[𝓝 p]
      fun q => ((A q).det)⁻¹ * (A q).adjugate i j := by
    filter_upwards [hd.continuousAt.eventually_ne hdet] with q hq
    have hu : IsUnit (A q).det := isUnit_iff_ne_zero.mpr hq
    simp [Matrix.inv_def, Ring.inverse_of_isUnit hu]
  exact (hd_inv.mul hadj).congr_of_eventuallyEq hinv_eq

private lemma local_dπ_coord_smooth {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    {π : N → M} (hπ : ContMDiff (𝓡 nN) (𝓡 nM) ∞ π)
    {X : VF nN N} (hX : IsSmoothVF X) (p0 q0 : N)
    (hq0 : π q0 ∈ (chartAt (Euc nM) (π p0)).source) (α : Fin nM) :
    ContMDiffAt (𝓡 nN) 𝓘(ℝ, ℝ) ∞
      (fun q => (mfderiv (𝓡 nM) (𝓡 nM) (chartAt (Euc nM) (π p0)) (π q)
        (mfderiv (𝓡 nN) (𝓡 nM) π q (X q))).ofLp α) q0 := by
  let eM := chartAt (Euc nM) (π p0)
  let U : Set N := π ⁻¹' eM.source
  have hU : IsOpen U := eM.open_source.preimage hπ.continuous
  let pr : Euc nM →L[ℝ] ℝ := EuclideanSpace.proj α
  let h : N → ℝ := fun q => pr (eM (π q))
  have hh : ∀ q ∈ U, ContMDiffAt (𝓡 nN) 𝓘(ℝ, ℝ) ∞ h q := fun q hq =>
    pr.contDiff.contDiffAt.contMDiffAt.comp q ((chart_smoothAt (π p0) hq).comp q (hπ q))
  refine (dirDeriv_smoothAt hX hU hq0 hh).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hq0] with q hq
  have hchM : MDifferentiableAt (𝓡 nM) 𝓘(ℝ, Euc nM) eM (π q) :=
    (chart_smoothAt (π p0) hq).mdifferentiableAt (by simp)
  have hπq : MDifferentiableAt (𝓡 nN) (𝓡 nM) π q := (hπ q).mdifferentiableAt (by simp)
  have hpr : MDifferentiableAt 𝓘(ℝ, Euc nM) 𝓘(ℝ, ℝ) pr (eM (π q)) :=
    (pr.contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  unfold dirDeriv
  have hc1 : mfderiv (𝓡 nN) 𝓘(ℝ, ℝ) h q (X q) =
      mfderiv 𝓘(ℝ, Euc nM) 𝓘(ℝ, ℝ) pr (eM (π q))
        (mfderiv (𝓡 nN) 𝓘(ℝ, Euc nM) (eM ∘ π) q (X q)) :=
    DFunLike.congr_fun (mfderiv_comp q hpr (hchM.comp q hπq)) (X q)
  have hc2 : mfderiv (𝓡 nN) 𝓘(ℝ, Euc nM) (eM ∘ π) q (X q) =
      mfderiv (𝓡 nM) (𝓡 nM) eM (π q) (mfderiv (𝓡 nN) (𝓡 nM) π q (X q)) :=
    DFunLike.congr_fun (mfderiv_comp q hchM hπq) (X q)
  exact (hc1.trans (by rw [hc2, mfderiv_eq_fderiv, pr.fderiv]; rfl)).symm

private lemma chart_cM_bijective {nM : ℕ} {N M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    (π : N → M) (p q : N) (hπq : π q ∈ (chartAt (Euc nM) (π p)).source) :
    Function.Bijective (mfderiv (𝓡 nM) (𝓡 nM) (chartAt (Euc nM) (π p)) (π q)) := by
  obtain ⟨h1, h2⟩ := chart_mfderiv_equiv (π p) (π q) hπq
  refine ⟨fun v1 v2 hv => ?_,
    fun y => ⟨mfderiv (𝓡 nM) (𝓡 nM) (chartAt (Euc nM) (π p)).symm
      (chartAt (Euc nM) (π p) (π q)) y, ?_⟩⟩
  · exact (h1 v1).symm.trans ((congr_arg _ hv).trans (h1 v2))
  · exact h2 y

private lemma isSmoothVF_vertProj {nM k : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [T2Space N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hπ : ContMDiff (𝓡 (nM + k)) (𝓡 nM) ∞ π)
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    {X : VF (nM + k) N} (hX : IsSmoothVF X) :
    IsSmoothVF (vertProj nM k gN hsurj X) := by
  intro p
  let eM := chartAt (Euc nM) (π p)
  have hπp : π p ∈ eM.source := mem_chart_source (Euc nM) (π p)
  let cM : ∀ q : N, TangentSpace (𝓡 nM) (π q) →L[ℝ] Euc nM :=
    fun q => mfderiv (𝓡 nM) (𝓡 nM) eM (π q)
  have hlift : ∀ α : Fin nM, ∃ H : VF (nM + k) N, IsSmoothVF H ∧
      cM p (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p (H p)) = EuclideanSpace.single α 1 := by
    intro α
    obtain ⟨y, hy⟩ := (chart_cM_bijective π p p hπp).2 (EuclideanSpace.single α 1)
    obtain ⟨v, hv⟩ := hsurj p y
    obtain ⟨H, hHs, hHp⟩ := exists_smooth_vf_eq p v
    exact ⟨H, hHs, by dsimp only [cM]; rw [hHp, hv]; exact hy⟩
  choose H hHs hHp using hlift
  let Vp : Submodule ℝ (TangentSpace (𝓡 (nM + k)) p) :=
    LinearMap.ker (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p).toLinearMap
  have hdim : Module.finrank ℝ Vp = k := (vert_horiz_decomp gN hsurj p).1
  have : FiniteDimensional ℝ (TangentSpace (𝓡 (nM + k)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (nM + k)))
  let bV : Module.Basis (Fin k) ℝ Vp := (Module.finBasis ℝ Vp).reindex (finCongr hdim)
  choose W hWs hWp using fun a : Fin k => exists_smooth_vf_eq p (bV a).1
  let A : N → Matrix (Fin nM) (Fin nM) ℝ := fun q α β =>
    (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (H β q))).ofLp α
  have hAp : A p = 1 := by
    ext α β; simp [A, hHp β, Matrix.one_apply]
  have hAdet : (A p).det ≠ 0 := by rw [hAp, Matrix.det_one]; exact one_ne_zero
  have hAsm : ∀ q, π q ∈ eM.source →
      ∀ α β, ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (fun z => A z α β) q :=
    fun q hq α β => local_dπ_coord_smooth hπ (hHs β) p q hq α
  let Uopen : Set N := {q | π q ∈ eM.source ∧ (A q).det ≠ 0}
  have hUopen : IsOpen Uopen := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hq1, hq2⟩
    have h1 := ContinuousAt.preimage_mem_nhds (hπ q).continuousAt (eM.open_source.mem_nhds hq1)
    have h2 := (smooth_matrix_det (hAsm q hq1)).continuousAt.eventually_ne hq2
    exact Filter.inter_mem h1 h2
  have hpU : p ∈ Uopen := ⟨hπp, hAdet⟩
  let coeffW : Fin k → Fin nM → N → ℝ := fun a β q =>
    ∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (W a q))).ofLp γ
  have hcoeffW_sm : ∀ a β, ∀ q ∈ Uopen,
      ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (coeffW a β) q :=
    fun a β q ⟨hq1, hq2⟩ => ContMDiffAt.sum fun γ _ =>
      (smooth_matrix_inv_entry (hAsm q hq1) hq2 β γ).mul
        (local_dπ_coord_smooth hπ (hWs a) p q hq1 γ)
  choose cg hcg_sm hcg_ev using fun a β => exists_smooth_cutoff hUopen hpU (hcoeffW_sm a β)
  let U : Fin k → VF (nM + k) N := fun a q =>
    W a q - ∑ β : Fin nM, cg a β q • H β q
  have hUs : ∀ a : Fin k, IsSmoothVF (U a) := fun a =>
    isSmoothVF_sub (hWs a) (isSmoothVF_sum Finset.univ _ fun β _ =>
      isSmoothVF_smul (hcg_sm a β) (hHs β))
  have hUp : ∀ a : Fin k, U a p = (bV a).1 := fun a => by
    have h0 : ∀ β, cg a β p = 0 := fun β => by
      rw [(hcg_ev a β).self_of_nhds]
      have hW0 : mfderiv (𝓡 (nM + k)) (𝓡 nM) π p (W a p) = 0 := by
        rw [hWp a]; exact (bV a).2
      simp [coeffW, hW0]
    simp [U, hWp a, h0]
  have hU_vert : ∀ᶠ q in 𝓝 p, ∀ a : Fin k, IsVertical nM π q (U a q) := by
    have hall_cg : ∀ᶠ q in 𝓝 p, ∀ a β, cg a β q = coeffW a β q :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun β => hcg_ev a β
    filter_upwards [hUopen.mem_nhds hpU, hall_cg] with q ⟨hqπ, hqdet⟩ hqcg a
    apply (chart_cM_bijective π p q hqπ).1
    rw [map_zero]
    apply PiLp.ext; intro α
    have hmul : A q * (A q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A q) (isUnit_iff_ne_zero.mpr hqdet)
    have hsum : ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ *
        (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (W a q))).ofLp γ) * A q α β =
        ∑ γ : Fin nM, (A q * (A q)⁻¹) α γ *
          (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (W a q))).ofLp γ := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
    let Lq : TangentSpace (𝓡 (nM + k)) q →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj α : Euc nM →L[ℝ] ℝ).toLinearMap.comp
        ((cM q).toLinearMap.comp (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q).toLinearMap)
    have hL : Lq (U a q) = (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (W a q))).ofLp α -
        ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ *
          (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (W a q))).ofLp γ) * A q α β := by
      simp only [U, map_sub, map_sum, map_smul, smul_eq_mul, hqcg, coeffW]
      rfl
    change Lq (U a q) = 0
    rw [hL, hsum, hmul]
    simp [Matrix.one_apply]
  let G : N → Matrix (Fin k) (Fin k) ℝ := fun q a b => gN.inner q (U a q) (U b q)
  have hGsm : ∀ a b, ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (fun q => G q a b) p :=
    fun a b => gN.smooth (U a) (U b) (hUs a) (hUs b) p
  have hGdet : (G p).det ≠ 0 := by
    intro hd0
    obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    let v : TangentSpace (𝓡 (nM + k)) p := ∑ b : Fin k, c b • U b p
    have hv0 : gN.inner p v v = 0 := by
      have hcalc : gN.inner p v v = ∑ a : Fin k, c a * ((G p).mulVec c a) := by
        have h1 : gN.inner p v v = ∑ a : Fin k, c a * gN.inner p (U a p) v := by
          change gN.inner p (∑ a : Fin k, c a • U a p) v = _
          rw [_root_.map_sum (gN.inner p), LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun a _ => by
            rw [(gN.inner p).map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        dsimp only [v, G, Matrix.mulVec, dotProduct]
        rw [_root_.map_sum (gN.inner p (U a p))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [(gN.inner p (U a p)).map_smul, smul_eq_mul, mul_comm]
      rw [hcalc]
      simp [hmul]
    have hvne : v ≠ 0 := by
      intro hz
      have hsub : ∑ b : Fin k, c b • bV b = 0 := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        have hsum_eq : (∑ b : Fin k, ((c b • bV b : Vp) : TangentSpace (𝓡 (nM + k)) p)) = v :=
          Finset.sum_congr rfl fun b _ => by change c b • (bV b).1 = c b • U b p; rw [hUp b]
        exact hsum_eq.trans hz)
      exact hc0 (funext (Fintype.linearIndependent_iff.mp bV.linearIndependent c hsub))
    exact (ne_of_gt (gN.pos p v hvne)) hv0
  let formula : VF (nM + k) N := fun q =>
    ∑ a : Fin k, (∑ b : Fin k, (G q)⁻¹ a b * gN.inner q (X q) (U b q)) • U a q
  rw [smoothVF_at_iff]
  have hform_sm : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, Euc (nM + k)) ∞
      (fun q => tangentCoordChange (𝓡 (nM + k)) q p q (formula q)) p := by
    have hfeq : (fun q => tangentCoordChange (𝓡 (nM + k)) q p q (formula q)) =
        fun q => ∑ a : Fin k, (∑ b : Fin k, (G q)⁻¹ a b * gN.inner q (X q) (U b q)) •
          tangentCoordChange (𝓡 (nM + k)) q p q (U a q) := funext fun q => by
      exact (_root_.map_sum (tangentCoordChange (𝓡 (nM + k)) q p q) _ _).trans
        (Finset.sum_congr rfl fun a _ => (tangentCoordChange (𝓡 (nM + k)) q p q).map_smul _ _)
    rw [hfeq]
    refine ContMDiffAt.sum fun a _ => ?_
    have hcoef : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞
        (fun q => ∑ b : Fin k, (G q)⁻¹ a b * gN.inner q (X q) (U b q)) p :=
      ContMDiffAt.sum fun b _ =>
        (smooth_matrix_inv_entry hGsm hGdet a b).mul (gN.smooth X (U b) hX (hUs b) p)
    exact hcoef.smul ((smoothVF_at_iff (U a) p).mp (hUs a p))
  refine hform_sm.congr_of_eventuallyEq ?_
  filter_upwards [hU_vert, (smooth_matrix_det hGsm).continuousAt.eventually_ne hGdet]
    with q hqU hqG
  congr 1
  let Vq : Submodule ℝ (TangentSpace (𝓡 (nM + k)) q) :=
    LinearMap.ker (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q).toLinearMap
  refine vertProj_eq_of_vert gN hsurj (X := X) (formula q)
    (Vq.sum_mem fun a _ => Vq.smul_mem _ (hqU a)) ?_
  have hUq_li : LinearIndependent ℝ (fun a : Fin k => (⟨U a q, hqU a⟩ : Vq)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul0 : (G q).mulVec c = 0 := by
      ext a
      have hv0 : ∑ b : Fin k, c b • U b q = 0 := by
        have h := congr_arg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at h
        exact h
      have h0 : gN.inner q (U a q) (∑ b : Fin k, c b • U b q) = 0 := by
        rw [hv0]; exact (gN.inner q (U a q)).map_zero
      rw [_root_.map_sum (gN.inner q (U a q))] at h0
      have h1 : (G q).mulVec c a = ∑ b : Fin k, gN.inner q (U a q) (c b • U b q) := by
        dsimp only [Matrix.mulVec, dotProduct, G]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(gN.inner q (U a q)).map_smul, smul_eq_mul, mul_comm]
      exact h1.trans h0
    intro a
    have hres := congr_arg (G q)⁻¹.mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hqG),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hres
    exact congr_fun hres a
  have : FiniteDimensional ℝ (TangentSpace (𝓡 (nM + k)) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (nM + k)))
  have hGinv_symm : ∀ a b : Fin k, (G q)⁻¹ b a = (G q)⁻¹ a b := fun a b => by
    have hGt : (G q)ᵀ = G q := by ext i j; exact gN.symm q (U j q) (U i q)
    have ht : ((G q)⁻¹)ᵀ = (G q)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hGt]
    exact congr_fun (congr_fun ht a) b
  have horth_c : ∀ c : Fin k, gN.inner q (X q - formula q) (U c q) = 0 := by
    intro c
    have hmul : (G q)⁻¹ * G q = 1 :=
      Matrix.nonsing_inv_mul (G q) (isUnit_iff_ne_zero.mpr hqG)
    have hsum : ∑ a : Fin k, (∑ b : Fin k, (G q)⁻¹ a b * gN.inner q (X q) (U b q)) *
        gN.inner q (U a q) (U c q) =
        ∑ b : Fin k, gN.inner q (X q) (U b q) * ((G q)⁻¹ * G q) b c := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hGinv_symm a b]; dsimp only [G]; ring
    rw [(gN.inner q).map_sub, LinearMap.sub_apply]
    have hfm : gN.inner q (formula q) (U c q) =
        ∑ a : Fin k, (∑ b : Fin k, (G q)⁻¹ a b * gN.inner q (X q) (U b q)) *
          gN.inner q (U a q) (U c q) := by
      dsimp only [formula]
      rw [_root_.map_sum (gN.inner q), LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(gN.inner q).map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hfm, hsum, hmul]
    simp [Matrix.one_apply]
  intro w hw
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hsub : Subsingleton Vq :=
      Module.finrank_zero_iff.mp (vert_horiz_decomp gN hsurj q).1
    have hw0 : w = 0 := congr_arg Subtype.val (show (⟨w, hw⟩ : Vq) = 0 from Subsingleton.elim _ _)
    rw [hw0]; exact (gN.inner q (X q - formula q)).map_zero
  · have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
    let bVq : Module.Basis (Fin k) ℝ Vq :=
      basisOfLinearIndependentOfCardEqFinrank hUq_li
        (by rw [Fintype.card_fin, (vert_horiz_decomp gN hsurj q).1])
    have hbVq_coe : ∀ c : Fin k, (bVq c).1 = U c q := fun c => by
      simp [bVq, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hrep : (∑ c : Fin k, bVq.repr ⟨w, hw⟩ c • U c q) = w := by
      have h := congr_arg Subtype.val (bVq.sum_repr ⟨w, hw⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      simpa only [SetLike.val_smul, hbVq_coe] using h
    rw [← hrep, _root_.map_sum (gN.inner q (X q - formula q))]
    exact Finset.sum_eq_zero fun c _ => by
      rw [(gN.inner q (X q - formula q)).map_smul, horth_c c, smul_eq_mul, mul_zero]

private lemma exists_basic_horiz_lift {nM k : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [T2Space N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    (gN : RiemannianMetric (nM + k) N) {π : N → M}
    (hπ : ContMDiff (𝓡 (nM + k)) (𝓡 nM) ∞ π)
    (hsurj : ∀ p, Function.Surjective (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p))
    {ξ : VF nM M} (hξ : IsSmoothVF ξ) :
    ∃ X : VF (nM + k) N, IsHorizontalVF nM gN π X ∧
      ∀ q, mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (X q) = ξ (π q) := by
  have hex : ∀ q : N, ∃! v : TangentSpace (𝓡 (nM + k)) q,
      IsHorizontal nM gN π q v ∧ mfderiv (𝓡 (nM + k)) (𝓡 nM) π q v = ξ (π q) := by
    intro q
    obtain ⟨v0, hv0⟩ := hsurj q (ξ (π q))
    let c0 : VF (nM + k) N := fun _ => v0
    refine ⟨horizProj nM k gN hsurj c0 q, ?_, ?_⟩
    · refine ⟨(vertProj_spec gN hsurj c0 q).2, ?_⟩
      have hv1 : mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (vertProj nM k gN hsurj c0 q) = 0 :=
        (vertProj_spec gN hsurj c0 q).1
      simp only [horizProj, c0, map_sub, hv1, sub_zero, hv0]
    · rintro v1 ⟨h1h, h1p⟩
      have hv1 : mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (vertProj nM k gN hsurj c0 q) = 0 :=
        (vertProj_spec gN hsurj c0 q).1
      have hdiffV : IsVertical nM π q (v1 - horizProj nM k gN hsurj c0 q) := by
        simp only [IsVertical, horizProj, c0, map_sub, h1p, hv1, sub_zero, hv0, sub_self]
      by_contra hne
      have h0 : gN.inner q (v1 - horizProj nM k gN hsurj c0 q)
          (v1 - horizProj nM k gN hsurj c0 q) = 0 := by
        rw [(gN.inner q).map_sub, LinearMap.sub_apply, h1h _ hdiffV,
          (vertProj_spec gN hsurj c0 q).2 _ hdiffV, sub_self]
      exact (ne_of_gt (gN.pos q _ (sub_ne_zero.mpr hne))) h0
  let X : VF (nM + k) N := fun q => Classical.choose (hex q)
  have hXspec : ∀ q, IsHorizontal nM gN π q (X q) ∧
      mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (X q) = ξ (π q) :=
    fun q => (Classical.choose_spec (hex q)).1
  refine ⟨X, ⟨fun p => ?_, fun q => (hXspec q).1⟩, fun q => (hXspec q).2⟩
  let eM := chartAt (Euc nM) (π p)
  have hπp : π p ∈ eM.source := mem_chart_source (Euc nM) (π p)
  let cM : ∀ q : N, TangentSpace (𝓡 nM) (π q) →L[ℝ] Euc nM :=
    fun q => mfderiv (𝓡 nM) (𝓡 nM) eM (π q)
  have hlift : ∀ α : Fin nM, ∃ H0 : VF (nM + k) N, IsSmoothVF H0 ∧
      cM p (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p (H0 p)) = EuclideanSpace.single α 1 := by
    intro α
    obtain ⟨y, hy⟩ := (chart_cM_bijective π p p hπp).2 (EuclideanSpace.single α 1)
    obtain ⟨v, hv⟩ := hsurj p y
    obtain ⟨H0, hHs, hHp⟩ := exists_smooth_vf_eq p v
    exact ⟨H0, hHs, by dsimp only [cM]; rw [hHp, hv]; exact hy⟩
  choose H0 hH0s hH0p using hlift
  let H : Fin nM → VF (nM + k) N := fun β => horizProj nM k gN hsurj (H0 β)
  have hHs : ∀ β, IsSmoothVF (H β) := fun β =>
    isSmoothVF_sub (hH0s β) (isSmoothVF_vertProj gN hπ hsurj (hH0s β))
  have hHd : ∀ β q, mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (H β q) =
      mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (H0 β q) := fun β q => by
    have hv : mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (vertProj nM k gN hsurj (H0 β) q) = 0 :=
      (vertProj_spec gN hsurj (H0 β) q).1
    simp [H, horizProj, hv]
  let A : N → Matrix (Fin nM) (Fin nM) ℝ := fun q α β =>
    (cM q (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (H β q))).ofLp α
  have hAp : A p = 1 := by
    ext α β; simp [A, hHd, hH0p β, Matrix.one_apply]
  have hAdet : (A p).det ≠ 0 := by rw [hAp, Matrix.det_one]; exact one_ne_zero
  have hAsm : ∀ α β, ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (fun q => A q α β) p :=
    fun α β => local_dπ_coord_smooth hπ (hHs β) p p hπp α
  have hξ_coord : ∀ γ : Fin nM,
      ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (fun q => (cM q (ξ (π q))).ofLp γ) p := by
    intro γ
    let Ξc : Euc nM → Euc nM := fun y => mfderiv (𝓡 nM) (𝓡 nM) eM (eM.symm y) (ξ (eM.symm y))
    have hΞ : ContDiffAt ℝ ∞ Ξc (eM (π p)) :=
      (chart_vf_smooth hξ (π p)).contDiffAt (eM.open_target.mem_nhds (eM.map_source hπp))
    have heM_sm : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, Euc nM) ∞ (eM ∘ π) p :=
      (chart_smoothAt (π p) hπp).comp p (hπ p)
    let pr : Euc nM →L[ℝ] ℝ := EuclideanSpace.proj γ
    have h1 : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, Euc nM) ∞ (Ξc ∘ (eM ∘ π)) p :=
      hΞ.contMDiffAt.comp p heM_sm
    have hcomp : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ (pr ∘ (Ξc ∘ (eM ∘ π))) p :=
      pr.contDiff.contDiffAt.contMDiffAt.comp p h1
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [ContinuousAt.preimage_mem_nhds (hπ p).continuousAt
      (eM.open_source.mem_nhds hπp)] with q hq
    have hfn : ∀ z : M, z = π q →
        (mfderiv (𝓡 nM) (𝓡 nM) eM z (ξ z)).ofLp γ = (cM q (ξ (π q))).ofLp γ := by
      rintro _ rfl; rfl
    exact (hfn (eM.symm (eM (π q))) (eM.left_inv hq)).symm
  let formula : VF (nM + k) N := fun q =>
    ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (ξ (π q))).ofLp γ) • H β q
  rw [smoothVF_at_iff]
  have hform_sm : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, Euc (nM + k)) ∞
      (fun q => tangentCoordChange (𝓡 (nM + k)) q p q (formula q)) p := by
    have hfeq : (fun q => tangentCoordChange (𝓡 (nM + k)) q p q (formula q)) =
        fun q => ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (ξ (π q))).ofLp γ) •
          tangentCoordChange (𝓡 (nM + k)) q p q (H β q) := funext fun q => by
      exact (_root_.map_sum (tangentCoordChange (𝓡 (nM + k)) q p q) _ _).trans
        (Finset.sum_congr rfl fun β _ => (tangentCoordChange (𝓡 (nM + k)) q p q).map_smul _ _)
    rw [hfeq]
    refine ContMDiffAt.sum fun β _ => ?_
    have hc : ContMDiffAt (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞
        (fun q => ∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (ξ (π q))).ofLp γ) p :=
      ContMDiffAt.sum fun γ _ => (smooth_matrix_inv_entry hAsm hAdet β γ).mul (hξ_coord γ)
    exact hc.smul ((smoothVF_at_iff (H β) p).mp (hHs β p))
  refine hform_sm.congr_of_eventuallyEq ?_
  filter_upwards [(smooth_matrix_det hAsm).continuousAt.eventually_ne hAdet,
    ContinuousAt.preimage_mem_nhds (hπ p).continuousAt (eM.open_source.mem_nhds hπp)]
    with q hqA hqπ
  congr 1
  refine ((Classical.choose_spec (hex q)).2 (formula q) ⟨?_, ?_⟩).symm
  · intro u hu
    dsimp only [formula, H]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [map_smul, LinearMap.smul_apply, (vertProj_spec gN hsurj (H0 β) q).2 u hu, smul_zero]
  · apply (chart_cM_bijective π p q hqπ).1
    apply PiLp.ext; intro α
    have hmul : A q * (A q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A q) (isUnit_iff_ne_zero.mpr hqA)
    have hsum : ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (ξ (π q))).ofLp γ) * A q α β =
        ∑ γ : Fin nM, (A q * (A q)⁻¹) α γ * (cM q (ξ (π q))).ofLp γ := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
    let Lq : TangentSpace (𝓡 (nM + k)) q →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj α : Euc nM →L[ℝ] ℝ).toLinearMap.comp
        ((cM q).toLinearMap.comp (mfderiv (𝓡 (nM + k)) (𝓡 nM) π q).toLinearMap)
    have hL : Lq (formula q) =
        ∑ β : Fin nM, (∑ γ : Fin nM, (A q)⁻¹ β γ * (cM q (ξ (π q))).ofLp γ) * A q α β := by
      simp only [formula, map_sum, map_smul, smul_eq_mul]
      rfl
    change Lq (formula q) = (cM q (ξ (π q))).ofLp α
    rw [hL, hsum, hmul]
    simp [Matrix.one_apply]

private noncomputable def lieMetric {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (Z U W : VF n N) (p : N) : ℝ :=
  dirDeriv Z (fun q => g.inner q (U q) (W q)) p -
    g.inner p (lieBracket Z U p) (W p) -
    g.inner p (U p) (lieBracket Z W p)

private lemma lieMetric_eq_nabla {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {g : RiemannianMetric n N} {nabla : Connection n N} (hlc : IsLeviCivita g nabla)
    {Z U W : VF n N} (hZ : IsSmoothVF Z) (hU : IsSmoothVF U) (hW : IsSmoothVF W) (p : N) :
    lieMetric g Z U W p =
      g.inner p (nabla U Z p) (W p) + g.inner p (U p) (nabla W Z p) := by
  rcases hlc with ⟨_, _, _, _, _, hmet, htors⟩
  unfold lieMetric
  rw [hmet Z U W hZ hU hW p, ← htors Z U hZ hU p, ← htors Z W hZ hW p,
    (g.inner p).map_sub, LinearMap.sub_apply, (g.inner p (U p)).map_sub]
  ring

private lemma horiz_vertKilling {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    {gN : RiemannianMetric nN N} {nablaN : Connection nN N} {π : N → M}
    (hlc : IsLeviCivita gN nablaN) (htg : HasTotallyGeodesicFibers nM nablaN π)
    {H U W : VF nN N} (hH : IsHorizontalVF nM gN π H)
    (hU : IsVerticalVF nM π U) (hW : IsVerticalVF nM π W) (p : N) :
    lieMetric gN H U W p = 0 := by
  rw [lieMetric_eq_nabla hlc hH.1 hU.1 hW.1 p]
  have hmet := hlc.2.2.2.2.2.1
  have h1 : gN.inner p (nablaN U H p) (W p) = 0 := by
    have h0 : (fun q => gN.inner q (H q) (W q)) = fun _ => 0 :=
      funext fun q => hH.2 q (W q) (hW.2 q)
    have hm := hmet U H W hU.1 hH.1 hW.1 p
    rw [h0, show dirDeriv U (fun _ : N => (0 : ℝ)) p = 0 by unfold dirDeriv; rw [mfderiv_const]; rfl,
      hH.2 p _ (htg U W hU hW p), add_zero] at hm
    exact hm.symm
  have h2 : gN.inner p (U p) (nablaN W H p) = 0 := by
    rw [gN.symm]
    have h0 : (fun q => gN.inner q (H q) (U q)) = fun _ => 0 :=
      funext fun q => hH.2 q (U q) (hU.2 q)
    have hm := hmet W H U hW.1 hH.1 hU.1 p
    rw [h0, show dirDeriv W (fun _ : N => (0 : ℝ)) p = 0 by unfold dirDeriv; rw [mfderiv_const]; rfl,
      hH.2 p _ (htg W U hW hU p), add_zero] at hm
    exact hm.symm
  rw [h1, h2, add_zero]

private lemma lieBracket_jacobi {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    {X Y U : VF n N} (hX : IsSmoothVF X) (hY : IsSmoothVF Y) (hU : IsSmoothVF U) (p : N) :
    lieBracket (lieBracket X Y) U p =
      lieBracket X (lieBracket Y U) p - lieBracket Y (lieBracket X U) p := by
  have h3 : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ 3)
  have : IsManifold (𝓡 n) (minSmoothness ℝ 3) N := IsManifold.of_le (n := ∞) h3
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ 2)
  have h := VectorField.leibniz_identity_mlieBracket_apply (𝕜 := ℝ) (I := 𝓡 n) (x := p)
    ((hX p).of_le h2) ((hY p).of_le h2) ((hU p).of_le h2)
  exact eq_sub_of_add_eq h.symm

private lemma lieMetric_lieBracket_zero {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    {gN : RiemannianMetric nN N} {nablaN : Connection nN N} {π : N → M}
    (hlc : IsLeviCivita gN nablaN) (htg : HasTotallyGeodesicFibers nM nablaN π)
    (hπ : ContMDiff (𝓡 nN) (𝓡 nM) ∞ π)
    {X Y U W : VF nN N} (hX : IsHorizontalVF nM gN π X) (hY : IsHorizontalVF nM gN π Y)
    {ξ η : VF nM M} (hξ : IsSmoothVF ξ) (hη : IsSmoothVF η)
    (hXrel : ∀ q, mfderiv (𝓡 nN) (𝓡 nM) π q (X q) = ξ (π q))
    (hYrel : ∀ q, mfderiv (𝓡 nN) (𝓡 nM) π q (Y q) = η (π q))
    (hU : IsVerticalVF nM π U) (hW : IsVerticalVF nM π W) (p : N) :
    lieMetric gN (lieBracket X Y) U W p = 0 := by
  have hXU : IsVerticalVF nM π (lieBracket X U) :=
    ⟨isSmoothVF_lie hX.1 hU.1, lieBracket_pi_related_zero hπ hX.1 hU hξ hXrel⟩
  have hXW : IsVerticalVF nM π (lieBracket X W) :=
    ⟨isSmoothVF_lie hX.1 hW.1, lieBracket_pi_related_zero hπ hX.1 hW hξ hXrel⟩
  have hYU : IsVerticalVF nM π (lieBracket Y U) :=
    ⟨isSmoothVF_lie hY.1 hU.1, lieBracket_pi_related_zero hπ hY.1 hU hη hYrel⟩
  have hYW : IsVerticalVF nM π (lieBracket Y W) :=
    ⟨isSmoothVF_lie hY.1 hW.1, lieBracket_pi_related_zero hπ hY.1 hW hη hYrel⟩
  have hY0 : ∀ q, dirDeriv Y (fun z => gN.inner z (U z) (W z)) q =
      gN.inner q (lieBracket Y U q) (W q) + gN.inner q (U q) (lieBracket Y W q) := fun q => by
    have := horiz_vertKilling hlc htg hY hU hW q; unfold lieMetric at this; linarith only [this]
  have hX0 : ∀ q, dirDeriv X (fun z => gN.inner z (U z) (W z)) q =
      gN.inner q (lieBracket X U q) (W q) + gN.inner q (U q) (lieBracket X W q) := fun q => by
    have := horiz_vertKilling hlc htg hX hU hW q; unfold lieMetric at this; linarith only [this]
  have hX_YU : dirDeriv X (fun z => gN.inner z (lieBracket Y U z) (W z)) p =
      gN.inner p (lieBracket X (lieBracket Y U) p) (W p) +
        gN.inner p (lieBracket Y U p) (lieBracket X W p) := by
    have := horiz_vertKilling hlc htg hX hYU hW p; unfold lieMetric at this; linarith only [this]
  have hX_YW : dirDeriv X (fun z => gN.inner z (U z) (lieBracket Y W z)) p =
      gN.inner p (lieBracket X U p) (lieBracket Y W p) +
        gN.inner p (U p) (lieBracket X (lieBracket Y W) p) := by
    have := horiz_vertKilling hlc htg hX hU hYW p; unfold lieMetric at this; linarith only [this]
  have hY_XU : dirDeriv Y (fun z => gN.inner z (lieBracket X U z) (W z)) p =
      gN.inner p (lieBracket Y (lieBracket X U) p) (W p) +
        gN.inner p (lieBracket X U p) (lieBracket Y W p) := by
    have := horiz_vertKilling hlc htg hY hXU hW p; unfold lieMetric at this; linarith only [this]
  have hY_XW : dirDeriv Y (fun z => gN.inner z (U z) (lieBracket X W z)) p =
      gN.inner p (lieBracket Y U p) (lieBracket X W p) +
        gN.inner p (U p) (lieBracket Y (lieBracket X W) p) := by
    have := horiz_vertKilling hlc htg hY hU hXW p; unfold lieMetric at this; linarith only [this]
  have hadd_dd : ∀ (Z : VF nN N) (f1 f2 : N → ℝ),
      ContMDiff (𝓡 nN) 𝓘(ℝ, ℝ) ∞ f1 → ContMDiff (𝓡 nN) 𝓘(ℝ, ℝ) ∞ f2 →
      dirDeriv Z (fun z => f1 z + f2 z) p = dirDeriv Z f1 p + dirDeriv Z f2 p := by
    intro Z f1 f2 hf1 hf2
    have hp := mem_chart_source (Euc nN) p
    let e := chartAt (Euc nN) p
    have h1 := chart_dirDeriv_eq (f := fun z => f1 z + f2 z) (p := p) Z
      (fun q _ => (hf1 q).add (hf2 q)) p hp
    have h2 := chart_dirDeriv_eq (f := f1) (p := p) Z (fun q _ => hf1 q) p hp
    have h3 := chart_dirDeriv_eq (f := f2) (p := p) Z (fun q _ => hf2 q) p hp
    rw [h1, h2, h3]
    have hd1 := (chart_fn_smooth hf1 p).differentiableAt (by simp)
    have hd2 := (chart_fn_smooth hf2 p).differentiableAt (by simp)
    exact DFunLike.congr_fun (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
      (mfderiv (𝓡 nN) (𝓡 nN) e p (Z p))
  unfold lieMetric
  rw [dirDeriv_lieBracket hX.1 hY.1 (gN.smooth U W hU.1 hW.1) p,
    show dirDeriv Y (fun z => gN.inner z (U z) (W z)) = _ from funext hY0,
    show dirDeriv X (fun z => gN.inner z (U z) (W z)) = _ from funext hX0,
    hadd_dd X _ _ (gN.smooth _ W hYU.1 hW.1) (gN.smooth U _ hU.1 hYW.1),
    hadd_dd Y _ _ (gN.smooth _ W hXU.1 hW.1) (gN.smooth U _ hU.1 hXW.1),
    hX_YU, hX_YW, hY_XU, hY_XW,
    lieBracket_jacobi hX.1 hY.1 hU.1 p,
    lieBracket_jacobi hX.1 hY.1 hW.1 p,
    (gN.inner p).map_sub, LinearMap.sub_apply, (gN.inner p (U p)).map_sub]
  ring

private lemma bochner_pointwise {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    {gN : RiemannianMetric nN N} {nablaN : Connection nN N} {π : N → M}
    (hlc : IsLeviCivita gN nablaN) (htg : HasTotallyGeodesicFibers nM nablaN π)
    {V : VF nN N} (hV : IsVerticalVF nM π V)
    (hkill : ∀ U W, IsVerticalVF nM π U → IsVerticalVF nM π W →
      ∀ q, gN.inner q (nablaN U V q) (W q) + gN.inner q (U q) (nablaN W V q) = 0)
    {U : VF nN N} (hU : IsVerticalVF nM π U) (p : N) :
    let f : N → ℝ := fun q => (2⁻¹ : ℝ) * gN.inner q (V q) (V q)
    dirDeriv U (dirDeriv U f) p - dirDeriv (nablaN U U) f p =
      gN.inner p (nablaN U V p) (nablaN U V p) -
        gN.inner p (riemannCurv nablaN U V V p) (U p) := by
  intro f
  have hnsm := hlc.1
  have hmet := hlc.2.2.2.2.2.1
  have htors := hlc.2.2.2.2.2.2
  have hVV : IsVerticalVF nM π (nablaN V V) := ⟨hnsm V V hV.1 hV.1, htg V V hV hV⟩
  have hUU : IsVerticalVF nM π (nablaN U U) := ⟨hnsm U U hU.1 hU.1, htg U U hU hU⟩
  have hUV : IsVerticalVF nM π (nablaN U V) := ⟨hnsm U V hU.1 hV.1, htg U V hU hV⟩
  have hVU : IsVerticalVF nM π (nablaN V U) := ⟨hnsm V U hV.1 hU.1, htg V U hV hU⟩
  have hbrUV : IsVerticalVF nM π (lieBracket U V) := by
    refine ⟨isSmoothVF_lie hU.1 hV.1, fun q => ?_⟩
    rw [← htors U V hU.1 hV.1 q]
    have h1 : mfderiv (𝓡 nN) (𝓡 nM) π q (nablaN U V q) = 0 := hUV.2 q
    have h2 : mfderiv (𝓡 nN) (𝓡 nM) π q (nablaN V U q) = 0 := hVU.2 q
    simp [IsVertical, h1, h2]
  have hdf : ∀ W : VF nN N, IsVerticalVF nM π W →
      ∀ q, dirDeriv W f q = -gN.inner q (W q) (nablaN V V q) := by
    intro W hW q
    have hsm : dirDeriv W f q = (2⁻¹ : ℝ) * dirDeriv W (fun z => gN.inner z (V z) (V z)) q := by
      have hq := mem_chart_source (Euc nN) q
      have hg := gN.smooth V V hV.1 hV.1
      let e := chartAt (Euc nN) q
      have h1 := chart_dirDeriv_eq (f := f) (p := q) W
        (fun z _ => contMDiffAt_const.mul (hg z)) q hq
      have h2 := chart_dirDeriv_eq (f := fun z => gN.inner z (V z) (V z)) (p := q) W
        (fun z _ => hg z) q hq
      rw [h1, h2]
      have hd := (chart_fn_smooth hg q).differentiableAt (by simp)
      exact DFunLike.congr_fun (hd.hasFDerivAt.const_mul (2⁻¹ : ℝ)).fderiv
        (mfderiv (𝓡 nN) (𝓡 nN) e q (W q))
    rw [hsm, hmet W V V hW.1 hV.1 hV.1 q, gN.symm q (V q) (nablaN W V q)]
    linarith only [hkill W V hW hV q]
  have hUdf : dirDeriv U f = fun q => -gN.inner q (U q) (nablaN V V q) := funext (hdf U hU)
  have h2 : dirDeriv U (dirDeriv U f) p =
      -gN.inner p (nablaN U U p) (nablaN V V p) -
        gN.inner p (U p) (nablaN U (nablaN V V) p) := by
    rw [hUdf]
    have hneg : dirDeriv U (fun q => -gN.inner q (U q) (nablaN V V q)) p =
        -dirDeriv U (fun q => gN.inner q (U q) (nablaN V V q)) p := by
      have hp := mem_chart_source (Euc nN) p
      have hg := gN.smooth U (nablaN V V) hU.1 hVV.1
      let e := chartAt (Euc nN) p
      have h1 := chart_dirDeriv_eq (f := fun q => -gN.inner q (U q) (nablaN V V q)) (p := p) U
        (fun z _ => (hg z).neg) p hp
      have h2 := chart_dirDeriv_eq (f := fun q => gN.inner q (U q) (nablaN V V q)) (p := p) U
        (fun z _ => hg z) p hp
      rw [h1, h2]
      have hd := (chart_fn_smooth hg p).differentiableAt (by simp)
      exact DFunLike.congr_fun hd.hasFDerivAt.neg.fderiv (mfderiv (𝓡 nN) (𝓡 nN) e p (U p))
    rw [hneg, hmet U U (nablaN V V) hU.1 hU.1 hVV.1 p]
    ring
  have hcurv : nablaN U (nablaN V V) p =
      riemannCurv nablaN U V V p + nablaN V (nablaN U V) p + nablaN (lieBracket U V) V p := by
    unfold riemannCurv
    abel
  have hmid : gN.inner p (U p) (nablaN V (nablaN U V) p) =
      -gN.inner p (nablaN V U p) (nablaN U V p) := by
    have hUU0 : (fun q => gN.inner q (U q) (nablaN U V q)) = fun _ => 0 := funext fun q => by
      have := hkill U U hU hU q
      rw [gN.symm q (nablaN U V q) (U q)] at this
      linarith only [this]
    have hm := hmet V U (nablaN U V) hV.1 hU.1 hUV.1 p
    rw [hUU0, show dirDeriv V (fun _ : N => (0 : ℝ)) p = 0 by unfold dirDeriv; rw [mfderiv_const]; rfl] at hm
    linarith only [hm]
  have hthird : gN.inner p (U p) (nablaN (lieBracket U V) V p) =
      gN.inner p (nablaN U V p) (nablaN V U p) -
        gN.inner p (nablaN U V p) (nablaN U V p) := by
    have hk := hkill U (lieBracket U V) hU hbrUV p
    rw [← htors U V hU.1 hV.1 p, map_sub] at hk
    linarith only [hk]
  rw [h2, hdf (nablaN U U) hUU p, hcurv, map_add, map_add, hmid, hthird,
    gN.symm p (U p) (riemannCurv nablaN U V V p),
    gN.symm p (nablaN V U p) (nablaN U V p)]
  ring

private lemma nabla_zero_of_eq_zero {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {g : RiemannianMetric n N} {nabla : Connection n N} (hlc : IsLeviCivita g nabla)
    {D Y0 : VF n N} (hD : IsSmoothVF D) (hY0 : IsSmoothVF Y0) {p : N} (hDp : D p = 0) :
    nabla D Y0 p = 0 := by
  have haddL := hlc.2.1
  have hsmL := hlc.2.2.1
  let eN := chartAt (Euc n) p
  have hp : p ∈ eN.source := mem_chart_source (Euc n) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp eN.open_target (eN p) (eN.map_source hp)
  let bm : ContDiffBump (eN p) :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith only [hr]
      rIn_lt_rOut := by linarith only [hr] }
  have hcb : Metric.closedBall (eN p) (r / 2) ⊆ eN.target := fun x hx =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr)))
  have hKc : IsClosed (eN.symm '' Metric.closedBall (eN p) (r / 2)) :=
    ((isCompact_closedBall (eN p) (r / 2)).image_of_continuousOn
      (eN.continuousOn_invFun.mono hcb)).isClosed
  classical
  let χ : N → ℝ := fun q => if q ∈ eN.source then bm (eN q) else 0
  have hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ := by
    intro q
    by_cases hq : q ∈ eN.source
    · refine (bm.contDiff.contDiffAt.contMDiffAt.comp q
        (chart_smoothAt p hq)).congr_of_eventuallyEq ?_
      filter_upwards [eN.open_source.mem_nhds hq] with z hz; exact if_pos hz
    · have hqK : q ∉ eN.symm '' Metric.closedBall (eN p) (r / 2) := by
        rintro ⟨x, hx, rfl⟩; exact hq (eN.map_target (hcb hx))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with z hz
      have h0 : χ z = 0 := by
        dsimp only [χ]; split_ifs with hzs
        · by_contra hne
          exact hz ⟨eN z, Metric.ball_subset_closedBall (bm.support_eq ▸ hne), eN.left_inv hzs⟩
        · rfl
      exact h0
  have hloc : ∀ W0 : VF n N, IsSmoothVF W0 → W0 =ᶠ[𝓝 p] (fun _ => 0) → nabla W0 Y0 p = 0 := by
    intro W0 hW0 hw0
    have hw0_at : ∀ᶠ z in 𝓝 (eN.symm (eN p)), W0 z = 0 := by
      rwa [eN.left_inv hp]
    have hw0' : ∀ᶠ x in 𝓝 (eN p), W0 (eN.symm x) = 0 :=
      (chart_symm_smoothAt p (eN.map_source hp)).continuousAt.eventually hw0_at
    obtain ⟨δ, hδ, hδ0⟩ := Metric.eventually_nhds_iff.mp hw0'
    let d : ℝ := min (r / 2) δ
    have hd : 0 < d := lt_min (half_pos hr) hδ
    let bm2 : ContDiffBump (eN p) :=
      { rIn := d / 4
        rOut := d / 2
        rIn_pos := by linarith only [hd]
        rIn_lt_rOut := by linarith only [hd] }
    have hcb2 : Metric.closedBall (eN p) (d / 2) ⊆ eN.target := fun x hx =>
      hcb (Metric.closedBall_subset_closedBall
        (by have : d ≤ r / 2 := min_le_left _ _; linarith only [this, hd]) hx)
    have hKc2 : IsClosed (eN.symm '' Metric.closedBall (eN p) (d / 2)) :=
      ((isCompact_closedBall (eN p) (d / 2)).image_of_continuousOn
        (eN.continuousOn_invFun.mono hcb2)).isClosed
    let ψ : N → ℝ := fun q => if q ∈ eN.source then 1 - bm2 (eN q) else 1
    have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ := by
      intro q
      by_cases hq : q ∈ eN.source
      · refine ((contMDiffAt_const (c := (1 : ℝ))).sub (bm2.contDiff.contDiffAt.contMDiffAt.comp q
          (chart_smoothAt p hq))).congr_of_eventuallyEq ?_
        filter_upwards [eN.open_source.mem_nhds hq] with z hz; exact if_pos hz
      · have hqK : q ∉ eN.symm '' Metric.closedBall (eN p) (d / 2) := by
          rintro ⟨x, hx, rfl⟩; exact hq (eN.map_target (hcb2 hx))
        refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hKc2.isOpen_compl.mem_nhds hqK] with z hz
        dsimp only [ψ]; split_ifs with hzs
        · have hb0 : bm2 (eN z) = 0 := by
            by_contra hne
            exact hz ⟨eN z, Metric.ball_subset_closedBall (bm2.support_eq ▸ hne),
              eN.left_inv hzs⟩
          rw [hb0, sub_zero]
        · rfl
    have hWψ : W0 = fun q => ψ q • W0 q := by
      ext q; dsimp only [ψ]; split_ifs with hqs
      · by_cases hmem : eN q ∈ Metric.ball (eN p) d
        · have hq0 : W0 q = 0 := by
            have := hδ0 (lt_of_lt_of_le (Metric.mem_ball.mp hmem) (min_le_right _ _))
            rwa [eN.left_inv hqs] at this
          simp [hq0]
        · have hb0 : bm2 (eN q) = 0 := by
            by_contra hne
            have hm : eN q ∈ Metric.ball (eN p) (d / 2) := bm2.support_eq ▸ hne
            exact hmem (Metric.ball_subset_ball (by linarith only [hd]) hm)
          simp [hb0]
      · simp
    have hd4 : 0 ≤ d / 4 := by linarith only [hd]
    have hψp : ψ p = 0 := by
      simp [ψ, if_pos hp, bm2.one_of_mem_closedBall (Metric.mem_closedBall_self hd4)]
    rw [hWψ, hsmL ψ W0 Y0 hψ hW0 hY0 p, hψp, zero_smul]
  let a : Fin n → N → ℝ := fun i q =>
    if q ∈ eN.source then χ q * (tangentCoordChange (𝓡 n) q p q (D q)).ofLp i else 0
  have has : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (a i) := by
    intro i q
    by_cases hq : q ∈ eN.source
    · have htc := smoothAt_tangentCoordChange q p q (mem_chart_source (Euc n) q) hq
      have hsec := (smoothVF_at_iff D q).mp (hD q)
      let pr : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcoord : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun z => pr
            (tangentCoordChange (𝓡 n) q p z (tangentCoordChange (𝓡 n) z q z (D z)))) q :=
        pr.contDiff.contDiffAt.contMDiffAt.comp q (htc.clm_apply hsec)
      refine ((hχ q).mul hcoord).congr_of_eventuallyEq ?_
      filter_upwards [eN.open_source.mem_nhds hq,
        (chartAt (Euc n) q).open_source.mem_nhds (mem_chart_source (Euc n) q)] with z hzp hzq
      simp only [a, if_pos hzp]
      congr 1
      have hcomp := tangentCoordChange_comp (I := 𝓡 n) (w := z) (x := q) (y := p) (z := z)
        (v := D z) ⟨⟨mem_extChartAt_source z, by simpa using hzq⟩, by simpa using hzp⟩
      change _ = (tangentCoordChange (𝓡 n) q p z (tangentCoordChange (𝓡 n) z q z (D z))).ofLp i
      rw [hcomp]
    · have hqK : q ∉ eN.symm '' Metric.closedBall (eN p) (r / 2) := by
        rintro ⟨x, hx, rfl⟩; exact hq (eN.map_target (hcb hx))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with z hz
      dsimp only [a]; split_ifs with hzs
      · have hb0 : bm (eN z) = 0 := by
          by_contra hne
          exact hz ⟨eN z, Metric.ball_subset_closedBall (bm.support_eq ▸ hne), eN.left_inv hzs⟩
        simp [χ, if_pos hzs, hb0]
      · rfl
  let G : Fin n → VF n N := fun i q =>
    if q ∈ eN.source then
      χ q • tangentCoordChange (𝓡 n) p q q (EuclideanSpace.single i 1)
    else 0
  have hGs : ∀ i, IsSmoothVF (G i) := by
    intro i q
    rw [smoothVF_at_iff]
    by_cases hq : q ∈ eN.source
    · have htc := smoothAt_tangentCoordChange p q q hq (mem_chart_source (Euc n) q)
      refine ((hχ q).smul (htc.clm_apply (contMDiffAt_const (c := EuclideanSpace.single i (1 : ℝ))))).congr_of_eventuallyEq ?_
      filter_upwards [eN.open_source.mem_nhds hq,
        (chartAt (Euc n) q).open_source.mem_nhds (mem_chart_source (Euc n) q)] with z hzp hzq
      have hGz : G i z =
          χ z • tangentCoordChange (𝓡 n) p z z (EuclideanSpace.single i 1) := if_pos hzp
      have hsm : tangentCoordChange (𝓡 n) z q z (G i z) =
          χ z • tangentCoordChange (𝓡 n) z q z
            (tangentCoordChange (𝓡 n) p z z (EuclideanSpace.single i 1)) := by
        rw [hGz]; exact (tangentCoordChange (𝓡 n) z q z).map_smul _ _
      change tangentCoordChange (𝓡 n) z q z (G i z) = _
      rw [hsm]
      congr 1
      have hzp' : z ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact hzp
      have hzq' : z ∈ (extChartAt (𝓡 n) q).source := by rw [extChartAt_source]; exact hzq
      exact tangentCoordChange_comp (I := 𝓡 n) (w := p) (x := z) (y := q) (z := z)
        (v := EuclideanSpace.single i 1) ⟨⟨hzp', mem_extChartAt_source z⟩, hzq'⟩
    · have hqK : q ∉ eN.symm '' Metric.closedBall (eN p) (r / 2) := by
        rintro ⟨x, hx, rfl⟩; exact hq (eN.map_target (hcb hx))
      refine (contMDiffAt_const (c := (0 : Euc n))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with z hz
      have hGz : G i z = 0 := by
        by_cases hzs : z ∈ eN.source
        · have hif : G i z =
            χ z • tangentCoordChange (𝓡 n) p z z (EuclideanSpace.single i 1) := if_pos hzs
          have hb0 : bm (eN z) = 0 := by
            by_contra hne
            exact hz ⟨eN z, Metric.ball_subset_closedBall (bm.support_eq ▸ hne), eN.left_inv hzs⟩
          have hχ0 : χ z = 0 := (if_pos hzs).trans hb0
          rw [hif, hχ0, zero_smul]; rfl
        · exact if_neg hzs
      change tangentCoordChange (𝓡 n) z q z (G i z) = 0
      rw [hGz]; exact (tangentCoordChange (𝓡 n) z q z).map_zero
  let S : VF n N := fun q => ∑ i : Fin n, a i q • G i q
  have hSs : IsSmoothVF S := isSmoothVF_sum Finset.univ _ fun i _ =>
    isSmoothVF_smul (has i) (hGs i)
  have hDS : (fun q => D q - S q) =ᶠ[𝓝 p] (fun _ => 0) := by
    have hc : ContinuousAt eN p := (chart_smoothAt p hp).continuousAt
    have hr4 : 0 < r / 4 := by linarith only [hr]
    filter_upwards [eN.open_source.mem_nhds hp,
      hc.preimage_mem_nhds (Metric.ball_mem_nhds (eN p) hr4)] with z hzs hzb
    have hχz : χ z = 1 :=
      (if_pos hzs).trans (bm.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb))
    let u : Euc n := tangentCoordChange (𝓡 n) z p z (D z)
    have haz : ∀ i : Fin n, a i z = u.ofLp i := fun i =>
      (if_pos hzs).trans (by rw [hχz, one_mul])
    have hGz : ∀ i : Fin n, G i z =
        tangentCoordChange (𝓡 n) p z z (EuclideanSpace.single i (1 : ℝ)) := fun i =>
      (if_pos hzs).trans (by rw [hχz, one_smul])
    have hSz : S z = tangentCoordChange (𝓡 n) p z z
        (∑ i : Fin n, u.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
      have h1 : S z = ∑ i : Fin n, u.ofLp i •
          tangentCoordChange (𝓡 n) p z z (EuclideanSpace.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by rw [haz i, hGz i]; rfl
      rw [h1, _root_.map_sum (tangentCoordChange (𝓡 n) p z z)]
      exact Finset.sum_congr rfl fun i _ => ((tangentCoordChange (𝓡 n) p z z).map_smul _ _).symm
    have hsum_v : (∑ i : Fin n, u.ofLp i • EuclideanSpace.single i (1 : ℝ)) = u := by
      apply PiLp.ext; intro j; simp [Pi.single_apply]
    have hzs' : z ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact hzs
    have hinv : tangentCoordChange (𝓡 n) p z z u = D z :=
      (tangentCoordChange_comp (I := 𝓡 n) (w := z) (x := p) (y := z) (z := z)
        (v := D z) ⟨⟨mem_extChartAt_source z, hzs'⟩, mem_extChartAt_source z⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source z))
    change D z - S z = 0
    rw [hSz, hsum_v, hinv, sub_self]
  have hS0 : nabla S Y0 p = 0 := by
    have hsum_n : ∀ s : Finset (Fin n),
        nabla (fun q => ∑ i ∈ s, a i q • G i q) Y0 p =
          ∑ i ∈ s, a i p • nabla (G i) Y0 p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have := hsmL (fun _ => 0) (fun _ => 0) Y0 contMDiff_const isSmoothVF_zero hY0 p
        simpa using this
      | insert i s his ih =>
        have h1 := isSmoothVF_smul (has i) (hGs i)
        have h2 := isSmoothVF_sum s _ fun j _ => isSmoothVF_smul (has j) (hGs j)
        have hsp : (fun q => ∑ j ∈ insert i s, a j q • G j q) =
            fun q => a i q • G i q + ∑ j ∈ s, a j q • G j q :=
          funext fun _ => Finset.sum_insert his
        rw [hsp, haddL _ _ Y0 h1 h2 hY0 p, hsmL (a i) (G i) Y0 (has i) (hGs i) hY0 p,
          ih, Finset.sum_insert his]
    rw [hsum_n Finset.univ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hap : a i p = 0 := by
      have h0v : tangentCoordChange (𝓡 n) p p p (D p) = 0 := by
        rw [hDp]; exact (tangentCoordChange (𝓡 n) p p p).map_zero
      exact (if_pos hp).trans (by rw [h0v]; simp)
    rw [hap, zero_smul]
  have hsplit : D = fun q => (D q - S q) + S q := funext fun q => (sub_add_cancel _ _).symm
  rw [hsplit, haddL _ S Y0 (isSmoothVF_sub hD hSs) hSs hY0 p,
    hloc _ (isSmoothVF_sub hD hSs) hDS, hS0, add_zero]

lemma not_main : ¬ (∃ (nM k : ℕ) (_ : 0 < nM) (_ : 0 < k) (N M : Type)
    (_ : TopologicalSpace N) (_ : ChartedSpace (Euc (nM + k)) N)
    (_ : IsManifold (𝓡 (nM + k)) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (_ : CompactSpace N) (_ : ConnectedSpace N)
    (_ : TopologicalSpace M) (_ : ChartedSpace (Euc nM) M)
    (_ : IsManifold (𝓡 nM) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : CompactSpace M) (_ : ConnectedSpace M)
    (gN : RiemannianMetric (nM + k) N) (gM : RiemannianMetric nM M)
    (nablaN : Connection (nM + k) N) (nablaM : Connection nM M) (π : N → M),
    IsLeviCivita gN nablaN ∧ IsLeviCivita gM nablaM ∧ HasPositiveRicci gM nablaM ∧
    IsRiemannianSubmersion gN gM π ∧ HasTotallyGeodesicFibers nM nablaN π ∧
    HasNegativeFiberRicci nM k gN nablaN π ∧ IsEverywhereBracketGenerating nM gN π) := by
  rintro ⟨nM, k, _, hk, N, M, tN, cN, mN, h2N, _, cpN, cnN, tM, cM, mM, h2M, _, _, _,
    gN, _, nablaN, _, π, hlcN, _, _, hsub, htg, hricF, hbg⟩
  rcases hsub with ⟨hπ, _, hsurj, _⟩
  have hbasic_inv : ∀ (ξ η : VF nM M) (X Y : VF (nM + k) N),
      IsSmoothVF ξ → IsSmoothVF η →
      IsHorizontalVF nM gN π X → IsHorizontalVF nM gN π Y →
      (∀ q, mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (X q) = ξ (π q)) →
      (∀ q, mfderiv (𝓡 (nM + k)) (𝓡 nM) π q (Y q) = η (π q)) →
      ∀ q, vertProj nM k gN hsurj (lieBracket X Y) q = 0 := by
    intro ξ η X Y hξ hη hX hY hXr hYr
    let Z : VF (nM + k) N := lieBracket X Y
    have hZs : IsSmoothVF Z := isSmoothVF_lie hX.1 hY.1
    let V : VF (nM + k) N := vertProj nM k gN hsurj Z
    let H : VF (nM + k) N := horizProj nM k gN hsurj Z
    have hVs : IsSmoothVF V := isSmoothVF_vertProj gN hπ hsurj hZs
    have hV : IsVerticalVF nM π V := ⟨hVs, fun q => (vertProj_spec gN hsurj Z q).1⟩
    have hH : IsHorizontalVF nM gN π H :=
      ⟨isSmoothVF_sub hZs hVs, fun q => (vertProj_spec gN hsurj Z q).2⟩
    have hkill : ∀ U W, IsVerticalVF nM π U → IsVerticalVF nM π W →
        ∀ q, gN.inner q (nablaN U V q) (W q) + gN.inner q (U q) (nablaN W V q) = 0 := by
      intro U W hU hW q
      have hZ0 := lieMetric_lieBracket_zero hlcN htg hπ hX hY hξ hη hXr hYr hU hW q
      have hH0 := horiz_vertKilling hlcN htg hH hU hW q
      rw [lieMetric_eq_nabla hlcN hZs hU.1 hW.1 q] at hZ0
      rw [lieMetric_eq_nabla hlcN hH.1 hU.1 hW.1 q] at hH0
      have hadd := hlcN.2.2.2.1
      have hZH : Z = fun z => H z + V z := funext fun z => (sub_add_cancel (Z z) (V z)).symm
      rw [hZH, hadd U H V hU.1 hH.1 hV.1 q, hadd W H V hW.1 hH.1 hV.1 q] at hZ0
      simp only [map_add, LinearMap.add_apply] at hZ0
      linarith only [hZ0, hH0]
    let f : N → ℝ := fun q => (2⁻¹ : ℝ) * gN.inner q (V q) (V q)
    have hf : ContMDiff (𝓡 (nM + k)) 𝓘(ℝ, ℝ) ∞ f :=
      contMDiff_const.mul (gN.smooth V V hV.1 hV.1)
    obtain ⟨p, _, hpmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
    have hmax : ∀ q : N, f q ≤ f p := fun q => hpmax (Set.mem_univ q)
    obtain ⟨hd1, hd2⟩ := localMax_dirDeriv_zero_and_second_nonpos hf hmax
    have hVp : V p = 0 := by
      by_contra hne
      let Vp : Submodule ℝ (TangentSpace (𝓡 (nM + k)) p) :=
        LinearMap.ker (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p).toLinearMap
      have hdim : Module.finrank ℝ Vp = k := (vert_horiz_decomp gN hsurj p).1
      have : FiniteDimensional ℝ (TangentSpace (𝓡 (nM + k)) p) :=
        inferInstanceAs (FiniteDimensional ℝ (Euc (nM + k)))
      let bV : Module.Basis (Fin k) ℝ Vp := (Module.finBasis ℝ Vp).reindex (finCongr hdim)
      obtain ⟨e, heV, heon⟩ := gram_schmidt_onb (gN.inner p) (gN.symm p) (gN.pos p) Vp bV
      have hext : ∀ i : Fin k, ∃ E : VF (nM + k) N, IsVerticalVF nM π E ∧ E p = e i := by
        intro i
        obtain ⟨E0, hE0s, hE0p⟩ := exists_smooth_vf_eq p (e i)
        refine ⟨vertProj nM k gN hsurj E0,
          ⟨isSmoothVF_vertProj gN hπ hsurj hE0s, fun q => (vertProj_spec gN hsurj E0 q).1⟩, ?_⟩
        refine vertProj_eq_of_vert gN hsurj (e i) (heV i) ?_
        rw [hE0p, sub_self]
        intro u _; simp
      choose E hEv hEp using hext
      have hric_neg : ∑ i : Fin k, gN.inner p (riemannCurv nablaN (E i) V V p) (E i p) < 0 :=
        hricF p (V p) (hV.2 p) hne E V hEv hV (fun i j => by dsimp only; rw [hEp i, hEp j]; exact heon i j) rfl
      have hterm : ∀ i : Fin k,
          0 ≤ gN.inner p (riemannCurv nablaN (E i) V V p) (E i p) := by
        intro i
        have hb := bochner_pointwise hlcN htg hV hkill (hEv i) p
        change dirDeriv (E i) (dirDeriv (E i) f) p - dirDeriv (nablaN (E i) (E i)) f p = _ at hb
        rw [hd1 (nablaN (E i) (E i)), sub_zero] at hb
        have hle : dirDeriv (E i) (dirDeriv (E i) f) p ≤ 0 := hd2 (E i) (hEv i).1
        have hnn : 0 ≤ gN.inner p (nablaN (E i) V p) (nablaN (E i) V p) := by
          by_cases hz : nablaN (E i) V p = 0
          · simp [hz]
          · exact le_of_lt (gN.pos p _ hz)
        linarith only [hb, hle, hnn]
      have hsum_nn : 0 ≤ ∑ i : Fin k, gN.inner p (riemannCurv nablaN (E i) V V p) (E i p) :=
        Finset.sum_nonneg fun i _ => hterm i
      linarith only [hric_neg, hsum_nn]
    intro q
    by_contra hqne
    have hfq : 0 < f q := mul_pos (by norm_num) (gN.pos q (V q) hqne)
    have hfp : f p = 0 := by simp [f, hVp]
    linarith only [hmax q, hfq, hfp]
  have htensor : ∀ (X1 X2 Y : VF (nM + k) N) (p : N),
      IsHorizontalVF nM gN π X1 → IsHorizontalVF nM gN π X2 → IsHorizontalVF nM gN π Y →
      X1 p = X2 p →
      IsHorizontal nM gN π p (lieBracket X1 Y p) →
      IsHorizontal nM gN π p (lieBracket X2 Y p) := by
    intro X1 X2 Y p hX1 hX2 hY heq h1 u hu
    have haddL := hlcN.2.1
    have haddR := hlcN.2.2.2.1
    have hmet := hlcN.2.2.2.2.2.1
    have htors := hlcN.2.2.2.2.2.2
    let D : VF (nM + k) N := fun q => X2 q - X1 q
    have hDs : IsSmoothVF D := isSmoothVF_sub hX2.1 hX1.1
    have hDp : D p = 0 := sub_eq_zero.mpr heq.symm
    have hDH : IsHorizontalVF nM gN π D :=
      ⟨hDs, fun q w hw => by simp [D, hX2.2 q w hw, hX1.2 q w hw]⟩
    obtain ⟨U0, hU0s, hU0p⟩ := exists_smooth_vf_eq p u
    let Uv : VF (nM + k) N := vertProj nM k gN hsurj U0
    have hUv : IsVerticalVF nM π Uv :=
      ⟨isSmoothVF_vertProj gN hπ hsurj hU0s, fun q => (vertProj_spec gN hsurj U0 q).1⟩
    have hUvp : Uv p = u := vertProj_eq_of_vert gN hsurj u hu
      (by rw [hU0p, sub_self]; intro w _; simp)
    have hYD_orth : gN.inner p (nablaN Y D p) u = 0 := by
      have h0 : (fun q => gN.inner q (D q) (Uv q)) = fun _ => 0 :=
        funext fun q => hDH.2 q (Uv q) (hUv.2 q)
      have hm := hmet Y D Uv hY.1 hDs hUv.1 p
      rw [h0, show dirDeriv Y (fun _ : N => (0 : ℝ)) p = 0 by unfold dirDeriv; rw [mfderiv_const]; rfl,
        hDp, map_zero, LinearMap.zero_apply, add_zero, hUvp] at hm
      exact hm.symm
    have hbrD : gN.inner p (lieBracket D Y p) u = 0 := by
      rw [← htors D Y hDs hY.1 p, nabla_zero_of_eq_zero hlcN hDs hY.1 hDp,
        zero_sub, map_neg, LinearMap.neg_apply, hYD_orth, neg_zero]
    have hbr_add : lieBracket X2 Y p = lieBracket D Y p + lieBracket X1 Y p := by
      have hX2eq : X2 = fun q => D q + X1 q := funext fun q => (sub_add_cancel _ _).symm
      rw [← htors X2 Y hX2.1 hY.1 p, ← htors D Y hDs hY.1 p, ← htors X1 Y hX1.1 hY.1 p,
        hX2eq, haddL D X1 Y hDs hX1.1 hY.1 p, haddR Y D X1 hY.1 hDs hX1.1 p, add_sub_add_comm]
    rw [hbr_add, map_add, LinearMap.add_apply, hbrD, h1 u hu, zero_add]
  have hinvol : ∀ X Y : VF (nM + k) N,
      IsHorizontalVF nM gN π X → IsHorizontalVF nM gN π Y →
      IsHorizontalVF nM gN π (lieBracket X Y) := by
    intro X Y hX hY
    refine ⟨isSmoothVF_lie hX.1 hY.1, fun p => ?_⟩
    obtain ⟨ξ, hξs, hξp⟩ := exists_smooth_vf_eq (π p) (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p (X p))
    obtain ⟨η, hηs, hηp⟩ := exists_smooth_vf_eq (π p) (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p (Y p))
    obtain ⟨Xb, hXb, hXbr⟩ := exists_basic_horiz_lift gN hπ hsurj hξs
    obtain ⟨Yb, hYb, hYbr⟩ := exists_basic_horiz_lift gN hπ hsurj hηs
    have hXbp : Xb p = X p := by
      have hdv : IsVertical nM π p (Xb p - X p) := by simp [IsVertical, hXbr p, hξp]
      by_contra hne
      have h0 : gN.inner p (Xb p - X p) (Xb p - X p) = 0 := by
        rw [(gN.inner p).map_sub, LinearMap.sub_apply, hXb.2 p _ hdv, hX.2 p _ hdv, sub_self]
      exact (ne_of_gt (gN.pos p _ (sub_ne_zero.mpr hne))) h0
    have hYbp : Yb p = Y p := by
      have hdv : IsVertical nM π p (Yb p - Y p) := by simp [IsVertical, hYbr p, hηp]
      by_contra hne
      have h0 : gN.inner p (Yb p - Y p) (Yb p - Y p) = 0 := by
        rw [(gN.inner p).map_sub, LinearMap.sub_apply, hYb.2 p _ hdv, hY.2 p _ hdv, sub_self]
      exact (ne_of_gt (gN.pos p _ (sub_ne_zero.mpr hne))) h0
    have hbb : IsHorizontal nM gN π p (lieBracket Xb Yb p) := by
      have hv0 := hbasic_inv ξ η Xb Yb hξs hηs hXb hYb hXbr hYbr p
      simpa [horizProj, hv0] using (vertProj_spec gN hsurj (lieBracket Xb Yb) p).2
    have hXYb : IsHorizontal nM gN π p (lieBracket X Yb p) :=
      htensor Xb X Yb p hXb hX hYb hXbp hbb
    have hskew : ∀ A B : VF (nM + k) N, IsSmoothVF A → IsSmoothVF B →
        lieBracket A B p = -lieBracket B A p := fun A B hA hB => by
      rw [← hlcN.2.2.2.2.2.2 A B hA hB p, ← hlcN.2.2.2.2.2.2 B A hB hA p, neg_sub]
    have hYbX : IsHorizontal nM gN π p (lieBracket Yb X p) := fun u hu => by
      rw [hskew Yb X hYb.1 hX.1, map_neg, LinearMap.neg_apply, hXYb u hu, neg_zero]
    have hYX : IsHorizontal nM gN π p (lieBracket Y X p) :=
      htensor Yb Y X p hYb hY hX hYbp hYbX
    intro u hu
    rw [hskew X Y hX.1 hY.1, map_neg, LinearMap.neg_apply, hYX u hu, neg_zero]
  have hcl : ∀ X, InBracketClosure nM gN π X → IsHorizontalVF nM gN π X := by
    intro X hX
    induction hX with
    | horiz h => exact h
    | add _ _ ih1 ih2 =>
      exact ⟨isSmoothVF_add ih1.1 ih2.1, fun p u hu => by
        rw [map_add, LinearMap.add_apply, ih1.2 p u hu, ih2.2 p u hu, add_zero]⟩
    | smul f hf _ ih =>
      exact ⟨isSmoothVF_smul hf ih.1, fun p u hu => by
        rw [map_smul, LinearMap.smul_apply, ih.2 p u hu, smul_zero]⟩
    | lie _ _ ih1 ih2 => exact hinvol _ _ ih1 ih2
  obtain ⟨p0⟩ := cnN.toNonempty
  let Vp0 : Submodule ℝ (TangentSpace (𝓡 (nM + k)) p0) :=
    LinearMap.ker (mfderiv (𝓡 (nM + k)) (𝓡 nM) π p0).toLinearMap
  have hdim0 : Module.finrank ℝ Vp0 = k := (vert_horiz_decomp gN hsurj p0).1
  have : FiniteDimensional ℝ (TangentSpace (𝓡 (nM + k)) p0) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (nM + k)))
  let b0 : Module.Basis (Fin k) ℝ Vp0 := (Module.finBasis ℝ Vp0).reindex (finCongr hdim0)
  let v0 : TangentSpace (𝓡 (nM + k)) p0 := (b0 ⟨0, hk⟩).1
  have hv0_ne : v0 ≠ 0 := fun h => b0.ne_zero ⟨0, hk⟩ (Subtype.ext h)
  have hv0_vert : IsVertical nM π p0 v0 := (b0 ⟨0, hk⟩).2
  obtain ⟨X, hXcl, hXp0⟩ := hbg p0 v0
  have h0 : gN.inner p0 v0 v0 = 0 := by
    have hh := (hcl X hXcl).2 p0 v0 hv0_vert
    rwa [hXp0] at hh
  exact (ne_of_gt (gN.pos p0 v0 hv0_ne)) h0

end Mo287828Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287828.main) :=
  Mo287828Disproof.not_main
