import OMAReductions.R_mo_259966_R1

section DbarSec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory
namespace MO259966.DbarCalc
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
lemma dbar_congr_nhds {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]
lemma dbar_const (c z : ℂ) : dbar (fun _ => c) z = 0 := by
  simp [dbar]
lemma dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply]
  ring
lemma dbar_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply]
  ring
lemma dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => c * f w) z = c * dbar f z := by
  have h1 : fderiv ℝ (fun w => c * f w) z =
      (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).comp (fderiv ℝ f z) := by
    have hsm : (fun w => c * f w) = fun w => (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1) (f w) := by
      ext w; simp
    rw [hsm]
    exact ((ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [dbar, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    mul_one]
  ring
lemma dbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z := by
  have h : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [dbar, h, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  have hr : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ f z 1 = fderiv ℂ f z 1 := by rw [hr]; rfl
  have h2 : fderiv ℝ f z Complex.I = fderiv ℂ f z Complex.I := by rw [hr]; rfl
  have hI : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    have := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at this
    exact this
  simp only [dbar, h1, h2, hI]
  ring_nf
  simp [Complex.I_sq]
lemma differentiableAt_complex_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbar f z = 0 := by
  constructor
  · intro hf
    exact ⟨hf.restrictScalars ℝ, dbar_eq_zero_of_differentiableAt hf⟩
  · rintro ⟨hfr, hd⟩
    set a : ℂ := fderiv ℝ f z 1
    have hI : fderiv ℝ f z Complex.I = Complex.I * a := by
      have h0 : a + Complex.I * fderiv ℝ f z Complex.I = 0 := by
        have := hd
        simp only [dbar] at this
        have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp this).resolve_left h2
      have := congrArg (fun u => (-Complex.I) * u) h0
      simp only [mul_zero, mul_add, ← mul_assoc] at this
      have hII : -Complex.I * Complex.I = 1 := by simp
      rw [hII, one_mul] at this
      linear_combination this
    let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a
    have hEq : fderiv ℝ f z = L.restrictScalars ℝ := by
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hw]
      change fderiv ℝ f z (w.re • (1 : ℂ) + w.im • Complex.I) = L w
      simp only [map_add, map_smul, L, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, hI, a]
      conv_rhs => rw [hw]
      simp only [Complex.real_smul]
      ring
    have hfd : HasFDerivAt f L z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have h0 := hfr.hasFDerivAt
      rw [hEq, hasFDerivAt_iff_isLittleO_nhds_zero] at h0
      exact h0
    exact hfd.differentiableAt
lemma dbar_comp_holomorphic {f φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    dbar (f ∘ φ) z = star (deriv φ z) * dbar f (φ z) := by
  have hφr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have hcomp : fderiv ℝ (f ∘ φ) z = (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) :=
    (hf.hasFDerivAt.comp z (hφ.restrictScalars ℝ).hasFDerivAt).fderiv
  set a : ℂ := deriv φ z
  have h1 : fderiv ℝ φ z 1 = a := by
    rw [hφr]
    change fderiv ℂ φ z 1 = a
    rw [hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a]
  have h2 : fderiv ℝ φ z Complex.I = Complex.I * a := by
    rw [hφr]
    change fderiv ℂ φ z Complex.I = Complex.I * a
    have hm := (fderiv ℂ φ z).map_smul Complex.I (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at hm
    rw [hm, hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a]
  have ha1 : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  have ha2 : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hf1 : fderiv ℝ (f ∘ φ) z 1 = (a.re : ℂ) * fderiv ℝ f (φ z) 1 +
      (a.im : ℂ) * fderiv ℝ f (φ z) Complex.I := by
    rw [hcomp, ContinuousLinearMap.comp_apply, h1, ha1, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hf2 : fderiv ℝ (f ∘ φ) z Complex.I = (-a.im : ℂ) * fderiv ℝ f (φ z) 1 +
      (a.re : ℂ) * fderiv ℝ f (φ z) Complex.I := by
    rw [hcomp, ContinuousLinearMap.comp_apply, h2, ha2, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hstar : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [dbar, hf1, hf2, hstar]
  ring_nf
  simp [Complex.I_sq]
  ring
lemma abs_det_fderiv_real_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    |(fderiv ℝ φ z).det| = ‖deriv φ z‖ ^ 2 := by
  set a : ℂ := deriv φ z
  have hφr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have happly : ∀ w : ℂ, fderiv ℝ φ z w = a * w := by
    intro w
    rw [hφr]
    change fderiv ℂ φ z w = a * w
    rw [hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a, mul_comm]
  have hdet : (fderiv ℝ φ z).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
    have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (fderiv ℝ φ z).toLinearMap = Matrix.of ![![a.re, -a.im], ![a.im, a.re]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, Complex.basisOneI, happly]
    rw [hmat, Matrix.det_fin_two_of]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hdet, abs_of_nonneg (sq_nonneg _)]
end MO259966.DbarCalc
end
end DbarSec
section RASec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc
namespace MO259966.RiemannAtlas
section Topology
lemma locallyCompactSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyCompactSpace X :=
  ChartedSpace.locallyCompactSpace ℂ X
lemma locallyConnectedSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyConnectedSpace X :=
  ChartedSpace.locallyConnectedSpace ℂ X
lemma locallyPathConnectedSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyPathConnectedSpace X :=
  ChartedSpace.locallyPathConnectedSpace ℂ X
lemma sigmaCompactSpace_surface {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] : SigmaCompactSpace X := by
  have : LocallyCompactSpace X := locallyCompactSpace_surface
  infer_instance
lemma regularSpace_surface {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] :
    RegularSpace X := by
  have : LocallyCompactSpace X := locallyCompactSpace_surface
  infer_instance
lemma no_compact_open_nonempty {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (hnc : ¬ IsCompact (Set.univ : Set X))
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hUne : U.Nonempty) : False := by
  have hclopen : IsClopen U := ⟨hUc.isClosed, hUo⟩
  have huniv : U = Set.univ := hclopen.eq_univ hUne
  rw [huniv] at hUc
  exact hnc hUc
lemma closure_connectedComponentIn_inter {X : Type} [TopologicalSpace X] {F : Set X} {x : X}
    (hx : x ∈ F) :
    closure (connectedComponentIn F x) ∩ F = connectedComponentIn F x := by
  apply Set.Subset.antisymm
  · have hpre : IsPreconnected (closure (connectedComponentIn F x) ∩ F) :=
      isPreconnected_connectedComponentIn.subset_closure
        (Set.subset_inter subset_closure (connectedComponentIn_subset F x)) Set.inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩
      Set.inter_subset_right
  · exact Set.subset_inter subset_closure (connectedComponentIn_subset F x)
lemma exists_mem_diff_closure_of_connectedComponent {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] (hnc : ¬ IsCompact (Set.univ : Set X))
    {W W' : Set X} (hW'o : IsOpen W') (hsub : closure W ⊆ W') (hWc : IsCompact (closure W))
    {x : X} (hx : x ∈ W') :
    ∃ y ∈ connectedComponentIn W' x, y ∉ closure W := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  by_contra hall
  push Not at hall
  let C : Set X := connectedComponentIn W' x
  have hCo : IsOpen C := hW'o.connectedComponentIn
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hCsub : C ⊆ closure W := fun y hy => hall y hy
  have hcl_sub : closure C ⊆ closure W := closure_minimal hCsub isClosed_closure
  have hCclosed : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    have hinter := closure_connectedComponentIn_inter hx
    have heq : closure C ∩ W' = closure C := Set.inter_eq_left.mpr (hcl_sub.trans hsub)
    rw [← heq]
    exact hinter.subset
  exact no_compact_open_nonempty hnc hCo (hWc.of_isClosed_subset hCclosed hCsub) hCne
def rungeHull {X : Type} [TopologicalSpace X] (K : Set X) : Set X :=
  K ∪ {x ∈ Kᶜ | IsCompact (closure (connectedComponentIn Kᶜ x))}
lemma subset_rungeHull {X : Type} [TopologicalSpace X] (K : Set X) : K ⊆ rungeHull K :=
  Set.subset_union_left
lemma mem_compl_rungeHull_iff {X : Type} [TopologicalSpace X] (K : Set X) (x : X) :
    x ∈ (rungeHull K)ᶜ ↔ x ∈ Kᶜ ∧ ¬ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  simp only [rungeHull, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
  tauto
lemma isClosed_rungeHull {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : Set X} (hK : IsClosed K) : IsClosed (rungeHull K) := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_compl_rungeHull_iff] at hx
  refine ⟨connectedComponentIn Kᶜ x, ?_, hK.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx.1⟩
  intro y hy
  rw [mem_compl_rungeHull_iff]
  have heq : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy
  exact ⟨connectedComponentIn_subset Kᶜ x hy, heq ▸ hx.2⟩
lemma isCompact_rungeHull {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    IsCompact (rungeHull K) := by
  have hlc_c : LocallyCompactSpace X := locallyCompactSpace_surface
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  have hreg : RegularSpace X := regularSpace_surface
  obtain ⟨U, hUo, hKU, _, hUc⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ (Set.subset_univ K)
  have hfr_eq : frontier U = closure U \ U := by rw [frontier, hUo.interior_eq]
  have hcomp_dich : ∀ x ∈ Kᶜ, connectedComponentIn Kᶜ x ⊆ U ∨
      ∃ y ∈ frontier U, y ∈ connectedComponentIn Kᶜ x := by
    intro x hx
    let C : Set X := connectedComponentIn Kᶜ x
    by_cases hsub : C ⊆ U
    · exact Or.inl hsub
    · right
      by_contra hno
      push Not at hno
      have hdisj : C ⊆ U ∪ (closure U)ᶜ := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · right
          intro hcl
          exact hno z (hfr_eq ▸ ⟨hcl, hzU⟩) hz
      have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
      have hne_out : (C ∩ (closure U)ᶜ).Nonempty := by
        obtain ⟨z, hzC, hznotU⟩ := Set.not_subset.mp hsub
        refine ⟨z, hzC, ?_⟩
        intro hcl; exact hno z (hfr_eq ▸ ⟨hcl, hznotU⟩) hzC
      have hC_sub_out : C ⊆ (closure U)ᶜ := by
        intro z hz
        by_contra hcl
        have hzU : z ∈ U := by
          rcases hdisj hz with h1 | h2
          · exact h1
          · exact False.elim (hcl h2)
        have hsep := hpre U (closure U)ᶜ hUo isClosed_closure.isOpen_compl hdisj ⟨z, hz, hzU⟩ hne_out
        obtain ⟨w, _, hwU, hwnot⟩ := hsep
        exact hwnot (subset_closure hwU)
      have hcl_C : closure C ⊆ Kᶜ := by
        have h1 : C ⊆ Uᶜ := hC_sub_out.trans (Set.compl_subset_compl.mpr subset_closure)
        exact (closure_minimal h1 hUo.isClosed_compl).trans (Set.compl_subset_compl.mpr hKU)
      have hCclosed : IsClosed C := by
        rw [← closure_subset_iff_isClosed]
        have hinter := closure_connectedComponentIn_inter hx
        have heq : closure C ∩ Kᶜ = closure C := Set.inter_eq_left.mpr hcl_C
        rw [← heq]; exact hinter.subset
      have hCo : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
      have hclopen : IsClopen C := ⟨hCclosed, hCo⟩
      have huniv : C = Set.univ := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
      obtain ⟨k, hk⟩ := hKne
      have hk_in : k ∈ C := by rw [huniv]; trivial
      exact connectedComponentIn_subset Kᶜ x hk_in hk
  have hfr_sub : frontier U ⊆ Kᶜ := fun y hy hk => (hfr_eq ▸ hy).2 (hKU hk)
  have hfr_comp : IsCompact (frontier U) := by
    rw [hfr_eq]
    exact hUc.of_isClosed_subset (isClosed_closure.inter hUo.isClosed_compl) Set.inter_subset_left
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hfr_comp.elim_finite_subcover_image
    (c := fun y => connectedComponentIn Kᶜ y)
    (fun y _ => hK.isClosed.isOpen_compl.connectedComponentIn)
    (fun y hy => Set.mem_biUnion hy (mem_connectedComponentIn (hfr_sub hy)))
  let F_comp : Set X := {y ∈ F | IsCompact (closure (connectedComponentIn Kᶜ y))}
  have hF_comp_fin : F_comp.Finite := hF_fin.subset (fun _ hy => hy.1)
  let Big : Set X := closure U ∪ ⋃ y ∈ F_comp, closure (connectedComponentIn Kᶜ y)
  have hBig_comp : IsCompact Big :=
    hUc.union (hF_comp_fin.isCompact_biUnion fun _ hy => hy.2)
  have hsub_Big : rungeHull K ⊆ Big := by
    intro x hx
    rcases hx with hxK | ⟨hxKc, hxcomp⟩
    · exact Or.inl (subset_closure (hKU hxK))
    · rcases hcomp_dich x hxKc with hsubU | ⟨y, hyfr, hyC⟩
      · exact Or.inl (subset_closure (hsubU (mem_connectedComponentIn hxKc)))
      · obtain ⟨y₀, hy₀F, hy_in⟩ := Set.mem_iUnion₂.mp (hF_cov hyfr)
        have heq1 : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := connectedComponentIn_eq hyC
        have heq2 : connectedComponentIn Kᶜ y₀ = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy_in
        have heq : connectedComponentIn Kᶜ y₀ = connectedComponentIn Kᶜ x := heq2.trans heq1.symm
        have hy₀_comp : y₀ ∈ F_comp := ⟨hy₀F, heq.symm ▸ hxcomp⟩
        refine Or.inr (Set.mem_biUnion hy₀_comp ?_)
        rw [heq]
        exact subset_closure (mem_connectedComponentIn hxKc)
  exact hBig_comp.of_isClosed_subset (isClosed_rungeHull hK.isClosed) hsub_Big
lemma connectedComponentIn_compl_rungeHull {X : Type} [TopologicalSpace X] {K : Set X} {x : X}
    (hx : x ∈ (rungeHull K)ᶜ) :
    connectedComponentIn (rungeHull K)ᶜ x = connectedComponentIn Kᶜ x ∧
    ¬ IsCompact (closure (connectedComponentIn (rungeHull K)ᶜ x)) := by
  have hx' := (mem_compl_rungeHull_iff K x).mp hx
  have hsub : connectedComponentIn Kᶜ x ⊆ (rungeHull K)ᶜ := by
    intro y hy
    rw [mem_compl_rungeHull_iff]
    exact ⟨connectedComponentIn_subset Kᶜ x hy, connectedComponentIn_eq hy ▸ hx'.2⟩
  have heq : connectedComponentIn (rungeHull K)ᶜ x = connectedComponentIn Kᶜ x := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_mono x (Set.compl_subset_compl.mpr (subset_rungeHull K))
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx'.1) hsub
  exact ⟨heq, heq ▸ hx'.2⟩
lemma rungeHull_component_meets_outside {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {K W W' : Set X} (hK : IsCompact K)
    (hW'o : IsOpen W') (hWW' : closure W ⊆ W')
    (hWc : IsCompact (closure W)) {x : X} (hx : x ∈ W' \ rungeHull K) :
    ∃ y ∈ connectedComponentIn (W' \ rungeHull K) x, y ∉ closure W := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  by_contra hall
  push Not at hall
  let H : Set X := rungeHull K
  let C : Set X := connectedComponentIn (W' \ H) x
  have hH_closed : IsClosed H := isClosed_rungeHull hK.isClosed
  have hCo : IsOpen C := (hW'o.sdiff hH_closed).connectedComponentIn
  have hCsub : C ⊆ closure W := fun y hy => hall y hy
  have hcl_C : closure C ⊆ closure W := closure_minimal hCsub isClosed_closure
  have hC_eq_H : C = connectedComponentIn Hᶜ x := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_mono x (Set.sdiff_subset_compl W' H)
    · have hcl_inter : closure C ∩ Hᶜ = C := by
        have h1 : closure C ∩ (W' \ H) = C := closure_connectedComponentIn_inter hx
        have h2 : closure C ∩ Hᶜ = closure C ∩ (W' \ H) := by
          ext z; constructor
          · rintro ⟨hzcl, hzH⟩; exact ⟨hzcl, hWW' (hcl_C hzcl), hzH⟩
          · rintro ⟨hzcl, _, hzH⟩; exact ⟨hzcl, hzH⟩
        rw [h2, h1]
      have hpre : IsPreconnected (connectedComponentIn Hᶜ x) := isPreconnected_connectedComponentIn
      intro z hz
      by_contra hzC
      have hdisj : connectedComponentIn Hᶜ x ⊆ C ∪ (closure C)ᶜ := by
        intro w hw
        by_cases hwC : w ∈ C
        · exact Or.inl hwC
        · right; intro hwcl
          exact hwC (hcl_inter ▸ ⟨hwcl, connectedComponentIn_subset Hᶜ x hw⟩)
      have hsep := hpre C (closure C)ᶜ hCo isClosed_closure.isOpen_compl hdisj
        ⟨x, mem_connectedComponentIn hx.2, mem_connectedComponentIn hx⟩
        ⟨z, hz, fun hzcl => hzC (hcl_inter ▸ ⟨hzcl, connectedComponentIn_subset Hᶜ x hz⟩)⟩
      obtain ⟨w, _, hwC, hwnot⟩ := hsep
      exact hwnot (subset_closure hwC)
  have hcomp_cl : IsCompact (closure (connectedComponentIn Hᶜ x)) := by
    rw [← hC_eq_H]
    exact hWc.of_isClosed_subset isClosed_closure hcl_C
  exact (connectedComponentIn_compl_rungeHull hx.2).2 hcomp_cl
structure RungeExhaustion (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] where
  K : ℕ → Set X
  compact : ∀ n, IsCompact (K n)
  nonempty : ∀ n, (K n).Nonempty
  runge : ∀ n, rungeHull (K n) = K n
  subset_interior_succ : ∀ n, K n ⊆ interior (K (n + 1))
  iUnion_eq : ⋃ n, K n = Set.univ
lemma rungeHull_idempotent {X : Type} [TopologicalSpace X] (K : Set X) :
    rungeHull (rungeHull K) = rungeHull K := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    rcases hx with hx1 | ⟨hx1, hx2⟩
    · exact hnot hx1
    · exact (connectedComponentIn_compl_rungeHull hx1).2 hx2
  · exact subset_rungeHull _
lemma exists_rungeExhaustion {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] : Nonempty (RungeExhaustion X) := by
  have hlc : LocallyCompactSpace X := locallyCompactSpace_surface
  have hsc : SigmaCompactSpace X := sigmaCompactSpace_surface
  let ce : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hstep : ∀ S : Set X, IsCompact S → ∃ m : ℕ, S ⊆ interior (ce m) := by
    intro S hS
    have hcov : S ⊆ ⋃ m : ℕ, interior (ce m) := by
      intro x _
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨m + 1, ce.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun m => interior (ce m))
      (fun _ => isOpen_interior) hcov
    let M : ℕ := F.sup id
    refine ⟨M, fun x hx => ?_⟩
    obtain ⟨m, hmF, hxm⟩ := Set.mem_iUnion₂.mp (hF hx)
    have hle : m ≤ M := Finset.le_sup (f := id) hmF
    exact interior_mono (ce.subset hle) hxm
  let stepFn : ℕ → ℕ := fun k =>
    max (k + 1) (Classical.choose (hstep (rungeHull (ce k ∪ {x₀}))
      (isCompact_rungeHull ((ce.isCompact k).union isCompact_singleton) ⟨x₀, Or.inr rfl⟩)))
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ k => stepFn k)
  let K : ℕ → Set X := fun n => rungeHull (ce (idx n) ∪ {x₀})
  have hbase_comp : ∀ n, IsCompact (ce (idx n) ∪ {x₀}) := fun n =>
    (ce.isCompact (idx n)).union isCompact_singleton
  have hbase_ne : ∀ n, (ce (idx n) ∪ {x₀}).Nonempty := fun _ => ⟨x₀, Or.inr rfl⟩
  have hidx_ge : ∀ n, n ≤ idx n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change n + 1 ≤ max (idx n + 1) _
      exact le_trans (Nat.succ_le_succ ih) (le_max_left _ _)
  refine ⟨{
    K := K
    compact := fun n => isCompact_rungeHull (hbase_comp n) (hbase_ne n)
    nonempty := fun n => (hbase_ne n).mono (subset_rungeHull _)
    runge := fun n => rungeHull_idempotent _
    subset_interior_succ := fun n => by
      have h1 : K n ⊆ interior (ce (Classical.choose (hstep (K n)
          (isCompact_rungeHull (hbase_comp n) (hbase_ne n))))) :=
        Classical.choose_spec (hstep (K n) (isCompact_rungeHull (hbase_comp n) (hbase_ne n)))
      have hle : Classical.choose (hstep (K n)
          (isCompact_rungeHull (hbase_comp n) (hbase_ne n))) ≤ idx (n + 1) :=
        le_max_right _ _
      exact h1.trans (interior_mono ((ce.subset hle).trans
        (Set.subset_union_left.trans (subset_rungeHull _))))
    iUnion_eq := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Set.mem_univ x)
      exact ⟨m, subset_rungeHull _ (Or.inl (ce.subset (hidx_ge m) hm))⟩
  }⟩
end Topology
structure DiscChart (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  base : OpenPartialHomeomorph X ℂ
  hbase : base ∈ atlas ℂ X
  center : ℂ
  radius : ℝ
  hradius : 0 < radius
  hball : Metric.closedBall center radius ⊆ base.target
namespace DiscChart
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
def source (c : DiscChart X) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.ball c.center c.radius
def subSource (c : DiscChart X) (ρ : ℝ) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.ball c.center (ρ * c.radius)
def closedSubSource (c : DiscChart X) (ρ : ℝ) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.closedBall c.center (ρ * c.radius)
def toFun (c : DiscChart X) (x : X) : ℂ :=
  (c.base x - c.center) / (c.radius : ℂ)
def invFun (c : DiscChart X) (z : ℂ) : X :=
  c.base.symm (c.center + (c.radius : ℂ) * z)
lemma isOpen_source (c : DiscChart X) : IsOpen c.source :=
  c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source Metric.isOpen_ball
lemma isOpen_subSource (c : DiscChart X) (ρ : ℝ) : IsOpen (c.subSource ρ) :=
  c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source Metric.isOpen_ball
lemma toFun_mem_ball (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    c.toFun x ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_one c.hradius]
  simpa [source, Metric.mem_ball, dist_eq_norm] using hx.2
lemma mem_source_of_invFun (c : DiscChart X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c.invFun z ∈ c.source := by
  have hmem_ball : c.center + (c.radius : ℂ) * z ∈ Metric.ball c.center c.radius := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg c.hradius.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [c.hradius]
  have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
    c.hball (Metric.ball_subset_closedBall hmem_ball)
  refine ⟨c.base.map_target hmem_tgt, ?_⟩
  simp only [Set.mem_preimage, invFun, c.base.right_inv hmem_tgt]
  exact hmem_ball
lemma left_inv (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    c.invFun (c.toFun x) = x := by
  unfold invFun toFun
  have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
  have h1 : c.center + (c.radius : ℂ) * ((c.base x - c.center) / (c.radius : ℂ)) = c.base x := by
    field_simp [hr]; ring
  rw [h1]
  exact c.base.left_inv hx.1
lemma right_inv (c : DiscChart X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c.toFun (c.invFun z) = z := by
  have hmem_ball : c.center + (c.radius : ℂ) * z ∈ Metric.ball c.center c.radius := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg c.hradius.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [c.hradius]
  have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
    c.hball (Metric.ball_subset_closedBall hmem_ball)
  unfold toFun invFun
  rw [c.base.right_inv hmem_tgt]
  have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
  field_simp [hr]
  ring
lemma continuousOn_toFun (c : DiscChart X) : ContinuousOn c.toFun c.source := by
  unfold toFun
  exact ((c.base.continuousOn_toFun.mono Set.inter_subset_left).sub continuousOn_const).div_const _
lemma continuousOn_invFun (c : DiscChart X) : ContinuousOn c.invFun (Metric.closedBall (0 : ℂ) 1) := by
  unfold invFun
  refine c.base.continuousOn_invFun.comp
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun z hz => ?_
  apply c.hball
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le]
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  nlinarith [c.hradius]
lemma isCompact_closure_source [T2Space X] (c : DiscChart X) : IsCompact (closure c.source) := by
  have hK : IsCompact (c.invFun '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn c.continuousOn_invFun
  have hsub : c.source ⊆ c.invFun '' Metric.closedBall (0 : ℂ) 1 := fun x hx =>
    ⟨c.toFun x, Metric.ball_subset_closedBall (c.toFun_mem_ball hx), c.left_inv hx⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
lemma isCompact_closedSubSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    IsCompact (c.closedSubSource ρ) := by
  have heq : c.closedSubSource ρ = c.invFun '' Metric.closedBall (0 : ℂ) ρ := by
    ext x; constructor
    · intro hx
      refine ⟨c.toFun x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, toFun, norm_div, Complex.norm_real,
          Real.norm_of_nonneg c.hradius.le, div_le_iff₀ c.hradius]
        simpa [closedSubSource, Metric.mem_closedBall, dist_eq_norm] using hx.2
      · unfold invFun toFun
        have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
        have h1 : c.center + (c.radius : ℂ) * ((c.base x - c.center) / (c.radius : ℂ)) = c.base x := by
          field_simp [hr]; ring
        rw [h1]; exact c.base.left_inv hx.1
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hcb : c.center + (c.radius : ℂ) * z ∈ Metric.closedBall c.center (ρ * c.radius) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg c.hradius.le]
        nlinarith [c.hradius]
      have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
        c.hball (Metric.closedBall_subset_closedBall (by nlinarith [c.hradius]) hcb)
      refine ⟨c.base.map_target hmem_tgt, ?_⟩
      simp only [Set.mem_preimage, invFun, c.base.right_inv hmem_tgt]
      exact hcb
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (c.continuousOn_invFun.mono (Metric.closedBall_subset_closedBall hρ1))
lemma toFun_image_open (c : DiscChart X) {U : Set X} (hUo : IsOpen U) :
    IsOpen (c.toFun '' (U ∩ c.source)) := by
  have heq : c.toFun '' (U ∩ c.source) = Metric.ball (0 : ℂ) 1 ∩ c.invFun ⁻¹' U := by
    ext z; constructor
    · rintro ⟨x, ⟨hxU, hxS⟩, rfl⟩
      exact ⟨c.toFun_mem_ball hxS, by simp [Set.mem_preimage, c.left_inv hxS, hxU]⟩
    · rintro ⟨hz, hzU⟩
      exact ⟨c.invFun z, ⟨hzU, c.mem_source_of_invFun hz⟩, c.right_inv hz⟩
  rw [heq]
  exact (c.continuousOn_invFun.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
    Metric.isOpen_ball hUo
lemma toFun_mem_ball_iff (c : DiscChart X) {ρ : ℝ} {x : X} (hx : x ∈ c.source) :
    c.toFun x ∈ Metric.ball (0 : ℂ) ρ ↔ x ∈ c.subSource ρ := by
  rw [Metric.mem_ball, dist_zero_right, toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_iff₀ c.hradius]
  simp only [subSource, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
    hx.1, true_and]
def shrink (c : DiscChart X) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : DiscChart X where
  base := c.base
  hbase := c.hbase
  center := c.center
  radius := ρ * c.radius
  hradius := mul_pos hρ0 c.hradius
  hball := (Metric.closedBall_subset_closedBall (by nlinarith [c.hradius])).trans c.hball
lemma exists_discChart_subset [T2Space X] {x : X} {O : Set X} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ c : DiscChart X, x ∈ c.source ∧ c.toFun x = 0 ∧ closure c.source ⊆ O := by
  let e := chartAt ℂ x
  have he_src : x ∈ e.source := mem_chart_source ℂ x
  have he_mem : e ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have hO_im : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hOo
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source he_src, by simp [Set.mem_preimage, e.left_inv he_src, hxO]⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hO_im (e x) hex_mem
  have hcb_sub : Metric.closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  let c : DiscChart X :=
    { base := e, hbase := he_mem, center := e x, radius := r / 2,
      hradius := by positivity, hball := hcb_sub.trans Set.inter_subset_left }
  refine ⟨c, ⟨he_src, ?_⟩, by simp [toFun, c], ?_⟩
  · change e x ∈ Metric.ball (e x) (r / 2)
    exact Metric.mem_ball_self (by positivity)
  have hK : IsCompact (c.invFun '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn c.continuousOn_invFun
  have hsubK : c.source ⊆ c.invFun '' Metric.closedBall (0 : ℂ) 1 := fun y hy =>
    ⟨c.toFun y, Metric.ball_subset_closedBall (c.toFun_mem_ball hy), c.left_inv hy⟩
  refine (closure_minimal hsubK hK.isClosed).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hmem : e x + ((r / 2 : ℝ) : ℂ) * z ∈ Metric.closedBall (e x) (r / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  exact (hcb_sub hmem).2
def transDom (c₁ c₂ : DiscChart X) : Set ℂ :=
  c₁.toFun '' (c₂.source ∩ c₁.source)
def transMap (c₁ c₂ : DiscChart X) (z : ℂ) : ℂ :=
  c₂.toFun (c₁.invFun z)
lemma isOpen_transDom (c₁ c₂ : DiscChart X) : IsOpen (transDom c₁ c₂) :=
  c₁.toFun_image_open c₂.isOpen_source
lemma mem_transDom_of_mem (c₁ c₂ : DiscChart X) {x : X} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    c₁.toFun x ∈ transDom c₁ c₂ :=
  ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
lemma transMap_eq (c₁ c₂ : DiscChart X) {x : X} (hx₁ : x ∈ c₁.source) :
    transMap c₁ c₂ (c₁.toFun x) = c₂.toFun x := by
  simp [transMap, c₁.left_inv hx₁]
lemma transMap_mapsTo (c₁ c₂ : DiscChart X) :
    Set.MapsTo (transMap c₁ c₂) (transDom c₁ c₂) (transDom c₂ c₁) := by
  rintro _ ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  rw [transMap_eq c₁ c₂ hx₁]
  exact ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
lemma transMap_left_inv (c₁ c₂ : DiscChart X) {z : ℂ} (hz : z ∈ transDom c₁ c₂) :
    transMap c₂ c₁ (transMap c₁ c₂ z) = z := by
  rcases hz with ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  rw [transMap_eq c₁ c₂ hx₁, transMap_eq c₂ c₁ hx₂]
lemma transMap_differentiableOn [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ : DiscChart X) :
    DifferentiableOn ℂ (transMap c₁ c₂) (transDom c₁ c₂) := by
  have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) c₁.hbase c₂.hbase
  have hcd : ContDiffOn ℂ ω (c₂.base ∘ c₁.base.symm) (c₁.base.symm.trans c₂.base).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
  intro z hz
  rcases hz with ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  have h1 : c₁.center + (c₁.radius : ℂ) * c₁.toFun x = c₁.base x := by
    unfold toFun
    have hr : (c₁.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c₁.hradius.ne'
    field_simp [hr]; ring
  have hmem_src : c₁.base x ∈ (c₁.base.symm.trans c₂.base).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, c₁.base.left_inv hx₁.1]
    exact ⟨c₁.base.map_source hx₁.1, hx₂.1⟩
  have hdiff_base : DifferentiableAt ℂ (c₂.base ∘ c₁.base.symm) (c₁.base x) :=
    (hcd.contDiffAt ((c₁.base.symm.trans c₂.base).open_source.mem_nhds hmem_src)).differentiableAt (by simp)
  have haff : DifferentiableAt ℂ (fun w : ℂ => c₁.center + (c₁.radius : ℂ) * w) (c₁.toFun x) :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
  have hcomp_at : DifferentiableAt ℂ (fun w : ℂ => c₂.base (c₁.base.symm (c₁.center + (c₁.radius : ℂ) * w)))
      (c₁.toFun x) := by
    rw [← h1] at hdiff_base
    exact DifferentiableAt.comp (g := c₂.base ∘ c₁.base.symm) (c₁.toFun x) hdiff_base haff
  have hfull : DifferentiableAt ℂ (transMap c₁ c₂) (c₁.toFun x) := by
    unfold transMap toFun invFun
    exact (hcomp_at.sub (differentiableAt_const _)).div_const _
  exact hfull.differentiableWithinAt
lemma transMap_deriv_comp [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ c₃ : DiscChart X) {x : X}
    (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (hx₃ : x ∈ c₃.source) :
    deriv (transMap c₁ c₃) (c₁.toFun x) =
      deriv (transMap c₂ c₃) (c₂.toFun x) * deriv (transMap c₁ c₂) (c₁.toFun x) := by
  have hd12 : DifferentiableAt ℂ (transMap c₁ c₂) (c₁.toFun x) :=
    (transMap_differentiableOn c₁ c₂).differentiableAt
      ((isOpen_transDom c₁ c₂).mem_nhds (mem_transDom_of_mem c₁ c₂ hx₁ hx₂))
  have hd23 : DifferentiableAt ℂ (transMap c₂ c₃) (c₂.toFun x) :=
    (transMap_differentiableOn c₂ c₃).differentiableAt
      ((isOpen_transDom c₂ c₃).mem_nhds (mem_transDom_of_mem c₂ c₃ hx₂ hx₃))
  have hev : (transMap c₂ c₃ ∘ transMap c₁ c₂) =ᶠ[𝓝 (c₁.toFun x)] transMap c₁ c₃ := by
    have hO : IsOpen (c₁.toFun '' ((c₂.source ∩ c₃.source) ∩ c₁.source)) :=
      c₁.toFun_image_open (c₂.isOpen_source.inter c₃.isOpen_source)
    have hmem : c₁.toFun x ∈ c₁.toFun '' ((c₂.source ∩ c₃.source) ∩ c₁.source) :=
      ⟨x, ⟨⟨hx₂, hx₃⟩, hx₁⟩, rfl⟩
    filter_upwards [hO.mem_nhds hmem] with z hz
    rcases hz with ⟨y, ⟨⟨hy₂, _⟩, hy₁⟩, rfl⟩
    simp only [Function.comp_apply, transMap_eq c₁ c₂ hy₁, transMap_eq c₂ c₃ hy₂, transMap_eq c₁ c₃ hy₁]
  have hch := deriv_comp (c₁.toFun x) (by rwa [transMap_eq c₁ c₂ hx₁]) hd12
  rw [hev.deriv_eq, transMap_eq c₁ c₂ hx₁] at hch
  exact hch
lemma transMap_deriv_self [IsManifold 𝓘(ℂ, ℂ) ω X] (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    deriv (transMap c c) (c.toFun x) = 1 := by
  have hev : transMap c c =ᶠ[𝓝 (c.toFun x)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c.toFun_mem_ball hx)] with z hz
    exact c.right_inv hz
  rw [hev.deriv_eq, deriv_id']
lemma transMap_deriv_ne_zero [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ : DiscChart X) {x : X}
    (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    deriv (transMap c₁ c₂) (c₁.toFun x) ≠ 0 := by
  have h1 := transMap_deriv_comp c₁ c₂ c₁ hx₁ hx₂ hx₁
  rw [transMap_deriv_self c₁ hx₁] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact one_ne_zero h1
lemma integral_transMap_eq [IsManifold 𝓘(ℂ, ℂ) ω X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c₁ c₂ : DiscChart X) {U : Set X} (hUo : IsOpen U) (f : ℂ → E) :
    ∫ w in c₂.toFun '' ((U ∩ c₁.source) ∩ c₂.source), f w =
      ∫ z in c₁.toFun '' ((U ∩ c₂.source) ∩ c₁.source),
        ‖deriv (transMap c₁ c₂) z‖ ^ 2 • f (transMap c₁ c₂ z) := by
  let S₁ : Set ℂ := c₁.toFun '' ((U ∩ c₂.source) ∩ c₁.source)
  have hS₁_open : IsOpen S₁ := c₁.toFun_image_open (hUo.inter c₂.isOpen_source)
  have him : transMap c₁ c₂ '' S₁ = c₂.toFun '' ((U ∩ c₁.source) ∩ c₂.source) := by
    ext w; constructor
    · rintro ⟨_, ⟨x, ⟨⟨hxU, hx₂⟩, hx₁⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨⟨hxU, hx₁⟩, hx₂⟩, (transMap_eq c₁ c₂ hx₁).symm⟩
    · rintro ⟨x, ⟨⟨hxU, hx₁⟩, hx₂⟩, rfl⟩
      exact ⟨c₁.toFun x, ⟨x, ⟨⟨hxU, hx₂⟩, hx₁⟩, rfl⟩, transMap_eq c₁ c₂ hx₁⟩
  have hinj : Set.InjOn (transMap c₁ c₂) S₁ := by
    rintro z₁ ⟨x₁, ⟨⟨_, hx₁₂⟩, hx₁₁⟩, rfl⟩ z₂ ⟨x₂, ⟨⟨_, hx₂₂⟩, hx₂₁⟩, rfl⟩ heq
    have h1 := transMap_left_inv c₁ c₂ (mem_transDom_of_mem c₁ c₂ hx₁₁ hx₁₂)
    have h2 := transMap_left_inv c₁ c₂ (mem_transDom_of_mem c₁ c₂ hx₂₁ hx₂₂)
    rw [← h1, heq, h2]
  have hdiff : ∀ z ∈ S₁, DifferentiableAt ℂ (transMap c₁ c₂) z := by
    rintro z ⟨x, ⟨⟨_, hx₂⟩, hx₁⟩, rfl⟩
    exact (transMap_differentiableOn c₁ c₂).differentiableAt
      ((isOpen_transDom c₁ c₂).mem_nhds (mem_transDom_of_mem c₁ c₂ hx₁ hx₂))
  rw [← him]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS₁_open.measurableSet
    (fun z hz => ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj f]
  refine setIntegral_congr_fun hS₁_open.measurableSet fun z hz => ?_
  rw [abs_det_fderiv_real_of_differentiableAt (hdiff z hz)]
end DiscChart
structure HoloAtlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] where
  ι : Type
  countable_ι : Countable ι
  chart : ι → DiscChart X
  cover : ∀ x : X, ∃ i : ι, x ∈ (chart i).source
lemma exists_holoAtlas_refining {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    {α : Type*} (U : α → Set X) (hUo : ∀ a, IsOpen (U a)) (hUcov : ∀ x, ∃ a, x ∈ U a) :
    ∃ (A : HoloAtlas X) (ref : A.ι → α), ∀ i, closure (A.chart i).source ⊆ U (ref i) := by
  have hpt : ∀ x : X, ∃ (a : α) (c : DiscChart X), x ∈ c.source ∧ closure c.source ⊆ U a := by
    intro x
    obtain ⟨a, hxa⟩ := hUcov x
    obtain ⟨c, hx, _, hsub⟩ := DiscChart.exists_discChart_subset (hUo a) hxa
    exact ⟨a, c, hx, hsub⟩
  choose a_of c_of hc_mem hc_sub using hpt
  let ℬ : Set (Set X) := Set.range fun x : X => (c_of x).source
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by rintro _ ⟨x, rfl⟩; exact (c_of x).isOpen_source
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_sub, h𝒞_cov⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open
  have hpick : ∀ B : 𝒞, ∃ x : X, (c_of x).source = B.1 := fun B => h𝒞_sub B.2
  choose x_of hx_of using hpick
  have hcov_all : ∀ y : X, ∃ B : 𝒞, y ∈ (c_of (x_of B)).source := by
    intro y
    have hy : y ∈ ⋃₀ ℬ := Set.mem_sUnion.mpr ⟨(c_of y).source, ⟨y, rfl⟩, hc_mem y⟩
    rw [← h𝒞_cov] at hy
    obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hy
    exact ⟨⟨B, hB⟩, (hx_of ⟨B, hB⟩).symm ▸ hyB⟩
  exact ⟨{
    ι := 𝒞
    countable_ι := h𝒞_cnt.to_subtype
    chart := fun B => c_of (x_of B)
    cover := hcov_all
  }, fun B => a_of (x_of B), fun B => hc_sub (x_of B)⟩
def chartPull {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : Type*} [Zero E]
    (c : DiscChart X) (f : X → E) (z : ℂ) : E :=
  @dite _ (z ∈ Metric.ball (0 : ℂ) 1) (Classical.propDecidable _)
    (fun _ => f (c.invFun z)) (fun _ => 0)
structure FiniteDiscCover {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X) (K : Set X) where
  N : ℕ
  idx : Fin N → A.ι
  sub : Fin N → DiscChart X
  sub_subset : ∀ k, (sub k).source ⊆ (A.chart (idx k)).source
  sub_half_cover : K ⊆ ⋃ k : Fin N, (sub k).subSource (1 / 2)
  pou : Fin N → X → ℝ
  pou_nonneg : ∀ k x, 0 ≤ pou k x
  pou_zero_outside : ∀ k x, x ∉ (sub k).closedSubSource (3 / 4) → pou k x = 0
  pou_smooth_chart : ∀ k (i : A.ι), ContDiffOn ℝ ∞ (fun z => pou k ((A.chart i).invFun z))
    (Metric.ball (0 : ℂ) 1)
  pou_smooth_sub : ∀ k, ContDiff ℝ ∞ (chartPull (sub k) (pou k))
  pou_sum_eq_one : ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, ∑ k : Fin N, pou k x = 1
lemma exists_finiteDiscCover {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X)
    {K : Set X} (hK : IsCompact K) :
    Nonempty (FiniteDiscCover A K) := by
  have hpt : ∀ x : X, ∃ (i : A.ι) (c : DiscChart X),
      x ∈ c.subSource (1 / 2) ∧ closure c.source ⊆ (A.chart i).source := by
    intro x
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨c, hxc, hx0, hcl⟩ := DiscChart.exists_discChart_subset (A.chart i).isOpen_source hxi
    refine ⟨i, c, ?_, hcl⟩
    rw [← c.toFun_mem_ball_iff hxc, hx0]
    exact Metric.mem_ball_self (by norm_num)
  choose i_of c_of hc_half hc_cl using hpt
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : X => (c_of x).subSource (1 / 2))
    (fun x => (c_of x).isOpen_subSource (1 / 2))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hc_half x⟩)
  let N := F.card
  let eFin : Fin N ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let idx : Fin N → A.ι := fun k => i_of (eFin k).1
  let sub : Fin N → DiscChart X := fun k => c_of (eFin k).1
  let b : ContDiffBump (0 : ℂ) :=
    { rIn := 1 / 2, rOut := 3 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let bump : Fin N → X → ℝ := fun k x =>
    @dite _ (x ∈ (sub k).source) (Classical.propDecidable _)
      (fun _ => b ((sub k).toFun x)) (fun _ => 0)
  have hbump_nonneg : ∀ k x, 0 ≤ bump k x := fun k x => by
    dsimp only [bump]; split_ifs
    · exact b.nonneg
    · exact le_rfl
  have hbump_zero : ∀ k x, x ∉ (sub k).closedSubSource (3 / 4) → bump k x = 0 := by
    intro k x hx
    dsimp only [bump]; split_ifs with hxs
    · apply b.zero_of_le_dist
      rw [dist_zero_right]
      by_contra hlt
      rw [not_le] at hlt
      apply hx
      refine ⟨hxs.1, ?_⟩
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖(sub k).toFun x‖ < 3 / 4 := hlt
      rw [DiscChart.toFun, norm_div, Complex.norm_real, Real.norm_of_nonneg (sub k).hradius.le,
        div_lt_iff₀ (sub k).hradius] at h1
      exact h1.le
    · rfl
  have hbump_pull : ∀ k, chartPull (sub k) (bump k) = (b : ℂ → ℝ) := by
    intro k; ext z
    dsimp only [chartPull, bump]
    split_ifs with hz hmem
    · rw [(sub k).right_inv hz]
    · exact False.elim (hmem ((sub k).mem_source_of_invFun hz))
    · symm; apply b.zero_of_le_dist
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
      change (3 / 4 : ℝ) ≤ dist z 0
      rw [dist_zero_right]; linarith
  have hbump_smooth_chart : ∀ k (i : A.ι), ContDiffOn ℝ ∞ (fun z => bump k ((A.chart i).invFun z))
      (Metric.ball (0 : ℂ) 1) := by
    intro k i z hz
    have hx := (A.chart i).mem_source_of_invFun hz
    by_cases hmem : (A.chart i).invFun z ∈ (sub k).source
    · have hdom : z ∈ DiscChart.transDom (A.chart i) (sub k) :=
        ⟨(A.chart i).invFun z, ⟨hmem, hx⟩, (A.chart i).right_inv hz⟩
      have hev : (fun w => bump k ((A.chart i).invFun w)) =ᶠ[𝓝 z]
          fun w => b (DiscChart.transMap (A.chart i) (sub k) w) := by
        filter_upwards [(DiscChart.isOpen_transDom (A.chart i) (sub k)).mem_nhds hdom] with w hw
        rcases hw with ⟨y, ⟨hy_sub, hy_i⟩, rfl⟩
        rw [(A.chart i).left_inv hy_i]
        dsimp only [bump]
        rw [dif_pos hy_sub, DiscChart.transMap_eq (A.chart i) (sub k) hy_i]
      have htrans_cd : ContDiffAt ℝ ∞ (DiscChart.transMap (A.chart i) (sub k)) z := by
        have hdiff := (DiscChart.transMap_differentiableOn (A.chart i) (sub k))
        have han := (hdiff.analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
          (DiscChart.isOpen_transDom _ _).uniqueDiffOn
        exact (han.restrict_scalars ℝ).contDiffAt ((DiscChart.isOpen_transDom _ _).mem_nhds hdom)
      exact ((b.contDiff (n := ⊤)).contDiffAt.comp z htrans_cd).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · have hclosed_sub : IsClosed ((sub k).closedSubSource (3 / 4)) :=
        ((sub k).isCompact_closedSubSource (by norm_num)).isClosed
      have hnot_cl : (A.chart i).invFun z ∉ (sub k).closedSubSource (3 / 4) := by
        intro hcl; apply hmem
        refine ⟨hcl.1, ?_⟩
        exact (Metric.closedBall_subset_ball (by nlinarith [(sub k).hradius])) hcl.2
      have hO : IsOpen (Metric.ball (0 : ℂ) 1 ∩ (A.chart i).invFun ⁻¹' ((sub k).closedSubSource (3 / 4))ᶜ) :=
        ((A.chart i).continuousOn_invFun.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
          Metric.isOpen_ball hclosed_sub.isOpen_compl
      have hev : (fun w => bump k ((A.chart i).invFun w)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hO.mem_nhds ⟨hz, hnot_cl⟩] with w hw
        exact hbump_zero k ((A.chart i).invFun w) hw.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  let O : Set X := ⋃ k : Fin N, (sub k).subSource (1 / 2)
  have hOo : IsOpen O := isOpen_iUnion fun k => (sub k).isOpen_subSource (1 / 2)
  have hKO : K ⊆ O := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨y, hyF⟩, by simpa [sub] using hxy⟩
  let S : X → ℝ := fun x => ∑ k : Fin N, bump k x
  have hS_pos : ∀ x ∈ O, 1 ≤ S x := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    have hxs : x ∈ (sub k).source := ⟨hxk.1, Metric.ball_subset_ball (by nlinarith [(sub k).hradius]) hxk.2⟩
    have hb1 : bump k x = 1 := by
      dsimp only [bump]; rw [dif_pos hxs]
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      have := ((sub k).toFun_mem_ball_iff hxs).mpr hxk
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    calc (1 : ℝ) = bump k x := hb1.symm
      _ ≤ ∑ j : Fin N, bump j x := Finset.single_le_sum (fun j _ => hbump_nonneg j x) (Finset.mem_univ k)
  let b₁ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let θ : ℝ → ℝ := fun t => t + b₁ t
  have hθ_cd : ContDiff ℝ ∞ θ := contDiff_id.add (b₁.contDiff (n := ⊤))
  have hθ_pos : ∀ t : ℝ, 0 ≤ t → 0 < θ t := by
    intro t ht
    dsimp only [θ]
    by_cases ht1 : t ≤ 1 / 4
    · have hb : b₁ t = 1 := b₁.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact ht1)
      linarith
    · linarith [b₁.nonneg (x := t)]
  have hθ_id : ∀ t : ℝ, 1 / 2 ≤ t → θ t = t := by
    intro t ht
    dsimp only [θ]
    have hb : b₁ t = 0 := b₁.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact ht)
    linarith
  let pou : Fin N → X → ℝ := fun k x => bump k x / θ (S x)
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun k _ => hbump_nonneg k x
  have hS_smooth_chart : ∀ (i : A.ι), ContDiffOn ℝ ∞ (fun z => S ((A.chart i).invFun z))
      (Metric.ball (0 : ℂ) 1) := fun i =>
    ContDiffOn.sum fun k _ => hbump_smooth_chart k i
  refine ⟨{
    N := N
    idx := idx
    sub := sub
    sub_subset := fun k => subset_closure.trans (hc_cl (eFin k).1)
    sub_half_cover := hKO
    pou := pou
    pou_nonneg := fun k x => div_nonneg (hbump_nonneg k x) (hθ_pos (S x) (hS_nonneg x)).le
    pou_zero_outside := fun k x hx => by simp [pou, hbump_zero k x hx]
    pou_smooth_chart := fun k i =>
      (hbump_smooth_chart k i).div
        ((hθ_cd.comp_contDiffOn (hS_smooth_chart i)))
        (fun z _ => (hθ_pos _ (hS_nonneg _)).ne')
    pou_smooth_sub := fun k => by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · have hdom : z ∈ Metric.ball (0 : ℂ) 1 := hz
        have hev : chartPull (sub k) (pou k) =ᶠ[𝓝 z]
            fun w => b w / θ (∑ j : Fin N, bump j ((sub k).invFun w)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          dsimp only [chartPull, pou, S]
          rw [dif_pos hw]
          have : bump k ((sub k).invFun w) = b w := by
            have := congrFun (hbump_pull k) w
            simpa [chartPull, hw] using this
          rw [this]
        have hS_sub_cd : ContDiffAt ℝ ∞ (fun w => ∑ j : Fin N, bump j ((sub k).invFun w)) z := by
          have hx := (sub k).mem_source_of_invFun hz
          have hxi : (sub k).invFun z ∈ (A.chart (idx k)).source :=
            subset_closure.trans (hc_cl (eFin k).1) hx
          have hdom_t : z ∈ DiscChart.transDom (sub k) (A.chart (idx k)) :=
            ⟨(sub k).invFun z, ⟨hxi, hx⟩, (sub k).right_inv hz⟩
          have hev_S : (fun w => ∑ j : Fin N, bump j ((sub k).invFun w)) =ᶠ[𝓝 z]
              fun w => S ((A.chart (idx k)).invFun (DiscChart.transMap (sub k) (A.chart (idx k)) w)) := by
            filter_upwards [(DiscChart.isOpen_transDom (sub k) (A.chart (idx k))).mem_nhds hdom_t] with w hw
            rcases hw with ⟨y, ⟨hy_i, hy_sub⟩, rfl⟩
            rw [(sub k).left_inv hy_sub, DiscChart.transMap_eq (sub k) (A.chart (idx k)) hy_sub,
              (A.chart (idx k)).left_inv hy_i]
          have htr_cd : ContDiffAt ℝ ∞ (DiscChart.transMap (sub k) (A.chart (idx k))) z := by
            have hd := DiscChart.transMap_differentiableOn (sub k) (A.chart (idx k))
            have ha := (hd.analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
              (DiscChart.isOpen_transDom _ _).uniqueDiffOn
            exact (ha.restrict_scalars ℝ).contDiffAt ((DiscChart.isOpen_transDom _ _).mem_nhds hdom_t)
          have hS_at : ContDiffAt ℝ ∞ (fun w => S ((A.chart (idx k)).invFun w))
              (DiscChart.transMap (sub k) (A.chart (idx k)) z) := by
            have hmem_b : DiscChart.transMap (sub k) (A.chart (idx k)) z ∈ Metric.ball (0 : ℂ) 1 :=
              (A.chart (idx k)).toFun_mem_ball hxi
            exact (hS_smooth_chart (idx k)).contDiffAt (Metric.isOpen_ball.mem_nhds hmem_b)
          exact (hS_at.comp z htr_cd).congr_of_eventuallyEq hev_S
        have hden_ne : θ (∑ j : Fin N, bump j ((sub k).invFun z)) ≠ 0 :=
          (hθ_pos _ (hS_nonneg _)).ne'
        exact (((b.contDiff (n := ⊤)).contDiffAt).div (hθ_cd.contDiffAt.comp z hS_sub_cd) hden_ne).congr_of_eventuallyEq hev
      · have hopen_out : IsOpen (Metric.closedBall (0 : ℂ) (3 / 4))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have hz_out : z ∈ (Metric.closedBall (0 : ℂ) (3 / 4))ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hz; linarith
        have hev : chartPull (sub k) (pou k) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hopen_out.mem_nhds hz_out] with w hw
          dsimp only [chartPull, pou]
          split_ifs with hwb
          · have hb0 : bump k ((sub k).invFun w) = 0 := by
              have := congrFun (hbump_pull k) w
              rw [chartPull, dif_pos hwb] at this
              rw [this]
              apply b.zero_of_le_dist
              rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw
              exact hw.le
            simp [hb0]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    pou_sum_eq_one := ⟨O, hOo, hKO, fun x hx => by
      have hS1 : 1 ≤ S x := hS_pos x hx
      have hθS : θ (S x) = S x := hθ_id (S x) (by linarith)
      simp only [pou, hθS, ← Finset.sum_div]
      exact div_self (by linarith)⟩
  }⟩
structure HoloCocycle {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X) (r : ℕ) where
  g : A.ι → A.ι → X → Matrix (Fin r) (Fin r) ℂ
  holo : ∀ i j (a b : Fin r),
    DifferentiableOn ℂ (fun z => g i j ((A.chart i).invFun z) a b)
      (DiscChart.transDom (A.chart i) (A.chart j))
  diag : ∀ i x, x ∈ (A.chart i).source → g i i x = 1
  cocycle : ∀ i j k x,
    x ∈ (A.chart i).source → x ∈ (A.chart j).source → x ∈ (A.chart k).source →
    g i j x * g j k x = g i k x
namespace HoloCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
  {A : HoloAtlas X} {r : ℕ}
lemma mul_inv_eq_one (E : HoloCocycle A r) {i j : A.ι} {x : X}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    E.g i j x * E.g j i x = 1 :=
  (E.cocycle i j i x hi hj hi).trans (E.diag i x hi)
lemma mulVec_cancel (E : HoloCocycle A r) {i j : A.ι} {x : X}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) (v : Fin r → ℂ) :
    E.g i j x *ᵥ (E.g j i x *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, E.mul_inv_eq_one hi hj, Matrix.one_mulVec]
lemma g_smooth_entry (E : HoloCocycle A r) (i j : A.ι) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun z => E.g i j ((A.chart i).invFun z) a b)
      (DiscChart.transDom (A.chart i) (A.chart j)) :=
  (((E.holo i j a b).analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
    (DiscChart.isOpen_transDom _ _).uniqueDiffOn).restrict_scalars ℝ
def trivial (A : HoloAtlas X) : HoloCocycle A 1 where
  g _ _ _ := 1
  holo _ _ a b := differentiableOn_const _
  diag _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := by simp
def dualK (E : HoloCocycle A r) : HoloCocycle A r where
  g i j x := deriv (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x) • (E.g j i x)ᵀ
  holo i j a b := by
    have htr := DiscChart.transMap_differentiableOn (A.chart i) (A.chart j)
    have htr_an : AnalyticOnNhd ℂ (DiscChart.transMap (A.chart i) (A.chart j))
        (DiscChart.transDom (A.chart i) (A.chart j)) :=
      htr.analyticOnNhd (DiscChart.isOpen_transDom _ _)
    have hder_diff : DifferentiableOn ℂ
        (fun z => deriv (DiscChart.transMap (A.chart i) (A.chart j)) z)
        (DiscChart.transDom (A.chart i) (A.chart j)) :=
      (htr_an.deriv).differentiableOn
    have hg_ji : DifferentiableOn ℂ (fun z => E.g j i ((A.chart i).invFun z) b a)
        (DiscChart.transDom (A.chart i) (A.chart j)) := by
      have hcomp := (E.holo j i b a).comp htr (DiscChart.transMap_mapsTo _ _)
      refine hcomp.congr fun z hz => ?_
      rcases hz with ⟨x, ⟨hxj, hxi⟩, rfl⟩
      simp only [Function.comp_apply, (A.chart i).left_inv hxi,
        DiscChart.transMap_eq (A.chart i) (A.chart j) hxi, (A.chart j).left_inv hxj]
    refine (hder_diff.mul hg_ji).congr fun z hz => ?_
    rcases hz with ⟨x, ⟨_, hxi⟩, rfl⟩
    simp only [Pi.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      (A.chart i).left_inv hxi]
  diag i x hi := by
    rw [DiscChart.transMap_deriv_self (A.chart i) hi, E.diag i x hi, Matrix.transpose_one, one_smul]
  cocycle i j k x hi hj hk := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul]
    rw [E.cocycle k j i x hk hj hi,
      ← DiscChart.transMap_deriv_comp (A.chart i) (A.chart j) (A.chart k) hi hj hk]
structure SmoothSec (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = E.g i j x *ᵥ val j x
structure HoloSec (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  holo : ∀ i a, DifferentiableOn ℂ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = E.g i j x *ᵥ val j x
structure Form01 (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = star (deriv (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x)) •
      (E.g i j x *ᵥ val j x)
def dbarSec {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : SmoothSec E W) : Form01 E W where
  val i x a := dbar (fun z => s.val i ((A.chart i).invFun z) a) ((A.chart i).toFun x)
  smooth i a := by
    let D := (A.chart i).toFun '' (W ∩ (A.chart i).source)
    have hDo : IsOpen D := (A.chart i).toFun_image_open hWo
    have hs := s.smooth i a
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => s.val i ((A.chart i).invFun z) a)) D := by
      have h1 := hs.fderiv_of_isOpen hDo (m := ∞) (by simp)
      exact h1
    have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => s.val i ((A.chart i).invFun w) a) z 1) D :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
    have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => s.val i ((A.chart i).invFun w) a) z Complex.I) D :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
    refine ((contDiffOn_const (c := (1 / 2 : ℂ))).mul
        (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))).congr fun z hz => ?_
    rcases hz with ⟨x, ⟨_, hxi⟩, rfl⟩
    simp only [dbar, (A.chart i).left_inv hxi]
  compat i j x hxW hxi hxj := by
    ext a
    let O := (A.chart i).toFun '' ((W ∩ (A.chart j).source) ∩ (A.chart i).source)
    have hOo : IsOpen O := (A.chart i).toFun_image_open (hWo.inter (A.chart j).isOpen_source)
    have hmem : (A.chart i).toFun x ∈ O := ⟨x, ⟨⟨hxW, hxj⟩, hxi⟩, rfl⟩
    have hev : (fun z => s.val i ((A.chart i).invFun z) a) =ᶠ[𝓝 ((A.chart i).toFun x)]
        fun z => ∑ b : Fin r, E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b := by
      filter_upwards [hOo.mem_nhds hmem] with z hz
      rcases hz with ⟨y, ⟨⟨hyW, hyj⟩, hyi⟩, rfl⟩
      rw [(A.chart i).left_inv hyi, DiscChart.transMap_eq (A.chart i) (A.chart j) hyi,
        (A.chart j).left_inv hyj]
      simpa [Matrix.mulVec, dotProduct] using congrFun (s.compat i j y hyW hyi hyj) a
    rw [dbar_congr_nhds hev]
    have htr_diff : DifferentiableAt ℂ (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x) :=
      (DiscChart.transMap_differentiableOn (A.chart i) (A.chart j)).differentiableAt
        ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
    have hterm_diff : ∀ b : Fin r,
        DifferentiableAt ℝ (fun z => E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) := by
      intro b
      have hg_d : DifferentiableAt ℂ (fun z => E.g i j ((A.chart i).invFun z) a b) ((A.chart i).toFun x) :=
        (E.holo i j a b).differentiableAt
          ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
      have hsj_d : DifferentiableAt ℝ (fun w => s.val j ((A.chart j).invFun w) b) ((A.chart j).toFun x) :=
        ((s.smooth j b).contDiffAt (((A.chart j).toFun_image_open hWo).mem_nhds
          ⟨x, ⟨hxW, hxj⟩, rfl⟩)).differentiableAt (by simp)
      rw [← DiscChart.transMap_eq (A.chart i) (A.chart j) hxi] at hsj_d
      exact (hg_d.restrictScalars ℝ).mul (hsj_d.comp ((A.chart i).toFun x) (htr_diff.restrictScalars ℝ))
    have hdbar_sum : dbar (fun z => ∑ b : Fin r, E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) =
        ∑ b : Fin r, dbar (fun z => E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) := by
      unfold dbar
      rw [fderiv_fun_sum (fun b _ => hterm_diff b)]
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hdbar_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hg_d : DifferentiableAt ℂ (fun z => E.g i j ((A.chart i).invFun z) a b) ((A.chart i).toFun x) :=
      (E.holo i j a b).differentiableAt
        ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
    have hsj_d : DifferentiableAt ℝ (fun w => s.val j ((A.chart j).invFun w) b) ((A.chart j).toFun x) :=
      ((s.smooth j b).contDiffAt (((A.chart j).toFun_image_open hWo).mem_nhds
        ⟨x, ⟨hxW, hxj⟩, rfl⟩)).differentiableAt (by simp)
    have hcomp_d : DifferentiableAt ℝ (fun z => s.val j ((A.chart j).invFun
        (DiscChart.transMap (A.chart i) (A.chart j) z)) b) ((A.chart i).toFun x) := by
      rw [← DiscChart.transMap_eq (A.chart i) (A.chart j) hxi] at hsj_d
      exact hsj_d.comp ((A.chart i).toFun x) (htr_diff.restrictScalars ℝ)
    rw [dbar_mul (hg_d.restrictScalars ℝ) hcomp_d, dbar_eq_zero_of_differentiableAt hg_d,
      zero_mul, zero_add]
    have hch := dbar_comp_holomorphic
      (f := fun w => s.val j ((A.chart j).invFun w) b)
      (φ := DiscChart.transMap (A.chart i) (A.chart j))
      (by rwa [DiscChart.transMap_eq (A.chart i) (A.chart j) hxi]) htr_diff
    change E.g i j ((A.chart i).invFun ((A.chart i).toFun x)) a b *
      dbar ((fun w => s.val j ((A.chart j).invFun w) b) ∘ DiscChart.transMap (A.chart i) (A.chart j))
        ((A.chart i).toFun x) = _
    rw [hch, (A.chart i).left_inv hxi, DiscChart.transMap_eq (A.chart i) (A.chart j) hxi]
    ring
def HoloSec.toSmooth {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : HoloSec E W) :
    SmoothSec E W where
  val := s.val
  smooth i a :=
    (((s.holo i a).analyticOnNhd ((A.chart i).toFun_image_open hWo)).contDiffOn (n := ∞)
      ((A.chart i).toFun_image_open hWo).uniqueDiffOn).restrict_scalars ℝ
  compat := s.compat
lemma HoloSec.dbar_eq_zero {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : HoloSec E W)
    (i : A.ι) {x : X} (hxW : x ∈ W) (hxi : x ∈ (A.chart i).source) :
    (dbarSec hWo (s.toSmooth hWo)).val i x = 0 := by
  ext a
  exact dbar_eq_zero_of_differentiableAt
    ((s.holo i a).differentiableAt (((A.chart i).toFun_image_open hWo).mem_nhds ⟨x, ⟨hxW, hxi⟩, rfl⟩))
def SmoothSec.toHolo {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : SmoothSec E W)
    (hd : ∀ i x, x ∈ W → x ∈ (A.chart i).source → (dbarSec hWo s).val i x = 0) :
    HoloSec E W where
  val := s.val
  holo i a := by
    rintro z ⟨x, ⟨hxW, hxi⟩, rfl⟩
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_complex_iff_dbar_eq_zero]
    refine ⟨((s.smooth i a).contDiffAt (((A.chart i).toFun_image_open hWo).mem_nhds
      ⟨x, ⟨hxW, hxi⟩, rfl⟩)).differentiableAt (by simp), ?_⟩
    exact congrFun (hd i x hxW hxi) a
  compat := s.compat
lemma HoloSec.eq_zero_on_connectedComponent {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W)
    (s : HoloSec E W) {x₀ : X} (hx₀ : x₀ ∈ W)
    {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty) (hVC : V ⊆ connectedComponentIn W x₀)
    (hzero : ∀ i x, x ∈ V → x ∈ (A.chart i).source → s.val i x = 0) :
    ∀ i x, x ∈ connectedComponentIn W x₀ → x ∈ (A.chart i).source → s.val i x = 0 := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  let C := connectedComponentIn W x₀
  have hCo : IsOpen C := hWo.connectedComponentIn
  let Z : Set X := {x ∈ C | ∀ i, x ∈ (A.chart i).source →
    (fun z => s.val i ((A.chart i).invFun z)) =ᶠ[𝓝 ((A.chart i).toFun x)] fun _ => 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨ε, hε, hε_zero⟩ := Metric.eventually_nhds_iff.mp (hx.2 i hxi)
    let U : Set X := C ∩ (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) ε
    have hUo : IsOpen U := by
      have h1 : IsOpen ((A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) ε) :=
        (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have h2 := hCo.inter h1
      convert h2 using 1; ext y; simp [U, and_assoc]
    have hxU : x ∈ U := ⟨⟨hx.1, hxi⟩, Metric.mem_ball_self hε⟩
    refine ⟨U, ?_, hUo, hxU⟩
    intro y hy
    refine ⟨hy.1.1, fun j hyj => ?_⟩
    have hOy : IsOpen ((A.chart j).toFun '' (U ∩ (A.chart j).source)) :=
      (A.chart j).toFun_image_open hUo
    filter_upwards [hOy.mem_nhds ⟨y, ⟨hy, hyj⟩, rfl⟩] with w hw
    rcases hw with ⟨u, ⟨huU, huj⟩, rfl⟩
    rw [(A.chart j).left_inv huj, s.compat j i u (connectedComponentIn_subset W x₀ huU.1.1) huj huU.1.2]
    have hsi0 : s.val i u = 0 := by
      have h1 := hε_zero (y := (A.chart i).toFun u) huU.2
      dsimp only at h1
      rwa [(A.chart i).left_inv huU.1.2] at h1
    simp [hsi0]
  have hZ_closed_in_C : IsOpen (C \ Z) := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxC, hxnotZ⟩
    obtain ⟨i, hxi⟩ := A.cover x
    have hCi_open : IsOpen ((A.chart i).toFun '' (C ∩ (A.chart i).source)) :=
      (A.chart i).toFun_image_open hCo
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hCi_open ((A.chart i).toFun x) ⟨x, ⟨hxC, hxi⟩, rfl⟩
    let U : Set X := C ∩ (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) r₀
    have hUo : IsOpen U := by
      have h1 : IsOpen ((A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) r₀) :=
        (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have h2 := hCo.inter h1
      convert h2 using 1; ext y; simp [U, and_assoc]
    refine ⟨U, ?_, hUo, ⟨⟨hxC, hxi⟩, Metric.mem_ball_self hr₀⟩⟩
    intro y hy
    refine ⟨hy.1.1, fun hyZ => hxnotZ ⟨hxC, fun j hxj => ?_⟩⟩
    have hB_sub : Metric.ball ((A.chart i).toFun x) r₀ ⊆ (A.chart i).toFun '' (W ∩ (A.chart i).source) :=
      hr₀_sub.trans (Set.image_mono (Set.inter_subset_inter_left _ (connectedComponentIn_subset W x₀)))
    have hB_zero : ∀ z ∈ Metric.ball ((A.chart i).toFun x) r₀, s.val i ((A.chart i).invFun z) = 0 := by
      intro z hz
      ext a
      have han : AnalyticOnNhd ℂ (fun w => s.val i ((A.chart i).invFun w) a)
          (Metric.ball ((A.chart i).toFun x) r₀) :=
        ((s.holo i a).mono hB_sub).analyticOnNhd Metric.isOpen_ball
      have hev_y : (fun w => s.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 ((A.chart i).toFun y)] 0 :=
        (hyZ.2 i hy.1.2).mono fun w hw => congrFun hw a
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hy.2 hev_y hz
    have hOj : IsOpen ((A.chart j).toFun '' (U ∩ (A.chart j).source)) := (A.chart j).toFun_image_open hUo
    filter_upwards [hOj.mem_nhds ⟨x, ⟨⟨⟨hxC, hxi⟩, Metric.mem_ball_self hr₀⟩, hxj⟩, rfl⟩] with w hw
    rcases hw with ⟨u, ⟨huU, huj⟩, rfl⟩
    rw [(A.chart j).left_inv huj, s.compat j i u (connectedComponentIn_subset W x₀ huU.1.1) huj huU.1.2]
    have hsi0 : s.val i u = 0 := by
      have := hB_zero ((A.chart i).toFun u) huU.2
      rwa [(A.chart i).left_inv huU.1.2] at this
    simp [hsi0]
  have hVZ : V ⊆ Z := by
    intro x hxV
    refine ⟨hVC hxV, fun i hxi => ?_⟩
    have hO : IsOpen ((A.chart i).toFun '' (V ∩ (A.chart i).source)) := (A.chart i).toFun_image_open hVo
    filter_upwards [hO.mem_nhds ⟨x, ⟨hxV, hxi⟩, rfl⟩] with z hz
    rcases hz with ⟨y, ⟨hyV, hyi⟩, rfl⟩
    rw [(A.chart i).left_inv hyi]
    exact hzero i y hyV hyi
  have hCZ : C ⊆ Z := by
    intro x hxC
    by_contra hxnotZ
    obtain ⟨v, hv⟩ := hVne
    have hsep := isPreconnected_connectedComponentIn (x := x₀) (F := W)
      Z (C \ Z) hZ_open hZ_closed_in_C
      (fun y hy => by by_cases hyZ : y ∈ Z; exact Or.inl hyZ; exact Or.inr ⟨hy, hyZ⟩)
      ⟨v, hVC hv, hVZ hv⟩ ⟨x, hxC, ⟨hxC, hxnotZ⟩⟩
    obtain ⟨w, _, hwZ, ⟨_, hwnotZ⟩⟩ := hsep
    exact hwnotZ hwZ
  intro i x hxC hxi
  have h0 := (hCZ hxC).2 i hxi
  have hpt := h0.self_of_nhds
  dsimp only at hpt
  rwa [(A.chart i).left_inv hxi] at hpt
end HoloCocycle
end MO259966.RiemannAtlas
end
end RASec
section L2Sec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.RiemannAtlas HoloCocycle DiscChart
namespace MO259966.L2Coercivity
section Helpers
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
lemma closedSubSource_subset_source (c : DiscChart X) {ρ : ℝ} (hρ : ρ < 1) :
    c.closedSubSource ρ ⊆ c.source := fun _ hx =>
  ⟨hx.1, Metric.closedBall_subset_ball (by nlinarith [c.hradius]) hx.2⟩
lemma exists_smooth_cutoff_complex {K O : Set ℂ} (hK : IsCompact K) (hOo : IsOpen O) (hKO : K ⊆ O) :
    ∃ (β : ℂ → ℝ) (V : Set ℂ), IsOpen V ∧ K ⊆ V ∧
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ O ∧ ∀ z ∈ V, β z = 1 := by
  classical
  have hpt : ∀ z ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.closedBall z (2 * r₀) ⊆ O := fun z hz => by
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hOo z (hKO hz)
    exact ⟨ε / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεsub⟩
  choose r_of hr_pos hr_sub using hpt
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
    (c := fun z => if hz : z ∈ K then Metric.ball z (r_of z hz) else ∅)
    (fun z hz => by simp only [dif_pos hz]; exact Metric.isOpen_ball)
    (fun z hz => Set.mem_biUnion hz (by simp only [dif_pos hz]; exact Metric.mem_ball_self (hr_pos z hz)))
  have _ : Fintype F := hF_fin.fintype
  let bmp : F → ContDiffBump (0 : ℂ) := fun z =>
    { rIn := r_of z.1 (hF_sub z.2), rOut := 2 * r_of z.1 (hF_sub z.2),
      rIn_pos := hr_pos z.1 (hF_sub z.2), rIn_lt_rOut := by linarith [hr_pos z.1 (hF_sub z.2)] }
  let S_c : ℂ → ℝ := fun w => ∑ z : F, (bmp z) (w - z.1)
  let b₂ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 3 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let β : ℂ → ℝ := fun w => 1 - b₂ (S_c w)
  let V : Set ℂ := ⋃ z : F, Metric.ball z.1 (r_of z.1 (hF_sub z.2))
  let K' : Set ℂ := ⋃ z : F, Metric.closedBall z.1 (2 * r_of z.1 (hF_sub z.2))
  have hSc_cd : ContDiff ℝ ∞ S_c := ContDiff.sum fun z _ =>
    ((bmp z).contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
  have hβ_zero : ∀ w, w ∉ K' → β w = 0 := fun w hw => by
    have hS0 : S_c w = 0 := Finset.sum_eq_zero fun z _ => by
      apply (bmp z).zero_of_le_dist; rw [dist_zero_right]
      have hnot : w ∉ Metric.closedBall z.1 (2 * r_of z.1 (hF_sub z.2)) :=
        fun h => hw (Set.mem_iUnion.mpr ⟨z, h⟩)
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
    have hb1 : b₂ (S_c w) = 1 := by rw [hS0]; exact b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [β, hb1]
  have hK'_comp : IsCompact K' := isCompact_iUnion fun z => isCompact_closedBall _ _
  have hβ_tsupp : tsupport β ⊆ K' :=
    closure_minimal (fun w hw => by by_contra h; exact hw (hβ_zero w h)) hK'_comp.isClosed
  refine ⟨β, V, isOpen_iUnion fun _ => Metric.isOpen_ball, ?_,
    contDiff_const.sub ((b₂.contDiff (n := ⊤)).comp hSc_cd),
    HasCompactSupport.of_support_subset_isCompact hK'_comp (fun w hw => by by_contra h; exact hw (hβ_zero w h)),
    hβ_tsupp.trans (Set.iUnion_subset fun z => hr_sub z.1 (hF_sub z.2)), ?_⟩
  · intro z hz
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
    rw [dif_pos (hF_sub hyF)] at hzy
    exact Set.mem_iUnion.mpr ⟨⟨y, hyF⟩, hzy⟩
  · intro w hw
    obtain ⟨z, hwz⟩ := Set.mem_iUnion.mp hw
    have hb1 : (bmp z) (w - z.1) = 1 := by
      apply (bmp z).one_of_mem_closedBall; rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hwz; exact hwz.le
    have hS1 : 1 ≤ S_c w := calc
      (1 : ℝ) = (bmp z) (w - z.1) := hb1.symm
      _ ≤ ∑ y : F, (bmp y) (w - y.1) :=
        Finset.single_le_sum (f := fun y : F => (bmp y) (w - y.1)) (fun y _ => (bmp y).nonneg) (Finset.mem_univ z)
    have hb0 : b₂ (S_c w) = 0 := b₂.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp only [b₂]; linarith)
    simp [β, hb0]
end Helpers
end MO259966.L2Coercivity
end
end L2Sec
section MalSec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity HoloCocycle DiscChart
namespace MO259966.Malgrange
section MalBasic
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
lemma subSource_subset_source (c : DiscChart X) {ρ : ℝ} (hρ : ρ ≤ 1) : c.subSource ρ ⊆ c.source := by
  intro x hx; refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩; nlinarith [c.hradius]
lemma toFun_mem_closedBall_of_closedSubSource (c : DiscChart X) {ρ : ℝ} {x : X}
    (hx : x ∈ c.closedSubSource ρ) : c.toFun x ∈ Metric.closedBall (0 : ℂ) ρ := by
  rw [Metric.mem_closedBall, dist_zero_right, DiscChart.toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_le_iff₀ c.hradius]
  simpa [DiscChart.closedSubSource, Metric.mem_closedBall, dist_eq_norm] using hx.2
lemma toFun_mem_ball_of_subSource (c : DiscChart X) {ρ : ℝ} {x : X}
    (hx : x ∈ c.subSource ρ) : c.toFun x ∈ Metric.ball (0 : ℂ) ρ := by
  rw [Metric.mem_ball, dist_zero_right, DiscChart.toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_iff₀ c.hradius]
  simpa [DiscChart.subSource, Metric.mem_ball, dist_eq_norm] using hx.2
lemma invFun_mem_closedSubSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ < 1) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) : c.invFun w ∈ c.closedSubSource ρ := by
  have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hρ1 hw
  have hxs := c.mem_source_of_invFun hw1
  refine ⟨hxs.1, ?_⟩
  have h1 : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have h2 : c.base (c.invFun w) = c.center + (c.radius : ℂ) * w := by
    have hball : c.center + (c.radius : ℂ) * w ∈ Metric.closedBall c.center c.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg c.hradius.le]
      nlinarith [c.hradius]
    exact c.base.right_inv (c.hball hball)
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h2, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg c.hradius.le]
  nlinarith [c.hradius]
lemma invFun_mem_subSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ ≤ 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) ρ) : c.invFun w ∈ c.subSource ρ := by
  have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ1 hw
  have hxs := c.mem_source_of_invFun hw1
  refine ⟨hxs.1, ?_⟩
  have h1 : ‖w‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h2 : c.base (c.invFun w) = c.center + (c.radius : ℂ) * w := by
    have hball : c.center + (c.radius : ℂ) * w ∈ Metric.closedBall c.center c.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg c.hradius.le]
      nlinarith [c.hradius]
    exact c.base.right_inv (c.hball hball)
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, h2, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg c.hradius.le]
  nlinarith [c.hradius]
lemma closedSubSource_mono (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.closedSubSource ρ₁ ⊆ c.closedSubSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2⟩
lemma subSource_mono (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.subSource ρ₁ ⊆ c.subSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2⟩
lemma subSource_subset_closedSubSource (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.subSource ρ₁ ⊆ c.closedSubSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2)⟩
lemma mem_subSource_of_toFun_eq_zero (c : DiscChart X) {ρ : ℝ} (hρ : 0 < ρ) {x : X}
    (hx : x ∈ c.source) (h0 : c.toFun x = 0) : x ∈ c.subSource ρ := by
  refine ⟨hx.1, ?_⟩
  have hbc : c.base x = c.center := by
    have h1 : (c.base x - c.center) / (c.radius : ℂ) = 0 := h0
    have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hr)
  rw [Set.mem_preimage, hbc]; exact Metric.mem_ball_self (mul_pos hρ c.hradius)
end MalBasic
section MalSurf
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
lemma exists_finite_disc_family (A : HoloAtlas X) {K U : Set X} (hK : IsCompact K) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ (M : ℕ) (c : Fin M → DiscChart X) (idx : Fin M → A.ι),
      (∀ m, (c m).source ⊆ (A.chart (idx m)).source) ∧
      (∀ m, (c m).closedSubSource (3 / 4) ⊆ U) ∧
      K ⊆ ⋃ m : Fin M, (c m).subSource (1 / 4) := by
  have hpt : ∀ x ∈ K, ∃ (i : A.ι) (c : DiscChart X), x ∈ c.subSource (1 / 4) ∧
      c.source ⊆ (A.chart i).source ∧ c.closedSubSource (3 / 4) ⊆ U := fun x hx => by
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨c, hxc, hc0, hcl⟩ := exists_discChart_subset (hUo.inter (A.chart i).isOpen_source) ⟨hKU hx, hxi⟩
    refine ⟨i, c, mem_subSource_of_toFun_eq_zero c (by norm_num) hxc hc0,
      subset_closure.trans (hcl.trans inter_subset_right),
      (closedSubSource_subset_source c (by norm_num)).trans (subset_closure.trans (hcl.trans inter_subset_left))⟩
  choose i_x c_x hx_in hx_i hx_U using fun x : K => hpt x.1 x.2
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => (c_x x).subSource (1 / 4))
    (fun x => (c_x x).isOpen_subSource (1 / 4)) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in ⟨x, hx⟩⟩)
  let e := F.equivFin
  refine ⟨F.card, fun m => c_x (e.symm m).1, fun m => i_x (e.symm m).1,
    fun m => hx_i (e.symm m).1, fun m => hx_U (e.symm m).1, fun x hx => ?_⟩
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion.mpr ⟨e ⟨y, hyF⟩, by simpa only [Equiv.symm_apply_apply] using hxy⟩
abbrev MalgrangeHyp (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] : Prop :=
  ∀ (A : HoloAtlas X) (r : ℕ) (E : HoloCocycle A r) (α : Form01 E Set.univ),
    ∃ u : SmoothSec E Set.univ,
      ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → (dbarSec isOpen_univ u).val i x = α.val i x
end MalSurf
end MO259966.Malgrange
end
end MalSec
section WeierSec
open Complex MeasureTheory Filter Topology Set Metric Finset
open scoped Manifold ContDiff
namespace MO259966.Weierstrass
noncomputable section
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity MO259966.Malgrange HoloCocycle DiscChart
section Chains
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
lemma rungeHull_empty (hnc : ¬ IsCompact (Set.univ : Set X)) : rungeHull (∅ : Set X) = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]
  rw [← mem_compl_iff, mem_compl_rungeHull_iff]
  refine ⟨mem_compl (notMem_empty x), ?_⟩
  have hcc : connectedComponentIn (∅ : Set X)ᶜ x = Set.univ := by
    rw [compl_empty, connectedComponentIn_univ]
    exact eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ x))
  rw [hcc, closure_univ]; exact hnc
lemma exists_disc_chain_to_outside (hnc : ¬ IsCompact (Set.univ : Set X))
    {K L : Set X} (hKc : IsCompact K) (hKr : rungeHull K = K) (hLc : IsCompact L)
    {p : X} (hp : p ∈ Kᶜ) :
    ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
      1 ≤ T ∧ x 0 = p ∧ x (Fin.last T) ∉ L ∧
      ∀ t : Fin T, closure (d t).source ⊆ Kᶜ ∧
        x t.castSucc ∈ (d t).subSource (1 / 8) ∧
        x t.succ ∈ (d t).subSource (1 / 8) ∧
        x t.castSucc ≠ x t.succ := by
  let L' := L ∪ {p}
  have hL'c : IsCompact L' := hLc.union isCompact_singleton
  let Reach : Set X := { q ∈ Kᶜ | ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
    x 0 = p ∧ x (Fin.last T) = q ∧ ∀ t : Fin T,
      closure (d t).source ⊆ Kᶜ ∧ x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) }
  have hpR : p ∈ Reach := ⟨hp, 0, fun _ => p, fun t => Fin.elim0 t, rfl, rfl, fun t => Fin.elim0 t⟩
  have hstep_append : ∀ {q₁ q₂ : X} (d₀ : DiscChart X),
      closure d₀.source ⊆ Kᶜ → q₁ ∈ d₀.subSource (1 / 8) → q₂ ∈ d₀.subSource (1 / 8) →
      q₁ ∈ Reach → q₂ ∈ Reach := by
    rintro q₁ q₂ d₀ hd₀ hq₁ hq₂ ⟨_, T, x, d, hx0, hxT, hall⟩
    have hq₂K : q₂ ∈ Kᶜ := hd₀ (subset_closure (Malgrange.subSource_subset_source d₀ (by norm_num) hq₂))
    refine ⟨hq₂K, T + 1, Fin.snoc x q₂, Fin.snoc d d₀, ?_, by simp, fun t => ?_⟩
    · simp [Fin.snoc, hx0]
    · refine Fin.lastCases ?_ (fun j => ?_) t
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, hxT, Fin.succ_last]
        exact ⟨hd₀, hq₁, hq₂⟩
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hall j
  have hReach_open : IsOpen Reach := by
    rw [isOpen_iff_mem_nhds]; intro q hq
    obtain ⟨d₀, hqd, hd0, hcl⟩ := exists_discChart_subset hKc.isClosed.isOpen_compl hq.1
    have hq18 := mem_subSource_of_toFun_eq_zero d₀ (by norm_num : (0 : ℝ) < 1 / 8) hqd hd0
    exact Filter.mem_of_superset ((d₀.isOpen_subSource (1 / 8)).mem_nhds hq18) fun q' hq' =>
      hstep_append d₀ hcl hq18 hq' hq
  have hCompl_open : IsOpen (Kᶜ \ Reach) := by
    rw [isOpen_iff_mem_nhds]; intro q ⟨hqK, hqnot⟩
    obtain ⟨d₀, hqd, hd0, hcl⟩ := exists_discChart_subset hKc.isClosed.isOpen_compl hqK
    have hq18 := mem_subSource_of_toFun_eq_zero d₀ (by norm_num : (0 : ℝ) < 1 / 8) hqd hd0
    refine Filter.mem_of_superset ((d₀.isOpen_subSource (1 / 8)).mem_nhds hq18) fun q' hq' => ?_
    refine ⟨hcl (subset_closure (Malgrange.subSource_subset_source d₀ (by norm_num) hq')), fun hq'R =>
      hqnot (hstep_append d₀ hcl hq' hq18 hq'R)⟩
  have hCC_sub : connectedComponentIn Kᶜ p ⊆ Reach := by
    intro q hq; by_contra hqnot
    have hsep := (isPreconnected_connectedComponentIn (F := Kᶜ) (x := p)) Reach (Kᶜ \ Reach)
      hReach_open hCompl_open
      (fun y hy => by by_cases hyR : y ∈ Reach; exact Or.inl hyR; exact Or.inr ⟨connectedComponentIn_subset Kᶜ p hy, hyR⟩)
      ⟨p, mem_connectedComponentIn hp, hpR⟩ ⟨q, hq, ⟨connectedComponentIn_subset Kᶜ p hq, hqnot⟩⟩
    obtain ⟨w, _, hwR, _, hwnot⟩ := hsep; exact hwnot hwR
  have hnot_sub_L' : ¬ (connectedComponentIn Kᶜ p ⊆ L') := by
    intro hsub
    have hcomp : IsCompact (closure (connectedComponentIn Kᶜ p)) :=
      hL'c.of_isClosed_subset isClosed_closure (closure_minimal hsub hL'c.isClosed)
    have hp_cr : p ∈ (rungeHull K)ᶜ := by rwa [hKr]
    exact (mem_compl_rungeHull_iff K p).mp hp_cr |>.2 hcomp
  obtain ⟨q, hqC, hqnotL'⟩ := not_subset.mp hnot_sub_L'
  have hP : ∃ T : ℕ, ∃ (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
      x 0 = p ∧ x (Fin.last T) ∉ L' ∧ ∀ t : Fin T,
        closure (d t).source ⊆ Kᶜ ∧ x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) := by
    obtain ⟨_, T, x, d, hx0, hxT, hall⟩ := hCC_sub hqC
    exact ⟨T, x, d, hx0, hxT.symm ▸ hqnotL', hall⟩
  classical
  let T := Nat.find hP
  obtain ⟨x, d, hx0, hxL', hall⟩ := Nat.find_spec hP
  have hT1 : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    have hlast0 : Fin.last T = (0 : Fin (T + 1)) := by ext; simp [hT0]
    rw [hlast0, hx0] at hxL'
    exact hxL' (Or.inr rfl)
  have hne : ∀ t : Fin T, x t.castSucc ≠ x t.succ := by
    intro t heq
    let T' := T - 1
    have hTT' : T' + 1 = T := Nat.sub_add_cancel hT1
    have ht_lt : t.1 < T := t.2
    let idxX : Fin (T' + 1) → Fin (T + 1) := fun j =>
      if j.1 ≤ t.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    let idxD : Fin T' → Fin T := fun j =>
      if j.1 < t.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    have hex_shorter : ∃ (x' : Fin (T' + 1) → X) (d' : Fin T' → DiscChart X),
        x' 0 = p ∧ x' (Fin.last T') ∉ L' ∧ ∀ s : Fin T',
          closure (d' s).source ⊆ Kᶜ ∧ x' s.castSucc ∈ (d' s).subSource (1 / 8) ∧ x' s.succ ∈ (d' s).subSource (1 / 8) := by
      refine ⟨fun j => x (idxX j), fun s => d (idxD s), ?_, ?_, fun s => ?_⟩
      · simp [idxX, hx0]
      · have hlast : x (idxX (Fin.last T')) = x (Fin.last T) := by
          by_cases hle : T' ≤ t.1
          · have hteq : t.1 = T' := by omega
            have ha : idxX (Fin.last T') = t.castSucc := by
              apply Fin.ext; dsimp only [idxX]
              rw [if_pos (by rw [Fin.val_last]; exact hle)]
              simp only [Fin.val_last, Fin.val_castSucc, hteq]
            have hb : t.succ = Fin.last T := by
              apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; omega
            rw [ha, heq, hb]
          · congr 1; apply Fin.ext; dsimp only [idxX]
            rw [if_neg (by rw [Fin.val_last]; exact hle)]
            simp only [Fin.val_last]; omega
        dsimp only; rw [hlast]; exact hxL'
      · have hs_lt : s.1 < T' := s.2
        dsimp only [idxD]
        by_cases hs : s.1 < t.1
        · rw [if_pos hs]
          have h1 : idxX s.castSucc = (⟨s.1, by omega⟩ : Fin T).castSucc := by
            apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_pos (by omega)]
          have h2 : idxX s.succ = (⟨s.1, by omega⟩ : Fin T).succ := by
            apply Fin.ext; simp only [idxX, Fin.val_succ]; rw [if_pos (by omega)]
          rw [h1, h2]; exact hall ⟨s.1, by omega⟩
        · rw [if_neg hs]
          have h1 : x (idxX s.castSucc) = x (⟨s.1 + 1, by omega⟩ : Fin T).castSucc := by
            by_cases heq_st : s.1 = t.1
            · have ha : idxX s.castSucc = t.castSucc := by
                apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_pos (by omega)]; exact heq_st
              have hb : (⟨s.1 + 1, by omega⟩ : Fin T).castSucc = t.succ := by
                apply Fin.ext; simp [Fin.val_castSucc, Fin.val_succ, heq_st]
              rw [ha, hb, heq]
            · congr 1; apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_neg (by omega)]
          have h2 : idxX s.succ = (⟨s.1 + 1, by omega⟩ : Fin T).succ := by
            apply Fin.ext; simp only [idxX, Fin.val_succ]; rw [if_neg (by omega)]
          rw [h1, h2]; exact hall ⟨s.1 + 1, by omega⟩
    exact Nat.find_min hP (by omega : T' < T) hex_shorter
  exact ⟨T, x, d, hT1, hx0, fun h => hxL' (Or.inl h), fun t => ⟨(hall t).1, (hall t).2.1, (hall t).2.2, hne t⟩⟩
lemma exhaustion_K_mono (ex : RungeExhaustion X) {a b : ℕ} (h : a ≤ b) : ex.K a ⊆ ex.K b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih ((ex.subset_interior_succ _).trans interior_subset)
lemma exists_escaping_chain (hnc : ¬ IsCompact (Set.univ : Set X))
    (ex : RungeExhaustion X) (p : X) (s₀ : ℕ)
    (hp : p ∉ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1))) :
    ∃ (y : ℕ → X) (d : ℕ → DiscChart X),
      y 0 = p ∧
      (∀ t : ℕ, y t ∈ (d t).subSource (1 / 8) ∧ y (t + 1) ∈ (d t).subSource (1 / 8) ∧ y t ≠ y (t + 1)) ∧
      (∀ t : ℕ, closure (d t).source ⊆ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1))ᶜ) ∧
      (∀ N : ℕ, ∃ T_N : ℕ, ∀ t ≥ T_N, closure (d t).source ⊆ (ex.K N)ᶜ) := by
  let Kopt : ℕ → Set X := fun m => if m = 0 then ∅ else ex.K (m - 1)
  have hKopt_c : ∀ m, IsCompact (Kopt m) := fun m => by
    dsimp only [Kopt]; split_ifs; exact isCompact_empty; exact ex.compact _
  have hKopt_r : ∀ m, rungeHull (Kopt m) = Kopt m := fun m => by
    dsimp only [Kopt]; split_ifs; exact rungeHull_empty hnc; exact ex.runge _
  have hKopt_mono : ∀ {a b}, a ≤ b → Kopt a ⊆ Kopt b := by
    intro a b hab
    cases a with
    | zero => dsimp only [Kopt]; simp
    | succ a =>
      have hb : b ≠ 0 := by omega
      dsimp only [Kopt]; rw [if_neg (Nat.succ_ne_zero a), if_neg hb]
      exact exhaustion_K_mono ex (by omega)
  let Stage : ℕ → Type := fun j => { q : X // q ∉ Kopt (s₀ + j) }
  have hseg_ex : ∀ (j : ℕ) (st : Stage j),
      ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
        1 ≤ T ∧ x 0 = st.1 ∧ x (Fin.last T) ∉ Kopt (s₀ + j + 1) ∧
        ∀ t : Fin T, closure (d t).source ⊆ (Kopt (s₀ + j))ᶜ ∧
          x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) ∧
          x t.castSucc ≠ x t.succ := fun j st =>
    exists_disc_chain_to_outside hnc (hKopt_c (s₀ + j)) (hKopt_r (s₀ + j)) (hKopt_c (s₀ + j + 1)) st.2
  let stRec : ∀ j : ℕ, Stage j := Nat.rec ⟨p, hp⟩ fun j st =>
    let T := Classical.choose (hseg_ex j st)
    let x := Classical.choose (Classical.choose_spec (hseg_ex j st))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseg_ex j st)))
    ⟨x (Fin.last T), hspec.2.2.1⟩
  let T_j : ℕ → ℕ := fun j => Classical.choose (hseg_ex j (stRec j))
  let x_j : ∀ j : ℕ, Fin (T_j j + 1) → X := fun j => Classical.choose (Classical.choose_spec (hseg_ex j (stRec j)))
  let d_j : ∀ j : ℕ, Fin (T_j j) → DiscChart X := fun j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hseg_ex j (stRec j))))
  have hspec_j : ∀ j : ℕ, 1 ≤ T_j j ∧ x_j j 0 = (stRec j).1 ∧ x_j j (Fin.last (T_j j)) = (stRec (j + 1)).1 ∧
      ∀ t : Fin (T_j j), closure (d_j j t).source ⊆ (Kopt (s₀ + j))ᶜ ∧
        x_j j t.castSucc ∈ (d_j j t).subSource (1 / 8) ∧
        x_j j t.succ ∈ (d_j j t).subSource (1 / 8) ∧ x_j j t.castSucc ≠ x_j j t.succ := fun j => by
    have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseg_ex j (stRec j))))
    exact ⟨h.1, h.2.1, rfl, h.2.2.2⟩
  let S : ℕ → ℕ := Nat.rec 0 fun j acc => acc + T_j j
  have hS_strict : ∀ j, S j < S (j + 1) := fun j => by
    change S j < S j + T_j j; have := (hspec_j j).1; omega
  have hS_mono : ∀ {a b}, a ≤ b → S a ≤ S b := fun hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hS_strict _).le
  have hS_ge : ∀ j, j ≤ S j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => have := hS_strict j; omega
  have hlocate : ∀ t : ℕ, ∃ j : ℕ, t < S (j + 1) := fun t => ⟨t, lt_of_le_of_lt (hS_ge t) (hS_strict t)⟩
  classical
  let jOf : ℕ → ℕ := fun t => Nat.find (hlocate t)
  have hjOf_lt : ∀ t, t < S (jOf t + 1) := fun t => Nat.find_spec (hlocate t)
  have hjOf_ge : ∀ t, S (jOf t) ≤ t := fun t => by
    cases h : jOf t with
    | zero => simp [S]
    | succ k =>
      have hmin := Nat.find_min (hlocate t) (by omega : k < jOf t)
      omega
  have hjOf_eq : ∀ {t j}, S j ≤ t → t < S (j + 1) → jOf t = j := fun {t j} h1 h2 => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : S (jOf t + 1) ≤ S j := hS_mono (Nat.succ_le_of_lt hlt)
      have := hjOf_lt t; omega
    · have : S (j + 1) ≤ S (jOf t) := hS_mono (Nat.succ_le_of_lt hgt)
      have := hjOf_ge t; omega
  let locIdx : ∀ t : ℕ, Fin (T_j (jOf t)) := fun t =>
    ⟨t - S (jOf t), by have h1 := hjOf_ge t; have h2 := hjOf_lt t; change t < S (jOf t) + T_j (jOf t) at h2; omega⟩
  let y : ℕ → X := fun t => x_j (jOf t) (locIdx t).castSucc
  let d : ℕ → DiscChart X := fun t => d_j (jOf t) (locIdx t)
  refine ⟨y, d, ?_, fun t => ?_, fun t => ?_, fun N => ?_⟩
  · have hj0 : jOf 0 = 0 := hjOf_eq (by simp [S]) (by have := hS_strict 0; simp [S] at this ⊢; exact this)
    have hloc0 : (locIdx 0).castSucc = (0 : Fin (T_j (jOf 0) + 1)) := by ext; simp [locIdx, hj0, S]
    dsimp only [y]; rw [hloc0, (hspec_j _).2.1, hj0]; rfl
  · have ht_spec := (hspec_j (jOf t)).2.2.2 (locIdx t)
    have hy_succ : y (t + 1) = x_j (jOf t) (locIdx t).succ := by
      by_cases hlt : t + 1 < S (jOf t + 1)
      · have hj1 : jOf (t + 1) = jOf t := hjOf_eq ((hjOf_ge t).trans (Nat.le_succ t)) hlt
        dsimp only [y]
        have hidx : ∀ (a b : ℕ), a = b → ∀ (ia : Fin (T_j a + 1)) (ib : Fin (T_j b + 1)),
            ia.1 = ib.1 → x_j a ia = x_j b ib := by
          rintro a _ rfl ia ib hval; exact congrArg (x_j a) (Fin.ext hval)
        exact hidx (jOf (t + 1)) (jOf t) hj1 (locIdx (t + 1)).castSucc (locIdx t).succ (by
          simp only [locIdx, Fin.val_castSucc, Fin.val_succ, hj1]; have := hjOf_ge t; omega)
      · have heq : t + 1 = S (jOf t + 1) := by have := hjOf_lt t; omega
        have hj1 : jOf (t + 1) = jOf t + 1 := hjOf_eq heq.ge (heq ▸ hS_strict (jOf t + 1))
        have hloc_end : (locIdx t).succ = Fin.last (T_j (jOf t)) := by
          apply Fin.ext; simp only [locIdx, Fin.val_succ, Fin.val_last]
          have h1 := hjOf_ge t; change t + 1 = S (jOf t) + T_j (jOf t) at heq; omega
        have hloc_start : (locIdx (t + 1)).castSucc = 0 := by
          apply Fin.ext; simp only [locIdx, Fin.val_castSucc, Fin.val_zero]; rw [hj1, heq, Nat.sub_self]
        dsimp only [y]; rw [hloc_start, hloc_end, (hspec_j (jOf (t + 1))).2.1, hj1, (hspec_j (jOf t)).2.2.1]
    rw [hy_succ]; exact ⟨ht_spec.2.1, ht_spec.2.2.1, ht_spec.2.2.2⟩
  · exact ((hspec_j (jOf t)).2.2.2 (locIdx t)).1.trans (compl_subset_compl.mpr (hKopt_mono (Nat.le_add_right s₀ _)))
  · refine ⟨S (N + 1), fun t ht => ?_⟩
    have hj_ge : N + 1 ≤ jOf t := by
      by_contra hlt; push Not at hlt
      have : S (jOf t + 1) ≤ S (N + 1) := hS_mono hlt
      have := hjOf_lt t; omega
    have hKsub : ex.K N ⊆ Kopt (s₀ + jOf t) := by
      have : Kopt (N + 1) = ex.K N := by simp [Kopt]
      rw [← this]; exact hKopt_mono (by omega)
    exact ((hspec_j (jOf t)).2.2.2 (locIdx t)).1.trans (compl_subset_compl.mpr hKsub)
end Chains
section Dipole
lemma dbar_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  have hf_exp := (Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hf_exp.comp z hf.hasFDerivAt
  unfold dbar
  have hfcomp : (fun w => Complex.exp (f w)) = Complex.exp ∘ f := rfl
  rw [hfcomp, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring
lemma dbar_pow {f : ℂ → ℂ} {z : ℂ} (n : ℕ) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => f w ^ n) z = (n : ℂ) * f z ^ (n - 1) * dbar f z := by
  induction n with
  | zero => simp [dbar_const]
  | succ n ih =>
    have hpow : (fun w => f w ^ (n + 1)) = fun w => f w ^ n * f w := by ext w; rw [pow_succ]
    have hfn : DifferentiableAt ℝ (fun w => f w ^ n) z := hf.pow n
    rw [hpow, dbar_mul hfn hf, ih]
    cases n with
    | zero => simp
    | succ n => push_cast; simp [pow_succ]; ring
lemma dbar_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    dbar (fun w => ∏ i ∈ s, f i w) z = (∏ i ∈ s, f i z) * ∑ i ∈ s, dbar (f i) z / f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dbar_const]
  | insert a s ha ih =>
    have hprod_eq : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w := by
      ext w; exact Finset.prod_insert ha
    have hda : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℝ (fun w => ∏ i ∈ s, f i w) z := by
      have hf' : ∀ i ∈ s, DifferentiableAt ℝ (f i) z := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hprod_eq hda hf hne
      induction s using Finset.induction_on with
      | empty => simpa using differentiableAt_const (1 : ℂ)
      | insert b t hb iht =>
        have h1 : (fun w => ∏ i ∈ insert b t, f i w) = fun w => f b w * ∏ i ∈ t, f i w := by
          ext w; exact Finset.prod_insert hb
        rw [h1]
        exact (hf' b (Finset.mem_insert_self b t)).mul (iht fun i hi => hf' i (Finset.mem_insert_of_mem hi))
    rw [hprod_eq, dbar_mul hda hds, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha, Finset.sum_insert ha]
    have hne_a : f a z ≠ 0 := hne a (Finset.mem_insert_self a s)
    field_simp [hne_a]
lemma dipole_quot_mem_slitPlane {z₀ z₁ z : ℂ} (h0 : ‖z₀‖ < 1 / 8) (h1 : ‖z₁‖ < 1 / 8) (hz : 3 / 8 ≤ ‖z‖) :
    (z - z₀) / (z - z₁) ∈ Complex.slitPlane := by
  have hden_lb : (1 / 4 : ℝ) < ‖z - z₁‖ := by
    have := norm_sub_norm_le z z₁; linarith
  have hden_ne : z - z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum_ub : ‖z₁ - z₀‖ < 1 / 4 := by
    have := norm_sub_le z₁ z₀; linarith
  have hq : (z - z₀) / (z - z₁) = 1 + (z₁ - z₀) / (z - z₁) := by
    field_simp [hden_ne]; ring
  have hnorm_lt : ‖(z₁ - z₀) / (z - z₁)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]; linarith
  rw [Complex.mem_slitPlane_iff]; left
  rw [hq, Complex.add_re, Complex.one_re]
  have hre : -‖(z₁ - z₀) / (z - z₁)‖ ≤ ((z₁ - z₀) / (z - z₁)).re := neg_le_of_neg_le (by
    have := Complex.abs_re_le_norm ((z₁ - z₀) / (z - z₁))
    exact (neg_le_abs _).trans this)
  linarith
lemma exists_local_dipole {χ₀ : ℂ → ℝ} {V₀ : Set ℂ} (hV₀o : IsOpen V₀)
    (hcb_V₀ : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ V₀) (hχ₀_cd : ContDiff ℝ ∞ χ₀)
    (hχ₀_supp : HasCompactSupport χ₀) (hχ₀_sub : tsupport χ₀ ⊆ Metric.ball (0 : ℂ) (3 / 4))
    (hχ₀_one : ∀ z ∈ V₀, χ₀ z = 1)
    {z₀ z₁ : ℂ} (h0 : ‖z₀‖ < 1 / 8) (h1 : ‖z₁‖ < 1 / 8) (hne : z₀ ≠ z₁) :
    ∃ (φ β : ℂ → ℂ),
      (∀ z, z ∉ Metric.ball (0 : ℂ) (3 / 4) → φ z = 1 ∧ β z = 0) ∧
      ContDiff ℝ ∞ β ∧
      tsupport β ⊆ Metric.ball (0 : ℂ) (3 / 4) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), φ z = (z - z₀) / (z - z₁) ∧ β z = 0) ∧
      (∀ z, z ≠ z₀ → z ≠ z₁ → φ z ≠ 0 ∧ ContDiffAt ℝ ∞ φ z ∧ dbar φ z = φ z * β z) := by
  let L : ℂ → ℂ := fun z => (χ₀ z : ℂ) * Complex.log ((z - z₀) / (z - z₁))
  let φ : ℂ → ℂ := fun z => if ‖z‖ < 1 / 2 then (z - z₀) / (z - z₁) else Complex.exp (L z)
  let β : ℂ → ℂ := fun z => if 3 / 8 < ‖z‖ then dbar L z else 0
  have hlog_hol : ∀ z : ℂ, 3 / 8 < ‖z‖ → DifferentiableAt ℂ (fun w => Complex.log ((w - z₀) / (w - z₁))) z := fun z hz => by
    have hden : z - z₁ ≠ 0 := by
      have := norm_sub_norm_le z z₁; exact norm_pos_iff.mp (by linarith)
    have hq_d : DifferentiableAt ℂ (fun w => (w - z₀) / (w - z₁)) z :=
      (differentiableAt_id.sub (differentiableAt_const z₀)).div
        (differentiableAt_id.sub (differentiableAt_const z₁)) hden
    exact (Complex.differentiableAt_log (dipole_quot_mem_slitPlane h0 h1 hz.le)).comp z hq_d
  have hL_cd : ∀ z : ℂ, 3 / 8 < ‖z‖ → ContDiffAt ℝ ∞ L z := fun z hz => by
    have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hlog_on : DifferentiableOn ℂ (fun w => Complex.log ((w - z₀) / (w - z₁))) {w : ℂ | 3 / 8 < ‖w‖} :=
      fun w hw => (hlog_hol w hw).differentiableWithinAt
    have hlog_cd : ContDiffAt ℝ ∞ (fun w => Complex.log ((w - z₀) / (w - z₁))) z :=
      (((hlog_on.analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hz)
    exact (Complex.ofRealCLM.contDiff.comp hχ₀_cd).contDiffAt.mul hlog_cd
  have hβ_zero_V₀ : ∀ z ∈ V₀, β z = 0 := fun z hzV => by
    dsimp only [β]; split_ifs with hnorm
    · have hev : L =ᶠ[𝓝 z] fun w => Complex.log ((w - z₀) / (w - z₁)) := by
        filter_upwards [hV₀o.mem_nhds hzV] with w hw; simp [L, hχ₀_one w hw]
      rw [dbar_congr_nhds hev, dbar_eq_zero_of_differentiableAt (hlog_hol z hnorm)]
    · rfl
  have hβ_zero_out : ∀ z, z ∉ tsupport χ₀ → β z = 0 := fun z hz => by
    dsimp only [β]; split_ifs with hnorm
    · have hev : L =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hz] with w hw
        simp [L, image_eq_zero_of_notMem_tsupport hw]
      rw [dbar_congr_nhds hev, dbar_const]
    · rfl
  have hφ_eq_exp : ∀ z : ℂ, 3 / 8 < ‖z‖ → φ z = Complex.exp (L z) := fun z hz => by
    dsimp only [φ]; split_ifs with h12
    · have hzV : z ∈ V₀ := hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h12.le))
      have hslit := dipole_quot_mem_slitPlane h0 h1 hz.le
      have hne0 : (z - z₀) / (z - z₁) ≠ 0 := Complex.slitPlane_ne_zero hslit
      simp [L, hχ₀_one z hzV, Complex.exp_log hne0]
    · rfl
  refine ⟨φ, β, fun z hz => ?_, ?_, ?_, fun z hz => ?_, fun z hz0 hz1 => ?_⟩
  · have hz_ts : z ∉ tsupport χ₀ := fun h => hz (hχ₀_sub h)
    have hnorm : (3 / 4 : ℝ) ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt; exact hz (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
    have h12 : ¬ ‖z‖ < 1 / 2 := by linarith
    refine ⟨?_, hβ_zero_out z hz_ts⟩
    dsimp only [φ]; rw [if_neg h12]
    simp [L, image_eq_zero_of_notMem_tsupport hz_ts]
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hnorm : 3 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : β =ᶠ[𝓝 z] dbar L := by
        filter_upwards [hO.mem_nhds hnorm] with w hw; simp [β, hw]
      have hL_on : ContDiffOn ℝ ∞ L {w : ℂ | 3 / 8 < ‖w‖} := fun w hw => (hL_cd w hw).contDiffWithinAt
      have hdbar_cd : ContDiffOn ℝ ∞ (dbar L) {w : ℂ | 3 / 8 < ‖w‖} := by
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ L) {w : ℂ | 3 / 8 < ‖w‖} :=
          hL_on.fderiv_of_isOpen hO (m := ∞) (by simp)
        have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
        have h2 := (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
        exact (contDiffOn_const (c := (1 / 2 : ℂ))).mul (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))
      exact (hdbar_cd.contDiffAt (hO.mem_nhds hnorm)).congr_of_eventuallyEq hev
    · have hzV : z ∈ V₀ := hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hev : β =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hV₀o.mem_nhds hzV] with w hw; exact hβ_zero_V₀ w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ₀) |>.trans hχ₀_sub
    by_contra hnot; exact hz (hβ_zero_out z hnot)
  · have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact ⟨by simp only [φ, if_pos hnorm], hβ_zero_V₀ z (hcb_V₀ (Metric.ball_subset_closedBall hz))⟩
  · by_cases hnorm : 3 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : φ =ᶠ[𝓝 z] fun w => Complex.exp (L w) := by
        filter_upwards [hO.mem_nhds hnorm] with w hw; exact hφ_eq_exp w hw
      have hcd : ContDiffAt ℝ ∞ (fun w => Complex.exp (L w)) z :=
        ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).contDiffAt.comp z (hL_cd z hnorm)
      refine ⟨by rw [hφ_eq_exp z hnorm]; exact Complex.exp_ne_zero _, hcd.congr_of_eventuallyEq hev, ?_⟩
      rw [dbar_congr_nhds hev, dbar_exp ((hL_cd z hnorm).differentiableAt (by simp)), hφ_eq_exp z hnorm]
      simp [β, hnorm]
    · have h12 : ‖z‖ < 1 / 2 := by linarith
      have hO : IsOpen (Metric.ball (0 : ℂ) (1 / 2) \ {z₁}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hzO : z ∈ Metric.ball (0 : ℂ) (1 / 2) \ {z₁} :=
        ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h12), hz1⟩
      have hev : φ =ᶠ[𝓝 z] fun w => (w - z₀) / (w - z₁) := by
        filter_upwards [hO.mem_nhds hzO] with w hw
        have hw12 : ‖w‖ < 1 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hw.1
        simp only [φ, if_pos hw12]
      have hq_hol : DifferentiableOn ℂ (fun w => (w - z₀) / (w - z₁)) (Metric.ball (0 : ℂ) (1 / 2) \ {z₁}) :=
        fun w hw => ((differentiableAt_id.sub (differentiableAt_const z₀)).div
          (differentiableAt_id.sub (differentiableAt_const z₁)) (sub_ne_zero.mpr hw.2)).differentiableWithinAt
      have hcd : ContDiffAt ℝ ∞ (fun w => (w - z₀) / (w - z₁)) z :=
        (((hq_hol.analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hzO)
      have hne0 : (z - z₀) / (z - z₁) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz0) (sub_ne_zero.mpr hz1)
      refine ⟨by rw [show φ z = (z - z₀) / (z - z₁) from if_pos h12]; exact hne0, hcd.congr_of_eventuallyEq hev, ?_⟩
      rw [dbar_congr_nhds hev, dbar_eq_zero_of_differentiableAt (hq_hol.differentiableAt (hO.mem_nhds hzO)),
        hβ_zero_V₀ z (hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))), mul_zero]
end Dipole
section WeierstrassMain
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
theorem weierstrass_theorem (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    (A : HoloAtlas X) (Z : Set X) (hZ_fin : ∀ K : Set X, IsCompact K → (Z ∩ K).Finite)
    (m : X → ℕ) (hm_pos : ∀ p ∈ Z, 0 < m p) :
    ∃ h : X → ℂ,
      (∀ i : A.ι, DifferentiableOn ℂ (fun z => h ((A.chart i).invFun z)) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ x ∉ Z, h x ≠ 0) ∧
      (∀ p ∈ Z, ∀ i : A.ι, p ∈ (A.chart i).source →
        ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ((A.chart i).toFun p) ∧ g ((A.chart i).toFun p) ≠ 0 ∧
          (fun w => h ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun p)]
            fun w => (w - (A.chart i).toFun p) ^ (m p) * g w) := by
  classical
  obtain ⟨ex⟩ := exists_rungeExhaustion (X := X)
  obtain ⟨χ₀, V₀, hV₀o, hcb_V₀, hχ₀_cd, hχ₀_supp, hχ₀_sub, hχ₀_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  have hchain : ∀ p : Z, ∃ (y : ℕ → X) (d : ℕ → DiscChart X),
      y 0 = p.1 ∧
      (∀ t : ℕ, y t ∈ (d t).subSource (1 / 8) ∧ y (t + 1) ∈ (d t).subSource (1 / 8) ∧ y t ≠ y (t + 1)) ∧
      (∀ N : ℕ, p.1 ∉ ex.K N → ∀ t : ℕ, closure (d t).source ⊆ (ex.K N)ᶜ) ∧
      (∀ N : ℕ, ∃ T_N : ℕ, ∀ t ≥ T_N, closure (d t).source ⊆ (ex.K N)ᶜ) := fun p => by
    have hex_p : ∃ n : ℕ, p.1 ∈ ex.K n := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ p.1)
    let s₀ := Nat.find hex_p
    have hp_not : p.1 ∉ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1)) := by
      split_ifs with h0
      · exact notMem_empty _
      · exact Nat.find_min hex_p (by omega : s₀ - 1 < s₀)
    obtain ⟨y, d, hy0, hstep, hbase, hesc⟩ := exists_escaping_chain hnc ex p.1 s₀ hp_not
    refine ⟨y, d, hy0, hstep, fun N hpN t => ?_, hesc⟩
    have hs_ge : N + 1 ≤ s₀ := by
      by_contra hlt; push Not at hlt
      exact hpN (exhaustion_K_mono ex (by omega : s₀ ≤ N) (Nat.find_spec hex_p))
    have hKsub : ex.K N ⊆ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1)) := by
      rw [if_neg (by omega : s₀ ≠ 0)]
      exact exhaustion_K_mono ex (by omega : N ≤ s₀ - 1)
    exact (hbase t).trans (compl_subset_compl.mpr hKsub)
  choose y d hy0 hstep hbase hesc using hchain
  have hloc_fin : ∀ N : ℕ, { pt : Z × ℕ | (closure (d pt.1 pt.2).source ∩ ex.K N).Nonempty }.Finite := fun N => by
    have hZN_fin : { p : Z | p.1 ∈ ex.K N }.Finite := by
      have h1 := (hZ_fin (ex.K N) (ex.compact N)).preimage (f := (Subtype.val : Z → X)) Subtype.val_injective.injOn
      exact h1.subset fun p hp => ⟨p.2, hp⟩
    let T_of : Z → ℕ := fun p => Classical.choose (hesc p N)
    have hsub : { pt : Z × ℕ | (closure (d pt.1 pt.2).source ∩ ex.K N).Nonempty } ⊆
        ⋃ p ∈ { p : Z | p.1 ∈ ex.K N }, ({p} : Set Z) ×ˢ (Finset.range (T_of p) : Set ℕ) := by
      rintro ⟨p, t⟩ ⟨x, hxd, hxK⟩
      have hpK : p.1 ∈ ex.K N := by
        by_contra hpN; exact hbase p N hpN t hxd hxK
      have ht_lt : t < T_of p := by
        by_contra hge; push Not at hge
        exact Classical.choose_spec (hesc p N) t hge hxd hxK
      exact mem_biUnion hpK ⟨rfl, Finset.mem_range.mpr ht_lt⟩
    exact (hZN_fin.biUnion fun p _ => (finite_singleton p).prod (Finset.finite_toSet _)).subset hsub
  have hdip : ∀ pt : Z × ℕ, ∃ (φ β : ℂ → ℂ),
      (∀ z, z ∉ Metric.ball (0 : ℂ) (3 / 4) → φ z = 1 ∧ β z = 0) ∧
      ContDiff ℝ ∞ β ∧
      tsupport β ⊆ Metric.ball (0 : ℂ) (3 / 4) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), φ z = (z - (d pt.1 pt.2).toFun (y pt.1 pt.2)) /
        (z - (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))) ∧ β z = 0) ∧
      (∀ z, z ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) → z ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) →
        φ z ≠ 0 ∧ ContDiffAt ℝ ∞ φ z ∧ dbar φ z = φ z * β z) := fun pt => by
    have hs := hstep pt.1 pt.2
    have h0 : ‖(d pt.1 pt.2).toFun (y pt.1 pt.2)‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_zero_right] using toFun_mem_ball_of_subSource (d pt.1 pt.2) hs.1
    have h1 : ‖(d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_zero_right] using toFun_mem_ball_of_subSource (d pt.1 pt.2) hs.2.1
    have hne : (d pt.1 pt.2).toFun (y pt.1 pt.2) ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun heq =>
      hs.2.2 (by
        have := congrArg (d pt.1 pt.2).invFun heq
        rwa [(d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) hs.1),
          (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) hs.2.1)] at this)
    exact exists_local_dipole hV₀o hcb_V₀ hχ₀_cd hχ₀_supp hχ₀_sub hχ₀_one h0 h1 hne
  choose φ_loc β_loc hdip_out hdip_cd hdip_ts hdip_in hdip_dbar using hdip
  let φ_X : Z × ℕ → X → ℂ := fun pt x =>
    if x ∈ (d pt.1 pt.2).source then φ_loc pt ((d pt.1 pt.2).toFun x) else 1
  let α_term : Z × ℕ → A.ι → X → ℂ := fun pt i x =>
    if x ∈ (d pt.1 pt.2).source ∧ x ∈ (A.chart i).source then
      (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ((A.chart i).toFun x)) *
        β_loc pt ((d pt.1 pt.2).toFun x)
    else 0
  have hα_term_cd : ∀ (pt : Z × ℕ) (i : A.ι),
      ContDiffOn ℝ ∞ (fun w => α_term pt i ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun pt i => by
    intro w hw
    have hxs := (A.chart i).mem_source_of_invFun hw
    let x := (A.chart i).invFun w
    by_cases hxd : x ∈ (d pt.1 pt.2).source
    · have hO := isOpen_transDom (A.chart i) (d pt.1 pt.2)
      have hwO : w ∈ transDom (A.chart i) (d pt.1 pt.2) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (d pt.1 pt.2) hxs hxd
      have hev : (fun ζ => α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ =>
          (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ζ) *
            β_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ) := by
        filter_upwards [hO.mem_nhds hwO] with ζ hζ
        rcases hζ with ⟨q, ⟨hqd, hqi⟩, rfl⟩
        simp [α_term, (A.chart i).left_inv hqi, hqd, hqi, transMap_eq _ _ hqi]
      have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) (d pt.1 pt.2)) w :=
        ((((transMap_differentiableOn _ _).analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hwO)
      have hder_cd : ContDiffAt ℝ ∞ (fun ζ => star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ζ)) w :=
        Complex.conjCLE.contDiff.contDiffAt.comp _
          (((((transMap_differentiableOn _ _).analyticOnNhd hO).deriv.contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hwO))
      exact (((contDiffAt_const.mul hder_cd).mul ((hdip_cd pt).contDiffAt.comp _ htr_cd)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
      have hxnotK : x ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hxd (closedSubSource_subset_source _ (by norm_num) h)
      have hO := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
      have hev : (fun ζ => α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hO.mem_nhds ⟨x, ⟨hxnotK, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqK, hqi⟩, rfl⟩
        simp only [α_term, (A.chart i).left_inv hqi]
        split_ifs with hq
        · have hnot34 : (d pt.1 pt.2).toFun q ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
            hqK (subSource_subset_closedSubSource _ le_rfl (by
              have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
              rwa [(d pt.1 pt.2).left_inv hq.1] at this))
          rw [(hdip_out pt _ hnot34).2, mul_zero]
        · rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hα_term_compat : ∀ (pt : Z × ℕ) (i j : A.ι) (x : X), x ∈ (A.chart i).source → x ∈ (A.chart j).source →
      α_term pt i x = star (deriv (transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x)) * α_term pt j x := by
    intro pt i j x hxi hxj
    dsimp only [α_term]
    by_cases hxd : x ∈ (d pt.1 pt.2).source
    · rw [if_pos ⟨hxd, hxi⟩, if_pos ⟨hxd, hxj⟩]
      have hch := transMap_deriv_comp (A.chart i) (A.chart j) (d pt.1 pt.2) hxi hxj hxd
      rw [hch, star_mul]; ring
    · rw [if_neg (fun h => hxd h.1), if_neg (fun h => hxd h.1), mul_zero]
  let α : Form01 (HoloCocycle.trivial A) Set.univ :=
    { val := fun i x _ => ∑' pt : Z × ℕ, α_term pt i x
      smooth := fun i a => by
        intro w hw
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
          rcases hw with ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
        let x := (A.chart i).invFun w
        have hxs := (A.chart i).mem_source_of_invFun hw_ball
        obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
        let O := interior (ex.K (N + 1)) ∩ (A.chart i).source
        have hOo : IsOpen O := isOpen_interior.inter (A.chart i).isOpen_source
        have hxO : x ∈ O := ⟨ex.subset_interior_succ N hN, hxs⟩
        let F : Finset (Z × ℕ) := (hloc_fin (N + 1)).toFinset
        have hev : (fun ζ => ∑' pt : Z × ℕ, α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w]
            fun ζ => ∑ pt ∈ F, α_term pt i ((A.chart i).invFun ζ) := by
          filter_upwards [((A.chart i).toFun_image_open hOo).mem_nhds ⟨x, ⟨hxO, hxs⟩, (A.chart i).right_inv hw_ball⟩] with ζ hζ
          rcases hζ with ⟨q, ⟨⟨hq_int, hqi⟩, _⟩, rfl⟩
          rw [(A.chart i).left_inv hqi]
          refine tsum_eq_sum fun pt hptF => ?_
          have hnot_d : q ∉ (d pt.1 pt.2).source := fun hqd =>
            hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨q, subset_closure hqd, interior_subset hq_int⟩)
          simp [α_term, hnot_d]
        have hsum_cd : ContDiffAt ℝ ∞ (fun ζ => ∑ pt ∈ F, α_term pt i ((A.chart i).invFun ζ)) w :=
          ContDiffAt.sum fun pt _ => (hα_term_cd pt i).contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)
        exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
      compat := fun i j x _ hxi hxj => by
        obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
        let F : Finset (Z × ℕ) := (hloc_fin N).toFinset
        have h0_out : ∀ (k : A.ι) (pt : Z × ℕ), pt ∉ F → α_term pt k x = 0 := fun k pt hpt => by
          have hnot : x ∉ (d pt.1 pt.2).source := fun hxd =>
            hpt ((hloc_fin N).mem_toFinset.mpr ⟨x, subset_closure hxd, hN⟩)
          simp [α_term, hnot]
        ext a; simp only [HoloCocycle.trivial, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        rw [tsum_eq_sum (h0_out i), tsum_eq_sum (h0_out j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun pt _ => hα_term_compat pt i j x hxi hxj }
  obtain ⟨u, hu_dbar⟩ := hMal A 1 (HoloCocycle.trivial A) α
  let u_fn : X → ℂ := fun x => u.val (A.cover x).choose x 0
  have hu_eq : ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → u_fn x = u.val i x 0 := fun i x hxi => by
    have hc := u.compat (A.cover x).choose i x (mem_univ x) (A.cover x).choose_spec hxi
    simpa [HoloCocycle.trivial, u_fn] using congrFun hc 0
  let h₀ : X → ℂ := fun x => Complex.exp (-u_fn x) * ∏' pt : Z × ℕ, (φ_X pt x) ^ (m pt.1.1)
  have hloc_factor : ∀ (i : A.ι) (x₀ : X), x₀ ∈ (A.chart i).source →
      ∃ (δ : ℝ) (L : ℂ), 0 < δ ∧ Metric.ball ((A.chart i).toFun x₀) δ ⊆ Metric.ball (0 : ℂ) 1 ∧
        L ≠ 0 ∧
        DifferentiableOn ℂ (fun w => h₀ ((A.chart i).invFun w)) (Metric.ball ((A.chart i).toFun x₀) δ \ {(A.chart i).toFun x₀}) ∧
        Tendsto (fun w => h₀ ((A.chart i).invFun w) / (w - (A.chart i).toFun x₀) ^ (if x₀ ∈ Z then m x₀ else 0))
          (𝓝[≠] ((A.chart i).toFun x₀)) (𝓝 L) := by
    intro i x₀ hxi₀
    let w₀ := (A.chart i).toFun x₀
    obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x₀)
    let O₀ := interior (ex.K (N + 1)) ∩ (A.chart i).source
    have hO₀o : IsOpen O₀ := isOpen_interior.inter (A.chart i).isOpen_source
    have hx₀O : x₀ ∈ O₀ := ⟨ex.subset_interior_succ N hN, hxi₀⟩
    let F : Finset (Z × ℕ) := (hloc_fin (N + 1)).toFinset
    let badPts : Set X := ⋃ pt ∈ (F : Set (Z × ℕ)), ({y pt.1 pt.2, y pt.1 (pt.2 + 1)} : Set X) \ {x₀}
    have hbad_fin : badPts.Finite :=
      F.finite_toSet.biUnion fun pt _ => ((finite_singleton _).union (finite_singleton _)).diff
    have hx₀_not_bad : x₀ ∉ badPts := by
      simp [badPts]
    let O := O₀ \ badPts
    have hOo : IsOpen O := hO₀o.sdiff hbad_fin.isClosed
    have hx₀O' : x₀ ∈ O := ⟨hx₀O, hx₀_not_bad⟩
    have hO_im : IsOpen ((A.chart i).toFun '' (O ∩ (A.chart i).source)) := (A.chart i).toFun_image_open hOo
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hO_im w₀ ⟨x₀, ⟨hx₀O', hxi₀⟩, rfl⟩
    have hδ_ball : Metric.ball w₀ δ ⊆ Metric.ball (0 : ℂ) 1 := hδ_sub.trans (by
      rintro _ ⟨q, ⟨_, hqi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hqi)
    have hout_F : ∀ w ∈ Metric.ball w₀ δ, ∀ pt : Z × ℕ, pt ∉ F →
        (A.chart i).invFun w ∉ (d pt.1 pt.2).source ∧ φ_X pt ((A.chart i).invFun w) = 1 ∧ α_term pt i ((A.chart i).invFun w) = 0 := by
      intro w hw pt hptF
      rcases hδ_sub hw with ⟨q, ⟨⟨⟨hq_int, _⟩, _⟩, hqi⟩, hqw⟩
      have hqeq : (A.chart i).invFun w = q := by rw [← hqw, (A.chart i).left_inv hqi]
      have hnot : q ∉ (d pt.1 pt.2).source := fun hqd =>
        hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨q, subset_closure hqd, interior_subset hq_int⟩)
      rw [hqeq]; exact ⟨hnot, by simp [φ_X, hnot], by simp [α_term, hnot]⟩
    have hno_node : ∀ w ∈ Metric.ball w₀ δ \ {w₀}, ∀ pt ∈ F,
        (A.chart i).invFun w ≠ y pt.1 pt.2 ∧ (A.chart i).invFun w ≠ y pt.1 (pt.2 + 1) := by
      intro w ⟨hw, hwne⟩ pt hptF
      rcases hδ_sub hw with ⟨q, ⟨⟨_, hqnb⟩, hqi⟩, hqw⟩
      have hqeq : (A.chart i).invFun w = q := by rw [← hqw, (A.chart i).left_inv hqi]
      have hqne : q ≠ x₀ := fun h => hwne (by rw [← hqw, h]; rfl)
      rw [hqeq]
      exact ⟨fun h => hqnb (mem_biUnion hptF ⟨Or.inl h, hqne⟩),
             fun h => hqnb (mem_biUnion hptF ⟨Or.inr h, hqne⟩)⟩
    have hhol_punct : DifferentiableOn ℂ (fun w => h₀ ((A.chart i).invFun w)) (Metric.ball w₀ δ \ {w₀}) := by
      intro w hw
      have hwO : w ∈ Metric.ball w₀ δ \ {w₀} := hw
      have hOp : IsOpen (Metric.ball w₀ δ \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hprod_eq : (fun ζ => h₀ ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ =>
          Complex.exp (-u.val i ((A.chart i).invFun ζ) 0) * ∏ pt ∈ F, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1) := by
        filter_upwards [hOp.mem_nhds hwO] with ζ hζ
        dsimp only [h₀]
        rw [hu_eq i _ ((A.chart i).mem_source_of_invFun (hδ_ball hζ.1)),
          tprod_eq_prod (fun pt hptF => by rw [(hout_F ζ hζ.1 pt hptF).2.1, one_pow])]
      have hfac : ∀ pt ∈ F,
          φ_X pt ((A.chart i).invFun w) ≠ 0 ∧
          DifferentiableAt ℝ (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w ∧
          dbar (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w =
            (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) * α_term pt i ((A.chart i).invFun w) := by
        intro pt hptF
        let q := (A.chart i).invFun w
        have hqi := (A.chart i).mem_source_of_invFun (hδ_ball hwO.1)
        by_cases hqd : q ∈ (d pt.1 pt.2).source
        · have hTd := isOpen_transDom (A.chart i) (d pt.1 pt.2)
          have hwT : w ∈ transDom (A.chart i) (d pt.1 pt.2) := by
            simpa [(A.chart i).right_inv (hδ_ball hwO.1)] using mem_transDom_of_mem (A.chart i) (d pt.1 pt.2) hqi hqd
          have hne01 := hno_node w hwO pt hptF
          have hz_ne0 : (d pt.1 pt.2).toFun q ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) := fun h =>
            hne01.1 (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hqd,
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this)
          have hz_ne1 : (d pt.1 pt.2).toFun q ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun h =>
            hne01.2 (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hqd,
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this)
          obtain ⟨hφne, hφcd, hφdb⟩ := hdip_dbar pt ((d pt.1 pt.2).toFun q) hz_ne0 hz_ne1
          have hev_φ : (fun ζ => φ_X pt ((A.chart i).invFun ζ)) =ᶠ[𝓝 w]
              fun ζ => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ) := by
            filter_upwards [hTd.mem_nhds hwT] with ζ hζ
            rcases hζ with ⟨p', ⟨hp'd, hp'i⟩, rfl⟩
            simp [φ_X, (A.chart i).left_inv hp'i, hp'd, transMap_eq _ _ hp'i]
          have htr_hol : DifferentiableAt ℂ (transMap (A.chart i) (d pt.1 pt.2)) w :=
            (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
          have htr_val : transMap (A.chart i) (d pt.1 pt.2) w = (d pt.1 pt.2).toFun q := rfl
          have hφ_da : DifferentiableAt ℝ (fun ζ => φ_X pt ((A.chart i).invFun ζ)) w :=
            ((hφcd.differentiableAt (by simp)).comp w (htr_hol.restrictScalars ℝ)).congr_of_eventuallyEq hev_φ
          have hφ_db : dbar (fun ζ => φ_X pt ((A.chart i).invFun ζ)) w =
              star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) * (φ_loc pt ((d pt.1 pt.2).toFun q) * β_loc pt ((d pt.1 pt.2).toFun q)) := by
            have hφ_da_tr : DifferentiableAt ℝ (φ_loc pt) (transMap (A.chart i) (d pt.1 pt.2) w) :=
              hφcd.differentiableAt (by simp)
            rw [dbar_congr_nhds hev_φ,
              show (fun ζ => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ)) = φ_loc pt ∘ transMap (A.chart i) (d pt.1 pt.2) from rfl,
              dbar_comp_holomorphic hφ_da_tr htr_hol, htr_val, hφdb]
          have hφX_q : φ_X pt ((A.chart i).invFun w) = φ_loc pt ((d pt.1 pt.2).toFun q) := if_pos hqd
          have hα_q : α_term pt i ((A.chart i).invFun w) =
              (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) * β_loc pt ((d pt.1 pt.2).toFun q) := by
            have hqi_both : (A.chart i).invFun w ∈ (d pt.1 pt.2).source ∧ (A.chart i).invFun w ∈ (A.chart i).source := ⟨hqd, hqi⟩
            dsimp only [α_term]; rw [if_pos hqi_both, (A.chart i).right_inv (hδ_ball hwO.1)]
          refine ⟨by rw [hφX_q]; exact hφne, hφ_da.pow (m pt.1.1), ?_⟩
          rw [dbar_pow (m pt.1.1) hφ_da, hφ_db, hφX_q, hα_q]
          have hm1 : 1 ≤ m pt.1.1 := hm_pos pt.1.1 pt.1.2
          have hpow_mul : (φ_loc pt ((d pt.1 pt.2).toFun q)) ^ (m pt.1.1 - 1) * φ_loc pt ((d pt.1 pt.2).toFun q) =
              (φ_loc pt ((d pt.1 pt.2).toFun q)) ^ (m pt.1.1) := by
            rw [← pow_succ, Nat.sub_add_cancel hm1]
          linear_combination (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) *
            β_loc pt ((d pt.1 pt.2).toFun q) * hpow_mul
        · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
          have hqnotK : q ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hqd (closedSubSource_subset_source _ (by norm_num) h)
          have hOc := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
          have hev1 : (fun ζ => φ_X pt ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 1 := by
            filter_upwards [hOc.mem_nhds ⟨q, ⟨hqnotK, hqi⟩, (A.chart i).right_inv (hδ_ball hwO.1)⟩] with ζ hζ
            rcases hζ with ⟨p', ⟨hp'K, hp'i⟩, rfl⟩
            simp only [φ_X, (A.chart i).left_inv hp'i]
            split_ifs with hp'd
            · have hnot34 : (d pt.1 pt.2).toFun p' ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
                hp'K (subSource_subset_closedSubSource _ le_rfl (by
                  have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
                  rwa [(d pt.1 pt.2).left_inv hp'd] at this))
              exact (hdip_out pt _ hnot34).1
            · rfl
          have hev_pow : (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) =ᶠ[𝓝 w] fun _ => 1 :=
            hev1.mono fun ζ hζ => by simp [hζ]
          have hφX_q : φ_X pt ((A.chart i).invFun w) = 1 := if_neg hqd
          have hα_q : α_term pt i ((A.chart i).invFun w) = 0 := if_neg (fun h => hqd h.1)
          refine ⟨by rw [hφX_q]; exact one_ne_zero, differentiableAt_const (1 : ℂ) |>.congr_of_eventuallyEq hev_pow, ?_⟩
          rw [dbar_congr_nhds hev_pow, dbar_const, hα_q, mul_zero]
      have hu_da : DifferentiableAt ℝ (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) w :=
        (((u.smooth i 0).contDiffAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
          ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun (hδ_ball hwO.1)⟩,
            (A.chart i).right_inv (hδ_ball hwO.1)⟩)).differentiableAt (by simp)).neg
      have hexp_da : DifferentiableAt ℝ (fun ζ => Complex.exp (-u.val i ((A.chart i).invFun ζ) 0)) w :=
        ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp w hu_da
      have hprod_da : DifferentiableAt ℝ (fun ζ => ∏ pt ∈ F, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w := by
        suffices ∀ s : Finset (Z × ℕ),
            (∀ pt ∈ s, DifferentiableAt ℝ (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w) →
            DifferentiableAt ℝ (fun ζ => ∏ pt ∈ s, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w from
          this F fun pt hptF => (hfac pt hptF).2.1
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp [differentiableAt_const]
        | insert b t hb iht =>
          intro hst
          have h1 : (fun ζ => ∏ pt ∈ insert b t, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) =
              fun ζ => (φ_X b ((A.chart i).invFun ζ)) ^ (m b.1.1) *
                ∏ pt ∈ t, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1) := by ext ζ; exact Finset.prod_insert hb
          rw [h1]
          exact (hst b (Finset.mem_insert_self b t)).mul (iht fun pt hpt => hst pt (Finset.mem_insert_of_mem hpt))
      have hda_all : DifferentiableAt ℝ (fun ζ => h₀ ((A.chart i).invFun ζ)) w :=
        (hexp_da.mul hprod_da).congr_of_eventuallyEq hprod_eq
      refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨hda_all, ?_⟩).differentiableWithinAt
      rw [dbar_congr_nhds hprod_eq, dbar_mul hexp_da hprod_da, dbar_exp hu_da,
        dbar_finset_prod F (fun pt hptF => (hfac pt hptF).2.1) (fun pt hptF => pow_ne_zero _ (hfac pt hptF).1)]
      have hsum_eq : ∑ pt ∈ F, dbar (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w /
          (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) = ∑ pt ∈ F, α_term pt i ((A.chart i).invFun w) :=
        Finset.sum_congr rfl fun pt hptF => by
          rw [(hfac pt hptF).2.2, mul_div_cancel_left₀ _ (pow_ne_zero _ (hfac pt hptF).1)]
      have hu_db : dbar (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) w = -∑ pt ∈ F, α_term pt i ((A.chart i).invFun w) := by
        have hneg : (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) = fun ζ => (-1 : ℂ) * u.val i ((A.chart i).invFun ζ) 0 := by
          ext ζ; ring
        have hu_pos_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) 0) w := by simpa using hu_da.neg
        rw [hneg, dbar_const_mul (-1 : ℂ) hu_pos_da]
        have hdb := congrFun (hu_dbar i ((A.chart i).invFun w) ((A.chart i).mem_source_of_invFun (hδ_ball hwO.1))) 0
        dsimp only [dbarSec, α] at hdb
        rw [(A.chart i).right_inv (hδ_ball hwO.1)] at hdb
        rw [hdb, tsum_eq_sum (fun pt hptF => (hout_F w hwO.1 pt hptF).2.2)]; ring
      rw [hsum_eq, hu_db]; ring
    let e_pt : Z × ℕ → ℤ := fun pt =>
      if y pt.1 pt.2 = x₀ then (m pt.1.1 : ℤ) else if y pt.1 (pt.2 + 1) = x₀ then -(m pt.1.1 : ℤ) else 0
    have hfac_lim : ∀ pt ∈ F, ∃ L_pt : ℂ, L_pt ≠ 0 ∧
        Tendsto (fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt))
          (𝓝[≠] w₀) (𝓝 L_pt) := by
      intro pt hptF
      by_cases hy0_eq : y pt.1 pt.2 = x₀
      · have hne1 : y pt.1 (pt.2 + 1) ≠ x₀ := fun h => (hstep pt.1 pt.2).2.2 (hy0_eq.trans h.symm)
        have hxd : x₀ ∈ (d pt.1 pt.2).subSource (1 / 8) := hy0_eq ▸ (hstep pt.1 pt.2).1
        have hxd_s : x₀ ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hxd
        let τ := transMap (A.chart i) (d pt.1 pt.2)
        have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
          ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
            (mem_transDom_of_mem _ _ hxi₀ hxd_s))).hasDerivAt
        have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hxi₀ hxd_s
        have hτ0 : τ w₀ = (d pt.1 pt.2).toFun (y pt.1 pt.2) := by rw [hy0_eq]; exact transMap_eq _ _ hxi₀
        let z₁ := (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))
        have hsub_ne : τ w₀ - z₁ ≠ 0 := sub_ne_zero.mpr fun h => hne1 (by
          have := congrArg (d pt.1 pt.2).invFun h
          rw [hτ0, (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1),
            (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this
          exact this.symm.trans hy0_eq)
        have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
          (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
        have hden_t : Tendsto (fun w => τ w - z₁) (𝓝[≠] w₀) (𝓝 (τ w₀ - z₁)) :=
          ((hτ_d.continuousAt.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
        have hq_t : Tendsto (fun w => ((τ w - τ w₀) / (w - w₀) / (τ w - z₁)) ^ (m pt.1.1)) (𝓝[≠] w₀)
            (𝓝 ((deriv τ w₀ / (τ w₀ - z₁)) ^ (m pt.1.1))) :=
          ((hslope.div hden_t hsub_ne).pow (m pt.1.1))
        have hev : (fun w => ((τ w - τ w₀) / (w - w₀) / (τ w - z₁)) ^ (m pt.1.1)) =ᶠ[𝓝[≠] w₀]
            fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt) := by
          have hO12 := (A.chart i).toFun_image_open ((d pt.1 pt.2).isOpen_subSource (1 / 2))
          have hx12 : x₀ ∈ (d pt.1 pt.2).subSource (1 / 2) := subSource_mono _ (by norm_num) hxd
          filter_upwards [nhdsWithin_le_nhds (hO12.mem_nhds ⟨x₀, ⟨hx12, hxi₀⟩, rfl⟩), self_mem_nhdsWithin] with w hw hne_w
          rcases hw with ⟨q, ⟨hq12, hqi⟩, rfl⟩
          have hqd : q ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hq12
          have hφq : φ_X pt ((A.chart i).invFun ((A.chart i).toFun q)) = (τ ((A.chart i).toFun q) - τ w₀) / (τ ((A.chart i).toFun q) - z₁) := by
            rw [(A.chart i).left_inv hqi, show φ_X pt q = φ_loc pt ((d pt.1 pt.2).toFun q) from if_pos hqd,
              (hdip_in pt _ (toFun_mem_ball_of_subSource _ hq12)).1, ← hτ0, ← transMap_eq (A.chart i) (d pt.1 pt.2) hqi]
          rw [hφq]; simp only [e_pt, if_pos hy0_eq, zpow_natCast]
          rw [div_pow, div_pow, div_pow, div_div, div_div, mul_comm]
        exact ⟨(deriv τ w₀ / (τ w₀ - z₁)) ^ (m pt.1.1), pow_ne_zero _ (div_ne_zero hder_ne hsub_ne), hq_t.congr' hev⟩
      · by_cases hy1_eq : y pt.1 (pt.2 + 1) = x₀
        · have hxd : x₀ ∈ (d pt.1 pt.2).subSource (1 / 8) := hy1_eq ▸ (hstep pt.1 pt.2).2.1
          have hxd_s : x₀ ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hxd
          let τ := transMap (A.chart i) (d pt.1 pt.2)
          have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
            ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
              (mem_transDom_of_mem _ _ hxi₀ hxd_s))).hasDerivAt
          have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hxi₀ hxd_s
          have hτ1 : τ w₀ = (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := by rw [hy1_eq]; exact transMap_eq _ _ hxi₀
          let z₀ := (d pt.1 pt.2).toFun (y pt.1 pt.2)
          have hsub_ne : τ w₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun h => hy0_eq (by
            have := congrArg (d pt.1 pt.2).invFun h
            rw [hτ1, (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1),
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this
            exact this.symm.trans hy1_eq)
          have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
            (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
          have hnum_t : Tendsto (fun w => τ w - z₀) (𝓝[≠] w₀) (𝓝 (τ w₀ - z₀)) :=
            ((hτ_d.continuousAt.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
          have hq_t : Tendsto (fun w => ((τ w - z₀) / ((τ w - τ w₀) / (w - w₀))) ^ (m pt.1.1)) (𝓝[≠] w₀)
              (𝓝 (((τ w₀ - z₀) / deriv τ w₀) ^ (m pt.1.1))) :=
            ((hnum_t.div hslope hder_ne).pow (m pt.1.1))
          have hev : (fun w => ((τ w - z₀) / ((τ w - τ w₀) / (w - w₀))) ^ (m pt.1.1)) =ᶠ[𝓝[≠] w₀]
              fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt) := by
            have hO12 := (A.chart i).toFun_image_open ((d pt.1 pt.2).isOpen_subSource (1 / 2))
            have hx12 : x₀ ∈ (d pt.1 pt.2).subSource (1 / 2) := subSource_mono _ (by norm_num) hxd
            filter_upwards [nhdsWithin_le_nhds (hO12.mem_nhds ⟨x₀, ⟨hx12, hxi₀⟩, rfl⟩), self_mem_nhdsWithin] with w hw hne_w
            rcases hw with ⟨q, ⟨hq12, hqi⟩, rfl⟩
            have hqd : q ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hq12
            have hφq : φ_X pt ((A.chart i).invFun ((A.chart i).toFun q)) = (τ ((A.chart i).toFun q) - z₀) / (τ ((A.chart i).toFun q) - τ w₀) := by
              rw [(A.chart i).left_inv hqi, show φ_X pt q = φ_loc pt ((d pt.1 pt.2).toFun q) from if_pos hqd,
                (hdip_in pt _ (toFun_mem_ball_of_subSource _ hq12)).1, ← hτ1, ← transMap_eq (A.chart i) (d pt.1 pt.2) hqi]
            rw [hφq]; simp only [e_pt, if_neg hy0_eq, if_pos hy1_eq, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul]
            rw [div_div_eq_mul_div, div_pow, mul_pow, div_pow, mul_div_right_comm]
          exact ⟨((τ w₀ - z₀) / deriv τ w₀) ^ (m pt.1.1), pow_ne_zero _ (div_ne_zero hsub_ne hder_ne), hq_t.congr' hev⟩
        ·
          have hφ_cont : φ_X pt x₀ ≠ 0 ∧ ContinuousAt (fun w => φ_X pt ((A.chart i).invFun w)) w₀ := by
            by_cases hxd : x₀ ∈ (d pt.1 pt.2).source
            · have hTd := isOpen_transDom (A.chart i) (d pt.1 pt.2)
              have hwT : w₀ ∈ transDom (A.chart i) (d pt.1 pt.2) := mem_transDom_of_mem _ _ hxi₀ hxd
              have hz_ne0 : (d pt.1 pt.2).toFun x₀ ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) := fun h =>
                hy0_eq (Eq.symm (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hxd,
                  (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this))
              have hz_ne1 : (d pt.1 pt.2).toFun x₀ ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun h =>
                hy1_eq (Eq.symm (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hxd,
                  (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this))
              obtain ⟨hφne, hφcd, _⟩ := hdip_dbar pt ((d pt.1 pt.2).toFun x₀) hz_ne0 hz_ne1
              have hev : (fun w => φ_X pt ((A.chart i).invFun w)) =ᶠ[𝓝 w₀] fun w => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) w) := by
                filter_upwards [hTd.mem_nhds hwT] with w hw
                rcases hw with ⟨q, ⟨hqd, hqi⟩, rfl⟩
                simp [φ_X, (A.chart i).left_inv hqi, hqd, transMap_eq _ _ hqi]
              have htr_c : ContinuousAt (transMap (A.chart i) (d pt.1 pt.2)) w₀ :=
                ((transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)).continuousAt
              refine ⟨by simpa [φ_X, hxd] using hφne, ?_⟩
              have htr0 : transMap (A.chart i) (d pt.1 pt.2) w₀ = (d pt.1 pt.2).toFun x₀ := transMap_eq _ _ hxi₀
              have hφc' : ContinuousAt (φ_loc pt) (transMap (A.chart i) (d pt.1 pt.2) w₀) := by
                rw [htr0]; exact hφcd.continuousAt
              exact (hφc'.comp htr_c).congr hev.symm
            · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
              have hxnotK : x₀ ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hxd (closedSubSource_subset_source _ (by norm_num) h)
              have hOc := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
              have hev1 : (fun w => φ_X pt ((A.chart i).invFun w)) =ᶠ[𝓝 w₀] fun _ => 1 := by
                filter_upwards [hOc.mem_nhds ⟨x₀, ⟨hxnotK, hxi₀⟩, rfl⟩] with w hw
                rcases hw with ⟨q, ⟨hqK, hqi⟩, rfl⟩
                simp only [φ_X, (A.chart i).left_inv hqi]
                split_ifs with hqd
                · have hnot34 : (d pt.1 pt.2).toFun q ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
                    hqK (subSource_subset_closedSubSource _ le_rfl (by
                      have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
                      rwa [(d pt.1 pt.2).left_inv hqd] at this))
                  exact (hdip_out pt _ hnot34).1
                · rfl
              exact ⟨by simp [φ_X, hxd], continuousAt_const.congr hev1.symm⟩
          refine ⟨(φ_X pt x₀) ^ (m pt.1.1), pow_ne_zero _ hφ_cont.1, ?_⟩
          have he0 : e_pt pt = 0 := by simp [e_pt, hy0_eq, hy1_eq]
          simp only [he0, zpow_zero, div_one]
          have ht : Tendsto (fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1)) (𝓝[≠] w₀)
              (𝓝 ((φ_X pt ((A.chart i).invFun w₀)) ^ (m pt.1.1))) :=
            ((hφ_cont.2.pow (m pt.1.1)).tendsto).mono_left nhdsWithin_le_nhds
          simpa [w₀, (A.chart i).left_inv hxi₀] using ht
    choose L_pt hLpt_ne hLpt_t using hfac_lim
    have hexp_sum : ∑ pt ∈ F, e_pt pt = (if x₀ ∈ Z then (m x₀ : ℤ) else 0) := by
      let P_set : Finset Z := F.image Prod.fst
      let T_max : ℕ := F.sup Prod.snd + 1
      have hF_sub : F ⊆ P_set ×ˢ Finset.range T_max := by
        intro pt hptF
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hptF,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hptF))⟩
      have hzero_out : ∀ pt ∈ P_set ×ˢ Finset.range T_max, pt ∉ F → e_pt pt = 0 := by
        intro pt _ hptF
        have hxnot_d : x₀ ∉ (d pt.1 pt.2).source := fun hxd =>
          hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨x₀, subset_closure hxd, interior_subset hx₀O.1⟩)
        have hne0 : y pt.1 pt.2 ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)
        have hne1 : y pt.1 (pt.2 + 1) ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)
        simp [e_pt, hne0, hne1]
      rw [Finset.sum_subset hF_sub hzero_out, Finset.sum_product]
      have hinner : ∀ p ∈ P_set, ∑ t ∈ Finset.range T_max, e_pt (p, t) = if p.1 = x₀ then (m p.1 : ℤ) else 0 := by
        intro p _
        have hterm : ∀ t : ℕ, e_pt (p, t) =
            (if y p t = x₀ then (m p.1 : ℤ) else 0) - (if y p (t + 1) = x₀ then (m p.1 : ℤ) else 0) := fun t => by
          dsimp only [e_pt]
          by_cases h0 : y p t = x₀
          · have h1 : y p (t + 1) ≠ x₀ := fun h => (hstep p t).2.2 (h0.trans h.symm)
            simp [h0, h1]
          · simp only [if_neg h0]; split_ifs <;> ring
        simp_rw [hterm]
        have htel : ∑ t ∈ Finset.range T_max,
            ((if y p t = x₀ then (m p.1 : ℤ) else 0) - (if y p (t + 1) = x₀ then (m p.1 : ℤ) else 0)) =
            (if y p 0 = x₀ then (m p.1 : ℤ) else 0) - (if y p T_max = x₀ then (m p.1 : ℤ) else 0) := by
          have h := Finset.sum_range_sub' (fun t => if y p t = x₀ then (m p.1 : ℤ) else 0) T_max
          exact h
        rw [htel, hy0 p]
        have hTnotF : (p, T_max) ∉ F := fun h => by
          have hle := Finset.le_sup (f := Prod.snd) h; dsimp only [T_max] at hle; omega
        have hxnot_d : x₀ ∉ (d p T_max).source := fun hxd =>
          hTnotF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨x₀, subset_closure hxd, interior_subset hx₀O.1⟩)
        have hneT : y p T_max ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep p T_max).1)
        simp [hneT]
      rw [Finset.sum_congr rfl hinner]
      by_cases hxZ : x₀ ∈ Z
      · have hx0d : x₀ ∈ (d ⟨x₀, hxZ⟩ 0).source := by
          change (⟨x₀, hxZ⟩ : Z).1 ∈ (d ⟨x₀, hxZ⟩ 0).source
          rw [← hy0 ⟨x₀, hxZ⟩]; exact Malgrange.subSource_subset_source _ (by norm_num) (hstep ⟨x₀, hxZ⟩ 0).1
        have hmemF : (⟨x₀, hxZ⟩, 0) ∈ F := (hloc_fin (N + 1)).mem_toFinset.mpr
          ⟨x₀, subset_closure hx0d, interior_subset hx₀O.1⟩
        have hmemP : ⟨x₀, hxZ⟩ ∈ P_set := Finset.mem_image_of_mem Prod.fst hmemF
        rw [if_pos hxZ, Finset.sum_eq_single ⟨x₀, hxZ⟩]
        · simp
        · intro p _ hpne; rw [if_neg fun h => hpne (Subtype.ext h)]
        · intro h; exact (h hmemP).elim
      · rw [if_neg hxZ]; refine Finset.sum_eq_zero fun p _ => if_neg (fun h : p.1 = x₀ => hxZ (h ▸ p.2))
    let L_all : ℂ := Complex.exp (-u.val i x₀ 0) * ∏ pt ∈ F.attach, L_pt pt.1 pt.2
    have hL_ne : L_all ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun pt _ => hLpt_ne pt.1 pt.2)
    have hu_t : Tendsto (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) (𝓝[≠] w₀)
        (𝓝 (Complex.exp (-u.val i x₀ 0))) := by
      have hc : ContinuousAt (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) w₀ :=
        Complex.continuous_exp.continuousAt.comp
          (((u.smooth i 0).continuousOn.continuousAt
            (((A.chart i).toFun_image_open isOpen_univ).mem_nhds ⟨x₀, ⟨mem_univ _, hxi₀⟩, rfl⟩)).neg)
      have ht : Tendsto (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) (𝓝[≠] w₀)
          (𝓝 (Complex.exp (-u.val i ((A.chart i).invFun w₀) 0))) := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [w₀, (A.chart i).left_inv hxi₀] using ht
    have hprod_t : Tendsto (fun w => ∏ pt ∈ F.attach, (φ_X pt.1 ((A.chart i).invFun w)) ^ (m pt.1.1.1) / (w - w₀) ^ (e_pt pt.1))
        (𝓝[≠] w₀) (𝓝 (∏ pt ∈ F.attach, L_pt pt.1 pt.2)) :=
      tendsto_finsetProd F.attach fun pt _ => hLpt_t pt.1 pt.2
    have hev_all : (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0) *
          ∏ pt ∈ F.attach, (φ_X pt.1 ((A.chart i).invFun w)) ^ (m pt.1.1.1) / (w - w₀) ^ (e_pt pt.1)) =ᶠ[𝓝[≠] w₀]
        fun w => h₀ ((A.chart i).invFun w) / (w - w₀) ^ (if x₀ ∈ Z then m x₀ else 0) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne_w
      have hwne : w - w₀ ≠ 0 := sub_ne_zero.mpr hne_w
      have hzpow_prod : ∏ pt ∈ F, (w - w₀) ^ (e_pt pt) = (w - w₀) ^ (∑ pt ∈ F, e_pt pt) := by
        induction F using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hwne, ih]
      dsimp only [h₀]
      rw [hu_eq i _ ((A.chart i).mem_source_of_invFun (hδ_ball hw)),
        tprod_eq_prod (fun pt hptF => by rw [(hout_F w hw pt hptF).2.1, one_pow]),
        Finset.prod_div_distrib, Finset.prod_attach (s := F) (f := fun pt => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1)),
        Finset.prod_attach (s := F) (f := fun pt => (w - w₀) ^ (e_pt pt)),
        hzpow_prod, hexp_sum, mul_div_assoc]
      congr 2; split_ifs <;> simp
    exact ⟨δ, L_all, hδ_pos, hδ_ball, hL_ne, hhol_punct, (hu_t.mul hprod_t).congr' hev_all⟩
  let h : X → ℂ := fun x => (𝓝[≠] x).limUnder h₀
  have hcont_of_punct : ∀ (w₀ : ℂ) (φ : ℂ → ℂ), Tendsto φ (𝓝[≠] w₀) (𝓝 (φ w₀)) → ContinuousAt φ w₀ := by
    intro w₀ φ hφ
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    by_cases hw0 : w = w₀
    · rw [hw0, dist_self]; exact hε
    · exact hball hw0 hw
  have hh_loc : ∀ (i : A.ι) (x₀ : X), x₀ ∈ (A.chart i).source →
      ∃ (δ : ℝ) (L : ℂ), 0 < δ ∧ Metric.ball ((A.chart i).toFun x₀) δ ⊆ Metric.ball (0 : ℂ) 1 ∧
        L ≠ 0 ∧
        (∀ w ∈ Metric.ball ((A.chart i).toFun x₀) δ \ {(A.chart i).toFun x₀}, h ((A.chart i).invFun w) = h₀ ((A.chart i).invFun w)) ∧
        h x₀ = (if x₀ ∈ Z then 0 else L) ∧
        DifferentiableAt ℂ (fun w => h ((A.chart i).invFun w)) ((A.chart i).toFun x₀) ∧
        (x₀ ∈ Z → ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ((A.chart i).toFun x₀) ∧ g ((A.chart i).toFun x₀) ≠ 0 ∧
          (fun w => h ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun x₀)] fun w => (w - (A.chart i).toFun x₀) ^ (m x₀) * g w) := by
    intro i x₀ hxi₀
    let w₀ := (A.chart i).toFun x₀
    obtain ⟨δ, L, hδ_pos, hδ_ball, hL_ne, hhol_p, hlim_q⟩ := hloc_factor i x₀ hxi₀
    have hh_eq_punct : ∀ w ∈ Metric.ball w₀ δ \ {w₀}, h ((A.chart i).invFun w) = h₀ ((A.chart i).invFun w) := by
      intro w hw
      have hOp : IsOpen (Metric.ball w₀ δ \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hcont_w : ContinuousAt (fun ζ => h₀ ((A.chart i).invFun ζ)) w :=
        (hhol_p.differentiableAt (hOp.mem_nhds hw)).continuousAt
      have hxs := (A.chart i).mem_source_of_invFun (hδ_ball hw.1)
      have hcont_x : ContinuousAt h₀ ((A.chart i).invFun w) := by
        have hev : (fun y => h₀ ((A.chart i).invFun ((A.chart i).toFun y))) =ᶠ[𝓝 ((A.chart i).invFun w)] h₀ := by
          filter_upwards [(A.chart i).isOpen_source.mem_nhds hxs] with y hy; rw [(A.chart i).left_inv hy]
        have hrw : (A.chart i).toFun ((A.chart i).invFun w) = w := (A.chart i).right_inv (hδ_ball hw.1)
        exact (hrw ▸ hcont_w).comp ((A.chart i).continuousOn_toFun.continuousAt ((A.chart i).isOpen_source.mem_nhds hxs)) |>.congr hev
      have hnb : (𝓝[≠] ((A.chart i).invFun w)).NeBot := by
        have hmap : Filter.Tendsto (A.chart i).invFun (𝓝[≠] w) (𝓝[≠] ((A.chart i).invFun w)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((A.chart i).continuousOn_invFun.continuousAt
              (Metric.isOpen_ball.mem_nhds (hδ_ball hw.1) |> fun h => Filter.mem_of_superset h Metric.ball_subset_closedBall)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hδ_ball hw.1)), self_mem_nhdsWithin] with ζ hζ hne
            intro heq; exact hne (by have := congrArg (A.chart i).toFun heq; rwa [(A.chart i).right_inv hζ, (A.chart i).right_inv (hδ_ball hw.1)] at this)
        exact Filter.neBot_of_le hmap
      exact (hcont_x.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    have hlim_h0 : Tendsto (fun w => h₀ ((A.chart i).invFun w)) (𝓝[≠] w₀) (𝓝 (if x₀ ∈ Z then 0 else L)) := by
      by_cases hxZ : x₀ ∈ Z
      · rw [if_pos hxZ]
        have hp0 : Tendsto (fun w => (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 0) := by
          have hc : ContinuousAt (fun w => (w - w₀) ^ (m x₀)) w₀ := (continuousAt_id.sub continuousAt_const).pow _
          have hval : (w₀ - w₀) ^ (m x₀) = 0 := by rw [sub_self, zero_pow (hm_pos x₀ hxZ).ne']
          have ht : Tendsto (fun w => (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 ((w₀ - w₀) ^ (m x₀))) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          rwa [hval] at ht
        have hmul := hp0.mul hlim_q
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [if_pos hxZ, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
      · simpa [hxZ] using hlim_q
    have hh_at_x₀ : h x₀ = (if x₀ ∈ Z then 0 else L) := by
      have ht_x : Tendsto h₀ (𝓝[≠] x₀) (𝓝 (if x₀ ∈ Z then 0 else L)) := by
        have hto : Tendsto (A.chart i).toFun (𝓝[≠] x₀) (𝓝[≠] w₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((A.chart i).continuousOn_toFun.continuousAt ((A.chart i).isOpen_source.mem_nhds hxi₀)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds ((A.chart i).isOpen_source.mem_nhds hxi₀), self_mem_nhdsWithin] with y hy hne
            intro heq; exact hne (by have := congrArg (A.chart i).invFun heq; rwa [(A.chart i).left_inv hy, (A.chart i).left_inv hxi₀] at this)
        have hev : (fun y => h₀ ((A.chart i).invFun ((A.chart i).toFun y))) =ᶠ[𝓝[≠] x₀] h₀ :=
          nhdsWithin_le_nhds (by filter_upwards [(A.chart i).isOpen_source.mem_nhds hxi₀] with y hy; rw [(A.chart i).left_inv hy])
        exact (hlim_h0.comp hto).congr' hev
      have hnb : (𝓝[≠] x₀).NeBot := by
        have hmap : Filter.Tendsto (A.chart i).invFun (𝓝[≠] w₀) (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 := ((A.chart i).continuousOn_invFun.continuousAt
              (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hxi₀)) Metric.ball_subset_closedBall))
            simpa [(A.chart i).left_inv hxi₀] using h1.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hxi₀)), self_mem_nhdsWithin] with ζ hζ hne
            intro heq; exact hne (by have := congrArg (A.chart i).toFun heq; rwa [(A.chart i).right_inv hζ] at this)
        exact Filter.neBot_of_le hmap
      exact ht_x.limUnder_eq
    have hh_hol_p : DifferentiableOn ℂ (fun w => h ((A.chart i).invFun w)) (Metric.ball w₀ δ \ {w₀}) :=
      hhol_p.congr fun w hw => hh_eq_punct w hw
    have hh_cont_w₀ : ContinuousAt (fun w => h ((A.chart i).invFun w)) w₀ := by
      refine hcont_of_punct w₀ _ ?_
      rw [(A.chart i).left_inv hxi₀, hh_at_x₀]
      refine hlim_h0.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne
      exact (hh_eq_punct w ⟨hw, hne⟩).symm
    have hh_diff_at : DifferentiableAt ℂ (fun w => h ((A.chart i).invFun w)) w₀ := by
      have hrem := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp
        ⟨hh_hol_p, hh_cont_w₀⟩
      exact hrem.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    refine ⟨δ, L, hδ_pos, hδ_ball, hL_ne, hh_eq_punct, hh_at_x₀, hh_diff_at, fun hxZ => ?_⟩
    let g : ℂ → ℂ := fun w => if w = w₀ then L else h ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)
    have hg_hol_p : DifferentiableOn ℂ g (Metric.ball w₀ δ \ {w₀}) := by
      have h1 : DifferentiableOn ℂ (fun w => h ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)) (Metric.ball w₀ δ \ {w₀}) :=
        hh_hol_p.div ((differentiableOn_id.sub (differentiableOn_const w₀)).pow _)
          (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr hw.2))
      exact h1.congr fun w hw => by dsimp only [g]; rw [if_neg (show w ≠ w₀ from hw.2)]
    have hg_cont : ContinuousAt g w₀ := by
      refine hcont_of_punct w₀ g ?_
      have hg0 : g w₀ = L := if_pos rfl
      rw [hg0]
      have hlim_z : Tendsto (fun w => h₀ ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 L) := by
        simpa [hxZ] using hlim_q
      refine hlim_z.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne
      dsimp only [g]; rw [if_neg (show w ≠ w₀ from hne), hh_eq_punct w ⟨hw, hne⟩]
    have hg_diff : DifferentiableAt ℂ g w₀ :=
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp
        ⟨hg_hol_p, hg_cont⟩).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    refine ⟨g, hg_diff, by dsimp only [g]; rw [if_pos rfl]; exact hL_ne, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with w hw
    by_cases hw0 : w = w₀
    · rw [hw0, (A.chart i).left_inv hxi₀, hh_at_x₀, if_pos hxZ, sub_self, zero_pow (hm_pos x₀ hxZ).ne', zero_mul]
    · simp only [g, if_neg hw0]; rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw0))]
  refine ⟨h, fun i w hw => ?_, fun x hxZ => ?_, fun p hpZ i hpi => ?_⟩
  · have hxs := (A.chart i).mem_source_of_invFun hw
    obtain ⟨_, _, _, _, _, _, _, hda, _⟩ := hh_loc i ((A.chart i).invFun w) hxs
    rw [(A.chart i).right_inv hw] at hda
    exact hda.differentiableWithinAt
  · obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨_, L, _, _, hLne, _, hval, _, _⟩ := hh_loc i x hxi
    rw [hval, if_neg hxZ]; exact hLne
  · obtain ⟨_, _, _, _, _, _, _, _, hfac⟩ := hh_loc i p hpi
    exact hfac hpZ
end WeierstrassMain
end
end MO259966.Weierstrass
end WeierSec
section GRSec
open Complex MeasureTheory Filter Topology Set Metric Finset Matrix
open scoped Manifold ContDiff
namespace MO259966.GrauertRohrl
noncomputable section
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity MO259966.Malgrange MO259966.Weierstrass
open HoloCocycle DiscChart
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
private lemma dbar_contDiffOn_of_contDiffOn {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (dbar f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hUo (m := ∞) (by simp)
  have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have h2 := (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact (contDiffOn_const (c := (1 / 2 : ℂ))).mul (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))
private lemma continuousAt_of_tendsto_punctured {w₀ : ℂ} {φ : ℂ → ℂ}
    (hφ : Tendsto φ (𝓝[≠] w₀) (𝓝 (φ w₀))) : ContinuousAt φ w₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  by_cases hw0 : w = w₀
  · rw [hw0, dist_self]; exact hε
  · exact hball hw0 hw
lemma exists_global_pou (A : HoloAtlas X) :
    ∃ (N_idx : Type) (_ : Countable N_idx) (idx : N_idx → A.ι) (ψ : N_idx → X → ℝ),
      (∀ n x, 0 ≤ ψ n x) ∧
      (∀ n, tsupport (ψ n) ⊆ (A.chart (idx n)).source) ∧
      (∀ n i, ContDiffOn ℝ ∞ (fun w => ψ n ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ K : Set X, IsCompact K → { n : N_idx | (tsupport (ψ n) ∩ K).Nonempty }.Finite) ∧
      (∀ x : X, ∑' n : N_idx, ψ n x = 1) := by
  classical
  obtain ⟨ex⟩ := exists_rungeExhaustion (X := X)
  let L : ℕ → Set X := fun m => if m = 0 then ex.K 1 else ex.K (m + 1) \ interior (ex.K m)
  let O : ℕ → Set X := fun m => if m ≤ 1 then interior (ex.K (m + 2)) else interior (ex.K (m + 2)) \ ex.K (m - 1)
  have hLc : ∀ m, IsCompact (L m) := fun m => by
    dsimp only [L]; split_ifs
    · exact ex.compact 1
    · exact (ex.compact _).diff isOpen_interior
  have hOo : ∀ m, IsOpen (O m) := fun m => by
    dsimp only [O]; split_ifs
    · exact isOpen_interior
    · exact isOpen_interior.sdiff (ex.compact _).isClosed
  have hLO : ∀ m, L m ⊆ O m := fun m => by
    dsimp only [L, O]
    by_cases hm0 : m = 0
    · simp [hm0, ex.subset_interior_succ 1]
    · by_cases hm1 : m ≤ 1
      · have hm : m = 1 := by omega
        subst hm; simp only [OfNat.one_ne_ofNat, ↓reduceIte, le_refl]
        exact Set.sdiff_subset.trans (ex.subset_interior_succ 2)
      · rw [if_neg hm0, if_neg hm1]
        intro x ⟨hx1, hx2⟩
        refine ⟨ex.subset_interior_succ (m + 1) hx1, fun hxm => hx2 ?_⟩
        have hsub : ex.K (m - 1) ⊆ interior (ex.K m) := by
          have := ex.subset_interior_succ (m - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
        exact hsub hxm
  have hcov_m : ∀ m : ℕ, ∃ (M : ℕ) (c : Fin M → DiscChart X) (i_m : Fin M → A.ι),
      (∀ j, (c j).source ⊆ (A.chart (i_m j)).source) ∧
      (∀ j, (c j).closedSubSource (3 / 4) ⊆ O m) ∧
      L m ⊆ ⋃ j : Fin M, (c j).subSource (1 / 4) := fun m =>
    exists_finite_disc_family A (hLc m) (hOo m) (hLO m)
  choose M_m c_m i_m hcm_i hcm_O hcm_cov using hcov_m
  obtain ⟨β₀, V₀, hV₀o, hcb_V₀, hβ₀_cd, hβ₀_supp, hβ₀_sub, hβ₀_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 4)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  let β : ℂ → ℝ := fun z => (β₀ z) ^ 2
  have hβ_nn : ∀ z, 0 ≤ β z := fun z => sq_nonneg _
  have hβ_cd : ContDiff ℝ ∞ β := hβ₀_cd.pow 2
  have hβ_ts : tsupport β ⊆ Metric.ball (0 : ℂ) (1 / 2) :=
    (closure_minimal (fun z hz => by
      have : β₀ z ≠ 0 := fun h => hz (by simp [β, h])
      exact subset_tsupport β₀ this) (isClosed_tsupport β₀)).trans hβ₀_sub
  have hβ_one : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4), β z = 1 := fun z hz => by
    simp [β, hβ₀_one z (hcb_V₀ hz)]
  let N_idx := Σ m : ℕ, Fin (M_m m)
  let cOf : N_idx → DiscChart X := fun n => c_m n.1 n.2
  let idxOf : N_idx → A.ι := fun n => i_m n.1 n.2
  let ρ : N_idx → X → ℝ := fun n x => if x ∈ (cOf n).source then β ((cOf n).toFun x) else 0
  have hρ_nn : ∀ n x, 0 ≤ ρ n x := fun n x => by dsimp only [ρ]; split_ifs; exact hβ_nn _; exact le_rfl
  have hρ_ts_sub : ∀ n, tsupport (ρ n) ⊆ (cOf n).closedSubSource (1 / 2) := fun n => by
    refine closure_minimal (fun x hx => ?_) ((cOf n).isCompact_closedSubSource (by norm_num)).isClosed
    rw [Function.mem_support] at hx; dsimp only [ρ] at hx
    split_ifs at hx with hxc
    · have hb : (cOf n).toFun x ∈ Metric.ball (0 : ℂ) (1 / 2) := hβ_ts (subset_tsupport β hx)
      have h1 := invFun_mem_closedSubSource (cOf n) (by norm_num) (Metric.ball_subset_closedBall hb)
      rwa [(cOf n).left_inv hxc] at h1
    · exact (hx rfl).elim
  have hρ_ts_O : ∀ n, tsupport (ρ n) ⊆ O n.1 := fun n =>
    (hρ_ts_sub n).trans ((closedSubSource_mono _ (by norm_num)).trans (hcm_O n.1 n.2))
  have hρ_ts_chart : ∀ n, tsupport (ρ n) ⊆ (A.chart (idxOf n)).source := fun n =>
    (hρ_ts_sub n).trans ((closedSubSource_subset_source _ (by norm_num)).trans (hcm_i n.1 n.2))
  have hρ_cd : ∀ (n : N_idx) (i : A.ι), ContDiffOn ℝ ∞ (fun w => ρ n ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun n i => by
    intro w hw
    let x := (A.chart i).invFun w
    have hxs := (A.chart i).mem_source_of_invFun hw
    by_cases hxc : x ∈ (cOf n).source
    · have hTd := isOpen_transDom (A.chart i) (cOf n)
      have hwT : w ∈ transDom (A.chart i) (cOf n) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (cOf n) hxs hxc
      have hev : (fun ζ => ρ n ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ => β (transMap (A.chart i) (cOf n) ζ) := by
        filter_upwards [hTd.mem_nhds hwT] with ζ hζ
        rcases hζ with ⟨q, ⟨hqc, hqi⟩, rfl⟩
        simp [ρ, (A.chart i).left_inv hqi, hqc, transMap_eq _ _ hqi]
      have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) (cOf n)) w :=
        ((((transMap_differentiableOn _ _).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
      exact ((hβ_cd.contDiffAt.comp w htr_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxnot : x ∉ tsupport (ρ n) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) (hρ_ts_sub n h))
      have hOc := (A.chart i).toFun_image_open (isClosed_tsupport (ρ n)).isOpen_compl
      have hev : (fun ζ => ρ n ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnot, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqnot, hqi⟩, rfl⟩
        rw [(A.chart i).left_inv hqi]; exact image_eq_zero_of_notMem_tsupport hqnot
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hloc_fin_K : ∀ k : ℕ, { n : N_idx | (tsupport (ρ n) ∩ ex.K k).Nonempty }.Finite := fun k => by
    have hsub : { n : N_idx | (tsupport (ρ n) ∩ ex.K k).Nonempty } ⊆
        ⋃ m ∈ Finset.range (k + 2), (Set.range (fun j : Fin (M_m m) => (⟨m, j⟩ : N_idx))) := by
      rintro ⟨m, j⟩ ⟨x, hxts, hxK⟩
      have hm_le : m < k + 2 := by
        by_contra hge; push Not at hge
        have hxO := hρ_ts_O ⟨m, j⟩ hxts
        dsimp only [O] at hxO; rw [if_neg (by omega : ¬ m ≤ 1)] at hxO
        have hkm : ex.K k ⊆ ex.K (m - 1) := exhaustion_K_mono ex (by omega)
        exact hxO.2 (hkm hxK)
      exact mem_biUnion (Finset.mem_range.mpr hm_le) ⟨j, rfl⟩
    exact ((Finset.range (k + 2)).finite_toSet.biUnion fun m _ => finite_range _).subset hsub
  have hcomp_in_ex : ∀ K : Set X, IsCompact K → ∃ k : ℕ, K ⊆ ex.K k := fun K hKc => by
    obtain ⟨F, hF⟩ := hKc.elim_finite_subcover (fun m => interior (ex.K (m + 1))) (fun _ => isOpen_interior)
      (fun x _ => by obtain ⟨m, hm⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x); exact mem_iUnion.mpr ⟨m, ex.subset_interior_succ m hm⟩)
    let k := F.sup id + 1
    refine ⟨k, fun x hx => ?_⟩
    obtain ⟨m, hmF, hxm⟩ := mem_iUnion₂.mp (hF hx)
    have hle : m + 1 ≤ k := Nat.succ_le_succ (Finset.le_sup (f := id) hmF)
    exact exhaustion_K_mono ex hle (interior_subset hxm)
  have hloc_fin : ∀ K : Set X, IsCompact K → { n : N_idx | (tsupport (ρ n) ∩ K).Nonempty }.Finite := fun K hKc => by
    obtain ⟨k, hk⟩ := hcomp_in_ex K hKc
    exact (hloc_fin_K k).subset fun n ⟨x, hx1, hx2⟩ => ⟨x, hx1, hk hx2⟩
  have hcov_all : ∀ x : X, ∃ n : N_idx, ρ n x = 1 := fun x => by
    have hex_x : ∃ m : ℕ, x ∈ ex.K m := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let m0 := Nat.find hex_x
    have hxL : x ∈ L (if m0 ≤ 1 then 0 else m0 - 1) := by
      by_cases h1 : m0 ≤ 1
      · simp only [h1, ↓reduceIte, L]
        exact exhaustion_K_mono ex h1 (Nat.find_spec hex_x)
      · simp only [h1, ↓reduceIte, L, if_neg (by omega : m0 - 1 ≠ 0), Nat.sub_add_cancel (by omega : 1 ≤ m0)]
        refine ⟨Nat.find_spec hex_x, fun hint => ?_⟩
        exact Nat.find_min hex_x (by omega : m0 - 1 < m0) (interior_subset hint)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcm_cov _ hxL)
    refine ⟨⟨_, j⟩, ?_⟩
    have hxs : x ∈ (cOf ⟨_, j⟩).source := Malgrange.subSource_subset_source _ (by norm_num) hj
    simp only [ρ, if_pos hxs]
    exact hβ_one _ (Metric.ball_subset_closedBall (toFun_mem_ball_of_subSource _ hj))
  let S : X → ℝ := fun x => ∑' n : N_idx, ρ n x
  have hS_pos : ∀ x : X, 0 < S x := fun x => by
    obtain ⟨n₀, hn₀⟩ := hcov_all x
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let F := (hloc_fin_K k).toFinset
    have h0_out : ∀ n ∉ F, ρ n x = 0 := fun n hn => by
      by_contra hne; exact hn ((hloc_fin_K k).mem_toFinset.mpr ⟨x, subset_tsupport _ hne, hk⟩)
    have hn₀F : n₀ ∈ F := by by_contra h; have := h0_out n₀ h; linarith
    dsimp only [S]; rw [tsum_eq_sum h0_out]
    have hle := Finset.single_le_sum (f := fun n => ρ n x) (fun n _ => hρ_nn n x) hn₀F
    linarith
  have hS_cd : ∀ i : A.ι, ContDiffOn ℝ ∞ (fun w => S ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun i => by
    intro w hw
    let x := (A.chart i).invFun w
    have hxs := (A.chart i).mem_source_of_invFun hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let O_x := interior (ex.K (k + 1)) ∩ (A.chart i).source
    have hOxo : IsOpen O_x := isOpen_interior.inter (A.chart i).isOpen_source
    have hxOx : x ∈ O_x := ⟨ex.subset_interior_succ k hk, hxs⟩
    let F := (hloc_fin_K (k + 1)).toFinset
    have hev : (fun ζ => S ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ => ∑ n ∈ F, ρ n ((A.chart i).invFun ζ) := by
      filter_upwards [((A.chart i).toFun_image_open hOxo).mem_nhds ⟨x, ⟨hxOx, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
      rcases hζ with ⟨q, ⟨⟨hqint, hqi⟩, _⟩, rfl⟩
      rw [(A.chart i).left_inv hqi]; dsimp only [S]
      refine tsum_eq_sum fun n hnF => ?_
      by_contra hne; exact hnF ((hloc_fin_K (k + 1)).mem_toFinset.mpr ⟨q, subset_tsupport _ hne, interior_subset hqint⟩)
    have hsum_cd : ContDiffAt ℝ ∞ (fun ζ => ∑ n ∈ F, ρ n ((A.chart i).invFun ζ)) w :=
      ContDiffAt.sum fun n _ => (hρ_cd n i).contDiffAt (Metric.isOpen_ball.mem_nhds hw)
    exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  let ψ : N_idx → X → ℝ := fun n x => ρ n x / S x
  refine ⟨N_idx, inferInstance, idxOf, ψ, fun n x => div_nonneg (hρ_nn n x) (hS_pos x).le, fun n => ?_, fun n i => ?_, fun K hKc => ?_, fun x => ?_⟩
  · refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport (ρ n))).trans (hρ_ts_chart n)
    have : ρ n x ≠ 0 := fun h => hx (by simp [ψ, h])
    exact subset_tsupport (ρ n) this
  · exact (hρ_cd n i).div (hS_cd i) fun w _ => (hS_pos _).ne'
  · exact (hloc_fin K hKc).subset fun n ⟨x, hxts, hxK⟩ => by
      have hts_sub : tsupport (ψ n) ⊆ tsupport (ρ n) := closure_minimal (fun y hy => by
        have : ρ n y ≠ 0 := fun h => hy (by simp [ψ, h])
        exact subset_tsupport (ρ n) this) (isClosed_tsupport (ρ n))
      exact ⟨x, hts_sub hxts, hxK⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let F := (hloc_fin_K k).toFinset
    have h0_out : ∀ n ∉ F, ρ n x = 0 := fun n hn => by
      by_contra hne; exact hn ((hloc_fin_K k).mem_toFinset.mpr ⟨x, subset_tsupport _ hne, hk⟩)
    have hψ0_out : ∀ n ∉ F, ψ n x = 0 := fun n hn => by simp [ψ, h0_out n hn]
    rw [tsum_eq_sum hψ0_out]
    dsimp only [ψ]; rw [← Finset.sum_div]
    have hS_eq : S x = ∑ n ∈ F, ρ n x := tsum_eq_sum h0_out
    rw [← hS_eq, div_self (hS_pos x).ne']
theorem exists_nonzero_holoSec (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    {A : HoloAtlas X} {r : ℕ} (hr : 0 < r) (E : HoloCocycle A r) :
    ∃ (s : HoloSec E Set.univ) (p₀ : X) (i₀ : A.ι), p₀ ∈ (A.chart i₀).source ∧ s.val i₀ p₀ ≠ 0 := by
  classical
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hp₀i⟩ := A.cover p₀
  obtain ⟨c, hp₀c, hc0, hcl⟩ := exists_discChart_subset (A.chart i₀).isOpen_source hp₀i
  have hc_sub : c.source ⊆ (A.chart i₀).source := subset_closure.trans hcl
  obtain ⟨h, hh_hol, hh_nz, hh_fac⟩ := weierstrass_theorem hnc hMal A {p₀}
    (fun K _ => (finite_singleton p₀).subset inter_subset_left) (fun _ => 1) (fun _ _ => one_pos)
  obtain ⟨χ, V_χ, hVχo, hcb_Vχ, hχ_cd, hχ_supp, hχ_sub, hχ_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 4)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  let β_pole : ℂ → ℂ := fun z => if 1 / 8 < ‖z‖ then dbar (fun w => (χ w : ℂ) / w) z else 0
  have hβ_cd : ContDiff ℝ ∞ β_pole := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h18 : 1 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 1 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hdiv_cd : ContDiffOn ℝ ∞ (fun w : ℂ => (χ w : ℂ) / w) {w : ℂ | 1 / 8 < ‖w‖} := by
        have hnum : ContDiffOn ℝ ∞ (fun w : ℂ => (χ w : ℂ)) {w : ℂ | 1 / 8 < ‖w‖} :=
          (Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffOn
        have hinv : ContDiffOn ℝ ∞ (fun w : ℂ => w⁻¹) {w : ℂ | 1 / 8 < ‖w‖} :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).mono fun w hw =>
            norm_pos_iff.mp (by linarith [show (1 / 8 : ℝ) < ‖w‖ from hw])
        simpa [div_eq_mul_inv] using hnum.mul hinv
      have hev : β_pole =ᶠ[𝓝 z] dbar (fun w : ℂ => (χ w : ℂ) / w) := by
        filter_upwards [hO.mem_nhds h18] with w hw; dsimp only [β_pole]; rw [if_pos hw]
      exact ((dbar_contDiffOn_of_contDiffOn hO hdiv_cd).contDiffAt (hO.mem_nhds h18)).congr_of_eventuallyEq hev
    · have hzV : z ∈ V_χ := hcb_Vχ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hev : β_pole =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hVχo.mem_nhds hzV] with w hw
        dsimp only [β_pole]; split_ifs with hw18
        · have hev' : (fun ζ : ℂ => (χ ζ : ℂ) / ζ) =ᶠ[𝓝 w] fun ζ => (1 : ℂ) / ζ := by
            filter_upwards [hVχo.mem_nhds hw] with ζ hζ; simp [hχ_one ζ hζ]
          have hhol : DifferentiableAt ℂ (fun ζ : ℂ => (1 : ℂ) / ζ) w :=
            (differentiableAt_const (1 : ℂ)).div differentiableAt_id (norm_pos_iff.mp (by linarith))
          rw [dbar_congr_nhds hev', dbar_eq_zero_of_differentiableAt hhol]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hβ_zero_out : ∀ z, z ∉ tsupport χ → β_pole z = 0 := fun z hz => by
    dsimp only [β_pole]; split_ifs with h18
    · have hev : (fun w : ℂ => (χ w : ℂ) / w) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      rw [dbar_congr_nhds hev, dbar_const]
    · rfl
  let e0 : Fin r → ℂ := Pi.single ⟨0, hr⟩ (1 : ℂ)
  let α : Form01 E Set.univ :=
    { val := fun i x =>
        if x ∈ c.source ∧ x ∈ (A.chart i).source then
          (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun x)) * β_pole (c.toFun x)) • (E.g i i₀ x *ᵥ e0)
        else 0
      smooth := fun i a => by
        rintro _ ⟨x, ⟨_, hxi⟩, rfl⟩
        by_cases hxc : x ∈ c.source
        · have hTd := isOpen_transDom (A.chart i) c
          have hwT := mem_transDom_of_mem (A.chart i) c hxi hxc
          have hev : (fun w => (if (A.chart i).invFun w ∈ c.source ∧ (A.chart i).invFun w ∈ (A.chart i).source then
              (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun ((A.chart i).invFun w))) * β_pole (c.toFun ((A.chart i).invFun w))) •
                (E.g i i₀ ((A.chart i).invFun w) *ᵥ e0) else 0) a) =ᶠ[𝓝 ((A.chart i).toFun x)]
              fun w => star (deriv (transMap (A.chart i) c) w) * β_pole (transMap (A.chart i) c w) *
                E.g i i₀ ((A.chart i).invFun w) a ⟨0, hr⟩ := by
            filter_upwards [hTd.mem_nhds hwT] with w hw
            rcases hw with ⟨q, ⟨hqc, hqi⟩, rfl⟩
            simp [(A.chart i).left_inv hqi, hqc, hqi, transMap_eq _ _ hqi, e0, Matrix.mulVec, dotProduct, Pi.single_apply]
          have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) c) ((A.chart i).toFun x) :=
            ((((transMap_differentiableOn _ _).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
          have hder_cd : ContDiffAt ℝ ∞ (fun w => star (deriv (transMap (A.chart i) c) w)) ((A.chart i).toFun x) :=
            Complex.conjCLE.contDiff.contDiffAt.comp _
              (((((transMap_differentiableOn _ _).analyticOnNhd hTd).deriv.contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT))
          have hg_cd : ContDiffAt ℝ ∞ (fun w => E.g i i₀ ((A.chart i).invFun w) a ⟨0, hr⟩) ((A.chart i).toFun x) :=
            (E.g_smooth_entry i i₀ a ⟨0, hr⟩).contDiffAt
              ((isOpen_transDom _ _).mem_nhds (mem_transDom_of_mem _ _ hxi (hc_sub hxc)))
          exact (((hder_cd.mul (hβ_cd.contDiffAt.comp _ htr_cd)).mul hg_cd).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hxnotK : x ∉ c.closedSubSource (1 / 2) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) h)
          have hK12c : IsCompact (c.closedSubSource (1 / 2)) := c.isCompact_closedSubSource (by norm_num)
          have hOc := (A.chart i).toFun_image_open hK12c.isClosed.isOpen_compl
          have hev : (fun w => (if (A.chart i).invFun w ∈ c.source ∧ (A.chart i).invFun w ∈ (A.chart i).source then
              (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun ((A.chart i).invFun w))) * β_pole (c.toFun ((A.chart i).invFun w))) •
                (E.g i i₀ ((A.chart i).invFun w) *ᵥ e0) else 0) a) =ᶠ[𝓝 ((A.chart i).toFun x)] fun _ => 0 := by
            filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnotK, hxi⟩, rfl⟩] with w hw
            rcases hw with ⟨q, ⟨hqK, hqi⟩, rfl⟩
            rw [(A.chart i).left_inv hqi]
            split_ifs with hq
            · have hnot : c.toFun q ∉ tsupport χ := fun hts => hqK (by
                have hb : c.toFun q ∈ Metric.ball (0 : ℂ) (1 / 2) := hχ_sub hts
                have h1 := invFun_mem_closedSubSource c (by norm_num) (Metric.ball_subset_closedBall hb)
                rwa [c.left_inv hq.1] at h1)
              simp [hβ_zero_out _ hnot]
            · rfl
          exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
      compat := fun i j x _ hxi hxj => by
        by_cases hxc : x ∈ c.source
        · rw [if_pos ⟨hxc, hxi⟩, if_pos ⟨hxc, hxj⟩, Matrix.mulVec_smul, smul_smul,
            Matrix.mulVec_mulVec, E.cocycle i j i₀ x hxi hxj (hc_sub hxc)]
          congr 1
          have hch := transMap_deriv_comp (A.chart i) (A.chart j) c hxi hxj hxc
          rw [hch, star_mul]; ring
        · rw [if_neg (fun h => hxc h.1), if_neg (fun h => hxc h.1), Matrix.mulVec_zero, smul_zero] }
  obtain ⟨u, hu_dbar⟩ := hMal A r E α
  let s₀ : A.ι → X → (Fin r → ℂ) := fun i x =>
    h x • (u.val i x - if x ∈ c.source then ((χ (c.toFun x) : ℂ) / c.toFun x) • (E.g i i₀ x *ᵥ e0) else 0)
  have hs₀_compat : ∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → s₀ i x = E.g i j x *ᵥ s₀ j x := by
    intro i j x hxi hxj
    dsimp only [s₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, ← u.compat i j x (mem_univ x) hxi hxj]
    congr 2; split_ifs with hxc
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, E.cocycle i j i₀ x hxi hxj (hc_sub hxc)]
    · rw [Matrix.mulVec_zero]
  have hs₀_hol : ∀ (i : A.ι) (a : Fin r),
      DifferentiableOn ℂ (fun w => s₀ i ((A.chart i).invFun w) a)
        (Metric.ball (0 : ℂ) 1 \ {w | (A.chart i).invFun w = p₀}) := by
    intro i a w ⟨hw, hwne⟩
    let x := (A.chart i).invFun w
    have hxi := (A.chart i).mem_source_of_invFun hw
    have hh_da : DifferentiableAt ℂ (fun ζ => h ((A.chart i).invFun ζ)) w :=
      (hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have hu_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) a) w :=
      ((u.smooth i a).contDiffAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
        ⟨x, ⟨mem_univ _, hxi⟩, (A.chart i).right_inv hw⟩)).differentiableAt (by simp)
    let pole : ℂ → ℂ := fun ζ =>
      (if (A.chart i).invFun ζ ∈ c.source then
        ((χ (c.toFun ((A.chart i).invFun ζ)) : ℂ) / c.toFun ((A.chart i).invFun ζ)) •
          (E.g i i₀ ((A.chart i).invFun ζ) *ᵥ e0) else 0) a
    have hpole_da_db : DifferentiableAt ℝ pole w ∧ dbar pole w = α.val i x a := by
      by_cases hxc : x ∈ c.source
      · have hTd := isOpen_transDom (A.chart i) c
        have hwT : w ∈ transDom (A.chart i) c := by
          simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) c hxi hxc
        have hcx_ne : c.toFun x ≠ 0 := fun h0 => hwne (by
          have := congrArg c.invFun (h0.trans hc0.symm); rwa [c.left_inv hxc, c.left_inv hp₀c] at this)
        have hev : pole =ᶠ[𝓝 w] fun ζ =>
            ((χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) *
              E.g i i₀ ((A.chart i).invFun ζ) a ⟨0, hr⟩ := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqc, hqi⟩, rfl⟩
          simp [pole, (A.chart i).left_inv hqi, hqc, transMap_eq _ _ hqi, e0, Matrix.mulVec, dotProduct, Pi.single_apply]
        have htr_hol : DifferentiableAt ℂ (transMap (A.chart i) c) w :=
          (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
        have htr_val : transMap (A.chart i) c w = c.toFun x := rfl
        have hq_da : DifferentiableAt ℝ (fun z : ℂ => (χ z : ℂ) / z) (c.toFun x) := by
          have h1 : DifferentiableAt ℝ (fun z : ℂ => (χ z : ℂ)) (c.toFun x) :=
            ((Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt (x := c.toFun x)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (c.toFun x) :=
            (differentiableAt_inv (𝕜 := ℂ) hcx_ne).restrictScalars ℝ
          exact (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_mul_inv (χ z : ℂ) z)
        have hcomp_da : DifferentiableAt ℝ (fun ζ => (χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) w :=
          (htr_val ▸ hq_da).comp w (htr_hol.restrictScalars ℝ)
        have hg_hol : DifferentiableAt ℂ (fun ζ => E.g i i₀ ((A.chart i).invFun ζ) a ⟨0, hr⟩) w :=
          (E.holo i i₀ a ⟨0, hr⟩).differentiableAt ((isOpen_transDom _ _).mem_nhds
            (by simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (A.chart i₀) hxi (hc_sub hxc)))
        have hβ_eq : dbar (fun z : ℂ => (χ z : ℂ) / z) (c.toFun x) = β_pole (c.toFun x) := by
          dsimp only [β_pole]; split_ifs with h18
          · rfl
          · have hzV : c.toFun x ∈ V_χ := hcb_Vχ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
            have hev' : (fun z : ℂ => (χ z : ℂ) / z) =ᶠ[𝓝 (c.toFun x)] fun z => (1 : ℂ) / z := by
              filter_upwards [hVχo.mem_nhds hzV] with z hz; simp [hχ_one z hz]
            have h1z : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) / z) (c.toFun x) :=
              (differentiableAt_const (1 : ℂ)).div differentiableAt_id hcx_ne
            rw [dbar_congr_nhds hev', dbar_eq_zero_of_differentiableAt h1z]
        refine ⟨(hcomp_da.mul (hg_hol.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
        rw [dbar_congr_nhds hev, dbar_mul hcomp_da (hg_hol.restrictScalars ℝ),
          dbar_eq_zero_of_differentiableAt hg_hol, mul_zero, add_zero,
          show (fun ζ => (χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) =
            (fun z : ℂ => (χ z : ℂ) / z) ∘ transMap (A.chart i) c from rfl,
          dbar_comp_holomorphic (htr_val ▸ hq_da) htr_hol, htr_val, hβ_eq]
        have hboth : x ∈ c.source ∧ x ∈ (A.chart i).source := ⟨hxc, hxi⟩
        dsimp only [α]; rw [if_pos hboth]
        simp [x, (A.chart i).right_inv hw, e0]
      · have hxnotK : x ∉ c.closedSubSource (1 / 2) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) h)
        have hK12c : IsCompact (c.closedSubSource (1 / 2)) := c.isCompact_closedSubSource (by norm_num)
        have hOc := (A.chart i).toFun_image_open hK12c.isClosed.isOpen_compl
        have hev : pole =ᶠ[𝓝 w] fun _ => 0 := by
          filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnotK, hxi⟩, (A.chart i).right_inv hw⟩] with ζ hζ
          rcases hζ with ⟨q, ⟨hqK, hqi⟩, rfl⟩
          simp only [pole, (A.chart i).left_inv hqi]
          split_ifs with hqc
          · have hnot : c.toFun q ∉ tsupport χ := fun hts => hqK (by
              have hb : c.toFun q ∈ Metric.ball (0 : ℂ) (1 / 2) := hχ_sub hts
              have h1 := invFun_mem_closedSubSource c (by norm_num) (Metric.ball_subset_closedBall hb)
              rwa [c.left_inv hqc] at h1)
            simp [image_eq_zero_of_notMem_tsupport hnot]
          · rfl
        refine ⟨differentiableAt_const (0 : ℂ) |>.congr_of_eventuallyEq hev, ?_⟩
        rw [dbar_congr_nhds hev, dbar_const]; simp [α, hxc]
    have hsub_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) a - pole ζ) w :=
      hu_da.sub hpole_da_db.1
    have hda_all : DifferentiableAt ℝ (fun ζ => s₀ i ((A.chart i).invFun ζ) a) w :=
      (hh_da.restrictScalars ℝ).mul hsub_da
    refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨hda_all, ?_⟩).differentiableWithinAt
    change dbar (fun ζ => h ((A.chart i).invFun ζ) * (u.val i ((A.chart i).invFun ζ) a - pole ζ)) w = 0
    rw [dbar_mul (hh_da.restrictScalars ℝ) hsub_da,
      dbar_eq_zero_of_differentiableAt hh_da, zero_mul, zero_add,
      dbar_sub hu_da hpole_da_db.1, hpole_da_db.2]
    have hdb := congrFun (hu_dbar i x hxi) a
    dsimp only [dbarSec] at hdb
    rw [(A.chart i).right_inv hw] at hdb
    rw [hdb, sub_self, mul_zero]
  obtain ⟨g_h, hgh_da, hgh_ne, hgh_ev⟩ := hh_fac p₀ rfl i₀ hp₀i
  let w₀ := (A.chart i₀).toFun p₀
  let τ := transMap (A.chart i₀) c
  have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
    ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
      (mem_transDom_of_mem _ _ hp₀i hp₀c))).hasDerivAt
  have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hp₀i hp₀c
  have hτ0 : τ w₀ = 0 := by dsimp only [τ, w₀]; rw [transMap_eq _ _ hp₀i, hc0]
  have hlim_i₀ : Tendsto (fun w => s₀ i₀ ((A.chart i₀).invFun w)) (𝓝[≠] w₀)
      (𝓝 ((-(g_h w₀ / deriv τ w₀)) • e0)) := by
    rw [tendsto_pi_nhds]; intro a
    have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
    have h1 : Tendsto (fun w => (w - w₀) * g_h w * u.val i₀ ((A.chart i₀).invFun w) a) (𝓝[≠] w₀) (𝓝 0) := by
      have hc1 : ContinuousAt (fun w => (w - w₀) * g_h w * u.val i₀ ((A.chart i₀).invFun w) a) w₀ :=
        ((continuousAt_id.sub continuousAt_const).mul hgh_da.continuousAt).mul
          ((u.smooth i₀ a).continuousOn.continuousAt (((A.chart i₀).toFun_image_open isOpen_univ).mem_nhds
            ⟨p₀, ⟨mem_univ _, hp₀i⟩, rfl⟩))
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (g_h w / ((τ w - τ w₀) / (w - w₀))) * e0 a) (𝓝[≠] w₀)
        (𝓝 ((g_h w₀ / deriv τ w₀) * e0 a)) :=
      ((hgh_da.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div hslope hder_ne).mul tendsto_const_nhds
    have hsub_t := h1.sub h2
    rw [zero_sub] at hsub_t
    have heq_lim : -(g_h w₀ / deriv τ w₀ * e0 a) = ((-(g_h w₀ / deriv τ w₀)) • e0) a := by simp [neg_mul]
    rw [heq_lim] at hsub_t
    refine hsub_t.congr' ?_
    have hO14 := (A.chart i₀).toFun_image_open (c.isOpen_subSource (1 / 4))
    have hp₀14 := mem_subSource_of_toFun_eq_zero c (by norm_num : (0 : ℝ) < 1 / 4) hp₀c hc0
    filter_upwards [nhdsWithin_le_nhds hgh_ev, nhdsWithin_le_nhds (hO14.mem_nhds ⟨p₀, ⟨hp₀14, hp₀i⟩, rfl⟩),
      self_mem_nhdsWithin] with w hgw hw14 hne_w
    rcases hw14 with ⟨q, ⟨hq14, hqi₀⟩, rfl⟩
    have hqc := Malgrange.subSource_subset_source c (by norm_num) hq14
    have hχq : χ (c.toFun q) = 1 := hχ_one _ (hcb_Vχ (Metric.ball_subset_closedBall (toFun_mem_ball_of_subSource c hq14)))
    have hτq : τ ((A.chart i₀).toFun q) = c.toFun q := transMap_eq _ _ hqi₀
    have hτq_ne : c.toFun q ≠ 0 := fun h0 => hne_w (by
      have hqp : q = p₀ := by have := congrArg c.invFun (h0.trans hc0.symm); rwa [c.left_inv hqc, c.left_inv hp₀c] at this
      rw [hqp]; rfl)
    have hw_ne : (A.chart i₀).toFun q - w₀ ≠ 0 := sub_ne_zero.mpr hne_w
    have hEq_g : E.g i₀ i₀ q *ᵥ e0 = e0 := by rw [E.diag i₀ q hqi₀, Matrix.one_mulVec]
    dsimp only [s₀]
    rw [(A.chart i₀).left_inv hqi₀, if_pos hqc, hχq, Complex.ofReal_one, hEq_g]
    have hhq : h q = ((A.chart i₀).toFun q - w₀) * g_h ((A.chart i₀).toFun q) := by
      simpa [(A.chart i₀).left_inv hqi₀, pow_one] using hgw
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hhq, hτ0, sub_zero, hτq]
    field_simp [hτq_ne, hw_ne]
  let v₀ : Fin r → ℂ := (-(g_h w₀ / deriv τ w₀)) • e0
  let s_val : A.ι → X → (Fin r → ℂ) := fun i x =>
    if x = p₀ then E.g i i₀ p₀ *ᵥ v₀ else s₀ i x
  have hs_hol : ∀ (i : A.ι) (a : Fin r),
      DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) ((A.chart i).toFun '' (Set.univ ∩ (A.chart i).source)) := by
    intro i a
    have him : (A.chart i).toFun '' (Set.univ ∩ (A.chart i).source) = Metric.ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
      · intro hw; exact ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hw⟩, (A.chart i).right_inv hw⟩
    rw [him]
    by_cases hp₀_in : p₀ ∈ (A.chart i).source
    · let ζ₀ := (A.chart i).toFun p₀
      have hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := (A.chart i).toFun_mem_ball hp₀_in
      have hhol_p : DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) (Metric.ball (0 : ℂ) 1 \ {ζ₀}) := by
        refine (hs₀_hol i a).mono (fun w hw => ⟨hw.1, fun heq => hw.2 (by
          dsimp only [ζ₀]; rw [Set.mem_singleton_iff, ← heq, (A.chart i).right_inv hw.1])⟩) |>.congr fun w hw => ?_
        have hne : (A.chart i).invFun w ≠ p₀ := fun heq => hw.2 (by
          dsimp only [ζ₀]; rw [Set.mem_singleton_iff, ← heq, (A.chart i).right_inv hw.1])
        simp [s_val, hne]
      have hcont_ζ₀ : ContinuousAt (fun w => s_val i ((A.chart i).invFun w) a) ζ₀ := by
        refine continuousAt_of_tendsto_punctured ?_
        have hval0 : s_val i ((A.chart i).invFun ζ₀) a = (E.g i i₀ p₀ *ᵥ v₀) a := by
          rw [(A.chart i).left_inv hp₀_in]; simp [s_val]
        rw [hval0]
        let τi := transMap (A.chart i) (A.chart i₀)
        have hτi_o := isOpen_transDom (A.chart i) (A.chart i₀)
        have hζ₀T := mem_transDom_of_mem (A.chart i) (A.chart i₀) hp₀_in hp₀i
        have hτi_to : Tendsto τi (𝓝[≠] ζ₀) (𝓝[≠] w₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc := ((transMap_differentiableOn (A.chart i) (A.chart i₀)).differentiableAt (hτi_o.mem_nhds hζ₀T)).continuousAt
            simpa [τi, transMap_eq _ _ hp₀_in] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (hτi_o.mem_nhds hζ₀T), self_mem_nhdsWithin] with w hw hne
            rcases hw with ⟨q, ⟨hqi₀, hqi⟩, rfl⟩
            dsimp only [τi]; rw [transMap_eq _ _ hqi]; intro heq
            exact hne (by
              have hqp : q = p₀ := by have := congrArg (A.chart i₀).invFun heq; rwa [(A.chart i₀).left_inv hqi₀, (A.chart i₀).left_inv hp₀i] at this
              rw [hqp]; rfl)
        have hg_t : ∀ b : Fin r, Tendsto (fun w => E.g i i₀ ((A.chart i).invFun w) a b) (𝓝[≠] ζ₀) (𝓝 (E.g i i₀ p₀ a b)) := fun b => by
          have hc := ((E.holo i i₀ a b).continuousOn.continuousAt (hτi_o.mem_nhds hζ₀T))
          simpa [(A.chart i).left_inv hp₀_in] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hs_t : Tendsto (fun w => ∑ b : Fin r, E.g i i₀ ((A.chart i).invFun w) a b * s₀ i₀ ((A.chart i₀).invFun (τi w)) b)
            (𝓝[≠] ζ₀) (𝓝 ((E.g i i₀ p₀ *ᵥ v₀) a)) :=
          tendsto_finset_sum Finset.univ fun b _ => (hg_t b).mul ((tendsto_pi_nhds.mp (hlim_i₀.comp hτi_to)) b)
        refine hs_t.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hτi_o.mem_nhds hζ₀T), self_mem_nhdsWithin] with w hw hne
        rcases hw with ⟨q, ⟨hqi₀, hqi⟩, rfl⟩
        have hqp : q ≠ p₀ := fun h => hne (by rw [h]; rfl)
        rw [(A.chart i).left_inv hqi, show s_val i q = s₀ i q from if_neg hqp, hs₀_compat i i₀ q hqi hqi₀]
        simp only [Matrix.mulVec, dotProduct, τi, transMap_eq _ _ hqi, (A.chart i₀).left_inv hqi₀]
      exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds hζ₀)).mp ⟨hhol_p, hcont_ζ₀⟩
    · refine (hs₀_hol i a).mono (fun w hw => ⟨hw, fun heq => hp₀_in (heq ▸ (A.chart i).mem_source_of_invFun hw)⟩) |>.congr fun w hw => ?_
      have hne : (A.chart i).invFun w ≠ p₀ := fun heq => hp₀_in (heq ▸ (A.chart i).mem_source_of_invFun hw)
      simp [s_val, hne]
  refine ⟨{ val := s_val, holo := hs_hol, compat := fun i j x _ hxi hxj => ?_ }, p₀, i₀, hp₀i, ?_⟩
  · dsimp only [s_val]; split_ifs with hxp
    · rw [hxp, Matrix.mulVec_mulVec, E.cocycle i j i₀ p₀ (hxp ▸ hxi) (hxp ▸ hxj) hp₀i]
    · exact hs₀_compat i j x hxi hxj
  · dsimp only [s_val]; rw [if_pos rfl, E.diag i₀ p₀ hp₀i, Matrix.one_mulVec]
    intro h0
    have h0' := congrFun h0 ⟨0, hr⟩
    simp only [v₀, e0, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply, neg_eq_zero] at h0'
    exact div_ne_zero hgh_ne hder_ne h0'
theorem exists_nowhere_vanishing_holoSec (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    {A : HoloAtlas X} {r : ℕ} (hr : 0 < r) (E : HoloCocycle A r) :
    ∃ s : HoloSec E Set.univ, ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → s.val i x ≠ 0 := by
  classical
  obtain ⟨s₁, p₀, i₀, hp₀i, hs₁_ne⟩ := exists_nonzero_holoSec hnc hMal hr E
  let Z : Set X := { x : X | ∀ i : A.ι, x ∈ (A.chart i).source → s₁.val i x = 0 }
  have hord_at : ∀ p : X, ∃ m_p : ℕ,
      (p ∈ Z ↔ 0 < m_p) ∧
      ∀ (i : A.ι), p ∈ (A.chart i).source →
        ∃ (q : ℂ → (Fin r → ℂ)),
          (∀ a, DifferentiableAt ℂ (fun w => q w a) ((A.chart i).toFun p)) ∧
          q ((A.chart i).toFun p) ≠ 0 ∧
          (fun w => s₁.val i ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun p)]
            fun w => (w - (A.chart i).toFun p) ^ m_p • q w := by
    intro p
    let i := (A.cover p).choose
    have hpi : p ∈ (A.chart i).source := (A.cover p).choose_spec
    let w₀ := (A.chart i).toFun p
    have him : (A.chart i).toFun '' (Set.univ ∩ (A.chart i).source) = Metric.ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
      · intro hw; exact ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hw⟩, (A.chart i).right_inv hw⟩
    have han : ∀ a : Fin r, AnalyticAt ℂ (fun w => s₁.val i ((A.chart i).invFun w) a) w₀ := fun a =>
      ((s₁.holo i a).analyticOnNhd ((A.chart i).toFun_image_open isOpen_univ)) w₀ ⟨p, ⟨mem_univ _, hpi⟩, rfl⟩
    let nz : Finset (Fin r) := Finset.univ.filter fun a => ¬ ((fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0)
    have hnz : nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ a : Fin r, (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0 := fun a => by
        by_contra hne
        have : a ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
        rw [hempty] at this; exact Finset.notMem_empty a this
      have hall_ev : ∀ᶠ w in 𝓝 w₀, ∀ a : Fin r, s₁.val i ((A.chart i).invFun w) a = 0 :=
        Filter.eventually_all.mpr hall0
      obtain ⟨δ, hδ_pos, hδ_zero⟩ := Metric.eventually_nhds_iff.mp
        (hall_ev.and (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)))
      let V := (A.chart i).invFun '' Metric.ball w₀ δ
      have hVo : IsOpen V := by
        have heq : V = (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball w₀ δ := by
          ext x; constructor
          · rintro ⟨w, hw, rfl⟩
            have hw1 := (hδ_zero hw).2
            exact ⟨(A.chart i).mem_source_of_invFun hw1, by simpa [(A.chart i).right_inv hw1] using hw⟩
          · rintro ⟨hxi, hwb⟩
            exact ⟨(A.chart i).toFun x, hwb, (A.chart i).left_inv hxi⟩
        rw [heq]
        exact (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have hVne : V.Nonempty := ⟨p, w₀, Metric.mem_ball_self hδ_pos, (A.chart i).left_inv hpi⟩
      have hVzero : ∀ j x, x ∈ V → x ∈ (A.chart j).source → s₁.val j x = 0 := by
        rintro j _ ⟨w, hw, rfl⟩ hxj
        have hwi := (A.chart i).mem_source_of_invFun (hδ_zero hw).2
        rw [s₁.compat j i _ (mem_univ _) hxj hwi]
        have h0 : s₁.val i ((A.chart i).invFun w) = 0 := funext fun a => (hδ_zero hw).1 a
        rw [h0, Matrix.mulVec_zero]
      have hcc_univ : connectedComponentIn Set.univ p = Set.univ := by
        rw [connectedComponentIn_univ]
        exact eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ p))
      exact hs₁_ne (HoloSec.eq_zero_on_connectedComponent isOpen_univ s₁ (mem_univ p) hVo hVne
        (by rw [hcc_univ]; exact subset_univ _) hVzero i₀ p₀ (by rw [hcc_univ]; exact mem_univ _) hp₀i)
    have hfac_a : ∀ a : Fin r, a ∈ nz → ∃ (n : ℕ) (g : ℂ → ℂ),
        AnalyticAt ℂ g w₀ ∧ g w₀ ≠ 0 ∧
        (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ n * g w := fun a ha => by
      have hne : ¬ ((fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0) := (Finset.mem_filter.mp ha).2
      obtain ⟨n, g, hg_an, hg_ne, hgev⟩ := (han a).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
      exact ⟨n, g, hg_an, hg_ne, hgev.mono fun w hw => by simpa [smul_eq_mul] using hw⟩
    let n_of : Fin r → ℕ := fun a => if ha : a ∈ nz then Classical.choose (hfac_a a ha) else 0
    let m_p : ℕ := nz.inf' hnz n_of
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hnz n_of
    have hqi_ex : ∀ a : Fin r, ∃ q_a : ℂ → ℂ, DifferentiableAt ℂ q_a w₀ ∧
        (a = a₀ → q_a w₀ ≠ 0) ∧
        (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ m_p * q_a w := fun a => by
      by_cases ha : a ∈ nz
      · obtain ⟨g, hg_an, hg_ne, hgev⟩ := Classical.choose_spec (hfac_a a ha)
        let na := Classical.choose (hfac_a a ha)
        have hle : m_p ≤ na := by
          have : m_p ≤ n_of a := Finset.inf'_le n_of ha
          simpa [n_of, ha, na] using this
        refine ⟨fun w => (w - w₀) ^ (na - m_p) * g w,
          ((differentiableAt_id.sub (differentiableAt_const w₀)).pow _).mul hg_an.differentiableAt,
          fun heq => ?_, hgev.mono fun w hw => ?_⟩
        · have hmeq : m_p = na := by dsimp only [m_p]; rw [ha₀_eq, ← heq]; simp [n_of, ha, na]
          dsimp only; rw [hmeq, Nat.sub_self, pow_zero, one_mul]; exact hg_ne
        · dsimp only at hw ⊢; rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      · have hev0 : (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0 := by
          by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        refine ⟨fun _ => 0, differentiableAt_const 0, fun heq => (ha (heq ▸ ha₀_mem)).elim,
          hev0.mono fun w hw => by simp [hw]⟩
    choose q_i hqi_da hqi_a0 hqi_ev using hqi_ex
    have hqi_ne : (fun a => q_i a w₀) ≠ 0 := fun h0 => hqi_a0 a₀ rfl (congrFun h0 a₀)
    have hchart_j : ∀ (j : A.ι), p ∈ (A.chart j).source →
        ∃ (q : ℂ → (Fin r → ℂ)),
          (∀ a, DifferentiableAt ℂ (fun w => q w a) ((A.chart j).toFun p)) ∧
          q ((A.chart j).toFun p) ≠ 0 ∧
          (fun w => s₁.val j ((A.chart j).invFun w)) =ᶠ[𝓝 ((A.chart j).toFun p)]
            fun w => (w - (A.chart j).toFun p) ^ m_p • q w := by
      intro j hpj
      let ζ₀ := (A.chart j).toFun p
      let τ := transMap (A.chart j) (A.chart i)
      have hTd := isOpen_transDom (A.chart j) (A.chart i)
      have hζ₀T := mem_transDom_of_mem (A.chart j) (A.chart i) hpj hpi
      have hτ_an : AnalyticAt ℂ τ ζ₀ :=
        ((transMap_differentiableOn _ _).analyticOnNhd hTd) ζ₀ hζ₀T
      have hτ0 : τ ζ₀ = w₀ := transMap_eq _ _ hpj
      have hτ_d : HasDerivAt τ (deriv τ ζ₀) ζ₀ := hτ_an.differentiableAt.hasDerivAt
      have hder_ne : deriv τ ζ₀ ≠ 0 := transMap_deriv_ne_zero _ _ hpj hpi
      let q_τ : ℂ → ℂ := fun ζ => if ζ = ζ₀ then deriv τ ζ₀ else (τ ζ - w₀) / (ζ - ζ₀)
      have hqτ_da : DifferentiableAt ℂ q_τ ζ₀ := by
        have hhol_p : DifferentiableOn ℂ q_τ (transDom (A.chart j) (A.chart i) \ {ζ₀}) := by
          have h1 : DifferentiableOn ℂ (fun ζ => (τ ζ - w₀) / (ζ - ζ₀)) (transDom (A.chart j) (A.chart i) \ {ζ₀}) :=
            ((transMap_differentiableOn _ _).mono Set.sdiff_subset |>.sub (differentiableOn_const w₀)).div
              (differentiableOn_id.sub (differentiableOn_const ζ₀)) (fun ζ hζ => sub_ne_zero.mpr hζ.2)
          exact h1.congr fun ζ hζ => by dsimp only [q_τ]; rw [if_neg (show ζ ≠ ζ₀ from hζ.2)]
        have hcont : ContinuousAt q_τ ζ₀ := by
          refine continuousAt_of_tendsto_punctured ?_; simp only [q_τ, if_pos rfl]
          have hs : Tendsto (fun ζ => (τ ζ - w₀) / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 (deriv τ ζ₀)) :=
            (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun ζ => by rw [slope_def_field, hτ0]
          exact hs.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact (if_neg (show ζ ≠ ζ₀ from hζ)).symm)
        exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hTd.mem_nhds hζ₀T)).mp ⟨hhol_p, hcont⟩).differentiableAt (hTd.mem_nhds hζ₀T)
      let q_j : ℂ → (Fin r → ℂ) := fun ζ =>
        (q_τ ζ) ^ m_p • (E.g j i ((A.chart j).invFun ζ) *ᵥ fun b => q_i b (τ ζ))
      refine ⟨q_j, fun a => ?_, ?_, ?_⟩
      · change DifferentiableAt ℂ (fun ζ => q_τ ζ ^ m_p * ∑ b : Fin r, E.g j i ((A.chart j).invFun ζ) a b * q_i b (τ ζ)) ζ₀
        refine (hqτ_da.pow m_p).mul (DifferentiableAt.fun_sum fun b _ => ?_)
        exact ((E.holo j i a b).differentiableAt (hTd.mem_nhds hζ₀T)).mul
          ((hτ0 ▸ hqi_da b).comp ζ₀ hτ_an.differentiableAt)
      · intro h0
        have hqτ0 : (q_τ ζ₀) ^ m_p ≠ 0 := pow_ne_zero _ (by simpa [q_τ] using hder_ne)
        have hmv0 : E.g j i ((A.chart j).invFun ζ₀) *ᵥ (fun b => q_i b (τ ζ₀)) = 0 :=
          (smul_eq_zero.mp h0).resolve_left hqτ0
        rw [(A.chart j).left_inv hpj, hτ0] at hmv0
        have h1 := congrArg (fun v => E.g i j p *ᵥ v) hmv0
        rw [Matrix.mulVec_mulVec, E.cocycle i j i p hpi hpj hpi, E.diag i p hpi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact hqi_ne h1
      · have hτ_cont : Tendsto τ (𝓝 ζ₀) (𝓝 w₀) := hτ0 ▸ hτ_an.continuousAt.tendsto
        have hall_qi : ∀ᶠ w in 𝓝 w₀, ∀ b : Fin r, s₁.val i ((A.chart i).invFun w) b = (w - w₀) ^ m_p * q_i b w :=
          Filter.eventually_all.mpr hqi_ev
        filter_upwards [hTd.mem_nhds hζ₀T, hτ_cont.eventually hall_qi] with ζ hζT hζq
        rcases hζT with ⟨x, ⟨hxi, hxj⟩, rfl⟩
        rw [(A.chart j).left_inv hxj, s₁.compat j i x (mem_univ x) hxj hxi]
        have hτx : τ ((A.chart j).toFun x) = (A.chart i).toFun x := transMap_eq _ _ hxj
        have hsi_eq : s₁.val i x = (τ ((A.chart j).toFun x) - w₀) ^ m_p • (fun b => q_i b (τ ((A.chart j).toFun x))) := by
          ext b; have hb := hζq b; simp only [hτx, (A.chart i).left_inv hxi] at hb ⊢; exact hb
        have hfac_τ : τ ((A.chart j).toFun x) - w₀ = ((A.chart j).toFun x - ζ₀) * q_τ ((A.chart j).toFun x) := by
          dsimp only [q_τ]; split_ifs with heq
          · rw [heq, hτ0, sub_self, sub_self, zero_mul]
          · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr heq)]
        rw [hsi_eq, Matrix.mulVec_smul, hfac_τ, mul_pow, mul_smul]
        dsimp only [q_j]; rw [(A.chart j).left_inv hxj]
    refine ⟨m_p, ⟨fun hpZ => ?_, fun hm_pos j hpj => ?_⟩, hchart_j⟩
    · by_contra h0; have hm0 : m_p = 0 := by omega
      obtain ⟨q, _, hqne, hqev⟩ := hchart_j i hpi
      have hself := hqev.self_of_nhds
      dsimp only at hself
      rw [(A.chart i).left_inv hpi, hm0, pow_zero, one_smul] at hself
      exact hqne (hself.symm.trans (hpZ i hpi))
    · obtain ⟨q, _, _, hqev⟩ := hchart_j j hpj
      have hself := hqev.self_of_nhds
      dsimp only at hself
      rw [(A.chart j).left_inv hpj, sub_self, zero_pow hm_pos.ne', zero_smul] at hself
      exact hself
  choose m_of hm_iff hm_fac using hord_at
  have hZ_fin : ∀ K : Set X, IsCompact K → (Z ∩ K).Finite := fun K hKc => by
    have hdisj : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ≠ p → x ∉ Z := fun p => by
      obtain ⟨i, hpi⟩ := A.cover p
      obtain ⟨q, hq_da, hq_ne, hq_ev⟩ := hm_fac p i hpi
      have hex_a : ∃ a : Fin r, q ((A.chart i).toFun p) a ≠ 0 := by
        by_contra hall; push Not at hall; exact hq_ne (funext hall)
      obtain ⟨a, ha_ne⟩ := hex_a
      have hq_nz : ∀ᶠ w in 𝓝 ((A.chart i).toFun p), q w a ≠ 0 :=
        (hq_da a).continuousAt.eventually_ne ha_ne
      obtain ⟨δ, hδ_pos, hδ_all⟩ := Metric.eventually_nhds_iff.mp
        ((hq_ev.and hq_nz).and (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)))
      let U := (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun p) δ
      refine ⟨U, (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball,
        ⟨hpi, Metric.mem_ball_self hδ_pos⟩, fun x ⟨hxi, hxb⟩ hxp hxZ => ?_⟩
      have h1 := hδ_all hxb
      have hEq := congrFun h1.1.1 a
      dsimp only at hEq
      rw [(A.chart i).left_inv hxi, hxZ i hxi] at hEq
      have hne_w : (A.chart i).toFun x - (A.chart i).toFun p ≠ 0 := sub_ne_zero.mpr fun h => hxp (by
        have := congrArg (A.chart i).invFun h; rwa [(A.chart i).left_inv hxi, (A.chart i).left_inv hpi] at this)
      exact mul_ne_zero (pow_ne_zero _ hne_w) h1.1.2 hEq.symm
    choose U hUo hpU hU_iso using hdisj
    obtain ⟨F, hF⟩ := hKc.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hpU x⟩)
    refine (F.finite_toSet).subset fun x ⟨hxZ, hxK⟩ => ?_
    obtain ⟨p, hpF, hxpU⟩ := mem_iUnion₂.mp (hF hxK)
    by_cases hxp : x = p
    · exact hxp ▸ hpF
    · exact (hU_iso p x hxpU hxp hxZ).elim
  obtain ⟨h, hh_hol, hh_nz, hh_fac⟩ := weierstrass_theorem hnc hMal A Z hZ_fin m_of (fun p hp => (hm_iff p).mp hp)
  let s_val : A.ι → X → (Fin r → ℂ) := fun i x =>
    if hxZ : x ∈ Z then
      if hxi : x ∈ (A.chart i).source then
        (Classical.choose (hh_fac x hxZ i hxi) ((A.chart i).toFun x))⁻¹ •
          Classical.choose (hm_fac x i hxi) ((A.chart i).toFun x)
      else 0
    else (h x)⁻¹ • s₁.val i x
  have hs_loc : ∀ (i : A.ι) (p : X), p ∈ (A.chart i).source →
      s_val i p ≠ 0 ∧
      Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w))
        (𝓝[≠] ((A.chart i).toFun p)) (𝓝 (s_val i p)) ∧
      DifferentiableAt ℂ (fun w => s_val i ((A.chart i).invFun w)) ((A.chart i).toFun p) := by
    intro i p hpi
    let w₀ := (A.chart i).toFun p
    have hZ_iso : ∀ᶠ w in 𝓝[≠] w₀, (A.chart i).invFun w ∉ Z ∧ w ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨q, hq_da, hq_ne, hq_ev⟩ := hm_fac p i hpi
      have hex_a : ∃ a : Fin r, q w₀ a ≠ 0 := by by_contra h; push Not at h; exact hq_ne (funext h)
      obtain ⟨a, ha_ne⟩ := hex_a
      filter_upwards [nhdsWithin_le_nhds hq_ev, nhdsWithin_le_nhds ((hq_da a).continuousAt.eventually_ne ha_ne),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)), self_mem_nhdsWithin]
        with w h1 h2 h3 h4
      refine ⟨fun hwZ => ?_, h3⟩
      have hEq := congrFun h1 a
      rw [hwZ i ((A.chart i).mem_source_of_invFun h3)] at hEq
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h4)) h2 hEq.symm
    have hne_and_lim : s_val i p ≠ 0 ∧
        Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) (𝓝[≠] w₀) (𝓝 (s_val i p)) := by
      by_cases hpZ : p ∈ Z
      · let gh := Classical.choose (hh_fac p hpZ i hpi)
        obtain ⟨hgh_da, hgh_ne, hgh_ev⟩ := Classical.choose_spec (hh_fac p hpZ i hpi)
        let q := Classical.choose (hm_fac p i hpi)
        obtain ⟨hq_da, hq_ne, hq_ev⟩ := Classical.choose_spec (hm_fac p i hpi)
        have hval : s_val i p = (gh w₀)⁻¹ • q w₀ := by simp only [s_val, dif_pos hpZ, dif_pos hpi]; rfl
        rw [hval]
        refine ⟨smul_ne_zero (inv_ne_zero hgh_ne) hq_ne, ?_⟩
        have ht : Tendsto (fun w => (gh w)⁻¹ • q w) (𝓝[≠] w₀) (𝓝 ((gh w₀)⁻¹ • q w₀)) :=
          ((hgh_da.continuousAt.inv₀ hgh_ne).smul (continuousAt_pi.mpr fun a => (hq_da a).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
        refine ht.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hgh_ev, nhdsWithin_le_nhds hq_ev, self_mem_nhdsWithin] with w h1 h2 hne
        rw [h1, h2, _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hne)), mul_one]
      · have hval : s_val i p = (h p)⁻¹ • s₁.val i p := by simp [s_val, hpZ]
        rw [hval]
        have hs1_ne : s₁.val i p ≠ 0 := by
          intro h0; exact hpZ fun j hpj => by rw [s₁.compat j i p (mem_univ _) hpj hpi, h0, Matrix.mulVec_zero]
        refine ⟨smul_ne_zero (inv_ne_zero (hh_nz p hpZ)) hs1_ne, ?_⟩
        have hc : ContinuousAt (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) w₀ :=
          (((hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi))).continuousAt.inv₀
            (by simpa [(A.chart i).left_inv hpi] using hh_nz p hpZ)).smul
            (continuousAt_pi.mpr fun a => ((s₁.holo i a).differentiableAt
              (((A.chart i).toFun_image_open isOpen_univ).mem_nhds ⟨p, ⟨mem_univ _, hpi⟩, rfl⟩)).continuousAt)
        have ht : Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) (𝓝[≠] w₀)
            (𝓝 ((h ((A.chart i).invFun w₀))⁻¹ • s₁.val i ((A.chart i).invFun w₀))) := hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa [w₀, (A.chart i).left_inv hpi] using ht
    refine ⟨hne_and_lim.1, hne_and_lim.2, ?_⟩
    rw [differentiableAt_pi]; intro a
    have hZ_iso' := hZ_iso
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hZ_iso'
    obtain ⟨δ, hδ_pos, hδ_all⟩ := hZ_iso'
    have hhol_p : DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) (Metric.ball w₀ δ \ {w₀}) := by
      have h1 : DifferentiableOn ℂ (fun w => (h ((A.chart i).invFun w))⁻¹ * s₁.val i ((A.chart i).invFun w) a) (Metric.ball w₀ δ \ {w₀}) := by
        intro w ⟨hwb, hwne⟩
        have hprop := hδ_all (Metric.mem_ball.mp hwb) hwne
        have hda_h := (hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds hprop.2)
        have hda_s := (s₁.holo i a).differentiableAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
          ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hprop.2⟩, (A.chart i).right_inv hprop.2⟩)
        exact ((hda_h.inv (hh_nz _ hprop.1)).mul hda_s).differentiableWithinAt
      exact h1.congr fun w ⟨hwb, hwne⟩ => by simp [s_val, (hδ_all (Metric.mem_ball.mp hwb) hwne).1]
    have hcont_w₀ : ContinuousAt (fun w => s_val i ((A.chart i).invFun w) a) w₀ := by
      refine continuousAt_of_tendsto_punctured ?_
      rw [(A.chart i).left_inv hpi]
      refine ((tendsto_pi_nhds.mp hne_and_lim.2) a).congr' ?_
      filter_upwards [hZ_iso] with w hw; simp [s_val, hw.1]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp ⟨hhol_p, hcont_w₀⟩).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  refine ⟨{ val := s_val, holo := fun i a w hw => ?_, compat := fun i j x _ hxi hxj => ?_ },
    fun i x hxi => (hs_loc i x hxi).1⟩
  · rcases hw with ⟨p, ⟨_, hpi⟩, rfl⟩
    exact ((differentiableAt_pi.mp (hs_loc i p hpi).2.2) a).differentiableWithinAt
  ·
    let w₀ := (A.chart i).toFun x
    let τ := transMap (A.chart i) (A.chart j)
    have hTd := isOpen_transDom (A.chart i) (A.chart j)
    have hwT := mem_transDom_of_mem (A.chart i) (A.chart j) hxi hxj
    have hτ_to : Tendsto τ (𝓝[≠] w₀) (𝓝[≠] ((A.chart j).toFun x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := ((transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)).continuousAt
        simpa [τ, transMap_eq _ _ hxi] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (hTd.mem_nhds hwT), self_mem_nhdsWithin] with w hw hne
        rcases hw with ⟨q, ⟨hqj, hqi⟩, rfl⟩
        dsimp only [τ]; rw [transMap_eq _ _ hqi]; intro heq
        exact hne (by
          have hqx : q = x := by have := congrArg (A.chart j).invFun heq; rwa [(A.chart j).left_inv hqj, (A.chart j).left_inv hxj] at this
          rw [hqx]; rfl)
    have ht1 := (hs_loc i x hxi).2.1
    have ht2 : Tendsto (fun w => E.g i j ((A.chart i).invFun w) *ᵥ ((h ((A.chart j).invFun (τ w)))⁻¹ • s₁.val j ((A.chart j).invFun (τ w))))
        (𝓝[≠] w₀) (𝓝 (E.g i j x *ᵥ s_val j x)) := by
      have hg_t : ∀ a b : Fin r, Tendsto (fun w => E.g i j ((A.chart i).invFun w) a b) (𝓝[≠] w₀) (𝓝 (E.g i j x a b)) := fun a b => by
        have hc := ((E.holo i j a b).continuousOn.continuousAt (hTd.mem_nhds hwT))
        simpa [(A.chart i).left_inv hxi] using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_pi_nhds]; intro a
      exact tendsto_finset_sum Finset.univ fun b _ => (hg_t a b).mul ((tendsto_pi_nhds.mp ((hs_loc j x hxj).2.1.comp hτ_to)) b)
    have hev : (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) =ᶠ[𝓝[≠] w₀]
        fun w => E.g i j ((A.chart i).invFun w) *ᵥ ((h ((A.chart j).invFun (τ w)))⁻¹ • s₁.val j ((A.chart j).invFun (τ w))) := by
      filter_upwards [nhdsWithin_le_nhds (hTd.mem_nhds hwT)] with w hw
      rcases hw with ⟨q, ⟨hqj, hqi⟩, rfl⟩
      dsimp only [τ]
      rw [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (A.chart j).left_inv hqj,
        Matrix.mulVec_smul, ← s₁.compat i j q (mem_univ q) hqi hqj]
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
def frameMat {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  Matrix.of fun a b => if b = 0 then v a else if σ a = b then 1 else 0
def frameMatInv {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  Matrix.of fun a b =>
    if σ b = 0 then (if a = 0 then (v a₀)⁻¹ else -v (σ a) * (v a₀)⁻¹)
    else if a = σ b then 1 else 0
lemma frameMat_mul_inv {k : ℕ} (a₀ : Fin (k + 1)) {v : Fin (k + 1) → ℂ} (hv : v a₀ ≠ 0) :
    frameMat a₀ v * frameMatInv a₀ v = 1 := by
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  have hσ_def : Equiv.swap (0 : Fin (k + 1)) a₀ = σ := rfl
  ext a b; simp only [Matrix.mul_apply, frameMat, frameMatInv, Matrix.of_apply, Matrix.one_apply, hσ_def]
  rw [Fin.sum_univ_succ]
  by_cases hσb : σ b = 0
  · have hb : b = a₀ := by simpa [σ] using congrArg σ hσb
    rw [hb] at hσb ⊢
    simp only [hσb, ↓reduceIte, Fin.succ_ne_zero]
    have hsum : ∑ i : Fin k, (if σ a = i.succ then (1 : ℂ) else 0) * (-v (σ i.succ) * (v a₀)⁻¹) =
        if σ a = 0 then 0 else -v a * (v a₀)⁻¹ := by
      by_cases hσa : σ a = 0
      · rw [if_pos hσa]; exact Finset.sum_eq_zero fun i _ => by rw [hσa, if_neg (Fin.succ_ne_zero i).symm, zero_mul]
      · rw [if_neg hσa]
        obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hσa
        rw [Finset.sum_eq_single i₀]
        · rw [← hi₀, if_pos rfl, one_mul, hi₀]; simp [σ]
        · intro i _ hne; rw [if_neg (fun h => hne (Fin.succ_injective _ (h.symm.trans hi₀.symm))), zero_mul]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsum]; by_cases ha : a = a₀
    · rw [ha]; have hσa : σ a₀ = 0 := Equiv.swap_apply_right 0 a₀
      rw [if_pos hσa, if_pos rfl, add_zero, mul_inv_cancel₀ hv]
    · have hσa : σ a ≠ 0 := fun h => ha (by simpa [σ] using congrArg σ h)
      rw [if_neg hσa, if_neg ha]; ring
  · simp only [hσb, ↓reduceIte, Fin.succ_ne_zero]
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hσb
    have h0 : (if (0 : Fin (k + 1)) = σ b then (1 : ℂ) else 0) = 0 := if_neg (Ne.symm hσb)
    rw [h0, mul_zero, zero_add, Finset.sum_eq_single i₀]
    · rw [hi₀, if_pos rfl, mul_one]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hab, if_neg (fun h => hab (σ.injective h))]
    · intro i _ hne
      have hi_ne : i.succ ≠ σ b := fun h => hne (Fin.succ_injective _ (h.trans hi₀.symm))
      simp [hi_ne]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
lemma frameMatInv_mul {k : ℕ} (a₀ : Fin (k + 1)) {v : Fin (k + 1) → ℂ} (hv : v a₀ ≠ 0) :
    frameMatInv a₀ v * frameMat a₀ v = 1 := by
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  have hσ_def : Equiv.swap (0 : Fin (k + 1)) a₀ = σ := rfl
  ext a b; simp only [Matrix.mul_apply, frameMat, frameMatInv, Matrix.of_apply, Matrix.one_apply, hσ_def]
  by_cases hb0 : b = 0
  · subst hb0; simp only [↓reduceIte]
    have hsum : ∑ c : Fin (k + 1), (if σ c = 0 then (if a = 0 then (v a₀)⁻¹ else -v (σ a) * (v a₀)⁻¹)
        else if a = σ c then 1 else 0) * v c = if a = 0 then 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      have hσa0 : σ a₀ = 0 := Equiv.swap_apply_right 0 a₀
      rw [if_pos hσa0]
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hv]
        have hrest : ∑ c ∈ Finset.univ.erase a₀, (if σ c = 0 then (v a₀)⁻¹ else if (0 : Fin (k + 1)) = σ c then 1 else 0) * v c = 0 :=
          Finset.sum_eq_zero fun c hc => by
            have hne : c ≠ a₀ := (Finset.mem_erase.mp hc).1
            have hσc : σ c ≠ 0 := fun h => hne (by simpa [σ] using congrArg σ h)
            simp [hσc, Ne.symm hσc]
        rw [hrest, add_zero]
      · rw [if_neg ha0, if_neg ha0]
        have hσa_ne : σ a ≠ a₀ := fun h => ha0 (by simpa [σ] using congrArg σ h)
        have hmem : σ a ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨hσa_ne, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (σ a)]
        · have hσ2 : σ (σ a) = a := Equiv.swap_apply_self ..
          rw [hσ2, if_neg ha0, if_pos rfl, one_mul]; field_simp [hv]; ring
        · intro c hc hne
          have hc_ne : c ≠ a₀ := (Finset.mem_erase.mp hc).1
          have hσc : σ c ≠ 0 := fun h => hc_ne (by simpa [σ] using congrArg σ h)
          rw [if_neg hσc, if_neg (fun h => hne (by simpa [σ] using congrArg σ h.symm)), zero_mul]
        · intro h; exact (h hmem).elim
    exact hsum
  · simp only [hb0, ↓reduceIte]
    rw [Finset.sum_eq_single (σ b)]
    · have hσ2 : σ (σ b) = b := Equiv.swap_apply_self ..
      rw [hσ2, if_neg hb0, if_pos rfl, mul_one]
    · intro c _ hne
      have hσcb : σ c ≠ b := fun h => hne (by simpa [σ] using congrArg σ h)
      simp [hσcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
lemma frameMat_mulVec_single_zero {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) :
    frameMat a₀ v *ᵥ Pi.single 0 (1 : ℂ) = v := by
  ext a; simp [frameMat, Matrix.mulVec, dotProduct, Pi.single_apply]
theorem exists_holoCocycle_trivialization (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X) :
    ∀ (r : ℕ) (A : HoloAtlas X) (E : HoloCocycle A r),
      ∃ H : A.ι → X → Matrix (Fin r) (Fin r) ℂ,
        (∀ i a b, DifferentiableOn ℂ (fun z => H i ((A.chart i).invFun z) a b) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ i x, x ∈ (A.chart i).source → IsUnit (H i x)) ∧
        (∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → H i x = E.g i j x * H j x) := by
  intro r
  induction r with
  | zero =>
    intro A E
    refine ⟨fun _ _ => 1, fun _ a => Fin.elim0 a, fun _ _ _ => isUnit_one, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    intro A E
    classical
    obtain ⟨s, hs_nz⟩ := exists_nowhere_vanishing_holoSec hnc hMal (Nat.succ_pos k) E
    have href : ∀ x : X, ∃ (i_x : A.ι) (a_x : Fin (k + 1)) (c_x : DiscChart X),
        x ∈ c_x.source ∧ c_x.source ⊆ (A.chart i_x).source ∧
        ∀ y ∈ c_x.source, s.val i_x y a_x ≠ 0 := fun x => by
      obtain ⟨i_x, hxi⟩ := A.cover x
      have hex_a : ∃ a : Fin (k + 1), s.val i_x x a ≠ 0 := by
        by_contra h; push Not at h; exact hs_nz i_x x hxi (funext h)
      obtain ⟨a_x, ha_ne⟩ := hex_a
      have hcont : ContinuousOn (fun y => s.val i_x y a_x) (A.chart i_x).source := by
        have h1 := ((s.holo i_x a_x).continuousOn).comp (A.chart i_x).continuousOn_toFun
          (fun y hy => ⟨y, ⟨mem_univ y, hy⟩, rfl⟩)
        exact h1.congr fun y hy => by dsimp only [Function.comp_apply]; rw [(A.chart i_x).left_inv hy]
      have hOo : IsOpen ((A.chart i_x).source ∩ (fun y => s.val i_x y a_x) ⁻¹' {0}ᶜ) :=
        hcont.isOpen_inter_preimage (A.chart i_x).isOpen_source isClosed_singleton.isOpen_compl
      obtain ⟨c_x, hxc, _, hcl⟩ := exists_discChart_subset hOo ⟨hxi, ha_ne⟩
      exact ⟨i_x, a_x, c_x, hxc, subset_closure.trans (hcl.trans inter_subset_left),
        fun y hy => (hcl (subset_closure hy)).2⟩
    choose iOf aOf cOf hc_mem hc_sub hs_coord_ne using href
    obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : X => (cOf x).source) (fun x => (cOf x).isOpen_source)
    let A' : HoloAtlas X :=
      { ι := S
        countable_ι := hSc.to_subtype
        chart := fun x => cOf x.1
        cover := fun p => by
          have hp : p ∈ ⋃ x ∈ S, (cOf x).source := hScov ▸ mem_iUnion.mpr ⟨p, hc_mem p⟩
          rcases mem_iUnion₂.mp hp with ⟨x, hxS, hpx⟩
          exact ⟨⟨x, hxS⟩, hpx⟩ }
    let P : X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y => frameMat (aOf x) (s.val (iOf x) y)
    let Pinv : X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y => frameMatInv (aOf x) (s.val (iOf x) y)
    have hP_hol : ∀ (x : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => P x ((cOf x).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      dsimp only [P, frameMat, Matrix.of_apply]
      split_ifs
      · have hsub : Metric.ball (0 : ℂ) 1 ⊆ transDom (cOf x) (A.chart (iOf x)) := fun w hw => by
          have hys := (cOf x).mem_source_of_invFun hw
          exact ⟨(cOf x).invFun w, ⟨hc_sub x hys, hys⟩, (cOf x).right_inv hw⟩
        have hmaps : MapsTo (transMap (cOf x) (A.chart (iOf x))) (Metric.ball (0 : ℂ) 1)
            ((A.chart (iOf x)).toFun '' (Set.univ ∩ (A.chart (iOf x)).source)) := fun w hw => by
          have hys := (cOf x).mem_source_of_invFun hw
          exact ⟨(cOf x).invFun w, ⟨mem_univ _, hc_sub x hys⟩, rfl⟩
        exact ((s.holo (iOf x) a).comp ((transMap_differentiableOn _ _).mono hsub) hmaps).congr fun w hw => by
          simp [transMap, (A.chart (iOf x)).left_inv (hc_sub x ((cOf x).mem_source_of_invFun hw))]
      · exact differentiableOn_const 1
      · exact differentiableOn_const 0
    have hPinv_hol : ∀ (x : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => Pinv x ((cOf x).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      dsimp only [Pinv, frameMatInv, Matrix.of_apply]
      have hs_c : ∀ c : Fin (k + 1), DifferentiableOn ℂ (fun w => s.val (iOf x) ((cOf x).invFun w) c) (Metric.ball (0 : ℂ) 1) :=
        fun c => by simpa [P, frameMat] using hP_hol x c 0
      split_ifs
      · exact (hs_c (aOf x)).inv fun w hw => hs_coord_ne x _ ((cOf x).mem_source_of_invFun hw)
      · exact (hs_c _).neg.mul ((hs_c (aOf x)).inv fun w hw => hs_coord_ne x _ ((cOf x).mem_source_of_invFun hw))
      · exact differentiableOn_const 1
      · exact differentiableOn_const 0
    let g' : X → X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y z =>
      Pinv x z * E.g (iOf x) (iOf y) z * P y z
    have hg'_hol : ∀ (x y : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => g' x y ((cOf x).invFun w) a b) (transDom (cOf x) (cOf y)) := fun x y a b => by
      have hdom_ball : transDom (cOf x) (cOf y) ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact (cOf x).toFun_mem_ball hqx
      have hE_hol : ∀ c d : Fin (k + 1),
          DifferentiableOn ℂ (fun w => E.g (iOf x) (iOf y) ((cOf x).invFun w) c d) (transDom (cOf x) (cOf y)) := fun c d => by
        have h1 : transDom (cOf x) (cOf y) ⊆ transDom (cOf x) (A.chart (iOf x)) := by
          rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact mem_transDom_of_mem _ _ hqx (hc_sub x hqx)
        have hm : MapsTo (transMap (cOf x) (A.chart (iOf x))) (transDom (cOf x) (cOf y))
            (transDom (A.chart (iOf x)) (A.chart (iOf y))) := by
          rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩
          rw [transMap_eq _ _ hqx]; exact mem_transDom_of_mem _ _ (hc_sub x hqx) (hc_sub y hqy)
        exact ((E.holo (iOf x) (iOf y) c d).comp ((transMap_differentiableOn _ _).mono h1) hm).congr fun w hw => by
          rcases hw with ⟨q, ⟨_, hqx⟩, rfl⟩
          simp [(cOf x).left_inv hqx, transMap_eq _ _ hqx, (A.chart (iOf x)).left_inv (hc_sub x hqx)]
      have hPy_hol : ∀ d : Fin (k + 1),
          DifferentiableOn ℂ (fun w => P y ((cOf x).invFun w) d b) (transDom (cOf x) (cOf y)) := fun d => by
        have hm : MapsTo (transMap (cOf x) (cOf y)) (transDom (cOf x) (cOf y)) (Metric.ball (0 : ℂ) 1) := by
          rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩; rw [transMap_eq _ _ hqx]; exact (cOf y).toFun_mem_ball hqy
        exact ((hP_hol y d b).comp (transMap_differentiableOn _ _) hm).congr fun w hw => by
          rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
          simp [(cOf x).left_inv hqx, transMap_eq _ _ hqx, (cOf y).left_inv hqy]
      change DifferentiableOn ℂ (fun w => ∑ d : Fin (k + 1),
        (∑ c : Fin (k + 1), Pinv x ((cOf x).invFun w) a c * E.g (iOf x) (iOf y) ((cOf x).invFun w) c d) *
          P y ((cOf x).invFun w) d b) (transDom (cOf x) (cOf y))
      refine DifferentiableOn.fun_sum fun d _ => (DifferentiableOn.fun_sum fun c _ =>
        ((hPinv_hol x a c).mono hdom_ball).mul (hE_hol c d)).mul (hPy_hol d)
    have hg'_col0 : ∀ (x y z : X), z ∈ (cOf x).source → z ∈ (cOf y).source →
        ∀ a : Fin (k + 1), g' x y z a 0 = if a = 0 then 1 else 0 := fun x y z hzx hzy a => by
      have hmv : g' x y z *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 (1 : ℂ) := by
        dsimp only [g']
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frameMat_mulVec_single_zero,
          ← s.compat (iOf x) (iOf y) z (mem_univ z) (hc_sub x hzx) (hc_sub y hzy),
          ← frameMat_mulVec_single_zero (aOf x) (s.val (iOf x) z),
          Matrix.mulVec_mulVec, frameMatInv_mul (aOf x) (hs_coord_ne x z hzx), Matrix.one_mulVec]
      have h1 := congrFun hmv a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    have hg'_diag : ∀ x z, z ∈ (cOf x).source → g' x x z = 1 := fun x z hzx => by
      dsimp only [g']
      rw [E.diag (iOf x) z (hc_sub x hzx), Matrix.mul_one, frameMatInv_mul (aOf x) (hs_coord_ne x z hzx)]
    have hg'_cocycle : ∀ x y w z, z ∈ (cOf x).source → z ∈ (cOf y).source → z ∈ (cOf w).source →
        g' x y z * g' y w z = g' x w z := fun x y w z hzx hzy hzw => by
      dsimp only [g']
      calc Pinv x z * E.g (iOf x) (iOf y) z * P y z * (Pinv y z * E.g (iOf y) (iOf w) z * P w z)
          = Pinv x z * E.g (iOf x) (iOf y) z * (P y z * Pinv y z) * E.g (iOf y) (iOf w) z * P w z := by
            simp only [Matrix.mul_assoc]
        _ = Pinv x z * (E.g (iOf x) (iOf y) z * E.g (iOf y) (iOf w) z) * P w z := by
            rw [frameMat_mul_inv (aOf y) (hs_coord_ne y z hzy), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pinv x z * E.g (iOf x) (iOf w) z * P w z := by
            rw [E.cocycle (iOf x) (iOf y) (iOf w) z (hc_sub x hzx) (hc_sub y hzy) (hc_sub w hzw)]
    let G : HoloCocycle A' k :=
      { g := fun x y z => Matrix.of fun a b => g' x.1 y.1 z a.succ b.succ
        holo := fun x y a b => hg'_hol x.1 y.1 a.succ b.succ
        diag := fun x z hzx => by ext a b; simp [hg'_diag x.1 z hzx, Matrix.one_apply]
        cocycle := fun x y w z hzx hzy hzw => by
          ext a b
          have hc := congrFun (congrFun (hg'_cocycle x.1 y.1 w.1 z hzx hzy hzw) a.succ) b.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hg'_col0 x.1 y.1 z hzx hzy a.succ, if_neg (Fin.succ_ne_zero a),
            zero_mul, zero_add] at hc
          exact hc }
    obtain ⟨H_sub, hHsub_hol, hHsub_unit, hHsub_compat⟩ := ih A' G
    let c_coc : S → S → X → Fin k → ℂ := fun x y z b =>
      ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * H_sub y z d b
    have hc_hol : ∀ (x y : S) (b : Fin k),
        DifferentiableOn ℂ (fun w => c_coc x y ((cOf x.1).invFun w) b) (transDom (cOf x.1) (cOf y.1)) := fun x y b => by
      refine DifferentiableOn.fun_sum fun d _ => (hg'_hol x.1 y.1 0 d.succ).mul ?_
      have hm : MapsTo (transMap (cOf x.1) (cOf y.1)) (transDom (cOf x.1) (cOf y.1)) (Metric.ball (0 : ℂ) 1) := by
        rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩; rw [transMap_eq _ _ hqx]; exact (cOf y.1).toFun_mem_ball hqy
      exact ((hHsub_hol y d b).comp (transMap_differentiableOn _ _) hm).congr fun w hw => by
        rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
        dsimp only [Function.comp_apply]
        rw [(cOf x.1).left_inv hqx, transMap_eq _ _ hqx]
        exact congrArg (fun p => H_sub y p d b) ((cOf y.1).left_inv hqy).symm
    have hc_add : ∀ (x y w : S) (z : X) (b : Fin k),
        z ∈ (cOf x.1).source → z ∈ (cOf y.1).source → z ∈ (cOf w.1).source →
        c_coc x y z b + c_coc y w z b = c_coc x w z b := fun x y w z b hzx hzy hzw => by
      dsimp only [c_coc]
      have hrow0 : ∀ e : Fin k, g' x.1 w.1 z 0 e.succ = g' y.1 w.1 z 0 e.succ + ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * G.g y w z d e := fun e => by
        have hc := congrFun (congrFun (hg'_cocycle x.1 y.1 w.1 z hzx hzy hzw) 0) e.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hg'_col0 x.1 y.1 z hzx hzy 0, if_pos rfl, one_mul] at hc
        exact hc.symm
      calc ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * H_sub y z d b + ∑ e : Fin k, g' y.1 w.1 z 0 e.succ * H_sub w z e b
          = ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * (∑ e : Fin k, G.g y w z d e * H_sub w z e b) +
              ∑ e : Fin k, g' y.1 w.1 z 0 e.succ * H_sub w z e b := by
            congr 1; refine Finset.sum_congr rfl fun d _ => ?_
            rw [congrFun (congrFun (hHsub_compat y w z hzy hzw) d) b, Matrix.mul_apply]
        _ = ∑ e : Fin k, (g' y.1 w.1 z 0 e.succ + ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * G.g y w z d e) * H_sub w z e b := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [add_comm]; congr 1; exact Finset.sum_comm
        _ = ∑ e : Fin k, g' x.1 w.1 z 0 e.succ * H_sub w z e b :=
            Finset.sum_congr rfl fun e _ => by rw [hrow0 e]
    obtain ⟨N_idx, _, idx_p, ψ_p, _, hψ_ts, hψ_cd, hψ_loc, hψ_sum1⟩ := exists_global_pou A'
    let f_split : S → X → Fin k → ℂ := fun x z b =>
      ∑' n : N_idx, if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc x (idx_p n) z b else 0
    have hf_diff : ∀ (x y : S) (z : X) (b : Fin k), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        f_split x z b - f_split y z b = c_coc x y z b := fun x y z b hzx hzy => by
      let F := (hψ_loc {z} isCompact_singleton).toFinset
      have h0_out : ∀ (u : S) (n : N_idx), n ∉ F →
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc u (idx_p n) z b else 0) = 0 := fun u n hn => by
        have hψ0 : ψ_p n z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hn ((hψ_loc {z} isCompact_singleton).mem_toFinset.mpr ⟨z, h, rfl⟩)
        simp [hψ0]
      dsimp only [f_split]
      rw [tsum_eq_sum (h0_out x), tsum_eq_sum (h0_out y), ← Finset.sum_sub_distrib]
      have hterm : ∀ n ∈ F,
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc x (idx_p n) z b else 0) -
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc y (idx_p n) z b else 0) =
          (ψ_p n z : ℂ) * c_coc x y z b := fun n _ => by
        by_cases hzn : z ∈ (cOf (idx_p n).1).source
        · rw [if_pos hzn, if_pos hzn, ← mul_sub]
          have h1 := hc_add x y (idx_p n) z b hzx hzy hzn
          have : c_coc x (idx_p n) z b - c_coc y (idx_p n) z b = c_coc x y z b := by linear_combination -h1
          rw [this]
        · rw [if_neg hzn, if_neg hzn, sub_self]
          have hψ0 : ψ_p n z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzn (hψ_ts n h)
          simp [hψ0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsumF : ∑ n ∈ F, ψ_p n z = 1 := by
        have hts : ∑' n : N_idx, ψ_p n z = ∑ n ∈ F, ψ_p n z :=
          tsum_eq_sum (s := F) fun n hn => image_eq_zero_of_notMem_tsupport fun h =>
            hn ((hψ_loc {z} isCompact_singleton).mem_toFinset.mpr ⟨z, h, Set.mem_singleton z⟩)
        rw [← hts]; exact hψ_sum1 z
      have hsumC : ∑ n ∈ F, (ψ_p n z : ℂ) = 1 := by rw [← Complex.ofReal_sum, hsumF, Complex.ofReal_one]
      rw [hsumC, one_mul]
    have hf_cd : ∀ (x : S) (b : Fin k),
        ContDiffOn ℝ ∞ (fun w => f_split x ((cOf x.1).invFun w) b) (Metric.ball (0 : ℂ) 1) := fun x b => by
      intro w hw
      let z := (cOf x.1).invFun w
      have hzx := (cOf x.1).mem_source_of_invFun hw
      obtain ⟨d_z, hzd, _, hd_cl⟩ := exists_discChart_subset (cOf x.1).isOpen_source hzx
      have hK_c : IsCompact (closure d_z.source) := d_z.isCompact_closure_source
      let F := (hψ_loc (closure d_z.source) hK_c).toFinset
      have hO_im := (cOf x.1).toFun_image_open d_z.isOpen_source
      have hev : (fun ζ => f_split x ((cOf x.1).invFun ζ) b) =ᶠ[𝓝 w]
          fun ζ => ∑ n ∈ F, if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
            (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0 := by
        filter_upwards [hO_im.mem_nhds ⟨z, ⟨hzd, hzx⟩, (cOf x.1).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqd, hqx⟩, rfl⟩
        rw [(cOf x.1).left_inv hqx]; dsimp only [f_split]
        refine tsum_eq_sum fun n hnF => ?_
        have hψ0 : ψ_p n q = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hnF ((hψ_loc (closure d_z.source) hK_c).mem_toFinset.mpr ⟨q, h, subset_closure hqd⟩)
        simp [hψ0]
      have hterm_cd : ∀ n ∈ F, ContDiffAt ℝ ∞ (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
          (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) w := fun n _ => by
        by_cases hzn : z ∈ (cOf (idx_p n).1).source
        · have hTd := isOpen_transDom (cOf x.1) (cOf (idx_p n).1)
          have hwT : w ∈ transDom (cOf x.1) (cOf (idx_p n).1) := by
            simpa [(cOf x.1).right_inv hw] using mem_transDom_of_mem (cOf x.1) (cOf (idx_p n).1) hzx hzn
          have hev_n : (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
              (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) =ᶠ[𝓝 w]
              fun ζ => (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b := by
            filter_upwards [hTd.mem_nhds hwT] with ζ hζ
            rcases hζ with ⟨q, ⟨hqn, hqx⟩, rfl⟩; simp [(cOf x.1).left_inv hqx, hqn]
          have hψ_at : ContDiffAt ℝ ∞ (fun ζ => (ψ_p n ((cOf x.1).invFun ζ) : ℂ)) w :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hψ_cd n x).contDiffAt (Metric.isOpen_ball.mem_nhds hw))
          have hc_at : ContDiffAt ℝ ∞ (fun ζ => c_coc x (idx_p n) ((cOf x.1).invFun ζ) b) w :=
            ((((hc_hol x (idx_p n) b).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
          exact (hψ_at.mul hc_at).congr_of_eventuallyEq hev_n
        · have hznot : z ∉ tsupport (ψ_p n) := fun h => hzn (hψ_ts n h)
          have hOc := (cOf x.1).toFun_image_open (isClosed_tsupport (ψ_p n)).isOpen_compl
          have hev_n : (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
              (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) =ᶠ[𝓝 w] fun _ => 0 := by
            filter_upwards [hOc.mem_nhds ⟨z, ⟨hznot, hzx⟩, (cOf x.1).right_inv hw⟩] with ζ hζ
            rcases hζ with ⟨q, ⟨hqnot, hqx⟩, rfl⟩
            simp [(cOf x.1).left_inv hqx, image_eq_zero_of_notMem_tsupport hqnot]
          exact contDiffAt_const.congr_of_eventuallyEq hev_n
      exact ((ContDiffAt.sum hterm_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    have hsplit_b : ∀ b : Fin k, ∃ h_b : S → X → ℂ,
        (∀ x : S, DifferentiableOn ℂ (fun w => h_b x ((cOf x.1).invFun w)) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source → h_b x z - h_b y z = c_coc x y z b) := fun b => by
      let α_b : Form01 (HoloCocycle.trivial A') Set.univ :=
        { val := fun x z _ => dbar (fun w => f_split x ((cOf x.1).invFun w) b) ((cOf x.1).toFun z)
          smooth := fun x _ =>
            (dbar_contDiffOn_of_contDiffOn Metric.isOpen_ball (hf_cd x b)).mono (by
              rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact (cOf x.1).toFun_mem_ball hqx) |>.congr (by
              rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; change _ = _; rw [(cOf x.1).left_inv hqx])
          compat := fun x y z _ hzx hzy => by
            ext _; simp only [HoloCocycle.trivial, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
            have hTd := isOpen_transDom (cOf x.1) (cOf y.1)
            have hwT := mem_transDom_of_mem (cOf x.1) (cOf y.1) hzx hzy
            have hev : (fun w => f_split x ((cOf x.1).invFun w) b) =ᶠ[𝓝 ((cOf x.1).toFun z)]
                fun w => f_split y ((cOf y.1).invFun (transMap (cOf x.1) (cOf y.1) w)) b + c_coc x y ((cOf x.1).invFun w) b := by
              filter_upwards [hTd.mem_nhds hwT] with w hw
              rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
              rw [(cOf x.1).left_inv hqx, transMap_eq _ _ hqx, (cOf y.1).left_inv hqy]
              linear_combination hf_diff x y q b hqx hqy
            have htr_hol : DifferentiableAt ℂ (transMap (cOf x.1) (cOf y.1)) ((cOf x.1).toFun z) :=
              (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
            have hfy_da : DifferentiableAt ℝ (fun ζ => f_split y ((cOf y.1).invFun ζ) b) ((cOf y.1).toFun z) :=
              ((hf_cd y b).contDiffAt (Metric.isOpen_ball.mem_nhds ((cOf y.1).toFun_mem_ball hzy))).differentiableAt (by simp)
            have hc_hol_at : DifferentiableAt ℂ (fun w => c_coc x y ((cOf x.1).invFun w) b) ((cOf x.1).toFun z) :=
              (hc_hol x y b).differentiableAt (hTd.mem_nhds hwT)
            have htr_val : transMap (cOf x.1) (cOf y.1) ((cOf x.1).toFun z) = (cOf y.1).toFun z := transMap_eq _ _ hzx
            have hfy_tr : DifferentiableAt ℝ (fun ζ => f_split y ((cOf y.1).invFun ζ) b)
                (transMap (cOf x.1) (cOf y.1) ((cOf x.1).toFun z)) := htr_val ▸ hfy_da
            rw [dbar_congr_nhds hev,
              show (fun w => f_split y ((cOf y.1).invFun (transMap (cOf x.1) (cOf y.1) w)) b + c_coc x y ((cOf x.1).invFun w) b) =
                fun w => ((fun ζ => f_split y ((cOf y.1).invFun ζ) b) ∘ transMap (cOf x.1) (cOf y.1)) w + c_coc x y ((cOf x.1).invFun w) b from rfl,
              dbar_add (hfy_tr.comp _ (htr_hol.restrictScalars ℝ)) (hc_hol_at.restrictScalars ℝ),
              dbar_eq_zero_of_differentiableAt hc_hol_at, add_zero,
              dbar_comp_holomorphic hfy_tr htr_hol, htr_val] }
      obtain ⟨w_sol, hw_dbar⟩ := hMal A' 1 (HoloCocycle.trivial A') α_b
      let w_fn : X → ℂ := fun z => w_sol.val (A'.cover z).choose z 0
      have hw_eq : ∀ (x : S) (z : X), z ∈ (cOf x.1).source → w_fn z = w_sol.val x z 0 := fun x z hzx => by
        have hc := w_sol.compat (A'.cover z).choose x z (mem_univ z) (A'.cover z).choose_spec hzx
        simpa [HoloCocycle.trivial, w_fn] using congrFun hc 0
      refine ⟨fun x z => f_split x z b - w_fn z, fun x w hw => ?_, fun x y z hzx hzy => ?_⟩
      · have hzx := (cOf x.1).mem_source_of_invFun hw
        have hev : (fun ζ => f_split x ((cOf x.1).invFun ζ) b - w_fn ((cOf x.1).invFun ζ)) =ᶠ[𝓝 w]
            fun ζ => f_split x ((cOf x.1).invFun ζ) b - w_sol.val x ((cOf x.1).invFun ζ) 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with ζ hζ
          rw [hw_eq x _ ((cOf x.1).mem_source_of_invFun hζ)]
        have hda1 : DifferentiableAt ℝ (fun ζ => f_split x ((cOf x.1).invFun ζ) b) w :=
          ((hf_cd x b).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
        have hda2 : DifferentiableAt ℝ (fun ζ => w_sol.val x ((cOf x.1).invFun ζ) 0) w :=
          ((w_sol.smooth x 0).contDiffAt (((cOf x.1).toFun_image_open isOpen_univ).mem_nhds
            ⟨(cOf x.1).invFun w, ⟨mem_univ _, hzx⟩, (cOf x.1).right_inv hw⟩)).differentiableAt (by simp)
        refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨(hda1.sub hda2).congr_of_eventuallyEq hev, ?_⟩).differentiableWithinAt
        rw [dbar_congr_nhds hev, dbar_sub hda1 hda2]
        have hdb := congrFun (hw_dbar x ((cOf x.1).invFun w) hzx) 0
        dsimp only [dbarSec, α_b] at hdb
        rw [(cOf x.1).right_inv hw] at hdb; rw [hdb, sub_self]
      · rw [sub_sub_sub_cancel_right]; exact hf_diff x y z b hzx hzy
    choose h_b hh_hol hh_diff using hsplit_b
    let UT : S → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x z =>
      Matrix.of fun a b =>
        Fin.cases (Fin.cases (1 : ℂ) (fun b' => h_b b' x z) b)
          (fun a' => Fin.cases (0 : ℂ) (fun b' => H_sub x z a' b') b) a
    have hUT_hol : ∀ (x : S) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => UT x ((cOf x.1).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simpa [UT] using differentiableOn_const (1 : ℂ)
      · simpa [UT] using hh_hol b' x
      · simpa [UT] using differentiableOn_const (0 : ℂ)
      · simpa [UT] using hHsub_hol x a' b'
    have hUT_unit : ∀ (x : S) (z : X), z ∈ (cOf x.1).source → IsUnit (UT x z) := fun x z hzx => by
      obtain ⟨u_sub, hu_sub⟩ := hHsub_unit x z hzx
      let inv_sub : Matrix (Fin k) (Fin k) ℂ := ↑u_sub⁻¹
      have hmul_sub : H_sub x z * inv_sub = 1 := by rw [← hu_sub]; exact u_sub.mul_inv
      have hinv_mul : inv_sub * H_sub x z = 1 := by rw [← hu_sub]; exact u_sub.inv_mul
      let UT_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun a b =>
        Fin.cases (Fin.cases (1 : ℂ) (fun b' => -∑ c : Fin k, h_b c x z * inv_sub c b') b)
          (fun a' => Fin.cases (0 : ℂ) (fun b' => inv_sub a' b') b) a
      have h1 : UT x z * UT_inv = 1 := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · simp [UT, UT_inv]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
            (Fin.succ_ne_zero b').symm, ↓reduceIte, one_mul, neg_add_cancel]
        · simp [UT, UT_inv, Fin.succ_ne_zero]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun (congrFun hmul_sub a') b'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have h2 : UT_inv * UT x z = 1 := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · simp [UT, UT_inv]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
            (Fin.succ_ne_zero b').symm, ↓reduceIte, one_mul]
          have hsum : ∑ c : Fin k, (∑ d : Fin k, h_b d x z * inv_sub d c) * H_sub x z c b' = h_b b' x z := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            have hinner : ∀ d : Fin k, ∑ c : Fin k, h_b d x z * (inv_sub d c * H_sub x z c b') =
                h_b d x z * (if d = b' then 1 else 0) := fun d => by
              rw [← Finset.mul_sum]; congr 1
              have := congrFun (congrFun hinv_mul d) b'
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp_rw [hinner]; simp
          simp only [neg_mul, Finset.sum_neg_distrib, hsum, add_neg_cancel]
        · simp [UT, UT_inv, Fin.succ_ne_zero]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun (congrFun hinv_mul a') b'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      exact isUnit_iff_exists.mpr ⟨UT_inv, h1, h2⟩
    have hUT_compat : ∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        g' x.1 y.1 z * UT y z = UT x z := fun x y z hzx hzy => by
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [UT, hg'_col0 x.1 y.1 z hzx hzy 0]
      · simp only [UT, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hg'_col0 x.1 y.1 z hzx hzy 0, ↓reduceIte, one_mul]
        have hd := hh_diff b' x y z hzx hzy
        dsimp only [c_coc] at hd; linear_combination -hd
      · simp [UT, hg'_col0 x.1 y.1 z hzx hzy a'.succ, Fin.succ_ne_zero]
      · simp only [UT, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hg'_col0 x.1 y.1 z hzx hzy a'.succ,
          Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
        have := congrFun (congrFun (hHsub_compat x y z hzx hzy) a') b'
        simpa [G, Matrix.mul_apply] using this.symm
    let H' : S → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x z => P x.1 z * UT x z
    have hH'_compat : ∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        E.g (iOf x.1) (iOf y.1) z * H' y z = H' x z := fun x y z hzx hzy => by
      dsimp only [H']
      have h1 : P x.1 z * g' x.1 y.1 z = E.g (iOf x.1) (iOf y.1) z * P y.1 z := by
        dsimp only [g']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          frameMat_mul_inv (aOf x.1) (hs_coord_ne x.1 z hzx), Matrix.one_mul]
      calc E.g (iOf x.1) (iOf y.1) z * (P y.1 z * UT y z)
          = (E.g (iOf x.1) (iOf y.1) z * P y.1 z) * UT y z := (Matrix.mul_assoc ..).symm
        _ = P x.1 z * (g' x.1 y.1 z * UT y z) := by rw [← h1, Matrix.mul_assoc]
        _ = P x.1 z * UT x z := by rw [hUT_compat x y z hzx hzy]
    let sOf : X → S := fun z => (A'.cover z).choose
    have hsOf_mem : ∀ z : X, z ∈ (cOf (sOf z).1).source := fun z => (A'.cover z).choose_spec
    let H : A.ι → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i z => E.g i (iOf (sOf z).1) z * H' (sOf z) z
    have hH_indep : ∀ (i : A.ι) (x : S) (z : X), z ∈ (A.chart i).source → z ∈ (cOf x.1).source →
        H i z = E.g i (iOf x.1) z * H' x z := fun i x z hzi hzx => by
      dsimp only [H]
      rw [← hH'_compat (sOf z) x z (hsOf_mem z) hzx, ← Matrix.mul_assoc,
        E.cocycle i (iOf (sOf z).1) (iOf x.1) z hzi (hc_sub _ (hsOf_mem z)) (hc_sub x.1 hzx)]
    refine ⟨H, fun i a b => ?_, fun i z hzi => ?_, fun i j z hzi hzj => ?_⟩
    · intro w hw
      let x₀ := (A.chart i).invFun w
      have hx₀i := (A.chart i).mem_source_of_invFun hw
      let sx₀ := sOf x₀
      have hsx₀ : x₀ ∈ (cOf sx₀.1).source := hsOf_mem x₀
      have hTd := isOpen_transDom (A.chart i) (cOf sx₀.1)
      have hwT : w ∈ transDom (A.chart i) (cOf sx₀.1) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (cOf sx₀.1) hx₀i hsx₀
      have hev : (fun ζ => H i ((A.chart i).invFun ζ) a b) =ᶠ[𝓝 w]
          fun ζ => (E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) * (P sx₀.1 ((A.chart i).invFun ζ) * UT sx₀ ((A.chart i).invFun ζ))) a b := by
        filter_upwards [hTd.mem_nhds hwT] with ζ hζ
        rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩
        rw [(A.chart i).left_inv hqi, hH_indep i sx₀ q hqi hqx₀]
      have htr_da : DifferentiableAt ℂ (transMap (A.chart i) (cOf sx₀.1)) w :=
        (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
      have htr_w : transMap (A.chart i) (cOf sx₀.1) w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [transMap]; exact (cOf sx₀.1).toFun_mem_ball hsx₀
      have hP_at : ∀ c d, DifferentiableAt ℂ (fun ζ => P sx₀.1 ((A.chart i).invFun ζ) c d) w := fun c d => by
        have hevP : (fun ζ => P sx₀.1 ((A.chart i).invFun ζ) c d) =ᶠ[𝓝 w]
            fun ζ => P sx₀.1 ((cOf sx₀.1).invFun (transMap (A.chart i) (cOf sx₀.1) ζ)) c d := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩; simp [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (cOf sx₀.1).left_inv hqx₀]
        exact (((hP_hol sx₀.1 c d).differentiableAt (Metric.isOpen_ball.mem_nhds htr_w)).comp w htr_da).congr_of_eventuallyEq hevP
      have hUT_at : ∀ c d, DifferentiableAt ℂ (fun ζ => UT sx₀ ((A.chart i).invFun ζ) c d) w := fun c d => by
        have hevU : (fun ζ => UT sx₀ ((A.chart i).invFun ζ) c d) =ᶠ[𝓝 w]
            fun ζ => UT sx₀ ((cOf sx₀.1).invFun (transMap (A.chart i) (cOf sx₀.1) ζ)) c d := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩; simp [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (cOf sx₀.1).left_inv hqx₀]
        exact (((hUT_hol sx₀ c d).differentiableAt (Metric.isOpen_ball.mem_nhds htr_w)).comp w htr_da).congr_of_eventuallyEq hevU
      have hE_at : ∀ c, DifferentiableAt ℂ (fun ζ => E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) a c) w := fun c =>
        (E.holo i (iOf sx₀.1) a c).differentiableAt ((isOpen_transDom _ _).mem_nhds
          (by simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (A.chart (iOf sx₀.1)) hx₀i (hc_sub sx₀.1 hsx₀)))
      have hprod_da : DifferentiableAt ℂ (fun ζ => (E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) *
          (P sx₀.1 ((A.chart i).invFun ζ) * UT sx₀ ((A.chart i).invFun ζ))) a b) w := by
        change DifferentiableAt ℂ (fun ζ => ∑ c : Fin (k + 1), E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) a c *
          ∑ d : Fin (k + 1), P sx₀.1 ((A.chart i).invFun ζ) c d * UT sx₀ ((A.chart i).invFun ζ) d b) w
        exact DifferentiableAt.fun_sum fun c _ => (hE_at c).mul (DifferentiableAt.fun_sum fun d _ => (hP_at c d).mul (hUT_at d b))
      exact (hprod_da.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hEu : IsUnit (E.g i (iOf (sOf z).1) z) := isUnit_iff_exists.mpr
        ⟨E.g (iOf (sOf z).1) i z,
          by rw [E.cocycle i (iOf (sOf z).1) i z hzi (hc_sub _ (hsOf_mem z)) hzi, E.diag i z hzi],
          by rw [E.cocycle (iOf (sOf z).1) i (iOf (sOf z).1) z (hc_sub _ (hsOf_mem z)) hzi (hc_sub _ (hsOf_mem z)),
            E.diag (iOf (sOf z).1) z (hc_sub _ (hsOf_mem z))]⟩
      have hPu : IsUnit (P (sOf z).1 z) := isUnit_iff_exists.mpr
        ⟨Pinv (sOf z).1 z, frameMat_mul_inv (aOf (sOf z).1) (hs_coord_ne _ z (hsOf_mem z)),
          frameMatInv_mul (aOf (sOf z).1) (hs_coord_ne _ z (hsOf_mem z))⟩
      exact hEu.mul (hPu.mul (hUT_unit (sOf z) z (hsOf_mem z)))
    · dsimp only [H]
      rw [← Matrix.mul_assoc (E.g i j z), E.cocycle i j (iOf (sOf z).1) z hzi hzj (hc_sub _ (hsOf_mem z))]
end
end MO259966.GrauertRohrl
end GRSec
section FinalH2
open Matrix
open scoped ContDiff Manifold
private lemma toFun_image_univ_inter {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c : MO259966.RiemannAtlas.DiscChart X) :
    c.toFun '' (Set.univ ∩ c.source) = Metric.ball (0 : ℂ) 1 := by
  ext z; constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact c.toFun_mem_ball hx
  · intro hz; exact ⟨c.invFun z, ⟨Set.mem_univ _, c.mem_source_of_invFun hz⟩, c.right_inv hz⟩
theorem OMA.solution : OMA.R_mo_259966_R1.H2 := by
  dsimp only [OMA.R_mo_259966_R1.H2]
  intro X _ _ _ _ _ _ hnc hMalRaw ι _ r b c ρ g hP
  rcases hP with ⟨hb_at, hρ_pos, hcb_tgt, hcov, hg_holo, hg_diag, hg_coc⟩
  have hMal : MO259966.Malgrange.MalgrangeHyp X := by
    intro A r' E α
    have hP' : (∀ i, (A.chart i).base ∈ atlas ℂ X) ∧ (∀ i, 0 < (A.chart i).radius) ∧
        (∀ i, Metric.closedBall (A.chart i).center (A.chart i).radius ⊆ (A.chart i).base.target) ∧
        (∀ x, ∃ i, x ∈ (A.chart i).source) ∧
        (∀ i j a d, DifferentiableOn ℂ (fun z => E.g i j ((A.chart i).invFun z) a d)
          (MO259966.RiemannAtlas.DiscChart.transDom (A.chart i) (A.chart j))) ∧
        (∀ i x, x ∈ (A.chart i).source → E.g i i x = 1) ∧
        (∀ i j k x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → x ∈ (A.chart k).source →
          E.g i j x * E.g j k x = E.g i k x) :=
      ⟨fun i => (A.chart i).hbase, fun i => (A.chart i).hradius, fun i => (A.chart i).hball,
        A.cover, E.holo, E.diag, E.cocycle⟩
    have hα_sm : ∀ i a, ContDiffOn ℝ ∞ (fun z => α.val i ((A.chart i).invFun z) a) (Metric.ball 0 1) := by
      intro i a; rw [← toFun_image_univ_inter (A.chart i)]; exact α.smooth i a
    have hα_compat : ∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source →
        α.val i x = star (deriv (fun z => (A.chart j).toFun ((A.chart i).invFun z)) ((A.chart i).toFun x)) •
          (E.g i j x *ᵥ α.val j x) :=
      fun i j x hxi hxj => α.compat i j x (Set.mem_univ x) hxi hxj
    obtain ⟨u, hu_sm, hu_compat, hu_dbar⟩ := @hMalRaw A.ι A.countable_ι r'
      (fun i => (A.chart i).base) (fun i => (A.chart i).center) (fun i => (A.chart i).radius)
      E.g hP' α.val hα_sm hα_compat
    refine ⟨{
      val := u
      smooth := fun i a => by rw [toFun_image_univ_inter (A.chart i)]; exact hu_sm i a
      compat := fun i j x _ hxi hxj => hu_compat i j x hxi hxj
    }, fun i x hxi => funext fun a => hu_dbar i x a hxi⟩
  let A : MO259966.RiemannAtlas.HoloAtlas X :=
    { ι := ι
      countable_ι := inferInstance
      chart := fun i =>
        { base := b i, hbase := hb_at i, center := c i, radius := ρ i,
          hradius := hρ_pos i, hball := hcb_tgt i }
      cover := hcov }
  let E : MO259966.RiemannAtlas.HoloCocycle A r :=
    { g := g, holo := hg_holo, diag := hg_diag, cocycle := hg_coc }
  exact MO259966.GrauertRohrl.exists_holoCocycle_trivialization hnc hMal r A E
end FinalH2
