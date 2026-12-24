import OMAStatements.S_mo_259652
import Mathlib

open OMA.S_mo_259652

namespace OMA.P_mo_259652

open Classical

/-! ### Section 1: Basic API for `SmoothPremanifold`, `SmoothHom`, and Charts -/

lemma smoothHom_ext {M N : SmoothPremanifold} {f g : SmoothHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [SmoothHom.mk.injEq]
  exact funext h

lemma smoothHom_comp_assoc {K L M N : SmoothPremanifold}
    (h : SmoothHom M N) (g : SmoothHom L M) (f : SmoothHom K L) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  smoothHom_ext fun _ => rfl

lemma smoothHom_id_comp {M N : SmoothPremanifold} (f : SmoothHom M N) :
    (SmoothHom.id N).comp f = f :=
  smoothHom_ext fun _ => rfl

lemma smoothHom_comp_id {M N : SmoothPremanifold} (f : SmoothHom M N) :
    f.comp (SmoothHom.id M) = f :=
  smoothHom_ext fun _ => rfl

lemma smoothFun_const (M : SmoothPremanifold) {U : Set M.carrier} (hU : IsOpen U) (c : ℝ) :
    M.SmoothFun U (fun _ => c) := by
  apply M.smoothFun_of_local hU
  intro x hx
  obtain ⟨n, e, hxe, he⟩ := M.localChart x
  refine ⟨U ∩ e.source, hU.inter e.open_source, ⟨hx, hxe⟩, Set.inter_subset_left, ?_⟩
  rw [he (U ∩ e.source) (hU.inter e.open_source) Set.inter_subset_right]
  exact contDiffOn_const

lemma isOpen_chart_preimage {M : SmoothPremanifold} {n : ℕ}
    (e : OpenPartialHomeomorph M.carrier (Fin n → ℝ)) {W : Set M.carrier} (hW : IsOpen W) :
    IsOpen (e.symm ⁻¹' W ∩ e.target) := by
  rw [Set.inter_comm]
  exact e.isOpen_inter_preimage_symm hW

lemma smoothFun_chart_coord {M : SmoothPremanifold} {n : ℕ}
    (e : OpenPartialHomeomorph M.carrier (Fin n → ℝ)) (he : IsChart M e) (i : Fin n) :
    M.SmoothFun e.source (fun x => e x i) := by
  rw [he e.source e.open_source (Set.Subset.refl _)]
  have hcongr : Set.EqOn ((fun x => e x i) ∘ e.symm) (fun v : Fin n → ℝ => v i)
      (e.symm ⁻¹' e.source ∩ e.target) := by
    intro v hv
    simp only [Function.comp_apply, e.right_inv hv.2]
  exact (contDiffOn_apply ℝ ℝ i _).congr hcongr

lemma contDiffOn_coord_of_smoothHom {M N : SmoothPremanifold} (f : SmoothHom M N)
    {m n : ℕ} (eM : OpenPartialHomeomorph M.carrier (Fin m → ℝ))
    (eN : OpenPartialHomeomorph N.carrier (Fin n → ℝ))
    (heM : IsChart M eM) (heN : IsChart N eN) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eN ∘ f.toFun ∘ eM.symm)
      (eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target) := by
  rw [contDiffOn_pi]
  intro i
  have h1 : N.SmoothFun eN.source (fun y => eN y i) := smoothFun_chart_coord eN heN i
  have h2 : M.SmoothFun (f.toFun ⁻¹' eN.source) ((fun y => eN y i) ∘ f.toFun) :=
    f.smooth_comp eN.open_source h1
  have hW : IsOpen (eM.source ∩ f.toFun ⁻¹' eN.source) :=
    eM.open_source.inter (eN.open_source.preimage f.continuous_toFun)
  have h3 : M.SmoothFun (eM.source ∩ f.toFun ⁻¹' eN.source) ((fun y => eN y i) ∘ f.toFun) :=
    M.smoothFun_mono (eN.open_source.preimage f.continuous_toFun) hW Set.inter_subset_right h2
  exact (heM _ hW Set.inter_subset_left _).mp h3

lemma contDiffAt_coord_of_smoothHom {M N : SmoothPremanifold} (f : SmoothHom M N)
    {m n : ℕ} (eM : OpenPartialHomeomorph M.carrier (Fin m → ℝ))
    (eN : OpenPartialHomeomorph N.carrier (Fin n → ℝ))
    (heM : IsChart M eM) (heN : IsChart N eN)
    {x : M.carrier} (hx : x ∈ eM.source) (hfx : f.toFun x ∈ eN.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (eN ∘ f.toFun ∘ eM.symm) (eM x) := by
  have hcd := contDiffOn_coord_of_smoothHom f eM eN heM heN
  have hW : IsOpen (eM.source ∩ f.toFun ⁻¹' eN.source) :=
    eM.open_source.inter (eN.open_source.preimage f.continuous_toFun)
  have hopen : IsOpen (eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target) :=
    isOpen_chart_preimage eM hW
  have hmem : eM x ∈ eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target := by
    refine ⟨?_, eM.map_source hx⟩
    simp only [Set.mem_preimage, eM.left_inv hx]
    exact ⟨hx, hfx⟩
  exact hcd.contDiffAt (hopen.mem_nhds hmem)

lemma contDiffAt_transition {M : SmoothPremanifold} {m₁ m₂ : ℕ}
    (e₁ : OpenPartialHomeomorph M.carrier (Fin m₁ → ℝ))
    (e₂ : OpenPartialHomeomorph M.carrier (Fin m₂ → ℝ))
    (he₁ : IsChart M e₁) (he₂ : IsChart M e₂)
    {x : M.carrier} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁ x) :=
  contDiffAt_coord_of_smoothHom (SmoothHom.id M) e₁ e₂ he₁ he₂ hx₁ hx₂

lemma transition_fderiv_comp {M : SmoothPremanifold} {m₁ m₂ : ℕ}
    (e₁ : OpenPartialHomeomorph M.carrier (Fin m₁ → ℝ))
    (e₂ : OpenPartialHomeomorph M.carrier (Fin m₂ → ℝ))
    (he₁ : IsChart M e₁) (he₂ : IsChart M e₂)
    {x : M.carrier} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
      ContinuousLinearMap.id ℝ (Fin m₁ → ℝ) := by
  have hd12 : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ x) :=
    (contDiffAt_transition e₁ e₂ he₁ he₂ hx₁ hx₂).differentiableAt (by simp)
  have hd21 : DifferentiableAt ℝ (e₁ ∘ e₂.symm) (e₂ x) :=
    (contDiffAt_transition e₂ e₁ he₂ he₁ hx₂ hx₁).differentiableAt (by simp)
  have hcomp : HasFDerivAt ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm))
      ((fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x))) (e₁ x) := by
    have h21 : HasFDerivAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x))
        ((e₂ ∘ e₁.symm) (e₁ x)) := by
      simp only [Function.comp_apply, e₁.left_inv hx₁]
      exact hd21.hasFDerivAt
    exact h21.comp (e₁ x) hd12.hasFDerivAt
  have heq : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[nhds (e₁ x)] _root_.id := by
    have hW : IsOpen (e₁.source ∩ e₂.source) := e₁.open_source.inter e₂.open_source
    have hopen := isOpen_chart_preimage e₁ hW
    have hmem : e₁ x ∈ e₁.symm ⁻¹' (e₁.source ∩ e₂.source) ∩ e₁.target := by
      refine ⟨?_, e₁.map_source hx₁⟩
      simp only [Set.mem_preimage, e₁.left_inv hx₁]
      exact ⟨hx₁, hx₂⟩
    filter_upwards [hopen.mem_nhds hmem] with v hv
    simp only [Function.comp_apply, _root_.id]
    rw [e₂.left_inv hv.1.2, e₁.right_inv hv.2]
  have hid : HasFDerivAt ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm))
      (ContinuousLinearMap.id ℝ (Fin m₁ → ℝ)) (e₁ x) :=
    (hasFDerivAt_id (e₁ x)).congr_of_eventuallyEq heq
  exact hcomp.unique hid

lemma surjective_fderiv_of_charts {M N : SmoothPremanifold} (f : SmoothHom M N)
    {m₁ n₁ m₂ n₂ : ℕ}
    (eM₁ : OpenPartialHomeomorph M.carrier (Fin m₁ → ℝ))
    (eN₁ : OpenPartialHomeomorph N.carrier (Fin n₁ → ℝ))
    (eM₂ : OpenPartialHomeomorph M.carrier (Fin m₂ → ℝ))
    (eN₂ : OpenPartialHomeomorph N.carrier (Fin n₂ → ℝ))
    (heM₁ : IsChart M eM₁) (heN₁ : IsChart N eN₁)
    (heM₂ : IsChart M eM₂) (heN₂ : IsChart N eN₂)
    {x : M.carrier} (hx₁ : x ∈ eM₁.source) (hfx₁ : f.toFun x ∈ eN₁.source)
    (hx₂ : x ∈ eM₂.source) (hfx₂ : f.toFun x ∈ eN₂.source)
    (hsurj : Function.Surjective (fderiv ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x))) :
    Function.Surjective (fderiv ℝ (eN₂ ∘ f.toFun ∘ eM₂.symm) (eM₂ x)) := by
  have hd_trM : DifferentiableAt ℝ (eM₁ ∘ eM₂.symm) (eM₂ x) :=
    (contDiffAt_transition eM₂ eM₁ heM₂ heM₁ hx₂ hx₁).differentiableAt (by simp)
  have hd_f1 : DifferentiableAt ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x) :=
    (contDiffAt_coord_of_smoothHom f eM₁ eN₁ heM₁ heN₁ hx₁ hfx₁).differentiableAt (by simp)
  have hd_trN : DifferentiableAt ℝ (eN₂ ∘ eN₁.symm) (eN₁ (f.toFun x)) :=
    (contDiffAt_transition eN₁ eN₂ heN₁ heN₂ hfx₁ hfx₂).differentiableAt (by simp)
  have hcomp1 : HasFDerivAt ((eN₁ ∘ f.toFun ∘ eM₁.symm) ∘ (eM₁ ∘ eM₂.symm))
      ((fderiv ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x)).comp
        (fderiv ℝ (eM₁ ∘ eM₂.symm) (eM₂ x))) (eM₂ x) := by
    have h : HasFDerivAt (eN₁ ∘ f.toFun ∘ eM₁.symm)
        (fderiv ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x)) ((eM₁ ∘ eM₂.symm) (eM₂ x)) := by
      simp only [Function.comp_apply, eM₂.left_inv hx₂]
      exact hd_f1.hasFDerivAt
    exact h.comp (eM₂ x) hd_trM.hasFDerivAt
  have hcomp2 : HasFDerivAt ((eN₂ ∘ eN₁.symm) ∘ ((eN₁ ∘ f.toFun ∘ eM₁.symm) ∘ (eM₁ ∘ eM₂.symm)))
      ((fderiv ℝ (eN₂ ∘ eN₁.symm) (eN₁ (f.toFun x))).comp
        ((fderiv ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x)).comp
          (fderiv ℝ (eM₁ ∘ eM₂.symm) (eM₂ x)))) (eM₂ x) := by
    have h : HasFDerivAt (eN₂ ∘ eN₁.symm) (fderiv ℝ (eN₂ ∘ eN₁.symm) (eN₁ (f.toFun x)))
        (((eN₁ ∘ f.toFun ∘ eM₁.symm) ∘ (eM₁ ∘ eM₂.symm)) (eM₂ x)) := by
      simp only [Function.comp_apply, eM₂.left_inv hx₂, eM₁.left_inv hx₁]
      exact hd_trN.hasFDerivAt
    exact h.comp (eM₂ x) hcomp1
  have heq : (eN₂ ∘ eN₁.symm) ∘ ((eN₁ ∘ f.toFun ∘ eM₁.symm) ∘ (eM₁ ∘ eM₂.symm)) =ᶠ[nhds (eM₂ x)]
      (eN₂ ∘ f.toFun ∘ eM₂.symm) := by
    have hW : IsOpen (eM₂.source ∩ eM₁.source ∩ f.toFun ⁻¹' eN₁.source) :=
      (eM₂.open_source.inter eM₁.open_source).inter (eN₁.open_source.preimage f.continuous_toFun)
    have hopen := isOpen_chart_preimage eM₂ hW
    have hmem : eM₂ x ∈ eM₂.symm ⁻¹' (eM₂.source ∩ eM₁.source ∩ f.toFun ⁻¹' eN₁.source) ∩
        eM₂.target := by
      refine ⟨?_, eM₂.map_source hx₂⟩
      simp only [Set.mem_preimage, eM₂.left_inv hx₂]
      exact ⟨⟨hx₂, hx₁⟩, hfx₁⟩
    filter_upwards [hopen.mem_nhds hmem] with v hv
    simp only [Function.comp_apply]
    rw [eM₁.left_inv hv.1.1.2, eN₁.left_inv hv.1.2]
  have hf2 : fderiv ℝ (eN₂ ∘ f.toFun ∘ eM₂.symm) (eM₂ x) =
      (fderiv ℝ (eN₂ ∘ eN₁.symm) (eN₁ (f.toFun x))).comp
        ((fderiv ℝ (eN₁ ∘ f.toFun ∘ eM₁.symm) (eM₁ x)).comp
          (fderiv ℝ (eM₁ ∘ eM₂.symm) (eM₂ x))) :=
    (hcomp2.congr_of_eventuallyEq heq.symm).fderiv
  rw [hf2]
  have htrN_surj : Function.Surjective (fderiv ℝ (eN₂ ∘ eN₁.symm) (eN₁ (f.toFun x))) := by
    intro w
    refine ⟨fderiv ℝ (eN₁ ∘ eN₂.symm) (eN₂ (f.toFun x)) w, ?_⟩
    have h := transition_fderiv_comp eN₂ eN₁ heN₂ heN₁ hfx₂ hfx₁
    exact congr_arg (fun L : (Fin n₂ → ℝ) →L[ℝ] (Fin n₂ → ℝ) => L w) h
  have htrM_surj : Function.Surjective (fderiv ℝ (eM₁ ∘ eM₂.symm) (eM₂ x)) := by
    intro w
    refine ⟨fderiv ℝ (eM₂ ∘ eM₁.symm) (eM₁ x) w, ?_⟩
    have h := transition_fderiv_comp eM₁ eM₂ heM₁ heM₂ hx₁ hx₂
    exact congr_arg (fun L : (Fin m₁ → ℝ) →L[ℝ] (Fin m₁ → ℝ) => L w) h
  exact htrN_surj.comp (hsurj.comp htrM_surj)

/-! ### Section 2: Concrete Smooth Manifolds (`ℝ^n`, Open Submanifolds, Constants, `T1`) -/

def euclidPremanifold (n : ℕ) : SmoothPremanifold where
  carrier := Fin n → ℝ
  top := inferInstance
  SmoothFun U f := ContDiffOn ℝ (⊤ : ℕ∞) f U
  smoothFun_congr _ hfg hf := hf.congr (fun x hx => (hfg x hx).symm)
  smoothFun_mono _ _ hVU hf := hf.mono hVU
  smoothFun_of_local _ hloc := by
    intro x hx
    obtain ⟨V, hV, hxV, _, hfV⟩ := hloc x hx
    exact (hfV.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  localChart x := by
    refine ⟨n, OpenPartialHomeomorph.refl (Fin n → ℝ), Set.mem_univ x, ?_⟩
    intro W _ _ g
    have h1 : (g ∘ (OpenPartialHomeomorph.refl (Fin n → ℝ)).symm) = g := rfl
    have h2 : (OpenPartialHomeomorph.refl (Fin n → ℝ)).symm ⁻¹' W ∩
        (OpenPartialHomeomorph.refl (Fin n → ℝ)).target = W := by
      ext v; simp
    rw [h1, h2]

lemma isSmoothManifold_euclid (n : ℕ) : IsSmoothManifold (euclidPremanifold n) := by
  change T2Space (Fin n → ℝ) ∧ SecondCountableTopology (Fin n → ℝ)
  exact ⟨inferInstance, inferInstance⟩

lemma isChart_euclid_refl (n : ℕ) :
    IsChart (euclidPremanifold n) (OpenPartialHomeomorph.refl (Fin n → ℝ)) := by
  have helper : ∀ (W : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) g W ↔
        ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (OpenPartialHomeomorph.refl (Fin n → ℝ)).symm)
          ((OpenPartialHomeomorph.refl (Fin n → ℝ)).symm ⁻¹' W ∩
            (OpenPartialHomeomorph.refl (Fin n → ℝ)).target) := by
    intro W g
    have h2 : (OpenPartialHomeomorph.refl (Fin n → ℝ)).symm ⁻¹' W ∩
        (OpenPartialHomeomorph.refl (Fin n → ℝ)).target = W := by
      ext v
      simp
    rw [h2]; rfl
  intro W _ _ g
  exact helper W g

def smoothHom_of_contDiff {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : SmoothHom (euclidPremanifold m) (euclidPremanifold n) where
  toFun := f
  continuous_toFun := hf.continuous
  smooth_comp _ hg := hg.comp hf.contDiffOn (Set.mapsTo_preimage f _)

def constHom (M N : SmoothPremanifold) (y : N.carrier) : SmoothHom M N where
  toFun := fun _ => y
  continuous_toFun := continuous_const
  smooth_comp {_V g} hV _ := smoothFun_const M (hV.preimage continuous_const) (g y)

noncomputable def openSubPremanifold (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    SmoothPremanifold where
  carrier := U
  top := inferInstance
  SmoothFun W g :=
    M.SmoothFun (Subtype.val '' W) (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0)
  smoothFun_congr {W f g} hW hfg hf := by
    have hWo : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    refine M.smoothFun_congr hWo ?_ hf
    rintro x ⟨⟨x, hxU⟩, hxW, rfl⟩
    simp only [dif_pos hxU]
    exact hfg ⟨x, hxU⟩ hxW
  smoothFun_mono {W₁ W₂ f} hW₁ hW₂ hW hf :=
    M.smoothFun_mono (hU.isOpenMap_subtype_val W₁ hW₁) (hU.isOpenMap_subtype_val W₂ hW₂)
      (Set.image_mono hW) hf
  smoothFun_of_local {W f} hW hloc := by
    have hWo : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    apply M.smoothFun_of_local hWo
    rintro x ⟨⟨x, hxU⟩, hxW, rfl⟩
    obtain ⟨V, hV, hxV, hVW, hfV⟩ := hloc ⟨x, hxU⟩ hxW
    exact ⟨Subtype.val '' V, hU.isOpenMap_subtype_val V hV, ⟨⟨x, hxU⟩, hxV, rfl⟩,
      Set.image_mono hVW, hfV⟩
  localChart x := by
    have : Nonempty U := ⟨x⟩
    obtain ⟨n, e, hxe, he⟩ := M.localChart x.1
    let e_sub : OpenPartialHomeomorph U (Fin n → ℝ) :=
      (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e
    have hsrc_mem : ∀ z : U, z ∈ e_sub.source ↔ z.1 ∈ e.source := by
      intro z
      simp [e_sub]
    have htgt_mem : ∀ v : Fin n → ℝ, v ∈ e_sub.target ↔ v ∈ e.target ∧ e.symm v ∈ U := by
      intro v
      simp [e_sub]
    have hx_src : x ∈ e_sub.source := (hsrc_mem x).mpr hxe
    refine ⟨n, e_sub, hx_src, ?_⟩
    intro W hW hWsrc g
    have hWo : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    have hWsub : Subtype.val '' W ⊆ e.source := by
      rintro y ⟨z, hzW, rfl⟩
      exact (hsrc_mem z).mp (hWsrc hzW)
    rw [he (Subtype.val '' W) hWo hWsub]
    have hsym_eq : ∀ v, v ∈ e_sub.target → (e_sub.symm v).1 = e.symm v := by
      intro v hvT
      have h2 : e ((e_sub.symm v).1) = v := e_sub.right_inv hvT
      have h3 : (e_sub.symm v).1 ∈ e.source := (hsrc_mem _).mp (e_sub.map_target hvT)
      rw [← e.left_inv h3, h2]
    have hset : e_sub.symm ⁻¹' W ∩ e_sub.target = e.symm ⁻¹' (Subtype.val '' W) ∩ e.target := by
      ext v
      constructor
      · rintro ⟨hvW, hvT⟩
        exact ⟨⟨e_sub.symm v, hvW, hsym_eq v hvT⟩, ((htgt_mem v).mp hvT).1⟩
      · rintro ⟨⟨z, hzW, hzv⟩, hvt⟩
        have hvu : e.symm v ∈ U := hzv ▸ z.2
        have hvT : v ∈ e_sub.target := (htgt_mem v).mpr ⟨hvt, hvu⟩
        have hsym : e_sub.symm v = z := Subtype.ext ((hsym_eq v hvT).trans hzv.symm)
        exact ⟨by show e_sub.symm v ∈ W; rw [hsym]; exact hzW, hvT⟩
    rw [hset]
    refine ⟨fun h => h.congr ?_, fun h => h.congr ?_⟩
    · intro v hv
      rcases hv.1 with ⟨z, hzW, hzv⟩
      have hvu : e.symm v ∈ U := hzv ▸ z.2
      have hvT : v ∈ e_sub.target := (htgt_mem v).mpr ⟨hv.2, hvu⟩
      have hsym : e_sub.symm v = ⟨e.symm v, hvu⟩ := Subtype.ext (hsym_eq v hvT)
      change g (e_sub.symm v) = (if h : e.symm v ∈ U then g ⟨e.symm v, h⟩ else 0)
      rw [dif_pos hvu, hsym]
    · intro v hv
      rcases hv.1 with ⟨z, hzW, hzv⟩
      have hvu : e.symm v ∈ U := hzv ▸ z.2
      have hvT : v ∈ e_sub.target := (htgt_mem v).mpr ⟨hv.2, hvu⟩
      have hsym : e_sub.symm v = ⟨e.symm v, hvu⟩ := Subtype.ext (hsym_eq v hvT)
      change (if h : e.symm v ∈ U then g ⟨e.symm v, h⟩ else 0) = g (e_sub.symm v)
      rw [dif_pos hvu, hsym]

lemma isSmoothManifold_openSub {M : SmoothPremanifold} (hM : IsSmoothManifold M)
    (U : Set M.carrier) (hU : IsOpen U) : IsSmoothManifold (openSubPremanifold M U hU) := by
  rcases hM with ⟨hT2, hSC⟩
  change T2Space U ∧ SecondCountableTopology U
  exact ⟨inferInstance, inferInstance⟩

def openSubIncl (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    SmoothHom (openSubPremanifold M U hU) M where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val
  smooth_comp {V g} hV hg := by
    change M.SmoothFun (Subtype.val '' (Subtype.val ⁻¹' V : Set U))
      (fun x => if hx : x ∈ U then g x else 0)
    have hEq : (Subtype.val '' (Subtype.val ⁻¹' V : Set U) : Set M.carrier) = V ∩ U := by
      ext x; simp [and_comm]
    rw [hEq]
    refine M.smoothFun_congr (hV.inter hU) ?_
      (M.smoothFun_mono hV (hV.inter hU) Set.inter_subset_left hg)
    intro x hx
    simp only [dif_pos hx.2]

lemma isOpenSmoothEmbedding_openSubIncl (M : SmoothPremanifold) (U : Set M.carrier)
    (hU : IsOpen U) : IsOpenSmoothEmbedding (openSubIncl M U hU) := by
  refine ⟨hU.isOpenEmbedding_subtypeVal, ?_⟩
  intro W g hW hg
  refine M.smoothFun_congr (hU.isOpenMap_subtype_val W hW) ?_ hg
  rintro x ⟨⟨x, hxU⟩, _, rfl⟩
  exact dif_pos hxU

lemma t1Space_of_premanifold (M : SmoothPremanifold) : T1Space M.carrier := by
  refine ⟨fun x => ?_⟩
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨n, e, hye, _⟩ := M.localChart y
  by_cases hx : x ∈ e.source
  · have hne : e y ≠ e x := fun heq => hy (by
      show y = x
      rw [← e.left_inv hye, ← e.left_inv hx, heq])
    have ho : IsOpen (e.source ∩ e ⁻¹' {e x}ᶜ) :=
      e.isOpen_inter_preimage isClosed_singleton.isOpen_compl
    refine ⟨e.source ∩ e ⁻¹' {e x}ᶜ, ?_, ho, ⟨hye, hne⟩⟩
    intro z hz hzx
    subst hzx
    exact hz.2 rfl
  · refine ⟨e.source, ?_, e.open_source, hye⟩
    intro z hz hzx
    subst hzx
    exact hx hz

/-! ### Section 3: Split Epimorphisms, Weak Univ Reg Epi, and Non-Submersion Counterexample -/

lemma isCoequalizer_of_split {P : SmoothPremanifold → Prop} {M N : SmoothPremanifold}
    (f : SmoothHom M N) (s : SmoothHom N M) (hfs : f.comp s = SmoothHom.id N) :
    IsCoequalizerIn P f (s.comp f) (SmoothHom.id M) := by
  refine ⟨?_, ?_⟩
  · rw [← smoothHom_comp_assoc, hfs, smoothHom_id_comp, smoothHom_comp_id]
  · intro Z _ h hh
    refine ⟨h.comp s, ?_, ?_⟩
    · dsimp only
      rw [smoothHom_comp_assoc, hh, smoothHom_comp_id]
    · intro u hu
      calc u = u.comp (SmoothHom.id N) := (smoothHom_comp_id u).symm
        _ = u.comp (f.comp s) := by rw [hfs]
        _ = (u.comp f).comp s := (smoothHom_comp_assoc u f s).symm
        _ = h.comp s := by rw [hu]

lemma isRegularEpi_of_split {P : SmoothPremanifold → Prop} {M N : SmoothPremanifold}
    (hPM : P M) (f : SmoothHom M N) (s : SmoothHom N M) (hfs : f.comp s = SmoothHom.id N) :
    IsRegularEpiIn P f :=
  ⟨M, hPM, s.comp f, SmoothHom.id M, isCoequalizer_of_split f s hfs⟩

lemma isWeakUnivRegEpi_of_split {P : SmoothPremanifold → Prop} {M N : SmoothPremanifold}
    (f : SmoothHom M N) (s : SmoothHom N M) (hfs : f.comp s = SmoothHom.id N) :
    IsWeakUnivRegEpiIn P f := by
  intro B Q hPB hPQ g pB pM hpb
  have hcomm : g.comp (SmoothHom.id B) = f.comp (s.comp g) := by
    rw [smoothHom_comp_id, ← smoothHom_comp_assoc, hfs, smoothHom_id_comp]
  obtain ⟨s', ⟨hs'B, _⟩, _⟩ := hpb.2 B hPB (SmoothHom.id B) (s.comp g) hcomm
  exact isRegularEpi_of_split hPQ pB s' hs'B

def counterexampleHom : SmoothHom (euclidPremanifold 2) (euclidPremanifold 1) :=
  smoothHom_of_contDiff (fun v _ => v 0 * (v 1) ^ 2) <| by
    rw [contDiff_pi]
    intro _
    exact (contDiff_apply ℝ ℝ 0).mul ((contDiff_apply ℝ ℝ 1).pow 2)

def counterexampleSec : SmoothHom (euclidPremanifold 1) (euclidPremanifold 2) :=
  smoothHom_of_contDiff (fun t => ![t 0, 1]) <| by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const

lemma counterexampleHom_comp_sec :
    counterexampleHom.comp counterexampleSec = SmoothHom.id (euclidPremanifold 1) := by
  apply smoothHom_ext
  intro t
  funext i
  fin_cases i
  change t 0 * (1 : ℝ) ^ 2 = t 0
  ring

lemma not_isSubmersion_counterexampleHom : ¬ IsSubmersion counterexampleHom := by
  intro hsub
  obtain ⟨m, n, eM, eN, heM, heN, hxM, hxN, hsurj⟩ := hsub (0 : Fin 2 → ℝ)
  have hsurj0 : Function.Surjective
      (fderiv ℝ ((OpenPartialHomeomorph.refl (Fin 1 → ℝ)) ∘ counterexampleHom.toFun ∘
        (OpenPartialHomeomorph.refl (Fin 2 → ℝ)).symm)
        ((OpenPartialHomeomorph.refl (Fin 2 → ℝ)) (0 : Fin 2 → ℝ))) :=
    surjective_fderiv_of_charts counterexampleHom eM eN
      (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.refl _)
      heM heN (isChart_euclid_refl 2) (isChart_euclid_refl 1)
      hxM hxN (Set.mem_univ _) (Set.mem_univ _) hsurj
  have hfn : ((OpenPartialHomeomorph.refl (Fin 1 → ℝ)) ∘ counterexampleHom.toFun ∘
      (OpenPartialHomeomorph.refl (Fin 2 → ℝ)).symm) =
      (fun (v : Fin 2 → ℝ) (_ : Fin 1) => v 0 * (v 1) ^ 2) := rfl
  have hfd : HasFDerivAt (fun (v : Fin 2 → ℝ) (_ : Fin 1) => v 0 * (v 1) ^ 2)
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (0 : Fin 2 → ℝ) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (Real.sqrt_pos.mpr hc)] with v hv
    simp only [zero_add, Pi.zero_apply, zero_apply, sub_zero, zero_mul,
      Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hc) (norm_nonneg v))]
    intro _
    simp only [Pi.sub_apply, sub_zero]
    have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
    have hsq : ‖v‖ ^ 2 < c := by
      have h := sq_lt_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg c]) hv
      rwa [Real.sq_sqrt (le_of_lt hc)] at h
    calc ‖v 0 * (v 1) ^ 2‖ = ‖v 0‖ * ‖v 1‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ ‖v‖ * ‖v‖ ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖v‖ := by ring
      _ ≤ c * ‖v‖ := by gcongr
  have hfd_eq : fderiv ℝ (fun (v : Fin 2 → ℝ) (_ : Fin 1) => v 0 * (v 1) ^ 2) (0 : Fin 2 → ℝ) = 0 :=
    hfd.fderiv
  rw [hfn] at hsurj0
  change Function.Surjective
    (fderiv ℝ (fun (v : Fin 2 → ℝ) (_ : Fin 1) => v 0 * (v 1) ^ 2) (0 : Fin 2 → ℝ)) at hsurj0
  rw [hfd_eq] at hsurj0
  obtain ⟨v, hv⟩ := hsurj0 (fun _ => 1)
  have : (0 : ℝ) = 1 := congr_fun hv 0
  norm_num at this

/-! ### Section 4: Regular Monomorphisms & Gluing `M ∪_U M` -/

lemma isClosed_range_of_isRegularMono_man {A M : SmoothPremanifold} (f : SmoothHom A M)
    (hreg : IsRegularMonoIn IsSmoothManifold f) : IsClosed (Set.range f.toFun) := by
  obtain ⟨Z, hZ, g₁, g₂, hcomm, huniv⟩ := hreg
  have : T2Space Z.carrier := hZ.1
  have hrange : Set.range f.toFun = {x : M.carrier | g₁.toFun x = g₂.toFun x} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact congr_fun (congr_arg SmoothHom.toFun hcomm) a
    · intro hgx
      have hc : g₁.comp (constHom (euclidPremanifold 0) M x) =
          g₂.comp (constHom (euclidPremanifold 0) M x) :=
        smoothHom_ext fun _ => hgx
      obtain ⟨u, hu, _⟩ := huniv (euclidPremanifold 0) (isSmoothManifold_euclid 0)
        (constHom (euclidPremanifold 0) M x) hc
      refine ⟨u.toFun (0 : Fin 0 → ℝ), ?_⟩
      exact congr_fun (congr_arg SmoothHom.toFun hu) (0 : Fin 0 → ℝ)
  rw [hrange]
  exact isClosed_eq g₁.continuous_toFun g₂.continuous_toFun

/-- Equivalence relation gluing two copies of `M` along an open subset `U`. -/
def glueSetoid (M : SmoothPremanifold) (U : Set M.carrier) : Setoid (M.carrier ⊕ M.carrier) where
  r a b := a = b ∨ ∃ x ∈ U, (a = Sum.inl x ∧ b = Sum.inr x) ∨ (a = Sum.inr x ∧ b = Sum.inl x)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
    · rintro a b c (rfl | ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) hbc
      · exact hbc
      · rcases hbc with rfl | ⟨y, hy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact Or.inr ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
        · cases h1
        · cases h1; exact Or.inl rfl
      · rcases hbc with rfl | ⟨y, hy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact Or.inr ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
        · cases h1; exact Or.inl rfl
        · cases h1

def glueInlFun (M : SmoothPremanifold) (U : Set M.carrier) :
    M.carrier → Quotient (glueSetoid M U) :=
  fun x => Quotient.mk (glueSetoid M U) (Sum.inl x)

def glueInrFun (M : SmoothPremanifold) (U : Set M.carrier) :
    M.carrier → Quotient (glueSetoid M U) :=
  fun x => Quotient.mk (glueSetoid M U) (Sum.inr x)

lemma glueInl_injective (M : SmoothPremanifold) (U : Set M.carrier) :
    Function.Injective (glueInlFun M U) := by
  intro x y h
  have hr := Quotient.exact h
  rcases hr with h1 | ⟨z, _, ⟨_, h2⟩ | ⟨h2, _⟩⟩
  · exact Sum.inl.inj h1
  · cases h2
  · cases h2

lemma glueInr_injective (M : SmoothPremanifold) (U : Set M.carrier) :
    Function.Injective (glueInrFun M U) := by
  intro x y h
  have hr := Quotient.exact h
  rcases hr with h1 | ⟨z, _, ⟨h2, _⟩ | ⟨_, h2⟩⟩
  · exact Sum.inr.inj h1
  · cases h2
  · cases h2

lemma glueInl_eq_glueInr_iff (M : SmoothPremanifold) (U : Set M.carrier) (x y : M.carrier) :
    glueInlFun M U x = glueInrFun M U y ↔ x = y ∧ x ∈ U := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · cases h1
    · cases h1; cases h2; exact ⟨rfl, hz⟩
    · cases h1
  · rintro ⟨rfl, hx⟩
    exact Quotient.sound (Or.inr ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩)

lemma isOpenEmbedding_glueInl (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    Topology.IsOpenEmbedding (glueInlFun M U) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp continuous_inl) (glueInl_injective M U) ?_
  intro W hW
  rw [isOpen_coinduced, isOpen_sum_iff]
  constructor
  · have hpre : Sum.inl ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInlFun M U '' W)) = W := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hyW, hyx⟩
        rw [← glueInl_injective M U hyx]; exact hyW
      · intro hxW; exact ⟨x, hxW, rfl⟩
    change IsOpen (Sum.inl ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInlFun M U '' W)))
    rw [hpre]; exact hW
  · have hpre : Sum.inr ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInlFun M U '' W)) = W ∩ U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hyW, hyx⟩
        rcases (glueInl_eq_glueInr_iff M U y x).mp hyx with ⟨rfl, hyU⟩
        exact ⟨hyW, hyU⟩
      · rintro ⟨hxW, hxU⟩
        exact ⟨x, hxW, (glueInl_eq_glueInr_iff M U x x).mpr ⟨rfl, hxU⟩⟩
    change IsOpen (Sum.inr ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInlFun M U '' W)))
    rw [hpre]; exact hW.inter hU

lemma isOpenEmbedding_glueInr (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    Topology.IsOpenEmbedding (glueInrFun M U) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp continuous_inr) (glueInr_injective M U) ?_
  intro W hW
  rw [isOpen_coinduced, isOpen_sum_iff]
  constructor
  · have hpre : Sum.inl ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInrFun M U '' W)) = W ∩ U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hyW, hyx⟩
        rcases (glueInl_eq_glueInr_iff M U x y).mp hyx.symm with ⟨rfl, hxU⟩
        exact ⟨hyW, hxU⟩
      · rintro ⟨hxW, hxU⟩
        exact ⟨x, hxW, ((glueInl_eq_glueInr_iff M U x x).mpr ⟨rfl, hxU⟩).symm⟩
    change IsOpen (Sum.inl ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInrFun M U '' W)))
    rw [hpre]; exact hW.inter hU
  · have hpre : Sum.inr ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInrFun M U '' W)) = W := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hyW, hyx⟩
        rw [← glueInr_injective M U hyx]; exact hyW
      · intro hxW; exact ⟨x, hxW, rfl⟩
    change IsOpen (Sum.inr ⁻¹' (Quotient.mk (glueSetoid M U) ⁻¹' (glueInrFun M U '' W)))
    rw [hpre]; exact hW

def gluedPremanifold (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    SmoothPremanifold where
  carrier := Quotient (glueSetoid M U)
  top := inferInstance
  SmoothFun W g :=
    M.SmoothFun (glueInlFun M U ⁻¹' W) (g ∘ glueInlFun M U) ∧
    M.SmoothFun (glueInrFun M U ⁻¹' W) (g ∘ glueInrFun M U)
  smoothFun_congr {W f g} hW hfg hf := by
    have h1 := isOpenEmbedding_glueInl M U hU
    have h2 := isOpenEmbedding_glueInr M U hU
    exact ⟨M.smoothFun_congr (hW.preimage h1.continuous) (fun x hx => hfg _ hx) hf.1,
           M.smoothFun_congr (hW.preimage h2.continuous) (fun x hx => hfg _ hx) hf.2⟩
  smoothFun_mono {W₁ W₂ f} hW₁ hW₂ hW hf := by
    have h1 := isOpenEmbedding_glueInl M U hU
    have h2 := isOpenEmbedding_glueInr M U hU
    exact ⟨M.smoothFun_mono (hW₁.preimage h1.continuous) (hW₂.preimage h1.continuous)
             (Set.preimage_mono hW) hf.1,
           M.smoothFun_mono (hW₁.preimage h2.continuous) (hW₂.preimage h2.continuous)
             (Set.preimage_mono hW) hf.2⟩
  smoothFun_of_local {W f} hW hloc := by
    have h1 := isOpenEmbedding_glueInl M U hU
    have h2 := isOpenEmbedding_glueInr M U hU
    constructor
    · apply M.smoothFun_of_local (hW.preimage h1.continuous)
      intro x hx
      obtain ⟨V, hV, hxV, hVW, hfV⟩ := hloc (glueInlFun M U x) hx
      exact ⟨glueInlFun M U ⁻¹' V, hV.preimage h1.continuous, hxV,
        Set.preimage_mono hVW, hfV.1⟩
    · apply M.smoothFun_of_local (hW.preimage h2.continuous)
      intro x hx
      obtain ⟨V, hV, hxV, hVW, hfV⟩ := hloc (glueInrFun M U x) hx
      exact ⟨glueInrFun M U ⁻¹' V, hV.preimage h2.continuous, hxV,
        Set.preimage_mono hVW, hfV.2⟩
  localChart z := by
    refine Quotient.inductionOn z fun s => ?_
    have h1 := isOpenEmbedding_glueInl M U hU
    have h2 := isOpenEmbedding_glueInr M U hU
    rcases s with x | x
    · have : Nonempty M.carrier := ⟨x⟩
      obtain ⟨n, e, hxe, he⟩ := M.localChart x
      let eL : OpenPartialHomeomorph (Quotient (glueSetoid M U)) (Fin n → ℝ) :=
        (h1.toOpenPartialHomeomorph (glueInlFun M U)).symm.trans e
      have hsrc : eL.source = glueInlFun M U '' e.source := by
        ext q
        simp only [eL, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨y, _, rfl⟩, hy⟩
          have hsym : (h1.toOpenPartialHomeomorph (glueInlFun M U)).symm (glueInlFun M U y) = y :=
            (h1.toOpenPartialHomeomorph (glueInlFun M U)).left_inv (Set.mem_univ y)
          rw [hsym] at hy
          exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨y, Set.mem_univ y, rfl⟩, ?_⟩
          have hsym : (h1.toOpenPartialHomeomorph (glueInlFun M U)).symm (glueInlFun M U y) = y :=
            (h1.toOpenPartialHomeomorph (glueInlFun M U)).left_inv (Set.mem_univ y)
          rw [hsym]; exact hy
      have htgt : eL.target = e.target := by
        ext v
        simp [eL]
      refine ⟨n, eL, hsrc ▸ ⟨x, hxe, rfl⟩, ?_⟩
      intro W hW hWsrc g
      have hpre_sub : glueInlFun M U ⁻¹' W ⊆ e.source := by
        intro y hy
        have : glueInlFun M U y ∈ glueInlFun M U '' e.source := hsrc ▸ hWsrc hy
        rcases this with ⟨y', hy', hyy'⟩
        rwa [← glueInl_injective M U hyy']
      have hset : eL.symm ⁻¹' W ∩ eL.target = e.symm ⁻¹' (glueInlFun M U ⁻¹' W) ∩ e.target := by
        rw [htgt]; rfl
      rw [hset]
      have hfun : g ∘ eL.symm = (g ∘ glueInlFun M U) ∘ e.symm := rfl
      rw [hfun,
        ← he (glueInlFun M U ⁻¹' W) (hW.preimage h1.continuous) hpre_sub (g ∘ glueInlFun M U)]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have hpre_r : glueInrFun M U ⁻¹' W ⊆ glueInlFun M U ⁻¹' W ∩ U := by
        intro y hy
        have : glueInrFun M U y ∈ glueInlFun M U '' e.source := hsrc ▸ hWsrc hy
        rcases this with ⟨y', _, hyy'⟩
        rcases (glueInl_eq_glueInr_iff M U y' y).mp hyy' with ⟨rfl, hyU⟩
        refine ⟨?_, hyU⟩
        change glueInlFun M U y' ∈ W
        rw [hyy']; exact hy
      have hmono := M.smoothFun_mono (hW.preimage h1.continuous) (hW.preimage h2.continuous)
        (hpre_r.trans Set.inter_subset_left) h
      refine M.smoothFun_congr (hW.preimage h2.continuous) ?_ hmono
      intro y hy
      simp only [Function.comp_apply]
      rw [(glueInl_eq_glueInr_iff M U y y).mpr ⟨rfl, (hpre_r hy).2⟩]
    · have : Nonempty M.carrier := ⟨x⟩
      obtain ⟨n, e, hxe, he⟩ := M.localChart x
      let eR : OpenPartialHomeomorph (Quotient (glueSetoid M U)) (Fin n → ℝ) :=
        (h2.toOpenPartialHomeomorph (glueInrFun M U)).symm.trans e
      have hsrc : eR.source = glueInrFun M U '' e.source := by
        ext q
        simp only [eR, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨y, _, rfl⟩, hy⟩
          have hsym : (h2.toOpenPartialHomeomorph (glueInrFun M U)).symm (glueInrFun M U y) = y :=
            (h2.toOpenPartialHomeomorph (glueInrFun M U)).left_inv (Set.mem_univ y)
          rw [hsym] at hy
          exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨y, Set.mem_univ y, rfl⟩, ?_⟩
          have hsym : (h2.toOpenPartialHomeomorph (glueInrFun M U)).symm (glueInrFun M U y) = y :=
            (h2.toOpenPartialHomeomorph (glueInrFun M U)).left_inv (Set.mem_univ y)
          rw [hsym]; exact hy
      have htgt : eR.target = e.target := by
        ext v
        simp [eR]
      refine ⟨n, eR, hsrc ▸ ⟨x, hxe, rfl⟩, ?_⟩
      intro W hW hWsrc g
      have hpre_sub : glueInrFun M U ⁻¹' W ⊆ e.source := by
        intro y hy
        have : glueInrFun M U y ∈ glueInrFun M U '' e.source := hsrc ▸ hWsrc hy
        rcases this with ⟨y', hy', hyy'⟩
        rwa [← glueInr_injective M U hyy']
      have hset : eR.symm ⁻¹' W ∩ eR.target = e.symm ⁻¹' (glueInrFun M U ⁻¹' W) ∩ e.target := by
        rw [htgt]; rfl
      rw [hset]
      have hfun : g ∘ eR.symm = (g ∘ glueInrFun M U) ∘ e.symm := rfl
      rw [hfun,
        ← he (glueInrFun M U ⁻¹' W) (hW.preimage h2.continuous) hpre_sub (g ∘ glueInrFun M U)]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have hpre_l : glueInlFun M U ⁻¹' W ⊆ glueInrFun M U ⁻¹' W ∩ U := by
        intro y hy
        have : glueInlFun M U y ∈ glueInrFun M U '' e.source := hsrc ▸ hWsrc hy
        rcases this with ⟨y', _, hyy'⟩
        rcases (glueInl_eq_glueInr_iff M U y y').mp hyy'.symm with ⟨rfl, hyU⟩
        refine ⟨?_, hyU⟩
        change glueInrFun M U y ∈ W
        rw [hyy']; exact hy
      have hmono := M.smoothFun_mono (hW.preimage h2.continuous) (hW.preimage h1.continuous)
        (hpre_l.trans Set.inter_subset_left) h
      refine M.smoothFun_congr (hW.preimage h1.continuous) ?_ hmono
      intro y hy
      simp only [Function.comp_apply]
      rw [((glueInl_eq_glueInr_iff M U y y).mpr ⟨rfl, (hpre_l hy).2⟩).symm]

def glueInlHom (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    SmoothHom M (gluedPremanifold M U hU) where
  toFun := glueInlFun M U
  continuous_toFun := (isOpenEmbedding_glueInl M U hU).continuous
  smooth_comp _ h := h.1

def glueInrHom (M : SmoothPremanifold) (U : Set M.carrier) (hU : IsOpen U) :
    SmoothHom M (gluedPremanifold M U hU) where
  toFun := glueInrFun M U
  continuous_toFun := (isOpenEmbedding_glueInr M U hU).continuous
  smooth_comp _ h := h.2

lemma isRegularMono_preman_of_isOpenSmoothEmbedding {A M : SmoothPremanifold}
    (f : SmoothHom A M) (hf : IsOpenSmoothEmbedding f) :
    IsRegularMonoIn (fun _ => True) f := by
  have hU : IsOpen (Set.range f.toFun) := hf.1.isOpen_range
  refine ⟨gluedPremanifold M (Set.range f.toFun) hU, trivial,
    glueInlHom M (Set.range f.toFun) hU, glueInrHom M (Set.range f.toFun) hU, ?_, ?_⟩
  · apply smoothHom_ext
    intro a
    exact (glueInl_eq_glueInr_iff M _ _ _).mpr ⟨rfl, ⟨a, rfl⟩⟩
  · intro T _ h hh
    have hrange : ∀ t, h.toFun t ∈ Set.range f.toFun := by
      intro t
      have ht := congr_fun (congr_arg SmoothHom.toFun hh) t
      exact ((glueInl_eq_glueInr_iff M _ _ _).mp ht).2
    let uFun : T.carrier → A.carrier := fun t => Classical.choose (hrange t)
    have hfu : ∀ t, f.toFun (uFun t) = h.toFun t := fun t => Classical.choose_spec (hrange t)
    have hu_cont : Continuous uFun := by
      rw [hf.1.isInducing.continuous_iff]
      have : f.toFun ∘ uFun = h.toFun := funext hfu
      rw [this]
      exact h.continuous_toFun
    let u : SmoothHom T A := {
      toFun := uFun
      continuous_toFun := hu_cont
      smooth_comp := by
        intro V g hV hg
        let gExt : M.carrier → ℝ := fun y =>
          if hy : y ∈ Set.range f.toFun then g (Classical.choose hy) else 0
        have hgExt_comp : ∀ a, gExt (f.toFun a) = g a := by
          intro a
          have hy : f.toFun a ∈ Set.range f.toFun := ⟨a, rfl⟩
          simp only [gExt, dif_pos hy]
          congr 1
          exact hf.1.injective (Classical.choose_spec hy)
        have hV_sm : A.SmoothFun V (gExt ∘ f.toFun) :=
          A.smoothFun_congr hV (fun a _ => (hgExt_comp a).symm) hg
        have hM_sm : M.SmoothFun (f.toFun '' V) gExt := hf.2 V gExt hV hV_sm
        have hT_sm : T.SmoothFun (h.toFun ⁻¹' (f.toFun '' V)) (gExt ∘ h.toFun) :=
          h.smooth_comp (hf.1.isOpenMap V hV) hM_sm
        have hpre : h.toFun ⁻¹' (f.toFun '' V) = uFun ⁻¹' V := by
          ext t
          simp only [Set.mem_preimage, Set.mem_image, ← hfu t]
          exact ⟨fun ⟨a, haV, hfa⟩ => hf.1.injective hfa ▸ haV, fun ht => ⟨uFun t, ht, rfl⟩⟩
        rw [hpre] at hT_sm
        refine T.smoothFun_congr (hV.preimage hu_cont) ?_ hT_sm
        intro t _
        simp only [Function.comp_apply, ← hfu t, hgExt_comp]
    }
    refine ⟨u, smoothHom_ext hfu, ?_⟩
    intro u' hu'
    apply smoothHom_ext
    intro t
    apply hf.1.injective
    have h1 := congr_fun (congr_arg SmoothHom.toFun hu') t
    exact h1.trans (hfu t).symm

lemma unitInterval_separates_regularMono :
    ∃ (A M : SmoothPremanifold) (f : SmoothHom A M),
      IsSmoothManifold A ∧ IsSmoothManifold M ∧
      IsRegularMonoIn (fun _ => True) f ∧ ¬ IsRegularMonoIn IsSmoothManifold f := by
  let U : Set (Fin 1 → ℝ) := {v | 0 < v 0 ∧ v 0 < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  refine ⟨openSubPremanifold (euclidPremanifold 1) U hU, euclidPremanifold 1,
    openSubIncl (euclidPremanifold 1) U hU,
    isSmoothManifold_openSub (isSmoothManifold_euclid 1) U hU,
    isSmoothManifold_euclid 1,
    isRegularMono_preman_of_isOpenSmoothEmbedding (openSubIncl (euclidPremanifold 1) U hU)
      (isOpenSmoothEmbedding_openSubIncl (euclidPremanifold 1) U hU), ?_⟩
  intro hreg
  have hcl : IsClosed (Set.range (openSubIncl (euclidPremanifold 1) U hU).toFun) :=
    isClosed_range_of_isRegularMono_man _ hreg
  have hrange : Set.range (openSubIncl (euclidPremanifold 1) U hU).toFun = U := Subtype.range_val
  rw [hrange] at hcl
  have h0_mem : (0 : Fin 1 → ℝ) ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ_ltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    refine ⟨fun _ => δ, ⟨hδ_pos, hδ_lt1⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    simp [Real.dist_eq, abs_of_pos hδ_pos, hδ_ltε]
  have h0_in : (0 : Fin 1 → ℝ) ∈ U := hcl.closure_subset h0_mem
  exact lt_irrefl 0 h0_in.1

/-! ### Section 5: Surjectivity of Regular Epimorphisms in `PreMan` and `Man` -/

lemma surjective_of_isRegularEpi_preman {M N : SmoothPremanifold} (f : SmoothHom M N)
    (hreg : IsRegularEpiIn (fun _ => True) f) : Function.Surjective f.toFun := by
  obtain ⟨R, _, a, b, hcomm, huniv⟩ := hreg
  have : T1Space N.carrier := t1Space_of_premanifold N
  intro y₀
  by_contra hy₀
  have hU : IsOpen ({y₀}ᶜ : Set N.carrier) := isClosed_singleton.isOpen_compl
  let Z := gluedPremanifold N ({y₀}ᶜ) hU
  let g₁ := glueInlHom N ({y₀}ᶜ) hU
  let g₂ := glueInrHom N ({y₀}ᶜ) hU
  have hg_eq : g₁.comp f = g₂.comp f := by
    apply smoothHom_ext
    intro x
    have hne : f.toFun x ≠ y₀ := fun h => hy₀ ⟨x, h⟩
    exact (glueInl_eq_glueInr_iff N _ _ _).mpr ⟨rfl, hne⟩
  have hha : (g₁.comp f).comp a = (g₁.comp f).comp b := by
    rw [smoothHom_comp_assoc, smoothHom_comp_assoc, hcomm]
  obtain ⟨_, _, huniq⟩ := huniv Z trivial (g₁.comp f) hha
  have h12 : g₁ = g₂ := (huniq g₁ rfl).trans (huniq g₂ hg_eq.symm).symm
  have hy := congr_fun (congr_arg SmoothHom.toFun h12) y₀
  exact ((glueInl_eq_glueInr_iff N _ _ _).mp hy).2 rfl

lemma surjective_of_isRegularEpi_man {M N : SmoothPremanifold}
    (hN : IsSmoothManifold N) (f : SmoothHom M N)
    (hreg : IsRegularEpiIn IsSmoothManifold f) : Function.Surjective f.toFun := by
  obtain ⟨R, _, a, b, hcomm, huniv⟩ := hreg
  have : T2Space N.carrier := hN.1
  intro y₀
  by_contra hy₀
  obtain ⟨n, e, hy₀e, he⟩ := N.localChart y₀
  -- Helper: given smooth ψ on Fin n → ℝ supported in closedBall (e y₀) r ⊆ e.target,
  -- extend by 0 outside e.source to a smooth function on N.
  have extend_bump : ∀ (r : ℝ) (hr : 0 < r) (hrT : Metric.closedBall (e y₀) r ⊆ e.target)
      (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ v, v ∉ Metric.closedBall (e y₀) r → ψ v = 0) →
      ∃ g : SmoothHom N (euclidPremanifold 1),
        ∀ y, g.toFun y 0 = if y ∈ e.source then ψ (e y) else 0 := by
    intro r hr hrT ψ hψ hsupp
    let K : Set N.carrier := e.symm '' Metric.closedBall (e y₀) r
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (e y₀) r).image_of_continuousOn
        (e.continuousOn_symm.mono hrT)
    have hK_closed : IsClosed K := hK_compact.isClosed
    let gFun : N.carrier → ℝ := fun y => if y ∈ e.source then ψ (e y) else 0
    have hg_zero_off_K : ∀ y ∉ K, gFun y = 0 := by
      intro y hyK
      simp only [gFun]
      split_ifs with hys
      · apply hsupp
        intro hmem
        exact hyK ⟨e y, hmem, e.left_inv hys⟩
      · rfl
    have hg_smooth : N.SmoothFun Set.univ gFun := by
      apply N.smoothFun_of_local isOpen_univ
      intro y _
      by_cases hyK : y ∈ K
      · rcases hyK with ⟨v, hvB, rfl⟩
        have hmem : e.symm v ∈ e.source := e.map_target (hrT hvB)
        refine ⟨e.source, e.open_source, hmem, Set.subset_univ _, ?_⟩
        rw [he e.source e.open_source (Set.Subset.refl _)]
        have hcongr : Set.EqOn (gFun ∘ e.symm) ψ (e.symm ⁻¹' e.source ∩ e.target) := by
          intro w hw
          simp only [Function.comp_apply, gFun, if_pos (e.map_target hw.2), e.right_inv hw.2]
        exact hψ.contDiffOn.congr hcongr
      · refine ⟨Kᶜ, hK_closed.isOpen_compl, hyK, Set.subset_univ _, ?_⟩
        exact N.smoothFun_congr hK_closed.isOpen_compl (fun z hz => (hg_zero_off_K z hz).symm)
          (smoothFun_const N hK_closed.isOpen_compl 0)
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hyK : y ∈ K
      · rcases hyK with ⟨v, hvB, rfl⟩
        have hmem : e.symm v ∈ e.source := e.map_target (hrT hvB)
        have heq : gFun =ᶠ[nhds (e.symm v)] (fun z => ψ (e z)) := by
          filter_upwards [e.open_source.mem_nhds hmem] with z hz
          simp only [gFun, if_pos hz]
        exact ((hψ.continuous.continuousAt.comp (e.continuousAt hmem)).congr heq.symm)
      · have heq : gFun =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
          exact hg_zero_off_K z hz
        exact continuousAt_const.congr heq.symm
    refine ⟨{
      toFun := fun y _ => gFun y
      continuous_toFun := continuous_pi fun _ => hg_cont
      smooth_comp := by
        intro V φ hV hφ
        apply N.smoothFun_of_local (hV.preimage (continuous_pi fun _ => hg_cont))
        intro y hy
        obtain ⟨k, ek, hyk, hek⟩ := N.localChart y
        let W := (fun y (_ : Fin 1) => gFun y) ⁻¹' V ∩ ek.source
        have hW : IsOpen W := (hV.preimage (continuous_pi fun _ => hg_cont)).inter ek.open_source
        refine ⟨W, hW, ⟨hy, hyk⟩, Set.inter_subset_left, ?_⟩
        rw [hek W hW Set.inter_subset_right]
        have hgW : N.SmoothFun W gFun :=
          N.smoothFun_mono isOpen_univ hW (Set.subset_univ _) hg_smooth
        have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (gFun ∘ ek.symm) (ek.symm ⁻¹' W ∩ ek.target) :=
          (hek W hW Set.inter_subset_right gFun).mp hgW
        have hg_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun v (_ : Fin 1) => gFun (ek.symm v))
            (ek.symm ⁻¹' W ∩ ek.target) := by
          rw [contDiffOn_pi]; intro _; exact hg_cd
        have hmaps : Set.MapsTo (fun v (_ : Fin 1) => gFun (ek.symm v))
            (ek.symm ⁻¹' W ∩ ek.target) V := fun v hv => hv.1.1
        exact hφ.comp hg_pi hmaps
    }, fun _ => rfl⟩
  -- Pick r > 0 with closedBall (e y₀) (2*r) ⊆ e.target
  obtain ⟨r₂, hr₂_pos, hr₂T⟩ := Metric.isOpen_iff.mp e.open_target (e y₀) (e.map_source hy₀e)
  have hcb : Metric.closedBall (e y₀) (r₂ / 2) ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr₂_pos)).trans hr₂T
  -- Case 1: y₀ ∉ closure (Set.range f.toFun)
  by_cases hcl : y₀ ∈ closure (Set.range f.toFun)
  · -- Case 2: y₀ ∈ closure (Set.range f.toFun).
    -- Notice n ≠ 0: if n = 0, e.source = {y₀} is open, contradicting
    -- y₀ ∈ closure (range f) \ range f!
    by_cases hn0 : n = 0
    · subst hn0
      have hsrc_eq : e.source = {y₀} := by
        ext z
        constructor
        · intro hz
          have : e z = e y₀ := Subsingleton.elim _ _
          show z = y₀
          rw [← e.left_inv hz, ← e.left_inv hy₀e, this]
        · rintro rfl; exact hy₀e
      have hopen_sing : IsOpen ({y₀} : Set N.carrier) := hsrc_eq ▸ e.open_source
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl {y₀} hopen_sing rfl
      rw [Set.mem_singleton_iff] at hz1
      exact hy₀ (hz1 ▸ hz2)
    · -- n ≥ 1: build blow-up smooth map h : M → ℝ¹ via χ(e(f x)) / ∑ i, (e(f x) i - e y₀ i)^2
      let r := r₂ / 2
      have hr : 0 < r := half_pos hr₂_pos
      let bump : ContDiffBump (e y₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      let K : Set N.carrier := e.symm '' Metric.closedBall (e y₀) r
      have hK_closed : IsClosed K :=
        ((isCompact_closedBall (e y₀) r).image_of_continuousOn
          (e.continuousOn_symm.mono hcb)).isClosed
      let d2 : (Fin n → ℝ) → ℝ := fun v => ∑ i : Fin n, (v i - e y₀ i) ^ 2
      have hd2_pos : ∀ v, v ≠ e y₀ → 0 < d2 v := by
        intro v hne
        have ⟨i, hi⟩ : ∃ i, v i ≠ e y₀ i := Function.ne_iff.mp hne
        exact Finset.sum_pos' (fun j _ => sq_nonneg _)
          ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
      have hd2_cd : ContDiff ℝ (⊤ : ℕ∞) d2 :=
        ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2
      let blowFun : N.carrier → ℝ := fun y =>
        if y ∈ e.source then bump (e y) / d2 (e y) else 0
      let hFun : M.carrier → ℝ := blowFun ∘ f.toFun
      have hne_y0 : ∀ x : M.carrier, f.toFun x ≠ y₀ := fun x hx => hy₀ ⟨x, hx⟩
      have hblow_zero_off_K : ∀ y ∉ K, blowFun y = 0 := by
        intro y hyK
        simp only [blowFun]
        split_ifs with hys
        · have hnot : e y ∉ Metric.ball (e y₀) r := by
            intro hb
            exact hyK ⟨e y, Metric.ball_subset_closedBall hb, e.left_inv hys⟩
          have hb0 : bump (e y) = 0 := by
            by_contra hnz
            exact hnot (bump.support_eq ▸ hnz)
          rw [hb0, zero_div]
        · rfl
      have hh_smooth : M.SmoothFun Set.univ hFun := by
        apply M.smoothFun_of_local isOpen_univ
        intro x _
        by_cases hfxK : f.toFun x ∈ K
        · rcases hfxK with ⟨v, hvB, hfv⟩
          have hfx_src : f.toFun x ∈ e.source := hfv ▸ e.map_target (hcb hvB)
          let V₀ : Set N.carrier := e.source \ {y₀}
          have hV₀ : IsOpen V₀ := e.open_source.sdiff isClosed_singleton
          have hV₀_sm : N.SmoothFun V₀ blowFun := by
            rw [he V₀ hV₀ Set.sdiff_subset]
            have hcongr : Set.EqOn (blowFun ∘ e.symm) (fun w => bump w / d2 w)
                (e.symm ⁻¹' V₀ ∩ e.target) := by
              intro w hw
              simp only [Function.comp_apply, blowFun, if_pos (e.map_target hw.2), e.right_inv hw.2]
            refine ContDiffOn.congr ?_ hcongr
            refine (bump.contDiff.contDiffOn).div hd2_cd.contDiffOn ?_
            intro w hw
            have hwne : w ≠ e y₀ := by
              intro hweq
              have : e.symm w = y₀ := by rw [hweq, e.left_inv hy₀e]
              exact hw.1.2 this
            exact ne_of_gt (hd2_pos w hwne)
          have hf_pre : M.SmoothFun (f.toFun ⁻¹' V₀) hFun := f.smooth_comp hV₀ hV₀_sm
          exact ⟨f.toFun ⁻¹' V₀, hV₀.preimage f.continuous_toFun, ⟨hfx_src, hne_y0 x⟩,
            Set.subset_univ _, hf_pre⟩
        · refine ⟨f.toFun ⁻¹' Kᶜ, hK_closed.isOpen_compl.preimage f.continuous_toFun, hfxK,
            Set.subset_univ _, ?_⟩
          exact M.smoothFun_congr (hK_closed.isOpen_compl.preimage f.continuous_toFun)
            (fun z hz => (hblow_zero_off_K (f.toFun z) hz).symm)
            (smoothFun_const M (hK_closed.isOpen_compl.preimage f.continuous_toFun) 0)
      have hh_cont : Continuous hFun := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hfxK : f.toFun x ∈ K
        · rcases hfxK with ⟨v, hvB, hfv⟩
          have hfx_src : f.toFun x ∈ e.source := hfv ▸ e.map_target (hcb hvB)
          have hfx_ne : e (f.toFun x) ≠ e y₀ := fun heq =>
            hne_y0 x (by rw [← e.left_inv hfx_src, ← e.left_inv hy₀e, heq])
          have hV₀ : IsOpen (f.toFun ⁻¹' (e.source \ {y₀})) :=
            (e.open_source.sdiff isClosed_singleton).preimage f.continuous_toFun
          have heq : hFun =ᶠ[nhds x] (fun z => bump (e (f.toFun z)) / d2 (e (f.toFun z))) := by
            filter_upwards [hV₀.mem_nhds ⟨hfx_src, hne_y0 x⟩] with z hz
            simp only [hFun, Function.comp_apply, blowFun, if_pos hz.1]
          have hcont_ef : ContinuousAt (fun z => e (f.toFun z)) x :=
            (e.continuousAt hfx_src).comp f.continuous_toFun.continuousAt
          exact (((bump.continuous.continuousAt.comp hcont_ef).div
            (hd2_cd.continuous.continuousAt.comp hcont_ef)
            (ne_of_gt (hd2_pos _ hfx_ne))).congr heq.symm)
        · have heq : hFun =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
            filter_upwards [(hK_closed.isOpen_compl.preimage f.continuous_toFun).mem_nhds hfxK]
              with z hz
            exact hblow_zero_off_K (f.toFun z) hz
          exact continuousAt_const.congr heq.symm
      let hHom : SmoothHom M (euclidPremanifold 1) := {
        toFun := fun x _ => hFun x
        continuous_toFun := continuous_pi fun _ => hh_cont
        smooth_comp := by
          intro V φ hV hφ
          apply M.smoothFun_of_local (hV.preimage (continuous_pi fun _ => hh_cont))
          intro x hx
          obtain ⟨k, ek, hxk, hek⟩ := M.localChart x
          let W := (fun z (_ : Fin 1) => hFun z) ⁻¹' V ∩ ek.source
          have hW : IsOpen W := (hV.preimage (continuous_pi fun _ => hh_cont)).inter ek.open_source
          refine ⟨W, hW, ⟨hx, hxk⟩, Set.inter_subset_left, ?_⟩
          rw [hek W hW Set.inter_subset_right]
          have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (hFun ∘ ek.symm) (ek.symm ⁻¹' W ∩ ek.target) :=
            (hek W hW Set.inter_subset_right hFun).mp
              (M.smoothFun_mono isOpen_univ hW (Set.subset_univ _) hh_smooth)
          have hg_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun v (_ : Fin 1) => hFun (ek.symm v))
              (ek.symm ⁻¹' W ∩ ek.target) := by
            rw [contDiffOn_pi]; intro _; exact hg_cd
          exact hφ.comp hg_pi (fun v hv => hv.1.1)
      }
      have hha : hHom.comp a = hHom.comp b := by
        apply smoothHom_ext
        intro t
        have hab : f.toFun (a.toFun t) = f.toFun (b.toFun t) :=
          congr_fun (congr_arg SmoothHom.toFun hcomm) t
        funext _
        change blowFun (f.toFun (a.toFun t)) = blowFun (f.toFun (b.toFun t))
        rw [hab]
      obtain ⟨u, hu, _⟩ := huniv (euclidPremanifold 1) (isSmoothManifold_euclid 1) hHom hha
      -- u is continuous at y₀, so bounded near y₀, contradicting blow-up of hHom!
      let C : ℝ := |u.toFun y₀ 0| + 1
      have hC_pos : 0 < C := by positivity
      have hu_cont0 : ContinuousAt (fun y => u.toFun y 0) y₀ :=
        (continuous_apply (0 : Fin 1)).continuousAt.comp u.continuous_toFun.continuousAt
      have hW_u : {y : N.carrier | |u.toFun y 0| < C} ∈ nhds y₀ := by
        have hlt : |u.toFun y₀ 0| < C := lt_add_one _
        exact (continuous_abs.continuousAt.comp hu_cont0).preimage_mem_nhds
          (isOpen_gt' C |>.mem_nhds hlt)
      -- Choose δ > 0 small enough that dist v (e y₀) < δ implies bump v = 1 and d2 v < 1 / (C + 1)
      let δ : ℝ := min (r / 2) (1 / Real.sqrt ((n : ℝ) * (C + 1)))
      have hδ_pos : 0 < δ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        exact lt_min (half_pos hr) (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
      have hW_ball : (e.source ∩ e ⁻¹' Metric.ball (e y₀) δ) ∈ nhds y₀ := by
        have ho : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e y₀) δ) :=
          e.isOpen_inter_preimage Metric.isOpen_ball
        exact ho.mem_nhds ⟨hy₀e, Metric.mem_ball_self hδ_pos⟩
      have hW_inter : ({y : N.carrier | |u.toFun y 0| < C} ∩
          (e.source ∩ e ⁻¹' Metric.ball (e y₀) δ)) ∈ nhds y₀ :=
        Filter.inter_mem hW_u hW_ball
      obtain ⟨y, ⟨hy_u, hy_src, hy_ball⟩, ⟨x, rfl⟩⟩ :=
        mem_closure_iff_nhds.mp hcl _ hW_inter
      have hux : u.toFun (f.toFun x) 0 = hFun x :=
        congr_fun (congr_fun (congr_arg SmoothHom.toFun hu) x) 0
      have hdist : dist (e (f.toFun x)) (e y₀) < δ := hy_ball
      have hbump1 : bump (e (f.toFun x)) = 1 :=
        bump.one_of_mem_closedBall (Metric.ball_subset_closedBall
          (lt_of_lt_of_le hdist (min_le_left _ _)))
      have hne_ef : e (f.toFun x) ≠ e y₀ := fun heq =>
        hne_y0 x (by rw [← e.left_inv hy_src, ← e.left_inv hy₀e, heq])
      have hd2_gt0 : 0 < d2 (e (f.toFun x)) := hd2_pos _ hne_ef
      have hd2_lt : d2 (e (f.toFun x)) < 1 / (C + 1) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hlt_sq : dist (e (f.toFun x)) (e y₀) < 1 / Real.sqrt ((n : ℝ) * (C + 1)) :=
          lt_of_lt_of_le hdist (min_le_right _ _)
        have hcoord : ∀ i : Fin n, (e (f.toFun x) i - e y₀ i) ^ 2 < 1 / ((n : ℝ) * (C + 1)) := by
          intro i
          have hi : |e (f.toFun x) i - e y₀ i| < 1 / Real.sqrt ((n : ℝ) * (C + 1)) := by
            have := (dist_pi_lt_iff (lt_of_le_of_lt (dist_nonneg) hlt_sq)).mp hlt_sq i
            rwa [Real.dist_eq] at this
          calc (e (f.toFun x) i - e y₀ i) ^ 2
              = |e (f.toFun x) i - e y₀ i| ^ 2 := (sq_abs _).symm
            _ < (1 / Real.sqrt ((n : ℝ) * (C + 1))) ^ 2 :=
                sq_lt_sq' (by linarith [abs_nonneg (e (f.toFun x) i - e y₀ i)]) hi
            _ = 1 / ((n : ℝ) * (C + 1)) := by
                rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have hsum : d2 (e (f.toFun x)) < ∑ _i : Fin n, (1 / ((n : ℝ) * (C + 1))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩)
            fun i _ => hcoord i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hcalc : (n : ℝ) * (1 / ((n : ℝ) * (C + 1))) = 1 / (C + 1) := by
          field_simp [ne_of_gt hn_pos]
        rwa [hcalc] at hsum
      have hval : hFun x = 1 / d2 (e (f.toFun x)) := by
        simp only [hFun, Function.comp_apply, blowFun, if_pos hy_src, hbump1]
      have hbig : C + 1 < hFun x := by
        rw [hval, lt_div_iff₀ hd2_gt0]
        have := mul_lt_mul_of_pos_left hd2_lt (by positivity : (0 : ℝ) < C + 1)
        have h1 : (C + 1) * (1 / (C + 1)) = 1 := by field_simp
        linarith
      have hle : hFun x ≤ |u.toFun (f.toFun x) 0| := by
        rw [hux]; exact le_abs_self _
      have hy_u' : |u.toFun (f.toFun x) 0| < C := hy_u
      linarith
  · -- Case 1: y₀ ∉ closure (Set.range f.toFun). Build bump g = 1 at y₀, 0 on range f.
    have hU_open : IsOpen (e.source ∩ (closure (Set.range f.toFun))ᶜ) :=
      e.open_source.inter isClosed_closure.isOpen_compl
    have hV_open : IsOpen (e.symm ⁻¹' (e.source ∩ (closure (Set.range f.toFun))ᶜ) ∩ e.target) :=
      isOpen_chart_preimage e hU_open
    have hy₀_mem : e y₀ ∈ e.symm ⁻¹' (e.source ∩ (closure (Set.range f.toFun))ᶜ) ∩ e.target := by
      refine ⟨?_, e.map_source hy₀e⟩
      simp only [Set.mem_preimage, e.left_inv hy₀e]
      exact ⟨hy₀e, hcl⟩
    obtain ⟨r', hr'_pos, hr'sub⟩ := Metric.isOpen_iff.mp hV_open (e y₀) hy₀_mem
    let r := r' / 2
    have hr : 0 < r := half_pos hr'_pos
    have hcb' : Metric.closedBall (e y₀) r ⊆ e.target :=
      ((Metric.closedBall_subset_ball (half_lt_self hr'_pos)).trans hr'sub).trans
        Set.inter_subset_right
    let bump : ContDiffBump (e y₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    obtain ⟨g, hg⟩ := extend_bump r hr hcb' bump bump.contDiff (fun v hv => by
      by_contra hnz
      exact hv (Metric.ball_subset_closedBall (bump.support_eq ▸ hnz)))
    let g0 : SmoothHom N (euclidPremanifold 1) :=
      constHom N (euclidPremanifold 1) (0 : Fin 1 → ℝ)
    have hgf : g.comp f = g0.comp f := by
      apply smoothHom_ext
      intro x
      funext i
      fin_cases i
      show g.toFun (f.toFun x) 0 = 0
      rw [hg]
      split_ifs with hfx
      · by_contra hnz
        have hball : e (f.toFun x) ∈ Metric.ball (e y₀) r := bump.support_eq ▸ hnz
        have hmem := hr'sub (Metric.ball_subset_ball (half_lt_self hr'_pos).le hball)
        have hnotcl : f.toFun x ∉ closure (Set.range f.toFun) := by
          have := hmem.1.2
          rwa [e.left_inv hfx] at this
        exact hnotcl (subset_closure ⟨x, rfl⟩)
      · rfl
    have hha : (g.comp f).comp a = (g.comp f).comp b := by
      rw [smoothHom_comp_assoc, smoothHom_comp_assoc, hcomm]
    obtain ⟨_, _, huniq⟩ := huniv (euclidPremanifold 1) (isSmoothManifold_euclid 1) (g.comp f) hha
    have hg_eq_g0 : g = g0 := (huniq g rfl).trans (huniq g0 hgf.symm).symm
    have h10 : g.toFun y₀ 0 = 0 := by
      have := congr_fun (congr_fun (congr_arg SmoothHom.toFun hg_eq_g0) y₀) 0
      exact this
    rw [hg, if_pos hy₀e, bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      at h10
    norm_num at h10

/-! ### Section 6: Inverse Function Theorem Helper, Submersion Pullbacks & Regular Epis -/

lemma exists_smooth_localDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} {S : Set E} {a : E}
    (hS : IsOpen S) (ha : a ∈ S) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ S)
    (f' : E ≃L[ℝ] E) (hf' : HasFDerivAt Φ (f' : E →L[ℝ] E) a) :
    ∃ e : OpenPartialHomeomorph E E,
      a ∈ e.source ∧ e.source ⊆ S ∧
      (∀ x ∈ e.source, e x = Φ x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target := by
  have hΦa : ContDiffAt ℝ (⊤ : ℕ∞) Φ a := hΦ.contDiffAt (hS.mem_nhds ha)
  have hstrict : HasStrictFDerivAt Φ (f' : E →L[ℝ] E) a := by
    have hs := hΦa.hasStrictFDerivAt (by simp)
    rwa [hf'.fderiv] at hs
  let e₀ : OpenPartialHomeomorph E E := hstrict.toOpenPartialHomeomorph Φ
  have ha0 : a ∈ e₀.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- Open set of points in S where fderiv ℝ Φ is a ContinuousLinearEquiv
  have hcont_fd : ContinuousOn (fderiv ℝ Φ) S :=
    hΦ.continuousOn_fderiv_of_isOpen hS (by simp)
  let U_unit : Set E := S ∩ (fderiv ℝ Φ) ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[ℝ] E) → (E →L[ℝ] E))
  have hU_open : IsOpen U_unit :=
    hcont_fd.isOpen_inter_preimage hS ContinuousLinearEquiv.isOpen
  have ha_unit : a ∈ U_unit := by
    refine ⟨ha, ?_⟩
    rw [Set.mem_preimage, hf'.fderiv]
    exact ⟨f', rfl⟩
  let S₀ : Set E := e₀.source ∩ U_unit
  have hS₀_open : IsOpen S₀ := e₀.open_source.inter hU_open
  let e : OpenPartialHomeomorph E E := e₀.restrOpen S₀ hS₀_open
  have he_src : e.source = S₀ := by
    ext x
    simp only [e, OpenPartialHomeomorph.restrOpen_source, Set.mem_inter_iff, S₀]
    tauto
  refine ⟨e, he_src ▸ ⟨ha0, ha_unit⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [he_src] at hx
    exact hx.2.1
  · intro x _
    rfl
  · intro y hy
    have hx_src : e.symm y ∈ e.source := e.map_target hy
    rw [he_src] at hx_src
    have hxS : e.symm y ∈ S := hx_src.2.1
    have hΦx : ContDiffAt ℝ (⊤ : ℕ∞) Φ (e.symm y) := hΦ.contDiffAt (hS.mem_nhds hxS)
    obtain ⟨fx', hfx'_eq⟩ := hx_src.2.2
    have hfx' : HasFDerivAt Φ (fx' : E →L[ℝ] E) (e.symm y) := by
      have hd : DifferentiableAt ℝ Φ (e.symm y) := hΦx.differentiableAt (by simp)
      rw [hfx'_eq]
      exact hd.hasFDerivAt
    have hΦxy : Φ (e.symm y) = y := e.right_inv hy
    have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (hΦx.localInverse hfx' (by simp)) y := by
      have h := hΦx.to_localInverse hfx' (by simp)
      rwa [hΦxy] at h
    have hstrict_x : HasStrictFDerivAt Φ (fx' : E →L[ℝ] E) (e.symm y) := by
      have hs := hΦx.hasStrictFDerivAt (by simp)
      rwa [hfx'.fderiv] at hs
    have hleft : ∀ᶠ z in nhds (e.symm y),
        hΦx.localInverse hfx' (by simp) (Φ z) = z :=
      hstrict_x.eventually_left_inverse
    have hcont_symm : ContinuousAt e.symm y := e.continuousAt_symm hy
    have hev : e.symm =ᶠ[nhds y] hΦx.localInverse hfx' (by simp) := by
      filter_upwards [e.open_target.mem_nhds hy, hcont_symm.eventually hleft] with w hw hlw
      have hΦw : Φ (e.symm w) = w := e.right_inv hw
      rw [hΦw] at hlw
      exact hlw.symm
    exact (hg_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Given a surjective continuous linear map `A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)`, build a
splitting `E : ((Fin r → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin m → ℝ)` such that `A (E (w, z)) = z`. -/
lemma exists_linear_splitting {m n : ℕ} (A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (hA : Function.Surjective A) :
    ∃ (r : ℕ) (E : ((Fin r → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin m → ℝ)),
      ∀ (w : Fin r → ℝ) (z : Fin n → ℝ), A (E (w, z)) = z := by
  let K : Submodule ℝ (Fin m → ℝ) := LinearMap.ker A.toLinearMap
  let r : ℕ := Module.finrank ℝ K
  let bK : Module.Basis (Fin r) ℝ K := Module.finBasis ℝ K
  let eK : (Fin r → ℝ) ≃ₗ[ℝ] K := bK.equivFun.symm
  -- Build linear right inverse R : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) of A
  let rVec : Fin n → (Fin m → ℝ) := fun j => Classical.choose (hA (Pi.single j 1))
  have hrVec : ∀ j : Fin n, A (rVec j) = Pi.single j 1 :=
    fun j => Classical.choose_spec (hA (Pi.single j 1))
  let R : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun z => ∑ j : Fin n, z j • rVec j
    map_add' := fun z₁ z₂ => by
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c z => by
      simp [Finset.smul_sum, mul_smul]
  }
  have hAR : ∀ z : Fin n → ℝ, A (R z) = z := by
    intro z
    show A (∑ j : Fin n, z j • rVec j) = z
    rw [map_sum]
    funext i
    simp [map_smul, hrVec, Pi.single_apply]
  let E_lin : (Fin r → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun p => (eK p.1 : Fin m → ℝ) + R p.2
    map_add' := fun p q => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
      abel
    map_smul' := fun c p => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul_of_tower,
        RingHom.id_apply, smul_add]
  }
  have hAE : ∀ (w : Fin r → ℝ) (z : Fin n → ℝ), A (E_lin (w, z)) = z := by
    intro w z
    show A ((eK w : Fin m → ℝ) + R z) = z
    rw [map_add, hAR]
    have hker : A (eK w : Fin m → ℝ) = 0 := (eK w).2
    rw [hker, zero_add]
  have hE_inj : Function.Injective E_lin := by
    intro p q hpq
    have hz : p.2 = q.2 := by
      have := congr_arg A hpq
      rwa [hAE p.1 p.2, hAE q.1 q.2] at this
    have hw_coe : (eK p.1 : Fin m → ℝ) = (eK q.1 : Fin m → ℝ) := by
      have : (eK p.1 : Fin m → ℝ) + R p.2 = (eK q.1 : Fin m → ℝ) + R q.2 := hpq
      rw [hz] at this
      exact add_right_cancel this
    have hw : p.1 = q.1 := eK.injective (Subtype.ext hw_coe)
    exact Prod.ext hw hz
  have hE_surj : Function.Surjective E_lin := by
    intro v
    let z := A v
    have hmem : v - R z ∈ K := by
      show A (v - R z) = 0
      rw [map_sub, hAR, sub_self]
    refine ⟨(eK.symm ⟨v - R z, hmem⟩, z), ?_⟩
    show (eK (eK.symm ⟨v - R z, hmem⟩) : Fin m → ℝ) + R z = v
    simp [sub_add_cancel]
  let E_eq : ((Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofBijective E_lin ⟨hE_inj, hE_surj⟩
  exact ⟨r, E_eq.toContinuousLinearEquiv, hAE⟩

/-- Local smooth section of a submersion around any point `x₀ ∈ M` with `s (f x₀) = x₀`. -/
lemma submersion_local_section {M N : SmoothPremanifold} (f : SmoothHom M N)
    (hf : IsSubmersion f) (x₀ : M.carrier) :
    ∃ (V₀ : Set N.carrier) (hV₀ : IsOpen V₀) (s : SmoothHom (openSubPremanifold N V₀ hV₀) M),
      ∃ hfx : f.toFun x₀ ∈ V₀,
        s.toFun ⟨f.toFun x₀, hfx⟩ = x₀ ∧ ∀ y : V₀, f.toFun (s.toFun y) = y.1 := by
  obtain ⟨m, n, eM, eN, heM, heN, hxM, hfxN, hsurj⟩ := hf x₀
  let fCoord : (Fin m → ℝ) → (Fin n → ℝ) := eN ∘ f.toFun ∘ eM.symm
  let A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ fCoord (eM x₀)
  obtain ⟨r, E, hAE⟩ := exists_linear_splitting A hsurj
  -- Define Ψ : (Fin n → ℝ) → (Fin n → ℝ) by Ψ z = fCoord (eM x₀ + E (0, z))
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun z => fCoord (eM x₀ + E (0, z))
  have hW_open : IsOpen (eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target) :=
    isOpen_chart_preimage eM (eM.open_source.inter (eN.open_source.preimage f.continuous_toFun))
  have hcd_f : ContDiffOn ℝ (⊤ : ℕ∞) fCoord
      (eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target) :=
    contDiffOn_coord_of_smoothHom f eM eN heM heN
  let injZ : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := E.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin n → ℝ))
  let S : Set (Fin n → ℝ) :=
    (fun z => eM x₀ + injZ z) ⁻¹' (eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target)
  have hS_open : IsOpen S := hW_open.preimage (continuous_const.add injZ.continuous)
  have h0S : (0 : Fin n → ℝ) ∈ S := by
    simp only [S, Set.mem_preimage, map_zero, add_zero]
    refine ⟨?_, eM.map_source hxM⟩
    simp only [Set.mem_preimage, eM.left_inv hxM]
    exact ⟨hxM, hfxN⟩
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ S :=
    hcd_f.comp (contDiff_const.add injZ.contDiff).contDiffOn (fun z hz => hz)
  have hΨ_fd : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have hdf : HasFDerivAt fCoord A (eM x₀) :=
      ((hcd_f.contDiffAt (hW_open.mem_nhds (by simpa [S] using h0S))).differentiableAt
        (by simp)).hasFDerivAt
    have haff : HasFDerivAt (fun z => eM x₀ + injZ z) injZ 0 :=
      injZ.hasFDerivAt.const_add (eM x₀)
    have hcomp : HasFDerivAt Ψ (A.comp injZ) 0 := by
      have hdf' : HasFDerivAt fCoord A (eM x₀ + injZ 0) := by simpa using hdf
      exact hdf'.comp 0 haff
    have hAid : A.comp injZ = (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
      ext z i
      exact congr_fun (hAE 0 z) i
    rwa [hAid] at hcomp
  obtain ⟨eΨ, h0_src, hsrc_S, heΨ_eq, heΨ_symm_cd⟩ :=
    exists_smooth_localDiffeo hS_open h0S hΨ_cd (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) hΨ_fd
  have hΨ0 : Ψ 0 = eN (f.toFun x₀) := by
    have h00 : ((0 : Fin r → ℝ), (0 : Fin n → ℝ)) = 0 := rfl
    change eN (f.toFun (eM.symm (eM x₀ + E (0, 0)))) = eN (f.toFun x₀)
    rw [h00, map_zero, add_zero, eM.left_inv hxM]
  have hfx_tgt : eN (f.toFun x₀) ∈ eΨ.target := by
    rw [← hΨ0, ← heΨ_eq 0 h0_src]
    exact eΨ.map_source h0_src
  let V₀ : Set N.carrier := eN.source ∩ eN ⁻¹' eΨ.target
  have hV₀ : IsOpen V₀ := eN.isOpen_inter_preimage eΨ.open_target
  have hfxV₀ : f.toFun x₀ ∈ V₀ := ⟨hfxN, hfx_tgt⟩
  let sFun : V₀ → M.carrier := fun y => eM.symm (eM x₀ + injZ (eΨ.symm (eN y.1)))
  have hs_mem_src : ∀ y : V₀, eM x₀ + injZ (eΨ.symm (eN y.1)) ∈
      eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target :=
    fun y => hsrc_S (eΨ.map_target y.2.2)
  have hs_sec : ∀ y : V₀, f.toFun (sFun y) = y.1 := by
    intro y
    have hm := hs_mem_src y
    have h1 : Ψ (eΨ.symm (eN y.1)) = eN y.1 := by
      rw [← heΨ_eq _ (eΨ.map_target y.2.2), eΨ.right_inv y.2.2]
    have h2 : eN (f.toFun (sFun y)) = eN y.1 := h1
    exact eN.injOn hm.1.2 y.2.1 h2
  have hs_cont : Continuous sFun := by
    rw [continuous_iff_continuousAt]
    intro y
    have h1 : ContinuousAt (fun z : V₀ => eN z.1) y :=
      ContinuousAt.comp (f := Subtype.val) (g := eN) (eN.continuousAt y.2.1)
        continuous_subtype_val.continuousAt
    have h2 : ContinuousAt (fun z : V₀ => eΨ.symm (eN z.1)) y :=
      ContinuousAt.comp (f := fun z : V₀ => eN z.1) (g := eΨ.symm)
        (eΨ.continuousAt_symm y.2.2) h1
    have h3 : ContinuousAt (fun z : V₀ => eM x₀ + injZ (eΨ.symm (eN z.1))) y :=
      continuousAt_const.add
        (ContinuousAt.comp (f := fun z : V₀ => eΨ.symm (eN z.1)) (g := injZ)
          injZ.continuous.continuousAt h2)
    exact ContinuousAt.comp (f := fun z : V₀ => eM x₀ + injZ (eΨ.symm (eN z.1))) (g := eM.symm)
      (eM.continuousAt_symm (hs_mem_src y).2) h3
  let sHom : SmoothHom (openSubPremanifold N V₀ hV₀) M := {
    toFun := sFun
    continuous_toFun := hs_cont
    smooth_comp := by
      intro U g hU hg
      dsimp only [openSubPremanifold]
      have hWo : IsOpen (Subtype.val '' (sFun ⁻¹' U)) :=
        hV₀.isOpenMap_subtype_val _ (hU.preimage hs_cont)
      have hWsub : Subtype.val '' (sFun ⁻¹' U) ⊆ eN.source := by
        rintro z ⟨⟨z, hzV₀⟩, _, rfl⟩; exact hzV₀.1
      rw [heN _ hWo hWsub]
      -- In chart eN, the function equals (g ∘ eM.symm) ∘ (fun v => eM x₀ + injZ (eΨ.symm v))!
      intro v hv
      rcases hv.1 with ⟨⟨z, hzV₀⟩, hzsU, hzv⟩
      have hv_tgt : v ∈ eΨ.target := by
        have hveq : v = eN z := by rw [show z = eN.symm v from hzv, eN.right_inv hv.2]
        rw [hveq]; exact hzV₀.2
      have hsm_M : M.SmoothFun (U ∩ eM.source) g :=
        M.smoothFun_mono hU (hU.inter eM.open_source) Set.inter_subset_left hg
      have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ eM.symm)
          (eM.symm ⁻¹' (U ∩ eM.source) ∩ eM.target) :=
        (heM _ (hU.inter eM.open_source) Set.inter_subset_right g).mp hsm_M
      have hw_mem : eM x₀ + injZ (eΨ.symm v) ∈ eM.symm ⁻¹' (U ∩ eM.source) ∩ eM.target := by
        have hveq : v = eN z := by rw [show z = eN.symm v from hzv, eN.right_inv hv.2]
        rw [hveq]
        have hm := hs_mem_src ⟨z, hzV₀⟩
        exact ⟨⟨hzsU, hm.1.1⟩, hm.2⟩
      have hopen_U : IsOpen (eM.symm ⁻¹' (U ∩ eM.source) ∩ eM.target) :=
        isOpen_chart_preimage eM (hU.inter eM.open_source)
      have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) (g ∘ eM.symm) (eM x₀ + injZ (eΨ.symm v)) :=
        hg_cd.contDiffAt (hopen_U.mem_nhds hw_mem)
      have hinner_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => eM x₀ + injZ (eΨ.symm w)) v :=
        contDiffAt_const.add (injZ.contDiff.contDiffAt.comp v
          (heΨ_symm_cd.contDiffAt (eΨ.open_target.mem_nhds hv_tgt)))
      have hcomp_at : ContDiffAt ℝ (⊤ : ℕ∞)
          ((g ∘ eM.symm) ∘ (fun w => eM x₀ + injZ (eΨ.symm w))) v :=
        hg_at.comp v hinner_at
      have hopen_dom : IsOpen (eN.symm ⁻¹' (Subtype.val '' (sFun ⁻¹' U)) ∩ eN.target) :=
        isOpen_chart_preimage eN hWo
      refine (hcomp_at.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen_dom.mem_nhds hv] with w hw
      rcases hw.1 with ⟨⟨y, hyV₀⟩, _, hyw⟩
      have hwV₀ : eN.symm w ∈ V₀ := hyw ▸ hyV₀
      simp only [Function.comp_apply, dif_pos hwV₀, sFun, eN.right_inv hw.2]
  }
  have hs_x0 : sHom.toFun ⟨f.toFun x₀, hfxV₀⟩ = x₀ := by
    have h0_eq : eΨ.symm (eN (f.toFun x₀)) = 0 := by
      rw [← hΨ0, ← heΨ_eq 0 h0_src, eΨ.left_inv h0_src]
    change eM.symm (eM x₀ + injZ (eΨ.symm (eN (f.toFun x₀)))) = x₀
    rw [h0_eq, map_zero, add_zero, eM.left_inv hxM]
  exact ⟨V₀, hV₀, sHom, hfxV₀, hs_x0, hs_sec⟩

/-- Smooth pullback premanifold `B ×_N M` of a submersion `f : M → N` along `g : B → N`. -/
noncomputable def submersionPullback {B M N : SmoothPremanifold}
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) : SmoothPremanifold where
  carrier := { q : B.carrier × M.carrier // g.toFun q.1 = f.toFun q.2 }
  top := inferInstance
  SmoothFun W h :=
    ∀ q ∈ W,
      ∃ (k m : ℕ)
        (eB : OpenPartialHomeomorph B.carrier (Fin k → ℝ))
        (eM : OpenPartialHomeomorph M.carrier (Fin m → ℝ))
        (V : Set ((Fin k → ℝ) × (Fin m → ℝ)))
        (H : (Fin k → ℝ) × (Fin m → ℝ) → ℝ),
        IsChart B eB ∧ IsChart M eM ∧
        q.1.1 ∈ eB.source ∧ q.1.2 ∈ eM.source ∧
        IsOpen V ∧ (eB q.1.1, eM q.1.2) ∈ V ∧
        ContDiffOn ℝ (⊤ : ℕ∞) H V ∧
        ∀ q' ∈ W, q'.1.1 ∈ eB.source → q'.1.2 ∈ eM.source →
          (eB q'.1.1, eM q'.1.2) ∈ V → h q' = H (eB q'.1.1, eM q'.1.2)
  smoothFun_congr {W h₁ h₂} _ hh hh₁ q hq := by
    obtain ⟨k, m, eB, eM, V, H, heB, heM, hqB, hqM, hV, hqV, hH, heq⟩ := hh₁ q hq
    exact ⟨k, m, eB, eM, V, H, heB, heM, hqB, hqM, hV, hqV, hH,
      fun q' hq' hB hM hV' => (hh q' hq').symm.trans (heq q' hq' hB hM hV')⟩
  smoothFun_mono {W₁ W₂ h} _ _ hW hh₁ q hq := by
    obtain ⟨k, m, eB, eM, V, H, heB, heM, hqB, hqM, hV, hqV, hH, heq⟩ := hh₁ q (hW hq)
    exact ⟨k, m, eB, eM, V, H, heB, heM, hqB, hqM, hV, hqV, hH,
      fun q' hq' hB hM hV' => heq q' (hW hq') hB hM hV'⟩
  smoothFun_of_local {W h} _ hloc q hq := by
    obtain ⟨U, hU, hqU, _, hhU⟩ := hloc q hq
    obtain ⟨k, m, eB, eM, V, H, heB, heM, hqB, hqM, hV, hqV, hH, heq⟩ := hhU q hqU
    -- Shrink V so that (eB q'.1, eM q'.2) ∈ V' implies q' ∈ U!
    rw [isOpen_induced_iff] at hU
    obtain ⟨U_amb, hU_amb, rfl⟩ := hU
    -- U_amb is open in B × M containing q.1
    rw [isOpen_prod_iff] at hU_amb
    obtain ⟨UB, UM, hUB, hUM, hqUB, hqUM, hprod_sub⟩ := hU_amb q.1.1 q.1.2 hqU
    let VB := eB.symm ⁻¹' (UB ∩ eB.source) ∩ eB.target
    let VM := eM.symm ⁻¹' (UM ∩ eM.source) ∩ eM.target
    have hVB : IsOpen VB := isOpen_chart_preimage eB (hUB.inter eB.open_source)
    have hVM : IsOpen VM := isOpen_chart_preimage eM (hUM.inter eM.open_source)
    let V' := V ∩ (VB ×ˢ VM)
    have hV' : IsOpen V' := hV.inter (hVB.prod hVM)
    have hqV' : (eB q.1.1, eM q.1.2) ∈ V' := by
      refine ⟨hqV, ⟨?_, eB.map_source hqB⟩, ⟨?_, eM.map_source hqM⟩⟩
      · simp only [Set.mem_preimage, eB.left_inv hqB]; exact ⟨hqUB, hqB⟩
      · simp only [Set.mem_preimage, eM.left_inv hqM]; exact ⟨hqUM, hqM⟩
    refine ⟨k, m, eB, eM, V', H, heB, heM, hqB, hqM, hV', hqV', hH.mono Set.inter_subset_left, ?_⟩
    intro q' _ hB hM hq'V'
    have hq'B : q'.1.1 ∈ UB := by
      have := hq'V'.2.1.1.1
      rwa [eB.left_inv hB] at this
    have hq'M : q'.1.2 ∈ UM := by
      have := hq'V'.2.2.1.1
      rwa [eM.left_inv hM] at this
    have hq'U : q' ∈ Subtype.val ⁻¹' U_amb := hprod_sub ⟨hq'B, hq'M⟩
    exact heq q' hq'U hB hM hq'V'.1
  localChart q₀ := by
    -- Pick charts eB around q₀.1.1, eM around q₀.1.2, eN around f q₀.1.2 = g q₀.1.1
    obtain ⟨k, eB, hqB, heB⟩ := B.localChart q₀.1.1
    obtain ⟨m, n, eM, eN, heM, heN, hqM, hfqN, hsurj⟩ := hf q₀.1.2
    have hgqN : g.toFun q₀.1.1 ∈ eN.source := q₀.2.symm ▸ hfqN
    let fCoord : (Fin m → ℝ) → (Fin n → ℝ) := eN ∘ f.toFun ∘ eM.symm
    let gCoord : (Fin k → ℝ) → (Fin n → ℝ) := eN ∘ g.toFun ∘ eB.symm
    let A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ fCoord (eM q₀.1.2)
    obtain ⟨r, E, hAE⟩ := exists_linear_splitting A hsurj
    -- Build Φ on E_tot := (Fin k → ℝ) × ((Fin r → ℝ) × (Fin n → ℝ))
    let E_tot := (Fin k → ℝ) × ((Fin r → ℝ) × (Fin n → ℝ))
    let Φ : E_tot → E_tot :=
      fun p => (p.1, (p.2.1, fCoord (eM q₀.1.2 + E p.2) - gCoord p.1))
    let WB := eB.symm ⁻¹' (eB.source ∩ g.toFun ⁻¹' eN.source) ∩ eB.target
    let WM := eM.symm ⁻¹' (eM.source ∩ f.toFun ⁻¹' eN.source) ∩ eM.target
    have hWB : IsOpen WB :=
      isOpen_chart_preimage eB (eB.open_source.inter (eN.open_source.preimage g.continuous_toFun))
    have hWM : IsOpen WM :=
      isOpen_chart_preimage eM (eM.open_source.inter (eN.open_source.preimage f.continuous_toFun))
    have hcd_g : ContDiffOn ℝ (⊤ : ℕ∞) gCoord WB :=
      contDiffOn_coord_of_smoothHom g eB eN heB heN
    have hcd_f : ContDiffOn ℝ (⊤ : ℕ∞) fCoord WM :=
      contDiffOn_coord_of_smoothHom f eM eN heM heN
    let S : Set E_tot := {p : E_tot | p.1 ∈ WB ∧ eM q₀.1.2 + E p.2 ∈ WM}
    have hS_open : IsOpen S :=
      (hWB.preimage continuous_fst).inter
        (hWM.preimage (continuous_const.add (E.continuous.comp continuous_snd)))
    let p₀ : E_tot := (eB q₀.1.1, (0, 0))
    have hp₀B : eB q₀.1.1 ∈ WB := by
      refine ⟨?_, eB.map_source hqB⟩
      simp only [Set.mem_preimage, eB.left_inv hqB]; exact ⟨hqB, hgqN⟩
    have hp₀M : eM q₀.1.2 ∈ WM := by
      refine ⟨?_, eM.map_source hqM⟩
      simp only [Set.mem_preimage, eM.left_inv hqM]; exact ⟨hqM, hfqN⟩
    have hp₀S : p₀ ∈ S := by
      refine ⟨hp₀B, ?_⟩
      have h00 : ((0 : Fin r → ℝ), (0 : Fin n → ℝ)) = 0 := rfl
      change eM q₀.1.2 + E (0, 0) ∈ WM
      rw [h00, map_zero, add_zero]
      exact hp₀M
    have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ S := by
      have hf_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E_tot => fCoord (eM q₀.1.2 + E p.2)) S :=
        hcd_f.comp (contDiff_const.add (E.contDiff.comp contDiff_snd)).contDiffOn (fun p hp => hp.2)
      have hg_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E_tot => gCoord p.1) S :=
        hcd_g.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
      exact contDiffOn_fst.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (hf_comp.sub hg_comp))
    -- Explicit linear equivalence for DΦ(p₀)
    let Dg : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ gCoord (eB q₀.1.1)
    let DΦ_eq : E_tot ≃L[ℝ] E_tot := {
      toLinearEquiv := {
        toFun := fun p => (p.1, (p.2.1, p.2.2 - Dg p.1))
        invFun := fun p => (p.1, (p.2.1, p.2.2 + Dg p.1))
        map_add' := fun a b => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change a.2.2 + b.2.2 - Dg (a.1 + b.1) = (a.2.2 - Dg a.1) + (b.2.2 - Dg b.1)
              rw [map_add]; abel
        map_smul' := fun c a => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change c • a.2.2 - Dg (c • a.1) = c • (a.2.2 - Dg a.1)
              rw [map_smul, smul_sub]
        left_inv := fun p => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change p.2.2 - Dg p.1 + Dg p.1 = p.2.2; exact sub_add_cancel _ _
        right_inv := fun p => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change p.2.2 + Dg p.1 - Dg p.1 = p.2.2; exact add_sub_cancel_right _ _
      }
      continuous_toFun := continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).sub (Dg.continuous.comp continuous_fst)))
      continuous_invFun := continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add (Dg.continuous.comp continuous_fst)))
    }
    have hΦ_fd : HasFDerivAt Φ (DΦ_eq : E_tot →L[ℝ] E_tot) p₀ := by
      have hdf : HasFDerivAt fCoord A (eM q₀.1.2) :=
        ((hcd_f.contDiffAt (hWM.mem_nhds hp₀M)).differentiableAt (by simp)).hasFDerivAt
      have hdg : HasFDerivAt gCoord Dg (eB q₀.1.1) :=
        ((hcd_g.contDiffAt (hWB.mem_nhds hp₀B)).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun p : E_tot => p.1)
          (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))) p₀ :=
        ContinuousLinearMap.hasFDerivAt
          (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))
      have h2 : HasFDerivAt (fun p : E_tot => p.2.1)
          ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))) p₀ :=
        ContinuousLinearMap.hasFDerivAt
          ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))))
      have h3f : HasFDerivAt (fun p : E_tot => fCoord (eM q₀.1.2 + E p.2))
          (A.comp (E.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))))) p₀ := by
        have ha : HasFDerivAt (fun p : E_tot => eM q₀.1.2 + E p.2)
            (E.toContinuousLinearMap.comp
              (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))) p₀ :=
          (ContinuousLinearMap.hasFDerivAt
            (E.toContinuousLinearMap.comp
              (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))))).const_add
            (eM q₀.1.2)
        have h00 : ((0 : Fin r → ℝ), (0 : Fin n → ℝ)) = 0 := rfl
        have hdf' : HasFDerivAt fCoord A (eM q₀.1.2 + E p₀.2) := by
          change HasFDerivAt fCoord A (eM q₀.1.2 + E (0, 0))
          rw [h00, map_zero, add_zero]
          exact hdf
        exact hdf'.comp p₀ ha
      have h3g : HasFDerivAt (fun p : E_tot => gCoord p.1)
          (Dg.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))) p₀ :=
        hdg.comp p₀ h1
      have hprod := h1.prodMk (h2.prodMk (h3f.sub h3g))
      have hD_eq :
          (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))).prod
            (((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))).prod
              ((A.comp (E.toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ))))) -
                (Dg.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin r → ℝ) × (Fin n → ℝ)))))) =
            DΦ_eq.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · change A (E p.2) - Dg p.1 = p.2.2 - Dg p.1
            rw [hAE p.2.1 p.2.2]
      exact hD_eq ▸ hprod
    obtain ⟨eΦ, hp₀_src, hsrc_S, heΦ_eq, heΦ_symm_cd⟩ :=
      exists_smooth_localDiffeo hS_open hp₀S hΦ_cd DΦ_eq hΦ_fd
    have hΦp₀ : Φ p₀ = p₀ := by
      have h00 : ((0 : Fin r → ℝ), (0 : Fin n → ℝ)) = 0 := rfl
      have h1 : fCoord (eM q₀.1.2 + E (0, 0)) = gCoord (eB q₀.1.1) := by
        rw [h00, map_zero, add_zero]
        simp only [fCoord, gCoord, Function.comp_apply, eM.left_inv hqM, eB.left_inv hqB, q₀.2]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · change fCoord (eM q₀.1.2 + E (0, 0)) - gCoord (eB q₀.1.1) = 0
          rw [h1, sub_self]
    have hp₀_tgt : p₀ ∈ eΦ.target := by
      rw [← hΦp₀, ← heΦ_eq p₀ hp₀_src]
      exact eΦ.map_source hp₀_src
    -- Extract product open box U₁ ×ˢ U₂ ⊆ eΦ.target around p₀ = (eB q₀.1.1, (0, 0))
    have hbox : ∃ (U_uw : Set ((Fin k → ℝ) × (Fin r → ℝ))) (U_z : Set (Fin n → ℝ)),
        IsOpen U_uw ∧ IsOpen U_z ∧ (eB q₀.1.1, (0 : Fin r → ℝ)) ∈ U_uw ∧ (0 : Fin n → ℝ) ∈ U_z ∧
        ∀ (u : Fin k → ℝ) (w : Fin r → ℝ) (z : Fin n → ℝ),
          (u, w) ∈ U_uw → z ∈ U_z → (u, (w, z)) ∈ eΦ.target := by
      obtain ⟨U₁, U₂₃, hU₁, hU₂₃, h1, h23, hsub1⟩ := isOpen_prod_iff.mp eΦ.open_target _ _ hp₀_tgt
      obtain ⟨U₂, U₃, hU₂, hU₃, h2, h3, hsub2⟩ := isOpen_prod_iff.mp hU₂₃ _ _ h23
      exact ⟨U₁ ×ˢ U₂, U₃, hU₁.prod hU₂, hU₃, ⟨h1, h2⟩, h3,
        fun u w z huw hz => hsub1 ⟨huw.1, hsub2 ⟨huw.2, hz⟩⟩⟩
    obtain ⟨U_uw, U_z, hU_uw, hU_z, hp₀_uw, h0_z, hbox_sub⟩ := hbox
    -- Identify (Fin k → ℝ) × (Fin r → ℝ) with Fin (k + r) → ℝ via a ContinuousLinearEquiv!
    let prodEquiv_lin : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] (Fin (k + r) → ℝ) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin r) ℝ ℝ).symm.trans
        (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin k ⊕ Fin r => ℝ) finSumFinEquiv)
    let prodEquiv : ((Fin k → ℝ) × (Fin r → ℝ)) ≃L[ℝ] (Fin (k + r) → ℝ) :=
      prodEquiv_lin.toContinuousLinearEquiv
    -- Define the OpenPartialHomeomorph chart on Q!
    let QType := { q : B.carrier × M.carrier // g.toFun q.1 = f.toFun q.2 }
    let toCoord : QType → ((Fin k → ℝ) × (Fin r → ℝ)) :=
      fun q => (eB q.1.1, (E.symm (eM q.1.2 - eM q₀.1.2)).1)
    let qSrc : Set QType :=
      { q : QType | q.1.1 ∈ eB.source ∧ q.1.2 ∈ eM.source ∧
        (eB q.1.1, E.symm (eM q.1.2 - eM q₀.1.2)) ∈ eΦ.source ∧
        toCoord q ∈ U_uw }
    have hqSrc_open : IsOpen qSrc := by
      have hB_open : IsOpen {q : QType | q.1.1 ∈ eB.source} :=
        eB.open_source.preimage (continuous_fst.comp continuous_subtype_val)
      have hM_open : IsOpen {q : QType | q.1.2 ∈ eM.source} :=
        eM.open_source.preimage (continuous_snd.comp continuous_subtype_val)
      have hBM : IsOpen ({q : QType | q.1.1 ∈ eB.source} ∩ {q : QType | q.1.2 ∈ eM.source}) :=
        hB_open.inter hM_open
      -- Use continuousOn on hBM
      have hcont_tot : ContinuousOn
          (fun q : QType => (eB q.1.1, E.symm (eM q.1.2 - eM q₀.1.2)))
          ({q : QType | q.1.1 ∈ eB.source} ∩ {q : QType | q.1.2 ∈ eM.source}) := by
        refine ContinuousOn.prodMk ?_ ?_
        · exact eB.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
            (fun q hq => hq.1)
        · exact E.symm.continuous.comp_continuousOn
            ((eM.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
              (fun q hq => hq.2)).sub continuousOn_const)
      have h1 := hcont_tot.isOpen_inter_preimage hBM eΦ.open_source
      have hcont_uw : ContinuousOn toCoord
          ({q : QType | q.1.1 ∈ eB.source} ∩ {q : QType | q.1.2 ∈ eM.source}) :=
        ContinuousOn.prodMk
          (eB.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
            (fun q hq => hq.1))
          (continuous_fst.comp_continuousOn
            (E.symm.continuous.comp_continuousOn
              ((eM.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
                (fun q hq => hq.2)).sub continuousOn_const)))
      have h2 := hcont_uw.isOpen_inter_preimage hBM hU_uw
      have heq : qSrc =
          (({q : QType | q.1.1 ∈ eB.source} ∩ {q : QType | q.1.2 ∈ eM.source}) ∩
            (fun q : QType => (eB q.1.1, E.symm (eM q.1.2 - eM q₀.1.2))) ⁻¹' eΦ.source) ∩
          (({q : QType | q.1.1 ∈ eB.source} ∩ {q : QType | q.1.2 ∈ eM.source}) ∩
            toCoord ⁻¹' U_uw) := by
        ext q; simp only [qSrc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
      rw [heq]
      exact h1.inter h2
    -- Inverse map from U_uw to QType
    let invPair : ((Fin k → ℝ) × (Fin r → ℝ)) → (B.carrier × M.carrier) :=
      fun uw => (eB.symm uw.1, eM.symm (eM q₀.1.2 + E (eΦ.symm (uw.1, (uw.2, 0))).2))
    have hinv_valid : ∀ uw ∈ U_uw,
        g.toFun (invPair uw).1 = f.toFun (invPair uw).2 ∧
        (invPair uw).1 ∈ eB.source ∧ (invPair uw).2 ∈ eM.source ∧
        eΦ.symm (uw.1, (uw.2, 0)) ∈ eΦ.source ∧
        (eΦ.symm (uw.1, (uw.2, 0))).1 = uw.1 ∧
        (eΦ.symm (uw.1, (uw.2, 0))).2.1 = uw.2 := by
      intro uw huw
      have htgt : (uw.1, (uw.2, (0 : Fin n → ℝ))) ∈ eΦ.target := hbox_sub uw.1 uw.2 0 huw h0_z
      have hsrc : eΦ.symm (uw.1, (uw.2, 0)) ∈ eΦ.source := eΦ.map_target htgt
      have hS : eΦ.symm (uw.1, (uw.2, 0)) ∈ S := hsrc_S hsrc
      have hΦeq : Φ (eΦ.symm (uw.1, (uw.2, 0))) = (uw.1, (uw.2, 0)) := by
        rw [← heΦ_eq _ hsrc, eΦ.right_inv htgt]
      have h1 : (eΦ.symm (uw.1, (uw.2, 0))).1 = uw.1 := congr_arg Prod.fst hΦeq
      have h2 : (eΦ.symm (uw.1, (uw.2, 0))).2.1 = uw.2 :=
        congr_arg (fun p => p.2.1) hΦeq
      have h3 : fCoord (eM q₀.1.2 + E (eΦ.symm (uw.1, (uw.2, 0))).2) -
          gCoord (eΦ.symm (uw.1, (uw.2, 0))).1 = 0 :=
        congr_arg (fun p => p.2.2) hΦeq
      rw [h1] at h3
      have hfg_coord : gCoord uw.1 = fCoord (eM q₀.1.2 + E (eΦ.symm (uw.1, (uw.2, 0))).2) :=
        (sub_eq_zero.mp h3).symm
      have huw1_WB : uw.1 ∈ WB := h1 ▸ hS.1
      have hM_WM : eM q₀.1.2 + E (eΦ.symm (uw.1, (uw.2, 0))).2 ∈ WM := hS.2
      have hfg : g.toFun (invPair uw).1 = f.toFun (invPair uw).2 := by
        have hB_N : g.toFun (eB.symm uw.1) ∈ eN.source := huw1_WB.1.2
        have hM_N : f.toFun (eM.symm (eM q₀.1.2 + E (eΦ.symm (uw.1, (uw.2, 0))).2)) ∈ eN.source :=
          hM_WM.1.2
        rw [← eN.left_inv hB_N, ← eN.left_inv hM_N]
        exact congr_arg eN.symm hfg_coord
      exact ⟨hfg, eB.map_target huw1_WB.2, eM.map_target hM_WM.2, hsrc, h1, h2⟩
    let invQ : (Fin (k + r) → ℝ) → QType := fun v =>
      if hv : prodEquiv.symm v ∈ U_uw then
        ⟨invPair (prodEquiv.symm v), (hinv_valid _ hv).1⟩
      else q₀
    let qTgt : Set (Fin (k + r) → ℝ) := prodEquiv.symm ⁻¹' U_uw
    have hqTgt_open : IsOpen qTgt := hU_uw.preimage prodEquiv.symm.continuous
    let eQ : OpenPartialHomeomorph QType (Fin (k + r) → ℝ) := {
      toFun := fun q => prodEquiv (toCoord q)
      invFun := invQ
      source := qSrc
      target := qTgt
      map_source' := fun q hq => by
        change prodEquiv.symm (prodEquiv (toCoord q)) ∈ U_uw
        rw [prodEquiv.symm_apply_apply]; exact hq.2.2.2
      map_target' := fun v hv => by
        have hv' : prodEquiv.symm v ∈ U_uw := hv
        have hval := hinv_valid _ hv'
        simp only [invQ, dif_pos hv', qSrc, Set.mem_ofPred_eq]
        have hEqB : eB (invPair (prodEquiv.symm v)).1 = (prodEquiv.symm v).1 :=
          eB.right_inv (hval.2.2.2.2.1 ▸ (hsrc_S hval.2.2.2.1).1).2
        have hEqM : eM (invPair (prodEquiv.symm v)).2 =
            eM q₀.1.2 + E (eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0))).2 :=
          eM.right_inv (hsrc_S hval.2.2.2.1).2.2
        have hEsym : E.symm (eM (invPair (prodEquiv.symm v)).2 - eM q₀.1.2) =
            (eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0))).2 := by
          rw [hEqM, add_sub_cancel_left, E.symm_apply_apply]
        refine ⟨hval.2.1, hval.2.2.1, ?_, ?_⟩
        · have hp_eq : (eB (invPair (prodEquiv.symm v)).1,
              E.symm (eM (invPair (prodEquiv.symm v)).2 - eM q₀.1.2)) =
              eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0)) := by
            apply Prod.ext
            · exact hEqB.trans hval.2.2.2.2.1.symm
            · exact hEsym
          change (eB (invPair (prodEquiv.symm v)).1,
              E.symm (eM (invPair (prodEquiv.symm v)).2 - eM q₀.1.2)) ∈ eΦ.source
          rw [hp_eq]
          exact hval.2.2.2.1
        · change (eB (invPair (prodEquiv.symm v)).1,
            (E.symm (eM (invPair (prodEquiv.symm v)).2 - eM q₀.1.2)).1) ∈ U_uw
          rw [hEqB, hEsym, hval.2.2.2.2.2]
          exact hv'
      left_inv' := fun q hq => by
        have huw : prodEquiv.symm (prodEquiv (toCoord q)) ∈ U_uw := by
          rw [prodEquiv.symm_apply_apply]; exact hq.2.2.2
        simp only [invQ, dif_pos huw]
        apply Subtype.ext
        change invPair (prodEquiv.symm (prodEquiv (toCoord q))) = q.1
        rw [prodEquiv.symm_apply_apply]
        let p : E_tot := (eB q.1.1, E.symm (eM q.1.2 - eM q₀.1.2))
        have hp_src : p ∈ eΦ.source := hq.2.2.1
        have hΦp : Φ p = ((toCoord q).1, ((toCoord q).2, 0)) := by
          ext i
          · rfl
          · rfl
          · simp only [Φ, p, fCoord, gCoord, Function.comp_apply,
              E.apply_symm_apply, add_sub_cancel, eM.left_inv hq.2.1,
              eB.left_inv hq.1, q.2, sub_self]
        have hsym_p : eΦ.symm ((toCoord q).1, ((toCoord q).2, 0)) = p := by
          rw [← hΦp, ← heΦ_eq p hp_src, eΦ.left_inv hp_src]
        apply Prod.ext
        · show eB.symm (eB q.1.1) = q.1.1
          exact eB.left_inv hq.1
        · show eM.symm (eM q₀.1.2 + E (eΦ.symm ((toCoord q).1, ((toCoord q).2, 0))).2) = q.1.2
          rw [hsym_p]
          simp only [p, E.apply_symm_apply, add_sub_cancel, eM.left_inv hq.2.1]
      right_inv' := fun v hv => by
        have hv' : prodEquiv.symm v ∈ U_uw := hv
        have hval := hinv_valid _ hv'
        simp only [invQ, dif_pos hv']
        have hEqB : eB (invPair (prodEquiv.symm v)).1 = (prodEquiv.symm v).1 :=
          eB.right_inv (hval.2.2.2.2.1 ▸ (hsrc_S hval.2.2.2.1).1).2
        have hEqM : eM (invPair (prodEquiv.symm v)).2 =
            eM q₀.1.2 + E (eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0))).2 :=
          eM.right_inv (hsrc_S hval.2.2.2.1).2.2
        have htc : toCoord ⟨invPair (prodEquiv.symm v), hval.1⟩ = prodEquiv.symm v := by
          apply Prod.ext
          · exact hEqB
          · change (E.symm (eM (invPair (prodEquiv.symm v)).2 - eM q₀.1.2)).1 =
              (prodEquiv.symm v).2
            rw [hEqM, add_sub_cancel_left, E.symm_apply_apply]
            exact hval.2.2.2.2.2
        rw [htc, prodEquiv.apply_symm_apply]
      open_source := hqSrc_open
      open_target := hqTgt_open
      continuousOn_toFun := by
        refine prodEquiv.continuous.comp_continuousOn ?_
        exact ContinuousOn.prodMk
          (eB.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
            (fun q hq => hq.1))
          (continuous_fst.comp_continuousOn
            (E.symm.continuous.comp_continuousOn
              ((eM.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
                (fun q hq => hq.2.1)).sub continuousOn_const)))
      continuousOn_invFun := by
        have hcont_pair : ContinuousOn (fun v => invPair (prodEquiv.symm v)) qTgt := by
          refine ContinuousOn.prodMk ?_ ?_
          · exact eB.continuousOn_symm.comp
              (continuous_fst.comp prodEquiv.symm.continuous).continuousOn
              (fun v hv => ((hinv_valid _ hv).2.2.2.2.1 ▸ (hsrc_S (hinv_valid _ hv).2.2.2.1).1).2)
          · refine eM.continuousOn_symm.comp ?_
              (fun v hv => (hsrc_S (hinv_valid _ hv).2.2.2.1).2.2)
            refine continuousOn_const.add (E.continuous.comp_continuousOn ?_)
            refine continuous_snd.comp_continuousOn (eΦ.continuousOn_symm.comp ?_ ?_)
            · exact (continuous_fst.comp prodEquiv.symm.continuous).continuousOn.prodMk
                ((continuous_snd.comp prodEquiv.symm.continuous).continuousOn.prodMk
                  continuousOn_const)
            · intro v hv
              exact hbox_sub _ _ 0 hv h0_z
        rw [continuousOn_iff_continuous_domRestrict] at hcont_pair ⊢
        have hcont_sub : Continuous (fun v : qTgt => (⟨invPair (prodEquiv.symm v.1),
            (hinv_valid _ v.2).1⟩ : QType)) :=
          Continuous.subtype_mk hcont_pair (fun v => (hinv_valid _ v.2).1)
        refine hcont_sub.congr fun v => ?_
        have hv' : prodEquiv.symm v.1 ∈ U_uw := v.2
        change (⟨invPair (prodEquiv.symm v.1), (hinv_valid _ v.2).1⟩ : QType) = invQ v.1
        simp only [invQ, dif_pos hv']
    }
    have hq₀_src : q₀ ∈ eQ.source := by
      have h00 : E.symm (eM q₀.1.2 - eM q₀.1.2) = (0, 0) := by
        rw [sub_self, map_zero]; rfl
      refine ⟨hqB, hqM, ?_, ?_⟩
      · rw [h00]; exact hp₀_src
      · change (eB q₀.1.1, (E.symm (eM q₀.1.2 - eM q₀.1.2)).1) ∈ U_uw
        rw [h00]; exact hp₀_uw
    refine ⟨k + r, eQ, hq₀_src, ?_⟩
    intro W hW hWsrc h
    constructor
    · -- Forward: SmoothFun W h → ContDiffOn (h ∘ eQ.symm) (eQ.symm ⁻¹' W ∩ eQ.target)
      intro hh v hv
      have hqW : eQ.symm v ∈ W := hv.1
      obtain ⟨k', m', eB', eM', V', H, heB', heM', hqB', hqM', hV', hqV', hH, heq⟩ := hh _ hqW
      have hv_tgt : v ∈ qTgt := hv.2
      have hval := hinv_valid _ hv_tgt
      let trB : (Fin k → ℝ) → (Fin k' → ℝ) := fun u => eB' (eB.symm u)
      let trM : (Fin m → ℝ) → (Fin m' → ℝ) := fun u => eM' (eM.symm u)
      have hsym_v : eQ.symm v = ⟨invPair (prodEquiv.symm v), hval.1⟩ := by
        have hv' : prodEquiv.symm v ∈ U_uw := hv_tgt
        change invQ v = _; simp only [invQ, dif_pos hv']
      have hmap_BM : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun w : Fin (k + r) → ℝ =>
            (trB (prodEquiv.symm w).1,
             trM (eM q₀.1.2 +
               E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2))) v := by
        have htrB : ContDiffAt ℝ (⊤ : ℕ∞) trB (eB (eQ.symm v).1.1) :=
          contDiffAt_transition eB eB' heB heB' (hWsrc hqW).1 hqB'
        have htrM : ContDiffAt ℝ (⊤ : ℕ∞) trM (eM (eQ.symm v).1.2) :=
          contDiffAt_transition eM eM' heM heM' (hWsrc hqW).2.1 hqM'
        have hB_eq : (prodEquiv.symm v).1 = eB (eQ.symm v).1.1 := by
          rw [hsym_v]
          exact (eB.right_inv (hval.2.2.2.2.1 ▸ (hsrc_S hval.2.2.2.1).1).2).symm
        have hM_eq : eM q₀.1.2 +
            E (eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0))).2 =
            eM (eQ.symm v).1.2 := by
          rw [hsym_v]
          exact (eM.right_inv (hsrc_S hval.2.2.2.1).2.2).symm
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => trB (prodEquiv.symm w).1) v := by
          rw [← hB_eq] at htrB
          exact ContDiffAt.comp (g := trB) (f := fun w => (prodEquiv.symm w).1) v htrB
            (contDiff_fst.comp prodEquiv.symm.contDiff).contDiffAt
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w => trM (eM q₀.1.2 +
              E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2)) v := by
          rw [← hM_eq] at htrM
          refine ContDiffAt.comp (g := trM)
            (f := fun w => eM q₀.1.2 +
              E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2)
            v htrM (contDiffAt_const.add (E.contDiff.contDiffAt.comp _ ?_))
          refine contDiff_snd.contDiffAt.comp _ ?_
          have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) eΦ.symm
              ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0)) :=
            heΦ_symm_cd.contDiffAt (eΦ.open_target.mem_nhds (hbox_sub _ _ 0 hv_tgt h0_z))
          exact hφ_at.comp v ((contDiff_fst.comp prodEquiv.symm.contDiff).prodMk
            ((contDiff_snd.comp prodEquiv.symm.contDiff).prodMk contDiff_const)).contDiffAt
        exact h1.prodMk h2
      have hH_at : ContDiffAt ℝ (⊤ : ℕ∞) H (eB' (eQ.symm v).1.1, eM' (eQ.symm v).1.2) :=
        hH.contDiffAt (hV'.mem_nhds hqV')
      have hval_at : (trB (prodEquiv.symm v).1,
          trM (eM q₀.1.2 +
            E (eΦ.symm ((prodEquiv.symm v).1, ((prodEquiv.symm v).2, 0))).2)) =
          (eB' (eQ.symm v).1.1, eM' (eQ.symm v).1.2) := by
        rw [hsym_v]
      have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun w => H (trB (prodEquiv.symm w).1,
            trM (eM q₀.1.2 +
              E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2))) v := by
        rw [← hval_at] at hH_at
        exact hH_at.comp v hmap_BM
      have hopen_dom : IsOpen (eQ.symm ⁻¹' W ∩ eQ.target) := by
        rw [Set.inter_comm]; exact eQ.isOpen_inter_preimage_symm hW
      have hcont_symm : ContinuousAt eQ.symm v := eQ.continuousAt_symm hv.2
      have hmemB' : {w | (eQ.symm w).1.1 ∈ eB'.source} ∈ nhds v :=
        ((continuous_fst.comp continuous_subtype_val).continuousAt.comp
          hcont_symm).preimage_mem_nhds (eB'.open_source.mem_nhds hqB')
      have hmemM' : {w | (eQ.symm w).1.2 ∈ eM'.source} ∈ nhds v :=
        ((continuous_snd.comp continuous_subtype_val).continuousAt.comp
          hcont_symm).preimage_mem_nhds (eM'.open_source.mem_nhds hqM')
      have hmemV' : {w | (trB (prodEquiv.symm w).1,
          trM (eM q₀.1.2 +
            E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2)) ∈ V'} ∈ nhds v :=
        hmap_BM.continuousAt.preimage_mem_nhds (hV'.mem_nhds (hval_at ▸ hqV'))
      have hev : (h ∘ eQ.symm) =ᶠ[nhds v]
          (fun w => H (trB (prodEquiv.symm w).1,
            trM (eM q₀.1.2 +
              E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2))) := by
        filter_upwards [hopen_dom.mem_nhds hv, hmemB', hmemM', hmemV'] with w hw hwB' hwM' hwV'
        have hsym_w : eQ.symm w = ⟨invPair (prodEquiv.symm w), (hinv_valid _ hw.2).1⟩ := by
          have hw' : prodEquiv.symm w ∈ U_uw := hw.2
          change invQ w = _; simp only [invQ, dif_pos hw']
        have hweq : (trB (prodEquiv.symm w).1,
            trM (eM q₀.1.2 +
              E (eΦ.symm ((prodEquiv.symm w).1, ((prodEquiv.symm w).2, 0))).2)) =
            (eB' (eQ.symm w).1.1, eM' (eQ.symm w).1.2) := by
          rw [hsym_w]
        rw [hweq] at hwV' ⊢
        exact heq (eQ.symm w) hw.1 hwB' hwM' hwV'
      exact (hcomp_cd.congr_of_eventuallyEq hev).contDiffWithinAt
    · -- Backward: ContDiffOn (h ∘ eQ.symm) → SmoothFun W h!
      intro hcd q hq
      let projMap : (Fin k → ℝ) × (Fin m → ℝ) → (Fin (k + r) → ℝ) :=
        fun p => prodEquiv (p.1, (E.symm (p.2 - eM q₀.1.2)).1)
      let V : Set ((Fin k → ℝ) × (Fin m → ℝ)) :=
        projMap ⁻¹' (eQ.symm ⁻¹' W ∩ eQ.target)
      have hopen_dom : IsOpen (eQ.symm ⁻¹' W ∩ eQ.target) := by
        rw [Set.inter_comm]; exact eQ.isOpen_inter_preimage_symm hW
      have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) projMap :=
        prodEquiv.contDiff.comp (contDiff_fst.prodMk
          (contDiff_fst.comp (E.symm.contDiff.comp (contDiff_snd.sub contDiff_const))))
      have hV : IsOpen V := hopen_dom.preimage hproj_cd.continuous
      have hq_src : q ∈ eQ.source := hWsrc hq
      have hqV : (eB q.1.1, eM q.1.2) ∈ V := by
        show eQ q ∈ eQ.symm ⁻¹' W ∩ eQ.target
        refine ⟨?_, eQ.map_source hq_src⟩
        simp only [Set.mem_preimage, eQ.left_inv hq_src]
        exact hq
      refine ⟨k, m, eB, eM, V, (h ∘ eQ.symm) ∘ projMap, heB, heM, hq_src.1, hq_src.2.1,
        hV, hqV, hcd.comp hproj_cd.contDiffOn (fun _ hp => hp), ?_⟩
      intro q' hq' _ _ _
      have hq'_src : q' ∈ eQ.source := hWsrc hq'
      simp only [Function.comp_apply]
      change h q' = h (eQ.symm (eQ q'))
      rw [eQ.left_inv hq'_src]

lemma isSmoothManifold_submersionPullback {B M N : SmoothPremanifold}
    (hB : IsSmoothManifold B) (hM : IsSmoothManifold M)
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) :
    IsSmoothManifold (submersionPullback g f hf) := by
  rcases hB with ⟨_, _⟩
  rcases hM with ⟨_, _⟩
  change T2Space {q : B.carrier × M.carrier // g.toFun q.1 = f.toFun q.2} ∧
    SecondCountableTopology {q : B.carrier × M.carrier // g.toFun q.1 = f.toFun q.2}
  exact ⟨inferInstance, Topology.IsInducing.subtypeVal.secondCountableTopology⟩

noncomputable def submersionPullbackFst {B M N : SmoothPremanifold}
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) :
    SmoothHom (submersionPullback g f hf) B where
  toFun := fun q => q.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  smooth_comp {V ψ} hV hψ q hq := by
    obtain ⟨k, eB, hqB, heB⟩ := B.localChart q.1.1
    obtain ⟨m, eM, hqM, heM⟩ := M.localChart q.1.2
    let VB := eB.symm ⁻¹' (V ∩ eB.source) ∩ eB.target
    have hVB : IsOpen VB := isOpen_chart_preimage eB (hV.inter eB.open_source)
    have hψ_sm : B.SmoothFun (V ∩ eB.source) ψ :=
      B.smoothFun_mono hV (hV.inter eB.open_source) Set.inter_subset_left hψ
    have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ eB.symm) VB :=
      (heB _ (hV.inter eB.open_source) Set.inter_subset_right ψ).mp hψ_sm
    refine ⟨k, m, eB, eM, VB ×ˢ Set.univ, fun p => (ψ ∘ eB.symm) p.1,
      heB, heM, hqB, hqM, hVB.prod isOpen_univ,
      ⟨⟨by simp [eB.left_inv hqB]; exact ⟨hq, hqB⟩, eB.map_source hqB⟩, trivial⟩,
      hψ_cd.comp contDiffOn_fst (fun _ hp => hp.1), ?_⟩
    intro q' _ hB' _ _
    show ψ q'.1.1 = ψ (eB.symm (eB q'.1.1))
    rw [eB.left_inv hB']

noncomputable def submersionPullbackSnd {B M N : SmoothPremanifold}
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) :
    SmoothHom (submersionPullback g f hf) M where
  toFun := fun q => q.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  smooth_comp {V ψ} hV hψ q hq := by
    obtain ⟨k, eB, hqB, heB⟩ := B.localChart q.1.1
    obtain ⟨m, eM, hqM, heM⟩ := M.localChart q.1.2
    let VM := eM.symm ⁻¹' (V ∩ eM.source) ∩ eM.target
    have hVM : IsOpen VM := isOpen_chart_preimage eM (hV.inter eM.open_source)
    have hψ_sm : M.SmoothFun (V ∩ eM.source) ψ :=
      M.smoothFun_mono hV (hV.inter eM.open_source) Set.inter_subset_left hψ
    have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ eM.symm) VM :=
      (heM _ (hV.inter eM.open_source) Set.inter_subset_right ψ).mp hψ_sm
    refine ⟨k, m, eB, eM, Set.univ ×ˢ VM, fun p => (ψ ∘ eM.symm) p.2,
      heB, heM, hqB, hqM, isOpen_univ.prod hVM,
      ⟨trivial, ⟨by simp [eM.left_inv hqM]; exact ⟨hq, hqM⟩, eM.map_source hqM⟩⟩,
      hψ_cd.comp contDiffOn_snd (fun _ hp => hp.2), ?_⟩
    intro q' _ _ hM' _
    show ψ q'.1.2 = ψ (eM.symm (eM q'.1.2))
    rw [eM.left_inv hM']

lemma isPullbackIn_submersionPullback (P : SmoothPremanifold → Prop) {B M N : SmoothPremanifold}
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) :
    IsPullbackIn P (submersionPullbackFst g f hf) (submersionPullbackSnd g f hf) g f := by
  refine ⟨smoothHom_ext fun q => q.2, ?_⟩
  intro T _ hB hM hcomm
  let uFun : T.carrier → (submersionPullback g f hf).carrier :=
    fun t => ⟨(hB.toFun t, hM.toFun t), congr_fun (congr_arg SmoothHom.toFun hcomm) t⟩
  have hu_cont : Continuous uFun :=
    Continuous.subtype_mk (hB.continuous_toFun.prodMk hM.continuous_toFun) _
  let u : SmoothHom T (submersionPullback g f hf) := {
    toFun := uFun
    continuous_toFun := hu_cont
    smooth_comp := by
      intro W h hW hh
      apply T.smoothFun_of_local (hW.preimage hu_cont)
      intro t ht
      obtain ⟨k, m, eB, eM, V, H, heB, heM, hBsrc, hMsrc, hV, htV, hH, heq⟩ := hh (uFun t) ht
      obtain ⟨d, eT, hTsrc, heT⟩ := T.localChart t
      let W₀ : Set T.carrier :=
        eT.source ∩ hB.toFun ⁻¹' eB.source ∩ hM.toFun ⁻¹' eM.source ∩ uFun ⁻¹' W ∩
        (fun s => (eB (hB.toFun s), eM (hM.toFun s))) ⁻¹' V
      have hU_BM : IsOpen (eT.source ∩ hB.toFun ⁻¹' eB.source ∩ hM.toFun ⁻¹' eM.source) :=
        (eT.open_source.inter (eB.open_source.preimage hB.continuous_toFun)).inter
          (eM.open_source.preimage hM.continuous_toFun)
      have hcont_BM : ContinuousOn (fun s => (eB (hB.toFun s), eM (hM.toFun s)))
          (eT.source ∩ hB.toFun ⁻¹' eB.source ∩ hM.toFun ⁻¹' eM.source) :=
        (eB.continuousOn.comp hB.continuous_toFun.continuousOn (fun _ hs => hs.1.2)).prodMk
          (eM.continuousOn.comp hM.continuous_toFun.continuousOn (fun _ hs => hs.2))
      have hW₀_open : IsOpen W₀ := by
        have h1 := hcont_BM.isOpen_inter_preimage hU_BM hV
        have hEqW : W₀ = ((eT.source ∩ hB.toFun ⁻¹' eB.source ∩ hM.toFun ⁻¹' eM.source) ∩
            (fun s => (eB (hB.toFun s), eM (hM.toFun s))) ⁻¹' V) ∩ (uFun ⁻¹' W) := by
          ext s; simp only [W₀, Set.mem_inter_iff]; tauto
        rw [hEqW]
        exact h1.inter (hW.preimage hu_cont)
      have htW₀ : t ∈ W₀ := ⟨⟨⟨⟨hTsrc, hBsrc⟩, hMsrc⟩, ht⟩, htV⟩
      refine ⟨W₀, hW₀_open, htW₀, fun _ hs => hs.1.2, ?_⟩
      rw [heT W₀ hW₀_open (fun _ hs => hs.1.1.1.1)]
      have hcdB : ContDiffOn ℝ (⊤ : ℕ∞) (eB ∘ hB.toFun ∘ eT.symm)
          (eT.symm ⁻¹' (eT.source ∩ hB.toFun ⁻¹' eB.source) ∩ eT.target) :=
        contDiffOn_coord_of_smoothHom hB eT eB heT heB
      have hcdM : ContDiffOn ℝ (⊤ : ℕ∞) (eM ∘ hM.toFun ∘ eT.symm)
          (eT.symm ⁻¹' (eT.source ∩ hM.toFun ⁻¹' eM.source) ∩ eT.target) :=
        contDiffOn_coord_of_smoothHom hM eT eM heT heM
      have hsubB : eT.symm ⁻¹' W₀ ∩ eT.target ⊆
          eT.symm ⁻¹' (eT.source ∩ hB.toFun ⁻¹' eB.source) ∩ eT.target :=
        fun _ hv => ⟨⟨hv.1.1.1.1.1, hv.1.1.1.1.2⟩, hv.2⟩
      have hsubM : eT.symm ⁻¹' W₀ ∩ eT.target ⊆
          eT.symm ⁻¹' (eT.source ∩ hM.toFun ⁻¹' eM.source) ∩ eT.target :=
        fun _ hv => ⟨⟨hv.1.1.1.1.1, hv.1.1.1.2⟩, hv.2⟩
      have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
          (H ∘ (fun v => (eB (hB.toFun (eT.symm v)), eM (hM.toFun (eT.symm v)))))
          (eT.symm ⁻¹' W₀ ∩ eT.target) :=
        hH.comp ((hcdB.mono hsubB).prodMk (hcdM.mono hsubM)) (fun _ hv => hv.1.2)
      refine hcomp.congr ?_
      intro v hv
      exact heq (uFun (eT.symm v)) hv.1.1.2 hv.1.1.1.1.2 hv.1.1.1.2 hv.1.2
  }
  refine ⟨u, ⟨smoothHom_ext fun _ => rfl, smoothHom_ext fun _ => rfl⟩, ?_⟩
  rintro u' ⟨h1, h2⟩
  apply smoothHom_ext
  intro t
  apply Subtype.ext
  exact Prod.ext (congr_fun (congr_arg SmoothHom.toFun h1) t)
    (congr_fun (congr_arg SmoothHom.toFun h2) t)

lemma isSubmersion_submersionPullbackFst {B M N : SmoothPremanifold}
    (g : SmoothHom B N) (f : SmoothHom M N) (hf : IsSubmersion f) :
    IsSubmersion (submersionPullbackFst g f hf) := by
  intro q₀
  obtain ⟨V₀, hV₀, s, hfq₀, hs_x0, hs_sec⟩ := submersion_local_section f hf q₀.1.2
  let U₀ : Set B.carrier := g.toFun ⁻¹' V₀
  have hU₀ : IsOpen U₀ := hV₀.preimage g.continuous_toFun
  have hq₀U₀ : q₀.1.1 ∈ U₀ := by
    show g.toFun q₀.1.1 ∈ V₀
    rw [q₀.2]; exact hfq₀
  let g_sub : SmoothHom (openSubPremanifold B U₀ hU₀) (openSubPremanifold N V₀ hV₀) := {
    toFun := fun b => ⟨g.toFun b.1, b.2⟩
    continuous_toFun := Continuous.subtype_mk (g.continuous_toFun.comp continuous_subtype_val) _
    smooth_comp := by
      intro W ψ hW hψ
      show B.SmoothFun (Subtype.val '' _) _
      have hpre := g.smooth_comp (hV₀.isOpenMap_subtype_val W hW) hψ
      have hopen : IsOpen (Subtype.val ''
          ((fun b : U₀ => (⟨g.toFun b.1, b.2⟩ : V₀)) ⁻¹' W)) :=
        hU₀.isOpenMap_subtype_val _ (hW.preimage
          (Continuous.subtype_mk (g.continuous_toFun.comp continuous_subtype_val) _))
      have hsub : Subtype.val '' ((fun b : U₀ => (⟨g.toFun b.1, b.2⟩ : V₀)) ⁻¹' W) ⊆
          g.toFun ⁻¹' (Subtype.val '' W) := by
        rintro x ⟨⟨x, hxU₀⟩, hxW, rfl⟩
        exact ⟨⟨g.toFun x, hxU₀⟩, hxW, rfl⟩
      have hmono := B.smoothFun_mono ((hV₀.isOpenMap_subtype_val W hW).preimage g.continuous_toFun)
        hopen hsub hpre
      refine B.smoothFun_congr hopen ?_ hmono
      rintro x ⟨⟨x, hxU₀⟩, _, rfl⟩
      have hgx : g.toFun x ∈ V₀ := hxU₀
      show (if h : g.toFun x ∈ V₀ then ψ ⟨g.toFun x, h⟩ else 0) =
        if h : x ∈ U₀ then ψ ⟨g.toFun x, h⟩ else 0
      rw [dif_pos hgx, dif_pos hxU₀]
  }
  let hM_sub : SmoothHom (openSubPremanifold B U₀ hU₀) M := s.comp g_sub
  have hcomm : g.comp (openSubIncl B U₀ hU₀) = f.comp hM_sub := by
    apply smoothHom_ext
    intro b
    exact (hs_sec ⟨g.toFun b.1, b.2⟩).symm
  obtain ⟨σ, ⟨hσB, hσM⟩, _⟩ :=
    (isPullbackIn_submersionPullback (fun _ => True) g f hf).2
      (openSubPremanifold B U₀ hU₀) trivial (openSubIncl B U₀ hU₀) hM_sub hcomm
  have hσ_q0 : σ.toFun ⟨q₀.1.1, hq₀U₀⟩ = q₀ := by
    apply Subtype.ext
    apply Prod.ext
    · exact congr_fun (congr_arg SmoothHom.toFun hσB) ⟨q₀.1.1, hq₀U₀⟩
    · have h1 := congr_fun (congr_arg SmoothHom.toFun hσM) ⟨q₀.1.1, hq₀U₀⟩
      change (σ.toFun ⟨q₀.1.1, hq₀U₀⟩).1.2 = s.toFun ⟨g.toFun q₀.1.1, hq₀U₀⟩ at h1
      rw [h1]
      have hsub_eq : (⟨g.toFun q₀.1.1, hq₀U₀⟩ : V₀) = ⟨f.toFun q₀.1.2, hfq₀⟩ :=
        Subtype.ext q₀.2
      rw [hsub_eq, hs_x0]
  -- Pick charts on Q, B, and openSubPremanifold B U₀ hU₀ and differentiate pB ∘ σ = incl!
  obtain ⟨d, eQ, hq₀Q, heQ⟩ := (submersionPullback g f hf).localChart q₀
  obtain ⟨k, eB, hq₀B, heB⟩ := B.localChart q₀.1.1
  obtain ⟨k', eU, hq₀U, heU⟩ := (openSubPremanifold B U₀ hU₀).localChart ⟨q₀.1.1, hq₀U₀⟩
  refine ⟨d, k, eQ, eB, heQ, heB, hq₀Q, hq₀B, ?_⟩
  let pB := submersionPullbackFst g f hf
  have hd_σ : DifferentiableAt ℝ (eQ ∘ σ.toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩) :=
    (contDiffAt_coord_of_smoothHom σ eU eQ heU heQ hq₀U (hσ_q0.symm ▸ hq₀Q)).differentiableAt
      (by simp)
  have hd_pB : DifferentiableAt ℝ (eB ∘ pB.toFun ∘ eQ.symm) (eQ q₀) :=
    (contDiffAt_coord_of_smoothHom pB eQ eB heQ heB hq₀Q hq₀B).differentiableAt (by simp)
  have hcomp : HasFDerivAt ((eB ∘ pB.toFun ∘ eQ.symm) ∘ (eQ ∘ σ.toFun ∘ eU.symm))
      ((fderiv ℝ (eB ∘ pB.toFun ∘ eQ.symm) (eQ q₀)).comp
        (fderiv ℝ (eQ ∘ σ.toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩))) (eU ⟨q₀.1.1, hq₀U₀⟩) := by
    have h2 : HasFDerivAt (eB ∘ pB.toFun ∘ eQ.symm)
        (fderiv ℝ (eB ∘ pB.toFun ∘ eQ.symm) (eQ q₀))
        ((eQ ∘ σ.toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩)) := by
      simp only [Function.comp_apply, eU.left_inv hq₀U, hσ_q0]
      exact hd_pB.hasFDerivAt
    exact h2.comp (eU ⟨q₀.1.1, hq₀U₀⟩) hd_σ.hasFDerivAt
  -- Compare with eB ∘ openSubIncl ∘ eU.symm, which is locally a diffeomorphism!
  have heq : (eB ∘ pB.toFun ∘ eQ.symm) ∘ (eQ ∘ σ.toFun ∘ eU.symm) =ᶠ[nhds (eU ⟨q₀.1.1, hq₀U₀⟩)]
      (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eU.symm) := by
    have hW : IsOpen (eU.source ∩ σ.toFun ⁻¹' eQ.source) :=
      eU.open_source.inter (eQ.open_source.preimage σ.continuous_toFun)
    have hopen := isOpen_chart_preimage eU hW
    have hmem : eU ⟨q₀.1.1, hq₀U₀⟩ ∈ eU.symm ⁻¹' (eU.source ∩ σ.toFun ⁻¹' eQ.source) ∩
        eU.target := by
      refine ⟨⟨?_, ?_⟩, eU.map_source hq₀U⟩
      · show eU.symm (eU ⟨q₀.1.1, hq₀U₀⟩) ∈ eU.source
        rw [eU.left_inv hq₀U]; exact hq₀U
      · show σ.toFun (eU.symm (eU ⟨q₀.1.1, hq₀U₀⟩)) ∈ eQ.source
        rw [eU.left_inv hq₀U, hσ_q0]; exact hq₀Q
    filter_upwards [hopen.mem_nhds hmem] with v hv
    simp only [Function.comp_apply, eQ.left_inv hv.1.2]
    exact congr_arg eB (congr_fun (congr_arg SmoothHom.toFun hσB) (eU.symm v))
  -- Also openSubIncl is a local diffeomorphism: build chart eB_sub on openSubPremanifold B U₀ hU₀
  have hincl_surj : Function.Surjective
      (fderiv ℝ (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩)) := by
    have : Nonempty U₀ := ⟨⟨q₀.1.1, hq₀U₀⟩⟩
    let eB_sub : OpenPartialHomeomorph U₀ (Fin k → ℝ) :=
      (hU₀.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans eB
    have hsrc_mem : ∀ z : U₀, z ∈ eB_sub.source ↔ z.1 ∈ eB.source := fun z => by simp [eB_sub]
    have htgt_mem : ∀ v : Fin k → ℝ, v ∈ eB_sub.target ↔ v ∈ eB.target ∧ eB.symm v ∈ U₀ :=
      fun v => by simp [eB_sub]
    have hsym_eq : ∀ v, v ∈ eB_sub.target → (eB_sub.symm v).1 = eB.symm v := by
      intro v hvT
      have h2 : eB ((eB_sub.symm v).1) = v := eB_sub.right_inv hvT
      have h3 : (eB_sub.symm v).1 ∈ eB.source := (hsrc_mem _).mp (eB_sub.map_target hvT)
      rw [← eB.left_inv h3, h2]
    have heB_sub : IsChart (openSubPremanifold B U₀ hU₀) eB_sub := by
      intro W hW hWsrc ψ
      have hWo : IsOpen (Subtype.val '' W) := hU₀.isOpenMap_subtype_val W hW
      have hWsub : Subtype.val '' W ⊆ eB.source := by
        rintro y ⟨z, hzW, rfl⟩; exact (hsrc_mem z).mp (hWsrc hzW)
      dsimp only [openSubPremanifold]
      rw [heB (Subtype.val '' W) hWo hWsub]
      have hset : eB_sub.symm ⁻¹' W ∩ eB_sub.target =
          eB.symm ⁻¹' (Subtype.val '' W) ∩ eB.target := by
        ext v
        constructor
        · rintro ⟨hvW, hvT⟩; exact ⟨⟨eB_sub.symm v, hvW, hsym_eq v hvT⟩, ((htgt_mem v).mp hvT).1⟩
        · rintro ⟨⟨z, hzW, hzv⟩, hvt⟩
          have hvu : eB.symm v ∈ U₀ := hzv ▸ z.2
          have hvT : v ∈ eB_sub.target := (htgt_mem v).mpr ⟨hvt, hvu⟩
          have hsym : eB_sub.symm v = z := Subtype.ext ((hsym_eq v hvT).trans hzv.symm)
          exact ⟨by show eB_sub.symm v ∈ W; rw [hsym]; exact hzW, hvT⟩
      refine ⟨fun h => (h.congr ?_).mono hset.le, fun h => (h.mono hset.ge).congr ?_⟩
      · intro v hv
        rcases hv.1 with ⟨z, hzW, hzv⟩
        have hvu : eB.symm v ∈ U₀ := hzv ▸ z.2
        have hvT : v ∈ eB_sub.target := (htgt_mem v).mpr ⟨hv.2, hvu⟩
        simp only [Function.comp_apply, dif_pos hvu]
        exact congr_arg ψ (Subtype.ext (hsym_eq v hvT))
      · intro v hv
        rcases hv.1 with ⟨z, hzW, hzv⟩
        have hvu : eB.symm v ∈ U₀ := hzv ▸ z.2
        have hvT : v ∈ eB_sub.target := (htgt_mem v).mpr ⟨hv.2, hvu⟩
        simp only [Function.comp_apply, dif_pos hvu]
        exact congr_arg ψ (Subtype.ext (hsym_eq v hvT).symm)
    have hq₀B_sub : (⟨q₀.1.1, hq₀U₀⟩ : U₀) ∈ eB_sub.source := (hsrc_mem _).mpr hq₀B
    have hid_surj : Function.Surjective
        (fderiv ℝ (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eB_sub.symm) (eB_sub ⟨q₀.1.1, hq₀U₀⟩)) := by
      have heq_id : (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eB_sub.symm) =ᶠ[
          nhds (eB_sub ⟨q₀.1.1, hq₀U₀⟩)] _root_.id := by
        filter_upwards [eB_sub.open_target.mem_nhds (eB_sub.map_source hq₀B_sub)] with v hv
        exact eB_sub.right_inv hv
      have hfd : fderiv ℝ (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eB_sub.symm)
          (eB_sub ⟨q₀.1.1, hq₀U₀⟩) = ContinuousLinearMap.id ℝ (Fin k → ℝ) :=
        ((hasFDerivAt_id _).congr_of_eventuallyEq heq_id).fderiv
      rw [hfd]
      exact Function.surjective_id
    exact surjective_fderiv_of_charts (openSubIncl B U₀ hU₀) eB_sub eB eU eB
      heB_sub heB heU heB hq₀B_sub hq₀B hq₀U hq₀B hid_surj
  have hfd_eq : fderiv ℝ (eB ∘ (openSubIncl B U₀ hU₀).toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩) =
      (fderiv ℝ (eB ∘ pB.toFun ∘ eQ.symm) (eQ q₀)).comp
        (fderiv ℝ (eQ ∘ σ.toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩)) :=
    (hcomp.congr_of_eventuallyEq heq.symm).fderiv
  rw [hfd_eq] at hincl_surj
  change Function.Surjective
    ((fderiv ℝ (eB ∘ pB.toFun ∘ eQ.symm) (eQ q₀)) ∘
      (fderiv ℝ (eQ ∘ σ.toFun ∘ eU.symm) (eU ⟨q₀.1.1, hq₀U₀⟩))) at hincl_surj
  exact hincl_surj.of_comp

lemma isRegularEpiIn_of_isSurjectiveSubmersion (P : SmoothPremanifold → Prop)
    (hP_pb : ∀ {B M N : SmoothPremanifold} (g : SmoothHom B N) (f : SmoothHom M N)
      (hf : IsSubmersion f), P B → P M → P (submersionPullback g f hf))
    {M N : SmoothPremanifold} (hPM : P M) (f : SmoothHom M N)
    (hf : IsSurjectiveSubmersion f) : IsRegularEpiIn P f := by
  let R := submersionPullback f f hf.2
  let p₁ := submersionPullbackFst f f hf.2
  let p₂ := submersionPullbackSnd f f hf.2
  refine ⟨R, hP_pb f f hf.2 hPM hPM, p₁, p₂, smoothHom_ext fun q => q.2, ?_⟩
  intro Z _ h hh
  let uFun : N.carrier → Z.carrier := fun y => h.toFun (Classical.choose (hf.1 y))
  have hu_comp : ∀ x : M.carrier, uFun (f.toFun x) = h.toFun x := by
    intro x
    let x' := Classical.choose (hf.1 (f.toFun x))
    have hx' : f.toFun x' = f.toFun x := Classical.choose_spec (hf.1 (f.toFun x))
    exact congr_fun (congr_arg SmoothHom.toFun hh) ⟨(x', x), hx'⟩
  -- Continuity and smoothness of uFun via local sections of f!
  have hu_cont : Continuous uFun := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨x₀, hx₀⟩ := hf.1 y₀
    obtain ⟨V₀, hV₀, s, hfx₀, _, hs_sec⟩ := submersion_local_section f hf.2 x₀
    have hy₀V₀ : y₀ ∈ V₀ := hx₀ ▸ hfx₀
    have heq : (fun y : V₀ => uFun y.1) = (fun y : V₀ => h.toFun (s.toFun y)) := by
      funext y
      rw [← hs_sec y, hu_comp]
    have hcont_sub : Continuous (fun y : V₀ => uFun y.1) := by
      rw [heq]; exact h.continuous_toFun.comp s.continuous_toFun
    have hcont_at := (hcont_sub.continuousAt (x := ⟨y₀, hy₀V₀⟩))
    exact (hV₀.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y₀, hy₀V₀⟩)).mp hcont_at
  let u : SmoothHom N Z := {
    toFun := uFun
    continuous_toFun := hu_cont
    smooth_comp := by
      intro W ψ hW hψ
      apply N.smoothFun_of_local (hW.preimage hu_cont)
      intro y₀ hy₀
      obtain ⟨x₀, hx₀⟩ := hf.1 y₀
      obtain ⟨V₀, hV₀, s, hfx₀, _, hs_sec⟩ := submersion_local_section f hf.2 x₀
      have hy₀V₀ : y₀ ∈ V₀ := hx₀ ▸ hfx₀
      let hs_sm := (h.comp s).smooth_comp hW hψ
      have hopen : IsOpen (Subtype.val '' ((h.comp s).toFun ⁻¹' W)) :=
        hV₀.isOpenMap_subtype_val _ (hW.preimage (h.comp s).continuous_toFun)
      have hEq_set : Subtype.val '' ((h.comp s).toFun ⁻¹' W) = uFun ⁻¹' W ∩ V₀ := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨y, hyV₀⟩, hyW, rfl⟩
          refine ⟨?_, hyV₀⟩
          have hsec : f.toFun (s.toFun ⟨y, hyV₀⟩) = y := hs_sec ⟨y, hyV₀⟩
          show uFun y ∈ W
          rw [← hsec, hu_comp]
          exact hyW
        · rintro ⟨hyW, hyV₀⟩
          refine ⟨⟨y, hyV₀⟩, ?_, rfl⟩
          have hsec : f.toFun (s.toFun ⟨y, hyV₀⟩) = y := hs_sec ⟨y, hyV₀⟩
          show h.toFun (s.toFun ⟨y, hyV₀⟩) ∈ W
          rw [← hu_comp, hsec]
          exact hyW
      refine ⟨uFun ⁻¹' W ∩ V₀, (hW.preimage hu_cont).inter hV₀, ⟨hy₀, hy₀V₀⟩,
        Set.inter_subset_left, ?_⟩
      rw [← hEq_set]
      refine N.smoothFun_congr hopen ?_ hs_sm
      rintro y ⟨⟨y, hyV₀⟩, _, rfl⟩
      have hsec : f.toFun (s.toFun ⟨y, hyV₀⟩) = y := hs_sec ⟨y, hyV₀⟩
      show (if hx : y ∈ V₀ then ψ (h.toFun (s.toFun ⟨y, hx⟩)) else 0) = ψ (uFun y)
      rw [dif_pos hyV₀, ← hu_comp, hsec]
  }
  refine ⟨u, smoothHom_ext hu_comp, ?_⟩
  intro u' hu'
  apply smoothHom_ext
  intro y
  obtain ⟨x, rfl⟩ := hf.1 y
  exact (congr_fun (congr_arg SmoothHom.toFun hu') x).trans (hu_comp x).symm

/-! ### Section 7: Backward Direction — Pullback Existence Implies Submersion -/

lemma isSubmersion_of_pullbacks_exist (P : SmoothPremanifold → Prop)
    (hP0 : P (euclidPremanifold 0))
    (hP1 : P (euclidPremanifold 1))
    {M N : SmoothPremanifold} (f : SmoothHom M N)
    (hpb_all : ∀ (g : SmoothHom (euclidPremanifold 2) N),
      ∃ (Q : SmoothPremanifold) (pB : SmoothHom Q (euclidPremanifold 2)) (pM : SmoothHom Q M),
        IsPullbackIn P pB pM g f) :
    IsSubmersion f := by
  intro x₀
  obtain ⟨m, eM, hxM, heM⟩ := M.localChart x₀
  obtain ⟨n, eN, hfxN, heN⟩ := N.localChart (f.toFun x₀)
  refine ⟨m, n, eM, eN, heM, heN, hxM, hfxN, ?_⟩
  let fCoord : (Fin m → ℝ) → (Fin n → ℝ) := eN ∘ f.toFun ∘ eM.symm
  let A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ fCoord (eM x₀)
  by_contra hnot_surj
  -- Pick w ∈ Fin n → ℝ not in range A, and linear functional α vanishing on range A with α w ≠ 0
  have hlt : LinearMap.range A.toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hnot_surj
    intro y
    have hy : y ∈ LinearMap.range A.toLinearMap := htop ▸ Submodule.mem_top
    exact hy
  obtain ⟨w0, hw0⟩ : ∃ w0 : Fin n → ℝ, w0 ∉ LinearMap.range A.toLinearMap := by
    by_contra hall
    push Not at hall
    exact hlt.ne (eq_top_iff.mpr fun y _ => hall y)
  -- Quotient map to find α : (Fin n → ℝ) →ₗ[ℝ] ℝ vanishing on range A with α w0 ≠ 0
  obtain ⟨α_lin, hα_zero, hα_w0⟩ :
      ∃ α : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ v, α (A v) = 0) ∧ α w0 ≠ 0 := by
    let Q := (Fin n → ℝ) ⧸ LinearMap.range A.toLinearMap
    let q0 : Q := Submodule.Quotient.mk w0
    have hq_ne : q0 ≠ 0 := fun h0 => hw0 ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let bQ := Module.finBasis ℝ Q
    have hcoord : ∃ i, bQ.coord i q0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq_ne
      have hrepr : bQ.repr q0 = 0 := by
        ext i; exact hall i
      exact bQ.repr.injective (hrepr.trans (map_zero bQ.repr).symm)
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨(bQ.coord i).comp (Submodule.mkQ (LinearMap.range A.toLinearMap)), ?_, hi⟩
    intro v
    have h0 : Submodule.mkQ (LinearMap.range A.toLinearMap) (A v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    change bQ.coord i (Submodule.mkQ (LinearMap.range A.toLinearMap) (A v)) = 0
    rw [h0, map_zero]
  let α : (Fin n → ℝ) →L[ℝ] ℝ := α_lin.toContinuousLinearMap
  have hw0_ne : w0 ≠ 0 := fun h => hα_w0 (by rw [h, map_zero])
  -- Scale w so ‖w‖ = 1 and α w ≠ 0
  let w : Fin n → ℝ := (‖w0‖⁻¹) • w0
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)
  let c : ℝ := α w
  have hc_ne : c ≠ 0 := by
    simp only [c, w, map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw0_ne)) hα_w0
  -- Find ball radius r > 0 around eN (f x₀) inside eN.target
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp eN.open_target (eN (f.toFun x₀))
    (eN.map_source hfxN)
  -- Rational smooth bounded function ρ(s) = s / (1 + (2/r)^2 * s^2)
  let K_r : ℝ := (2 / r) ^ 2
  have hKr_pos : 0 < K_r := by positivity
  let ρ : ℝ → ℝ := fun s => s / (1 + K_r * s ^ 2)
  have hρ_denom : ∀ s : ℝ, 0 < 1 + K_r * s ^ 2 := fun s => by positivity
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    contDiff_id.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
      (fun s => ne_of_gt (hρ_denom s))
  have hρ_bound : ∀ s : ℝ, |ρ s| < r := by
    intro s
    rw [abs_div, abs_of_pos (hρ_denom s), div_lt_iff₀ (hρ_denom s)]
    have hsq : 0 ≤ (1 - (2 / r) * |s|) ^ 2 := sq_nonneg _
    have hexp : (1 - (2 / r) * |s|) ^ 2 = 1 - (4 / r) * |s| + K_r * s ^ 2 := by
      simp only [K_r]; rw [← sq_abs s]; ring
    have h1 : (4 / r) * |s| ≤ 1 + K_r * s ^ 2 := by linarith
    have h2 : r * ((4 / r) * |s|) = 4 * |s| := by field_simp [ne_of_gt hr_pos]
    have h3 : 4 * |s| ≤ r * (1 + K_r * s ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 hr_pos.le
      linarith
    by_cases hs0 : s = 0
    · subst hs0; simp [hr_pos]
    · have : 0 < |s| := abs_pos.mpr hs0
      linarith
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρ_deriv0 : HasDerivAt ρ 1 0 := by
    have hd1 : HasDerivAt (fun s : ℝ => K_r * s ^ 2) 0 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ)).const_mul K_r
      simpa using this
    have hd : HasDerivAt (fun s : ℝ => 1 + K_r * s ^ 2) 0 0 :=
      hd1.const_add (1 : ℝ)
    have hq : HasDerivAt (fun s : ℝ => s / (1 + K_r * s ^ 2))
        ((1 * (1 + K_r * (0 : ℝ) ^ 2) - 0 * 0) / (1 + K_r * (0 : ℝ) ^ 2) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div hd (by norm_num)
    simpa [ρ] using hq
  -- Define smooth map g : ℝ² → N by g(u, v) = eN.symm (eN (f x₀) + ρ (u 0 * u 1) • w)
  let gChart : (Fin 2 → ℝ) → (Fin n → ℝ) := fun z => eN (f.toFun x₀) + ρ (z 0 * z 1) • w
  have hgChart_mem : ∀ z : Fin 2 → ℝ, gChart z ∈ eN.target := by
    intro z
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [gChart, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
    exact hρ_bound (z 0 * z 1)
  have hgChart_cd : ContDiff ℝ (⊤ : ℕ∞) gChart :=
    contDiff_const.add
      ((hρ_cd.comp ((contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1))).smul contDiff_const)
  let gFun : (Fin 2 → ℝ) → N.carrier := fun z => eN.symm (gChart z)
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (eN.continuousAt_symm (hgChart_mem z)).comp hgChart_cd.continuous.continuousAt
  let g : SmoothHom (euclidPremanifold 2) N := {
    toFun := gFun
    continuous_toFun := hg_cont
    smooth_comp := by
      intro V ψ hV hψ
      change ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ gFun) (gFun ⁻¹' V)
      have hψ_sm : N.SmoothFun (V ∩ eN.source) ψ :=
        N.smoothFun_mono hV (hV.inter eN.open_source) Set.inter_subset_left hψ
      have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ eN.symm)
          (eN.symm ⁻¹' (V ∩ eN.source) ∩ eN.target) :=
        (heN _ (hV.inter eN.open_source) Set.inter_subset_right ψ).mp hψ_sm
      exact hψ_cd.comp hgChart_cd.contDiffOn
        (fun z hz => ⟨⟨hz, eN.map_target (hgChart_mem z)⟩, hgChart_mem z⟩)
  }
  have hg_axis1 : ∀ t : ℝ, g.toFun ![t, 0] = f.toFun x₀ := by
    intro t
    simp only [g, gFun, gChart, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, hρ0, zero_smul, add_zero, eN.left_inv hfxN]
  have hg_axis2 : ∀ t : ℝ, g.toFun ![0, t] = f.toFun x₀ := by
    intro t
    simp only [g, gFun, gChart, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, hρ0, zero_smul, add_zero, eN.left_inv hfxN]
  -- Obtain the pullback (Q, pB, pM) of f along g
  obtain ⟨Q, pB, pM, hpb_comm, hpb_univ⟩ := hpb_all g
  -- Lift the two axis curves γ₁, γ₂ : ℝ¹ → ℝ² paired with const_{x₀} : ℝ¹ → M
  let γ₁ : SmoothHom (euclidPremanifold 1) (euclidPremanifold 2) :=
    smoothHom_of_contDiff (fun t => ![t 0, 0]) <| by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_apply ℝ ℝ 0
      · exact contDiff_const
  let γ₂ : SmoothHom (euclidPremanifold 1) (euclidPremanifold 2) :=
    smoothHom_of_contDiff (fun t => ![0, t 0]) <| by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_apply ℝ ℝ 0
  obtain ⟨gLift1, ⟨hγ₁B, hγ₁M⟩, _⟩ :=
    hpb_univ (euclidPremanifold 1) hP1 γ₁ (constHom _ M x₀) (smoothHom_ext fun t => hg_axis1 (t 0))
  obtain ⟨gLift2, ⟨hγ₂B, hγ₂M⟩, _⟩ :=
    hpb_univ (euclidPremanifold 1) hP1 γ₂ (constHom _ M x₀) (smoothHom_ext fun t => hg_axis2 (t 0))
  -- Show gLift1 0 = gLift2 0 via universal property on ℝ⁰!
  let q₀ : Q.carrier := gLift1.toFun (0 : Fin 1 → ℝ)
  have hq₀_eq : gLift2.toFun (0 : Fin 1 → ℝ) = q₀ := by
    have h0_eq : g.comp (constHom (euclidPremanifold 0) (euclidPremanifold 2) (0 : Fin 2 → ℝ)) =
        f.comp (constHom (euclidPremanifold 0) M x₀) := by
      apply smoothHom_ext; intro _
      have h00 : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
      show g.toFun (0 : Fin 2 → ℝ) = f.toFun x₀
      rw [h00]; exact hg_axis1 0
    obtain ⟨u0, _, hu0_uniq⟩ := hpb_univ (euclidPremanifold 0) hP0
      (constHom (euclidPremanifold 0) (euclidPremanifold 2) (0 : Fin 2 → ℝ))
      (constHom (euclidPremanifold 0) M x₀) h0_eq
    have hc1 : pB.comp (constHom (euclidPremanifold 0) Q q₀) =
        constHom (euclidPremanifold 0) (euclidPremanifold 2) (0 : Fin 2 → ℝ) ∧
        pM.comp (constHom (euclidPremanifold 0) Q q₀) = constHom (euclidPremanifold 0) M x₀ := by
      constructor
      · apply smoothHom_ext; intro _
        have h : pB.toFun q₀ = ![(0 : ℝ), 0] :=
          congr_fun (congr_arg SmoothHom.toFun hγ₁B) (0 : Fin 1 → ℝ)
        change pB.toFun q₀ = (0 : Fin 2 → ℝ)
        rw [h]; funext i; fin_cases i <;> rfl
      · apply smoothHom_ext; intro _
        exact congr_fun (congr_arg SmoothHom.toFun hγ₁M) (0 : Fin 1 → ℝ)
    have hc2 : pB.comp (constHom (euclidPremanifold 0) Q (gLift2.toFun (0 : Fin 1 → ℝ))) =
        constHom (euclidPremanifold 0) (euclidPremanifold 2) (0 : Fin 2 → ℝ) ∧
        pM.comp (constHom (euclidPremanifold 0) Q (gLift2.toFun (0 : Fin 1 → ℝ))) =
          constHom (euclidPremanifold 0) M x₀ := by
      constructor
      · apply smoothHom_ext; intro _
        have h : pB.toFun (gLift2.toFun (0 : Fin 1 → ℝ)) = ![(0 : ℝ), 0] :=
          congr_fun (congr_arg SmoothHom.toFun hγ₂B) (0 : Fin 1 → ℝ)
        change pB.toFun (gLift2.toFun (0 : Fin 1 → ℝ)) = (0 : Fin 2 → ℝ)
        rw [h]; funext i; fin_cases i <;> rfl
      · apply smoothHom_ext; intro _
        exact congr_fun (congr_arg SmoothHom.toFun hγ₂M) (0 : Fin 1 → ℝ)
    have heq_hom : constHom (euclidPremanifold 0) Q (gLift2.toFun (0 : Fin 1 → ℝ)) =
        constHom (euclidPremanifold 0) Q q₀ :=
      (hu0_uniq _ hc2).trans (hu0_uniq _ hc1).symm
    exact congr_fun (congr_arg SmoothHom.toFun heq_hom) (0 : Fin 0 → ℝ)
  have hpBq₀ : pB.toFun q₀ = (0 : Fin 2 → ℝ) := by
    have h : pB.toFun q₀ = ![(0 : ℝ), 0] :=
      congr_fun (congr_arg SmoothHom.toFun hγ₁B) (0 : Fin 1 → ℝ)
    change pB.toFun q₀ = (0 : Fin 2 → ℝ)
    rw [h]; funext i; fin_cases i <;> rfl
  have hpMq₀ : pM.toFun q₀ = x₀ :=
    congr_fun (congr_arg SmoothHom.toFun hγ₁M) (0 : Fin 1 → ℝ)
  -- Pick a chart eQ of Q around q₀
  obtain ⟨d, eQ, hq₀Q, heQ⟩ := Q.localChart q₀
  let pBCoord : (Fin d → ℝ) → (Fin 2 → ℝ) := fun v => pB.toFun (eQ.symm v)
  let pMCoord : (Fin d → ℝ) → (Fin m → ℝ) := fun v => eM (pM.toFun (eQ.symm v))
  have hpBCoord_cd : ContDiffAt ℝ (⊤ : ℕ∞) pBCoord (eQ q₀) :=
    contDiffAt_coord_of_smoothHom pB eQ (OpenPartialHomeomorph.refl _) heQ
      (isChart_euclid_refl 2) hq₀Q (Set.mem_univ _)
  have hpMCoord_cd : ContDiffAt ℝ (⊤ : ℕ∞) pMCoord (eQ q₀) :=
    contDiffAt_coord_of_smoothHom pM eQ eM heQ heM hq₀Q (hpMq₀.symm ▸ hxM)
  let c₁ : ℝ → (Fin d → ℝ) := fun t => eQ (gLift1.toFun (fun _ => t))
  let c₂ : ℝ → (Fin d → ℝ) := fun t => eQ (gLift2.toFun (fun _ => t))
  have hc₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) c₁ 0 := by
    let g1Coord : (Fin 1 → ℝ) → (Fin d → ℝ) := fun v => eQ (gLift1.toFun v)
    have h : ContDiffAt ℝ (⊤ : ℕ∞) g1Coord (0 : Fin 1 → ℝ) :=
      contDiffAt_coord_of_smoothHom gLift1 (OpenPartialHomeomorph.refl _) eQ
        (isChart_euclid_refl 1) heQ (Set.mem_univ (0 : Fin 1 → ℝ)) hq₀Q
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun (t : ℝ) (_ : Fin 1) => t) := by
      rw [contDiff_pi]; intro _; exact contDiff_id
    exact ContDiffAt.comp (g := g1Coord) (f := fun (t : ℝ) (_ : Fin 1) => t) (0 : ℝ)
      h hlin.contDiffAt
  have hc₂_cd : ContDiffAt ℝ (⊤ : ℕ∞) c₂ 0 := by
    let g2Coord : (Fin 1 → ℝ) → (Fin d → ℝ) := fun v => eQ (gLift2.toFun v)
    have h : ContDiffAt ℝ (⊤ : ℕ∞) g2Coord (0 : Fin 1 → ℝ) :=
      contDiffAt_coord_of_smoothHom gLift2 (OpenPartialHomeomorph.refl _) eQ
        (isChart_euclid_refl 1) heQ (Set.mem_univ (0 : Fin 1 → ℝ)) (hq₀_eq.symm ▸ hq₀Q)
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun (t : ℝ) (_ : Fin 1) => t) := by
      rw [contDiff_pi]; intro _; exact contDiff_id
    exact ContDiffAt.comp (g := g2Coord) (f := fun (t : ℝ) (_ : Fin 1) => t) (0 : ℝ)
      h hlin.contDiffAt
  let v₁ : Fin d → ℝ := deriv c₁ 0
  let v₂ : Fin d → ℝ := deriv c₂ 0
  have hc₁0 : c₁ 0 = eQ q₀ := rfl
  have hc₂0 : c₂ 0 = eQ q₀ := by
    change eQ (gLift2.toFun (0 : Fin 1 → ℝ)) = eQ q₀
    rw [hq₀_eq]
  -- Compute DpBCoord(v₁) = ![1, 0], DpBCoord(v₂) = ![0, 1], DpMCoord(v₁) = 0, DpMCoord(v₂) = 0
  have hDpB_v1 : fderiv ℝ pBCoord (eQ q₀) v₁ = ![1, 0] := by
    have hd1 : HasDerivAt (pBCoord ∘ c₁) (fderiv ℝ pBCoord (eQ q₀) v₁) 0 :=
      ((hpBCoord_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hc₁_cd.differentiableAt (by simp)).hasDerivAt)
    have heq : pBCoord ∘ c₁ =ᶠ[nhds 0] (fun t : ℝ => ![t, 0]) := by
      have hopen : IsOpen ((fun t : ℝ => gLift1.toFun (fun _ => t)) ⁻¹' eQ.source) :=
        eQ.open_source.preimage
          (gLift1.continuous_toFun.comp (continuous_pi fun _ => continuous_id))
      filter_upwards [hopen.mem_nhds hq₀Q] with t ht
      change pB.toFun (eQ.symm (eQ (gLift1.toFun (fun _ => t)))) = ![t, 0]
      rw [eQ.left_inv ht]
      exact congr_fun (congr_arg SmoothHom.toFun hγ₁B) (fun _ => t)
    have hd2 : HasDerivAt (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) ![1, 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_id (0 : ℝ)
      · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2
  have hDpB_v2 : fderiv ℝ pBCoord (eQ q₀) v₂ = ![0, 1] := by
    have hd1 : HasDerivAt (pBCoord ∘ c₂) (fderiv ℝ pBCoord (eQ q₀) v₂) 0 := by
      have h : HasFDerivAt pBCoord (fderiv ℝ pBCoord (eQ q₀)) (c₂ 0) := by
        rw [hc₂0]; exact (hpBCoord_cd.differentiableAt (by simp)).hasFDerivAt
      exact h.comp_hasDerivAt 0 (hc₂_cd.differentiableAt (by simp)).hasDerivAt
    have heq : pBCoord ∘ c₂ =ᶠ[nhds 0] (fun t : ℝ => ![0, t]) := by
      have hopen : IsOpen ((fun t : ℝ => gLift2.toFun (fun _ => t)) ⁻¹' eQ.source) :=
        eQ.open_source.preimage
          (gLift2.continuous_toFun.comp (continuous_pi fun _ => continuous_id))
      have h0mem : (0 : ℝ) ∈ (fun t : ℝ => gLift2.toFun (fun _ => t)) ⁻¹' eQ.source := by
        change gLift2.toFun (0 : Fin 1 → ℝ) ∈ eQ.source
        rw [hq₀_eq]; exact hq₀Q
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      change pB.toFun (eQ.symm (eQ (gLift2.toFun (fun _ => t)))) = ![0, t]
      rw [eQ.left_inv ht]
      exact congr_fun (congr_arg SmoothHom.toFun hγ₂B) (fun _ => t)
    have hd2 : HasDerivAt (fun t : ℝ => (![0, t] : Fin 2 → ℝ)) ![0, 1] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · exact hasDerivAt_id (0 : ℝ)
    exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2
  have hDpM_v1 : fderiv ℝ pMCoord (eQ q₀) v₁ = 0 := by
    have hd1 : HasDerivAt (pMCoord ∘ c₁) (fderiv ℝ pMCoord (eQ q₀) v₁) 0 :=
      ((hpMCoord_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hc₁_cd.differentiableAt (by simp)).hasDerivAt)
    have heq : pMCoord ∘ c₁ =ᶠ[nhds 0] (fun _ : ℝ => eM x₀) := by
      have hopen : IsOpen ((fun t : ℝ => gLift1.toFun (fun _ => t)) ⁻¹' eQ.source) :=
        eQ.open_source.preimage
          (gLift1.continuous_toFun.comp (continuous_pi fun _ => continuous_id))
      filter_upwards [hopen.mem_nhds hq₀Q] with t ht
      change eM (pM.toFun (eQ.symm (eQ (gLift1.toFun (fun _ => t))))) = eM x₀
      rw [eQ.left_inv ht]
      exact congr_arg eM (congr_fun (congr_arg SmoothHom.toFun hγ₁M) (fun _ => t))
    exact (hd1.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 (eM x₀))
  have hDpM_v2 : fderiv ℝ pMCoord (eQ q₀) v₂ = 0 := by
    have hd1 : HasDerivAt (pMCoord ∘ c₂) (fderiv ℝ pMCoord (eQ q₀) v₂) 0 := by
      have h : HasFDerivAt pMCoord (fderiv ℝ pMCoord (eQ q₀)) (c₂ 0) := by
        rw [hc₂0]; exact (hpMCoord_cd.differentiableAt (by simp)).hasFDerivAt
      exact h.comp_hasDerivAt 0 (hc₂_cd.differentiableAt (by simp)).hasDerivAt
    have heq : pMCoord ∘ c₂ =ᶠ[nhds 0] (fun _ : ℝ => eM x₀) := by
      have hopen : IsOpen ((fun t : ℝ => gLift2.toFun (fun _ => t)) ⁻¹' eQ.source) :=
        eQ.open_source.preimage
          (gLift2.continuous_toFun.comp (continuous_pi fun _ => continuous_id))
      have h0mem : (0 : ℝ) ∈ (fun t : ℝ => gLift2.toFun (fun _ => t)) ⁻¹' eQ.source := by
        change gLift2.toFun (0 : Fin 1 → ℝ) ∈ eQ.source
        rw [hq₀_eq]; exact hq₀Q
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      change eM (pM.toFun (eQ.symm (eQ (gLift2.toFun (fun _ => t))))) = eM x₀
      rw [eQ.left_inv ht]
      exact congr_arg eM (congr_fun (congr_arg SmoothHom.toFun hγ₂M) (fun _ => t))
    exact (hd1.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 (eM x₀))
  -- Build F(z) = pBCoord(eQ q₀ + L z) with DF(0) = id and invert via ContDiffAt.to_localInverse!
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).smulRight v₁ +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).smulRight v₂
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z => pBCoord (eQ q₀ + L z)
  have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F 0 := by
    have haff : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => eQ q₀ + L z) 0 :=
      contDiffAt_const.add L.contDiff.contDiffAt
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) pBCoord (eQ q₀ + L 0) := by simpa using hpBCoord_cd
    exact ContDiffAt.comp (g := pBCoord) (f := fun z => eQ q₀ + L z) (0 : Fin 2 → ℝ) hp haff
  have hF_fd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ) :
      (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have haff : HasFDerivAt (fun z => eQ q₀ + L z) L 0 :=
      L.hasFDerivAt.const_add (eQ q₀)
    have hp : HasFDerivAt pBCoord (fderiv ℝ pBCoord (eQ q₀)) (eQ q₀ + L 0) := by
      simpa using (hpBCoord_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hp.comp 0 haff
    have hD_eq : (fderiv ℝ pBCoord (eQ q₀)).comp L =
        (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := by
      ext1 z
      funext i
      simp only [L, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        map_add, map_smul, hDpB_v1, hDpB_v2]
      fin_cases i <;> simp
    exact hD_eq ▸ hcomp
  have hF0 : F 0 = 0 := by
    change (pB.toFun (eQ.symm (eQ q₀ + L 0)) : Fin 2 → ℝ) = (0 : Fin 2 → ℝ)
    rw [map_zero, add_zero, eQ.left_inv hq₀Q, hpBq₀]
  let F_inv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := hF_cd.localInverse hF_fd (by simp)
  have hFinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) F_inv 0 := by
    have h := hF_cd.to_localInverse hF_fd (by simp)
    rwa [hF0] at h
  have hF_strict : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ) :
      (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have hs := hF_cd.hasStrictFDerivAt (by simp)
    rwa [hF_fd.fderiv] at hs
  have hFinv0 : F_inv 0 = 0 := by
    have h := hF_strict.localInverse_apply_image
    rwa [hF0] at h
  have hFinv_right : ∀ᶠ z in nhds (0 : Fin 2 → ℝ), F (F_inv z) = z := by
    have h := hF_strict.eventually_right_inverse
    rwa [hF0] at h
  have hFinv_fd : HasFDerivAt F_inv (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
    have hs := hF_strict.to_localInverse
    rw [hF0] at hs
    exact hs.hasFDerivAt
  -- Diagonal curve η(t) = pMCoord(eQ q₀ + L(F_inv(![t, t])))
  let diag : ℝ → (Fin 2 → ℝ) := fun t _ => t
  let σ_diag : ℝ → (Fin d → ℝ) := fun t => eQ q₀ + L (F_inv (diag t))
  let η : ℝ → (Fin m → ℝ) := fun t => pMCoord (σ_diag t)
  have hdiag_cd : ContDiff ℝ (⊤ : ℕ∞) diag := by
    rw [contDiff_pi]; intro _; exact contDiff_id
  have hσ_cd : ContDiffAt ℝ (⊤ : ℕ∞) σ_diag 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (hFinv_cd.comp 0 hdiag_cd.contDiffAt))
  have hσ0 : σ_diag 0 = eQ q₀ := by
    simp only [σ_diag, show diag 0 = 0 by rfl, hFinv0, map_zero, add_zero]
  have hη_cd : ContDiffAt ℝ (⊤ : ℕ∞) η 0 := by
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) pMCoord (σ_diag 0) := by rwa [hσ0]
    exact hp.comp 0 hσ_cd
  have hη0 : η 0 = eM x₀ := by
    simp only [η, hσ0, pMCoord, eQ.left_inv hq₀Q, hpMq₀]
  have hη_deriv0 : HasDerivAt η 0 0 := by
    have hdiag_d : HasDerivAt diag (fun _ => (1 : ℝ)) 0 := by
      rw [hasDerivAt_pi]; intro _; exact hasDerivAt_id 0
    have h1 : HasFDerivAt F_inv (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (diag 0) := hFinv_fd
    have hFi_d := h1.comp_hasDerivAt 0 hdiag_d
    have hσ_d := (L.hasFDerivAt.comp_hasDerivAt 0 hFi_d).const_add (eQ q₀)
    have hp_d : HasFDerivAt pMCoord (fderiv ℝ pMCoord (eQ q₀)) (σ_diag 0) := by
      rw [hσ0]; exact (hpMCoord_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hp_d.comp_hasDerivAt 0 hσ_d
    have hzero : fderiv ℝ pMCoord (eQ q₀) (L (fun _ => (1 : ℝ))) = 0 := by
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, one_smul, map_add, hDpM_v1, hDpM_v2, add_zero]
    simp only [ContinuousLinearMap.id_apply, hzero] at hcomp
    exact hcomp
  -- Define Φ(v) = α (fCoord v - eN (f x₀))
  let Φ : (Fin m → ℝ) → ℝ := fun v => α (fCoord v - eN (f.toFun x₀))
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ (eM x₀) :=
    α.contDiff.contDiffAt.comp _
      ((contDiffAt_coord_of_smoothHom f eM eN heM heN hxM hfxN).sub contDiffAt_const)
  have hΦ_fd0 : fderiv ℝ Φ (eM x₀) = 0 := by
    have hf_d : HasFDerivAt fCoord A (eM x₀) :=
      ((contDiffAt_coord_of_smoothHom f eM eN heM heN hxM hfxN).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : HasFDerivAt Φ (α.comp A) (eM x₀) :=
      α.hasFDerivAt.comp (eM x₀) (hf_d.sub_const (eN (f.toFun x₀)))
    have h0 : α.comp A = 0 := by ext v; exact hα_zero v
    rw [h1.fderiv, h0]
  -- Show Φ (η t) = c * ρ (t ^ 2) eventually near t = 0!
  have hev_eq : (Φ ∘ η) =ᶠ[nhds (0 : ℝ)] (fun t : ℝ => c * ρ (t ^ 2)) := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), F (F_inv (diag t)) = diag t :=
      hdiag_cd.continuous.continuousAt.eventually hFinv_right
    have h2 : ∀ᶠ t in nhds (0 : ℝ), σ_diag t ∈ eQ.target :=
      hσ_cd.continuousAt.preimage_mem_nhds (eQ.open_target.mem_nhds (hσ0 ▸ eQ.map_source hq₀Q))
    have h3 : ∀ᶠ t in nhds (0 : ℝ), pM.toFun (eQ.symm (σ_diag t)) ∈ eM.source := by
      have hc : ContinuousAt (fun t => pM.toFun (eQ.symm (σ_diag t))) 0 :=
        pM.continuous_toFun.continuousAt.comp
          ((eQ.continuousAt_symm (hσ0 ▸ eQ.map_source hq₀Q)).comp hσ_cd.continuousAt)
      have h0m : pM.toFun (eQ.symm (σ_diag 0)) ∈ eM.source := by
        rw [hσ0, eQ.left_inv hq₀Q, hpMq₀]; exact hxM
      exact hc.preimage_mem_nhds (eM.open_source.mem_nhds h0m)
    filter_upwards [h1, h2, h3] with t ht1 _ ht3
    have hpb_t : g.toFun (pB.toFun (eQ.symm (σ_diag t))) =
        f.toFun (pM.toFun (eQ.symm (σ_diag t))) :=
      congr_fun (congr_arg SmoothHom.toFun hpb_comm) (eQ.symm (σ_diag t))
    have hpB_t : pB.toFun (eQ.symm (σ_diag t)) = diag t := ht1
    rw [hpB_t] at hpb_t
    have hfη : fCoord (η t) = gChart (diag t) := by
      simp only [fCoord, η, pMCoord, Function.comp_apply, eM.left_inv ht3, ← hpb_t, g, gFun,
        eN.right_inv (hgChart_mem (diag t))]
    simp only [Function.comp_apply, Φ, hfη, gChart, add_sub_cancel_left, map_smul, smul_eq_mul,
      c, diag, sq, mul_comm]
  -- Compare deriv (Φ ∘ η) t / t as t → 0 along nhdsWithin 0 {0}ᶜ!
  have hRHS_tendsto : Filter.Tendsto (fun t : ℝ => t⁻¹ * deriv (Φ ∘ η) t)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * c)) := by
    have hderiv_rhs : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => c * ρ (s ^ 2)) (c * (deriv ρ (t ^ 2) * (2 * t))) t := by
      intro t
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hρ_at : HasDerivAt ρ (deriv ρ (t ^ 2)) (t ^ 2) :=
        (hρ_cd.differentiable (by simp) (t ^ 2)).hasDerivAt
      have hcomp : HasDerivAt (ρ ∘ fun s : ℝ => s ^ 2) (deriv ρ (t ^ 2) * (2 * t)) t :=
        HasDerivAt.comp (h := fun s : ℝ => s ^ 2) (h₂ := ρ) t hρ_at hsq
      exact hcomp.const_mul c
    have hev_deriv : deriv (Φ ∘ η) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => c * (deriv ρ (t ^ 2) * (2 * t))) :=
      (hev_eq.deriv).trans (Filter.Eventually.of_forall fun t => (hderiv_rhs t).deriv)
    have hev_div : (fun t : ℝ => t⁻¹ * deriv (Φ ∘ η) t) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t : ℝ => 2 * c * deriv ρ (t ^ 2)) := by
      filter_upwards [nhdsWithin_le_nhds hev_deriv, self_mem_nhdsWithin] with t ht hne
      rw [ht]
      have ht0 : t ≠ 0 := hne
      field_simp [ht0]
    have hcont_dρ : ContinuousAt (fun t : ℝ => 2 * c * deriv ρ (t ^ 2)) 0 := by
      have h1 : Continuous (deriv ρ) := hρ_cd.continuous_deriv (by simp)
      exact continuousAt_const.mul (h1.continuousAt.comp (continuous_pow 2).continuousAt)
    have hlim : Filter.Tendsto (fun t : ℝ => 2 * c * deriv ρ (t ^ 2))
        (nhdsWithin 0 {0}ᶜ) (nhds (2 * c)) := by
      have hl : Filter.Tendsto (fun t : ℝ => 2 * c * deriv ρ (t ^ 2))
          (nhdsWithin 0 {0}ᶜ) (nhds (2 * c * deriv ρ ((0 : ℝ) ^ 2))) :=
        hcont_dρ.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : 2 * c * deriv ρ ((0 : ℝ) ^ 2) = 2 * c := by
        rw [zero_pow (by norm_num), hρ_deriv0.deriv, mul_one]
      rwa [h0] at hl
    exact hlim.congr' hev_div.symm
  have hLHS_tendsto : Filter.Tendsto (fun t : ℝ => t⁻¹ * deriv (Φ ∘ η) t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hΦ_c1 : ContDiffAt ℝ 1 Φ (eM x₀) := hΦ_cd.of_le (by simp)
    have hη_c2 : ContDiffAt ℝ 2 η 0 := hη_cd.of_le (by decide)
    -- deriv (Φ ∘ η) t = fderiv ℝ Φ (η t) (deriv η t) near 0
    have hev_chain : ∀ᶠ t in nhds (0 : ℝ),
        deriv (Φ ∘ η) t = fderiv ℝ Φ (η t) (deriv η t) := by
      have h1 : ∀ᶠ x in nhds (eM x₀), DifferentiableAt ℝ Φ x := by
        filter_upwards [hΦ_c1.eventually (by decide)] with x hx
        exact hx.differentiableAt (by simp)
      have h2 : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ η t := by
        filter_upwards [hη_c2.eventually (by decide)] with t ht
        exact ht.differentiableAt (by simp)
      filter_upwards [hη_cd.continuousAt.eventually (hη0 ▸ h1), h2] with t ht1 ht2
      exact (ht1.hasFDerivAt.comp_hasDerivAt t ht2.hasDerivAt).deriv
    have hfd_lim : Filter.Tendsto (fun t : ℝ => fderiv ℝ Φ (η t))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fderiv ℝ Φ) (η 0) := by
        rw [hη0]; exact hΦ_c1.continuousAt_fderiv (by simp)
      have hl : Filter.Tendsto (fun t : ℝ => fderiv ℝ Φ (η t))
          (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Φ (η 0))) :=
        (hc.comp hη_cd.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hη0, hΦ_fd0] at hl
    have hdη_diff : DifferentiableAt ℝ (deriv η) 0 := by
      have h1 : ContDiffAt ℝ 1 (deriv η) 0 := by
        have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ η) 0 :=
          hη_c2.fderiv_right (m := (1 : ℕ)) (by norm_num)
        have heq : deriv η = fun t => fderiv ℝ η t 1 := by
          funext t
          by_cases hd : DifferentiableAt ℝ η t
          · exact (hd.hasFDerivAt.hasDerivAt).deriv
          · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]
            simp
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ (Fin m → ℝ) (1 : ℝ)).contDiff.contDiffAt.comp _ hfd_cd
      exact h1.differentiableAt (by simp)
    have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ • deriv η t)
        (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv η) 0)) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hdη_diff.hasDerivAt
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope, vsub_eq_sub, hη_deriv0.deriv]
    have hprod_lim : Filter.Tendsto (fun t : ℝ => fderiv ℝ Φ (η t) (t⁻¹ • deriv η t))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hbilin := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℝ)).continuous
      have hcomp := (hbilin.tendsto ((0 : (Fin m → ℝ) →L[ℝ] ℝ), deriv (deriv η) 0)).comp
        (hfd_lim.prodMk_nhds hslope)
      have h0 : ((0 : (Fin m → ℝ) →L[ℝ] ℝ) (deriv (deriv η) 0)) = 0 := rfl
      rw [h0] at hcomp
      exact hcomp
    refine hprod_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev_chain] with t ht
    rw [ht, map_smul, smul_eq_mul]
  have hnebot : (nhdsWithin (0 : ℝ) {0}ᶜ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε =>
      ⟨ε / 2, ne_of_gt (half_pos hε), by
        simp [Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε]⟩)
  have h0_eq : (0 : ℝ) = 2 * c := tendsto_nhds_unique hLHS_tendsto hRHS_tendsto
  exact hc_ne (by linarith)

/-! ### Section 8: Assembling All Parts of `main` -/

lemma isStrongUnivRegEpi_iff_surjSubmersion (P : SmoothPremanifold → Prop)
    (hP0 : P (euclidPremanifold 0))
    (hP1 : P (euclidPremanifold 1))
    (hP2 : P (euclidPremanifold 2))
    (hP_pb : ∀ {B M N : SmoothPremanifold} (g : SmoothHom B N) (f : SmoothHom M N)
      (hf : IsSubmersion f), P B → P M → P (submersionPullback g f hf))
    (hP_regEpi_surj : ∀ {M N : SmoothPremanifold} (f : SmoothHom M N),
      P M → P N → IsRegularEpiIn P f → Function.Surjective f.toFun)
    {M N : SmoothPremanifold} (hPM : P M) (hPN : P N) (f : SmoothHom M N) :
    IsStrongUnivRegEpiIn P f ↔ IsSurjectiveSubmersion f := by
  constructor
  · intro hstrong
    have hsub : IsSubmersion f :=
      isSubmersion_of_pullbacks_exist P hP0 hP1 f fun g => by
        obtain ⟨Q, _, pB, pM, hpb, _⟩ := hstrong (euclidPremanifold 2) hP2 g
        exact ⟨Q, pB, pM, hpb⟩
    have hsurj : Function.Surjective f.toFun := by
      obtain ⟨Q, hPQ, pB, pM, hpb, hreg⟩ := hstrong N hPN (SmoothHom.id N)
      have hpB_surj : Function.Surjective pB.toFun := hP_regEpi_surj pB hPQ hPN hreg
      intro y
      obtain ⟨q, hq⟩ := hpB_surj y
      refine ⟨pM.toFun q, ?_⟩
      have h := congr_fun (congr_arg SmoothHom.toFun hpb.1) q
      change pB.toFun q = f.toFun (pM.toFun q) at h
      rw [← h, hq]
    exact ⟨hsurj, hsub⟩
  · intro hf B hPB g
    let Q := submersionPullback g f hf.2
    let pB := submersionPullbackFst g f hf.2
    let pM := submersionPullbackSnd g f hf.2
    have hPQ : P Q := hP_pb g f hf.2 hPB hPM
    have hpB_surj : Function.Surjective pB.toFun := by
      intro b
      obtain ⟨x, hx⟩ := hf.1 (g.toFun b)
      exact ⟨⟨(b, x), hx.symm⟩, rfl⟩
    have hpB_sub : IsSubmersion pB := isSubmersion_submersionPullbackFst g f hf.2
    exact ⟨Q, hPQ, pB, pM, isPullbackIn_submersionPullback P g f hf.2,
      isRegularEpiIn_of_isSurjectiveSubmersion P hP_pb hPQ pB ⟨hpB_surj, hpB_sub⟩⟩

theorem full_solution :
    (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
      IsStrongUnivRegEpiIn (fun _ => True) f ↔ IsSurjectiveSubmersion f) ∧
    (∀ (M N : SmoothPremanifold), IsSmoothManifold M → IsSmoothManifold N →
      ∀ (f : SmoothHom M N),
        IsStrongUnivRegEpiIn IsSmoothManifold f ↔ IsSurjectiveSubmersion f) ∧
    (∃ (M N : SmoothPremanifold) (f : SmoothHom M N),
      IsSmoothManifold M ∧ IsSmoothManifold N ∧
      IsWeakUnivRegEpiIn (fun _ => True) f ∧
      IsWeakUnivRegEpiIn IsSmoothManifold f ∧
      ¬ IsSubmersion f) ∧
    ((∀ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsSmoothManifold A → IsSmoothManifold M →
        IsRegularMonoIn IsSmoothManifold f → IsClosed (Set.range f.toFun)) ∧
     (∀ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsOpenSmoothEmbedding f → IsRegularMonoIn (fun _ => True) f) ∧
     (∃ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsSmoothManifold A ∧ IsSmoothManifold M ∧
        IsRegularMonoIn (fun _ => True) f ∧ ¬ IsRegularMonoIn IsSmoothManifold f)) ∧
    ((∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsRegularEpiIn (fun _ => True) f → Function.Surjective f.toFun) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M → IsSmoothManifold N →
        IsRegularEpiIn IsSmoothManifold f → Function.Surjective f.toFun) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSurjectiveSubmersion f → IsRegularEpiIn (fun _ => True) f) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M → IsSmoothManifold N →
        IsSurjectiveSubmersion f → IsRegularEpiIn IsSmoothManifold f) ∧
     (∃ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M ∧ IsSmoothManifold N ∧
        IsRegularEpiIn (fun _ => True) f ∧ IsRegularEpiIn IsSmoothManifold f ∧
        ¬ IsSubmersion f)) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro M N f
    exact isStrongUnivRegEpi_iff_surjSubmersion (fun _ => True) trivial trivial trivial
      (fun _ _ _ _ _ => trivial) (fun g _ _ hreg => surjective_of_isRegularEpi_preman g hreg)
      trivial trivial f
  · intro M N hM hN f
    exact isStrongUnivRegEpi_iff_surjSubmersion IsSmoothManifold
      (isSmoothManifold_euclid 0) (isSmoothManifold_euclid 1) (isSmoothManifold_euclid 2)
      (fun g h hh hB hM' => isSmoothManifold_submersionPullback hB hM' g h hh)
      (fun g _ hN' hreg => surjective_of_isRegularEpi_man hN' g hreg)
      hM hN f
  · exact ⟨euclidPremanifold 2, euclidPremanifold 1, counterexampleHom,
      isSmoothManifold_euclid 2, isSmoothManifold_euclid 1,
      isWeakUnivRegEpi_of_split counterexampleHom counterexampleSec counterexampleHom_comp_sec,
      isWeakUnivRegEpi_of_split counterexampleHom counterexampleSec counterexampleHom_comp_sec,
      not_isSubmersion_counterexampleHom⟩
  · intro A M f _ _ hreg
    exact isClosed_range_of_isRegularMono_man f hreg
  · intro A M f hf
    exact isRegularMono_preman_of_isOpenSmoothEmbedding f hf
  · exact unitInterval_separates_regularMono
  · intro M N f hreg
    exact surjective_of_isRegularEpi_preman f hreg
  · intro M N f _ hN hreg
    exact surjective_of_isRegularEpi_man hN f hreg
  · intro M N f hf
    exact isRegularEpiIn_of_isSurjectiveSubmersion (fun _ => True)
      (fun _ _ _ _ _ => trivial) trivial f hf
  · intro M N f hM _ hf
    exact isRegularEpiIn_of_isSurjectiveSubmersion IsSmoothManifold
      (fun g h hh hB hM' => isSmoothManifold_submersionPullback hB hM' g h hh) hM f hf
  · exact ⟨euclidPremanifold 2, euclidPremanifold 1, counterexampleHom,
      isSmoothManifold_euclid 2, isSmoothManifold_euclid 1,
      isRegularEpi_of_split trivial counterexampleHom counterexampleSec counterexampleHom_comp_sec,
      isRegularEpi_of_split (isSmoothManifold_euclid 2) counterexampleHom counterexampleSec
        counterexampleHom_comp_sec,
      not_isSubmersion_counterexampleHom⟩

end OMA.P_mo_259652

theorem OMA.solution : type_of% @OMA.S_mo_259652.main :=
  OMA.P_mo_259652.full_solution
