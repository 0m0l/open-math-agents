import OMAStatements.S_mo_110052
import Mathlib
-- Credit: @pankajarm

namespace OMA.X261w2A
open Set OMA.S_mo_110052

theorem img_open {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    (q : M → Z) (hcl : IsClosedMap q) (hsurj : Function.Surjective q)
    (S : Set Z) (hS : IsOpen S) (hinj : ∀ a b, q a ∈ S → q a = q b → a = b)
    (G : Set M) (hG : IsOpen G) (hGS : G ⊆ q ⁻¹' S) : IsOpen (q '' G) := by
  have : q '' G = S ∩ (q '' Gᶜ)ᶜ := by
    ext y; constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨hGS hg, ?_⟩
      rintro ⟨m, hm, hmq⟩
      have := hinj g m (hGS hg) hmq.symm
      subst this
      exact hm hg
    · rintro ⟨hy, hy2⟩
      obtain ⟨m, rfl⟩ := hsurj y
      refine ⟨m, ?_, rfl⟩
      by_contra hm
      exact hy2 ⟨m, hm, rfl⟩
  rw [this]
  exact hS.inter (hcl _ hG.isClosed_compl).isOpen_compl

theorem section_exists {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    (q : M → Z) (hq : Continuous q) (hcl : IsClosedMap q) (hsurj : Function.Surjective q)
    (S : Set Z) (hinj : ∀ a b, q a ∈ S → q a = q b → a = b) :
    ∃ σ : S → M, Continuous σ ∧ ∀ w, q (σ w) = w.val := by
  have hbij : Function.Bijective (S.restrictPreimage q) := by
    refine ⟨?_, Set.restrictPreimage_surjective _ hsurj⟩
    intro a b hab
    exact Subtype.ext (hinj _ _ a.2 (congrArg Subtype.val hab))
  let Ψ := Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective _ hbij)
    hq.restrictPreimage (hcl.restrictPreimage S)
  refine ⟨fun w => (Ψ.symm w).val, continuous_subtype_val.comp Ψ.symm.continuous, ?_⟩
  intro w
  have := congrArg Subtype.val (Ψ.apply_symm_apply w)
  exact this

theorem part1 {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z] [T2Space Z]
    (hA : ∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ W D : Set M, Collar W D ∧ x ∈ interior W ∧ x ∉ D ∧ W ⊆ O ∧ D ⊆ O)
    (hB : ∀ W D : Set M, Collar W D → Ball W)
    (q : M → Z) (hq : Continuous q) (hcl : IsClosedMap q) (hsurj : Function.Surjective q)
    (p : Z) (U : Set Z) (hU : IsOpen U) (hpU : p ∈ U) (hsimp : SimpleOver q (U \ {p}))
    (hnc : ¬ Cellular (q ⁻¹' {p})) (h : Z ≃ₜ Z) (hhp : h p ∈ U) : h p = p := by
  by_contra hne
  apply hnc
  intro O hO hKO
  set S := U \ {p} with hSdef
  have hSo : IsOpen S := hU.sdiff isClosed_singleton
  have hinj : ∀ a b, q a ∈ S → q a = q b → a = b := fun a b ha hab => hsimp a b ha hab
  obtain ⟨σ, hσc, hσ⟩ := section_exists q hq hcl hsurj S hinj
  set V := (q '' Oᶜ)ᶜ with hV
  have hVo : IsOpen V := (hcl _ hO.isClosed_compl).isOpen_compl
  have hpV : p ∈ V := by
    rintro ⟨m, hm, hmp⟩; exact hm (hKO hmp)
  have hqV : q ⁻¹' V ⊆ O := by
    intro m hm; by_contra hmO; exact hm ⟨m, hmO, rfl⟩
  set N := S ∩ h.symm ⁻¹' (U ∩ V) with hN
  have hNo : IsOpen N := hSo.inter ((hU.inter hVo).preimage h.symm.continuous)
  obtain ⟨x, hx⟩ := hsurj (h p)
  have hzS : h p ∈ S := ⟨hhp, hne⟩
  have hxN : q x ∈ N := by
    rw [hx]; refine ⟨hzS, ?_⟩
    show h.symm (h p) ∈ U ∩ V
    rw [h.symm_apply_apply]; exact ⟨hpU, hpV⟩
  obtain ⟨W, D, hcol, hxW, hxD, hWN, hDN⟩ := hA x (q ⁻¹' N) (hNo.preimage hq) hxN
  obtain ⟨hWc, hDo, hWD, e, he⟩ := hcol
  have hNS : N ⊆ S := inter_subset_left
  have imgO : ∀ G : Set M, IsOpen G → G ⊆ q ⁻¹' N → IsOpen (q '' G) := fun G hG hGN =>
    img_open q hcl hsurj S hSo hinj G hG (fun m hm => hNS (hGN hm))
  set W' : Set M := {m | h (q m) ∈ q '' W} with hW'
  set D' : Set M := {m | h (q m) ∈ q '' D} with hD'
  have hW'c : IsClosed W' := (hcl _ hWc).preimage (h.continuous.comp hq)
  have hD'o : IsOpen D' := (imgO D hDo hDN).preimage (h.continuous.comp hq)
  have hintW : ∀ m, h (q m) ∈ q '' interior W → m ∈ interior W' := by
    intro m hm
    have hG : IsOpen {m | h (q m) ∈ q '' interior W} :=
      (imgO _ isOpen_interior (fun y hy => hWN (interior_subset hy))).preimage
        (h.continuous.comp hq)
    refine interior_maximal ?_ hG hm
    intro y hy
    exact image_mono interior_subset hy
  have hDS : ∀ y : D', h (q y.val) ∈ S := by
    intro y; obtain ⟨d, hd, hdq⟩ := y.2; rw [← hdq]; exact hNS (hDN hd)
  have hφD : ∀ y : D', σ ⟨h (q y.val), hDS y⟩ ∈ D := by
    intro y; obtain ⟨d, hd, hdq⟩ := y.2
    have h1 : q (σ ⟨h (q y.val), hDS y⟩) = q d := by rw [hσ]; exact hdq.symm
    have := hinj d _ (hNS (hDN hd)) h1.symm
    rw [← this]; exact hd
  have hinvS : ∀ d : D, h.symm (q d.val) ∈ S := by
    intro d
    have h1 := hDN d.2
    refine ⟨h1.2.1, ?_⟩
    intro heq
    have heq' : h.symm (q d.val) = p := heq
    have h2 : q d.val = q x := by rw [hx, ← heq', h.apply_symm_apply]
    have h3 := hinj x d.val (by rw [hx]; exact hzS) h2.symm
    exact hxD (h3 ▸ d.2)
  have hinvD : ∀ d : D, σ ⟨h.symm (q d.val), hinvS d⟩ ∈ D' := by
    intro d
    show h (q (σ _)) ∈ q '' D
    rw [hσ]; simp only [h.apply_symm_apply]; exact ⟨d.val, d.2, rfl⟩
  have hyS : ∀ y : D', q y.val ∈ S := by
    intro y
    have := hinvS ⟨_, hφD y⟩
    simp only [hσ, h.symm_apply_apply] at this
    exact this
  let φ : D' ≃ₜ D :=
    { toFun := fun y => ⟨σ ⟨h (q y.val), hDS y⟩, hφD y⟩
      invFun := fun d => ⟨σ ⟨h.symm (q d.val), hinvS d⟩, hinvD d⟩
      left_inv := by
        intro y
        apply Subtype.ext
        refine (hinj y.val _ (hyS y) ?_).symm
        simp only [hσ, h.symm_apply_apply]
      right_inv := by
        intro d
        apply Subtype.ext
        refine (hinj d.val _ (hNS (hDN d.2)) ?_).symm
        simp only [hσ, h.apply_symm_apply]
      continuous_toFun :=
        (hσc.comp ((h.continuous.comp (hq.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (hσc.comp ((h.symm.continuous.comp (hq.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _ }
  have hcol' : Collar W' D' := by
    refine ⟨hW'c, hD'o, ?_, φ.trans e, ?_⟩
    · intro m hm
      obtain ⟨w, hw, hwq⟩ := hm
      rcases hWD w hw with hwD | hwI
      · exact Or.inl ⟨w, hwD, hwq⟩
      · exact Or.inr (hintW m ⟨w, hwI, hwq⟩)
    · intro y
      rw [Homeomorph.trans_apply, ← he (φ y)]
      show h (q y.val) ∈ q '' W ↔ σ ⟨h (q y.val), hDS y⟩ ∈ W
      constructor
      · rintro ⟨w, hw, hwq⟩
        have := hinj (σ ⟨h (q y.val), hDS y⟩) w (by rw [hσ]; exact hDS y) (by rw [hσ, hwq])
        rw [this]; exact hw
      · intro ha
        exact ⟨_, ha, hσ _⟩
  refine ⟨W', ?_, ?_, hB W' D' hcol'⟩
  · intro m hm
    have hm' : q m = p := hm
    exact hintW m ⟨x, hxW, by rw [hm', hx]⟩
  · intro m hm
    obtain ⟨w, hw, hwq⟩ := hm
    have h1 := (hWN hw).2.2
    rw [hwq, h.symm_apply_apply] at h1
    exact hqV h1

theorem part2 {Z : Type} [TopologicalSpace Z] (p : Z) (U : Set Z) (hU : IsOpen U)
    (hpU : p ∈ U) [T2Space Z]
    (P1 : ∀ h : Z ≃ₜ Z, h p ∈ U → h p = p) (I : Type) [TopologicalSpace I]
    [PreconnectedSpace I] (h : I → Z ≃ₜ Z) (hc : Continuous (fun i => h i p)) (i : I)
    (hi : h i p = p) (j : I) : h j p = p := by
  have hcl : IsClopen {k | h k p = p} := by
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    have : {k | h k p = p} = (fun k => h k p) ⁻¹' U := by
      ext k; constructor
      · intro hk
        have hk' : h k p = p := hk
        show h k p ∈ U
        rw [hk']; exact hpU
      · intro hk; exact P1 (h k) hk
    rw [this]; exact hU.preimage hc
  have := hcl.eq_univ ⟨i, hi⟩
  have hj : j ∈ {k | h k p = p} := this ▸ mem_univ j
  exact hj

theorem all : ∀ (M Z : Type) [TopologicalSpace M] [TopologicalSpace Z] [T2Space Z],
    (∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ W D : Set M, Collar W D ∧ x ∈ interior W ∧ x ∉ D ∧ W ⊆ O ∧ D ⊆ O) →
    (∀ W D : Set M, Collar W D → Ball W) →
    ∀ (q : M → Z), Continuous q → IsClosedMap q → Function.Surjective q →
    ∀ (p : Z) (U : Set Z), IsOpen U → p ∈ U → SimpleOver q (U \ {p}) →
    ¬ Cellular (q ⁻¹' {p}) →
    (∀ h : Z ≃ₜ Z, h p ∈ U → h p = p) ∧
    (∀ (I : Type) [TopologicalSpace I] [PreconnectedSpace I]
      (h : I → Z ≃ₜ Z), Continuous (fun i => h i p) →
      ∀ i, h i p = p → ∀ j, h j p = p) := by
  intro M Z _ _ _ hA hB q hq hcl hsurj p U hU hpU hsimp hnc
  have P1 := fun h => part1 hA hB q hq hcl hsurj p U hU hpU hsimp hnc h
  exact ⟨P1, fun I _ _ h hc i hi j => part2 p U hU hpU P1 I h hc i hi j⟩

end OMA.X261w2A

theorem OMA.solution : type_of% @OMA.S_mo_110052.main := OMA.X261w2A.all
