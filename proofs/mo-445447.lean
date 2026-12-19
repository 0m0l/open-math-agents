import OMAStatements.S_mo_445447
import Mathlib

namespace OMA.W3009.M445447

open AlgebraicGeometry CategoryTheory Set TopologicalSpace OMA.S_mo_445447
open scoped AlgebraicGeometry

universe u

lemma modules_iso {X : Scheme.{u}} (M N : X.Modules) (e : inDegreeZero M ≅ inDegreeZero N) :
    Nonempty (M ≅ N) := by
  let _ : HasDerivedCategory X.Modules := HasDerivedCategory.standard _
  have e' : (DerivedCategory.singleFunctor X.Modules 0).obj M ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj N :=
    (DerivedCategory.Bounded.ι (C := X.Modules)).mapIso e
  exact ⟨(DerivedCategory.singleFunctor X.Modules 0).preimageIso e'⟩

lemma sub_iff {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    Subsingleton Γ(M, U) ↔ Subsingleton Γ(N, U) :=
  ((forget AddCommGrpCat).mapIso
    (((Scheme.Modules.toPresheaf X).mapIso e).app (Opposite.op U))).toEquiv.subsingleton_congr

lemma sub_iff_empty {C X : Scheme.{u}} (g : C ⟶ X) (U : X.Opens) :
    Subsingleton Γ(pushedStructure g, U) ↔ g ⁻¹ᵁ U = ⊥ := by
  show Subsingleton Γ(C, g ⁻¹ᵁ U) ↔ _
  constructor
  · intro h
    by_contra hne
    have : Nonempty (g ⁻¹ᵁ U) :=
      ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne).to_subtype
    exact not_subsingleton Γ(C, g ⁻¹ᵁ U) h
  · intro h
    rw [h]
    infer_instance

lemma range_sub {C D X : Scheme.{u}} (g : C ⟶ X) (h : D ⟶ X)
    (e : pushedStructure g ≅ pushedStructure h) (hh : IsClosed (range h)) :
    range g ⊆ range h := by
  rintro _ ⟨c, rfl⟩
  by_contra hc
  let V : X.Opens := ⟨(range h)ᶜ, hh.isOpen_compl⟩
  have h1 : h ⁻¹ᵁ V = ⊥ := by
    ext d
    simp only [TopologicalSpace.Opens.coe_bot, mem_empty_iff_false, iff_false]
    intro hd
    exact hd ⟨d, rfl⟩
  have h2 := (sub_iff_empty g V).mp ((sub_iff e V).mpr ((sub_iff_empty h V).mpr h1))
  have h3 : c ∈ g ⁻¹ᵁ V := hc
  rw [h2] at h3
  exact h3

lemma inj_off {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) (hx : IsClosed ({x} : Set X))
    (away : IsIso (f ∣_ (⟨{x}ᶜ, hx.isOpen_compl⟩ : X.Opens))) {y₁ y₂ : Y}
    (h₁ : f y₁ ≠ x) (h₂ : f y₂ ≠ x) (h : f y₁ = f y₂) : y₁ = y₂ := by
  let U : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hinj := (f ∣_ U).isOpenEmbedding.injective
  have m₁ : y₁ ∈ f ⁻¹ᵁ U := h₁
  have m₂ : y₂ ∈ f ⁻¹ᵁ U := h₂
  have e := @hinj ⟨y₁, m₁⟩ ⟨y₂, m₂⟩ (Subtype.ext
    ((morphismRestrict_base_coe f U ⟨y₁, m₁⟩).trans (h.trans
      (morphismRestrict_base_coe f U ⟨y₂, m₂⟩).symm)))
  exact congrArg Subtype.val e

lemma range_sub_closure {X Y C : Scheme.{u}} (f : Y ⟶ X) (x : X) (hx : IsClosed ({x} : Set X))
    (i : C ⟶ Y) (hi : IsClosedImmersion i) (E₁ : Set Y) (hm : MeetsOnly f x i E₁)
    (hdim : ∀ Z ∈ irreducibleComponents C, topologicalKrullDim Z = 1) :
    range i ⊆ closure (range i \ fiberSet f x) := by
  rintro _ ⟨c, rfl⟩
  have hZ : irreducibleComponent c ∈ irreducibleComponents C :=
    irreducibleComponent_mem_irreducibleComponents c
  have hcZ : c ∈ irreducibleComponent c := mem_irreducibleComponent
  have hirr : IsIrreducible (irreducibleComponent c) := hZ.1
  by_cases hout : ∃ z ∈ irreducibleComponent c, f (i z) ≠ x
  · obtain ⟨z, hzZ, hz⟩ := hout
    let O : Set C := (i ⁻¹' fiberSet f x)ᶜ
    have hO : IsOpen O := ((hx.preimage f.continuous).preimage i.continuous).isOpen_compl
    have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen hirr.2 hO ⟨z, hzZ, hz⟩
    have h1 : i c ∈ closure (i '' (irreducibleComponent c ∩ O)) :=
      image_closure_subset_closure_image i.continuous ⟨c, hdense hcZ, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨w, ⟨_, hwO⟩, rfl⟩
    exact ⟨⟨w, rfl⟩, hwO⟩
  · push Not at hout
    exfalso
    let ψ : irreducibleComponent c → fiberSet f x := fun z => ⟨i z.1, hout z.1 z.2⟩
    have hψ : Continuous ψ := (i.continuous.comp continuous_subtype_val).subtype_mk _
    have : IrreducibleSpace (irreducibleComponent c) := Subtype.irreducibleSpace hirr
    have hW : IsIrreducible (range ψ) := by
      rw [← image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image ψ hψ.continuousOn
    obtain ⟨Z', hZ', hWZ'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hW
    have hcomp : FiberComponent f x (Subtype.val '' Z') := ⟨Z', hZ', rfl⟩
    have hmem : ∀ z ∈ irreducibleComponent c, i z ∈ Subtype.val '' Z' :=
      fun z hz => ⟨ψ ⟨z, hz⟩, hWZ' ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    by_cases hE : Subtype.val '' Z' = E₁
    · obtain ⟨p, hp⟩ := hm.1
      have hall : ∀ z ∈ irreducibleComponent c, i z = p := by
        intro z hz
        have : i z ∈ range i ∩ E₁ := ⟨⟨z, rfl⟩, hE ▸ hmem z hz⟩
        rw [hp] at this
        exact this
      have hsub : Subsingleton (irreducibleComponent c) := by
        constructor
        intro a b
        apply Subtype.ext
        apply hi.isClosedEmbedding.injective
        exact (hall a.1 a.2).trans (hall b.1 b.2).symm
      have hdisc : DiscreteTopology (irreducibleComponent c) := inferInstance
      have h0 := topologicalKrullDim_zero_of_discreteTopology (irreducibleComponent c)
      rw [hdim _ hZ] at h0
      exact absurd h0 (by norm_num)
    · exact Set.disjoint_left.mp (hm.2 _ hcomp hE) ⟨c, rfl⟩ (hmem c hcZ)

lemma off_sub {X Y C D : Scheme.{u}} (f : Y ⟶ X) (x : X) (hx : IsClosed ({x} : Set X))
    (away : IsIso (f ∣_ (⟨{x}ᶜ, hx.isOpen_compl⟩ : X.Opens))) (i : C ⟶ Y) (j : D ⟶ Y)
    (hr : range (i ≫ f) = range (j ≫ f)) :
    range i \ fiberSet f x ⊆ range j \ fiberSet f x := by
  rintro _ ⟨⟨c, rfl⟩, hc⟩
  have h1 : (i ≫ f) c ∈ range (j ≫ f) := hr ▸ ⟨c, rfl⟩
  obtain ⟨d, hd⟩ := h1
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hd
  have hc' : f (i c) ≠ x := hc
  have hd' : f (j d) ≠ x := by rw [hd]; exact hc'
  have := inj_off f x hx away hd' hc' hd
  exact ⟨⟨d, this⟩, by rw [← this]; exact hd'⟩

end OMA.W3009.M445447

open AlgebraicGeometry CategoryTheory Set TopologicalSpace OMA.S_mo_445447 OMA.W3009.M445447

theorem OMA.W3009.aux.{u} : ¬ (type_of% @OMA.S_mo_445447.main.{u}) := by
  rintro ⟨ex⟩
  obtain ⟨e⟩ := ex.iso
  obtain ⟨e'⟩ := modules_iso _ _ e
  have := ex.closedC
  have := ex.closedD
  have := ex.proper
  have hgC : IsClosed (range (ex.i ≫ ex.f)) := (ex.i ≫ ex.f).isClosedMap.isClosed_range
  have hgD : IsClosed (range (ex.j ≫ ex.f)) := (ex.j ≫ ex.f).isClosedMap.isClosed_range
  have hr : range (ex.i ≫ ex.f) = range (ex.j ≫ ex.f) :=
    (range_sub _ _ e' hgD).antisymm (range_sub _ _ e'.symm hgC)
  have hdiff : range ex.i \ fiberSet ex.f ex.x = range ex.j \ fiberSet ex.f ex.x :=
    (off_sub ex.f ex.x ex.closedPoint ex.away ex.i ex.j hr).antisymm
      (off_sub ex.f ex.x ex.closedPoint ex.away ex.j ex.i hr.symm)
  have hCc : range ex.i = closure (range ex.i \ fiberSet ex.f ex.x) :=
    (range_sub_closure ex.f ex.x ex.closedPoint ex.i ex.closedC ex.E₁ ex.meetsC ex.dimC).antisymm
      (closure_minimal sdiff_subset ex.i.isClosedEmbedding.isClosed_range)
  have hDc : range ex.j = closure (range ex.j \ fiberSet ex.f ex.x) :=
    (range_sub_closure ex.f ex.x ex.closedPoint ex.j ex.closedD ex.E₂ ex.meetsD ex.dimD).antisymm
      (closure_minimal sdiff_subset ex.j.isClosedEmbedding.isClosed_range)
  have hrange : range ex.i = range ex.j := by rw [hCc, hDc, hdiff]
  obtain ⟨p, hp⟩ := ex.meetsC.1
  have hpi : p ∈ range ex.i ∩ ex.E₁ := by rw [hp]; rfl
  have hdisj := ex.meetsD.2 ex.E₁ ex.component₁ ex.distinct
  exact Set.disjoint_left.mp hdisj (hrange ▸ hpi.1) hpi.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445447.main) := OMA.W3009.aux
