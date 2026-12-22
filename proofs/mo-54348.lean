import OMAStatements.S_mo_54348
import Mathlib

open Set Topology

namespace D3M54348

theorem normal_of_closed_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] (f : X → Y) (hc : Continuous f) (hcl : IsClosedMap f)
    (hs : Function.Surjective f) : NormalSpace Y := by
  refine ⟨fun A B hA hB hAB => ?_⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := NormalSpace.normal (f ⁻¹' A) (f ⁻¹' B)
    (hA.preimage hc) (hB.preimage hc) (hAB.preimage f)
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
    (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro y hy ⟨x, hx, rfl⟩
    exact hx (hAU hy)
  · rintro y hy ⟨x, hx, rfl⟩
    exact hx (hBV hy)
  · rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨x, rfl⟩ := hs y
    have hxU : x ∈ U := by
      by_contra h
      exact h1 ⟨x, h, rfl⟩
    have hxV : x ∈ V := by
      by_contra h
      exact h2 ⟨x, h, rfl⟩
    exact Set.disjoint_left.mp hUV hxU hxV

def rel {X : Type} (C : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ C ∧ y ∈ C)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.2, h.1⟩
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr h'
      · subst h'; exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩

theorem mk_eq {X : Type} (C : Set X) (x y : X) :
    (Quotient.mk'' x : Quotient (rel C)) = Quotient.mk'' y ↔ (x = y ∨ (x ∈ C ∧ y ∈ C)) :=
  Quotient.eq''

theorem closedMap {X : Type} [TopologicalSpace X] (C : Set X) (hC : IsClosed C) :
    IsClosedMap (Quotient.mk'' : X → Quotient (rel C)) := by
  intro F hF
  rw [← ((isQuotientMap_quotient_mk' (s := rel C) : IsQuotientMap (Quotient.mk'' : X → Quotient (rel C)))).isClosed_preimage]
  change IsClosed ((Quotient.mk'' : X → Quotient (rel C)) ⁻¹' (Quotient.mk'' '' F))
  by_cases hne : (F ∩ C).Nonempty
  · obtain ⟨z, hzF, hzC⟩ := hne
    have : (Quotient.mk'' : X → Quotient (rel C)) ⁻¹' (Quotient.mk'' '' F) = F ∪ C := by
      ext y
      simp only [mem_preimage, mem_image, mem_union, mk_eq]
      constructor
      · rintro ⟨x, hx, h | h⟩
        · exact Or.inl (h ▸ hx)
        · exact Or.inr h.2
      · rintro (hy | hy)
        · exact ⟨y, hy, Or.inl rfl⟩
        · exact ⟨z, hzF, Or.inr ⟨hzC, hy⟩⟩
    rw [this]
    exact hF.union hC
  · have : (Quotient.mk'' : X → Quotient (rel C)) ⁻¹' (Quotient.mk'' '' F) = F := by
      ext y
      simp only [mem_preimage, mem_image, mk_eq]
      constructor
      · rintro ⟨x, hx, h | h⟩
        · exact h ▸ hx
        · exact absurd ⟨x, hx, h.1⟩ hne
      · intro hy
        exact ⟨y, hy, Or.inl rfl⟩
    rw [this]
    exact hF

theorem t4 {X : Type} [TopologicalSpace X] [T4Space X] (C : Set X) (hC : IsClosed C) :
    T4Space (Quotient (rel C)) := by
  have h1 : T1Space (Quotient (rel C)) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    rw [← Set.image_singleton]
    exact closedMap C hC _ isClosed_singleton
  have h2 : NormalSpace (Quotient (rel C)) :=
    normal_of_closed_surj _ ((isQuotientMap_quotient_mk' (s := rel C) : IsQuotientMap (Quotient.mk'' : X → Quotient (rel C)))).continuous
      (closedMap C hC) Quotient.mk''_surjective
  exact { toT1Space := h1, toNormalSpace := h2 }

end D3M54348

open D3M54348 in
theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  intro X _ _ hX
  have hex : ∃ f : Ultrafilter X, ∀ x, ¬ ((f : Filter X) ≤ 𝓝 x) := by
    by_contra h
    apply hX
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro f _
    by_contra h'
    exact h ⟨f, fun x hx => h' ⟨x, mem_univ x, hx⟩⟩
  obtain ⟨f, hf⟩ := hex
  have key : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Uᶜ ∈ f := by
    intro x
    have := hf x
    rw [le_nhds_iff] at this
    push Not at this
    obtain ⟨U, hxU, hU, hUf⟩ := this
    exact ⟨U, hU, hxU, Ultrafilter.compl_mem_iff_notMem.mpr hUf⟩
  let I := {C : Set X // IsClosed C ∧ C ∈ f}
  refine ⟨I, fun i => Quotient (rel i.1), fun i => inferInstance, fun i => t4 i.1 i.2.1,
    fun i => Quotient.mk'', fun i => isQuotientMap_quotient_mk' (s := rel i.1), ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨U, hU, hxU, hUf⟩ := key x
    have := congrFun hxy ⟨Uᶜ, hU.isClosed_compl, hUf⟩
    rcases (mk_eq _ x y).mp this with h | h
    · exact h
    · exact absurd hxU h.1
  · intro x
    obtain ⟨U, hU, hxU, hUf⟩ := key x
    refine ⟨⟨Uᶜ, hU.isClosed_compl, hUf⟩, U, hU, hxU, ?_⟩
    intro a ha b _ hab
    rcases (mk_eq _ a b).mp hab with h | h
    · exact h
    · exact absurd ha h.1
  · intro s hinj
    have hS : (⋂ i ∈ s, (i : I).1) ∈ (f : Filter X) :=
      (Filter.biInter_finset_mem s).mpr (fun i _ => i.2.2)
    obtain ⟨a, ha⟩ := Ultrafilter.nonempty_of_mem hS
    have hb : ∃ b ∈ (⋂ i ∈ s, (i : I).1), b ≠ a := by
      by_contra h
      push Not at h
      have hsub : (⋂ i ∈ s, (i : I).1) ⊆ {a} := fun b hb => h b hb
      have : ({a} : Set X) ∈ (f : Filter X) := Filter.mem_of_superset hS hsub
      exact hf a ((Filter.le_pure_iff.mpr this).trans (pure_le_nhds a))
    obtain ⟨b, hbS, hba⟩ := hb
    apply hba
    apply hinj
    funext i
    rw [mk_eq]
    right
    simp only [mem_iInter] at ha hbS
    exact ⟨hbS i.1 i.2, ha i.1 i.2⟩
