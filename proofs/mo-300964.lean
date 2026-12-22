import OMAStatements.S_mo_300964
import Mathlib

-- Problem: mo-300964
-- Upstream: https://mathoverflow.net/questions/300964
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set TopologicalSpace OMA.S_mo_300964

namespace OMA.Aux_mo_300964

theorem thin {T ι : Type} [Preorder T] (ccc : HasCCC T) (c : ι → T) (P : ι → Prop) :
    ∃ J : Set ι, J.Countable ∧ ∀ p : T, (∃ i, p ≤ c i ∧ P i) →
      ∃ r, r ≤ p ∧ ∃ j ∈ J, r ≤ c j ∧ P j := by
  let D := {p : T | ∃ i, p ≤ c i ∧ P i}
  let F := {A : Set T | A ⊆ D ∧ IsForcingAntichain A}
  have chain : ∀ C ⊆ F, IsChain (· ⊆ ·) C → ∃ B ∈ F, ∀ A ∈ C, A ⊆ B := by
    intro C hC hc
    refine ⟨⋃₀ C, ⟨sUnion_subset fun A hA => (hC hA).1, ?_⟩,
      fun _ h => subset_sUnion_of_mem h⟩
    rintro p ⟨A,hA,hp⟩ q ⟨B,hB,hq⟩
    rcases hc.total hA hB with h | h
    · exact (hC hB).2 p (h hp) q hq
    · exact (hC hA).2 p hp q (h hq)
  obtain ⟨A,hA,hm⟩ := zorn_subset F chain
  have : Countable A := ccc A hA.2
  choose j hj using fun a : A => show ∃ i, a.val ≤ c i ∧ P i from hA.1 a.property
  refine ⟨range j, countable_range j, ?_⟩
  intro p hp
  have compat : ∃ a ∈ A, ∃ r, r ≤ p ∧ r ≤ a := by
    by_contra hn
    have bad : ∀ a ∈ A, ¬ ∃ r, r ≤ p ∧ r ≤ a := fun a ha h => hn ⟨a,ha,h⟩
    have hi : insert p A ∈ F := by
      refine ⟨insert_subset hp hA.1, ?_⟩
      rintro x (rfl | hx) y (rfl | hy) hne ⟨r,hr,hs⟩
      · exact hne rfl
      · exact bad y hy ⟨r,hr,hs⟩
      · exact bad x hx ⟨r,hs,hr⟩
      · exact hA.2 x hx y hy hne ⟨r,hr,hs⟩
    exact bad p (hm hi (subset_insert p A) (mem_insert p A)) ⟨p,le_rfl,le_rfl⟩
  obtain ⟨a,ha,r,hr,hs⟩ := compat
  let b : A := ⟨a,ha⟩
  exact ⟨r,hr,j b,mem_range_self b,hs.trans (hj b).1,(hj b).2⟩

theorem sigmaM {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (h : OMA.S_mo_300964.IsSigmaCompact S) : IsMenger S := by
  classical
  obtain ⟨K,hK,rfl⟩ := h
  intro U hU
  have aux (n : ℕ) : ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U n ∧
      K n ⊆ ⋃ V ∈ F, V := by
    obtain ⟨b,hb,hf,hc⟩ := (hK n).elim_finite_subcover_image
      (b := U n) (c := fun V => V) (hU n).1 ((subset_iUnion K n).trans (hU n).2)
    exact ⟨hf.toFinset, by simpa using hb, by simpa using hc⟩
  choose F hF hc using aux
  exact ⟨F,hF,iUnion_mono hc⟩

end OMA.Aux_mo_300964

open OMA.Aux_mo_300964

theorem OMA.solution : type_of% @OMA.S_mo_300964.main := by
  classical
  refine ⟨?_, ?_, fun _ _ _ S => HereditarilyLindelofSpace.isLindelof S, ?_⟩
  · intro Y _ S
    refine ⟨fun h => sigmaM ⟨fun _ => S, fun _ => h, (iUnion_const (ι := ℕ) S).symm⟩, sigmaM, ?_, ?_⟩
    · intro h U hU
      obtain ⟨V,hV,hc⟩ := h U hU
      exact ⟨fun n => {V n}, fun n => by simp [hV n], by simpa using hc⟩
    · intro h
      apply isLindelof_of_countable_subcover
      intro ι U ho hc
      have cov : S ⊆ ⋃ V ∈ range U, V := by simpa using hc
      obtain ⟨F,hF,hcov⟩ := h (fun _ => range U)
        (fun _ => ⟨by rintro _ ⟨i,rfl⟩; exact ho i, cov⟩)
      choose g hg using fun n (v : ↥(F n)) => show ∃ i, U i = v.val from hF n v.property
      refine ⟨⋃ n, range (g n), countable_iUnion fun _ => countable_range _, ?_⟩
      intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp hn
      let v : ↥(F n) := ⟨V,hV⟩
      exact mem_iUnion₂.mpr ⟨g n v, mem_iUnion.mpr ⟨n,mem_range_self v⟩,
        by rw [hg]; exact hxV⟩
  · intro X Y _ _ f S hf
    let W := fun U : ℕ → Set (Set Y) => fun n => (fun V => f ⁻¹' V) '' U n
    have pull (U : ℕ → Set (Set Y)) (hU : ∀ n, (∀ V ∈ U n, IsOpen V) ∧
        f '' S ⊆ ⋃ V ∈ U n, V) (n : ℕ) :
        (∀ V ∈ W U n, IsOpen V) ∧ S ⊆ ⋃ V ∈ W U n, V := by
      constructor
      · rintro _ ⟨V,hV,rfl⟩
        exact ((hU n).1 V hV).preimage hf
      · intro x hx
        obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp ((hU n).2 ⟨x,hx,rfl⟩)
        exact mem_iUnion₂.mpr ⟨_,⟨V,hV,rfl⟩,hxV⟩
    refine ⟨?_,?_,?_,fun h => h.image hf⟩
    · rintro ⟨K,hK,rfl⟩
      exact ⟨fun n => f '' K n, fun n => (hK n).image hf, image_iUnion⟩
    · intro h U hU
      obtain ⟨V,hV,hc⟩ := h (W U) (pull U hU)
      choose g hg he using fun n => show ∃ A ∈ U n, f ⁻¹' A = V n from hV n
      refine ⟨g,hg,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hc hx)
      rw [← he n] at hn
      exact mem_iUnion.mpr ⟨n,hn⟩
    · intro h U hU
      obtain ⟨F,hF,hc⟩ := h (W U) (pull U hU)
      choose! g hg he using fun n V (hv : V ∈ F n) =>
        show ∃ A ∈ U n, f ⁻¹' A = V from hF n hv
      refine ⟨fun n => (F n).image (g n), ?_, ?_⟩
      · intro n A hA
        obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hA
        exact hg n V hV
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hc hx)
        obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp hn
        rw [← he n V hV] at hxV
        exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨g n V,Finset.mem_image_of_mem _ hV,hxV⟩⟩
  · intro T _ Y _ _ S ι V c ccc ho hd
    obtain ⟨B,hB,_,hb⟩ := exists_countable_basis Y
    choose J hJ hj using fun b : Set Y => thin ccc c (fun i => b ⊆ V i)
    refine ⟨⋃ b ∈ B, J b, hB.biUnion fun b _ => hJ b, ?_⟩
    intro y hy q
    obtain ⟨p,hp,i,hi,hyV⟩ := hd y hy q
    obtain ⟨b,hbB,hyb,hsub⟩ := hb.exists_subset_of_mem_open hyV (ho i)
    obtain ⟨r,hr,j,hjJ,hle,hinc⟩ := hj b p ⟨i,hi,hsub⟩
    exact ⟨r,hr.trans hp,j,mem_iUnion₂.mpr ⟨b,hbB,hjJ⟩,hle,hinc hyb⟩
