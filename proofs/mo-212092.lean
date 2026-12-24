import OMAStatements.S_mo_212092
import Mathlib.RingTheory.Spectrum.Prime.Module

open OMA.S_mo_212092
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  classical
  intro Y T M p q _ _ _ _ R F _ _ _ _ _ _ I U A N _ _ _ _ ρ g
  intro hInj hCont hChart hTensor free good
  have hSurj (i : I) (y : U i) :
      Function.Surjective (g i y) ↔ ρ i y ∉ Module.support (A i) (N i) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton, ← LinearMap.range_eq_top,
      ← Submodule.Quotient.subsingleton_iff, ← IsLocalRing.subsingleton_tensorProduct (R := R y.val)]
    obtain ⟨e⟩ := hTensor i y
    constructor
    · intro h
      letI := h
      exact e.injective.subsingleton
    · intro h
      letI := h
      exact e.symm.injective.subsingleton
  let W (i : I) : Set (U i) := ρ i ⁻¹' (Module.support (A i) (N i))ᶜ
  have hW (i : I) : IsOpen (W i) :=
    (Module.isClosed_support (R := A i) (M := N i)).isOpen_compl.preimage (hCont i)
  have hFree : free = ⋃ i, (Subtype.val : U i → Y) '' W i := by
    ext y
    constructor
    · rintro ⟨e⟩
      obtain ⟨i, hy, he⟩ := hChart y e.toLinearMap
      refine Set.mem_iUnion.mpr ⟨i, ⟨⟨y, hy⟩, ?_, rfl⟩⟩
      exact (hSurj i ⟨y, hy⟩).mp (he.symm ▸ e.surjective)
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨i, z, hz, rfl⟩
      have hs := (hSurj i z).mpr hz
      obtain ⟨b, hb⟩ := hInj z.val
      have hi := IsNoetherian.injective_of_surjective_of_injective b (g i z) hb hs
      exact ⟨LinearEquiv.ofBijective (g i z) ⟨hi, hs⟩⟩
  have hOpenFree : IsOpen free := by
    rw [hFree]
    exact isOpen_iUnion fun i => (U i).isOpen.isOpenMap_subtype_val _ (hW i)
  have hGood : good = (p '' freeᶜ)ᶜ := by
    ext t
    constructor
    · intro ht ht'
      rcases ht' with ⟨y, hy, hyt⟩
      exact hy (ht y hyt)
    · intro ht y hyt
      by_contra hy
      exact ht ⟨y, hy, hyt⟩
  have hOpenGood : IsOpen good := by
    rw [hGood]
    exact (p.isClosedMap _ hOpenFree.isClosed_compl).isOpen_compl
  exact ⟨hOpenFree, hOpenGood, ⟨q '' good, q.isOpenMap _ hOpenGood⟩, fun m => by
    change m ∈ q '' good ↔ _
    exact ⟨fun ⟨t, ht, he⟩ => ⟨t, he, ht⟩, fun ⟨t, he, ht⟩ => ⟨t, ht, he⟩⟩⟩
