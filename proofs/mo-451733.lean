import OMAStatements.S_mo_451733
import Mathlib.FieldTheory.Separable

open Polynomial IntermediateField OMA.S_mo_451733

namespace Quantum

variable {K L : Type} [Field K] [Field L] [Algebra K L] {f : Polynomial K}

private lemma transport (σ : L ≃ₐ[K] L) (x : L) :
    rootQuantum K L f x = rootQuantum K L f (σ x) := by
  classical
  unfold rootQuantum
  apply Finset.card_equiv σ.toEquiv
  intro y
  simp only [Finset.mem_filter, Multiset.mem_toFinset]
  apply and_congr
  · change y ∈ f.aroots L ↔ σ y ∈ f.aroots L
    rw [mem_aroots, mem_aroots, aeval_algHom_apply, map_eq_zero_iff σ σ.injective]
  · have hm : (K⟮x⟯).map σ.toAlgHom = K⟮σ x⟯ := by
      rw [adjoin_map, Set.image_singleton]
      rfl
    rw [← hm]
    exact (IntermediateField.map_mem_map K⟮x⟯ σ.toAlgHom (x := y)).symm

end Quantum

theorem OMA.solution : type_of% @OMA.S_mo_451733.main := by
  classical
  intro K L _ _ _ f hi hs hsplit
  let : Normal K L := Normal.of_isSplittingField f
  let : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  let R := (f.map (algebraMap K L)).roots
  have min_eq : ∀ x y : L, x ∈ R → y ∈ R → minpoly K x = minpoly K y := by
    intro x y hx hy
    change x ∈ f.aroots L at hx
    change y ∈ f.aroots L at hy
    exact (minpoly.eq_of_irreducible hi (mem_aroots.mp hx).2).symm.trans
      (minpoly.eq_of_irreducible hi (mem_aroots.mp hy).2)
  have independent : ∀ x y : L, x ∈ R → y ∈ R →
      rootQuantum K L f x = rootQuantum K L f y := by
    intro x y hx hy
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (min_eq y x hy hx)
    change σ x = y at hσ
    rw [← hσ]
    exact Quantum.transport σ x
  refine ⟨independent, ?_⟩
  intro x hx
  let S := R.toFinset
  let g : L → IntermediateField K L := fun y => K⟮y⟯
  have size : S.card = f.natDegree := by
    change (f.map (algebraMap K L)).roots.toFinset.card = _
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
      ← (IsSplittingField.splits L f).natDegree_eq_card_roots, natDegree_map]
  rw [← size, Finset.card_eq_sum_card_image g S]
  apply Finset.dvd_sum
  intro E hE
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hE
  have hy' : y ∈ R := Multiset.mem_toFinset.mp hy
  rw [independent x y hx hy']
  apply dvd_of_eq
  unfold rootQuantum
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z hz
  change z ∈ K⟮y⟯ ↔ K⟮z⟯ = K⟮y⟯
  rw [← adjoin_simple_le_iff]
  refine ⟨fun h => IntermediateField.eq_of_le_of_finrank_eq h ?_, le_of_eq⟩
  rw [adjoin.finrank (IsIntegral.of_finite K z), adjoin.finrank (IsIntegral.of_finite K y),
    min_eq z y (Multiset.mem_toFinset.mp hz) hy']
