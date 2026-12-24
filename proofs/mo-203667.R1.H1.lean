import OMAReductions.R_mo_203667_R1

/-!
# Step H1 of reduction R1 for mo-203667: the torsion-free abelian case

Credit: @bigdegenenergy

For a torsion-free abelian group `G`, every finitely generated submonoid is an affine monoid,
hence has two unique products. Any two finite subsets of `G` live in such a submonoid, so `G`
has unique products, and `MonoidAlgebra K G` has no zero divisors.
-/

namespace OMA.P_mo_203667_R1_H1

theorem uniqueProds_of_comm (G : Type) [CommGroup G] [IsMulTorsionFree G] : UniqueProds G := by
  classical
  refine ⟨fun {A B} hA hB => ?_⟩
  let M : Subgroup G := Subgroup.closure ((A ∪ B : Finset G) : Set G)
  let f : M →ₙ* G := M.subtype.toMulHom
  have hf : Function.Injective f := Subtype.val_injective
  have hAM : ∀ a ∈ A, a ∈ M := fun a ha =>
    Subgroup.subset_closure (by simp [ha])
  have hBM : ∀ b ∈ B, b ∈ M := fun b hb =>
    Subgroup.subset_closure (by simp [hb])
  let A' : Finset M := A.preimage f hf.injOn
  let B' : Finset M := B.preimage f hf.injOn
  have hA' : A'.image f = A := by
    ext a
    simp only [Finset.mem_image, A', Finset.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha; exact ⟨⟨a, hAM a ha⟩, ha, rfl⟩
  have hB' : B'.image f = B := by
    ext b
    simp only [Finset.mem_image, B', Finset.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hb; exact ⟨⟨b, hBM b hb⟩, hb, rfl⟩
  have hA'n : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨⟨a, hAM a ha⟩, by simp [A', f, ha]⟩
  have hB'n : B'.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hBM b hb⟩, by simp [B', f, hb]⟩
  obtain ⟨a0, ha0, b0, hb0, hu⟩ := UniqueProds.uniqueMul_of_nonempty hA'n hB'n
  refine ⟨f a0, ?_, f b0, ?_, ?_⟩
  · simpa [A'] using ha0
  · simpa [B'] using hb0
  · have := (UniqueMul.mulHom_image_iff f hf).mpr hu
    rwa [hA', hB'] at this

end OMA.P_mo_203667_R1_H1

open OMA.P_mo_203667_R1_H1 in
theorem OMA.solution : OMA.R_mo_203667_R1.H1 := by
  intro G _ hc htf K _ a b hab
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  haveI : IsMulTorsionFree G := IsMulTorsionFree.of_not_isOfFinOrder (fun g hg hfin =>
    (hfin.orderOf_pos).ne' (htf g hg))
  haveI : UniqueProds G := uniqueProds_of_comm G
  exact mul_eq_zero.mp hab
