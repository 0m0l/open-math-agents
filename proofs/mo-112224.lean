import OMAStatements.S_mo_112224
import Mathlib

-- Problem: mo-112224
-- Upstream: https://mathoverflow.net/questions/112224
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_112224
open CategoryTheory OMA.S_mo_112224 QuotientGroup
variable {H : Type} [Group H] (G : Subgroup H)

noncomputable def coords : (G × (H ⧸ G)) ≃ H where
  toFun p := p.2.out * p.1.val
  invFun h := ⟨⟨(Quotient.out (QuotientGroup.mk h : H ⧸ G))⁻¹ * h,
    leftRel_apply.mp (@Quotient.exact' _ (leftRel G) _ _ (Quotient.out_eq' _))⟩,
    QuotientGroup.mk h⟩
  left_inv := fun ⟨⟨a, ha⟩, q⟩ => by ext <;> simp [ha]
  right_inv := fun h => by simp

abbrev A := Rep.trivial ℤ (⊥ : Subgroup G) ((H ⧸ G) → ℤ)

noncomputable def lin : (H → ℤ) ≃ₗ[ℤ]
    Representation.coindV (⊥ : Subgroup G).subtype (A G).ρ where
  toFun f := ⟨fun g q => f (coords G (g,q)), by
    intro g h
    rw [show (⊥ : Subgroup G).subtype g = 1 from g.property, one_mul]
    rfl⟩
  invFun f h := f.val ((coords G).symm h).1 ((coords G).symm h).2
  left_inv f := by funext h; simp
  right_inv f := by
    apply Subtype.ext
    funext g q
    change f.val ((coords G).symm (coords G (g,q))).1
      ((coords G).symm (coords G (g,q))).2 = f.val g q
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def iso (n : ℕ) :
    groupCohomology (prodIntRep G) n ≅ groupCohomology (A G) n := by
  refine (groupCohomology.functor ℤ G n).mapIso ?_ ≪≫ groupCohomology.coindIso (A G) n
  apply Rep.mkIso
  refine Representation.Equiv.mk (lin G) ?_
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext h q
  change f (q.out * h.val * g.val) = f (q.out * (h.val * g.val))
  rw [mul_assoc]

end OMA.Aux_mo_112224

open OMA.Aux_mo_112224 in
theorem OMA.solution : type_of% @OMA.S_mo_112224.main := by
  intro H _ G
  constructor
  · exact ⟨(iso G 0 ≪≫ groupCohomology.H0IsoOfIsTrivial (A G)).toLinearEquiv⟩
  · intro n
    exact ModuleCat.isZero_iff_subsingleton.mp
      ((isZero_groupCohomology_succ_of_subsingleton (A G) n).of_iso (iso G (n+1)))
