import Mathlib

namespace OMA.S_mo_423739

-- X and Y are the lifted total space and base. The same deck group acts
-- on both via the pullback. A and D model their Borel constructions.
theorem main :
    ∀ (G : Type) [Group G]
      (X Y M : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
      [PathConnectedSpace Y] [T2Space Y] [ParacompactSpace Y]
      [MulAction G X] [MulAction G Y] [ContinuousConstSMul G Y]
      [ProperlyDiscontinuousSMul G Y]
      (q : C(X, Y)) (p : C(X, M)),
    IsQuotientCoveringMap p G →
    (∀ g : G, ∀ x : X, q (g • x) = g • q x) →
    (∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet) →
    -- Only the second homotopy group of the aspherical cover is needed.
    (∀ y : Y, Subsingleton (HomotopyGroup.Pi 2 Y y)) →
    ∀ (E BG A D : Type) [TopologicalSpace E] [TopologicalSpace BG]
      [TopologicalSpace A] [TopologicalSpace D] [ContractibleSpace E]
      [MulAction G E] (u : E → BG)
      (a : E × X → A) (d : E × Y → D),
    IsQuotientCoveringMap u G →
    IsQuotientCoveringMap a G →
    IsQuotientCoveringMap d G →
    ∀ (BQ : C(A, D)) (r : C(A, M)),
    ∀ (hBQ : ∀ e x, BQ (a (e, x)) = d (e, q x)),
    ∀ (hr : ∀ e x, r (a (e, x)) = p x),
    ∀ (e : E) (x : X),
    MulAction.stabilizer G (q x) = ⊥ →
    Infinite (FundamentalGroup D (d (e, q x))) →
    let F := {z : X // q z = q x}
    let i : C(F, M) := ⟨fun z => p z.val, p.continuous.comp continuous_subtype_val⟩
    let j := FundamentalGroup.map i (⟨x, rfl⟩ : F)
    let f := FundamentalGroup.mapOfEq BQ (hBQ e x)
    ∃ c : FundamentalGroup A (a (e, x)) ≃* FundamentalGroup M (p x),
      (∀ γ, c γ = FundamentalGroup.mapOfEq r (hr e x) γ) ∧
      ∃ s : Multiplicative ℤ ≃* FundamentalGroup F (⟨x, rfl⟩ : F),
        Function.Injective (j.comp s.toMonoidHom) ∧
        Function.MulExact (c.symm.toMonoidHom.comp (j.comp s.toMonoidHom)) f ∧
        Function.Surjective f := by sorry

end OMA.S_mo_423739
