import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Relation Between the Representation-Theoretic and Cohomological Projection Formulas

For a group homomorphism `φ : G →* H`, an `H`-representation `U`, and a `G`-representation `W`
over a commutative ring `k`:
1. There is an explicit `H`-representation isomorphism
   `U ⊗ Rep.ind φ W ≅ Rep.ind φ (Rep.res φ U ⊗ W)` sending
   `u ⊗ₜ IndV.mk φ W.ρ h w` to `IndV.mk φ _ h (U.ρ h u ⊗ₜ w)`.
2. When `S ≤ H` is a finite-index subgroup, the induced trace/counit morphism
   `tr_M : Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M` (obtained via `Rep.indCoindIso`
   and `(Rep.coindResAdjunction k S).counit`) intertwines the projection isomorphism with
   `U ◁ tr_W`, and therefore induces a commuting triangle on `groupCohomology` in every
   degree `n : ℕ`.
3. In degree `0` (`Representation.invariants`), for any section `s : H ⧸ S → H` of the quotient
   by a finite-index subgroup `S ≤ H`, `u ∈ (Rep.res S.subtype W).ρ.invariants`, and
   `v ∈ U.ρ.invariants`, the corestriction projection formula
   `Cor(u) ⊗ v = Cor(u ⊗ Res(v))` holds in `(W ⊗ U).ρ.invariants`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory

namespace OMA.S_mo_36450

theorem main :
    (∀ {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
      (U : Rep k H) (W : Rep k G),
      ∃ e : (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W),
        ∀ (u : U) (h : H) (w : W),
          e.hom.hom (TensorProduct.tmul k u (Representation.IndV.mk φ W.ρ h w)) =
            Representation.IndV.mk φ (Rep.res φ U ⊗ W).ρ h
              (TensorProduct.tmul k (U.ρ h u) w)) ∧
    (∀ {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
      [DecidableRel (QuotientGroup.rightRel S)]
      (U W : Rep k H),
      let tr (M : Rep k H) : Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M :=
        (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
          (Rep.coindResAdjunction k S).counit.app M
      ∃ e : (U ⊗ Rep.ind S.subtype (Rep.res S.subtype W)) ≅
          Rep.ind S.subtype (Rep.res S.subtype (U ⊗ W)),
        (U ◁ tr W = e.hom ≫ tr (U ⊗ W)) ∧
        (∀ n : ℕ,
          (groupCohomology.functor k H n).map (U ◁ tr W) =
            (groupCohomology.functor k H n).map e.hom ≫
              (groupCohomology.functor k H n).map (tr (U ⊗ W)))) ∧
    (∀ {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [Fintype (H ⧸ S)]
      (s : H ⧸ S → H) (_hs : ∀ q : H ⧸ S, QuotientGroup.mk (s q) = q)
      (U W : Rep k H)
      (u : W) (_hu : u ∈ (Rep.res S.subtype W).ρ.invariants)
      (v : U) (_hv : v ∈ U.ρ.invariants),
      (TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
        ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∧
      (∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∈
        (W ⊗ U).ρ.invariants) := by
  sorry

end OMA.S_mo_36450
