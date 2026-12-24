import Mathlib

/-!
# Extending a linear algebraic group action

Source: https://mathoverflow.net/questions/327215/extending-linear-algebraic-group-action

The general algebraic existence claim asks whether, for every linear algebraic
group G acting rationally on a complete variety X, there is a variety Y with a
regular G-action and an everywhere-defined equivariant birational morphism
Y → X. We state the claim over the complex numbers, where a counterexample
also refutes the general claim. Completeness means properness over the field.
The question puts canonicity in parentheses and separately asks about the
multiplicative group and the complex analytic setting.

A rational action is presented on a dense open of G × X. The group projection
together with the action is dominant, the identity acts as the identity
where it is defined on a dense open, and the two compositions for the group
law agree where both are defined. Equivariance uses the same convention
on the common domain.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace OMA.S_mo_327215

noncomputable section

abbrev Base : Scheme := Spec (CommRingCat.of ℂ)
abbrev VarietyOver := Over Base

/-- A representative of a rational action by a group scheme. -/
structure RationalAction (G X : VarietyOver) [GrpObj G] where
  U : VarietyOver
  domain : U ⟶ G ⊗ X
  act : U ⟶ X
  open_domain : IsOpenImmersion domain.left
  dense_domain : IsDominant domain.left
  dominant_graph : IsDominant (lift (domain ≫ fst G X) act).left
  dense_identity :
    Dense ((lift (toUnit X ≫ η[G]) (𝟙 X)).left ⁻¹' Set.range domain.left)
  identity : ∀ {T : VarietyOver} (x : T ⟶ X) (u : T ⟶ U),
    u ≫ domain = lift (toUnit T ≫ η[G]) x → u ≫ act = x
  associative : ∀ {T : VarietyOver} (g h : T ⟶ G) (x : T ⟶ X)
      (u v w : T ⟶ U),
    u ≫ domain = lift h x →
    v ≫ domain = lift g (u ≫ act) →
    w ≫ domain = lift (lift g h ≫ μ[G]) x →
    v ≫ act = w ≫ act

/-- The morphism itself gives an isomorphism on dense open subschemes. -/
def Birational {X Y : VarietyOver} (f : Y ⟶ X) : Prop :=
  ∃ e : Y.left.PartialIso X.left, e.source.ι ≫ f.left = e.iso.hom ≫ e.target.ι

/-- A morphism intertwines the regular action with the given rational action. -/
def Equivariant {G X Y : VarietyOver} [GrpObj G] [ModObj G Y]
    (a : RationalAction G X) (f : Y ⟶ X) : Prop :=
  ∀ {T : VarietyOver} (g : T ⟶ G) (y : T ⟶ Y) (u : T ⟶ a.U),
    u ≫ a.domain = lift g (y ≫ f) → lift g y ≫ γ[G, Y] ≫ f = u ≫ a.act

theorem main :
    ∀ (G X : VarietyOver) [GrpObj G],
      IsAffine G.left → LocallyOfFiniteType G.hom → IsReduced G.left →
      IsIntegral X.left → IsProper X.hom →
      ∀ a : RationalAction G X,
        ∃ (Y : VarietyOver) (_ : ModObj G Y) (f : Y ⟶ X),
          IsIntegral Y.left ∧ IsSeparated Y.hom ∧ LocallyOfFiniteType Y.hom ∧
          QuasiCompact Y.hom ∧ Birational f ∧ Equivariant a f := by
  sorry

end

end OMA.S_mo_327215
