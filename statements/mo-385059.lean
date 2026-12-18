import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Interpretation of some maps involving cohomology groups

Source: https://mathoverflow.net/questions/385059

In the comments answering when the natural map `Br(k) = H²(k, k̄*) → H²(k, k̄[C]*)` is
injective, Will Sawin and abx explain that if the curve `C` has a `k`-rational point `x₀`
(i.e. a `G`-fixed point for the Galois action on `C`), then evaluation at `x₀` gives a
`G`-equivariant retraction of the constant-function inclusion `A → (C → A)`, which induces a
retraction on group cohomology `Hⁿ(G, A) → Hⁿ(G, C → A)` (in particular for `n = 2`), forcing
injectivity.
-/

open CategoryTheory

namespace OMA.S_mo_385059

/-- The `G`-module of functions `C → A.V` with the contragredient/Galois action
`(g • f)(x) = g • f(g⁻¹ • x)`. -/
def funRep {k G C : Type} [CommRing k] [Group G] [MulAction G C]
    (A : Rep k G) : Rep k G :=
  Rep.of
    ({ toFun := fun g =>
        { toFun := fun (f : C → A.V) x => A.ρ g (f (g⁻¹ • x))
          map_add' := fun f₁ f₂ => by
            funext x
            exact (A.ρ g).map_add (f₁ (g⁻¹ • x)) (f₂ (g⁻¹ • x))
          map_smul' := fun r f => by
            funext x
            exact (A.ρ g).map_smul r (f (g⁻¹ • x)) }
       map_one' := by
         ext f x
         simp
       map_mul' := fun g₁ g₂ => by
         ext f x
         change A.ρ (g₁ * g₂) (f ((g₁ * g₂)⁻¹ • x)) = A.ρ g₁ (A.ρ g₂ (f (g₂⁻¹ • (g₁⁻¹ • x))))
         rw [map_mul, mul_inv_rev, mul_smul]
         rfl } : Representation k G (C → A.V))

/-- The `G`-equivariant inclusion of constant functions `A → (C → A)`. -/
def constHom {k G C : Type} [CommRing k] [Group G] [MulAction G C]
    (A : Rep k G) : A ⟶ funRep (C := C) A :=
  Rep.ofHom
    ({ toFun := fun (a : A.V) (_ : C) => a
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       isIntertwining' := fun _ => by
         ext a
         rfl } : Representation.IntertwiningMap A.ρ (funRep (C := C) A).ρ)

/-- Any `G`-equivariant retraction `i ≫ r = 𝟙 A` in `Rep k G` induces an injective map on
group cohomology `Hⁿ(G, A) → Hⁿ(G, B)` for all `n`; in particular, whenever `C` has a
`G`-fixed point `x₀`, the constant-function map `constHom A : A ⟶ funRep A` induces an
injective map on `Hⁿ(G, A) → Hⁿ(G, C → A)` for all `n` (including `n = 2`). -/
theorem main :
    (∀ (k G : Type) [CommRing k] [Group G] (A B : Rep k G) (i : A ⟶ B) (r : B ⟶ A),
      i ≫ r = 𝟙 A →
      ∀ n : ℕ, Function.Injective ((groupCohomology.functor k G n).map i).hom) ∧
    (∀ (k G C : Type) [CommRing k] [Group G] [MulAction G C] (A : Rep k G) (x₀ : C),
      (∀ g : G, g • x₀ = x₀) →
      ∀ n : ℕ, Function.Injective
        ((groupCohomology.functor k G n).map (constHom (C := C) A)).hom) := by
  sorry

end OMA.S_mo_385059
