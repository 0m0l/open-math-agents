import Mathlib

/-!
# Tensor products of irreducible representations of GL₂ over a finite field

Source: https://mathoverflow.net/questions/401766
Asker: Sudarshan Narasimhan
Credit: @evnsnclr

The ordinary tensor product of two complex cuspidal representations has the
irreducible constituents specified in Gupta and Hassain, Theorem 1.1(10)–(13).
https://arxiv.org/abs/2310.15682

The opening sentence specifies GL₂ over a field of odd prime-power order.
We use a finite field F of odd cardinality q and a degree-two extension E.
The paragraphs introducing V₁ and V₂ use the regular-character parametrization
of cuspidals. We identify the inputs by their ordinary character table rows
for τ₁ and τ₂, and express regularity by τ ^ q ≠ τ. Multiplicative characters
are extended by zero at zero. The determinant on the nonsplit torus is the norm.
The sentence asking about the natural tensor product is implemented using the
tensor product in the category of finite-dimensional complex representations
and a finite direct sum in that category.

The common central character is the restriction of τ₁ * τ₂ to Fˣ.
The two products are τ₁ * τ₂ and τ₁ * τ₂ ^ q.
All principal series with that central character occur. A cuspidal with that
central character occurs unless its Frobenius orbit is one of the two product
orbits. A determinant character occurs when its pullback by the norm is one
of the products. A Steinberg twist occurs when it has the required central
character and its determinant character does not occur. Each occurs once.
We index by ordinary character functions to count each unordered principal
series pair and each regular Frobenius orbit once.

Not stated here: The identification of isomorphic cuspidals is background for
the tensor-product question. The concern in the final paragraph about products
of regular characters is addressed by including the cases with one or two non-regular products.

Controls: for q = 3, 5, 9 we enumerated all invertible matrices and counted their
conjugacy types. We checked character-table orthonormality and compared the
predicted multiplicities with the numerical inner products of the product
character against every irreducible character, for all 6, 55, and 666 unordered
cuspidal pairs with repetition, respectively. Each field exhibited pairs
with zero, one, and two non-regular products.
-/

namespace OMA.S_mo_401766

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v

abbrev GL₂ (F : Type u) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

inductive MatrixClass (F : Type u) (E : Type v) where
  | scalar (a : F)
  | jordan (a : F)
  | split (a b : F)
  | elliptic (x : E)

/-- Read the conjugacy type from the roots of the characteristic polynomial.
For the degree-two extension in main, the polynomial always splits in E.
The character values are invariant under exchanging its roots. -/
noncomputable def matrixClass {F : Type u} [Field F] (E : Type v) [Field E]
    [Algebra F E] (g : GL₂ F) : MatrixClass F E := by
  classical
  exact
    let t := g.val.trace
    let d := g.val.det
    if ∃ a : F, a * (t - a) = d then
      let a := Classical.epsilon fun a : F => a * (t - a) = d
      let b := t - a
      if a = b then
        if g.val = Matrix.scalar (Fin 2) a then .scalar a else .jordan a
      else .split a b
    else
      .elliptic (Classical.epsilon fun x : E =>
        x * (algebraMap F E t - x) = algebraMap F E d)

noncomputable def detCharacter {F : Type u} [Field F] (α : MulChar F ℂ)
    (g : GL₂ F) : ℂ :=
  α g.val.det

noncomputable def steinbergCharacter {F : Type u} [Field F] [Finite F]
    (E : Type v) [Field E] [Algebra F E] (α : MulChar F ℂ) (g : GL₂ F) : ℂ :=
  detCharacter α g *
    match matrixClass E g with
    | .scalar _ => Nat.card F
    | .jordan _ => 0
    | .split _ _ => 1
    | .elliptic _ => -1

noncomputable def principalCharacter {F : Type u} [Field F] [Finite F]
    (E : Type v) [Field E] [Algebra F E] (α β : MulChar F ℂ) (g : GL₂ F) : ℂ :=
  match matrixClass E g with
  | .scalar a => ((Nat.card F : ℂ) + 1) * α a * β a
  | .jordan a => α a * β a
  | .split a b => α a * β b + α b * β a
  | .elliptic _ => 0

noncomputable def cuspidalCharacter {F : Type u} [Field F] [Finite F]
    {E : Type v} [Field E] [Algebra F E] (τ : MulChar E ℂ) (g : GL₂ F) : ℂ :=
  match matrixClass E g with
  | .scalar a => ((Nat.card F : ℂ) - 1) * τ (algebraMap F E a)
  | .jordan a => -τ (algebraMap F E a)
  | .split _ _ => 0
  | .elliptic x => -(τ x + τ (x ^ Nat.card F))

noncomputable def constituents {F : Type u} [Field F] [Finite F]
    {E : Type v} [Field E] [Finite E] [Algebra F E] (τ₁ τ₂ : MulChar E ℂ) :
    Finset (GL₂ F → ℂ) := by
  classical
  letI : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  letI : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  let q := Nat.card F
  let μ := τ₁ * τ₂
  let ν := τ₁ * τ₂ ^ q
  let hasCentralCharacter (χ : MulChar F ℂ) :=
    ∀ a : Fˣ, χ (a : F) = μ (algebraMap F E a)
  let hasDetConstituent (α : MulChar F ℂ) :=
    (∀ x : Eˣ, μ (x : E) = α (Algebra.norm F (x : E))) ∨
    (∀ x : Eˣ, ν (x : E) = α (Algebra.norm F (x : E)))
  let determinant := Finset.univ.filter hasDetConstituent
  let steinberg := Finset.univ.filter fun α =>
    hasCentralCharacter (α ^ 2) ∧ ¬ hasDetConstituent α
  let principal := Finset.univ.filter fun ab : MulChar F ℂ × MulChar F ℂ =>
    ab.1 ≠ ab.2 ∧ hasCentralCharacter (ab.1 * ab.2)
  let cuspidal := Finset.univ.filter fun σ : MulChar E ℂ =>
    σ ^ q ≠ σ ∧
      (∀ a : Fˣ, σ (algebraMap F E a) = μ (algebraMap F E a)) ∧
      σ ≠ μ ∧ σ ^ q ≠ μ ∧ σ ≠ ν ∧ σ ^ q ≠ ν
  exact
    determinant.image detCharacter ∪
    steinberg.image (steinbergCharacter E) ∪
    principal.image (fun ab => principalCharacter E ab.1 ab.2) ∪
    cuspidal.image cuspidalCharacter

theorem main :
    ∀ (F : Type u) [Field F] [Finite F], Odd (Nat.card F) →
    ∀ (E : Type v) [Field E] [Finite E] [Algebra F E], Module.finrank F E = 2 →
    ∀ (τ₁ τ₂ : MulChar E ℂ), τ₁ ^ Nat.card F ≠ τ₁ → τ₂ ^ Nat.card F ≠ τ₂ →
    ∀ (V₁ V₂ : FDRep ℂ (GL₂ F)) [Simple V₁] [Simple V₂],
      V₁.character = cuspidalCharacter τ₁ → V₂.character = cuspidalCharacter τ₂ →
      ∃ W : ↥(constituents τ₁ τ₂) → FDRep ℂ (GL₂ F),
        (∀ χ, Simple (W χ) ∧ (W χ).character = χ.val) ∧
        Nonempty ((V₁ ⊗ V₂) ≅ ∐ W) := by
  sorry

end OMA.S_mo_401766
