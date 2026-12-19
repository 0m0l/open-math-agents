import Mathlib

/-!
# Are the corners of amenable Banach algebras amenable?

Source: https://mathoverflow.net/questions/514404
Credit: @Andyi955

The question: *Let A be an amenable Banach algebra, p in A an idempotent. Is pAp amenable?*

Conventions:
* A complex Banach algebra is a complete `NonUnitalNormedRing` over `ℂ` with compatible scalar
  multiplication (`IsScalarTower ℂ A A` and `SMulCommClass ℂ A A`).
* A Banach `A`-bimodule is a complex Banach space `X` equipped with bounded bilinear left and right
  actions `lmul, rmul : A →L[ℂ] (X →L[ℂ] X)` satisfying the bimodule associativity laws, where
  `rmul a x` denotes the right action `x · a`.
* The dual bimodule actions on `StrongDual ℂ X` are `(a · φ)(x) = φ(x · a)` and
  `(φ · a)(x) = φ(a · x)`.
* `A` is amenable (Johnson amenability) if every bounded `ℂ`-linear derivation
  `D : A →L[ℂ] StrongDual ℂ X` into the dual of any Banach `A`-bimodule `X` is inner.
* For an idempotent `p` (`p * p = p`), the corner subalgebra `pAp` equals
  `{a : A | p * a = a ∧ a * p = a}`, which is a closed `NonUnitalSubalgebra ℂ A`, hence a Banach
  algebra with the induced norm.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_514404

/-- A Banach `A`-bimodule structure on a complex normed space `X`, where `lmul a x` is `a · x` and
`rmul a x` is `x · a`. -/
structure BanachBimodule (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  lmul : A →L[ℂ] (X →L[ℂ] X)
  rmul : A →L[ℂ] (X →L[ℂ] X)
  lmul_mul : ∀ a b x, lmul (a * b) x = lmul a (lmul b x)
  rmul_mul : ∀ a b x, rmul (a * b) x = rmul b (rmul a x)
  lmul_rmul : ∀ a b x, lmul a (rmul b x) = rmul b (lmul a x)

/-- Left action of `A` on the dual Banach space `StrongDual ℂ X`: `(a · φ)(x) = φ(x · a)`. -/
noncomputable def BanachBimodule.dualLmul {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ : StrongDual ℂ X) : StrongDual ℂ X :=
  φ.comp (M.rmul a)

/-- Right action of `A` on the dual Banach space `StrongDual ℂ X`: `(φ · a)(x) = φ(a · x)`. -/
noncomputable def BanachBimodule.dualRmul {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ : StrongDual ℂ X) : StrongDual ℂ X :=
  φ.comp (M.lmul a)

/-- Johnson amenability of a complex Banach algebra `A`: every bounded derivation from `A` into the
dual of any Banach `A`-bimodule is inner. -/
def IsAmenable (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X),
    (∀ a b, D (a * b) = M.dualLmul a (D b) + M.dualRmul b (D a)) →
    ∃ φ : StrongDual ℂ X, ∀ a, D a = M.dualLmul a φ - M.dualRmul a φ

/-- The corner `pAp` of a complex Banach algebra `A` determined by an idempotent `p`, realized as
the closed subalgebra `{a : A | p * a = a ∧ a * p = a}`. -/
def cornerSubalgebra (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (p : A) : NonUnitalSubalgebra ℂ A where
  carrier := { a : A | p * a = a ∧ a * p = a }
  mul_mem' := fun {a b} ha hb => by
    exact ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩
  add_mem' := fun {a b} ha hb => by
    exact ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  zero_mem' := ⟨mul_zero p, zero_mul p⟩
  smul_mem' := fun c {a} ha => by
    exact ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩

instance cornerSubalgebra.instNormedSpace (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (p : A) :
    NormedSpace ℂ (cornerSubalgebra A p) where
  norm_smul_le c x := norm_smul_le c (x : A)

instance cornerSubalgebra.instCompleteSpace (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] (p : A) :
    CompleteSpace (cornerSubalgebra A p) := by
  have hcl : IsClosed (cornerSubalgebra A p : Set A) := by
    have h1 : IsClosed { a : A | p * a = a } :=
      isClosed_eq (continuous_const.mul continuous_id) continuous_id
    have h2 : IsClosed { a : A | a * p = a } :=
      isClosed_eq (continuous_id.mul continuous_const) continuous_id
    exact h1.inter h2
  exact hcl.completeSpace_coe

/-- The question of mo-514404, in the affirmative: if `A` is an amenable complex Banach algebra
and `p ∈ A` is an idempotent, then the corner subalgebra `pAp` is amenable. -/
theorem main :
    ∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
      (p : A), p * p = p → IsAmenable A → IsAmenable (cornerSubalgebra A p) := by
  sorry

end OMA.S_mo_514404
