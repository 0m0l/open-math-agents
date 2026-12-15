import Mathlib

/-!
# Explicit separability idempotent for the center of a separable algebra

Source: https://mathoverflow.net/questions/415222
Credit: @bufoproover

Let `k` be a commutative ring and `A` an associative unital `k`-algebra.
The multiplication map from `A ⊗ₖ Aᵐᵒᵖ` to `A` sends `x ⊗ op y` to
`xy`. The algebra `A` is separable over `k` if this map has a section
linear over `A ⊗ₖ Aᵐᵒᵖ`, with the tensor product acting on `A` by left
and right multiplication. A separability idempotent is the image of `1`
under such a section. Equivalently, it maps to `1` under multiplication
and satisfies `(a ⊗ 1)e = (1 ⊗ op a)e` for every `a` in `A`.

Auslander and Goldman, Theorem 2.3, show that the center `Z(A)` is
separable over `k` whenever `A` is. Given a separability idempotent for
`A`, can one give an explicit formula for a separability idempotent
for `Z(A)`? The formula is allowed to use the chosen idempotent of `A`,
even though the idempotent of the commutative algebra `Z(A)` is unique.

The affirmative statement uses an arbitrary finite presentation
`e = ∑ i, xᵢ ⊗ op yᵢ` and sets `r(a) = ∑ i, xᵢ a yᵢ`, viewed in
`Z = Z(A)`. It asserts that these values lie in `Z` and that one can
choose a finite `Z`-dual basis `(vⱼ, φⱼ)` of `A`. Here `Z` acts on `A`
by multiplication through the inclusion, and the dual basis condition
is `∑ j, φⱼ(a) • vⱼ = a` for every `a` in `A`. The output
`∑ i, ∑ j, φⱼ(xᵢ) ⊗ op (r(vⱼ yᵢ))` must satisfy the same separability
identities in `Z ⊗ₖ Zᵐᵒᵖ`. The indices run over `Fin n` and `Fin m`,
respectively, with `n` and `m` natural numbers and empty sums allowed.
-/

namespace OMA.S_mo_415222

open scoped BigOperators TensorProduct

def IsSeparabilityIdempotent (k : Type*) (B : Type*)
    [CommRing k] [Ring B] [Algebra k B] (e : B ⊗[k] Bᵐᵒᵖ) : Prop :=
  (AlgHom.mulLeftRight k B e) (1 : B) = 1 ∧
    ∀ b : B,
      (b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) * e =
        ((1 : B) ⊗ₜ[k] MulOpposite.op b) * e

theorem main :
    ∀ (k : Type*) (A : Type*) [CommRing k] [Ring A] [Algebra k A]
      (e : A ⊗[k] Aᵐᵒᵖ), IsSeparabilityIdempotent k A e →
      ∀ (n : ℕ) (x y : Fin n → A),
        e = (∑ i, x i ⊗ₜ[k] MulOpposite.op (y i)) →
        let Z := ↥(Subalgebra.center k A)
        letI : Module Z A := (Subalgebra.center k A).val.toRingHom.toModule
        ∃ hcentral : (∀ a : A, (∑ i, x i * a * y i) ∈ Subalgebra.center k A),
          let r (a : A) : Z := ⟨(∑ i, x i * a * y i), hcentral a⟩
          ∃ (m : ℕ) (v : Fin m → A) (φ : Fin m → (A →ₗ[Z] Z)),
            (∀ a : A, (∑ j, φ j a • v j) = a) ∧
              IsSeparabilityIdempotent k Z
                (∑ i, ∑ j, φ j (x i) ⊗ₜ[k] MulOpposite.op (r (v j * y i))) := by
  sorry

end OMA.S_mo_415222
