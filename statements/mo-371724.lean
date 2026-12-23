import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Polynomial.Basic

/-! # Trivial extension algebras T(B) = B ⊕ D(B): T(K) ≅ K[x]/(x²) and K[x]/(x³) is not a trivial extension
Source: https://mathoverflow.net/questions/371724
Credit: @yhay81

For a finite-dimensional algebra $B$ over a field $K$, the trivial extension $T(B)$ has
underlying $K$-vector space $B \oplus D(B)$ where $D(B) = \mathrm{Hom}_K(B, K)$ and
multiplication $(a, q)(a', q') = (a a', a \cdot q' + q \cdot a')$, where
$(a \cdot q')(x) = q'(x a)$ and $(q \cdot a')(x) = q(a' x)$.
1. This multiplication defines an associative unital ring structure on $B \times D(B)$
   with unit $(1, 0)$, and $\dim_K T(B) = 2 \dim_K B$ is always even.
2. For $B = K$, $T(K)$ is isomorphic as a $K$-algebra to $K[X]/(X^2)$.
3. For every finite-dimensional $K$-algebra $B$, $K[X]/(X^3)$ (which has dimension $3$)
   is not $K$-linearly isomorphic (hence not $K$-algebra isomorphic) to $T(B)$.
-/
namespace OMA.S_mo_371724

def trivialExtMul {K B : Type} [Field K] [Ring B] [Algebra K B]
    (x y : B × Module.Dual K B) : B × Module.Dual K B :=
  (x.1 * y.1,
    { toFun := fun b => y.2 (b * x.1) + x.2 (y.1 * b)
      map_add' := fun b₁ b₂ => by
        simp only [add_mul, mul_add, map_add]
        ring
      map_smul' := fun r b => by
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_add,
          RingHom.id_apply] })

theorem main :
    ∀ (K : Type) [Field K],
      (∀ (B : Type) [Ring B] [Algebra K B] [Module.Finite K B],
        Module.finrank K (B × Module.Dual K B) = 2 * Module.finrank K B ∧
        ∃ (R : Ring (B × Module.Dual K B)),
          R.toAddCommGroup = (inferInstance : AddCommGroup (B × Module.Dual K B)) ∧
          R.one = (1, 0) ∧
          ∀ x y, @HMul.hMul _ _ _ (@instHMul _ R.toMul) x y = trivialExtMul x y) ∧
      (∃ e : (K × Module.Dual K K) ≃ₗ[K]
          (Polynomial K ⧸ Ideal.span ({(Polynomial.X : Polynomial K) ^ 2} : Set (Polynomial K))),
        e (1, 0) = 1 ∧
        ∀ x y, e (trivialExtMul x y) = e x * e y) ∧
      (∀ (B : Type) [Ring B] [Algebra K B] [Module.Finite K B],
        IsEmpty ((B × Module.Dual K B) ≃ₗ[K]
          (Polynomial K ⧸ Ideal.span ({(Polynomial.X : Polynomial K) ^ 3} : Set (Polynomial K))))) := by
  sorry

end OMA.S_mo_371724
