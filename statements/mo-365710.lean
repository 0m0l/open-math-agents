import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Gelfand–Kirillov conjecture in type C

Source: https://mathoverflow.net/questions/365710
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the type C part of the first question. The standard symplectic Lie
algebra is of type C. Its enveloping algebra and a Weyl algebra over a purely
transcendental extension of the ground field are required to have a common
division ring of fractions, with the ground-field embeddings agreeing.
-/

namespace OMA.S_mo_365710

/-- The noncommutative polynomial algebra on positions and derivatives. -/
abbrev Operators (K : Type) [Field K] (r : ℕ) :=
  FreeAlgebra K (Fin r ⊕ Fin r)

/-- Relations presenting the Weyl algebra with r pairs of generators. -/
inductive WeylRel (K : Type) [Field K] (r : ℕ) : Operators K r → Operators K r → Prop
  | positions (i j : Fin r) :
      WeylRel K r (FreeAlgebra.ι K (.inl i) * FreeAlgebra.ι K (.inl j))
        (FreeAlgebra.ι K (.inl j) * FreeAlgebra.ι K (.inl i))
  | derivatives (i j : Fin r) :
      WeylRel K r (FreeAlgebra.ι K (.inr i) * FreeAlgebra.ι K (.inr j))
        (FreeAlgebra.ι K (.inr j) * FreeAlgebra.ι K (.inr i))
  | mixed (i j : Fin r) :
      WeylRel K r (FreeAlgebra.ι K (.inr i) * FreeAlgebra.ι K (.inl j))
        (FreeAlgebra.ι K (.inl j) * FreeAlgebra.ι K (.inr i) + if i = j then 1 else 0)

/-- The Weyl algebra is the quotient by the position and derivative relations. -/
abbrev WeylAlgebra (K : Type) [Field K] (r : ℕ) :=
  (ringConGen (WeylRel K r)).Quotient

/-- An embedding into a skew field in which every element is a right fraction. -/
def IsFractionEmbedding {A D : Type} [Ring A] [DivisionRing D] (f : A →+* D) : Prop :=
  Function.Injective f ∧ ∀ x : D, ∃ a b : A, b ≠ 0 ∧ x = f a * (f b)⁻¹

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 2 ≤ n →
      ∃ (r s : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra K D),
        let L := FractionRing (MvPolynomial (Fin s) K)
        ∃ (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) →ₐ[K] D)
          (g : WeylAlgebra L r →+* D), IsFractionEmbedding f.toRingHom ∧
          IsFractionEmbedding g ∧ ∀ k : K,
            g (algebraMap L (WeylAlgebra L r)
              (algebraMap (MvPolynomial (Fin s) K) L (MvPolynomial.C k))) = algebraMap K D k := by
  sorry

end OMA.S_mo_365710
