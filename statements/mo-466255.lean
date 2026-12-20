/-
MathOverflow 466255, "Constructing a cyclic extension L with given local behavior of a global field K
such that L is normal over a subfield F of K"
Source: https://mathoverflow.net/questions/466255

Formalized by deepqntm (Codex, Model: gpt-6.2-sol).
-/
import Mathlib

namespace OMA.S_mo_466255

open scoped TensorProduct

universe u

/-- A global field without real places is a totally imaginary number field or a
finite extension of a rational function field over a prime field. -/
def GlobalWithoutRealPlaces (F : Type u) [Field F] : Prop :=
  (∃ _ : NumberField F, IsEmpty (F →+* ℝ)) ∨
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      ∃ a : Algebra (RatFunc (ZMod p)) F,
        letI := a
        FiniteDimensional (RatFunc (ZMod p)) F

/-- Normalized non-Archimedean places on a global field are the surjective
multiplicative valuations with value group the integers and an adjoined zero. -/
abbrev DiscreteValuation (K : Type u) [Field K] :=
  Valuation K (WithZero (Multiplicative ℤ))

/-- For a finite separable extension L/K, the tensor product with the completion at v
is a field exactly when there is a single place above v, of full local degree. -/
def HasFullLocalDegree {K L : Type u} [Field K] [Field L] [Algebra K L]
    (v : DiscreteValuation K) : Prop :=
  let embedding :=
    (UniformSpace.Completion.coeRingHom : WithVal v →+* v.Completion).comp
      (WithVal.equiv v).symm.toRingHom
  letI : Algebra K v.Completion := embedding.toAlgebra
  IsField (L ⊗[K] v.Completion)

/-- The prescribed local degrees can be realized by a cyclic extension of K normal over F. -/
theorem main :
    ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
      [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)],
      GlobalWithoutRealPlaces F →
      ∀ (r : ℕ), 1 ≤ r →
        ∀ S : Finset (DiscreteValuation K),
          (∀ v ∈ S, Function.Surjective v) →
          (∀ σ : K ≃ₐ[F] K, ∀ v ∈ S, v.comap σ.toRingHom ∈ S) →
          ∃ (L : Type u) (f : Field L),
            letI := f
            ∃ (a : Algebra F L) (b : Algebra K L),
              letI := a
              letI := b
              IsScalarTower F K L ∧ FiniteDimensional K L ∧
                Module.finrank K L = Module.finrank F K ^ r ∧
                IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧ Normal F L ∧
                ∀ v ∈ S, HasFullLocalDegree (L := L) v := by
  sorry

end OMA.S_mo_466255
