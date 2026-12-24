import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A mod-p Galois representation over a totally real cubic field

Source: https://mathoverflow.net/questions/430497
Credit: @sturdy4days

We ask for the finite Galois extension `L/K` cut out by the kernel of the
representation. A faithful representation of `Gal(L/K)` inflates to a
continuous representation of the absolute Galois group. It is unramified at
all places above `p` precisely when their ramification indices in `L/K` are one.
An ordering of the three real embeddings records the determinant signs. For
an extension `v` of a real embedding, the identity `v (c x) = conj (v x)`
identifies the image of its complex conjugation in the finite Galois group.
-/

open scoped NumberField

namespace OMA.S_mo_430497

theorem main : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    Module.finrank ℚ K = 3 →
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧
      ∃ ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
        Function.Injective ρ ∧
        (∀ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
          (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 → A ∈ ρ.range) ∧
        (∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P →
          P.ramificationIdx (𝓞 K) = 1) ∧
        ∃ e : Fin 3 ≃ (K →+* ℝ), ∀ i : Fin 3,
          ∃ (v : L →+* ℂ) (c : L ≃ₐ[K] L),
            (∀ x : K, v (algebraMap K L x) = ((e i x : ℝ) : ℂ)) ∧
            (∀ x : L, v (c x) = star (v x)) ∧
            (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
              (if i = 2 then 1 else -1) := by
  sorry

end OMA.S_mo_430497
