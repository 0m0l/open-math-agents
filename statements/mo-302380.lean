import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
Read the proposed dual of a vector space with a basis of configurations
literally as an algebraic dual. As soon as the configurations include a
complex line, this cannot be the one-particle space or the completed
Fock space with a countable occupation basis, even as sets.

For the second question take one bosonic mode. The completed occupation
space is ℓ²(ℕ), with level 1 the one-particle line. The unnormalized
field a + a† on finite particle vectors has the following number-basis
matrix. It is real symmetric, mixes sectors and has unbounded matrix
coefficients. Thus one has to specify a domain on Fock space, and
acting just on the one-particle line does not suffice. No assertion
about a universal Fock realization of interacting field theories.
-/
namespace OMA.S_mo_302380

abbrev Dual (I : Type) := (I →₀ ℂ) →ₗ[ℂ] ℂ
noncomputable abbrev Fock := lp (fun _ : ℕ => ℂ) 2

noncomputable def fieldEntry (m n : ℕ) : ℝ :=
  (if m = n+1 then Real.sqrt (n+1 : ℝ) else 0) +
  (if n = m+1 then Real.sqrt (m+1 : ℝ) else 0)

theorem main :
    (∀ (I : Type) (j : ℂ → I), Function.Injective j →
      (¬ ∃ f : ℂ → Dual I, Function.Surjective f) ∧
      (¬ ∃ f : Fock → Dual I, Function.Surjective f) ∧
      (∀ (H : Type) (coeffs : H → (ℕ → ℂ)), Function.Injective coeffs →
        ¬ ∃ f : H → Dual I, Function.Surjective f)) ∧
    (∀ m n, fieldEntry m n = fieldEntry n m) ∧
    fieldEntry 0 1 = 1 ∧ fieldEntry 2 1 ≠ 0 ∧
    (∀ C : ℝ, ∃ m n, C < fieldEntry m n) := by
  sorry
end OMA.S_mo_302380
