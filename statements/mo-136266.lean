import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Quotient.Defs

namespace OMA.S_mo_136266

/-- The ideal of finitely supported sequences in the countable product of fields `ℕ → K`. -/
def finSuppIdeal (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {f : ℕ → K | (Function.support f).Finite}
  add_mem' hf hg := (hf.union hg).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' c _ hf := hf.subset (fun n hn => by
    simp only [Function.mem_support, smul_eq_mul] at hn ⊢
    exact right_ne_zero_of_mul hn)

/--
Global dimension of fields versus countable products of fields (MathOverflow 136266):
1. Over any field `K`, every `K`-module is projective (global dimension `0` in ZFC).
2. By contrast, for the countable product of fields `R = ℕ → K`:
   - `R` is von Neumann regular (`∀ f, ∃ g, f * g * f = f`),
   - yet the canonical surjection `R →ₗ[R] R ⧸ finSuppIdeal K` does not split (so
     `R ⧸ finSuppIdeal K` is not projective, witnessing global dimension `≥ 1`).
-/
theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], Module.Projective K V) ∧
    (∀ (K : Type) [Field K],
      (∀ f : ℕ → K, ∃ g : ℕ → K, f * g * f = f) ∧
      ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
          (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id) := by
  sorry

end OMA.S_mo_136266
