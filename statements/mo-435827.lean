import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Derived ℓ-completion of Q_ℓ sheaf?

Source: https://mathoverflow.net/questions/435827

The question asks why the naive `ℓ`-adic completion `lim_n (A ⊗_ℤ ℤ/ℓ^n)` vanishes when `A`
has field/`ℚ_ℓ`-coefficients, and Scholze's explanation in the answer notes that instead one
works with an integral structure and inverts `ℓ` (which kills all `ℓ`-power torsion and
satisfies the universal property of localization at `ℓ`). Here we formalize both halves:
1. If `A` is a `ℤ`-module on which multiplication by `ℓ : ℕ` is surjective (in particular, any
   `ℚ`-vector space with `ℓ ≠ 0`), then `A ⊗_ℤ ZMod (ℓ ^ n)` is trivial (`∀ z, z = 0`) for
   every `n : ℕ`.
2. For any `ℤ`-module `M`, localizing at `Submonoid.powers (ℓ : ℤ)` kills every `ℓ`-power
   torsion element (`(ℓ ^ n : ℤ) • x = 0 → mk x 1 = 0`), and any `ℤ`-linear map `f : M →ₗ[ℤ] N`
   into a `ℤ`-module `N` on which multiplication by `(ℓ : ℤ)` is bijective factors uniquely
   through `LocalizedModule.mkLinearMap (Submonoid.powers (ℓ : ℤ)) M`.
-/

open TensorProduct

namespace OMA.S_mo_435827

/-- Naive `ℓ`-adic quotients `A ⊗_ℤ ℤ/ℓ^n` vanish whenever `ℓ` acts surjectively on `A`,
whereas inverting `ℓ` on an integral `ℤ`-module `M` kills `ℓ`-power torsion and satisfies the
universal property for maps to modules where `ℓ` acts bijectively. -/
theorem main :
    (∀ (ℓ : ℕ) (A : Type) [AddCommGroup A],
      (∀ a : A, ∃ b : A, ℓ • b = a) →
      ∀ (n : ℕ) (z : A ⊗[ℤ] ZMod (ℓ ^ n)), z = 0) ∧
    (∀ (ℓ : ℕ) (M : Type) [AddCommGroup M],
      (∀ (x : M) (n : ℕ), (ℓ ^ n) • x = 0 →
        LocalizedModule.mk x (1 : Submonoid.powers (ℓ : ℤ)) = 0) ∧
      (∀ (N : Type) [AddCommGroup N] (f : M →+ N),
        Function.Bijective (fun y : N => (ℓ : ℤ) • y) →
        ∃! g : LocalizedModule (Submonoid.powers (ℓ : ℤ)) M →+ N,
          ∀ x : M, g (LocalizedModule.mk x (1 : Submonoid.powers (ℓ : ℤ))) = f x)) := by
  sorry

end OMA.S_mo_435827
