import Mathlib

/-!
# An obstruction to comparability of ultrafilters by their possible ultraproducts

Source: https://mathoverflow.net/questions/407424
Noah Schweber, MathOverflow, CC BY-SA 4.0.

For the preorder in the question on nonprincipal ultrafilters on
the naturals, comparability in either direction forces equality of
the lower cofinalities of the nonstandard integers. We also prove
that all uncountable regular cardinals up to the continuum occur.
In particular, if CH fails the preorder has incomparable elements.
This supplies an invariant and a separation, leaving open finer
classification within each value of the invariant.

The realization part is a special case of Shelah, Classification
Theory, VI.3.12. See also M. Malliaris, Persistence and Regularity
in Unstable Model Theory, Theorem G, page 32.
https://math.uchicago.edu/~mem/Malliaris-Thesis.pdf
-/

namespace OMA.S_mo_407424

open FirstOrder Filter Cardinal

/-- All signatures with finitely many symbols, with no countability
restriction on the nonempty factor structures. -/
def Below (U V : Ultrafilter ℕ) : Prop :=
  ∀ (L : FirstOrder.Language.{0,0}) [Finite L.Symbols] (A : ℕ → Type)
    [∀ n, L.Structure (A n)] [∀ n, Nonempty (A n)],
      ∃ (B : ℕ → Type) (_ : ∀ n, L.Structure (B n)) (_ : ∀ n, Nonempty (B n)),
        Nonempty ((U : Filter ℕ).Product A ≃[L] (V : Filter ℕ).Product B)

/-- A family of size #I never suffices to be coinitial above all standard
integers. This is equivalent to #I being below the lower cofinality. -/
def HasBound (U : Ultrafilter ℕ) (I : Type) : Prop :=
  ∀ f : I → ℕ → ℕ, (∀ a, Tendsto (f a) (U : Filter ℕ) atTop) →
    ∃ g : ℕ → ℕ, Tendsto g (U : Filter ℕ) atTop ∧
      ∀ a, ∀ᶠ n in (U : Filter ℕ), g n < f a n

theorem main :
    (∀ U V : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite → (V : Filter ℕ) ≤ cofinite →
      Below U V → ∀ I : Type, HasBound U I ↔ HasBound V I) ∧
    (∀ κ : Cardinal.{0}, κ.IsRegular → ℵ₀ < κ → κ ≤ 𝔠 →
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
        ∀ I : Type, HasBound U I ↔ #I < κ) ∧
    ((ℵ₁ : Cardinal.{0}) < 𝔠 → ∃ U V : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
      (V : Filter ℕ) ≤ cofinite ∧ ¬ Below U V ∧ ¬ Below V U) := by
  sorry

end OMA.S_mo_407424
