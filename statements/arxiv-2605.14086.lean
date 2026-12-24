import Mathlib

/-!
# Rudin-Keisler preorder and its minimum equivalence class on ultrafilters over ω

Source: https://arxiv.org/abs/2605.14086 (unnumbered Fact in `PLS_Paper.tex`, lines 734-735,
citing Goldbring 2022 Exercise 1.6.3)
Credit: @yhay81

Claim: The Rudin-Keisler order (≤_RK) defines a preorder on ultrafilters over ω. In particular,
there exists a minimum =_RK-equivalence class, and an ultrafilter F on ω belongs to this minimum
class if and only if ⋂ F ≠ ∅ (i.e., F is principal).

Conventions:
- ω is modeled as `ℕ`, and ultrafilters over ω as `Ultrafilter ℕ`.
- `rkLe U V` means there exists `f : ℕ → ℕ` with `Ultrafilter.map f V = U` (equivalently,
  `∀ A : Set ℕ, A ∈ U ↔ f ⁻¹' A ∈ V`).
- `rkEq U V` means `rkLe U V ∧ rkLe V U`.
- `⋂ F` is `⋂₀ (F : Set (Set ℕ))`, i.e., `{n : ℕ | ∀ A ∈ F, n ∈ A}`.
- The minimum class statement asserts that there exists an ultrafilter `M` with `∀ G, rkLe M G`,
  and for every ultrafilter `F`, `rkEq F M` (and hence `∀ G, rkLe F G`) holds iff `(⋂ F).Nonempty`.

Not stated here: Theorems A, B, E, F and the Gamified Katětov / computable reduction orders.
-/

namespace OMA.S_arxiv_2605_14086

/-- Rudin-Keisler preorder on ultrafilters over `ℕ`: `U ≤_RK V` iff `U` is the pushforward
of `V` along some function `f : ℕ → ℕ`. -/
def rkLe (U V : Ultrafilter ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Ultrafilter.map f V = U

/-- Rudin-Keisler equivalence on ultrafilters over `ℕ`. -/
def rkEq (U V : Ultrafilter ℕ) : Prop :=
  rkLe U V ∧ rkLe V U

theorem main :
    (∀ U : Ultrafilter ℕ, rkLe U U) ∧
    (∀ U V W : Ultrafilter ℕ, rkLe U V → rkLe V W → rkLe U W) ∧
    (∃ M : Ultrafilter ℕ,
      (∀ G : Ultrafilter ℕ, rkLe M G) ∧
      (∀ F : Ultrafilter ℕ,
        (rkEq F M ↔ (⋂₀ {A : Set ℕ | A ∈ F}).Nonempty) ∧
        ((∀ G : Ultrafilter ℕ, rkLe F G) ↔ (⋂₀ {A : Set ℕ | A ∈ F}).Nonempty))) := by
  sorry

end OMA.S_arxiv_2605_14086
