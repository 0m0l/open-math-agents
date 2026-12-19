import Mathlib

/-!
# Non-degeneracy of the reparametrisation in the genus-4 Howe curve construction

Source: arXiv:2604.18074 (Generalized Howe curves of genus 4, 5, and 6 with completely
decomposable Jacobians), Section 3 (genus 4), the unnumbered lemma following the equation
labelled `st_for_genus4`. Let `K` be a field in which `2 ≠ 0`, and let `λ₁, λ₃ ∈ K` satisfy the
conditions of the paper's equation `(lambda)`: `λ₁, λ₃ ∉ {0, 1}`, `λ₁ ≠ λ₃`, `λ₁^2 ≠ λ₃`,
`D := λ₁^2 - 2λ₁ + λ₃ ≠ 0` and `2λ₁λ₃ - λ₁^2 - λ₃ ≠ 0`. Put
`s = (λ₁^2 - λ₃)/D` and `t = (2λ₁λ₃ - λ₁^2 - λ₃)/D`. Then `s, t ∉ {0, 1, -1}` and `s^2 ≠ t^2`.

This is a routine lemma inside the paper, not its main theorem.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2604_18074

theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ l₁ l₃ : K,
    l₁ ≠ 0 → l₁ ≠ 1 → l₃ ≠ 0 → l₃ ≠ 1 → l₁ - l₃ ≠ 0 →
    l₁ ^ 2 - l₃ ≠ 0 → l₁ ^ 2 - 2 * l₁ + l₃ ≠ 0 →
    2 * l₁ * l₃ - l₁ ^ 2 - l₃ ≠ 0 → ∀ s t : K,
    s = (l₁ ^ 2 - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) →
    t = (2 * l₁ * l₃ - l₁ ^ 2 - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) →
    s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ s ^ 2 ≠ t ^ 2 := by
  sorry

end OMA.S_arxiv_2604_18074
