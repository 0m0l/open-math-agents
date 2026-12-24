import Mathlib

/-!
Source: https://mathoverflow.net/questions/237187

The question asks for the omitted lemma about a minimal decomposition, including
series with zero coefficients. Write the group law additively, so a ratio is a
difference. A coefficient is either zero (`none`) or a single group monomial.

Clearing coefficient denominators in a nonzero polynomial denominator, and
removing its initial zero coefficients, gives a recurrence with both endpoint
coefficients nonzero. Reversing the denominator coefficients gives the forward
indexing used below. The width `d` of that recurrence can be smaller than the
original denominator degree `m`. The equation is written coefficientwise in
the group ring. Each monomial of a sum of such series has a nonnegative integer
coefficient, so a decomposition of the specified kind assigns each nonzero
coefficient to exactly one summand. A label function records that assignment.
-/

namespace OMA.S_mo_237187

/-- A cleared linear recurrence of width at most the given denominator degree. -/
def HasRecurrence {G : Type*} [AddCommGroup G] (u : ℕ → Option G) (m : ℕ) : Prop :=
  ∃ (d N : ℕ) (q : Fin (d + 1) → G →₀ ℤ), d ≤ m ∧
    q 0 ≠ 0 ∧ q (Fin.last d) ≠ 0 ∧
    ∀ n ≥ N, ∀ a : G, (∑ i : Fin (d + 1),
      (u (n + i.val)).elim 0 (fun b => q i (a - b))) = 0

/-- Nearby terms assigned to the same summand have a finite set of ratios. -/
def BoundedRatios {G : Type*} [AddCommGroup G] (u : ℕ → Option G) (m : ℕ)
    {r : ℕ} (c : ℕ → Fin r) : Prop :=
  ∃ K : Finset G, ∀ i j a b, i ≤ j + m → j ≤ i + m →
      u i = some a → u j = some b → c i = c j → a - b ∈ K

theorem main :
    ∀ {G : Type*} [AddCommGroup G] (u : ℕ → Option G) (m r : ℕ)
      (c : ℕ → Fin r), HasRecurrence u m → BoundedRatios u m c →
      (∀ s (e : ℕ → Fin s), BoundedRatios u m e → r ≤ s) →
      ∀ S : Finset G, ∀ N : ℕ, ∃ n ≥ N,
        ∀ i j a b, n ≤ i → i ≤ n + m → n ≤ j → j ≤ n + m →
          u i = some a → u j = some b → c i ≠ c j → a - b ∉ S := by sorry

end OMA.S_mo_237187
