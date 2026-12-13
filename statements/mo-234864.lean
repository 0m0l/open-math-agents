import Mathlib

/-!
# Renyi entropy: additivity for independent variables, failure of subadditivity
Source: https://mathoverflow.net/questions/234864
The asker asks how the alpha-Renyi entropy of a joint distribution relates to the
sum of the Renyi entropies of its parts. The claim below answers this:
(1) for independent parts (a product distribution) Renyi entropy is exactly additive, for every
    order alpha > 0, alpha different from 1;
(2) in general there is no subadditivity: for alpha = 2 there is a joint distribution on two
    bits whose joint Renyi entropy strictly exceeds the sum of the two marginal entropies.
Both parts are classical facts about Renyi entropies.
-/

namespace OMA.S_mo_234864

/-- Renyi entropy of order `α` of a finite weight function (natural logarithm). -/
noncomputable def renyi (α : ℝ) {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  (1 / (1 - α)) * Real.log (∑ i, p i ^ α)

theorem main :
    (∀ α : ℝ, 0 < α → α ≠ 1 → ∀ (m n : ℕ) (p : Fin m → ℝ) (q : Fin n → ℝ),
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
      renyi α (fun x : Fin m × Fin n => p x.1 * q x.2) = renyi α p + renyi α q) ∧
    (∃ P : Fin 2 × Fin 2 → ℝ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      renyi 2 P > renyi 2 (fun i => ∑ j, P (i, j)) + renyi 2 (fun j => ∑ i, P (i, j))) := by
  sorry

end OMA.S_mo_234864
