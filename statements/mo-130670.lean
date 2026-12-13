import Mathlib

/-!
# Sparse entry changes in a matrix-vector product

Source: https://mathoverflow.net/questions/130670
Credit: @marcusbuffett

This bound applies to each possible set of changes, hence also when the locations
are sampled uniformly. The numerator of the bound uses the largest β weights
from the known products |Aᵢⱼ pⱼ| rather than an estimate by condition number.
-/

namespace OMA.S_mo_130670

open scoped NNReal Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def weight {n : ℕ} (A : Square n) (p : Fin n → ℝ) (e : Fin n × Fin n) :
    ℝ≥0 := ⟨|A e.1 e.2 * p e.2|, abs_nonneg _⟩

noncomputable def largestWeight {n : ℕ} (A : Square n) (p : Fin n → ℝ) (β : ℕ) :
    ℝ≥0 :=
  ((Finset.univ : Finset (Fin n × Fin n)).powerset.filter (fun E => E.card ≤ β)).sup
    (fun E => ∑ e ∈ E, weight A p e)

theorem main :
    ∀ (n β : ℕ) (A B : Square n) (p : Fin n → ℝ) (E : Finset (Fin n × Fin n)),
      E.card ≤ β →
      (∀ e ∉ E, B e.1 e.2 = A e.1 e.2) →
      (∀ e ∈ E, B e.1 e.2 ∈ ({0, -A e.1 e.2, 2 * A e.1 e.2} : Set ℝ)) →
      A *ᵥ p ≠ 0 →
      ‖WithLp.toLp 2 ((B - A) *ᵥ p)‖ / ‖WithLp.toLp 2 (A *ᵥ p)‖ ≤
        2 * largestWeight A p β / ‖WithLp.toLp 2 (A *ᵥ p)‖ := by sorry

end OMA.S_mo_130670
