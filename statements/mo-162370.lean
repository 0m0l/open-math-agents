import Mathlib

/-!
# Continuous solutions of the Babbage equation in dimensions at least two

Source: https://mathoverflow.net/questions/162370
Credit: @jaredwilder

READING CHOICES:
- The function acts on real Euclidean n-space, represented by Fin n → ℝ.
- All dimensions n ≥ 2 and all positive iteration counts k are included.
- The Babbage equation f iterated k times equals the identity function on
  the whole space; Function.iterate is Mathlib's iteration operation.
- The question asks for a general characterization of continuous
  solutions. We state a necessary-and-sufficient structural form:
  exactly the finite-order homeomorphisms, whose inverse is itself
  the (k-1)st iterate.
- This is a structural description rather than a geometric
  classification up to conjugacy; no geometric classification is asserted.
-/

namespace OMA.S_mo_162370

theorem main :
    ∀ (n k : ℕ), 2 ≤ n → 0 < k →
      ∀ (f : (Fin n → ℝ) → (Fin n → ℝ)),
        (Continuous f ∧ f^[k] = id) ↔
          ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
            (h : (Fin n → ℝ) → (Fin n → ℝ)) = f ∧
            (h : (Fin n → ℝ) → (Fin n → ℝ))^[k] = id := by
  sorry

end OMA.S_mo_162370
