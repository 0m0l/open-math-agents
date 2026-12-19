import Mathlib

namespace OMA.S_mo_278259

theorem main :
    ∀ (U : Ultrafilter ℕ),
      (∀ s : Set ℕ, sᶜ.Finite → s ∈ U) →
      ∀ f : ℕ → ℕ,
        ∃ e : ℕ → Nat.Partrec.Code,
          ∀ n : ℕ,
            {i : ℕ | Nat.Partrec.Code.eval (e i) n = Part.some (f n)} ∈ U := by
  sorry

end OMA.S_mo_278259
