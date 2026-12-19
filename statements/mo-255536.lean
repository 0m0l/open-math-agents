import Mathlib
/-! # Equations in finite subgroups of unitary groups
https://mathoverflow.net/questions/255536
-/
namespace OMA.S_mo_255536
open Matrix
/-- Every admissible uniform exponent is divisible by each cycle length below the dimension. -/
theorem main : ∀ (n m : ℕ), 0 < m →
    (∀ (G : Subgroup (unitaryGroup (Fin n) ℂ)), Finite G → ∀ u v : G, Commute (u^m) (v^m)) →
    ∀ k : ℕ, 2 ≤ k → k < n → k ∣ m := by sorry
end OMA.S_mo_255536
