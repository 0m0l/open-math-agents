import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Do finite tournaments have the extension property for partial automorphisms (EPPA)?

Source: https://link.springer.com/article/10.1007/s00493-025-00179-7
Problem: https://lefttosolve.com/cs/p/eppa-finite-tournaments
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_eppa_finite_tournaments

structure Tour (n : ℕ) where
  r : Fin n → Fin n → Prop
  irrefl : ∀ i, ¬ r i i
  total : ∀ i j, i ≠ j → (r i j ↔ ¬ r j i)
/-- f : partial injective map on A preserving the arcs -/
def PartIso {n} (A : Tour n) (f : Fin n → Option (Fin n)) : Prop :=
  ∀ i j a b, f i = some a → f j = some b → (a = b ↔ i = j) ∧ (A.r i j ↔ A.r a b)
theorem main : ∀ (n : ℕ) (A : Tour n), ∃ (m : ℕ) (B : Tour m) (e : Fin n ↪ Fin m),
  (∀ i j, A.r i j ↔ B.r (e i) (e j)) ∧
  ∀ f, PartIso A f → ∃ g : Equiv.Perm (Fin m),
    (∀ i j, B.r i j ↔ B.r (g i) (g j)) ∧ ∀ i a, f i = some a → g (e i) = e a := by
  sorry

end OMA.S_eppa_finite_tournaments
