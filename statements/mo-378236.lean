import Mathlib

/-!
# Joint cycle lengths for a noncrossing permutation and its complement

Source: https://mathoverflow.net/questions/378236

The question counts permutations by both cycle profiles, including fixed
points. The complement here is the source's inverse long cycle composed
with the permutation. This is the two-factor case of Goulden and Jackson (1992), Theorem 3.2.
The formula clears factorial denominators and includes the zero case
for incompatible profiles.
-/

namespace OMA.S_mo_378236

open Equiv

noncomputable def cyclesOfLength {n : ℕ} (g : Perm (Fin n)) (d : ℕ) : ℕ :=
  if d = 1 then n - g.support.card else g.cycleType.count d

def profileOfSize {n : ℕ} (a : Fin n → ℕ) : Prop :=
  (∑ i : Fin n, (i.val + 1) * a i) = n

def cycleTotal {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, a i

noncomputable def jointCount {n : ℕ} (a b : Fin n → ℕ) : ℕ :=
  Nat.card {g : Perm (Fin n) //
    (∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) ∧
    (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1) = b i) ∧
    cycleTotal a + cycleTotal b = n + 1}

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℕ),
    (profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = n + 1 →
      jointCount a b * (∏ i : Fin n, (a i).factorial * (b i).factorial) =
        n * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial) ∧
    (¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = n + 1) →
      jointCount a b = 0) := by
  sorry

end OMA.S_mo_378236
