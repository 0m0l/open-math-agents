import Mathlib

/-!
# Sieving the values of an arithmetic sequence which is infinitely many times $1$

Source: https://mathoverflow.net/questions/299073
Credit: @marcusbuffett

Partitioning by the least prime factor gives an exact finite sum with
integer arguments. With no other restriction on the sequence, every
subset of the finite index interval is possible, even for sequences
that equal one from some point on.
-/

namespace OMA.S_mo_299073

/-- Indices counted in the question. -/
def surviving (a : ℕ → ℕ) (x y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => 1 < a n ∧ Nat.Coprime (a n) (primorial y))

theorem main :
    (∀ (a : ℕ → ℕ) (x y : ℕ),
      (surviving a x y).card =
        ∑ p ∈ Finset.Ioc y ((Finset.Icc 1 x).sup a),
          ((Finset.Icc 1 x).filter (fun n => 1 < a n ∧ (a n).minFac = p)).card) ∧
    (∀ (x y : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 x →
      ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧
        (∀ N, ∃ n ≥ N, a n = 1) ∧ surviving a x y = S) := by
  sorry

end OMA.S_mo_299073
