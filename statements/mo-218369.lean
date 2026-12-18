import Mathlib
/-! # Laurent and power series over the field with one element?
https://mathoverflow.net/questions/218369

In the pointed monoid the Rees quotient modulo powers of t discards every
monomial of degree at least the cutoff. Compatible jets have unique lifts;
inverting t then gives the Laurent object.
-/
namespace OMA.S_mo_218369
abbrev P := WithZero (Multiplicative ℕ)
abbrev L := WithZero (Multiplicative ℤ)
def t : P := ↑(Multiplicative.ofAdd (1 : ℕ))
def mon (n : ℤ) : L := ↑(Multiplicative.ofAdd n)
def jet (n : ℕ) (p : P) : P := match p with
  | none => 0
  | some k => if k.toAdd < n then some k else 0
theorem main : (∀ j : ℕ → P, (∀ n m, n ≤ m → jet n (j m) = j n) →
    ∃! p : P, ∀ n, jet n p = j n) ∧ ∀ (M : Type*) [CommMonoidWithZero M],
    (∀ a : M, ∃! f : P →*₀ M, f t = a) ∧
    (∀ f : P →*₀ M, IsUnit (f t) ↔ ∃! g : L →*₀ M,
      ∀ n : ℕ, g (mon n) = f (t ^ n)) := by sorry
end OMA.S_mo_218369
