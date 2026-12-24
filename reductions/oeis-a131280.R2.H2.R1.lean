import OMAReductions.R_oeis_a131280_R2
import Mathlib

/-!
# Pollock’s even tail via interval extension and parity pairing

Credit: @pankajarm. Pollock's conjecture as recorded in the comment on
https://oeis.org/A131280 and formalized by @JeremyDevs, even tail of
@hafidh561's PR #153768. We allow index zero throughout.

H1 computes a fivefold sumset as a bit mask for indices 0 through 128.
H2 uses the exact gap O(k+1) - O(k) = 2k(k+1)+1. Translates of the
interval overlap or touch. Adding one summand at a time extends the
range first to 1,782,708,684 and then to 17,742,042,186,219.

For the remaining even inputs, compare the symmetric-pair construction
of @yxchen-leo in PR #303241. Here the criterion is necessary too.
From any three indices, pair two of like parity. Carry the remaining
index forward twice more. The final unpaired index is even and the
pairs have integral centres and offsets. Thus H4 involves a bounded
diagonal ternary quadratic form, without a regularity assumption or
a prescribed list of forms. This infinite tail remains open.
-/

open Finset
open scoped BigOperators

namespace OMA.R_oeis_a131280_R2_H2_R1

/-- An interval in the fivefold sumset. -/
def H1 : Prop :=
  ∀ n : ℕ, 11580 ≤ n → n ≤ 3863153 → (∃ f : Fin 5 → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n)

/-- Grow a covered interval by an extra octahedral summand. -/
def H2 : Prop :=
  ∀ j L U K : ℕ, 2 * K^2 + L ≤ U →
    (∀ n : ℕ, L ≤ n → n ≤ U → (∃ f : Fin j → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n)) →
    ∀ n : ℕ, L ≤ n → n ≤ (K * (2 * K^2 + 1) / 3) + U → (∃ f : Fin (j+1) → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n)

/-- A lossless parity decomposition for even targets. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 2 = 0 →
    ((∃ f : Fin 7 → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n) ↔ ∃ t a b c x y z : ℕ, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧
      n = ((2*t) * (2 * (2*t)^2 + 1) / 3) + 2*((a * (2 * a^2 + 1) / 3) + (b * (2 * b^2 + 1) / 3) + (c * (2 * c^2 + 1) / 3)) + 4*(a*x^2 + b*y^2 + c*z^2))

/-- Bounded ternary representation after selecting three centres and one even index. -/
def H4 : Prop :=
  ∀ n : ℕ, 17742042186219 < n → n % 2 = 0 →
    ∃ t a b c x y z : ℕ, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧
      n = ((2*t) * (2 * (2*t)^2 + 1) / 3) + 2*((a * (2 * a^2 + 1) / 3) + (b * (2 * b^2 + 1) / 3) + (c * (2 * c^2 + 1) / 3)) + 4*(a*x^2 + b*y^2 + c*z^2)

theorem interval (base : H1) (grow : H2) :
    ∀ n : ℕ, 11580 ≤ n → n ≤ 17742042186219 → (∃ f : Fin 7 → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n) := by
  have six : ∀ n : ℕ, 11580 ≤ n → n ≤ 1782708684 → (∃ f : Fin 6 → ℕ, ∑ i, f i * (2 * (f i)^2 + 1) / 3 = n) := by
    have h := grow 5 11580 3863153 1387 (by decide) base
    rw [show (1387 * (2 * 1387^2 + 1) / 3) + 3863153 = 1782708684 by decide] at h
    exact h
  have h := grow 6 11580 1782708684 29855 (by decide) six
  rw [show (29855 * (2 * 29855^2 + 1) / 3) + 1782708684 = 17742042186219 by decide] at h
  exact h

theorem converse (pair : H3) (h : OMA.R_oeis_a131280_R2.H2) : H4 := by
  intro n hn he
  exact (pair n he).mp (h n (by omega) he)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a131280_R2.H2 := by
  intro base grow pair tail n hn he
  rcases le_or_gt n 17742042186219 with h | h
  · exact interval base grow n (by omega) h
  · exact (pair n he).mpr (tail n h he)

end OMA.R_oeis_a131280_R2_H2_R1
