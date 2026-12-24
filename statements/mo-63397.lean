import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Source: https://mathoverflow.net/questions/63397
Credit: @Kay0k1

Split local CM lattice calculation, in integral coordinates for the
two factors. Use the order L_m of pairs congruent modulo conductor m,
with first axis the connected direction at the ordinary prime p.
The primitive axis vector is (m,0). Dividing it by p and adjoining it
models quotient by the canonical line; we clear denominators by p.

We determine all relations on the new generator modulo p L_m, the
enlarged lattice itself, and its full integral diagonal multiplier
ring: the conductor loses one factor p if present and otherwise stays
unchanged. The statement works with integer lattices in the split
algebra, not a global splitting of the imaginary quadratic field.
Identification of the connected direction and the CM lattice model
are inputs; no reduction or uniformization theorem is asserted.
-/

namespace OMA.S_mo_63397

def orderL (m x y : ℤ) : Prop := m ∣ x - y

def enlarged (m p x y : ℤ) : Prop :=
  ∃ a b k : ℤ, orderL m a b ∧ x = p * a + k * m ∧ y = p * b

def multiplier (L : ℤ → ℤ → Prop) (a b : ℤ) : Prop :=
  ∀ x y, L x y → L (a * x) (b * y)

theorem main :
    ∀ m p : ℤ, m ≠ 0 → p ≠ 0 →
      (∀ k : ℤ, (∃ x y, orderL m x y ∧ k * m = p * x ∧ (0 : ℤ) = p * y) ↔ p ∣ k) ∧
      (∀ x y, enlarged m p x y ↔ p ∣ y ∧ orderL m x y) ∧
      (∀ a b, multiplier (orderL m) a b ↔ orderL m a b) ∧
      (∀ a b, multiplier (enlarged m p) a b ↔ m ∣ p * (a - b)) ∧
      (IsCoprime m p → ∀ a b, multiplier (enlarged m p) a b ↔ orderL m a b) ∧
      (∀ d, m = p * d → ∀ a b, multiplier (enlarged m p) a b ↔ orderL d a b) := by
  sorry

end OMA.S_mo_63397
