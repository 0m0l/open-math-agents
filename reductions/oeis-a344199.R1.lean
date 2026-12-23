import OMAStatements.S_oeis_a344199

namespace OMA.R_oeis_a344199_R1

open OMA.S_oeis_a344199
open Polynomial

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ e r k m : ℕ, Odd r → Odd k → 2 ^ e * r * k < m → (Irreducible (PolyA e r k m) → Irreducible (PolyB e r k m)) ∧ (Irreducible (PolyB e r k m) → (¬ Irreducible (PolyA e r k m) ↔ 1 < Nat.gcd m r ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.gcd m (r * k) → p * orderOf (2 : ZMod p) ∣ m) ∧ (0 < e → Odd m))))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ m : ℕ, 15 < m → ((Irreducible (PolyB 0 3 5 m) ∧ ¬ Irreducible (PolyA 0 3 5 m)) ↔ (Irreducible (PolyB 0 3 5 m) ∧ 6 ∣ m ∧ (5 ∣ m → 20 ∣ m))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344199.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a344199_R1
