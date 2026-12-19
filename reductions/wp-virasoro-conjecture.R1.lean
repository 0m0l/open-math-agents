import OMAStatements.S_wp_virasoro_conjecture

namespace OMA.R_wp_virasoro_conjecture_R1

open OMA.S_wp_virasoro_conjecture

/-- Genus-zero Virasoro conjecture (`g = 0`): all logarithmic Virasoro constraints vanish in genus
zero for every smooth projective complex variety. -/
def H1 : Prop :=
  ∀ (X : Base) (d : ℕ), Variety X d →
  ∀ (K : Character) (TX : Space X), Bundle TX d → Tangent TX →
  ∀ (N : ℕ) (B : HodgeBasis X d N) (T : Target X d N K TX B),
  ∀ (r : ℕ) (β : Chain X 2), Cycle 2 β →
  ∀ s : List (Mark N),
    linearTerm T r 0 β s + quadraticTerm T r 0 β s + scalarTerm T r 0 β s = 0

/-- Higher-genus low-operator Virasoro constraints (`1 ≤ g` and `r ≤ 1`, corresponding to the
string and divisor/dilaton constraints `L_{-1}, L_0`). -/
def H2 : Prop :=
  ∀ (X : Base) (d : ℕ), Variety X d →
  ∀ (K : Character) (TX : Space X), Bundle TX d → Tangent TX →
  ∀ (N : ℕ) (B : HodgeBasis X d N) (T : Target X d N K TX B),
  ∀ (r g : ℕ), r ≤ 1 → 1 ≤ g → ∀ (β : Chain X 2), Cycle 2 β →
  ∀ s : List (Mark N),
    linearTerm T r g β s + quadraticTerm T r g β s + scalarTerm T r g β s = 0

/-- Higher-genus higher-Virasoro constraints (`1 ≤ g` and `2 ≤ r`): the open core of the Virasoro
conjecture for `L_k` (`k ≥ 1`). -/
def H3 : Prop :=
  ∀ (X : Base) (d : ℕ), Variety X d →
  ∀ (K : Character) (TX : Space X), Bundle TX d → Tangent TX →
  ∀ (N : ℕ) (B : HodgeBasis X d N) (T : Target X d N K TX B),
  ∀ (r g : ℕ), 2 ≤ r → 1 ≤ g → ∀ (β : Chain X 2), Cycle 2 β →
  ∀ s : List (Mark N),
    linearTerm T r g β s + quadraticTerm T r g β s + scalarTerm T r g β s = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_virasoro_conjecture.main := by
  intro hG0 hLow hHigh X d hV K TX hB hTan N B T r g β hCyc s
  by_cases hg0 : g = 0
  · subst hg0
    exact hG0 X d hV K TX hB hTan N B T r β hCyc s
  · have hg1 : 1 ≤ g := by omega
    by_cases hr1 : r ≤ 1
    · exact hLow X d hV K TX hB hTan N B T r g hr1 hg1 β hCyc s
    · exact hHigh X d hV K TX hB hTan N B T r g (by omega) hg1 β hCyc s

end OMA.R_wp_virasoro_conjecture_R1
