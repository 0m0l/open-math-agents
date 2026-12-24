import OMAReductions.R_mo_510858_R1

namespace OMA.R_mo_510858_R1_H2_R1

open Filter SimpleGraph
open OMA.S_mo_510858 (expectedIntersections QuasiIsometricToLattice)

/-- Low-degree graphs (`d ≤ 4`). -/
def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
    G.Connected → 0 < d → d ≤ 4 → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔
        0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k

/-- Higher-degree graphs (`5 ≤ d`). -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
    G.Connected → 5 ≤ d → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔
        0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k

theorem main : H1 → H2 → OMA.R_mo_510858_R1.H2 := by
  intro h1 h2 V _ G _ d v neighbors hc hd hreg ht hno hint
  by_cases h4 : d ≤ 4
  · exact h1 V G d v neighbors hc hd h4 hreg ht hno hint
  · exact h2 V G d v neighbors hc (by omega) hreg ht hno hint

end OMA.R_mo_510858_R1_H2_R1
