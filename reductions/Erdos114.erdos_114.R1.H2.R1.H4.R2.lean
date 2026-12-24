import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib.Tactic

/-!
# Degree split of Erdos 114 small-degree case H4 (3 ≤ n ≤ 27)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1.H4` (`3 ≤ n ≤ 27`, all critical values on
the unit circle with at least two distinct critical values) into four regimes matching
Dahlke (`n = 3`) and Zhang (`arXiv:2611.12830`, Sections 8–14):

* `H1`: degree `n = 3` (cubic)
* `H2`: degree `n = 4` (quartic)
* `H3`: degrees `5 ≤ n ≤ 7` (quintic, sextic, septic)
* `H4`: degrees `8 ≤ n ≤ 27` (finite circle + descent regimes)
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2

open Polynomial

/-- Degree `n = 3` with all critical values on the unit circle and ≥ 2 distinct. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 3 →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ 3 - 1)

/-- Degree `n = 4` with all critical values on the unit circle and ≥ 2 distinct. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 4 →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ 4 - 1)

/-- Degrees `5 ≤ n ≤ 7` with all critical values on the unit circle and ≥ 2 distinct. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Degrees `8 ≤ n ≤ 27` with all critical values on the unit circle and ≥ 2 distinct. -/
def H4 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H4 := by
  intro h3 h4 h57 h827 n hn3 hn27 q hq hdeg hunit htwo
  by_cases hn8 : 8 ≤ n
  · exact h827 n hn8 hn27 q hq hdeg hunit htwo
  · by_cases hn5 : 5 ≤ n
    · exact h57 n hn5 (by omega) q hq hdeg hunit htwo
    · have hn4 : n ≤ 4 := by omega
      interval_cases n
      · exact h3 q hq hdeg hunit htwo
      · exact h4 q hq hdeg hunit htwo

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
