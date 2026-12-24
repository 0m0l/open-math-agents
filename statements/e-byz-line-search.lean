import Mathlib.Data.Real.Basic

/-!
# A lower bound for Byzantine search by three robots on the line

Sources: https://arxiv.org/abs/1611.08209 (motion and communication model),
https://arxiv.org/abs/2605.08355 (section 4)
Problem: https://lefttosolve.com/cs/p/e-byz-line-search
Credit: @thatoneguy006

We prove the lower-bound alternative. Time and position are real. A broadcast
includes the robot's identity and its position, which is determined by the
public trajectory and earlier broadcasts. Silence is a negative observation.
A faulty robot may follow its prescribed path while lying about detection.
It suffices to consider such faults for a lower bound.

Even granting the searchers the full stream of detection bits, the transcript
at the deadline must distinguish the actual target from every other possible
target. Otherwise a false announcement could be mistaken for a reliable one.
-/

namespace OMA.S_e_byz_line_search

abbrev Robot := Fin 3
abbrev History := Robot → ℝ → Prop
abbrev Plan := History → Robot → ℝ → ℝ

/-- Histories agree on observations strictly before time t. -/
def SameBefore (h g : History) (t : ℝ) : Prop :=
  ∀ i s, 0 ≤ s → s < t → (h i s ↔ g i s)

/-- All reliable robots give the true detection bit at their current location.
The faulty robot's bit is unrestricted. -/
def Possible (p : Plan) (x : ℝ) (b : Robot) (h : History) (T : ℝ) : Prop :=
  ∀ i, i ≠ b → ∀ s, 0 ≤ s → s ≤ T → (h i s ↔ p h i s = x)

/-- Deterministic online motion at speed at most one. Any behaviour of the
exceptional transmitter can actually be played against the protocol. -/
def Protocol (p : Plan) : Prop :=
  (∀ h i, p h i 0 = 0) ∧
  (∀ h i s t, 0 ≤ s → s ≤ t → |p h i t - p h i s| ≤ t - s) ∧
  (∀ h g t, 0 ≤ t → SameBefore h g t → ∀ i, p h i t = p g i t) ∧
  ∀ x : ℝ, 1 ≤ |x| → ∀ (b : Robot) (lies : ℝ → Prop) (T : ℝ), 0 ≤ T →
    ∃ h : History, Possible p x b h T ∧ ∀ s, 0 ≤ s → s ≤ T → (h b s ↔ lies s)

/-- The publicly available observations uniquely identify the target by the
competitive deadline, even if the other explanation has a different faulty robot. -/
def Guarantees (p : Plan) (R : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ |x| → 1 ≤ |y| → ∀ b c h,
    Possible p x b h (R * |x|) → Possible p y c h (R * |x|) → x = y

theorem main : ∀ (p : Plan) (R : ℝ), Protocol p → 0 ≤ R → Guarantees p R →
    (11 : ℝ) / 2 ≤ R := by
  sorry

end OMA.S_e_byz_line_search
