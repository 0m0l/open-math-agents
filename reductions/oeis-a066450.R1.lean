import OMAStatements.S_oeis_a066450

/-!
# Reduction of OEIS A066450

The target combines an **asymptotic law** with **exact solutions** and **positivity**:

1. `Tendsto (fun b => (leastStart b : ℝ) / b^2) atTop (𝓝 1)` — the quantity `leastStart b / b²` **tends to `1`**, i.e.
   `leastStart` grows like `b²` asymptotically.
2. `Set.Infinite {b | 2 ≤ b ∧ leastStart b = b^2 - b - 1}` — **infinitely many** `b` attain the exact value
   `b² - b - 1` (which is `b²` up to a lower-order correction).
3. `∀ b ≥ 2, 0 < leastStart b` — `leastStart` is **positive**.

These are independent in kind: (1) is an asymptotic limit, (2) an infinitude statement about exact equality with a
specific polynomial, and (3) a sign condition. In particular (2) does *not* follow from (1) — a sequence can satisfy a
limit law while attaining a prescribed value only finitely often — and positivity is neither implied by nor implies the
asymptotics. Three separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a066450_R1

open Filter Function Topology

open OMA.S_oeis_a066450

/-- The limit law: `leastStart b / b² → 1`. -/
def H1 : Prop := Tendsto (fun b : ℕ => (leastStart b : ℝ) / (b : ℝ)^2) atTop (𝓝 1)

/-- Infinitely many `b` attain `b² - b - 1` exactly. -/
def H2 : Prop :=
  Set.Infinite {b : ℕ | 2 ≤ b ∧ leastStart b = (b : ℤ)^2 - (b : ℤ) - 1}

/-- `leastStart` is positive. -/
def H3 : Prop := ∀ b : ℕ, 2 ≤ b → 0 < leastStart b

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a066450.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a066450_R1
