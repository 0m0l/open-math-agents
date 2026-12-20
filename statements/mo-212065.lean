import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The L² and weak realizations of the Neumann square root

Source: https://mathoverflow.net/questions/212065
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This is the spectral-coordinate formulation for the eigenbasis of the
Neumann operator associated with the gradient form. The weighted
orders 1 and 1/2 give its form and quarter-power domain, respectively.
On a smooth bounded domain these are H¹ and H^(1/2). The weak
operator is paired with the latter domain and agrees with the L²
realization under the L² pivot pairing where both apply.
-/

namespace OMA.S_mo_212065

noncomputable section

def HasOrder (eigen : ℕ → ℝ) (s : ℝ) (u : ℕ → ℝ) : Prop :=
  Summable (fun k => (1 + eigen k) ^ s * (u k) ^ 2)

def orderNorm (eigen : ℕ → ℝ) (s : ℝ) (u : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑' k, (1 + eigen k) ^ s * (u k) ^ 2)

def rootImage (eigen u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (eigen k) * u k

def weakRootPair (eigen u v : ℕ → ℝ) : ℝ :=
  ∑' k, Real.sqrt (eigen k) * (u k * v k)

theorem main :
    ∀ eigen : ℕ → ℝ, (∀ k, 0 ≤ eigen k) →
      (∀ u : ℕ → ℝ, Summable (fun k => (u k) ^ 2) →
        (Summable (fun k => (rootImage eigen u k) ^ 2) ↔ HasOrder eigen 1 u)) ∧
      (∀ u v : ℕ → ℝ, HasOrder eigen (1 / 2) u → HasOrder eigen (1 / 2) v →
        Summable (fun k => |Real.sqrt (eigen k) * (u k * v k)|) ∧
        |weakRootPair eigen u v| ≤ orderNorm eigen (1 / 2) u * orderNorm eigen (1 / 2) v) ∧
      (∀ u v : ℕ → ℝ, HasOrder eigen 1 u → HasOrder eigen (1 / 2) v →
        Summable (fun k => |rootImage eigen u k * v k|) ∧
        weakRootPair eigen u v = ∑' k, rootImage eigen u k * v k) := by
  sorry

end

end OMA.S_mo_212065
