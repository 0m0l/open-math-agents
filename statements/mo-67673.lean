import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity and bridges in a random graph with a fixed edge count

Source: https://mathoverflow.net/questions/67673
Credit: @pRizz

Use the uniform model on labeled simple graphs with n vertices and
⌊c * n⌋₊ edges. The connected model conditions this sample on connectivity.
The edited question asks for the exponential connectivity rate and a positive
linear lower bound on the number of bridges with probability tending to one.
The rate for c > 1 is from Bender, Canfield and McKay, Asymptotic Properties
of Labeled Connected Graphs, Theorem 1.1 and equations (1.2)–(1.4).
https://mathweb.ucsd.edu/~ebender/reprints/82.pdf
-/

open Filter
open scoped Topology

namespace OMA.S_mo_67673

noncomputable section

/-- Labeled simple graphs with exactly ⌊c * n⌋₊ edges. -/
def sample (c : ℝ) (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => G.edgeFinset.card = ⌊c * n⌋₊

/-- The fixed-edge sample conditioned on connectivity. -/
def connectedSample (c : ℝ) (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact (sample c n).filter SimpleGraph.Connected

/-- The probability of connectivity in the uniform fixed-edge model. -/
def connectivityProbability (c : ℝ) (n : ℕ) : ℝ :=
  ((connectedSample c n).card : ℝ) / (sample c n).card

/-- The number of bridges among the edges of G. -/
def bridgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (G.edgeFinset.filter G.IsBridge).card

/-- The conditional probability of more than b * n bridges. -/
def bridgeProbability (c b : ℝ) (n : ℕ) : ℝ := by
  classical
  let graphs := connectedSample c n
  exact ((graphs.filter fun G => b * n < (bridgeCount G : ℝ)).card : ℝ) / graphs.card

/-- The limiting base of the exponentially small connectivity probability. -/
def connectivityBase (c y : ℝ) : ℝ :=
  2 * Real.exp (-c * (1 - y)) * Real.rpow y (1 - c) / (1 + y)

theorem main :
    (∀ c : ℝ, 0 ≤ c → c < 1 →
      ∀ᶠ n : ℕ in atTop, connectivityProbability c n = 0) ∧
    Tendsto (fun n : ℕ => Real.log (connectivityProbability 1 n) / n)
      atTop (𝓝 (Real.log 2 - 1)) ∧
    (∀ c : ℝ, 1 < c →
      ∃ y : ℝ, 0 < y ∧ y < 1 ∧
        2 * c * y = Real.log ((1 + y) / (1 - y)) ∧
        Tendsto (fun n : ℕ => Real.log (connectivityProbability c n) / n)
          atTop (𝓝 (Real.log (connectivityBase c y)))) ∧
    (∀ c : ℝ, 1 ≤ c →
      ∃ b : ℝ, 0 < b ∧ Tendsto (bridgeProbability c b) atTop (𝓝 1)) := by
  sorry

end

end OMA.S_mo_67673
