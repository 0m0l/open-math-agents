import Mathlib

namespace OMA.S_arxiv_2303_16475

/-- For primes `p ≡ 1 (mod 4)`, squareness of a difference is symmetric. -/
private def paley (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun x y => IsSquare (x - y)

private def localVertices {p : ℕ} (I : Finset (ZMod p)) : Set (ZMod p) :=
  {x | x ∉ I ∧ ∀ y ∈ I, ¬ (paley p).Adj x y}

private noncomputable def adjacencySpectrum {V : Type*} [Finite V] (G : SimpleGraph V) :
    Set ℝ := by
  classical
  letI := Fintype.ofFinite V
  let h : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  exact Set.range h.eigenvalues

/-- Kunisky, Conjecture 1.9. The two extremal limits in (8) amount to
uniform convergence over the independent sets of each fixed size. -/
theorem main :
    ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
      ∃ P : ℕ, ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
        letI : NeZero p := ⟨hp.ne_zero⟩
        ∀ I : Finset (ZMod p), I.card = a → (paley p).IsIndepSet (I : Set (ZMod p)) →
          ∃ lambdaMin : ℝ, IsLeast (adjacencySpectrum ((paley p).induce (localVertices I))) lambdaMin ∧
            |(2 : ℝ) ^ (a + 1) / Real.sqrt p * lambdaMin + 2 * Real.sqrt ((2 : ℝ) ^ a - 1)| < ε := by
  sorry

end OMA.S_arxiv_2303_16475
