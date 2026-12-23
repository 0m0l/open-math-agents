import Mathlib

/-!
# MathOverflow 199267: About the small set expansion conjecture

Source: https://mathoverflow.net/questions/199267
Credit: @YevhenDiachenko0

The post quotes the theorem: if `W` is the span of the Laplacian eigenvectors of a `d`-regular
graph `G` with eigenvalue `< λ` (`λ ∈ [0,1]`) and every `w ∈ W` satisfies
`E_i[w_i^4] ≤ C (E_i[w_i^2])^2`, then every set `S` of measure `δ` has `φ(S) ≥ λ(1 - √(Cδ))`,
and its one precise yes/no question asks whether measure `δ` may be read as `|S| ≤ δ|V|`,
as in the conjecture. We prove the theorem in that reading (it contains `|S| = δ|V|`).
Conventions: vertices `Fin n`; Laplacian = the normalized one, `L = I - A/d` (eigenvalues in
`[0,2]`, matching `λ ∈ [0,1]` and the factor `d` in `φ`); `W` = sum of the eigenspaces of `L`
for eigenvalues `μ < λ`; `E_i` = average over the `n` vertices; `φ(S) = E(S,S̄)/(d min(|S|, n-|S|))`
as defined in the post, with `E(S,S̄)` the number of edges between `S` and its complement;
`S` nonempty (φ of the empty set is undefined).
-/

namespace OMA.S_mo_199267

variable {n : ℕ}

/-- Normalized Laplacian `L = I - A/d` of a `d`-regular graph on `Fin n`. -/
noncomputable def lap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - ((d : ℝ)⁻¹) • G.adjMatrix ℝ

/-- The span of the eigenvectors of `L` with eigenvalue `< λ`. -/
noncomputable def W (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ (μ : ℝ) (_ : μ < lam), Module.End.eigenspace (Matrix.toLin' (lap G d)) μ

/-- Number of edges between `S` and its complement. -/
def cut (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card

/-- `φ(S) = E(S, S̄) / (d · min(|S|, n - |S|))`. -/
noncomputable def φ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  (cut G S : ℝ) / (d * min (S.card : ℝ) ((n : ℝ) - S.card))

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), 0 < d →
    G.IsRegularOfDegree d → ∀ (lam C δ : ℝ), 0 ≤ lam → lam ≤ 1 →
    (∀ w ∈ W G d lam, (∑ i, w i ^ 4) / n ≤ C * ((∑ i, w i ^ 2) / n) ^ 2) →
    ∀ S : Finset (Fin n), S.Nonempty → (S.card : ℝ) ≤ δ * n →
    lam * (1 - Real.sqrt (C * δ)) ≤ φ G d S := by
  sorry

end OMA.S_mo_199267
