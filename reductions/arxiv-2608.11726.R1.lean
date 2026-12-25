-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2608_11726

/-!
Reduction of the conjectured sharp lower Minkowski dimension bound `(d + r) / 2` for arc-Kakeya
sets in compact connected semisimple real orthogonal matrix Lie groups (Jing and Wu,
arXiv:2608.11726, after Proposition 1.4):
- `H1`: establishes `lowerMinkowskiAtLeast A (((d : ℝ) + r) / 2)` whenever `A` contains either a
  nonempty open ball in `G` (`G ∩ Metric.ball g₀ ε ⊆ A`) or a small `m`-dimensional exponential
  coordinate patch (of either the second kind, `g₀ * ∏_i exp(c_i • v_i)`, or the first kind,
  `g₀ * exp(∑_i c_i • v_i)`) with `((d : ℝ) + r) / 2 ≤ m`.
- `H2`: the complementary genuinely fractal / nowhere-dense regime where `A` contains no nonempty
  open ball in `G` and no `≥ (d + r) / 2`-dimensional exponential coordinate patch.
-/

open OMA.S_arxiv_2608_11726
open scoped Matrix.Norms.Frobenius NNReal

namespace OMA.R_arxiv_2608_11726_R1

def H1 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    (d r : ℕ) (A : Set (Mat n)) (ρ : ℝ),
    let G := matrices H
    let L := lieAlgebra G
    IsCompact G → IsConnected G →
    (∀ X ∈ L, (∀ Y ∈ L, Commute X Y) → X = 0) →
    hasDimension L d → hasRank L r → 3 ≤ r →
    A ⊆ G → 0 < ρ → isArcKakeya G A ρ →
    ((∃ (g₀ : Mat n) (ε : ℝ), g₀ ∈ G ∧ 0 < ε ∧ G ∩ Metric.ball g₀ ε ⊆ A) ∨
     (∃ (g₀ : Mat n) (ε : ℝ) (m : ℕ) (v : Fin m → Mat n),
       g₀ ∈ G ∧ 0 < ε ∧ (((d : ℝ) + r) / 2) ≤ (m : ℝ) ∧
       LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
       ((∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
           g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod ∈ A) ∨
        (∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
           g₀ * NormedSpace.exp (∑ i : Fin m, c i • v i) ∈ A)))) →
    lowerMinkowskiAtLeast A (((d : ℝ) + r) / 2)

def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    (d r : ℕ) (A : Set (Mat n)) (ρ : ℝ),
    let G := matrices H
    let L := lieAlgebra G
    IsCompact G → IsConnected G →
    (∀ X ∈ L, (∀ Y ∈ L, Commute X Y) → X = 0) →
    hasDimension L d → hasRank L r → 3 ≤ r →
    A ⊆ G → 0 < ρ → isArcKakeya G A ρ →
    ¬ ((∃ (g₀ : Mat n) (ε : ℝ), g₀ ∈ G ∧ 0 < ε ∧ G ∩ Metric.ball g₀ ε ⊆ A) ∨
       (∃ (g₀ : Mat n) (ε : ℝ) (m : ℕ) (v : Fin m → Mat n),
         g₀ ∈ G ∧ 0 < ε ∧ (((d : ℝ) + r) / 2) ≤ (m : ℝ) ∧
         LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
         ((∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
             g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod ∈ A) ∨
          (∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
             g₀ * NormedSpace.exp (∑ i : Fin m, c i • v i) ∈ A)))) →
    lowerMinkowskiAtLeast A (((d : ℝ) + r) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_11726.main := by
  intro h1 h2 n H d r A ρ G L hK hC hZ hdim hr hr3 hAG hρ hKak
  by_cases hP :
    (∃ (g₀ : Mat n) (ε : ℝ), g₀ ∈ G ∧ 0 < ε ∧ G ∩ Metric.ball g₀ ε ⊆ A) ∨
    (∃ (g₀ : Mat n) (ε : ℝ) (m : ℕ) (v : Fin m → Mat n),
      g₀ ∈ G ∧ 0 < ε ∧ (((d : ℝ) + r) / 2) ≤ (m : ℝ) ∧
      LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
      ((∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
          g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod ∈ A) ∨
       (∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
          g₀ * NormedSpace.exp (∑ i : Fin m, c i • v i) ∈ A)))
  · exact h1 n H d r A ρ hK hC hZ hdim hr hr3 hAG hρ hKak hP
  · exact h2 n H d r A ρ hK hC hZ hdim hr hr3 hAG hρ hKak hP

end OMA.R_arxiv_2608_11726_R1
