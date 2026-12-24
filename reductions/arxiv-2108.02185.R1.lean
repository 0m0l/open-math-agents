import OMAStatements.S_arxiv_2108_02185
import Mathlib

namespace OMA.R_arxiv_2108_02185_R1

open Filter Topology Finset OMA.S_arxiv_2108_02185

private def stressed {n : ℕ} (G : Graph n) (d : ℕ) (u v : Fin n) : Prop :=
  ∃ (x : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
    AlgebraicIndependent ℚ x ∧ w u v ≠ 0 ∧
    (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
    ∀ i k, ∑ j, w i j * (x (j,k) - x (i,k)) = 0

private noncomputable def low {n : ℕ} (G : Graph n) (d : ℕ) (u : Fin n) : Prop := by
  classical
  exact #{v | stressed G d u v} = d + 1

private noncomputable def edges {n : ℕ} (G : Graph n) (d : ℕ)
    (U : Finset (Fin n)) : ℝ := by
  classical
  exact ↑((U ×ˢ U).filter fun z =>
    z.1 < z.2 ∧ low G d z.1 ∧ low G d z.2 ∧ stressed G d z.1 z.2).card

private def smallBalls {n : ℕ} (e : Finset (Fin n) → ℝ) (δ D : ℝ) : Prop :=
  ∃ r : ℕ, (n:ℝ) < (1 + δ/D)^r ∧
    ∀ U : Finset (Fin n), U.Nonempty → ∃ B : ℕ → Finset (Fin n),
      (B 0).Nonempty ∧ ∀ i < r, B i ⊆ U ∧
        e U - e (U \ B i) ≤ ((B i).card:ℝ) + D * (((B (i+1)).card:ℝ) - (B i).card)

private noncomputable def mass (n : ℕ) (p : ℝ) (A : Graph n → Prop) : ℝ := by
  classical
  exact ∑ G : Graph n, if A G then graphWeight p G else 0

private lemma intersection (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (w : ℝ) (hw : 0 ≤ w) (h : P → Q → R) :
    (if P then w else 0) + (if Q then w else 0) - w ≤ if R then w else 0 := by
  split_ifs <;> first | linarith only [hw] | exact False.elim (by solve_by_elim)

/-- Normalization of the labeled graph weights. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → (∑ G : Graph n, graphWeight p G) = 1

/-- A dense induced subgraph has an optimizing subset in which
the forest ball estimates force exponential growth. -/
def H2 : Prop :=
  ∀ (n : ℕ) (e : Finset (Fin n) → ℝ) (δ D : ℝ),
    0 < δ → 0 < D → e ∅ = 0 → smallBalls e δ D →
    ∀ U, e U ≤ (1+δ) * (U.card:ℝ)

/-- No short cycles among the vertices of stressed degree d+1.
Take balls in the induced subgraph on each U. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G =>
      ∀ d : ℕ, 2 ≤ d → d ≤ m → smallBalls (edges G d) δ (m+1))) atTop (𝓝 1)

/-- The stable positive fixed point gives a globally rigid subgraph.
At an unstable positive fixed point, finite peeling of the graph
of stressed degree d+1 gives a strict excess of edges over vertices. -/
def H4 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G =>
      mlt G = gcr G ∨ ∃ d : ℕ, 2 ≤ d ∧ d ≤ m ∧
        ∃ U : Finset (Fin n), (1+δ) * (U.card:ℝ) < edges G d U)) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2108_02185.main := by
  classical
  intro total expand girth phase c hc
  obtain ⟨m,δ,hδ,alt⟩ := phase c hc
  have lower := ((girth c hc m δ hδ).add alt).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [show (1:ℝ)+1-1 = 1 by norm_num] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
  · intro n
    let p := min 1 (c / (n:ℝ))
    have hp : 0 ≤ p := le_min zero_le_one (by positivity)
    have h1 : p ≤ 1 := min_le_left _ _
    change mass n p _ + mass n p _ - 1 ≤ equalityProbability n p
    conv_lhs =>
      rhs
      rw [← total n p hp h1]
    unfold mass equalityProbability
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun G _ => ?_
    have hw : 0 ≤ graphWeight p G := by
      unfold graphWeight
      have := sub_nonneg.mpr h1
      positivity
    refine @intersection _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
      _ _ hw ?_
    intro hg ha
    rcases ha with eq | ⟨d,h2,hm,U,dense⟩
    · exact eq
    exact (not_lt_of_ge (expand n (edges G d) δ (m+1) hδ (by positivity)
      (by simp [edges]) (hg d h2 hm) U)) dense |>.elim
  · intro n
    let p := min 1 (c / (n:ℝ))
    have hp : 0 ≤ p := le_min zero_le_one (by positivity)
    have h1 : p ≤ 1 := min_le_left _ _
    change equalityProbability n p ≤ 1
    rw [← total n p hp h1]
    unfold equalityProbability
    refine sum_le_sum fun G _ => ?_
    split
    · exact le_rfl
    unfold graphWeight
    have := sub_nonneg.mpr h1
    positivity

end OMA.R_arxiv_2108_02185_R1
