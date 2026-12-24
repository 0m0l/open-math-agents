import OMAReductions.R_arxiv_2310_04609_R2
import Mathlib

namespace OMA.R_arxiv_2310_04609_R2_H3_R1

open Filter Topology Finset OMA.S_arxiv_2310_04609

/-- Lazy stationarity in every sector of a regular graph. -/
def H1 : Prop :=
  ∀ (n d k : ℕ) (G : SimpleGraph (Fin n)) (β : ℝ),
    3 ≤ n → 3 ≤ d → k ≤ n → G ∈ regularGraphs n d →
    let P := @transition n k G β
    let w := @gibbs n k G β
    (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
    (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ j, ∑ i, w i * P i j = w j) ∧
    ∀ i, 1 / 2 ≤ P i i

/-- Compare the two-time loss with the ordinary Dirichlet form using only laziness. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (P : Matrix X X ℝ) (w p g : X → ℝ),
    (∀ i j, 0 ≤ P i j) → (∀ i, 0 < w i) →
    (∀ j, ∑ i, w i * P i j = w j) → (∀ i, 1 / 2 ≤ P i i) →
    (∀ i, 0 ≤ p i) →
    ∑ i, ∑ j, w i * P i j *
      (Real.sqrt (p i / w i) - Real.sqrt (p j / w j)) ^ 2 ≤
      6 * ∑ e : X × X, (Real.sqrt (p e.1 * P e.1 e.2) -
              Real.sqrt (w e.1 * P e.1 e.2 * g e.2)) ^ 2

/-- A uniform finite-volume cost of a point mass. -/
def H3 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (i : State n k),
      Real.log (1 / gibbs G β i) ≤ (n : ℝ) ^ 2

/-- The ordinary zero-field log Sobolev inequality at near-linear scale. -/
def H4 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
    ∃ (C : ℝ) (m : ℕ) (good : ∀ n : ℕ, Finset (SimpleGraph (Fin n))),
      0 < C ∧ (∀ n, good n ⊆ regularGraphs n d) ∧
      Tendsto (fun n =>
        if (regularGraphs n d).Nonempty then
          ((good n).card : ℝ) / (regularGraphs n d).card else 1) atTop (𝓝 1) ∧
      ∀ n : ℕ, 3 ≤ n → ∀ G ∈ good n, ∀ k ≤ n,
        let P := @transition n k G β
        let w := @gibbs n k G β
        let L := C * (n : ℝ) * Real.log n ^ m
        ∀ p : State n k → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
          ∑ i, p i * Real.log (p i / w i) ≤ L *
            ∑ i, ∑ j, w i * P i j *
              (Real.sqrt (p i / w i) - Real.sqrt (p j / w j)) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2310_04609_R2.H3 := by
  intro chain compare atom lsi d β hd hb ht
  obtain ⟨C,m,good,hc,sub,lim,sob⟩ := lsi d β hd hb ht
  refine ⟨6*C,m,good,by positivity,sub,lim,?_⟩
  intro n hn G hg k hk P w L
  obtain ⟨pos,row,wp,wn,stat,hold⟩ := chain n d k G β hn hd hk (sub _ hg)
  refine ⟨pos,row,wp,wn,stat,atom d β hd hb ht n k G,?_⟩
  intro p g hp norm
  have lg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  apply (sob n hn G hg k hk p hp norm).trans
  apply (mul_le_mul_of_nonneg_left (compare _ P w p g pos wp stat hold hp)
    (show 0 ≤ C * (n : ℝ) * Real.log n ^ m by positivity)).trans
  unfold L
  exact le_of_eq (by ring)

end OMA.R_arxiv_2310_04609_R2_H3_R1
