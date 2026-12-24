import OMAReductions.R_arxiv_2410_16830_R2
import Mathlib

/-!
Switch a list of light edges on disjoint tree excursions to stronger edges.
A record consists only of the two differences of the edge sets. Bounds can
vary with the record, which allows summation over several thresholds.
-/

namespace OMA.R_arxiv_2410_16830_R2_H3_R1
open Filter MeasureTheory Finset
open scoped Topology Classical

/-- Cancel the shared edges and compare the two products. -/
def H1 : Prop := ∀ (N : ℕ) (w : Fin N → ℝ) (s t : Finset (Fin N)) (r : ℝ),
    (∀ e, 0 < w e) → 0 ≤ r → (s \ t).card = (t \ s).card →
    (∃ x y : ℝ, 0 ≤ x ∧ 0 < y ∧
      (∀ e ∈ s \ t, w e ≤ x) ∧ (∀ e ∈ t \ s, y ≤ w e) ∧
      x ^ (s \ t).card ≤ r * y ^ (s \ t).card) →
    (∏ e ∈ s, w e) ≤ r * ∏ e ∈ t, w e

/-- The output and its record determine the input. Sum the weights over
all possible outputs and records. -/
def H2 : Prop := ∀ (N : ℕ) (A B : Finset (Finset (Fin N)))
    (W : Finset (Fin N) → ℝ) (F : Finset (Fin N) → Finset (Fin N))
    (R : Finset (Fin N) × Finset (Fin N) → ℝ),
    (∀ t, 0 ≤ W t) → (∀ p, 0 ≤ R p) → (∀ t ∈ B, F t ∈ A) →
    (∀ t ∈ B, W t ≤ R (t \ F t,F t \ t) * W (F t)) →
    (∑ t ∈ B, W t) ≤ (∑ p, R p) * ∑ t ∈ A, W t

/-- Estimate the deficit by the exceptional mass of a finite kernel tree
law, with switches for the exceptional trees. -/
def H3 : Prop :=
  let avg := fun (n : ℕ) (b : ℝ) (P : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter P, w ω T) / (∑ T ∈ trees, w ω T)
  let a := fun (n : ℕ) (b : ℝ) =>
    max (1/3:ℝ) (min (1/2) (1 - Real.log (max 1 b) / (2 * Real.log (n:ℝ))))
  ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∃ (N : ℕ) (A B : Finset (Finset (Fin N)))
      (w : Fin N → ℝ) (F : Finset (Fin N) → Finset (Fin N))
      (R : Finset (Fin N) × Finset (Fin N) → ℝ),
      A.Nonempty ∧ B ⊆ A ∧ (∀ e, 0 < w e) ∧ (∀ p, 0 ≤ R p) ∧
      (∑ p, R p) ≤ δ ∧ (∀ t ∈ B, F t ∈ A) ∧
      (∀ t ∈ B, (t \ F t).card = (F t \ t).card ∧
        ∃ x y : ℝ, 0 ≤ x ∧ 0 < y ∧
          (∀ e ∈ t \ F t, w e ≤ x) ∧ (∀ e ∈ F t \ t, y ≤ w e) ∧
          x ^ (t \ F t).card ≤ R (t \ F t,F t \ t) * y ^ (t \ F t).card) ∧
      |avg n (β n) (fun T => (n:ℝ) ^ (a n (β n) - ε) ≤ (T.diam:ℝ) ∧
        (T.diam:ℝ) ≤ (n:ℝ) ^ (a n (β n) + ε)) - 1| ≤
          δ + (∑ t ∈ B, ∏ e ∈ t, w e) / (∑ t ∈ A, ∏ e ∈ t, w e)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2410_16830_R2.H3 := by
  intro ratio count graph β hb ε he
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [graph β hb ε he (η/3) (by positivity)] with n hn
  obtain ⟨N,A,B,w,F,R,hA,_,hw,hr,hsm,hf,hg,h⟩ := hn
  let W := fun t : Finset (Fin N) => ∏ e ∈ t, w e
  have hp (t) : 0 < W t := prod_pos fun e _ => hw e
  have hs := count N A B W F R (fun t => (hp t).le) hr hf
    (fun t ht => ratio N w t (F t) _ hw (hr _) (hg t ht).1 (hg t ht).2)
  have ht : 0 < ∑ t ∈ A, W t := sum_pos (fun t _ => hp t) hA
  have hd : (∑ t ∈ B, W t) / (∑ t ∈ A, W t) ≤ η/3 :=
    (div_le_iff₀ ht).mpr (hs.trans (mul_le_mul_of_nonneg_right hsm ht.le))
  rw [Real.dist_eq]
  exact h.trans_lt ((add_le_add_right hd (η/3)).trans_lt (by linarith))

end OMA.R_arxiv_2410_16830_R2_H3_R1
