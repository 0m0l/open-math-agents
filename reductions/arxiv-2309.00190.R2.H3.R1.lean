import OMAReductions.R_arxiv_2309_00190_R2
import Mathlib

namespace OMA.R_arxiv_2309_00190_R2_H3_R1
open Filter Finset Topology

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

private noncomputable def orderedPairs (n k l : ℕ) := by
  classical
  exact ((regularGraphs n k).product (regularGraphs n l)).filter
    fun pair => Disjoint pair.1 pair.2

private noncomputable def mass (n k l : ℕ) (g : SimpleGraph (Fin n)) : ℝ := by
  classical
  let pairs := orderedPairs n k l
  exact ((pairs.filter fun pair => pair.1 ⊔ pair.2 = g).card : ℝ) / pairs.card

private noncomputable def fibre {n : ℕ} (a b : ℕ) (g : SimpleGraph (Fin n)) := by
  classical
  exact (orderedPairs n a b).filter fun p => p.1 ⊔ p.2 = g

private noncomputable def factors {n : ℕ} (a : ℕ) (g : SimpleGraph (Fin n)) := by
  classical
  exact (regularGraphs n a).filter fun f => f ≤ g

/-- Count a three-way split by either order of the two splits. -/
def H1 : Prop :=
  ∀ (n a b c : ℕ) (g : SimpleGraph (Fin n)),
    (∑ p ∈ fibre a (b+c) g, (fibre b c p.2).card) =
      ∑ q ∈ fibre (a+b) c g, (fibre a b q.1).card

/-- Counting ordered splits of a regular graph is the same as
counting spanning regular subgraphs of the first degree. -/
def H2 : Prop :=
  ∀ (n a b : ℕ) (g : SimpleGraph (Fin n)), g ∈ regularGraphs n (a+b) →
    (fibre a b g).card = (factors a g).card

/-- Uniform second moment estimates on the split laws. The two
weighted rows are given independently by the factor counts on
the colour being refined. The auxiliary degree b may be zero. -/
def H3 : Prop :=
  ∀ k l : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop, k n + l n ≤ n - 1 ∧ Even (n * k n) ∧ Even (n * l n)) →
    Tendsto (fun n => k n + l n) atTop atTop →
    ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    let s := regularGraphs n (k n + l n)
    let u : ℝ := 1 / s.card
    ∃ (a b c : ℕ) (scale : ℝ), a+b+c = k n + l n ∧
    ∃ (m : ℕ) (P Q : SimpleGraph (Fin n) → Fin m → ℝ)
      (x y w L : Fin m → ℝ) (z : SimpleGraph (Fin n) → ℝ),
      (∀ i ∈ s, ∀ j, 0 ≤ P i j ∧ 0 ≤ Q i j) ∧
      (∀ i ∈ s, ∑ j, P i j = mass n (k n) (l n) i) ∧
      (∀ i ∈ s, ∑ j, P i j * x j =
        scale * ((∑ p ∈ fibre a (b+c) i, (factors b p.2).card : ℕ) : ℝ)) ∧
      (∀ i ∈ s, ∑ j, Q i j * y j =
        scale * ((∑ q ∈ fibre (a+b) c i, (factors a q.1).card : ℕ) : ℝ)) ∧
      (∀ i ∈ s, ∑ j, Q i j = u * z i) ∧
      (∀ j, 0 ≤ w j ∧ ∑ i ∈ s, Q i j = w j * L j) ∧
      (∑ j, ∑ i ∈ s, P i j) ≤ 1 ∧
      (∑ j, (∑ i ∈ s, P i j) * (x j - 1)^2) ≤ e^2 ∧
      (∑ j, w j * L j ^ 2) ≤ 4 ∧
      (∑ j, w j * (y j - 1)^2) ≤ e^2 ∧
      (∑ i ∈ s, u * (z i - 1)^2) ≤ e^2

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_00190_R2.H3 := by
  classical
  intro assoc split estimates k l valid grow e ep
  filter_upwards [estimates k l valid grow e ep] with n hn
  obtain ⟨a,b,c,scale,_,m,P,Q,x,y,w,L,z,nn,row,px,qy,rest⟩ := hn
  refine ⟨m,P,Q,x,y,w,L,z,nn,row,?_,rest⟩
  intro i hi
  rw [px i hi,qy i hi]
  have lhs : (∑ p ∈ fibre a (b+c) i, (factors b p.2).card) =
      ∑ p ∈ fibre a (b+c) i, (fibre b c p.2).card := by
    refine sum_congr rfl fun p hp => ?_
    exact (split n b c p.2 (mem_product.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).2).symm
  have rhs : (∑ q ∈ fibre (a+b) c i, (factors a q.1).card) =
      ∑ q ∈ fibre (a+b) c i, (fibre a b q.1).card := by
    refine sum_congr rfl fun q hq => ?_
    exact (split n a b q.1 (mem_product.mp (mem_filter.mp
      (mem_filter.mp hq).1).1).1).symm
  rw [lhs,rhs,assoc n a b c i]

end OMA.R_arxiv_2309_00190_R2_H3_R1
