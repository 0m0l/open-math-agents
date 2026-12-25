import OMAReductions.R_burdzy_twin_peaks_grid_R3
import Mathlib

/-!
# A single horizontal first moment for the even squares

We continue @zxcipo753's parity reduction (#292309) on @SulkBash's
statement (#21001). On a two-peak labeling, the maximum horizontal
distance between peaks is the horizontal component of their separation.
Transposition gives the vertical component the same distribution, even
after conditioning. Markov's inequality reduces all positive thresholds
to the decay of one normalized mean. This last estimate remains open.
-/

-- Credit: @pankajarm

namespace OMA.R_burdzy_twin_peaks_grid_R3_H1_R1

open OMA.S_burdzy_twin_peaks_grid
open Filter Topology
open scoped Classical

/-- Distances on this square grid decompose into the two path distances. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p q : Fin n × Fin n), (grid n).dist p q =
    (SimpleGraph.pathGraph n).dist p.1 q.1 + (SimpleGraph.pathGraph n).dist p.2 q.2

/-- Transposition is a permutation of the conditioned sample space. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ e : Equiv.Perm {f : Labeling n // HasTwoPeaks f},
    ∀ f p, p ∈ peaks f.val ↔ Prod.swap p ∈ peaks (e f).val

/-- A finite Markov bound using the two copies of one observable. -/
def H3 : Prop :=
  ∀ (n : ℕ) (e : Equiv.Perm {f : Labeling n // HasTwoPeaks f})
    (g : {f : Labeling n // HasTwoPeaks f} → ℝ), (∀ f, 0 ≤ g f) →
    (∀ f p, p ∈ peaks f.val → ∀ q, q ∈ peaks f.val →
      ((grid n).dist p q : ℝ) / n ≤ g f + g (e f)) →
    ∀ ε : ℝ, 0 < ε → probFar n ε ≤
      (2 / ε) * ((∑ f, g f) / (Nat.card {f : Labeling n // HasTwoPeaks f} : ℝ))

/-- The remaining question only involves a mean along one coordinate. -/
def H4 : Prop :=
  let gap (n : ℕ) (f : {f : Labeling n // HasTwoPeaks f}) : ℝ :=
    (((Finset.univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      pq.1 ∈ peaks f.val ∧ pq.2 ∈ peaks f.val)).sup
        (fun pq => (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1) : ℕ) : ℝ) / n
  Tendsto (fun k : ℕ => (∑ f, gap (2 * k) f) /
    (Nat.card {f : Labeling (2 * k) // HasTwoPeaks f} : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_burdzy_twin_peaks_grid_R3.H1 := by
  intro hdist hsymm hmarkov hlim ε hε
  let gap (n : ℕ) (f : {f : Labeling n // HasTwoPeaks f}) : ℝ :=
    (((Finset.univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      pq.1 ∈ peaks f.val ∧ pq.2 ∈ peaks f.val)).sup
        (fun pq => (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1) : ℕ) : ℝ) / n
  have hgap (n : ℕ) (f : {f : Labeling n // HasTwoPeaks f})
      (p q : Fin n × Fin n) (hp : p ∈ peaks f.val) (hq : q ∈ peaks f.val) :
      ((SimpleGraph.pathGraph n).dist p.1 q.1 : ℝ) / n ≤ gap n f := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply Nat.cast_le.mpr
    exact Finset.le_sup (f := fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hp, hq⟩)
  change Tendsto (fun k : ℕ => (∑ f, gap (2 * k) f) /
    (Nat.card {f : Labeling (2 * k) // HasTwoPeaks f} : ℝ)) atTop (𝓝 0) at hlim
  have hh := hlim.const_mul (2 / ε)
  rw [mul_zero] at hh
  refine squeeze_zero (fun k => by unfold probFar; positivity) (fun k => ?_) hh
  obtain ⟨e, he⟩ := hsymm (2 * k)
  refine hmarkov _ e (gap _) (fun f => by unfold gap; positivity) ?_ ε hε
  intro f p hp q hq
  rw [hdist, Nat.cast_add, add_div]
  exact add_le_add (hgap _ f p q hp hq)
    (hgap _ (e f) p.swap q.swap ((he f p).mp hp) ((he f q).mp hq))

end OMA.R_burdzy_twin_peaks_grid_R3_H1_R1
