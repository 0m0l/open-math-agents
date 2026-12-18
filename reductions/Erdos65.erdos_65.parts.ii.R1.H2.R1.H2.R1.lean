import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1
import Mathlib

-- Credit: @eltociear

/-!
# Reduction Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R1: Erdős–Gallai and Brandt

The step `Erdos65.erdos_65.parts.ii.R1.H2.R1.H2` asks: for a non-bipartite graph on `n`
vertices with `2 ≤ a`, `2a ≤ n`, at least `a(n-a)` edges and `(n-2a)^2 + 5 < 2n`, every length
`3, …, a+1` is a cycle length.

The edge bound gives both `a(n-1) < 2e` and `(n-1)^2 + 4 < 4e` (pure arithmetic, proved below).
So the step follows from two classical theorems that are not in Mathlib:

* `H1` (Erdős–Gallai 1959, cycle version): if `k(n-1) < 2e(G)` then `G` has a cycle of length
  greater than `k`.
* `H2` (Brandt 1997, Discrete Appl. Math. 79): a non-bipartite graph with `4e(G) > (n-1)^2 + 4`
  is weakly pancyclic: every length from `3` up to any cycle length occurs.

`H1` gives a cycle longer than `a`; `H2` then fills in every length `3, …, a+1`.
Neither hypothesis mentions the target or the other.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1

open SimpleGraph

/-- Erdős–Gallai (1959), cycle version: more than `k(n-1)/2` edges force a cycle longer than `k`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    k * (Fintype.card V - 1) < 2 * G.edgeSet.ncard → ∃ m ∈ G.cycleLengths, k < m

/-- Brandt (1997): a non-bipartite graph with more than `(n-1)^2/4 + 1` edges has cycles of every
length between `3` and any of its cycle lengths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.IsBipartite → (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    ∀ m ∈ G.cycleLengths, ∀ j, 3 ≤ j → j ≤ m → j ∈ G.cycleLengths

theorem edge_arith (n a e : ℕ) (ha : 2 ≤ a) (h2a : 2 * a ≤ n) (he : a * (n - a) ≤ e)
    (hband : (n - 2 * a) ^ 2 + 5 < 2 * n) :
    a * (n - 1) < 2 * e ∧ (n - 1) ^ 2 + 4 < 4 * e := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * a + d := ⟨n - 2 * a, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have h1 : 2 * (b + 2) + d - 2 * (b + 2) = d := by omega
  have h2 : 2 * (b + 2) + d - (b + 2) = b + 2 + d := by omega
  have h3 : 2 * (b + 2) + d - 1 = 2 * b + d + 3 := by omega
  rw [h1] at hband
  rw [h2] at he
  rw [h3]
  constructor <;> nlinarith

theorem main : H1 → H2 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H2 := by
  intro hEG hB n a V _ G hn ha h2a he hband hnb j hj
  obtain ⟨hj2, hja⟩ := Finset.mem_Icc.mp hj
  subst hn
  obtain ⟨h1, h2⟩ := edge_arith _ a _ ha h2a he hband
  obtain ⟨m, hm, ham⟩ := hEG V G a h1
  exact hB V G hnb h2 m hm (j + 1) (by omega) (by omega)

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1
