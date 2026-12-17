import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2

/-!
# Erdős 128, 3-Colorable Case A (`R1.H2.R2.H2.R1.H3.R1.H2`):
# maximal 3-partite extension, generalized Chen–Jin–Koh / Andrásfai elimination,
# induced 3-colored `C_6` cap-2 extraction, exact `C_5`/Petersen hyperbola cuts,
# Case B 5-vertex flag algebra (`e < 83/500 n^2`, `δ < 63/200 n`), and 4-leaf Case-A stratification

Directly inside this reduction (all finite `n ≥ 12`, zero `sorry`, standard axioms only), we pass
from any counterexample `G` in `H3.R1.H2` to an optimal ordered 3-coloring `col : V → Fin 3`
(`|P_2| ≤ |P_1| ≤ |P_0|`, minimal `|P_2|`) and a maximal 3-partite triangle-free supergraph `H ≥ G`
preserving `col`, and prove unconditionally:
1. **Generalized Chen–Jin–Koh + Andrásfai elimination**: if ANY bipartite color-pair `H[P_i, P_j]`
   is induced-`2K_2`-free (a chain graph), then `H` admits a homomorphism to an Andrásfai graph
   `And(d)` (`d ≥ 1`), which contradicts the sparse-half negation via `not_hom_andrasfai`.
   This closes ALL Andrásfai-homomorphic graphs (`∀ d ≥ 1`), ALL chain-bipartite graphs, and ALL
   maximal extensions with `δ(H) > n / 3` (even when `δ(G) ≤ n / 3`).
2. **Induced properly 3-colored `C_6` with universal cap-2 degree sum**: every surviving `H`
   contains an induced 6-cycle `w : Fin 6 → V` with `(col (w i)).val = i.val % 3`, every vertex
   having at most 2 neighbors on `w`, and `∑ i : Fin 6, d_H(w i) ≤ 2 * n` (hence `δ(H) ≤ n / 3`).
3. **Exact 3-partite hyperbola, density, cherry, and bipartite-ceiling cuts**:
   - All 6 exact color-pair floors `|P_j| * n^2 < 25 * (n - 2 * |P_i|) * e(P_i ∪ P_j)`.
   - Exact `C_5`-hyperbola cut `n * |P_2| < 5 * (n - 2 * |P_0|) * (n - 2 * |P_1|)` (tight at `C_5`).
   - Exact 3-part density floor and Petersen-hyperbola `n^3 * (n - |P_0|) < 50 * |P_0| * (n - 2 * |P_0|) * e(H)`
     (tight at both `(1/3, 0.12)` and Petersen `(2/5, 0.15)`).
   - Induced bipartite size ceiling `∀ S, (H.induce S).Colorable 2 → 5 * |S| < 4 * n`.
   - Exact triangle-free cherry bounds `S_i + S_j ≤ |P_k| * e(P_i ∪ P_j)`.
   - Exact monochromatic Case A 4-independent-set cuts on `I_i, I_j`.
4. **Case B maximal-extension 5-vertex flag algebra closures (`FA1` & `FA2`)**: when `H` has no
   Case A pair, closes `500 * e(H) ≥ 83 * n^2` and `200 * δ(H) ≥ 63 * n`, exports the pointwise
   `4 * e(H[V \ N_H(v)]) < (n - 1 - d_H(v)) * (n - 2 * d_H(v))` bound, and exports a heavy edge
   `H.Adj u w` with `n ≤ 2 * (d_H(u) + d_H(w))` inherited from `G`'s Case A pair.

The tightened maximal 3-partite core is split into four disjoint structural leaves:
* `H1`: Case B maximal 3-partite core (`e < 83/500 n^2`, `δ < 63/200 n`, heavy edge).
* `H2`: Bichromatic-only Case A maximal 3-partite core (`∀ u w, col u = col w → 2 |N(u) ∪ N(w)| < n`).
* `H3`: Monochromatic-only Case A maximal 3-partite core (`∀ u w, col u ≠ col w → ¬ H.Adj u w → 2 |N(u) ∪ N(w)| < n`).
* `H4`: Mixed (both monochromatic & bichromatic) Case A maximal 3-partite core.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

/- ## Section 1: Disjoint structural leaves H1..H4 -/

/-- `H1`: Case B maximal 3-partite core (`e < 83/500 n^2`, `δ < 63/200 n`, heavy edge). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    H.CliqueFree 3 →
    (∀ u v : V, H.Adj u v → col u ≠ col v) →
    (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n →
    3 * n ^ 2 < 25 * H.edgeSet.ncard →
    5 * H.edgeSet.ncard < n ^ 2 →
    (∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S : Set V, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    (P 2).ncard ≤ (P 1).ncard →
    (P 1).ncard ≤ (P 0).ncard →
    n < 5 * (P 2).ncard →
    (∀ v : V, col v = 2 → (∃ u : V, col u = 0 ∧ H.Adj u v) ∧ (∃ u : V, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j →
      (P j).ncard * n ^ 2 < 25 * (n - 2 * (P i).ncard) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * (P 2).ncard < 5 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) →
    n ^ 3 * (n - (P 0).ncard) < 50 * (P 0).ncard * (n - 2 * (P 0).ncard) * H.edgeSet.ncard →
    (∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * n)) →
    (∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < n) →
    500 * H.edgeSet.ncard < 83 * n ^ 2 →
    (∃ v : V, 200 * (H.neighborSet v).ncard < 63 * n) →
    (∃ u w : V, H.Adj u w ∧ n ≤ 2 * ((H.neighborSet u).ncard + (H.neighborSet w).ncard)) →
    (∀ v : V, 4 * (H.induce (Set.univ \ H.neighborSet v)).edgeSet.ncard <
      (n - 1 - (H.neighborSet v).ncard) * (n - 2 * (H.neighborSet v).ncard)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
        50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Bichromatic-only Case A maximal 3-partite core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    H.CliqueFree 3 →
    (∀ u v : V, H.Adj u v → col u ≠ col v) →
    (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n →
    3 * n ^ 2 < 25 * H.edgeSet.ncard →
    5 * H.edgeSet.ncard < n ^ 2 →
    (∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S : Set V, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    (P 2).ncard ≤ (P 1).ncard →
    (P 1).ncard ≤ (P 0).ncard →
    n < 5 * (P 2).ncard →
    (∀ v : V, col v = 2 → (∃ u : V, col u = 0 ∧ H.Adj u v) ∧ (∃ u : V, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j →
      (P j).ncard * n ^ 2 < 25 * (n - 2 * (P i).ncard) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * (P 2).ncard < 5 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) →
    n ^ 3 * (n - (P 0).ncard) < 50 * (P 0).ncard * (n - 2 * (P 0).ncard) * H.edgeSet.ncard →
    (∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * n)) →
    (∀ u w : V, col u = col w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < n) →
    (∃ u w : V, col u ≠ col w ∧ ¬ H.Adj u w ∧
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ H.Adj u w →
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      50 * (H.neighborSet u ∩ H.neighborSet w).ncard < 11 * n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
        50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H3`: Monochromatic-only Case A maximal 3-partite core. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    H.CliqueFree 3 →
    (∀ u v : V, H.Adj u v → col u ≠ col v) →
    (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n →
    3 * n ^ 2 < 25 * H.edgeSet.ncard →
    5 * H.edgeSet.ncard < n ^ 2 →
    (∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S : Set V, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    (P 2).ncard ≤ (P 1).ncard →
    (P 1).ncard ≤ (P 0).ncard →
    n < 5 * (P 2).ncard →
    (∀ v : V, col v = 2 → (∃ u : V, col u = 0 ∧ H.Adj u v) ∧ (∃ u : V, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j →
      (P j).ncard * n ^ 2 < 25 * (n - 2 * (P i).ncard) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * (P 2).ncard < 5 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) →
    n ^ 3 * (n - (P 0).ncard) < 50 * (P 0).ncard * (n - 2 * (P 0).ncard) * H.edgeSet.ncard →
    (∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * n)) →
    (∀ u w : V, col u ≠ col w → ¬ H.Adj u w →
      2 * (H.neighborSet u ∪ H.neighborSet w).ncard < n) →
    (∃ u w : V, u ≠ w ∧ col u = col w ∧
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ H.Adj u w →
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      50 * (H.neighborSet u ∩ H.neighborSet w).ncard < 11 * n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
        50 * (H.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H4`: Mixed Case A maximal 3-partite core. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v : V | col v = i}
    H.CliqueFree 3 →
    (∀ u v : V, H.Adj u v → col u ≠ col v) →
    (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n →
    3 * n ^ 2 < 25 * H.edgeSet.ncard →
    5 * H.edgeSet.ncard < n ^ 2 →
    (∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S : Set V, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    (P 2).ncard ≤ (P 1).ncard →
    (P 1).ncard ≤ (P 0).ncard →
    n < 5 * (P 2).ncard →
    (∀ v : V, col v = 2 → (∃ u : V, col u = 0 ∧ H.Adj u v) ∧ (∃ u : V, col u = 1 ∧ H.Adj u v)) →
    (∀ i j : Fin 3, i ≠ j →
      (P j).ncard * n ^ 2 < 25 * (n - 2 * (P i).ncard) * (H.induce (P i ∪ P j)).edgeSet.ncard) →
    n * (P 2).ncard < 5 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) →
    n ^ 3 * (n - (P 0).ncard) < 50 * (P 0).ncard * (n - 2 * (P 0).ncard) * H.edgeSet.ncard →
    (∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * n)) →
    (∃ u w : V, u ≠ w ∧ col u = col w ∧
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard) →
    (∃ u w : V, col u ≠ col w ∧ ¬ H.Adj u w ∧
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ H.Adj u w →
      n ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      50 * (H.neighborSet u ∩ H.neighborSet w).ncard < 11 * n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
        50 * (H.induce V').edgeSet.ncard ≤ n ^ 2


/- ## Section 2: Blow-up, corner-orbit Andrásfai elimination, and maximal 3-partite extension -/

/-- Directed edge count in a union of a disjoint independent set I and a set S. -/
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

/-- Total edge count satisfies `5 * e(G) < n^2` for any dense-half counterexample. -/
theorem five_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  classical
  have hne : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have h := hH ∅ (by simp [hcard0])
    have hempty : 2 * (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty] at h2
      simpa using h2
    omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.five_mul_indep_lt_two_mul_card G hTF hH I hI
  have hedge : 2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.two_mul_edgeSet_ncard G
  have hsum : ∑ v : V, 5 * (G.neighborSet v).ncard < ∑ _v : V, 2 * Fintype.card V := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by simpa using hne))
    intro v _
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.deg_lt_two_fifths_of_alpha G hTF hα v
  rw [← Finset.mul_sum, ← hedge, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  nlinarith

/-- Master 2m-Blowup Theorem: the balanced (2m)-blowup of any counterexample G on n vertices
    is STILL a triangle-free counterexample on 2*m*n vertices, preserving edge density and degrees. -/
theorem blowup_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (H : SimpleGraph (V × Fin (2 * m))),
      (∀ u i v j, H.Adj (u, i) (v, j) ↔ G.Adj u v) ∧
      H.CliqueFree 3 ∧
      (∀ U : Set (V × Fin (2 * m)), 2 * U.ncard + 1 ≥ Fintype.card (V × Fin (2 * m)) →
        50 * (H.induce U).edgeSet.ncard > Fintype.card (V × Fin (2 * m)) ^ 2) ∧
      H.edgeSet.ncard = (2 * m) ^ 2 * G.edgeSet.ncard ∧
      (∀ u i, (H.neighborSet (u, i)).ncard = 2 * m * (G.neighborSet u).ncard) := by
  classical
  let H : SimpleGraph (V × Fin (2 * m)) := G.comap Prod.fst
  have hAdj : ∀ u i v j, H.Adj (u, i) (v, j) ↔ G.Adj u v := fun _ _ _ _ => Iff.rfl
  have hH_TF : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : H.Adj p q := hs.1 (by simp) (by simp) hpq
    have h2 : H.Adj q r := hs.1 (by simp) (by simp) hqr
    have h3 : H.Adj p r := hs.1 (by simp) (by simp) hpr
    exact not_adj_of_cliqueFree_three hTF h1 h2 h3
  have hH_deg : ∀ u i, (H.neighborSet (u, i)).ncard = 2 * m * (G.neighborSet u).ncard := by
    intro u i
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    have hprod : (H.neighborSet (u, i)).toFinset = (G.neighborSet u).toFinset ×ˢ (Finset.univ : Finset (Fin (2 * m))) := by
      ext ⟨v, j⟩
      simp [H]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hH_edges : H.edgeSet.ncard = (2 * m) ^ 2 * G.edgeSet.ncard := by
    have h1 : 2 * H.edgeSet.ncard = ∑ p : V × Fin (2 * m), (H.neighborSet p).ncard := by
      have hcard : H.edgeSet.ncard = #H.edgeFinset := by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro p _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
    have h2 : 2 * G.edgeSet.ncard = ∑ u : V, (G.neighborSet u).ncard := by
      have hcard : G.edgeSet.ncard = #G.edgeFinset := by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro u _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
    have hsum : ∑ p : V × Fin (2 * m), (H.neighborSet p).ncard =
        (2 * m) ^ 2 * ∑ u : V, (G.neighborSet u).ncard := by
      rw [Fintype.sum_prod_type]
      simp_rw [hH_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← h1, ← h2] at hsum
    have hmul2 : 2 * H.edgeSet.ncard = 2 * ((2 * m) ^ 2 * G.edgeSet.ncard) := by rw [hsum]; ring
    omega
  have hH_sparse : ∀ U : Set (V × Fin (2 * m)), 2 * U.ncard + 1 ≥ Fintype.card (V × Fin (2 * m)) →
      50 * (H.induce U).edgeSet.ncard > Fintype.card (V × Fin (2 * m)) ^ 2 := by
    intro U hU_card
    by_contra hle
    push Not at hle
    set n := Fintype.card V
    have hN : Fintype.card (V × Fin (2 * m)) = 2 * m * n := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [hN] at hU_card hle
    have hU_ge : m * n ≤ #U.toFinset := by
      rw [Set.ncard_eq_toFinset_card'] at hU_card
      have : 2 * m * n = 2 * (m * n) := by ring
      omega
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU_ge
    have hU₀_edges : 50 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard ≤ (2 * m * n) ^ 2 := by
      have hmono : (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
        have h1 : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
            ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) := two_mul_induce_edgeSet_ncard H U₀
        have h2 : 2 * (H.induce U).edgeSet.ncard =
            ∑ p ∈ U.toFinset, #(U.toFinset.filter (H.Adj p)) := by
          have h2' := two_mul_induce_edgeSet_ncard H U.toFinset
          rwa [Set.coe_toFinset] at h2'
        have hle2 : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) ≤ ∑ p ∈ U.toFinset, #(U.toFinset.filter (H.Adj p)) :=
          (Finset.sum_le_sum (fun p _ => Finset.card_le_card (Finset.filter_subset_filter _ hU₀_sub))).trans
            (Finset.sum_le_sum_of_subset hU₀_sub)
        omega
      omega
    let a₀ : V → ℕ := fun v => #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀))
    have ha₀_le : ∀ v, a₀ v ≤ 2 * m := fun v =>
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have ha₀_sum : ∑ v : V, a₀ v = m * n := by
      rw [← hU₀_card]
      have hbij : #U₀ = ∑ v : V, #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀)) := by
        have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
          (fun _ _ => Finset.mem_univ _)
        rw [this]
        apply Finset.sum_congr rfl; intro v _
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hp' := Finset.mem_filter.mp hp; simpa [← hp'.2] using hp'.1⟩
        · intro p1 hp1 p2 hp2 heq
          exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
        · intro i hi
          exact ⟨(v, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
      exact hbij.symm
    have hQ₀_eq : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
        ∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      have h1 : ∀ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀),
          #(U₀.filter (H.Adj (u, i))) = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
        intro u
        have hdeg : ∀ i : Fin (2 * m), #(U₀.filter (H.Adj (u, i))) =
            ∑ v : V, if G.Adj u v then a₀ v else 0 := by
          intro i
          have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
            (s := U₀.filter (H.Adj (u, i))) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          apply Finset.sum_congr rfl; intro v _
          by_cases huv : G.Adj u v
          · rw [if_pos huv]
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hp1 := (Finset.mem_filter.mp hp'.1).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp1⟩
            · intro p1 hp1 p2 hp2 heq
              exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
            · intro j hj
              exact ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, huv⟩, rfl⟩, rfl⟩
          · rw [if_neg huv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp heq
            have hadj : G.Adj u p.1 := (Finset.mem_filter.mp hp).2
            rw [heq] at hadj; exact huv hadj
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i)))
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), ∑ v : V, if G.Adj u v then a₀ v else 0 :=
              Finset.sum_congr rfl (fun i _ => hdeg i)
          _ = a₀ u * ∑ v : V, if G.Adj u v then a₀ v else 0 := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
      have hfibU : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) =
          ∑ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i))) := by
        have hpart := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
          (fun _ _ => Finset.mem_univ _) (fun p => #(U₀.filter (H.Adj p)))
        rw [← hpart]
        apply Finset.sum_congr rfl; intro u _
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp'.1⟩
        · intro p1 hp1 p2 hp2 heq
          exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
        · intro i hi
          exact ⟨(u, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          cases p with | mk v j => dsimp at hp'; subst hp'; rfl
      rw [hfibU]
      exact Finset.sum_congr rfl (fun u _ => h1 u)
    let x : V → ℚ := fun v => (a₀ v : ℚ) / (2 * (m : ℚ))
    have hm_nat_pos : 0 < m := by omega
    have hm_pos : (0 : ℚ) < 2 * (m : ℚ) := by positivity
    have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v
      refine ⟨by dsimp only [x]; positivity, ?_⟩
      dsimp only [x]
      rw [div_le_one hm_pos]
      exact_mod_cast ha₀_le v
    have hsum_x : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v := by
      have h1 : ∑ v : V, x v = (∑ v : V, (a₀ v : ℚ)) / (2 * (m : ℚ)) := by
        dsimp only [x]; rw [Finset.sum_div]
      have h2 : ∑ v : V, (a₀ v : ℚ) = (m : ℚ) * (n : ℚ) := by
        exact_mod_cast ha₀_sum
      rw [h1, h2]
      have hn_eq : (Fintype.card V : ℚ) = (n : ℚ) := rfl
      rw [hn_eq, div_le_div_iff₀ (by norm_num) hm_pos]
      linarith
    have hedge_x : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
        (Fintype.card V : ℚ) ^ 2 := by
      have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          (∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0) /
            (2 * (m : ℚ)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        split_ifs
        · dsimp only [x]; ring
        · simp
      have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0) =
          2 * ((H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℚ) := by
        have hq : ((2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℕ) : ℚ) =
            ((∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 : ℕ) : ℚ) :=
          congrArg Nat.cast hQ₀_eq
        have hcast : ((∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 : ℕ) : ℚ) =
            ∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0 := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> simp
        rw [← hcast, ← hq]
        push_cast; rfl
      have h3 : 50 * ((H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℚ) ≤
          (2 * (m : ℚ) * (n : ℚ)) ^ 2 := by
        exact_mod_cast hU₀_edges
      rw [h1, h2]
      have hm2_pos : (0 : ℚ) < (2 * (m : ℚ)) ^ 2 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hm2_pos]
      have hn_eq : (Fintype.card V : ℚ) = (n : ℚ) := rfl
      rw [hn_eq]
      nlinarith
    obtain ⟨V', hV'1, hV'2⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half_half G x hbox hsum_x hedge_x
    exact absurd hV'2 (not_le.mpr (hH V' hV'1))
  exact ⟨H, hAdj, hH_TF, hH_sparse, hH_edges, hH_deg⟩


/-- Cauchy-Schwarz in ℤ for Fin m. -/
lemma sq_sum_le_card_mul_sum_sq_int {m : ℕ} (a : Fin m → ℤ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℤ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
      2 * (m : ℤ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
    have hsub : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
        (m : ℤ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
      intro i
      have hstep : ∀ j : Fin m, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 := fun _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul2 : ∑ i : Fin m, 2 * a i = 2 * ∑ i : Fin m, a i := (Finset.mul_sum _ _ _).symm
    rw [hmul2]; ring
  linarith

/-- Helper: if n > 0 divides (a - b) and |a - b| < n, then a = b. -/
lemma int_eq_of_dvd_sub {n a b : ℤ} (hn : 0 < n) (hdvd : n ∣ (a - b))
    (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith only [hn, hq, h1, h2]
  rw [hq0, mul_zero] at hq; omega

/-- Helper: if n > 0 and x % n = y % n and |x - y| < n, then x = y. -/
lemma int_eq_of_emod_eq {n x y : ℤ} (hn : 0 < n) (hmod : x % n = y % n)
    (h1 : x - y < n) (h2 : y - x < n) : x = y :=
  int_eq_of_dvd_sub hn (Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])) h1 h2

/-- Sorting bijection: for any key function key : V -> ℕ on a finite type V,
    there is an equivalence e : Fin (card V) ≃ V with key (e i) non-decreasing. -/
lemma exists_sorted_equiv {V : Type} [Fintype V] (key : V → ℕ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → key (e i) ≤ key (e j) := by
  classical
  let L := (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpair : L.Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      (Finset.univ : Finset V).toList
    exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)
  let fn : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective fn := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
      exact Fin.ext hidx
    · intro x
      have hxmem : x ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxmem
      exact ⟨⟨idx, by omega⟩, rfl⟩
  refine ⟨Equiv.ofBijective fn hbij, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt

/-- Standalone corner-orbit telescoping & square-completion contradiction for Theorem H1. -/
lemma andrasfai_corner_orbit_contra
    {n k eF : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h5e : 5 * eF < n ^ 2)
    (f : ℤ → ℤ)
    (hf_per : ∀ x : ℤ, f (x + n) = f x + n)
    (hf_gt : ∀ x : ℤ, x < f x)
    (hf_le : ∀ x : ℤ, f x ≤ x + k - 1)
    (hE_bound : 2 * (∑ i : Fin n, ((i.val : ℤ) + k - f i.val)) + (n : ℤ) ≤ 2 * (eF : ℤ))
    (hArc_gt : ∀ t : ℤ, ∀ h_t : ℤ, t < h_t →
      (∀ x : ℤ, t ≤ x → x < h_t → f x < t + k) → t + k ≤ f h_t →
      (n : ℤ) ^ 2 < 50 * ∑ j ∈ Finset.range (h_t - t).toNat, (t + k - f (t + (j : ℤ)))) :
    False := by
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hex_h : ∀ t : ℤ, ∃ j : ℕ, t + k ≤ f (t + (j : ℤ)) := fun t => ⟨k, by have := hf_gt (t + k); omega⟩
  let h : ℤ → ℤ := fun t => t + (Nat.find (hex_h t) : ℤ)
  have hh_spec : ∀ t : ℤ, t + k ≤ f (h t) := fun t => Nat.find_spec (hex_h t)
  have hh_min : ∀ t x : ℤ, t ≤ x → x < h t → f x < t + k := by
    intro t x htx hxh
    have hlt_find : (x - t).toNat < Nat.find (hex_h t) := by dsimp only [h] at hxh; omega
    have hnot := Nat.find_min (hex_h t) hlt_find
    rw [show t + ((x - t).toNat : ℤ) = x by omega] at hnot; omega
  have hh_gt : ∀ t : ℤ, t < h t := by
    intro t
    have h0 : ¬ (t + k ≤ f (t + (0 : ℕ))) := by simp only [Nat.cast_zero, add_zero]; have := hf_le t; omega
    have hpos : 0 < Nat.find (hex_h t) := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ Nat.find_spec (hex_h t)))
    dsimp only [h]; omega
  let iter : ℕ → ℤ := fun j => Nat.iterate h j 0
  have hiter_succ : ∀ j : ℕ, iter (j + 1) = h (iter j) := fun j => Function.iterate_succ_apply' h j 0
  have hiter_mono : ∀ a b : ℕ, a < b → iter a < iter b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rw [hiter_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hh_gt _
      · exact (ih hlt).trans (hh_gt _)
  let modFn : Fin (n + 1) → Fin n := fun j =>
    ⟨(iter j.val % (n : ℤ)).toNat, by
      have := Int.emod_nonneg (iter j.val) (by omega : (n : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (iter j.val) hn_pos_z; omega⟩
  have hnot_inj : ¬ Function.Injective modFn := by
    intro hinj; have hcard := Fintype.card_le_of_injective modFn hinj; simp at hcard
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨j₁, j₂, hmod_eq, hjne⟩ := hnot_inj
  have hex_ab : ∃ a b : ℕ, a < b ∧ iter a % (n : ℤ) = iter b % (n : ℤ) := by
    have heq_m : iter j₁.val % (n : ℤ) = iter j₂.val % (n : ℤ) := by
      have h1 := congrArg Fin.val hmod_eq
      have h2 := Int.emod_nonneg (iter j₁.val) (by omega : (n : ℤ) ≠ 0)
      have h3 := Int.emod_nonneg (iter j₂.val) (by omega : (n : ℤ) ≠ 0)
      dsimp only [modFn] at h1; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁.val, j₂.val, hlt, heq_m⟩
    · exact ⟨j₂.val, j₁.val, hgt, heq_m.symm⟩
  obtain ⟨a, b, hab, hmod_ab⟩ := hex_ab
  set m := b - a
  have hm1 : 1 ≤ m := by omega
  let s : ℕ → ℤ := fun r => iter (a + r)
  have hs_succ : ∀ r : ℕ, s (r + 1) = h (s r) := fun r => by
    dsimp only [s]; rw [show a + (r + 1) = (a + r) + 1 by omega, hiter_succ]
  have hs_diff_pos : ∀ r : ℕ, 1 ≤ s (r + 1) - s r := fun r => by rw [hs_succ]; have := hh_gt (s r); omega
  have hdvd_sm : (n : ℤ) ∣ (s m - s 0) := by
    have hsm : s m = iter b := by dsimp only [s]; congr 1; omega
    have hs0 : s 0 = iter a := by simp [s]
    rw [hsm, hs0]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_ab, sub_self, Int.zero_emod])
  obtain ⟨p, hp_eq⟩ := hdvd_sm
  have hp_pos : (1 : ℤ) ≤ p := by
    have hsm_gt : s 0 < s m := by
      have h1 : s m = iter b := by dsimp only [s]; congr 1; omega
      have h2 : s 0 = iter a := by simp [s]
      rw [h1, h2]; exact hiter_mono a b hab
    nlinarith only [hp_eq, hsm_gt, hn_pos_z]
  let Δ : Fin m → ℤ := fun r => s (r.val + 1) - s r.val
  have hΔ_sum : ∑ r : Fin m, Δ r = p * (n : ℤ) := by
    have htele : ∀ l : ℕ, ∑ r ∈ Finset.range l, (s (r + 1) - s r) = s l - s 0 := by
      intro l; induction l with | zero => simp | succ l ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun r => s (r + 1) - s r), htele m, hp_eq]; ring
  let eA : Fin m → ℤ := fun r =>
    ∑ j ∈ Finset.range (Δ r).toNat, (s r.val + k - f (s r.val + (j : ℤ)))
  have heA_gt : ∀ r : Fin m, (n : ℤ) ^ 2 < 50 * eA r := by
    intro r
    have hΔ_eq : h (s r.val) - s r.val = Δ r := by dsimp only [Δ]; rw [hs_succ]
    have h1 := hArc_gt (s r.val) (h (s r.val)) (hh_gt _) (hh_min _) (hh_spec _)
    rwa [hΔ_eq] at h1
  have htele_eA : 2 * (∑ r : Fin m, eA r) =
      p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hper_r : ∀ r : Fin m, 2 * eA r =
        2 * (∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) - (Δ r) * (Δ r - 1) := by
      intro r
      dsimp only [eA]
      have hsplit : ∀ j ∈ Finset.range (Δ r).toNat,
          s r.val + k - f (s r.val + (j : ℤ)) = g (s r.val + (j : ℤ)) - (j : ℤ) := fun _ _ => by dsimp only [g]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, mul_sub]
      congr 1
      have hsum_j : 2 * ∑ j ∈ Finset.range (Δ r).toNat, (j : ℤ) =
          ((Δ r).toNat : ℤ) * (((Δ r).toNat : ℤ) - 1) := by
        have hnat : 2 * ∑ j ∈ Finset.range (Δ r).toNat, j = (Δ r).toNat * ((Δ r).toNat - 1) := by
          have := Finset.sum_range_id (Δ r).toNat
          have hmul := congrArg (2 * ·) this
          have hdiv : 2 * ((Δ r).toNat * ((Δ r).toNat - 1) / 2) = (Δ r).toNat * ((Δ r).toNat - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
          linarith only [hmul, hdiv]
        have hcast : ((2 * ∑ j ∈ Finset.range (Δ r).toNat, j : ℕ) : ℤ) =
            (((Δ r).toNat * ((Δ r).toNat - 1) : ℕ) : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hcast
        have hposΔ := hs_diff_pos r.val
        have hsub1 : (((Δ r).toNat - 1 : ℕ) : ℤ) = ((Δ r).toNat : ℤ) - 1 := by dsimp only [Δ]; omega
        rw [hsub1] at hcast; exact hcast
      have hposΔ := hs_diff_pos r.val
      have htoNat : ((Δ r).toNat : ℤ) = Δ r := by dsimp only [Δ]; omega
      rw [hsum_j, htoNat]
    have hsum_r : 2 * ∑ r : Fin m, eA r =
        2 * (∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) -
        ∑ r : Fin m, (Δ r) * (Δ r - 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun r _ => hper_r r), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcont : ∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ)) =
        ∑ x ∈ Finset.range (p.toNat * n), g (s 0 + (x : ℤ)) := by
      have hgen : ∀ l : ℕ, l ≤ m →
          ∑ r ∈ Finset.range l, ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)) =
          ∑ x ∈ Finset.range (s l - s 0).toNat, g (s 0 + (x : ℤ)) := by
        intro l _; induction l with
        | zero => simp
        | succ l ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hpos_l : 0 ≤ s l - s 0 := by
            clear ih; induction l with | zero => simp | succ l' ih' => have := hs_diff_pos l'; omega
          have hpos_step := hs_diff_pos l
          have hadd_len : (s (l + 1) - s 0).toNat = (s l - s 0).toNat + (s (l + 1) - s l).toNat := by omega
          rw [hadd_len, Finset.sum_range_add]; congr 1
          apply Finset.sum_congr rfl; intro j _; congr 1; omega
      have h1 := hgen m (le_refl m)
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)))] at h1
      have hlen_pm : (s m - s 0).toNat = p.toNat * n := by
        rw [hp_eq]
        have heq : (n : ℤ) * p = ((p.toNat * n : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [heq, Int.toNat_natCast]
      rw [hlen_pm] at h1; exact h1
    have hper_block : ∀ q : ℕ, ∑ x ∈ Finset.range (q * n), g (s 0 + (x : ℤ)) =
        (q : ℤ) * ∑ i : Fin n, g i.val := by
      intro q
      have h1block : ∀ y : ℤ, ∑ x ∈ Finset.range n, g (y + (x : ℤ)) = ∑ i : Fin n, g i.val := by
        intro y
        have hstep : ∀ x : ℕ, g (y + (x : ℤ)) = g ((y + (x : ℤ)) % (n : ℤ)) := by
          intro x
          have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ)) (n : ℤ)
          have hg_mul : ∀ t c : ℤ, g (t + c * (n : ℤ)) = g t := by
            intro t c
            induction c using Int.induction_on with
            | zero => simp
            | succ c ih => rw [show t + (↑c + 1) * (n : ℤ) = (t + ↑c * (n : ℤ)) + n by ring, hg_per, ih]
            | pred c ih =>
              have hback : g (t + (-(↑c : ℤ) - 1) * (n : ℤ)) = g ((t + (-(↑c : ℤ) - 1) * (n : ℤ)) + n) := (hg_per _).symm
              rw [hback, show t + (-(↑c : ℤ) - 1) * (n : ℤ) + n = t + (-(↑c : ℤ)) * (n : ℤ) by ring]; exact ih
          have heq : y + (x : ℤ) = (y + (x : ℤ)) % (n : ℤ) + ((y + (x : ℤ)) / (n : ℤ)) * (n : ℤ) := by linarith
          conv_lhs => rw [heq]; exact hg_mul _ _
        rw [← Fin.sum_univ_eq_sum_range (fun x => g (y + (x : ℤ)))]
        let sh : Fin n ≃ Fin n :=
          { toFun := fun x => ⟨((y + (x.val : ℤ)) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (y + x.val) hn_pos_z; omega⟩
            invFun := fun z => ⟨(((z.val : ℤ) - y) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos ((z.val : ℤ) - y) hn_pos_z; omega⟩
            left_inv := fun x => Fin.ext (by
              dsimp only
              have hx := x.isLt
              have h1 := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have h3 : ((((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) - y) % (n : ℤ) = (x.val : ℤ) := by
                rw [show (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) = (y + (x.val : ℤ)) % (n : ℤ) by omega,
                  Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast])
            right_inv := fun z => Fin.ext (by
              dsimp only
              have hz := z.isLt
              have h1 := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have h3 : (y + ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ)) % (n : ℤ) = (z.val : ℤ) := by
                rw [show ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ) = ((z.val : ℤ) - y) % (n : ℤ) by omega,
                  Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast]) }
        refine Fintype.sum_equiv sh _ _ (fun x => ?_)
        rw [hstep x.val]; congr 1
        show (y + (x.val : ℤ)) % (n : ℤ) = (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ)
        have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0); omega
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have htail : ∑ x ∈ Finset.range n, g (s 0 + ((q * n + x : ℕ) : ℤ)) = ∑ i : Fin n, g i.val := by
          have : ∀ x : ℕ, s 0 + ((q * n + x : ℕ) : ℤ) = (s 0 + (q * n : ℕ)) + (x : ℤ) := fun _ => by push_cast; ring
          simp_rw [this]; exact h1block _
        rw [htail]; push_cast; ring
    rw [hsum_r, hcont, hper_block p.toNat]
    have hp_toNat : (p.toNat : ℤ) = p := by omega
    rw [hp_toNat]
    have hΔ_expand : ∑ r : Fin m, (Δ r) * (Δ r - 1) = (∑ r : Fin m, (Δ r) ^ 2) - p * (n : ℤ) := by
      have h1 : ∀ r : Fin m, (Δ r) * (Δ r - 1) = (Δ r) ^ 2 - Δ r := fun _ => by ring
      simp_rw [h1]; rw [Finset.sum_sub_distrib, hΔ_sum]
    rw [hΔ_expand]; ring
  set S_eA : ℤ := ∑ r : Fin m, eA r
  set eFz : ℤ := (eF : ℤ)
  have h1 : 2 * S_eA ≤ 2 * p * eFz - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hmul : p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) ≤ p * (2 * eFz) :=
      mul_le_mul_of_nonneg_left hE_bound (by omega)
    dsimp only [S_eA]; linarith only [htele_eA, hmul]
  have hcs : (p * (n : ℤ)) ^ 2 ≤ (m : ℤ) * ∑ r : Fin m, (Δ r) ^ 2 := by
    rw [← hΔ_sum]; exact sq_sum_le_card_mul_sum_sq_int Δ
  have h2 : 2 * (m : ℤ) * S_eA ≤ 2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
    linarith only [hmul, hcs]
  have h3 : 2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA ≤ (m : ℤ) ^ 2 * eFz ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℤ))
    have hsq : (m : ℤ) ^ 2 * eFz ^ 2 - (n : ℤ) ^ 2 * (2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2) =
        (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := by ring
    have hsq0 : (0 : ℤ) ≤ (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := sq_nonneg _
    linarith only [hmul, hsq, hsq0]
  have h4 : 50 * (n : ℤ) ^ 2 * S_eA < (m : ℤ) * (n : ℤ) ^ 4 := by
    have h5e_z : 5 * eFz < (n : ℤ) ^ 2 := by dsimp only [eFz]; exact_mod_cast h5e
    have heF_nn : (0 : ℤ) ≤ eFz := Int.natCast_nonneg _
    have h5e_sq : (5 * eFz) ^ 2 < ((n : ℤ) ^ 2) ^ 2 := by nlinarith only [h5e_z, heF_nn]
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hmul50 : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) < (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by
      have hL : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) = 25 * (2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA) := by ring
      have hR : 25 * ((m : ℤ) ^ 2 * eFz ^ 2) = (m : ℤ) ^ 2 * (5 * eFz) ^ 2 := by ring
      have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos hm_pos
      have hlt := mul_lt_mul_of_pos_left h5e_sq hm2
      have hR2 : (m : ℤ) ^ 2 * ((n : ℤ) ^ 2) ^ 2 = (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by ring
      linarith only [h3, hL, hR, hlt, hR2]
    exact lt_of_mul_lt_mul_left hmul50 hm_pos.le
  have hsum_gt : (m : ℤ) * (n : ℤ) ^ 2 < 50 * S_eA := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun r _ => heA_gt r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hlt
    exact hlt
  have hcontra : (m : ℤ) * (n : ℤ) ^ 4 < 50 * (n : ℤ) ^ 2 * S_eA := by
    have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos hn_pos_z
    have hmul := mul_lt_mul_of_pos_left hsum_gt hn2_pos
    have hL : (n : ℤ) ^ 2 * ((m : ℤ) * (n : ℤ) ^ 2) = (m : ℤ) * (n : ℤ) ^ 4 := by ring
    have hR : (n : ℤ) ^ 2 * (50 * S_eA) = 50 * (n : ℤ) ^ 2 * S_eA := by ring
    linarith only [hmul, hL, hR]
  linarith only [h4, hcontra]

/-- Universal Andrásfai Blowup Theorem (Theorem H1 — Bedenknecht-Mota-Reiher-Schacht 2019, all finite n):
    For ALL d >= 1, no And(d)-homomorphic graph satisfies the Erdős #128 dense-half hypothesis!
    (Takes the Keevash-Sudakov Theorem A corollary `5 * e < n^2` as a parameter for modularity.) -/
theorem not_hom_andrasfai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h5e_rule : ∀ H : SimpleGraph V, H.CliqueFree 3 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
      5 * H.edgeSet.ncard < Fintype.card V ^ 2)
    (d : ℕ) (hd : 1 ≤ d) (φ : V → Fin (3 * d - 1))
    (hφ : ∀ u v : V, G.Adj u v →
      d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
      ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d) :
    False := by
  classical
  let N := 3 * d - 1
  set n := Fintype.card V
  set k := n / 2
  have hN2 : 2 ≤ N := by omega
  -- If n <= 1, V' = ∅ contradicts hH
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 := hH (∅ : Set V) (by simp; omega)
    have hemp : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h1 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty, Finset.sum_empty] at h1; omega
    omega
  have hk1 : 1 ≤ k := by omega
  -- Step 1: Pass to the complete And(d)-blowup Gfull >= G
  let adjFull : V → V → Prop := fun u v =>
    d ≤ ((φ v).val + N - (φ u).val) % N ∧ ((φ v).val + N - (φ u).val) % N < 2 * d
  have hadj_symm : ∀ u v : V, adjFull u v → adjFull v u := by
    intro u v ⟨hlo, hhi⟩
    have hu : (φ u).val < N := (φ u).isLt
    have hv : (φ v).val < N := (φ v).isLt
    dsimp only [adjFull]
    by_cases hle : (φ u).val ≤ (φ v).val
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val - (φ u).val := by
        rw [show (φ v).val + N - (φ u).val = ((φ v).val - (φ u).val) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((φ u).val + N - (φ v).val) % N = N - ((φ v).val - (φ u).val) := by
        rw [show (φ u).val + N - (φ v).val = N - ((φ v).val - (φ u).val) by omega,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val + N - (φ u).val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : ((φ u).val + N - (φ v).val) % N = (φ u).val - (φ v).val := by
        rw [show (φ u).val + N - (φ v).val = ((φ u).val - (φ v).val) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hadj_irrefl : ∀ u : V, ¬ adjFull u u := by
    intro u ⟨hlo, _⟩
    have hu : (φ u).val < N := (φ u).isLt
    have h0 : ((φ u).val + N - (φ u).val) % N = 0 := by
      rw [show (φ u).val + N - (φ u).val = N by omega, Nat.mod_self]
    omega
  let Gfull : SimpleGraph V :=
    { Adj := adjFull
      symm := ⟨fun _ _ h => hadj_symm _ _ h⟩
      loopless := ⟨hadj_irrefl⟩ }
  have hGGfull : ∀ u v : V, G.Adj u v → Gfull.Adj u v := by
    intro u v h; exact hφ u v h
  have hGfull_TF : Gfull.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : Gfull.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : Gfull.Adj b c := hs.1 (by simp) (by simp) hbc
    have h3 : Gfull.Adj c a := hs.1 (by simp) (by simp) hac.symm
    have ha := (φ a).isLt; have hb := (φ b).isLt; have hc := (φ c).isLt
    set x := ((φ b).val + N - (φ a).val) % N
    set y := ((φ c).val + N - (φ b).val) % N
    set z := ((φ a).val + N - (φ c).val) % N
    have hmod : (x + y + z) % N = 0 := by
      have hsum : ((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
          ((φ a).val + N - (φ c).val) = 3 * N := by omega
      have h1' : (x + y + z) % N =
          (((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
            ((φ a).val + N - (φ c).val)) % N := by
        dsimp only [x, y, z]; simp [Nat.add_mod]
      rw [h1', hsum]; exact Nat.mul_mod_left 3 N
    have hlo : 3 * d ≤ x + y + z := by omega
    have hhi : x + y + z + 3 ≤ 6 * d := by omega
    have hdiv : N ∣ (x + y + z) := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdiv
    have hN_eq : N + 1 = 3 * d := by omega
    have hq1 : 1 < q := by nlinarith only [hq, hlo, hN_eq]
    have hq2 : q < 2 := by nlinarith only [hq, hhi, hN_eq, hd]
    omega
  have hGfull_H : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n →
      50 * (Gfull.induce V').edgeSet.ncard > n ^ 2 := by
    intro V' hV'
    have hG_gt := hH V' hV'
    have hmono : (G.induce V').edgeSet.ncard ≤ (Gfull.induce V').edgeSet.ncard := by
      have h1 := two_mul_induce_edgeSet_ncard G V'.toFinset
      have h2 := two_mul_induce_edgeSet_ncard Gfull V'.toFinset
      rw [Set.coe_toFinset] at h1 h2
      have hle : ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (G.Adj u)) ≤
          ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (Gfull.Adj u)) :=
        Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, hGGfull u v hv'.2⟩))
      omega
    omega
  have h5e : 5 * Gfull.edgeSet.ncard < n ^ 2 := h5e_rule Gfull hGfull_TF hGfull_H
  -- Step 2: Cyclic ordering e : Fin n ≃ V sorted by φ, lifted to ℤ
  obtain ⟨e, he_mono⟩ := exists_sorted_equiv (fun u : V => (φ u).val)
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  have hN_pos_z : (0 : ℤ) < (N : ℤ) := by omega
  let v : ℤ → V := fun x => e ⟨(x % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x hn_pos_z
    omega⟩
  have hv_per : ∀ x : ℤ, v (x + n) = v x := by
    intro x; dsimp only [v]; congr 1; apply Fin.ext; simp [Int.add_emod_right]
  have hv_inj_mod : ∀ x y : ℤ, v x = v y ↔ x % (n : ℤ) = y % (n : ℤ) := by
    intro x y
    dsimp only [v]
    constructor
    · intro h
      have h1 := congrArg Fin.val (e.injective h)
      dsimp only at h1
      have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
      have hy0 := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
      omega
    · intro h; congr 1; apply Fin.ext; simp [h]
  let w : ℕ → ℕ := fun r => #(Finset.univ.filter (fun u : V => (φ u).val = r))
  let P : ℕ → ℕ := fun r => ∑ i ∈ Finset.range r, w i
  have hP0 : P 0 = 0 := by simp [P]
  have hPN : P N = n := by
    dsimp only [P, w, n]
    have hbij : ∑ i ∈ Finset.range N, #(Finset.univ.filter (fun u : V => (φ u).val = i)) =
        ∑ r : Fin N, #(Finset.univ.filter (fun u : V => φ u = r)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro r _
      congr 1; ext u; simp [Fin.ext_iff]
    rw [hbij, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hP_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → P r₁ ≤ P r₂ := fun r₁ r₂ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hP_lt_card : ∀ r : ℕ, r ≤ N → P r = #(Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r)) := by
    intro r _
    induction r with
    | zero => simp [P]
    | succ r ih =>
      rw [show P (r + 1) = P r + w r by dsimp only [P]; rw [Finset.sum_range_succ]]
      rw [ih (by omega)]
      have hsplit : Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r + 1) =
          Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r) ∪
          Finset.univ.filter (fun i : Fin n => (φ (e i)).val = r) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r))
          (Finset.univ.filter (fun i : Fin n => (φ (e i)).val = r)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      congr 1
      dsimp only [w]
      refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simp [hu]
      · intro u₁ _ u₂ _ h; exact e.symm.injective h
      · intro i hi; exact ⟨e i, by simpa using hi, e.symm_apply_apply i⟩
  have hP_interval : ∀ i : Fin n, P (φ (e i)).val ≤ i.val ∧ i.val < P ((φ (e i)).val + 1) := by
    intro i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    constructor
    · -- Every j < P r? No: every j with key (e j) < r must satisfy j < i!
      have hsub : Finset.univ.filter (fun j : Fin n => (φ (e j)).val < r) ⊆
          Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
        intro j hj
        have hjr : (φ (e j)).val < r := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : i ≤ j := Fin.le_def.mpr (by omega)
        have := he_mono i j hle; omega
      have h1 := hP_lt_card r (by omega)
      have h2 := Finset.card_le_card hsub
      have h3 : #(Finset.univ.filter (fun j : Fin n => j.val < i.val)) = i.val := by
        refine (Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (Finset.card_range i.val)
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
      omega
    · -- Every j <= i has key (e j) <= r < r + 1!
      have hsub : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆
          Finset.univ.filter (fun j : Fin n => (φ (e j)).val < r + 1) := by
        intro j hj
        have hle : j ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
        have := he_mono j i hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h1 := hP_lt_card (r + 1) (by omega)
      have h2 := Finset.card_le_card hsub
      have h3 : #(Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)) = i.val + 1 := by
        refine (Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (Finset.card_range (i.val + 1))
        · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩, rfl⟩
      omega
  let PZ : ℤ → ℤ := fun r => (r / (N : ℤ)) * (n : ℤ) + (P ((r % (N : ℤ)).toNat) : ℤ)
  have hPZ_per : ∀ r : ℤ, PZ (r + N) = PZ r + n := by
    intro r; dsimp only [PZ]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega : (N : ℤ) ≠ 0), Int.add_emod_right]
    ring
  have hPZ_mono : ∀ r₁ r₂ : ℤ, r₁ ≤ r₂ → PZ r₁ ≤ PZ r₂ := by
    intro r₁ r₂ hle
    dsimp only [PZ]
    have hq_le : r₁ / (N : ℤ) ≤ r₂ / (N : ℤ) := Int.ediv_le_ediv hN_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hm1 := Int.emod_nonneg r₁ (by omega : (N : ℤ) ≠ 0)
      have hm2 := Int.emod_nonneg r₂ (by omega : (N : ℤ) ≠ 0)
      have hdiv1 := Int.mul_ediv_add_emod r₁ (N : ℤ)
      have hdiv2 := Int.mul_ediv_add_emod r₂ (N : ℤ)
      rw [hq] at hdiv1
      have hm_le : (r₁ % (N : ℤ)).toNat ≤ (r₂ % (N : ℤ)).toNat := by omega
      have := hP_mono _ _ hm_le; omega
    · have hm1_lt : (r₁ % (N : ℤ)).toNat < N := by
        have := Int.emod_lt_of_pos r₁ hN_pos_z
        have := Int.emod_nonneg r₁ (by omega : (N : ℤ) ≠ 0); omega
      have hP1 : P ((r₁ % (N : ℤ)).toNat) ≤ n := by rw [← hPN]; exact hP_mono _ _ (by omega)
      have hstep : (r₁ / (N : ℤ) + 1) * (n : ℤ) ≤ (r₂ / (N : ℤ)) * (n : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hP2 : (0 : ℤ) ≤ (P ((r₂ % (N : ℤ)).toNat) : ℤ) := Int.natCast_nonneg _
      linarith
  let partOf : ℤ → ℤ := fun x => (x / (n : ℤ)) * (N : ℤ) + ((φ (v x)).val : ℤ)
  have hpart_per : ∀ x : ℤ, partOf (x + n) = partOf x + N := by
    intro x; dsimp only [partOf]
    rw [hv_per, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega : (n : ℤ) ≠ 0)]
    ring
  have hpart_mono : ∀ x y : ℤ, x ≤ y → partOf x ≤ partOf y := by
    intro x y hle
    dsimp only [partOf]
    have hq_le : x / (n : ℤ) ≤ y / (n : ℤ) := Int.ediv_le_ediv hn_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
      have hy0 := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
      have hdx := Int.mul_ediv_add_emod x (n : ℤ)
      have hdy := Int.mul_ediv_add_emod y (n : ℤ)
      rw [hq] at hdx
      have hlt_x := Int.emod_lt_of_pos x hn_pos_z
      have hlt_y := Int.emod_lt_of_pos y hn_pos_z
      have hfin : (⟨(x % (n : ℤ)).toNat, by omega⟩ : Fin n) ≤ ⟨(y % (n : ℤ)).toNat, by omega⟩ :=
        Fin.le_def.mpr (by dsimp only; omega)
      have hm := he_mono _ _ hfin
      dsimp only [v]
      omega
    · have hxN : (φ (v x)).val < N := (φ (v x)).isLt
      have hstep : (x / (n : ℤ) + 1) * (N : ℤ) ≤ (y / (n : ℤ)) * (N : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hy0 : (0 : ℤ) ≤ ((φ (v y)).val : ℤ) := Int.natCast_nonneg _
      linarith
  have hpart_int : ∀ x : ℤ, PZ (partOf x) ≤ x ∧ x < PZ (partOf x + 1) := by
    intro x
    set q := x / (n : ℤ)
    have hdx := Int.mul_ediv_add_emod x (n : ℤ)
    have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
    have hxlt := Int.emod_lt_of_pos x hn_pos_z
    let i : Fin n := ⟨(x % (n : ℤ)).toNat, by omega⟩
    have hi_val : (i.val : ℤ) = x % (n : ℤ) := by dsimp only [i]; omega
    have hvx : v x = e i := rfl
    have ⟨hlo, hhi⟩ := hP_interval i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    have hPZ_r : PZ (partOf x) = q * (n : ℤ) + (P r : ℤ) := by
      dsimp only [PZ, partOf, q, r]
      rw [hvx]
      have hdiv : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) / (N : ℤ) = x / (n : ℤ) := by
        rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega), add_zero]
      have hmod : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) % (N : ℤ) = ((φ (e i)).val : ℤ) := by
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      rw [hdiv, hmod, Int.toNat_natCast]
    have hPZ_r1 : PZ (partOf x + 1) = q * (n : ℤ) + (P (r + 1) : ℤ) := by
      by_cases htop : r + 1 < N
      · have htop' : ((φ (e i)).val : ℤ) + 1 < (N : ℤ) := by dsimp only [r] at htop; omega
        have hdiv0 : (((φ (e i)).val : ℤ) + 1) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) htop'
        have hmod0 : (((φ (e i)).val : ℤ) + 1) % (N : ℤ) = ((φ (e i)).val : ℤ) + 1 := Int.emod_eq_of_lt (by omega) htop'
        dsimp only [PZ, partOf, q, r]
        rw [hvx, add_assoc]
        have hdiv : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) / (N : ℤ) = x / (n : ℤ) := by
          rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0),
            hdiv0, add_zero]
        have hmod : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) % (N : ℤ) = (((φ (e i)).val : ℤ) + 1) := by
          rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, hmod0]
        rw [hdiv, hmod, show (((φ (e i)).val : ℤ) + 1).toNat = (φ (e i)).val + 1 by omega]
      · have hr_eq : r + 1 = N := by omega
        have hr_eq_z : ((φ (e i)).val : ℤ) + 1 = (N : ℤ) := by dsimp only [r] at hr_eq; exact_mod_cast hr_eq
        have heq : partOf x + 1 = (q + 1) * (N : ℤ) := by
          dsimp only [partOf, q]; rw [hvx]; linarith
        rw [heq]
        dsimp only [PZ]
        rw [Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0), Int.mul_emod_left, Int.toNat_zero,
          hP0, hr_eq, hPN]
        push_cast; ring
    rw [hPZ_r, hPZ_r1]
    have hx_eq : x = q * (n : ℤ) + (i.val : ℤ) := by dsimp only [q]; linarith
    omega
  -- Define lifted non-neighbor map f : ℤ -> ℤ
  let f : ℤ → ℤ := fun x => PZ (partOf x + d)
  have hf_mono : ∀ x y : ℤ, x ≤ y → f x ≤ f y := fun x y h => hPZ_mono _ _ (by have := hpart_mono x y h; omega)
  have hf_per : ∀ x : ℤ, f (x + n) = f x + n := by
    intro x; dsimp only [f]; rw [hpart_per, show partOf x + N + d = (partOf x + d) + N by ring, hPZ_per]
  have hf_gt : ∀ x : ℤ, x < f x := by
    intro x
    have h1 := (hpart_int x).2
    have h2 : PZ (partOf x + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
    exact lt_of_lt_of_le h1 h2
  -- Independent-half check: f x <= x + k - 1 for all x
  have hf_le : ∀ x : ℤ, f x ≤ x + k - 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    let A : Finset V := (Finset.range k).image (fun j : ℕ => v (x + (j : ℤ)))
    have hAcard : #A = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
      omega
    have hAindep : ∀ u ∈ A, ∀ w' ∈ A, ¬ Gfull.Adj u w' := by
      intro u hu w' hw' hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw'
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hbd : ∀ j : ℕ, j < k → partOf x ≤ partOf (x + (j : ℤ)) ∧ partOf (x + (j : ℤ)) < partOf x + d := by
        intro j hj
        refine ⟨hpart_mono x (x + j) (by omega), ?_⟩
        by_contra hge
        push Not at hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf (x + j)) := hPZ_mono _ _ hge
        have h2 := (hpart_int (x + j)).1
        dsimp only [f] at hgt; omega
      have hpa := hbd a ha'; have hpb := hbd b hb'
      -- Now |partOf (x+b) - partOf (x+a)| < d, contradicting Gfull.Adj!
      have hmod_eq : ∀ y : ℤ, ((partOf y) % (N : ℤ)) = ((φ (v y)).val : ℤ) := by
        intro y; dsimp only [partOf]
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := (φ (v y)).isLt; omega)]
      have hdiff_mod : ((((φ (v (x + b))).val + N - (φ (v (x + a))).val) % N : ℕ) : ℤ) =
          (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        have h1 : (((φ (v (x + b))).val + N - (φ (v (x + a))).val : ℕ) : ℤ) =
            ((φ (v (x + b))).val : ℤ) - ((φ (v (x + a))).val : ℤ) + (N : ℤ) := by
          have := (φ (v (x + a))).isLt; omega
        rw [Int.natCast_emod, h1, Int.add_emod_right, ← hmod_eq (x + b), ← hmod_eq (x + a),
          ← Int.sub_emod]
      have ⟨hlo, hhi⟩ := hadj
      have hlo_z : (d : ℤ) ≤ (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hlo
      have hhi_z : (partOf (x + b) - partOf (x + a)) % (N : ℤ) < (2 * d : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hhi
      by_cases hab_le : partOf (x + a) ≤ partOf (x + b)
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        omega
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) + N := by
          have := Int.add_emod_right (partOf (x + b) - partOf (x + a)) (N : ℤ)
          rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    have h50 := hGfull_H (A : Set V) (by rw [Set.ncard_coe_finset, hAcard]; omega)
    have h0 : 2 * (Gfull.induce (A : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w' hw'; exact hAindep u hu w' hw'
    omega
  -- Step 3: Exact equivalence Gfull.Adj (v x) (v y) ↔ f x ≤ y for all x ≤ y ≤ x + k
  have hadj_iff : ∀ x y : ℤ, x ≤ y → y ≤ x + k → (Gfull.Adj (v x) (v y) ↔ f x ≤ y) := by
    intro x y hxy hyx
    have hrx_le : partOf x ≤ partOf y := hpart_mono x y hxy
    have hfy_le : partOf y < partOf x + 2 * d := by
      by_contra hge
      push Not at hge
      have h1 : PZ ((partOf x + 1) + N) ≤ PZ (partOf y + d) := hPZ_mono _ _ (by omega)
      rw [hPZ_per] at h1
      have h2 := (hpart_int x).2
      have h3 := hf_le y
      dsimp only [f] at h3
      omega
    have hf_iff : f x ≤ y ↔ partOf x + d ≤ partOf y := by
      constructor
      · intro hfy
        by_contra hlt
        have h1 : PZ (partOf y + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
        have h2 := (hpart_int y).2
        dsimp only [f] at hfy; omega
      · intro hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf y) := hPZ_mono _ _ hge
        have h2 := (hpart_int y).1
        dsimp only [f]; omega
    rw [hf_iff]
    have hmod_eq : ∀ z : ℤ, ((partOf z) % (N : ℤ)) = ((φ (v z)).val : ℤ) := by
      intro z; dsimp only [partOf]
      rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := (φ (v z)).isLt; omega)]
    have hdiff_mod : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) = partOf y - partOf x := by
      have h1 : (((φ (v y)).val + N - (φ (v x)).val : ℕ) : ℤ) =
          ((φ (v y)).val : ℤ) - ((φ (v x)).val : ℤ) + (N : ℤ) := by
        have := (φ (v x)).isLt; omega
      rw [Int.natCast_emod, h1, Int.add_emod_right, ← hmod_eq y, ← hmod_eq x, ← Int.sub_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [Gfull, adjFull]
    constructor
    · rintro ⟨hlo, _⟩
      have hlo_z : (d : ℤ) ≤ partOf y - partOf x := by rw [← hdiff_mod]; exact_mod_cast hlo
      omega
    · intro hge
      constructor
      · have : (d : ℤ) ≤ ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) := by omega
        exact_mod_cast this
      · have : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) < (2 * d : ℤ) := by omega
        exact_mod_cast this
  -- Step 4: Exact edge count bound 2 * ∑_{x ∈ Fin n} (x + k - f x) + n <= 2 * e(Gfull)
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hg_pos : ∀ x : ℤ, 1 ≤ g x := fun x => by dsimp only [g]; have := hf_le x; omega
  have hE_bound : 2 * (∑ i : Fin n, g (i.val : ℤ)) + (n : ℤ) ≤ 2 * (Gfull.edgeSet.ncard : ℤ) := by
    have h2e : 2 * Gfull.edgeSet.ncard = ∑ i : Fin n, #(Finset.univ.filter (Gfull.Adj (e i))) := by
      have hcard : Gfull.edgeSet.ncard = #Gfull.edgeFinset := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      rw [← Equiv.sum_comp e (fun u => Gfull.degree u)]
      apply Finset.sum_congr rfl; intro i _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]; congr 1; ext u; simp
    -- For each i : Fin n, partition neighbors of v(i) into Fwd, Bwd, Ant (all pairwise disjoint!)
    let Fwd : Fin n → Finset V := fun i =>
      ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))).image
        (fun t => v (i.val + (t + 1 : ℕ)))
    let Bwd : Fin n → Finset V := fun i =>
      ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))).image
        (fun t => v (i.val - (t + 1 : ℕ)))
    have hper_deg : ∀ i : Fin n,
        #(Fwd i) + #(Bwd i) + 1 ≤ #(Finset.univ.filter (Gfull.Adj (e i))) := by
      intro i
      have hvi : v i.val = e i := by
        dsimp only [v]; congr 1; apply Fin.ext; dsimp only
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
      have hFsub : Fwd i ⊆ Finset.univ.filter (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvi]; exact (Finset.mem_filter.mp ht).2⟩
      have hBsub : Bwd i ⊆ Finset.univ.filter (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvi]; exact (Finset.mem_filter.mp ht).2⟩
      have hAnt_mem : v (i.val + k) ∈ Finset.univ.filter (Gfull.Adj (e i)) := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hvi, hadj_iff i.val (i.val + k) (by omega) (le_refl _)]
        have := hf_le i.val; omega
      have hdisj_FB : Disjoint (Fwd i) (Bwd i) := by
        rw [Finset.disjoint_left]; intro u huF huB
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huF
        obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp huB
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notF : v (i.val + k) ∉ Fwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notB : v (i.val + k) ∉ Bwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hcard_union : #(insert (v (i.val + k)) (Fwd i ∪ Bwd i)) = #(Fwd i) + #(Bwd i) + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hAnt_notF, hAnt_notB]),
          Finset.card_union_of_disjoint hdisj_FB]
      rw [← hcard_union]
      exact Finset.card_le_card (Finset.insert_subset hAnt_mem (Finset.union_subset hFsub hBsub))
    have hFwd_card : ∀ i : Fin n, (#(Fwd i) : ℤ) = g i.val := by
      intro i
      have hinj : Set.InjOn (fun t : ℕ => v (i.val + (t + 1 : ℕ)))
          ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      rw [Finset.card_image_of_injOn hinj]
      have hbij : #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) =
          (g i.val).toNat := by
        have hf_gt_i := hf_gt i.val
        have hf_le_i := hf_le i.val
        refine (Finset.card_bij (fun t _ => ((i.val + (t + 1 : ℕ)) - f i.val).toNat) ?_ ?_ ?_).trans
          (Finset.card_range (g i.val).toNat)
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htr := Finset.mem_range.mp ht'.1
          have hge := (hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by omega)).mp ht'.2
          exact Finset.mem_range.mpr (by dsimp only [g]; omega)
        · intro a ha b hb heq
          have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
          have har := Finset.mem_range.mp ha'.1; have hbr := Finset.mem_range.mp hb'.1
          have hga := (hadj_iff i.val (i.val + (a + 1 : ℕ)) (by omega) (by omega)).mp ha'.2
          have hgb := (hadj_iff i.val (i.val + (b + 1 : ℕ)) (by omega) (by omega)).mp hb'.2
          omega
        · intro m hm
          have hmr := Finset.mem_range.mp hm
          set t := (f i.val + m - i.val - 1).toNat
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [g] at hmr; omega), ?_⟩, ?_⟩
          · rw [hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by dsimp only [g] at hmr; omega)]
            dsimp only [t]; omega
          · dsimp only [t]; omega
      rw [hbij]; have := hg_pos i.val; omega
    have hBwd_sum : ∑ i : Fin n, #(Bwd i) = ∑ i : Fin n, #(Fwd i) := by
      have hcardB : ∀ i : Fin n, #(Bwd i) =
          #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))) := by
        intro i
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      have hcardF : ∀ i : Fin n, #(Fwd i) =
          #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro i
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      simp_rw [hcardB, hcardF, Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      apply Finset.sum_congr rfl; intro t _
      let shift : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.val + n - (t + 1) % n) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun i => ⟨(i.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
            have h1 : ((i.val + n - (t + 1) % n) % n + (t + 1)) % n =
                ((i.val + n - (t + 1) % n) + (t + 1) % n) % n := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (i.val + n - (t + 1) % n), Nat.mod_mod]
            rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi])
          right_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
            have hmod : (i.val + (t + 1)) % n = (i.val + (t + 1) % n) % n := by
              rw [Nat.add_mod, Nat.add_mod i.val ((t + 1) % n), Nat.mod_mod]
            rw [hmod]
            by_cases hlt : i.val + (t + 1) % n < n
            · rw [Nat.mod_eq_of_lt hlt, show i.val + (t + 1) % n + n - (t + 1) % n = i.val + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hsub : (i.val + (t + 1) % n) % n = i.val + (t + 1) % n - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub, show i.val + (t + 1) % n - n + n - (t + 1) % n = i.val by omega,
                Nat.mod_eq_of_lt hi]) }
      refine Fintype.sum_equiv shift _ _ (fun i => ?_)
      have h1 : v ((shift i).val : ℤ) = v (i.val - (t + 1 : ℕ)) := by
        rw [hv_inj_mod]
        have hi := i.isLt
        have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
        have hlt_s : (shift i).val < n := (shift i).isLt
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        change (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) = _
        have hcast : (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) =
            ((i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ)) % (n : ℤ) := by
          rw [Int.natCast_emod]; congr 1; omega
        rw [hcast, show (i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ) =
            (n : ℤ) + ((i.val : ℤ) - (((t + 1) % n : ℕ) : ℤ)) by ring,
          Int.add_emod_left, Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have h2 : v ((shift i).val + (t + 1 : ℕ)) = v i.val := by
        rw [hv_inj_mod]
        have h1' := (hv_inj_mod _ _).mp h1
        rw [Int.add_emod, h1', ← Int.add_emod, sub_add_cancel]
      simp only [h1, h2, Gfull.adj_comm]
    have hsum_le : ∑ i : Fin n, (#(Fwd i) + #(Bwd i) + 1) ≤ 2 * Gfull.edgeSet.ncard := by
      rw [h2e]; exact Finset.sum_le_sum (fun i _ => hper_deg i)
    simp_rw [Finset.sum_add_distrib] at hsum_le
    rw [hBwd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
    have hsum_z : (∑ i : Fin n, (#(Fwd i) : ℤ)) = ∑ i : Fin n, g i.val :=
      Finset.sum_congr rfl (fun i _ => hFwd_card i)
    have hcast : ((∑ i : Fin n, #(Fwd i) + ∑ i : Fin n, #(Fwd i) + n : ℕ) : ℤ) ≤
        ((2 * Gfull.edgeSet.ncard : ℕ) : ℤ) := Nat.cast_le.mpr hsum_le
    push_cast at hcast
    rw [hsum_z] at hcast
    linarith
  -- Step 5-6: Verify k-arc edge formula and invoke standalone corner-orbit contradiction!
  apply andrasfai_corner_orbit_contra hn2 hk1 (by omega) h5e f hf_per hf_gt hf_le hE_bound
  intro t h_t hht_gt hht_min hht_spec
  let A := (Finset.range k).image (fun j : ℕ => v (t + (j : ℤ)))
  have hinjA : Set.InjOn (fun j : ℕ => v (t + (j : ℤ))) (Finset.range k) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
    omega
  have hAcard : #A = k := by rw [Finset.card_image_of_injOn hinjA, Finset.card_range]
  have h50 := hGfull_H (A : Set V) (by rw [Set.ncard_coe_finset, hAcard]; omega)
  have h2A := two_mul_induce_edgeSet_ncard Gfull A
  have hdouble : ∑ u ∈ A, #(A.filter (Gfull.Adj u)) =
      2 * ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    rw [Finset.sum_image (fun a ha b hb h => hinjA ha hb h)]
    have hper : ∀ a ∈ Finset.range k, #(A.filter (Gfull.Adj (v (t + a)))) =
        #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) +
        #((Finset.range k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      intro a _
      have hbij : #(A.filter (Gfull.Adj (v (t + (a : ℤ))))) =
          #((Finset.range k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) := by
        symm
        refine Finset.card_bij (fun (b : ℕ) _ => v (t + (b : ℤ))) ?_ ?_ ?_
        · intro b hb; have hb' := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb'.1, hb'.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          exact hinjA (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 heq
        · intro u hu; have hu' := Finset.mem_filter.mp hu
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu'.1
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, hu'.2⟩, rfl⟩
      rw [hbij]
      have hsplit : (Finset.range k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) =
          (Finset.range k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) ∪
          (Finset.range k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ)))) := by
        ext b; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hb, hadj⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact Or.inl ⟨hb, hlt, hadj⟩
          · exact (Gfull.loopless.irrefl _ hadj).elim
          · exact Or.inr ⟨hb, hgt, hadj.symm⟩
        · intro h; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h
          rcases h with ⟨hb, _, hadj⟩ | ⟨hb, _, hadj⟩
          · exact ⟨hb, hadj⟩
          · exact ⟨hb, hadj.symm⟩
      have hdisj : Disjoint ((Finset.range k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))))
          ((Finset.range k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ))))) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
    have hsym : ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) =
        ∑ b ∈ Finset.range k, #((Finset.range k).filter (fun a => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hsym]; ring
  have heA : (Gfull.induce (A : Set V)).edgeSet.ncard =
      ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    omega
  have hht_le : h_t ≤ t + k := by
    by_contra hgt; push Not at hgt
    have := hht_min (t + k) (by omega) hgt
    have := hf_gt (t + k); omega
  set L := (h_t - t).toNat
  have hL_le : L ≤ k := by omega
  have hL_eq : (L : ℤ) = h_t - t := by omega
  have htail0 : ∑ a ∈ Finset.range k \ Finset.range L,
      #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have ha_ge : L ≤ a := by have := (Finset.mem_sdiff.mp ha).2; simp only [Finset.mem_range] at this; omega
    have ha_lt : a < k := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro b hb ⟨hab, hadj⟩
    have hb_lt := Finset.mem_range.mp hb
    have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hadj
    have hfa : t + k ≤ f (t + a) := hht_spec.trans (hf_mono h_t (t + a) (by omega))
    omega
  have houter : ∑ a ∈ Finset.range k,
      #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) =
      ∑ a ∈ Finset.range L,
        #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    have h1 := (Finset.sum_union Finset.disjoint_sdiff (s₁ := Finset.range L) (s₂ := Finset.range k \ Finset.range L)
      (f := fun a => #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))))).symm
    rw [Finset.union_sdiff_of_subset (Finset.range_mono hL_le)] at h1
    rw [← h1, htail0, add_zero]
  have heA_eq : ((Gfull.induce (A : Set V)).edgeSet.ncard : ℤ) =
      ∑ j ∈ Finset.range L, (t + k - f (t + (j : ℤ))) := by
    rw [heA, houter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro a ha
    have ha_lt : a < L := Finset.mem_range.mp ha
    have hfa_lt : f (t + a) < t + k := hht_min (t + a) (by omega) (by omega)
    have hfa_gt : t + a < f (t + a) := hf_gt (t + a)
    have hcnt : #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) =
        (t + k - f (t + (a : ℤ))).toNat := by
      refine (Finset.card_bij (fun (b : ℕ) _ => ((t + (b : ℤ)) - f (t + (a : ℤ))).toNat) ?_ ?_ ?_).trans
        (Finset.card_range (t + k - f (t + (a : ℤ))).toNat)
      · intro b hb; have hb' := Finset.mem_filter.mp hb
        have hbr := Finset.mem_range.mp hb'.1
        have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hb'.2.2
        exact Finset.mem_range.mpr (by omega)
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := Finset.mem_filter.mp hb₁; have h2 := Finset.mem_filter.mp hb₂
        have h1r := Finset.mem_range.mp h1.1; have h2r := Finset.mem_range.mp h2.1
        have hg1 := (hadj_iff (t + a) (t + b₁) (by omega) (by omega)).mp h1.2.2
        have hg2 := (hadj_iff (t + a) (t + b₂) (by omega) (by omega)).mp h2.2.2
        omega
      · intro m hm; have hmr := Finset.mem_range.mp hm
        set b := (f (t + a) + m - t).toNat
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
        rw [hadj_iff (t + a) (t + b) (by omega) (by omega)]; dsimp only [b]; omega
    rw [hcnt]; omega
  rw [← heA_eq]
  exact_mod_cast h50


/-- Maximal-between-color-classes triangle-free extension preserving a 3-coloring. -/
lemma exists_maximal_threeColorable_triangleFree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ u v : V, H.Adj u v → col u ≠ col v) ∧
      (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) := by
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ u v : V, G.Adj u v → col u ≠ col v) →
      Fintype.card (Sym2 V) - #G.edgeFinset ≤ m →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        (∀ u v : V, H.Adj u v → col u ≠ col v) ∧
        (∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w) from
    h (Fintype.card (Sym2 V) - #G.edgeFinset) G hTF hcol (le_refl _)
  intro m
  induction m with
  | zero =>
    intro G hTF hcol hm
    refine ⟨G, le_refl _, hTF, hcol, ?_⟩
    intro u v hne hna
    exfalso
    have hcard : #G.edgeFinset ≤ Fintype.card (Sym2 V) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have heq : G.edgeFinset = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    exact hna (SimpleGraph.mem_edgeFinset.mp (heq ▸ Finset.mem_univ s(u, v)))
  | succ m ih =>
    intro G hTF hcol hm
    by_cases hmax : ∀ u v : V, col u ≠ col v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
    · exact ⟨G, le_refl _, hTF, hcol, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, hcol_uv, hna, hno_cn⟩ := hmax
      have huv : u ≠ v := fun h => hcol_uv (congrArg col h)
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hGG' : G ≤ G' := le_sup_left
      have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      have hG'_col : ∀ a b : V, G'.Adj a b → col a ≠ col b := by
        intro a b hab
        rcases (hG'_adj a b).mp hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol a b h
        · exact hcol_uv
        · exact hcol_uv.symm
      have hG'_TF : G'.CliqueFree 3 := by
        intro s hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
        have h1 : G'.Adj a b := hs.1 (by simp) (by simp) hab
        have h2 : G'.Adj b c := hs.1 (by simp) (by simp) hbc
        have h3 : G'.Adj a c := hs.1 (by simp) (by simp) hac
        rw [hG'_adj] at h1 h2 h3
        by_cases g1 : G.Adj a b
        · by_cases g2 : G.Adj b c
          · by_cases g3 : G.Adj a c
            · exact not_adj_of_cliqueFree_three hTF g1 g2 g3
            · rcases h3 with h3 | ⟨ha, hc⟩ | ⟨ha, hc⟩
              · exact g3 h3
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g1 g2.symm
              · rw [ha] at g1; rw [hc] at g2; exact hno_cn b g2.symm g1
          · rcases h2 with h2 | ⟨hb, hc⟩ | ⟨hb, hc⟩
            · exact g2 h2
            · rcases h3 with g3 | ⟨ha, _⟩ | ⟨_, hcu⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g1.symm g3.symm
              · exact hab (ha.trans hb.symm)
              · exact huv (hcu.symm.trans hc)
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨ha, _⟩
              · rw [hb] at g1; rw [hc] at g3; exact hno_cn a g3.symm g1.symm
              · exact huv (hc.symm.trans hcv)
              · exact hab (ha.trans hb.symm)
        · rcases h1 with h1 | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact g1 h1
          · rcases h2 with g2 | ⟨hbu, _⟩ | ⟨_, hcu⟩
            · rcases h3 with g3 | ⟨_, hcv⟩ | ⟨hau, _⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g3 g2
              · exact hbc (hb.trans hcv.symm)
              · exact huv (ha.symm.trans hau)
            · exact huv (hb.symm.trans hbu).symm
            · exact hac (ha.trans hcu.symm)
          · rcases h2 with g2 | ⟨_, hcv⟩ | ⟨hbv, _⟩
            · rcases h3 with g3 | ⟨hau, _⟩ | ⟨_, hcu⟩
              · rw [ha] at g3; rw [hb] at g2; exact hno_cn c g2 g3
              · exact huv (hau.symm.trans ha)
              · exact hbc (hb.trans hcu.symm)
            · exact hac (ha.trans hcv.symm)
            · exact huv (hb.symm.trans hbv)
      have hstrict : #G.edgeFinset < #G'.edgeFinset := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hGG' (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, v) ∈ G'.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ((hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rw [← heq] at hmem; exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
      have hcard_G' : #G'.edgeFinset ≤ Fintype.card (Sym2 V) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      have hstep_m : Fintype.card (Sym2 V) - #G'.edgeFinset ≤ m := by omega
      obtain ⟨H, hG'H, hHTF, hHcol, hHmax⟩ := ih G' hG'_TF hG'_col (by convert hstep_m)
      exact ⟨H, hGG'.trans hG'H, hHTF, hHcol, hHmax⟩

/-- Helper: third color in Fin 3. -/
lemma fin3_third {a b c x : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (hx1 : x ≠ a) (hx2 : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

/-- Pure combinatorial helper: strictly increasing functions `f : Fin a -> ℕ` bounded by `b`
    with `b = a` and `f 0 >= 1` force `f i = i + 1` (and bounded by `a - 1` force `f i = i`). -/
lemma strictMono_fin_tight {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j) :
    ∀ i : Fin a, i.val ≤ f i := by
  intro i
  induction hval : i.val generalizing i with
  | zero => omega
  | succ m ih =>
    have hprev := ih ⟨m, by omega⟩ rfl
    have hlt := hmono ⟨m, by omega⟩ i (Fin.lt_def.mpr (by dsimp only; omega))
    omega

lemma strictMono_fin_eq_id {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (hhi : ∀ i : Fin a, f i < a) :
    ∀ i : Fin a, f i = i.val := by
  have hlo : ∀ i : Fin a, i.val ≤ f i := strictMono_fin_tight f hmono
  have hup : ∀ m : ℕ, ∀ i : Fin a, a - 1 - i.val = m → f i ≤ i.val := by
    intro m; induction m with
    | zero => intro i hm; have := hhi i; omega
    | succ m ih =>
      intro i hm
      have hnext := ih ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
      have hlt := hmono i ⟨i.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      dsimp only at hnext; omega
  intro i; have := hlo i; have := hup (a - 1 - i.val) i rfl; omega

lemma strictMono_fin_eq_succ {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (h0 : ∀ i : Fin a, 1 ≤ f i) (hhi : ∀ i : Fin a, f i ≤ a) :
    ∀ i : Fin a, f i = i.val + 1 := by
  have h := strictMono_fin_eq_id (fun i => f i - 1)
    (fun i j hij => by have := hmono i j hij; have := h0 i; omega)
    (fun i => by have := hhi i; have := h0 i; omega)
  intro i; have := h i; have := h0 i; omega

/-- Helper: given quotient dimensions `1 <= a <= b <= c` and strictly increasing threshold maps
    `(f, g, h)` encoding a triangle-free maximal-between-parts 3-partite quotient, construct
    an explicit homomorphism into `And(d)` for some `d >= 1`! -/
lemma cjk_quotient_ordered {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hf_le : ∀ i, f i ≤ b) (hg_le : ∀ j, g j ≤ c) (hh_le : ∀ k, h k ≤ a)
    (hf_sm : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hg_sm : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hh_sm : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF : ∀ (i : Fin a) (j : Fin b) (k : Fin c), ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hmaxXY : ∀ (i : Fin a) (j : Fin b), j.val < f i → ∃ k : Fin c, g j ≤ k.val ∧ h k ≤ i.val)
    (hmaxYZ : ∀ (j : Fin b) (k : Fin c), k.val < g j → ∃ i : Fin a, f i ≤ j.val ∧ h k ≤ i.val)
    (hmaxZX : ∀ (k : Fin c) (i : Fin a), i.val < h k → ∃ j : Fin b, f i ≤ j.val ∧ g j ≤ k.val) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  have hc_le : c ≤ a + 1 := by
    have h1 := strictMono_fin_tight h hh_sm ⟨c - 1, by omega⟩
    have h2 := hh_le ⟨c - 1, by omega⟩
    dsimp only at h1; omega
  -- Case split into the 3 exact shapes: (d-1, d, d), (d, d, d), (d-1, d-1, d)
  by_cases hac : a = c
  · -- Shape (d, d, d) with d = c >= 1
    have hbd : b = c := by omega
    -- At least one of f 0, g 0, h 0 is >= 1 by triangle-freeness at (0, 0, 0)
    have hge1 : 1 ≤ f ⟨0, by omega⟩ ∨ 1 ≤ g ⟨0, by omega⟩ ∨ 1 ≤ h ⟨0, by omega⟩ := by
      have h0 := hTF ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only at h0; omega
    -- Helper when h 0 >= 1 in shape (d, d, d)
    have hDDD : ∀ (a' b' c' : ℕ) (h1 : a' = c') (h2 : b' = c') (hc' : 1 ≤ c')
        (f' : Fin a' → ℕ) (g' : Fin b' → ℕ) (h' : Fin c' → ℕ)
        (_ : ∀ i, f' i ≤ b') (_ : ∀ j, g' j ≤ c') (_ : ∀ k, h' k ≤ a')
        (_ : ∀ i₁ i₂, i₁ < i₂ → f' i₁ < f' i₂)
        (_ : ∀ j₁ j₂, j₁ < j₂ → g' j₁ < g' j₂)
        (_ : ∀ k₁ k₂, k₁ < k₂ → h' k₁ < h' k₂)
        (_ : ∀ i j k, ¬ (f' i ≤ j.val ∧ g' j ≤ k.val ∧ h' k ≤ i.val))
        (_ : ∀ j k, k.val < g' j → ∃ i, f' i ≤ j.val ∧ h' k ≤ i.val)
        (_ : ∀ k i, i.val < h' k → ∃ j, f' i ≤ j.val ∧ g' j ≤ k.val)
        (_ : 1 ≤ h' ⟨0, by omega⟩),
        ∃ (φX : Fin a' → Fin (3 * c' - 1)) (φY : Fin b' → Fin (3 * c' - 1))
          (φZ : Fin c' → Fin (3 * c' - 1)),
          (∀ i j, f' i ≤ j.val →
            c' ≤ ((φY j).val + (3 * c' - 1) - (φX i).val) % (3 * c' - 1) ∧
            ((φY j).val + (3 * c' - 1) - (φX i).val) % (3 * c' - 1) < 2 * c') ∧
          (∀ j k, g' j ≤ k.val →
            c' ≤ ((φZ k).val + (3 * c' - 1) - (φY j).val) % (3 * c' - 1) ∧
            ((φZ k).val + (3 * c' - 1) - (φY j).val) % (3 * c' - 1) < 2 * c') ∧
          (∀ k i, h' k ≤ i.val →
            c' ≤ ((φX i).val + (3 * c' - 1) - (φZ k).val) % (3 * c' - 1) ∧
            ((φX i).val + (3 * c' - 1) - (φZ k).val) % (3 * c' - 1) < 2 * c') := by
      intro a' b' c' h1 h2 hc' f' g' h' hf'l hg'l hh'l hf's hg's hh's hTF' hmYZ' hmZX' hh0
      have hh_all1 : ∀ k : Fin c', 1 ≤ h' k := by
        intro k; by_cases hk0 : k.val = 0
        · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact hh0
        · have := hh's ⟨0, by omega⟩ k (Fin.lt_def.mpr (by dsimp only; omega)); omega
      have hh_eq : ∀ k : Fin c', h' k = k.val + 1 :=
        strictMono_fin_eq_succ h' hh's hh_all1 (fun k => by have := hh'l k; omega)
      have hg_lt : ∀ j : Fin b', g' j < c' := by
        intro j; by_contra hge
        obtain ⟨i, _, hi⟩ := hmYZ' j ⟨c' - 1, by omega⟩ (by dsimp only; omega)
        have hlast := hh_eq ⟨c' - 1, by omega⟩; dsimp only at hlast; omega
      have hg_eq : ∀ j : Fin b', g' j = j.val :=
        strictMono_fin_eq_id g' hg's (fun j => by have := hg_lt j; omega)
      have hf_lt : ∀ i : Fin a', f' i < b' := by
        intro i; by_contra hge
        have hlast := hh_eq ⟨c' - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmZX' ⟨c' - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a', f' i = i.val :=
        strictMono_fin_eq_id f' hf's (fun i => by have := hf_lt i; omega)
      refine ⟨fun i => if i.val = 0 then ⟨3 * c' - 2, by omega⟩ else ⟨i.val - 1, by omega⟩,
              fun j => ⟨c' - 1 + j.val, by omega⟩,
              fun k => ⟨2 * c' - 1 + k.val, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        by_cases hi0 : i.val = 0
        · simp only [hi0, ite_true]
          have hmod : (c' - 1 + j.val + (3 * c' - 1) - (3 * c' - 2)) % (3 * c' - 1) = c' + j.val := by
            rw [show c' - 1 + j.val + (3 * c' - 1) - (3 * c' - 2) = c' + j.val by omega,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        · simp only [hi0, ite_false]
          have hmod : (c' - 1 + j.val + (3 * c' - 1) - (i.val - 1)) % (3 * c' - 1) = c' + (j.val - i.val) := by
            rw [show c' - 1 + j.val + (3 * c' - 1) - (i.val - 1) = (c' + (j.val - i.val)) + (3 * c' - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hmod : (2 * c' - 1 + k.val + (3 * c' - 1) - (c' - 1 + j.val)) % (3 * c' - 1) = c' + (k.val - j.val) := by
          rw [show 2 * c' - 1 + k.val + (3 * c' - 1) - (c' - 1 + j.val) = (c' + (k.val - j.val)) + (3 * c' - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hi0 : i.val ≠ 0 := by omega
        simp only [hi0, ite_false]
        have hmod : (i.val - 1 + (3 * c' - 1) - (2 * c' - 1 + k.val)) % (3 * c' - 1) = c' + (i.val - 1 - k.val) := by
          rw [show i.val - 1 + (3 * c' - 1) - (2 * c' - 1 + k.val) = c' + (i.val - 1 - k.val) by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    rcases hge1 with hf0 | hg0 | hh0
    · obtain ⟨φY, φZ, φX, h1, h2, h3⟩ := hDDD b c a (by omega) (by omega) (by omega) g h f
        hg_le hh_le hf_le hg_sm hh_sm hf_sm (fun j k i ⟨a1, a2, a3⟩ => hTF i j k ⟨a3, a1, a2⟩)
        (fun k i hlt => by obtain ⟨j, h1, h2⟩ := hmaxZX k i hlt; exact ⟨j, h2, h1⟩)
        (fun i j hlt => by obtain ⟨k, h1, h2⟩ := hmaxXY i j hlt; exact ⟨k, h1, h2⟩) hf0
      exact ⟨a, by omega, φX, φY, φZ, h3, h1, h2⟩
    · obtain ⟨φZ, φX, φY, h1, h2, h3⟩ := hDDD c a b (by omega) (by omega) (by omega) h f g
        hh_le hf_le hg_le hh_sm hf_sm hg_sm (fun k i j ⟨a1, a2, a3⟩ => hTF i j k ⟨a2, a3, a1⟩)
        (fun i j hlt => by obtain ⟨k, h1, h2⟩ := hmaxXY i j hlt; exact ⟨k, h2, h1⟩)
        (fun j k hlt => by obtain ⟨i, h1, h2⟩ := hmaxYZ j k hlt; exact ⟨i, h2, h1⟩) hg0
      exact ⟨b, by omega, φX, φY, φZ, h2, h3, h1⟩
    · obtain ⟨φX, φY, φZ, h1, h2, h3⟩ := hDDD a b c hac hbd (by omega) f g h
        hf_le hg_le hh_le hf_sm hg_sm hh_sm hTF hmaxYZ hmaxZX hh0
      exact ⟨c, by omega, φX, φY, φZ, h1, h2, h3⟩
  · -- Now a = c - 1 (so c >= 2)
    have ha_eq : a = c - 1 := by omega
    have hc2 : 2 ≤ c := by omega
    have hh_eq : ∀ k : Fin c, h k = k.val :=
      strictMono_fin_eq_id h hh_sm (fun k => by have := hh_le k; omega)
    have hg_lt : ∀ j : Fin b, g j < c := by
      intro j; by_contra hge
      obtain ⟨i, _, hi⟩ := hmaxYZ j ⟨c - 1, by omega⟩ (by dsimp only; omega)
      have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast; omega
    by_cases hbc_eq : b = c
    · -- Shape (d-1, d, d): h k = k, g j = j, f i = i + 1 -> And(c)
      have hg_eq : ∀ j : Fin b, g j = j.val :=
        strictMono_fin_eq_id g hg_sm (fun j => by have := hg_lt j; omega)
      have hf_pos : ∀ i : Fin a, 1 ≤ f i := by
        intro i; by_contra h0
        have hg0 := hg_eq ⟨0, by omega⟩; have hh0 := hh_eq ⟨0, by omega⟩
        dsimp only at hg0 hh0
        exact hTF i ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨by omega, by omega, by omega⟩
      have hf_lt : ∀ i : Fin a, f i ≤ a := by
        intro i; by_contra hgt
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmaxZX ⟨c - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a, f i = i.val + 1 := strictMono_fin_eq_succ f hf_sm hf_pos hf_lt
      refine ⟨c, by omega,
              fun i => ⟨i.val, by omega⟩,
              fun j => ⟨c - 1 + j.val, by omega⟩,
              fun k => ⟨2 * c - 1 + k.val, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        have hmod : (c - 1 + j.val + (3 * c - 1) - i.val) % (3 * c - 1) = c + (j.val - (i.val + 1)) := by
          rw [show c - 1 + j.val + (3 * c - 1) - i.val = (c + (j.val - (i.val + 1))) + (3 * c - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hmod : (2 * c - 1 + k.val + (3 * c - 1) - (c - 1 + j.val)) % (3 * c - 1) = c + (k.val - j.val) := by
          rw [show 2 * c - 1 + k.val + (3 * c - 1) - (c - 1 + j.val) = (c + (k.val - j.val)) + (3 * c - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hmod : (i.val + (3 * c - 1) - (2 * c - 1 + k.val)) % (3 * c - 1) = c + (i.val - k.val) := by
          rw [show i.val + (3 * c - 1) - (2 * c - 1 + k.val) = c + (i.val - k.val) by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    · -- Shape (d-1, d-1, d): h k = k, g j = j + 1, f i = i -> And(c - 1) via folding Z_0 and Z_{c-1}!
      have hb_eq : b = c - 1 := by omega
      have hg_pos : ∀ j : Fin b, 1 ≤ g j := by
        intro j; by_contra h0
        have hg0 : g ⟨0, by omega⟩ = 0 := by
          by_cases hj0 : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [← this]; omega
          · have := hg_sm ⟨0, by omega⟩ j (Fin.lt_def.mpr (by dsimp only; omega)); omega
        have hf_all1 : ∀ i : Fin a, 1 ≤ f i := by
          intro i; by_contra hfi0
          have hh0 := hh_eq ⟨0, by omega⟩; dsimp only at hh0
          exact hTF i ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨by omega, by omega, by omega⟩
        have hf_eq1 : ∀ i : Fin a, f i = i.val + 1 :=
          strictMono_fin_eq_succ f hf_sm hf_all1 (fun i => by have := hf_le i; omega)
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j', hj', _⟩ := hmaxZX ⟨c - 1, by omega⟩ ⟨a - 1, by omega⟩ (by dsimp only; omega)
        have hfa := hf_eq1 ⟨a - 1, by omega⟩; dsimp only at hfa; omega
      have hg_eq : ∀ j : Fin b, g j = j.val + 1 :=
        strictMono_fin_eq_succ g hg_sm hg_pos (fun j => by have := hg_lt j; omega)
      have hf_lt : ∀ i : Fin a, f i < b := by
        intro i; by_contra hge
        have hlast := hh_eq ⟨c - 1, by omega⟩; dsimp only at hlast
        obtain ⟨j, hj, _⟩ := hmaxZX ⟨c - 1, by omega⟩ i (by omega)
        omega
      have hf_eq : ∀ i : Fin a, f i = i.val :=
        strictMono_fin_eq_id f hf_sm (fun i => by have := hf_lt i; omega)
      set d' := c - 1
      have hd'0 : d' ≠ 0 := by omega
      refine ⟨d', by omega,
              fun i => ⟨d' - 1 + i.val, by omega⟩,
              fun j => ⟨2 * d' - 1 + j.val, by omega⟩,
              fun k => if k.val = 0 then ⟨3 * d' - 2, by omega⟩
                       else if k.val = d' then ⟨d' - 1, by omega⟩
                       else ⟨k.val - 1, by omega⟩, ?_, ?_, ?_⟩
      · intro i j hij; rw [hf_eq] at hij
        have hmod : (2 * d' - 1 + j.val + (3 * d' - 1) - (d' - 1 + i.val)) % (3 * d' - 1) = d' + (j.val - i.val) := by
          rw [show 2 * d' - 1 + j.val + (3 * d' - 1) - (d' - 1 + i.val) = (d' + (j.val - i.val)) + (3 * d' - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · intro j k hjk; rw [hg_eq] at hjk
        have hk0 : k.val ≠ 0 := by omega
        by_cases hkd : k.val = d'
        · simp only [hkd, hd'0, ite_false, ite_true]
          have hmod : (d' - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val)) % (3 * d' - 1) = 2 * d' - 1 - j.val := by
            rw [show d' - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val) = 2 * d' - 1 - j.val by omega,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        · simp only [hk0, hkd, ite_false]
          have hmod : (k.val - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val)) % (3 * d' - 1) = d' + (k.val - 1 - j.val) := by
            rw [show k.val - 1 + (3 * d' - 1) - (2 * d' - 1 + j.val) = d' + (k.val - 1 - j.val) by omega,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      · intro k i hki; rw [hh_eq] at hki
        have hkd : k.val ≠ d' := by omega
        by_cases hk0 : k.val = 0
        · simp only [hk0, ite_true]
          have hmod : (d' - 1 + i.val + (3 * d' - 1) - (3 * d' - 2)) % (3 * d' - 1) = d' + i.val := by
            rw [show d' - 1 + i.val + (3 * d' - 1) - (3 * d' - 2) = d' + i.val by omega,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        · simp only [hk0, hkd, ite_false]
          have hmod : (d' - 1 + i.val + (3 * d' - 1) - (k.val - 1)) % (3 * d' - 1) = d' + (i.val - k.val) := by
            rw [show d' - 1 + i.val + (3 * d' - 1) - (k.val - 1) = (d' + (i.val - k.val)) + (3 * d' - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega

/-- Helper: And(d) adjacency condition is symmetric in `(u, v)`. -/
lemma cjk_sym_mod {d : ℕ} (hd : 1 ≤ d) (u v : Fin (3 * d - 1))
    (h : d ≤ (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ∧
      (v.val + (3 * d - 1) - u.val) % (3 * d - 1) < 2 * d) :
    d ≤ (u.val + (3 * d - 1) - v.val) % (3 * d - 1) ∧
    (u.val + (3 * d - 1) - v.val) % (3 * d - 1) < 2 * d := by
  have hu := u.isLt; have hv := v.isLt
  by_cases hle : u.val ≤ v.val
  · have e1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = v.val - u.val := by
      rw [show v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = (3 * d - 1) - (v.val - u.val) := by
      rw [show u.val + (3 * d - 1) - v.val = (3 * d - 1) - (v.val - u.val) by omega,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have e1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = v.val + (3 * d - 1) - u.val :=
      Nat.mod_eq_of_lt (by omega)
    have e2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = u.val - v.val := by
      rw [show u.val + (3 * d - 1) - v.val = (u.val - v.val) + (3 * d - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Helper: dual threshold function for order reversal of a strictly monotone threshold map. -/
lemma cjk_dual_threshold {m n : ℕ} (t : Fin m → ℕ)
    (hts : ∀ x₁ x₂ : Fin m, x₁ < x₂ → t x₁ < t x₂) :
    ∀ (y' : Fin n) (x' : Fin m),
      t ⟨m - 1 - x'.val, by have := x'.isLt; omega⟩ ≤ n - 1 - y'.val ↔
      m - #(Finset.univ.filter (fun u : Fin m => t ⟨m - 1 - u.val, by have := u.isLt; omega⟩ ≤ n - 1 - y'.val)) ≤ x'.val := by
  classical
  intro y' x'
  set S := Finset.univ.filter (fun u : Fin m => t ⟨m - 1 - u.val, by have := u.isLt; omega⟩ ≤ n - 1 - y'.val)
  have hSup : ∀ u₁ u₂ : Fin m, u₁ ∈ S → u₁ ≤ u₂ → u₂ ∈ S := by
    intro u₁ u₂ hu1 hle
    have h1 := (Finset.mem_filter.mp hu1).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h1
    · have hu1l := u₁.isLt; have hu2l := u₂.isLt; have hlt' := Fin.lt_def.mp hlt
      have := hts ⟨m - 1 - u₂.val, by omega⟩ ⟨m - 1 - u₁.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      omega
  have hS_eq : S = Finset.univ.filter (fun u : Fin m => m - #S ≤ u.val) := by
    have hcard_R : #(Finset.univ.filter (fun u : Fin m => m - #S ≤ u.val)) = #S := by
      have hSle : #S ≤ m := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      refine (Finset.card_bij (fun (u : Fin m) _ => u.val - (m - #S)) ?_ ?_ ?_).trans (Finset.card_range #S)
      · intro u hu; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; have := u.isLt; omega)
      · intro u1 hu1 u2 hu2 heq
        have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2; exact Fin.ext (by omega)
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨⟨m - #S + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    by_cases hsub : S ⊆ Finset.univ.filter (fun u : Fin m => m - #S ≤ u.val)
    · exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · exfalso; obtain ⟨u0, hu0S, hu0n⟩ := Finset.not_subset.mp hsub
      have hu0lt : u0.val < m - #S := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0n; omega
      have hge : Finset.univ.filter (fun u : Fin m => u0.val ≤ u.val) ⊆ S :=
        fun u hu => hSup u0 u hu0S (Fin.le_def.mpr (Finset.mem_filter.mp hu).2)
      have hcard_ge : #(Finset.univ.filter (fun u : Fin m => u0.val ≤ u.val)) = m - u0.val := by
        refine (Finset.card_bij (fun (u : Fin m) _ => u.val - u0.val) ?_ ?_ ?_).trans (Finset.card_range (m - u0.val))
        · intro u hu; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; have := u.isLt; omega)
        · intro u1 hu1 u2 hu2 heq
          have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2; exact Fin.ext (by omega)
        · intro r hr; have hr' := Finset.mem_range.mp hr
          exact ⟨⟨u0.val + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      have := Finset.card_le_card hge; omega
  have hmem := Finset.ext_iff.mp hS_eq x'
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

/-- Reversing all three orders handles `b ≤ a ≤ c` via `cjk_quotient_ordered`. -/
lemma cjk_quotient_rev {a b c : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hfl : ∀ i, f i ≤ b) (hgl : ∀ j, g j ≤ c) (hhl : ∀ k, h k ≤ a)
    (hfs : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hgs : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hhs : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF' : ∀ i j k, ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hXY : ∀ i j, j.val < f i → ∃ k, g j ≤ k.val ∧ h k ≤ i.val)
    (hYZ : ∀ j k, k.val < g j → ∃ i, f i ≤ j.val ∧ h k ≤ i.val)
    (hZX : ∀ k i, i.val < h k → ∃ j, f i ≤ j.val ∧ g j ≤ k.val)
    (hba : b ≤ a) (hac : a ≤ c) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  classical
  let f' : Fin b → ℕ := fun j' => a - #(Finset.univ.filter (fun i' : Fin a => f ⟨a - 1 - i'.val, by omega⟩ ≤ b - 1 - j'.val))
  let g' : Fin a → ℕ := fun i' => c - #(Finset.univ.filter (fun k' : Fin c => h ⟨c - 1 - k'.val, by omega⟩ ≤ a - 1 - i'.val))
  let h' : Fin c → ℕ := fun k' => b - #(Finset.univ.filter (fun j' : Fin b => g ⟨b - 1 - j'.val, by omega⟩ ≤ c - 1 - k'.val))
  have hf'_iff : ∀ (j' : Fin b) (i' : Fin a), f ⟨a - 1 - i'.val, by omega⟩ ≤ b - 1 - j'.val ↔ f' j' ≤ i'.val :=
    cjk_dual_threshold f hfs
  have hg'_iff : ∀ (i' : Fin a) (k' : Fin c), h ⟨c - 1 - k'.val, by omega⟩ ≤ a - 1 - i'.val ↔ g' i' ≤ k'.val :=
    cjk_dual_threshold h hhs
  have hh'_iff : ∀ (k' : Fin c) (j' : Fin b), g ⟨b - 1 - j'.val, by omega⟩ ≤ c - 1 - k'.val ↔ h' k' ≤ j'.val :=
    cjk_dual_threshold g hgs
  have hf'_le : ∀ j', f' j' ≤ a := fun _ => Nat.sub_le _ _
  have hg'_le : ∀ i', g' i' ≤ c := fun _ => Nat.sub_le _ _
  have hh'_le : ∀ k', h' k' ≤ b := fun _ => Nat.sub_le _ _
  have hf'_sm : ∀ j1 j2 : Fin b, j1 < j2 → f' j1 < f' j2 := by
    intro j1 j2 hlt
    have hle : f' j1 ≤ f' j2 := by
      apply Nat.sub_le_sub_left; apply Finset.card_le_card; intro i' hi'
      have h1 := (Finset.mem_filter.mp hi').2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    by_contra hnot; have heq : f' j1 = f' j2 := by omega
    have hj1 := j1.isLt; have hj2 := j2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hg_lt' : g ⟨b - 1 - j2.val, by omega⟩ < g ⟨b - 1 - j1.val, by omega⟩ :=
      hgs ⟨b - 1 - j2.val, by omega⟩ ⟨b - 1 - j1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hgj2_lt : g ⟨b - 1 - j2.val, by omega⟩ < c := by have := hgl ⟨b - 1 - j1.val, by omega⟩; omega
    obtain ⟨i, hfi, hhk⟩ := hYZ ⟨b - 1 - j1.val, by omega⟩ ⟨g ⟨b - 1 - j2.val, by omega⟩, hgj2_lt⟩ hg_lt'
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
    have h1 : f' j1 ≤ i'.val := (hf'_iff j1 i').mp (by rw [hi_inv]; exact hfi)
    rw [heq] at h1
    have h2 : f i ≤ b - 1 - j2.val := by have := (hf'_iff j2 i').mpr h1; rwa [hi_inv] at this
    exact hTF' i ⟨b - 1 - j2.val, by omega⟩ ⟨g ⟨b - 1 - j2.val, by omega⟩, hgj2_lt⟩ ⟨h2, le_refl _, hhk⟩
  have hg'_sm : ∀ i1 i2 : Fin a, i1 < i2 → g' i1 < g' i2 := by
    intro i1 i2 hlt
    have hle : g' i1 ≤ g' i2 := by
      apply Nat.sub_le_sub_left; apply Finset.card_le_card; intro k' hk'
      have h1 := (Finset.mem_filter.mp hk').2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    by_contra hnot; have heq : g' i1 = g' i2 := by omega
    have hi1 := i1.isLt; have hi2 := i2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hf_lt' : f ⟨a - 1 - i2.val, by omega⟩ < f ⟨a - 1 - i1.val, by omega⟩ :=
      hfs ⟨a - 1 - i2.val, by omega⟩ ⟨a - 1 - i1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hfi2_lt : f ⟨a - 1 - i2.val, by omega⟩ < b := by have := hfl ⟨a - 1 - i1.val, by omega⟩; omega
    obtain ⟨k, hgk, hhk⟩ := hXY ⟨a - 1 - i1.val, by omega⟩ ⟨f ⟨a - 1 - i2.val, by omega⟩, hfi2_lt⟩ hf_lt'
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
    have h1 : g' i1 ≤ k'.val := (hg'_iff i1 k').mp (by rw [hk_inv]; exact hhk)
    rw [heq] at h1
    have h2 : h k ≤ a - 1 - i2.val := by have := (hg'_iff i2 k').mpr h1; rwa [hk_inv] at this
    exact hTF' ⟨a - 1 - i2.val, by omega⟩ ⟨f ⟨a - 1 - i2.val, by omega⟩, hfi2_lt⟩ k ⟨le_refl _, hgk, h2⟩
  have hh'_sm : ∀ k1 k2 : Fin c, k1 < k2 → h' k1 < h' k2 := by
    intro k1 k2 hlt
    have hle : h' k1 ≤ h' k2 := by
      apply Nat.sub_le_sub_left; apply Finset.card_le_card; intro j' hj'
      have h1 := (Finset.mem_filter.mp hj').2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    by_contra hnot; have heq : h' k1 = h' k2 := by omega
    have hk1 := k1.isLt; have hk2 := k2.isLt; have hlt' := Fin.lt_def.mp hlt
    have hh_lt' : h ⟨c - 1 - k2.val, by omega⟩ < h ⟨c - 1 - k1.val, by omega⟩ :=
      hhs ⟨c - 1 - k2.val, by omega⟩ ⟨c - 1 - k1.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    have hhk2_lt : h ⟨c - 1 - k2.val, by omega⟩ < a := by have := hhl ⟨c - 1 - k1.val, by omega⟩; omega
    obtain ⟨j, hfj, hgj⟩ := hZX ⟨c - 1 - k1.val, by omega⟩ ⟨h ⟨c - 1 - k2.val, by omega⟩, hhk2_lt⟩ hh_lt'
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
    have h1 : h' k1 ≤ j'.val := (hh'_iff k1 j').mp (by rw [hj_inv]; exact hgj)
    rw [heq] at h1
    have h2 : g j ≤ c - 1 - k2.val := by have := (hh'_iff k2 j').mpr h1; rwa [hj_inv] at this
    exact hTF' ⟨h ⟨c - 1 - k2.val, by omega⟩, hhk2_lt⟩ j ⟨c - 1 - k2.val, by omega⟩ ⟨hfj, h2, le_refl _⟩
  obtain ⟨d, hd, φY', φX', φZ', h1, h2, h3⟩ := cjk_quotient_ordered hb hba hac f' g' h'
    hf'_le hg'_le hh'_le hf'_sm hg'_sm hh'_sm
    (fun j' i' k' ⟨a1, a2, a3⟩ => hTF' ⟨a - 1 - i'.val, by omega⟩ ⟨b - 1 - j'.val, by omega⟩
      ⟨c - 1 - k'.val, by omega⟩ ⟨(hf'_iff j' i').mpr a1, (hh'_iff k' j').mpr a3, (hg'_iff i' k').mpr a2⟩)
    (fun j' i' hlt => by
      have hna : b - 1 - j'.val < f ⟨a - 1 - i'.val, by omega⟩ := by
        by_contra hle; have := (hf'_iff j' i').mp (by omega); omega
      obtain ⟨k, hgk, hhk⟩ := hXY ⟨a - 1 - i'.val, by omega⟩ ⟨b - 1 - j'.val, by omega⟩ hna
      let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
      have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
      refine ⟨k', (hg'_iff i' k').mp (by rw [hk_inv]; exact hhk),
        (hh'_iff k' j').mp (by dsimp only [k']; omega)⟩)
    (fun i' k' hlt => by
      have hna : a - 1 - i'.val < h ⟨c - 1 - k'.val, by omega⟩ := by
        by_contra hle; have := (hg'_iff i' k').mp (by omega); omega
      obtain ⟨j, hfj, hgj⟩ := hZX ⟨c - 1 - k'.val, by omega⟩ ⟨a - 1 - i'.val, by omega⟩ hna
      let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
      have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
      refine ⟨j', (hf'_iff j' i').mp (by dsimp only [j']; omega),
        (hh'_iff k' j').mp (by rw [hj_inv]; exact hgj)⟩)
    (fun k' j' hlt => by
      have hna : c - 1 - k'.val < g ⟨b - 1 - j'.val, by omega⟩ := by
        by_contra hle; have := (hh'_iff k' j').mp (by omega); omega
      obtain ⟨i, hfi, hhk⟩ := hYZ ⟨b - 1 - j'.val, by omega⟩ ⟨c - 1 - k'.val, by omega⟩ hna
      let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
      have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
      refine ⟨i', (hf'_iff j' i').mp (by rw [hi_inv]; exact hfi),
        (hg'_iff i' k').mp (by dsimp only [i']; omega)⟩)
  refine ⟨d, hd, fun i => φX' ⟨a - 1 - i.val, by omega⟩, fun j => φY' ⟨b - 1 - j.val, by omega⟩,
    fun k => φZ' ⟨c - 1 - k.val, by omega⟩, ?_, ?_, ?_⟩
  · intro i j hij
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    have hi_inv : (⟨a - 1 - i'.val, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only [i']; omega)
    exact cjk_sym_mod hd _ _ (h1 j' i' ((hf'_iff j' i').mp (by rw [hi_inv]; dsimp only [j']; omega)))
  · intro j k hjk
    let j' : Fin b := ⟨b - 1 - j.val, by omega⟩
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    have hj_inv : (⟨b - 1 - j'.val, by omega⟩ : Fin b) = j := Fin.ext (by dsimp only [j']; omega)
    exact cjk_sym_mod hd _ _ (h3 k' j' ((hh'_iff k' j').mp (by rw [hj_inv]; dsimp only [k']; omega)))
  · intro k i hki
    let k' : Fin c := ⟨c - 1 - k.val, by omega⟩
    let i' : Fin a := ⟨a - 1 - i.val, by omega⟩
    have hk_inv : (⟨c - 1 - k'.val, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only [k']; omega)
    exact cjk_sym_mod hd _ _ (h2 i' k' ((hg'_iff i' k').mp (by rw [hk_inv]; dsimp only [i']; omega)))

/-- Full S_3 dispatch for any quotient dimensions `(a, b, c)`. -/
lemma cjk_quotient_S3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (f : Fin a → ℕ) (g : Fin b → ℕ) (h : Fin c → ℕ)
    (hfl : ∀ i, f i ≤ b) (hgl : ∀ j, g j ≤ c) (hhl : ∀ k, h k ≤ a)
    (hfs : ∀ i₁ i₂, i₁ < i₂ → f i₁ < f i₂)
    (hgs : ∀ j₁ j₂, j₁ < j₂ → g j₁ < g j₂)
    (hhs : ∀ k₁ k₂, k₁ < k₂ → h k₁ < h k₂)
    (hTF' : ∀ i j k, ¬ (f i ≤ j.val ∧ g j ≤ k.val ∧ h k ≤ i.val))
    (hXY : ∀ i j, j.val < f i → ∃ k, g j ≤ k.val ∧ h k ≤ i.val)
    (hYZ : ∀ j k, k.val < g j → ∃ i, f i ≤ j.val ∧ h k ≤ i.val)
    (hZX : ∀ k i, i.val < h k → ∃ j, f i ≤ j.val ∧ g j ≤ k.val) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φX : Fin a → Fin (3 * d - 1)) (φY : Fin b → Fin (3 * d - 1))
      (φZ : Fin c → Fin (3 * d - 1)),
      (∀ i j, f i ≤ j.val →
        d ≤ ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) ∧
        ((φY j).val + (3 * d - 1) - (φX i).val) % (3 * d - 1) < 2 * d) ∧
      (∀ j k, g j ≤ k.val →
        d ≤ ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) ∧
        ((φZ k).val + (3 * d - 1) - (φY j).val) % (3 * d - 1) < 2 * d) ∧
      (∀ k i, h k ≤ i.val →
        d ≤ ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) ∧
        ((φX i).val + (3 * d - 1) - (φZ k).val) % (3 * d - 1) < 2 * d) := by
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ c
    · exact cjk_quotient_ordered ha h1 h2 f g h hfl hgl hhl hfs hgs hhs hTF' hXY hYZ hZX
    · by_cases h3 : a ≤ c
      · obtain ⟨d, hd, φZ, φX, φY, p1, p2, p3⟩ := cjk_quotient_rev hc ha hb h f g hhl hfl hgl hhs hfs hgs
          (fun k i j ⟨x1, x2, x3⟩ => hTF' i j k ⟨x2, x3, x1⟩) hZX
          (fun i j hlt => by obtain ⟨k, q1, q2⟩ := hXY i j hlt; exact ⟨k, q2, q1⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩) h3 (by omega)
        exact ⟨d, hd, φX, φY, φZ, p2, p3, p1⟩
      · obtain ⟨d, hd, φZ, φX, φY, p1, p2, p3⟩ := cjk_quotient_ordered hc (by omega) h1 h f g
          hhl hfl hgl hhs hfs hgs (fun k i j ⟨x1, x2, x3⟩ => hTF' i j k ⟨x2, x3, x1⟩) hZX
          (fun i j hlt => by obtain ⟨k, q1, q2⟩ := hXY i j hlt; exact ⟨k, q2, q1⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
        exact ⟨d, hd, φX, φY, φZ, p2, p3, p1⟩
  · by_cases h2 : a ≤ c
    · exact cjk_quotient_rev ha hb hc f g h hfl hgl hhl hfs hgs hhs hTF' hXY hYZ hZX (by omega) h2
    · by_cases h3 : b ≤ c
      · obtain ⟨d, hd, φY, φZ, φX, p1, p2, p3⟩ := cjk_quotient_ordered hb h3 (by omega) g h f
          hgl hhl hfl hgs hhs hfs (fun j k i ⟨x1, x2, x3⟩ => hTF' i j k ⟨x3, x1, x2⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
          (fun k i hlt => by obtain ⟨j, q1, q2⟩ := hZX k i hlt; exact ⟨j, q2, q1⟩) hXY
        exact ⟨d, hd, φX, φY, φZ, p3, p1, p2⟩
      · obtain ⟨d, hd, φY, φZ, φX, p1, p2, p3⟩ := cjk_quotient_rev hb hc ha g h f hgl hhl hfl hgs hhs hfs
          (fun j k i ⟨x1, x2, x3⟩ => hTF' i j k ⟨x3, x1, x2⟩)
          (fun j k hlt => by obtain ⟨i, q1, q2⟩ := hYZ j k hlt; exact ⟨i, q2, q1⟩)
          (fun k i hlt => by obtain ⟨j, q1, q2⟩ := hZX k i hlt; exact ⟨j, q2, q1⟩) hXY (by omega) (by omega)
        exact ⟨d, hd, φX, φY, φZ, p3, p1, p2⟩

/- Chen-Jin-Koh (1997) helper lemmas above, generalized below to any chain-bipartite 3-partite graph. -/

/- ## Section 2b: Generalized Chen–Jin–Koh (chain-bipartite => Andrásfai homomorphism) -/

/-- Generalized Chen–Jin–Koh classification: any maximal 3-partite triangle-free graph `H` on
    nonempty color classes with no induced `2K_2` between any two distinct color classes admits
    a homomorphism to an Andrásfai graph `And(d)` (`d ≥ 1`), with NO minimum-degree hypothesis. -/
theorem hom_andrasfai_of_no_bipartite_2K2 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHTF : H.CliqueFree 3) (col : V → Fin 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHmax : ∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w)
    (hP_ne_set : ∀ c : Fin 3, ∃ v : V, col v = c)
    (hno2K2_raw : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
      ∀ x1 x2 y1 y2 : V, col x1 = c1 → col x2 = c1 → col y1 = c2 → col y2 = c2 →
      H.Adj x1 y1 → H.Adj x2 y2 → ¬ H.Adj x1 y2 → ¬ H.Adj x2 y1 → False) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, H.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d := by
  classical
  let P : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  have hP_ne : ∀ c : Fin 3, (P c).Nonempty := by
    intro c; obtain ⟨v, hv⟩ := hP_ne_set c
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hno2K2 : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1, ∀ y1 ∈ P c2, ∀ y2 ∈ P c2,
      H.Adj x1 y1 → H.Adj x2 y2 → ¬ H.Adj x1 y2 → ¬ H.Adj x2 y1 → False := by
    intro c1 c2 hc12 x1 hx1 x2 hx2 y1 hy1 y2 hy2
    exact hno2K2_raw c1 c2 hc12 x1 x2 y1 y2 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  -- Step 2: Total inclusion ordering + opposite monotonicity of neighborhoods on each color class
  have hnbhd_total : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) ⊆ (P c2).filter (H.Adj x2) ∨
      (P c2).filter (H.Adj x2) ⊆ (P c2).filter (H.Adj x1) := by
    intro c1 c2 hc12 x1 hx1 x2 hx2
    by_contra hnot; push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨y1, hy1, hy1n⟩ := Finset.not_subset.mp h1
    obtain ⟨y2, hy2, hy2n⟩ := Finset.not_subset.mp h2
    have hy1' := Finset.mem_filter.mp hy1; have hy2' := Finset.mem_filter.mp hy2
    exact hno2K2 c1 c2 hc12 x1 hx1 x2 hx2 y1 hy1'.1 y2 hy2'.1 hy1'.2 hy2'.2
      (fun h => hy2n (Finset.mem_filter.mpr ⟨hy2'.1, h⟩))
      (fun h => hy1n (Finset.mem_filter.mpr ⟨hy1'.1, h⟩))
  have hnbhd_eq_iff : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) = (P c2).filter (H.Adj x2) →
      (P c3').filter (H.Adj x1) = (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 heq
    have hsub : ∀ u ∈ P c1, ∀ v ∈ P c1, (P c2).filter (H.Adj u) = (P c2).filter (H.Adj v) →
        (P c3').filter (H.Adj u) ⊆ (P c3').filter (H.Adj v) := by
      intro u hu v hv huv z hz
      have hz' := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr; refine ⟨hz'.1, ?_⟩
      by_contra hna
      have hcv : col v = c1 := (Finset.mem_filter.mp hv).2
      have hcz : col z = c3' := (Finset.mem_filter.mp hz'.1).2
      obtain ⟨y, hyv, hyz⟩ := hHmax v z (by rw [hcv, hcz]; exact h13) hna
      have hcy : col y = c2 :=
        fin3_third h13 h12 h23.symm (by rw [← hcv]; exact (hHcol v y hyv).symm)
          (by rw [← hcz]; exact (hHcol z y hyz).symm)
      have hy_in : y ∈ (P c2).filter (H.Adj v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩, hyv⟩
      rw [← huv] at hy_in
      exact not_adj_of_cliqueFree_three hHTF (Finset.mem_filter.mp hy_in).2 hyz.symm hz'.2
    exact Finset.Subset.antisymm (hsub x1 hx1 x2 hx2 heq) (hsub x2 hx2 x1 hx1 heq.symm)
  have hnbhd_opp : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x2) ⊂ (P c2).filter (H.Adj x1) →
      (P c3').filter (H.Adj x1) ⊂ (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 hssub
    have hsub3 : (P c3').filter (H.Adj x1) ⊆ (P c3').filter (H.Adj x2) := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr; refine ⟨hz'.1, ?_⟩
      by_contra hna
      obtain ⟨y, hy1, hy2⟩ := Finset.exists_of_ssubset hssub
      have hy1' := Finset.mem_filter.mp hy1
      have hna_y : ¬ H.Adj x2 y := fun h => hy2 (Finset.mem_filter.mpr ⟨hy1'.1, h⟩)
      have hcx2 : col x2 = c1 := (Finset.mem_filter.mp hx2).2
      have hcy : col y = c2 := (Finset.mem_filter.mp hy1'.1).2
      obtain ⟨z', hz'x2, hz'y⟩ := hHmax x2 y (by rw [hcx2, hcy]; exact h12) hna_y
      have hcz' : col z' = c3' :=
        fin3_third h12 h13 h23 (by rw [← hcx2]; exact (hHcol x2 z' hz'x2).symm)
          (by rw [← hcy]; exact (hHcol y z' hz'y).symm)
      have hna_z' : ¬ H.Adj x1 z' := fun h => not_adj_of_cliqueFree_three hHTF hy1'.2 hz'y h
      exact hno2K2 c1 c3' h13 x1 hx1 x2 hx2 z hz'.1 z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz'⟩)
        hz'.2 hz'x2 hna_z' hna
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub3, fun heq => ?_⟩
    exact (Finset.ssubset_iff_subset_ne.mp hssub).2 (hnbhd_eq_iff c1 c3' c2 h13 h12 h23.symm x1 hx1 x2 hx2 heq).symm
  -- Step 3: Build decreasing-degree representatives for each color class c -> next color (c + 1)
  let degNext : Fin 3 → V → ℕ := fun c x => #((P (c + 1)).filter (H.Adj x))
  let degSet : Fin 3 → Finset ℕ := fun c => (P c).image (degNext c)
  let sz : Fin 3 → ℕ := fun c => #(degSet c)
  have hsz_pos : ∀ c : Fin 3, 1 ≤ sz c := fun c =>
    Finset.card_pos.mpr ((hP_ne c).image _)
  -- Decreasing enumeration of degSet c via orderIsoOfFin
  let degVal : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    (Finset.orderIsoOfFin (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).val
  have hdegVal_mem : ∀ (c : Fin 3) (i : Fin (sz c)), degVal c i ∈ degSet c := fun c i =>
    (Finset.orderIsoOfFin (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).property
  have hdegVal_strict : ∀ (c : Fin 3) (i j : Fin (sz c)), i < j → degVal c j < degVal c i := by
    intro c i j hij
    have hi := i.isLt; have hj := j.isLt; have hlt' := Fin.lt_def.mp hij
    have hlt : (⟨sz c - 1 - j.val, by omega⟩ : Fin (sz c)) < ⟨sz c - 1 - i.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp only; omega)
    exact (Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).strictMono hlt
  have hex_rep : ∀ (c : Fin 3) (i : Fin (sz c)), ∃ x ∈ P c, degNext c x = degVal c i :=
    fun c i => Finset.mem_image.mp (hdegVal_mem c i)
  let rep : (c : Fin 3) → Fin (sz c) → V := fun c i => (hex_rep c i).choose
  have hrep_mem : ∀ (c : Fin 3) (i : Fin (sz c)), rep c i ∈ P c := fun c i => (hex_rep c i).choose_spec.1
  have hrep_deg : ∀ (c : Fin 3) (i : Fin (sz c)), degNext c (rep c i) = degVal c i :=
    fun c i => (hex_rep c i).choose_spec.2
  -- Every x ∈ P c is a full twin of rep c (idx c x)
  have hex_idx : ∀ (c : Fin 3) (x : V), x ∈ P c → ∃ i : Fin (sz c), degNext c x = degVal c i := by
    intro c x hx
    have hmem : degNext c x ∈ degSet c := Finset.mem_image_of_mem _ hx
    let j : Fin (sz c) := (Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).symm ⟨degNext c x, hmem⟩
    have hj := j.isLt
    refine ⟨⟨sz c - 1 - j.val, by omega⟩, ?_⟩
    dsimp only [degVal]
    have hsub : (⟨sz c - 1 - (sz c - 1 - j.val), by omega⟩ : Fin (sz c)) = j := Fin.ext (by dsimp only; omega)
    rw [hsub]
    exact (congrArg Subtype.val ((Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).apply_symm_apply ⟨degNext c x, hmem⟩)).symm
  let idx : (c : Fin 3) → (x : V) → x ∈ P c → Fin (sz c) := fun c x hx => (hex_idx c x hx).choose
  have hidx_deg : ∀ (c : Fin 3) (x : V) (hx : x ∈ P c), degNext c x = degNext c (rep c (idx c x hx)) := by
    intro c x hx; rw [hrep_deg]; exact (hex_idx c x hx).choose_spec
  have hsame_deg_twin : ∀ (c : Fin 3) (x1 x2 : V), x1 ∈ P c → x2 ∈ P c →
      degNext c x1 = degNext c x2 → ∀ w : V, H.Adj x1 w ↔ H.Adj x2 w := by
    intro c x1 x2 hx1 hx2 hdeq w
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hne2 : c ≠ c + 2 := by fin_cases c <;> decide
    have hne12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hN1 : (P (c + 1)).filter (H.Adj x1) = (P (c + 1)).filter (H.Adj x2) := by
      rcases hnbhd_total c (c + 1) hne1 x1 hx1 x2 hx2 with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (by dsimp only [degNext] at hdeq; omega)
      · exact (Finset.eq_of_subset_of_card_le hsub (by dsimp only [degNext] at hdeq; omega)).symm
    have hN2 : (P (c + 2)).filter (H.Adj x1) = (P (c + 2)).filter (H.Adj x2) :=
      hnbhd_eq_iff c (c + 1) (c + 2) hne1 hne2 hne12 x1 hx1 x2 hx2 hN1
    have hcw : col w = c ∨ col w = c + 1 ∨ col w = c + 2 := by
      generalize col w = cw; fin_cases c <;> fin_cases cw <;> simp
    rcases hcw with hc | hc | hc
    · have h1 : ¬ H.Adj x1 w := fun h => hHcol x1 w h ((Finset.mem_filter.mp hx1).2.trans hc.symm)
      have h2 : ¬ H.Adj x2 w := fun h => hHcol x2 w h ((Finset.mem_filter.mp hx2).2.trans hc.symm)
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · have hwP : w ∈ P (c + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hiff := Finset.ext_iff.mp hN1 w
      simp only [Finset.mem_filter, hwP, true_and] at hiff; exact hiff
    · have hwP : w ∈ P (c + 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hiff := Finset.ext_iff.mp hN2 w
      simp only [Finset.mem_filter, hwP, true_and] at hiff; exact hiff
  -- Monotonicity of adjacency on representatives!
  have hrep_adj_mono : ∀ (c : Fin 3) (i₁ i₂ : Fin (sz c)), i₁ < i₂ →
      ∀ (j : Fin (sz (c + 1))), H.Adj (rep c i₂) (rep (c + 1) j) → H.Adj (rep c i₁) (rep (c + 1) j) := by
    intro c i₁ i₂ hlt j hadj
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hdlt : degNext c (rep c i₂) < degNext c (rep c i₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict c i₁ i₂ hlt
    have hsub : (P (c + 1)).filter (H.Adj (rep c i₂)) ⊆ (P (c + 1)).filter (H.Adj (rep c i₁)) := by
      rcases hnbhd_total c (c + 1) hne1 (rep c i₁) (hrep_mem c i₁) (rep c i₂) (hrep_mem c i₂) with h | h
      · have := Finset.card_le_card h; dsimp only [degNext] at hdlt; omega
      · exact h
    exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hrep_mem (c + 1) j, hadj⟩))).2
  have hrep_adj_mono_right : ∀ (c : Fin 3) (j₁ j₂ : Fin (sz (c + 1))), j₁ < j₂ →
      ∀ (i : Fin (sz c)), H.Adj (rep c i) (rep (c + 1) j₁) → H.Adj (rep c i) (rep (c + 1) j₂) := by
    intro c j₁ j₂ hlt i hadj
    have hne1 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hne2 : c + 1 ≠ c := by fin_cases c <;> decide
    have hne3 : c + 2 ≠ c := by fin_cases c <;> decide
    have hdlt : degNext (c + 1) (rep (c + 1) j₂) < degNext (c + 1) (rep (c + 1) j₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict (c + 1) j₁ j₂ hlt
    have hssub : (P (c + 2)).filter (H.Adj (rep (c + 1) j₂)) ⊂ (P (c + 2)).filter (H.Adj (rep (c + 1) j₁)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => by have := congrArg Finset.card heq; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega⟩
      rcases hnbhd_total (c + 1) (c + 2) hne1 (rep (c + 1) j₁) (hrep_mem _ j₁) (rep (c + 1) j₂) (hrep_mem _ j₂) with h | h
      · have := Finset.card_le_card h; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega
      · exact h
    have hopp := hnbhd_opp (c + 1) (c + 2) c hne1 hne2 hne3 (rep (c + 1) j₁) (hrep_mem _ j₁)
      (rep (c + 1) j₂) (hrep_mem _ j₂) hssub
    exact (Finset.mem_filter.mp (hopp.1 (Finset.mem_filter.mpr ⟨hrep_mem c i, hadj.symm⟩))).2.symm
  -- Threshold function thr c i := sz (c + 1) - #{j | rep c i ~ rep (c + 1) j}
  let thr : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    sz (c + 1) - #(Finset.univ.filter (fun j : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j)))
  have hthr_iff : ∀ (c : Fin 3) (i : Fin (sz c)) (j : Fin (sz (c + 1))),
      H.Adj (rep c i) (rep (c + 1) j) ↔ thr c i ≤ j.val := by
    intro c i j
    set S := Finset.univ.filter (fun j' : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j'))
    have hS_up : ∀ j₁ j₂ : Fin (sz (c + 1)), j₁ ∈ S → j₁ ≤ j₂ → j₂ ∈ S := by
      intro j₁ j₂ hj1 hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hj1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_adj_mono_right c j₁ j₂ hlt i (Finset.mem_filter.mp hj1).2⟩
    have hS_eq : S = Finset.univ.filter (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val) := by
      have hcard_R : #(Finset.univ.filter (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val)) = #S := by
        have hS_le : #S ≤ sz (c + 1) := by
          calc #S ≤ #(Finset.univ : Finset (Fin (sz (c + 1)))) := Finset.card_le_card (Finset.filter_subset _ _)
            _ = sz (c + 1) := by simp
        refine (Finset.card_bij (fun (j' : Fin (sz (c + 1))) _ => j'.val - (sz (c + 1) - #S)) ?_ ?_ ?_).trans (Finset.card_range #S)
        · intro j' hj'; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj').2; omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; exact Fin.ext (by omega)
        · intro m hm; have hm' := Finset.mem_range.mp hm
          exact ⟨⟨sz (c + 1) - #S + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      by_cases hsub : S ⊆ Finset.univ.filter (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val)
      · exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · exfalso
        obtain ⟨j₀, hj₀S, hj₀not⟩ := Finset.not_subset.mp hsub
        have hj₀_lt : j₀.val < sz (c + 1) - #S := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀not; omega
        have hge : Finset.univ.filter (fun j' : Fin (sz (c + 1)) => j₀.val ≤ j'.val) ⊆ S :=
          fun j' hj' => hS_up j₀ j' hj₀S (Fin.le_def.mpr (Finset.mem_filter.mp hj').2)
        have hcard_ge : #(Finset.univ.filter (fun j' : Fin (sz (c + 1)) => j₀.val ≤ j'.val)) = sz (c + 1) - j₀.val := by
          refine (Finset.card_bij (fun (j' : Fin (sz (c + 1))) _ => j'.val - j₀.val) ?_ ?_ ?_).trans (Finset.card_range (sz (c + 1) - j₀.val))
          · intro j' hj'; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj').2; omega)
          · intro j₁ hj₁ j₂ hj₂ heq; have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; exact Fin.ext (by omega)
          · intro m hm; have hm' := Finset.mem_range.mp hm
            exact ⟨⟨j₀.val + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        have := Finset.card_le_card hge; omega
    have hmem := Finset.ext_iff.mp hS_eq j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hthr_le : ∀ (c : Fin 3) (i : Fin (sz c)), thr c i ≤ sz (c + 1) := fun _ _ => Nat.sub_le _ _
  have hthr_sm : ∀ (c : Fin 3) (i₁ i₂ : Fin (sz c)), i₁ < i₂ → thr c i₁ < thr c i₂ := by
    intro c i₁ i₂ hlt
    have hdlt : degNext c (rep c i₂) < degNext c (rep c i₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict c i₁ i₂ hlt
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hssub : (P (c + 1)).filter (H.Adj (rep c i₂)) ⊂ (P (c + 1)).filter (H.Adj (rep c i₁)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => by have := congrArg Finset.card heq; dsimp only [degNext] at hdlt; omega⟩
      rcases hnbhd_total c (c + 1) hne1 (rep c i₁) (hrep_mem c i₁) (rep c i₂) (hrep_mem c i₂) with h | h
      · have := Finset.card_le_card h; dsimp only [degNext] at hdlt; omega
      · exact h
    obtain ⟨y, hy1, hy2⟩ := Finset.exists_of_ssubset hssub
    have hy1' := Finset.mem_filter.mp hy1
    let j := idx (c + 1) y hy1'.1
    have htwin := hsame_deg_twin (c + 1) y (rep (c + 1) j) hy1'.1 (hrep_mem _ j) (hidx_deg _ y hy1'.1)
    have hadj1 : H.Adj (rep c i₁) (rep (c + 1) j) := ((htwin (rep c i₁)).mp hy1'.2.symm).symm
    have hna2 : ¬ H.Adj (rep c i₂) (rep (c + 1) j) := fun h =>
      hy2 (Finset.mem_filter.mpr ⟨hy1'.1, ((htwin (rep c i₂)).mpr h.symm).symm⟩)
    rw [hthr_iff] at hadj1 hna2; omega
  -- Helper: lift any valid quotient homomorphism (φ0, φ1, φ2) to H : SimpleGraph V!
  have hlift : ∀ (d : ℕ) (hd : 1 ≤ d)
      (φ0 : Fin (sz 0) → Fin (3 * d - 1)) (φ1 : Fin (sz 1) → Fin (3 * d - 1))
      (φ2 : Fin (sz 2) → Fin (3 * d - 1)),
      (∀ i j, thr 0 i ≤ j.val →
        d ≤ ((φ1 j).val + (3 * d - 1) - (φ0 i).val) % (3 * d - 1) ∧
        ((φ1 j).val + (3 * d - 1) - (φ0 i).val) % (3 * d - 1) < 2 * d) →
      (∀ j k, thr 1 j ≤ k.val →
        d ≤ ((φ2 k).val + (3 * d - 1) - (φ1 j).val) % (3 * d - 1) ∧
        ((φ2 k).val + (3 * d - 1) - (φ1 j).val) % (3 * d - 1) < 2 * d) →
      (∀ k i, thr 2 k ≤ i.val →
        d ≤ ((φ0 i).val + (3 * d - 1) - (φ2 k).val) % (3 * d - 1) ∧
        ((φ0 i).val + (3 * d - 1) - (φ2 k).val) % (3 * d - 1) < 2 * d) →
      ∃ (d' : ℕ) (_ : 1 ≤ d') (φ : V → Fin (3 * d' - 1)),
        ∀ u v : V, H.Adj u v →
          d' ≤ ((φ v).val + (3 * d' - 1) - (φ u).val) % (3 * d' - 1) ∧
          ((φ v).val + (3 * d' - 1) - (φ u).val) % (3 * d' - 1) < 2 * d' := by
    intro d hd φ0 φ1 φ2 h01 h12 h20
    have hsym_mod : ∀ a b : Fin (3 * d - 1),
        (d ≤ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) ∧ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) < 2 * d) →
        (d ≤ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) ∧ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) < 2 * d) := by
      intro a b ⟨hlo, hhi⟩
      have ha := a.isLt; have hb := b.isLt
      by_cases hle : a.val ≤ b.val
      · have h1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val - a.val := by
          rw [show b.val + (3 * d - 1) - a.val = (b.val - a.val) + (3 * d - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = (3 * d - 1) - (b.val - a.val) := by
          rw [show a.val + (3 * d - 1) - b.val = (3 * d - 1) - (b.val - a.val) by omega, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val + (3 * d - 1) - a.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = a.val - b.val := by
          rw [show a.val + (3 * d - 1) - b.val = (a.val - b.val) + (3 * d - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    let φ : V → Fin (3 * d - 1) := fun v =>
      if h0 : v ∈ P 0 then φ0 (idx 0 v h0)
      else if h1 : v ∈ P 1 then φ1 (idx 1 v h1)
      else if h2 : v ∈ P 2 then φ2 (idx 2 v h2)
      else ⟨0, by omega⟩
    refine ⟨d, hd, φ, ?_⟩
    intro u v huv
    have hmem_col : ∀ w : V, w ∈ P (col w) := fun w => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnot_mem : ∀ w : V, ∀ c : Fin 3, col w ≠ c → w ∉ P c := fun w c hne hmem => hne (Finset.mem_filter.mp hmem).2
    have hrep_adj : ∀ c1 c2 : Fin 3, ∀ hu : u ∈ P c1, ∀ hv : v ∈ P c2,
        H.Adj (rep c1 (idx c1 u hu)) (rep c2 (idx c2 v hv)) := by
      intro c1 c2 hu hv
      have h1 := (hsame_deg_twin c1 u (rep c1 (idx c1 u hu)) hu (hrep_mem c1 _) (hidx_deg c1 u hu) v).mp huv
      exact (hsame_deg_twin c2 v (rep c2 (idx c2 v hv)) hv (hrep_mem c2 _) (hidx_deg c2 v hv) _).mp h1.symm |>.symm
    have hne := hHcol u v huv
    have hcu : col u = 0 ∨ col u = 1 ∨ col u = 2 := by generalize col u = cu; fin_cases cu <;> simp
    have hcv : col v = 0 ∨ col v = 1 ∨ col v = 2 := by generalize col v = cv; fin_cases cv <;> simp
    rcases hcu with hu | hu | hu <;> rcases hcv with hv | hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · have hu0 : u ∈ P 0 := hu ▸ hmem_col u; have hv1 : v ∈ P 1 := hv ▸ hmem_col v
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      simp only [φ, hu0, hv0, hv1, dite_true, dite_false]
      exact h01 _ _ ((hthr_iff 0 _ _).mp (hrep_adj 0 1 hu0 hv1))
    · have hu0 : u ∈ P 0 := hu ▸ hmem_col u; have hv2 : v ∈ P 2 := hv ▸ hmem_col v
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      have hv1 : v ∉ P 1 := hnot_mem v 1 (by rw [hv]; decide)
      simp only [φ, hu0, hv0, hv1, hv2, dite_true, dite_false]
      exact hsym_mod _ _ (h20 _ _ ((hthr_iff 2 _ _).mp (hrep_adj 0 2 hu0 hv2).symm))
    · have hu1 : u ∈ P 1 := hu ▸ hmem_col u; have hv0 : v ∈ P 0 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      simp only [φ, hu0, hu1, hv0, dite_true, dite_false]
      exact hsym_mod _ _ (h01 _ _ ((hthr_iff 0 _ _).mp (hrep_adj 1 0 hu1 hv0).symm))
    · exact (hne (hu.trans hv.symm)).elim
    · have hu1 : u ∈ P 1 := hu ▸ hmem_col u; have hv2 : v ∈ P 2 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      have hv1 : v ∉ P 1 := hnot_mem v 1 (by rw [hv]; decide)
      simp only [φ, hu0, hu1, hv0, hv1, hv2, dite_true, dite_false]
      exact h12 _ _ ((hthr_iff 1 _ _).mp (hrep_adj 1 2 hu1 hv2))
    · have hu2 : u ∈ P 2 := hu ▸ hmem_col u; have hv0 : v ∈ P 0 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hu1 : u ∉ P 1 := hnot_mem u 1 (by rw [hu]; decide)
      simp only [φ, hu0, hu1, hu2, hv0, dite_true, dite_false]
      exact h20 _ _ ((hthr_iff 2 _ _).mp (hrep_adj 2 0 hu2 hv0))
    · have hu2 : u ∈ P 2 := hu ▸ hmem_col u; have hv1 : v ∈ P 1 := hv ▸ hmem_col v
      have hu0 : u ∉ P 0 := hnot_mem u 0 (by rw [hu]; decide)
      have hu1 : u ∉ P 1 := hnot_mem u 1 (by rw [hu]; decide)
      have hv0 : v ∉ P 0 := hnot_mem v 0 (by rw [hv]; decide)
      simp only [φ, hu0, hu1, hu2, hv0, hv1, dite_true, dite_false]
      exact hsym_mod _ _ (h12 _ _ ((hthr_iff 1 _ _).mp (hrep_adj 2 1 hu2 hv1).symm))
    · exact (hne (hu.trans hv.symm)).elim
  -- Step 4: Verify quotient axioms and apply S_3 symmetry to invoke cjk_quotient_ordered!
  have hQ_TF : ∀ (i : Fin (sz 0)) (j : Fin (sz 1)) (k : Fin (sz 2)),
      ¬ (thr 0 i ≤ j.val ∧ thr 1 j ≤ k.val ∧ thr 2 k ≤ i.val) := by
    intro i j k ⟨h1, h2, h3⟩
    exact not_adj_of_cliqueFree_three hHTF ((hthr_iff 0 i j).mpr h1) ((hthr_iff 1 j k).mpr h2)
      ((hthr_iff 2 k i).mpr h3).symm
  have hQ_max01 : ∀ (i : Fin (sz 0)) (j : Fin (sz 1)),
      j.val < thr 0 i → ∃ k : Fin (sz 2), thr 1 j ≤ k.val ∧ thr 2 k ≤ i.val := by
    intro i j hlt
    have hna : ¬ H.Adj (rep 0 i) (rep 1 j) := by rw [hthr_iff 0 i j]; omega
    have hne : col (rep 0 i) ≠ col (rep 1 j) := by
      rw [(Finset.mem_filter.mp (hrep_mem 0 i)).2, (Finset.mem_filter.mp (hrep_mem 1 j)).2]; decide
    obtain ⟨w, hwi, hwj⟩ := hHmax _ _ hne hna
    have hcw : col w = 2 := fin3_third (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 0 i)).2]; exact (hHcol _ w hwi).symm)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 1 j)).2]; exact (hHcol _ w hwj).symm)
    have hwP : w ∈ P 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    let k := idx 2 w hwP
    have htwin := hsame_deg_twin 2 w (rep 2 k) hwP (hrep_mem 2 k) (hidx_deg 2 w hwP)
    exact ⟨k, (hthr_iff 1 j k).mp ((htwin _).mp hwj.symm).symm, (hthr_iff 2 k i).mp ((htwin _).mp hwi.symm)⟩
  have hQ_max12 : ∀ (j : Fin (sz 1)) (k : Fin (sz 2)),
      k.val < thr 1 j → ∃ i : Fin (sz 0), thr 0 i ≤ j.val ∧ thr 2 k ≤ i.val := by
    intro j k hlt
    have hna : ¬ H.Adj (rep 1 j) (rep 2 k) := by rw [hthr_iff 1 j k]; omega
    have hne : col (rep 1 j) ≠ col (rep 2 k) := by
      rw [(Finset.mem_filter.mp (hrep_mem 1 j)).2, (Finset.mem_filter.mp (hrep_mem 2 k)).2]; decide
    obtain ⟨w, hwj, hwk⟩ := hHmax _ _ hne hna
    have hcw : col w = 0 := fin3_third (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 0)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 1 j)).2]; exact (hHcol _ w hwj).symm)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 2 k)).2]; exact (hHcol _ w hwk).symm)
    have hwP : w ∈ P 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    let i := idx 0 w hwP
    have htwin := hsame_deg_twin 0 w (rep 0 i) hwP (hrep_mem 0 i) (hidx_deg 0 w hwP)
    exact ⟨i, (hthr_iff 0 i j).mp ((htwin _).mp hwj.symm), (hthr_iff 2 k i).mp ((htwin _).mp hwk.symm).symm⟩
  have hQ_max20 : ∀ (k : Fin (sz 2)) (i : Fin (sz 0)),
      i.val < thr 2 k → ∃ j : Fin (sz 1), thr 0 i ≤ j.val ∧ thr 1 j ≤ k.val := by
    intro k i hlt
    have hna : ¬ H.Adj (rep 2 k) (rep 0 i) := by rw [hthr_iff 2 k i]; omega
    have hne : col (rep 2 k) ≠ col (rep 0 i) := by
      rw [(Finset.mem_filter.mp (hrep_mem 2 k)).2, (Finset.mem_filter.mp (hrep_mem 0 i)).2]; decide
    obtain ⟨w, hwk, hwi⟩ := hHmax _ _ hne hna
    have hcw : col w = 1 := fin3_third (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 2 k)).2]; exact (hHcol _ w hwk).symm)
      (by rw [← (Finset.mem_filter.mp (hrep_mem 0 i)).2]; exact (hHcol _ w hwi).symm)
    have hwP : w ∈ P 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    let j := idx 1 w hwP
    have htwin := hsame_deg_twin 1 w (rep 1 j) hwP (hrep_mem 1 j) (hidx_deg 1 w hwP)
    exact ⟨j, (hthr_iff 0 i j).mp ((htwin _).mp hwi.symm).symm, (hthr_iff 1 j k).mp ((htwin _).mp hwk.symm)⟩
  obtain ⟨d, hd, φ0, φ1, φ2, h01, h12, h20⟩ := cjk_quotient_S3 (hsz_pos 0) (hsz_pos 1) (hsz_pos 2)
    (thr 0) (thr 1) (thr 2) (hthr_le 0) (hthr_le 1) (hthr_le 2)
    (hthr_sm 0) (hthr_sm 1) (hthr_sm 2) hQ_TF hQ_max01 hQ_max12 hQ_max20
  exact hlift d hd φ0 φ1 φ2 h01 h12 h20


/- ## Section 3: Optimal ordered 3-coloring, induced 3-colored `C_6`, and exact 3-partite cuts -/

/-- From any 3-coloring of `G`, obtain a proper 3-coloring `col : V → Fin 3` minimizing `|P_2|`
    and ordered so `|P_2| ≤ |P_1| ≤ |P_0|`; minimality guarantees every vertex in `P_2` has
    neighbors in both `P_0` and `P_1`. -/
lemma exists_optimal_ordered_threeColoring {V : Type} [Fintype V] (G : SimpleGraph V)
    (h3 : G.Colorable 3) :
    ∃ col : V → Fin 3,
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      {v : V | col v = 2}.ncard ≤ {v : V | col v = 1}.ncard ∧
      {v : V | col v = 1}.ncard ≤ {v : V | col v = 0}.ncard ∧
      (∀ v : V, col v = 2 → (∃ u : V, col u = 0 ∧ G.Adj u v) ∧ (∃ u : V, col u = 1 ∧ G.Adj u v)) := by
  classical
  let valid : Finset (V → Fin 3) :=
    Finset.univ.filter (fun f => ∀ u v : V, G.Adj u v → f u ≠ f v)
  have hne : valid.Nonempty := by
    obtain ⟨c⟩ := h3
    exact ⟨fun v => c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v h => c.valid h⟩⟩
  let cnt : (V → Fin 3) → Fin 3 → ℕ := fun f i => #(Finset.univ.filter (fun v => f v = i))
  obtain ⟨f, hf_mem, hf_min⟩ := valid.exists_min_image (fun f => cnt f 2) hne
  have hf_val : ∀ u v : V, G.Adj u v → f u ≠ f v := (Finset.mem_filter.mp hf_mem).2
  have hperm_valid : ∀ (σ : Equiv.Perm (Fin 3)), (fun v => σ (f v)) ∈ valid := by
    intro σ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v h heq => hf_val u v h (σ.injective heq)⟩
  have hcnt_perm : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      cnt (fun v => σ (f v)) i = cnt f (σ.symm i) := by
    intro σ i; dsimp [cnt]; congr 1; ext v
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  have hf2_le0 : cnt f 2 ≤ cnt f 0 := by
    have h := hf_min (fun v => Equiv.swap (0 : Fin 3) 2 (f v)) (hperm_valid (Equiv.swap 0 2))
    rw [hcnt_perm] at h; simpa using h
  have hf2_le1 : cnt f 2 ≤ cnt f 1 := by
    have h := hf_min (fun v => Equiv.swap (1 : Fin 3) 2 (f v)) (hperm_valid (Equiv.swap 1 2))
    rw [hcnt_perm] at h; simpa using h
  let σ01 : Equiv.Perm (Fin 3) := if cnt f 0 < cnt f 1 then Equiv.swap 0 1 else Equiv.refl _
  let col : V → Fin 3 := fun v => σ01 (f v)
  have hcol_val : ∀ u v : V, G.Adj u v → col u ≠ col v :=
    (Finset.mem_filter.mp (hperm_valid σ01)).2
  have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hsw1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hcol_min : ∀ g ∈ valid, cnt col 2 ≤ cnt g 2 := by
    intro g hg
    have h2 : cnt col 2 = cnt f 2 := by
      dsimp only [col]; rw [hcnt_perm]
      dsimp only [σ01]; split_ifs <;> simp [hsw2]
    rw [h2]; exact hf_min g hg
  have hord : cnt col 2 ≤ cnt col 1 ∧ cnt col 1 ≤ cnt col 0 := by
    dsimp only [col]
    rw [hcnt_perm σ01 2, hcnt_perm σ01 1, hcnt_perm σ01 0]
    dsimp only [σ01]; split_ifs <;> simp [hsw0, hsw1, hsw2] <;> omega
  have hncard_eq : ∀ i : Fin 3, {v : V | col v = i}.ncard = cnt col i := by
    intro i; dsimp [cnt]
    have hset : ({v : V | col v = i} : Set V) = ((Finset.univ.filter (fun v => col v = i) : Finset V) : Set V) := by
      ext v; simp
    rw [hset, Set.ncard_coe_finset]
  have hnbr : ∀ v : V, col v = 2 →
      (∃ u : V, col u = 0 ∧ G.Adj u v) ∧ (∃ u : V, col u = 1 ∧ G.Adj u v) := by
    intro v hv2
    have hstep : ∀ k : Fin 3, k ≠ 2 → ∃ u : V, col u = k ∧ G.Adj u v := by
      intro k hk2
      by_contra hno; push Not at hno
      let g : V → Fin 3 := Function.update col v k
      have hg_mem : g ∈ valid := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        dsimp [g]
        by_cases ha : a = v
        · subst ha
          have hbv : b ≠ a := hab.ne.symm
          rw [Function.update_self, Function.update_of_ne hbv]
          intro heq; exact hno b heq.symm hab.symm
        · by_cases hb : b = v
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha]
            intro heq; exact hno a heq hab
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]
            exact hcol_val a b hab
      have hsub_le : Finset.univ.filter (fun x => g x = 2) ⊆ Finset.univ.filter (fun x => col x = 2) := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hxv : x = v
        · subst hxv; simp [g, hk2] at hx'
        · dsimp only [g] at hx'; rwa [Function.update_of_ne hxv] at hx'
      have hsub : Finset.univ.filter (fun x => g x = 2) ⊂ Finset.univ.filter (fun x => col x = 2) :=
        (Finset.ssubset_iff_of_subset hsub_le).mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, by simp [g, hk2]⟩
      have hlt : cnt g 2 < cnt col 2 := Finset.card_lt_card hsub
      have hle := hcol_min g hg_mem
      omega
    exact ⟨hstep 0 (by decide), hstep 1 (by decide)⟩
  refine ⟨col, hcol_val, ?_, ?_, hnbr⟩
  · rw [hncard_eq 2, hncard_eq 1]; exact hord.1
  · rw [hncard_eq 1, hncard_eq 0]; exact hord.2

/-- Every induced bipartite subgraph of a counterexample has size strictly less than `4n / 5`. -/
lemma induced_bipartite_lt_four_fifths {V : Type} [Fintype V] (H : SimpleGraph V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (S : Set V) (hbip : (H.induce S).Colorable 2) :
    5 * S.ncard < 4 * Fintype.card V := by
  classical
  obtain ⟨c⟩ := hbip
  let S0 : Set V := {v : V | ∃ hv : v ∈ S, c ⟨v, hv⟩ = 0}
  let S1 : Set V := {v : V | ∃ hv : v ∈ S, c ⟨v, hv⟩ = 1}
  have hI0 : H.IsIndepSet S0 := by
    intro u hu v hv _ huv
    rcases hu with ⟨huS, hu0⟩; rcases hv with ⟨hvS, hv0⟩
    exact c.valid (show (H.induce S).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv) (hu0.trans hv0.symm)
  have hI1 : H.IsIndepSet S1 := by
    intro u hu v hv _ huv
    rcases hu with ⟨huS, hu1⟩; rcases hv with ⟨hvS, hv1⟩
    exact c.valid (show (H.induce S).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv) (hu1.trans hv1.symm)
  have hdisj : Disjoint S0 S1 := by
    rw [Set.disjoint_left]; intro v hv0 hv1
    rcases hv0 with ⟨hvS, h0⟩; rcases hv1 with ⟨_, h1⟩
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact absurd this (by decide)
  have hunion : S0 ∪ S1 = S := by
    ext v; constructor
    · rintro (⟨hvS, _⟩ | ⟨hvS, _⟩) <;> exact hvS
    · intro hvS
      generalize hc : c ⟨v, hvS⟩ = cv
      fin_cases cv
      · exact Or.inl ⟨hvS, hc⟩
      · exact Or.inr ⟨hvS, hc⟩
  have hcard : S.ncard = S0.ncard + S1.ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite S0) (Set.toFinite S1)]
  have h0 := hα S0 hI0
  have h1 := hα S1 hI1
  omega

/-- Every maximal 3-partite triangle-free counterexample contains an induced properly 3-colored
    6-cycle `w : Fin 6 → V` with universal cap-2 property and degree sum `≤ 2 * n`. -/
theorem exists_threeColored_induced_C6 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHTF : H.CliqueFree 3) (col : V → Fin 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHmax : ∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w)
    (hP_ne_set : ∀ c : Fin 3, ∃ v : V, col v = c)
    (hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
      (∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * Fintype.card V) := by
  classical
  have hex2K2 : ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      ∃ x1 x2 y1 y2 : V, col x1 = c1 ∧ col x2 = c1 ∧ col y1 = c2 ∧ col y2 = c2 ∧
        H.Adj x1 y1 ∧ H.Adj x2 y2 ∧ ¬ H.Adj x1 y2 ∧ ¬ H.Adj x2 y1 := by
    by_contra hno
    push Not at hno
    obtain ⟨d, hd, φ, hφ⟩ := hom_andrasfai_of_no_bipartite_2K2 H hHTF col hHcol hHmax hP_ne_set
      (fun c1 c2 hc x1 x2 y1 y2 hx1 hx2 hy1 hy2 h11 h22 h12 h21 =>
        h21 (hno c1 c2 hc x1 x2 y1 y2 hx1 hx2 hy1 hy2 h11 h22 h12))
    exact not_hom_andrasfai H hHH (fun K hKTF hKH => five_mul_edges_lt_sq K hKTF hKH) d hd φ hφ
  obtain ⟨c1, c2, hc12, x1, x2, y1, y2, hcx1, hcx2, hcy1, hcy2, h11, h22, h12, h21⟩ := hex2K2
  obtain ⟨z1, hz1x, hz1y⟩ := hHmax x1 y2 (by rw [hcx1, hcy2]; exact hc12) h12
  obtain ⟨z2, hz2x, hz2y⟩ := hHmax x2 y1 (by rw [hcx2, hcy1]; exact hc12) h21
  let c3' : Fin 3 := 0 - c1 - c2
  have hc3_ne1 : c1 ≠ c3' := by
    dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
  have hc3_ne2 : c2 ≠ c3' := by
    dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
  have hc3_eq : ∀ z : V, col z ≠ c1 → col z ≠ c2 → col z = c3' := fun z hz1 hz2 =>
    fin3_third hc12 hc3_ne1 hc3_ne2 hz1 hz2
  have hcz1 : col z1 = c3' := hc3_eq z1 (by rw [← hcx1]; exact hHcol z1 x1 hz1x.symm)
    (by rw [← hcy2]; exact hHcol z1 y2 hz1y.symm)
  have hcz2 : col z2 = c3' := hc3_eq z2 (by rw [← hcx2]; exact hHcol z2 x2 hz2x.symm)
    (by rw [← hcy1]; exact hHcol z2 y1 hz2y.symm)
  have hreidx : ∃ w : Fin 6 → V,
      (∀ i : Fin 6, (col (w i)).val = i.val % 3) ∧
      (∀ i : Fin 6, H.Adj (w i) (w (i + 1))) := by
    have h012 : (c1 = 0 ∧ c2 = 1 ∧ c3' = 2) ∨ (c1 = 1 ∧ c2 = 0 ∧ c3' = 2) ∨
        (c1 = 0 ∧ c2 = 2 ∧ c3' = 1) ∨ (c1 = 2 ∧ c2 = 0 ∧ c3' = 1) ∨
        (c1 = 1 ∧ c2 = 2 ∧ c3' = 0) ∨ (c1 = 2 ∧ c2 = 1 ∧ c3' = 0) := by
      dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
    rcases h012 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ |
        ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
    · refine ⟨![x1, y1, z2, x2, y2, z1], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact h11
        · exact hz2y
        · exact hz2x.symm
        · exact h22
        · exact hz1y
        · exact hz1x.symm
    · refine ⟨![y1, x1, z1, y2, x2, z2], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact h11.symm
        · exact hz1x
        · exact hz1y.symm
        · exact h22.symm
        · exact hz2x
        · exact hz2y.symm
    · refine ⟨![x1, z1, y2, x2, z2, y1], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact hz1x
        · exact hz1y.symm
        · exact h22.symm
        · exact hz2x
        · exact hz2y.symm
        · exact h11.symm
    · refine ⟨![y1, z2, x2, y2, z1, x1], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact hz2y
        · exact hz2x.symm
        · exact h22
        · exact hz1y
        · exact hz1x.symm
        · exact h11
    · refine ⟨![z1, x1, y1, z2, x2, y2], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact hz1x.symm
        · exact h11
        · exact hz2y
        · exact hz2x.symm
        · exact h22
        · exact hz1y
    · refine ⟨![z2, y1, x1, z1, y2, x2], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hcx1, hcx2, hcy1, hcy2, hcz1, hcz2, h3]
      · intro i; fin_cases i
        · exact hz2y.symm
        · exact h11.symm
        · exact hz1x
        · exact hz1y.symm
        · exact h22.symm
        · exact hz2x
  obtain ⟨w, hw_col, hw_adj⟩ := hreidx
  have hw_ind : ∀ i j : Fin 6, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1 := by
    intro i j hij
    by_contra hnot; push Not at hnot
    have hne_col : col (w i) ≠ col (w j) := hHcol _ _ hij
    have hval_ne : i.val % 3 ≠ j.val % 3 := fun h =>
      hne_col (Fin.ext (by rw [hw_col i, hw_col j, h]))
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals first
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 0) (hw_adj 1) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 0) (hw_adj 1) hij.symm
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 1) (hw_adj 2) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 1) (hw_adj 2) hij.symm
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 2) (hw_adj 3) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 2) (hw_adj 3) hij.symm
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 3) (hw_adj 4) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 3) (hw_adj 4) hij.symm
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 4) (hw_adj 5) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 4) (hw_adj 5) hij.symm
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 5) (hw_adj 0) hij
      | exact not_adj_of_cliqueFree_three hHTF (hw_adj 5) (hw_adj 0) hij.symm
  have hw_cap2_fin : ∀ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) ≤ 2 := by
    intro u
    let b : Fin 6 → ℕ := fun i => if H.Adj u (w i) then 1 else 0
    have hcard : #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) =
        b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := by rw [Finset.card_filter, Fin.sum_univ_six]
    rw [hcard]
    have hna : ∀ i : Fin 6, b i + b (i + 1) ≤ 1 := by
      intro i; dsimp only [b]
      by_cases hi : H.Adj u (w i) <;> by_cases hj : H.Adj u (w (i + 1))
      · exact (not_adj_of_cliqueFree_three hHTF hi (hw_adj i) hj).elim
      all_goals simp [hi, hj]
    have h01 : b 0 + b 1 ≤ 1 := hna 0
    have h12' : b 1 + b 2 ≤ 1 := hna 1
    have h23 : b 2 + b 3 ≤ 1 := hna 2
    have h34 : b 3 + b 4 ≤ 1 := hna 3
    have h45 : b 4 + b 5 ≤ 1 := hna 4
    have h50 : b 5 + b 0 ≤ 1 := hna 5
    have hcol_zero : ∀ i : Fin 6, (col u).val = i.val % 3 → b i = 0 := by
      intro i hc; dsimp only [b]
      rw [if_neg (fun h => hHcol u (w i) h (Fin.ext (hc.trans (hw_col i).symm)))]
    have hcu : (col u).val = 0 ∨ (col u).val = 1 ∨ (col u).val = 2 := by omega
    rcases hcu with hc | hc | hc
    · have : b 0 = 0 := hcol_zero 0 (by simpa using hc)
      have : b 3 = 0 := hcol_zero 3 (by simpa using hc)
      omega
    · have : b 1 = 0 := hcol_zero 1 (by simpa using hc)
      have : b 4 = 0 := hcol_zero 4 (by simpa using hc)
      omega
    · have : b 2 = 0 := hcol_zero 2 (by simpa using hc)
      have : b 5 = 0 := hcol_zero 5 (by simpa using hc)
      omega
  have hw_cap2 : ∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2 := by
    intro u
    have hset : ({i : Fin 6 | H.Adj u (w i)} : Set (Fin 6)) =
        ((Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i)) : Finset (Fin 6)) : Set (Fin 6)) := by
      ext i; simp
    rw [hset, Set.ncard_coe_finset]
    exact hw_cap2_fin u
  have hsum_le : ∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * Fintype.card V := by
    have hrew : ∀ i : Fin 6, (H.neighborSet (w i)).ncard = #(Finset.univ.filter (H.Adj (w i))) :=
      fun i => ncard_neighborSet_eq_card_filter H (w i)
    simp_rw [hrew]
    have hswap : ∑ i : Fin 6, #(Finset.univ.filter (H.Adj (w i))) =
        ∑ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro i _; simp [H.adj_comm]
    rw [hswap]
    calc _ ≤ ∑ _u : V, 2 := Finset.sum_le_sum (fun u _ => hw_cap2_fin u)
      _ = 2 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact ⟨w, hw_col, hw_adj, hw_ind, hw_cap2, hsum_le⟩

/-- Exact color-pair edge floor for any two distinct color classes `P i`, `P j`:
    `|P j| * n^2 < 25 * (n - 2 * |P i|) * e(H[P i ∪ P j])`. -/
lemma color_pair_edge_floor {V : Type} [Fintype V] (H : SimpleGraph V)
    (col : V → Fin 3) (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (i j : Fin 3) (hij : i ≠ j) :
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun c => {v : V | col v = c}
    (P j).ncard * n ^ 2 < 25 * (n - 2 * (P i).ncard) * (H.induce (P i ∪ P j)).edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  let Pf : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  have hP_set : ∀ c : Fin 3, ({v : V | col v = c} : Set V) = (Pf c : Set V) := by
    intro c; ext v; simp [Pf]
  have hP_card : ∀ c : Fin 3, ({v : V | col v = c} : Set V).ncard = #(Pf c) := by
    intro c; rw [hP_set c, Set.ncard_coe_finset]
  have hP_indep : ∀ c : Fin 3, H.IsIndepSet {v : V | col v = c} := fun c u hu v hv _ huv =>
    hHcol u v huv (hu.trans hv.symm)
  have h5 : ∀ c : Fin 3, 5 * #(Pf c) < 2 * n := fun c => by rw [← hP_card c]; exact hα _ (hP_indep c)
  have hsum_P : #(Pf 0) + #(Pf 1) + #(Pf 2) = n := by
    have hpart : ∑ c : Fin 3, #(Pf c) = n := by
      simp_rw [Pf, Finset.card_filter]; rw [Finset.sum_comm]
      have : ∀ v : V, ∑ c : Fin 3, (if col v = c then 1 else 0) = 1 := fun v => by
        simp [Finset.sum_ite_eq']
      simp_rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; rfl
    rw [Fin.sum_univ_three] at hpart; exact hpart
  have hdisj : Disjoint (Pf i) (Pf j) := by
    rw [Finset.disjoint_left]; intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hsum_ij_gt : n < 2 * (#(Pf i) + #(Pf j)) := by
    have h0 := h5 0; have h1 := h5 1; have h2 := h5 2
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => omega
  have hPj_pos : 0 < #(Pf j) := by
    have h0 := h5 0; have h1 := h5 1; have h2 := h5 2
    match j with | 0 | 1 | 2 => omega
  have h2i_lt : 2 * #(Pf i) < n := by have := h5 i; omega
  have hn_pos : 0 < n := by omega
  have hPj_pos_q : (0 : ℚ) < (#(Pf j) : ℚ) := by exact_mod_cast hPj_pos
  have h2Pj_pos : (0 : ℚ) < 2 * (#(Pf j) : ℚ) := by linarith
  let t : ℚ := ((n : ℚ) - 2 * (#(Pf i) : ℚ)) / (2 * (#(Pf j) : ℚ))
  have ht_pos : 0 < t := by
    have hnum : (0 : ℚ) < (n : ℚ) - 2 * (#(Pf i) : ℚ) := by
      have : (2 * (#(Pf i) : ℚ)) < (n : ℚ) := by exact_mod_cast h2i_lt
      linarith
    exact div_pos hnum h2Pj_pos
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one h2Pj_pos]
    have : (n : ℚ) ≤ 2 * ((#(Pf i) : ℚ) + (#(Pf j) : ℚ)) := by exact_mod_cast hsum_ij_gt.le
    linarith
  let x : V → ℚ := fun v => if col v = i then 1 else if col v = j then t else 0
  have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v; dsimp [x]; split_ifs
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨ht_pos.le, ht_le1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum_x : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    have hsplit : ∑ v : V, x v = (#(Pf i) : ℚ) * 1 + (#(Pf j) : ℚ) * t := by
      have hsub : Pf i ∪ Pf j ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_union hdisj]
        have hs1 : ∑ v ∈ Pf i, x v = (#(Pf i) : ℚ) * 1 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro v hv
          simp [x, (Finset.mem_filter.mp hv).2]
        have hs2 : ∑ v ∈ Pf j, x v = (#(Pf j) : ℚ) * t := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro v hv
          have hcv : col v = j := (Finset.mem_filter.mp hv).2
          simp [x, hcv, hij.symm]
        rw [hs1, hs2]
      · intro v _ hnot
        simp only [Finset.mem_union, Pf, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        simp [x, hnot.1, hnot.2]
    rw [hsplit]; dsimp [t]
    have hPj_ne : (#(Pf j) : ℚ) ≠ 0 := by exact_mod_cast hPj_pos.ne'
    field_simp [hPj_ne]; linarith
  have hedge_eq : (∑ u : V, ∑ v : V, if H.Adj u v then x u * x v else 0) =
      2 * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) * t := by
    have h2e := two_mul_induce_edgeSet_ncard H (Pf i ∪ Pf j)
    have hq2e : (2 : ℚ) * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        ∑ u ∈ Pf i ∪ Pf j, ∑ v ∈ Pf i ∪ Pf j, if H.Adj u v then (1 : ℚ) else 0 := by
      have hcast : (2 : ℚ) * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) =
          ∑ u ∈ Pf i ∪ Pf j, (#((Pf i ∪ Pf j).filter (H.Adj u)) : ℚ) := by
        exact_mod_cast h2e
      rw [hcast]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
    have hzero_out : ∀ u : V, u ∉ Pf i ∪ Pf j →
        (∑ v : V, if H.Adj u v then x u * x v else 0) = 0 := by
      intro u hu
      simp only [Finset.mem_union, Pf, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
      apply Finset.sum_eq_zero; intro v _; simp [x, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ (Pf i ∪ Pf j)) (fun u _ hu => hzero_out u hu)]
    have hinner : ∀ u ∈ Pf i ∪ Pf j,
        (∑ v : V, if H.Adj u v then x u * x v else 0) =
        (∑ v ∈ Pf i ∪ Pf j, if H.Adj u v then (1 : ℚ) else 0) * t := by
      intro u hu
      rw [← Finset.sum_subset (Finset.subset_univ (Pf i ∪ Pf j))]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv
        by_cases hadj : H.Adj u v
        · simp only [hadj, ↓reduceIte, one_mul]
          have hne := hHcol u v hadj
          rcases Finset.mem_union.mp hu with hui | huj <;> rcases Finset.mem_union.mp hv with hvi | hvj
          · exact (hne ((Finset.mem_filter.mp hui).2.trans (Finset.mem_filter.mp hvi).2.symm)).elim
          · have hcu := (Finset.mem_filter.mp hui).2; have hcv := (Finset.mem_filter.mp hvj).2
            simp [x, hcu, hcv, hij.symm]
          · have hcu := (Finset.mem_filter.mp huj).2; have hcv := (Finset.mem_filter.mp hvi).2
            simp [x, hcu, hcv, hij.symm]
          · exact (hne ((Finset.mem_filter.mp huj).2.trans (Finset.mem_filter.mp hvj).2.symm)).elim
        · simp [hadj]
      · intro v _ hv
        simp only [Finset.mem_union, Pf, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
        simp [x, hv.1, hv.2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← hq2e]
  by_contra hle; push Not at hle
  have hunion_eq : ({v : V | col v = i} ∪ {v : V | col v = j} : Set V) =
      ((Pf i ∪ Pf j : Finset V) : Set V) := by
    rw [Finset.coe_union, ← hP_set i, ← hP_set j]
  have hle_q : 25 * ((n - 2 * #(Pf i) : ℕ) : ℚ) *
      ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) ≤
      (#(Pf j) : ℚ) * (n : ℚ) ^ 2 := by
    rw [hP_card i, hP_card j, hunion_eq] at hle
    exact_mod_cast hle
  have hsub_cast : ((n - 2 * #(Pf i) : ℕ) : ℚ) = (n : ℚ) - 2 * (#(Pf i) : ℚ) := by
    rw [Nat.cast_sub h2i_lt.le]; push_cast; rfl
  rw [hsub_cast] at hle_q
  have hquad_le : 25 * (∑ u : V, ∑ v : V, if H.Adj u v then x u * x v else 0) ≤ (n : ℚ) ^ 2 := by
    rw [hedge_eq]; dsimp only [t]
    have h1 : 25 * (2 * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) *
        (((n : ℚ) - 2 * (#(Pf i) : ℚ)) / (2 * (#(Pf j) : ℚ)))) =
        (25 * ((n : ℚ) - 2 * (#(Pf i) : ℚ)) *
          ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ)) / (#(Pf j) : ℚ) := by
      rw [eq_div_iff hPj_pos_q.ne']
      calc 25 * (2 * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) *
            (((n : ℚ) - 2 * (#(Pf i) : ℚ)) / (2 * (#(Pf j) : ℚ)))) * (#(Pf j) : ℚ)
          = 25 * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) *
            ((((n : ℚ) - 2 * (#(Pf i) : ℚ)) / (2 * (#(Pf j) : ℚ))) * (2 * (#(Pf j) : ℚ))) := by ring
        _ = 25 * ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) *
            ((n : ℚ) - 2 * (#(Pf i) : ℚ)) := by rw [div_mul_cancel₀ _ h2Pj_pos.ne']
        _ = 25 * ((n : ℚ) - 2 * (#(Pf i) : ℚ)) *
            ((H.induce ((Pf i ∪ Pf j : Finset V) : Set V)).edgeSet.ncard : ℚ) := by ring
    rw [h1, div_le_iff₀ hPj_pos_q]
    linarith
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half H x hbox hsum_x hquad_le
  exact absurd hV2 (not_le.mpr (hHH V' hV1))

/-- Total edges of a 3-colored graph equal the sum of the three bipartite color-pair edge counts,
    and the edges incident to a color class `P k` equal the sum of its vertex degrees. -/
lemma three_colored_edge_decomps {V : Type} [Fintype V] (H : SimpleGraph V)
    (col : V → Fin 3) (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v) :
    let P : Fin 3 → Set V := fun c => {v : V | col v = c}
    H.edgeSet.ncard = (H.induce (P 0 ∪ P 1)).edgeSet.ncard +
      (H.induce (P 0 ∪ P 2)).edgeSet.ncard + (H.induce (P 1 ∪ P 2)).edgeSet.ncard ∧
    (H.induce (P 0 ∪ P 2)).edgeSet.ncard + (H.induce (P 1 ∪ P 2)).edgeSet.ncard =
      ∑ v : V, if col v = 2 then (H.neighborSet v).ncard else 0 := by
  classical
  dsimp only
  let Pf : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  have hP_set : ∀ c : Fin 3, ({v : V | col v = c} : Set V) = (Pf c : Set V) := by
    intro c; ext v; simp [Pf]
  have hpair_eq : ∀ i j : Fin 3, i ≠ j →
      (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard =
        ∑ u ∈ Pf i, #((Pf j).filter (H.Adj u)) := by
    intro i j hij
    have hunion : ({v : V | col v = i} ∪ {v : V | col v = j} : Set V) =
        ((Pf i ∪ Pf j : Finset V) : Set V) := by rw [Finset.coe_union, ← hP_set i, ← hP_set j]
    rw [hunion]
    have h2 := two_mul_induce_edgeSet_ncard H (Pf i ∪ Pf j)
    have hdisj : Disjoint (Pf i) (Pf j) := by
      rw [Finset.disjoint_left]; intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    have hI : ∀ x ∈ Pf i, ∀ y ∈ Pf i, ¬ H.Adj x y := fun x hx y hy h =>
      hHcol x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hJ : ∀ x ∈ Pf j, ∀ y ∈ Pf j, ¬ H.Adj x y := fun x hx y hy h =>
      hHcol x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hsum := sum_adj_union_indep H hdisj hI
    have hJJ : ∑ u ∈ Pf j, #((Pf j).filter (H.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => hJ u hu v hv
    have hsym : ∑ w ∈ Pf j, #((Pf i).filter (H.Adj w)) = ∑ u ∈ Pf i, #((Pf j).filter (H.Adj u)) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; simp [H.adj_comm]
    omega
  have hdeg_split : ∀ v : V, (H.neighborSet v).ncard =
      #((Pf 0).filter (H.Adj v)) + #((Pf 1).filter (H.Adj v)) + #((Pf 2).filter (H.Adj v)) := by
    intro v
    rw [ncard_neighborSet_eq_card_filter]
    have huniv : (Finset.univ : Finset V) = Pf 0 ∪ Pf 1 ∪ Pf 2 := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Pf, Finset.mem_filter, true_and, true_iff]
      generalize col x = c; fin_cases c <;> simp
    have hd01 : Disjoint (Pf 0) (Pf 1) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      have : (0 : Fin 3) = 1 := (Finset.mem_filter.mp hx0).2.symm.trans (Finset.mem_filter.mp hx1).2
      exact absurd this (by decide)
    have hd012 : Disjoint (Pf 0 ∪ Pf 1) (Pf 2) := by
      rw [Finset.disjoint_left]; intro x hx01 hx2
      have h2 := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx01 with h0 | h1
      · exact absurd ((Finset.mem_filter.mp h0).2.symm.trans h2) (by decide)
      · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans h2) (by decide)
    have hfu1 : (Pf 0 ∪ Pf 1 ∪ Pf 2).filter (H.Adj v) =
        (Pf 0 ∪ Pf 1).filter (H.Adj v) ∪ (Pf 2).filter (H.Adj v) := Finset.filter_union _ _ _
    have hfu2 : (Pf 0 ∪ Pf 1).filter (H.Adj v) =
        (Pf 0).filter (H.Adj v) ∪ (Pf 1).filter (H.Adj v) := Finset.filter_union _ _ _
    rw [huniv, hfu1,
      Finset.card_union_of_disjoint (hd012.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hfu2,
      Finset.card_union_of_disjoint (hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hzero_self : ∀ c : Fin 3, ∀ v ∈ Pf c, #((Pf c).filter (H.Adj v)) = 0 := by
    intro c v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu huv
    exact hHcol v u huv ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm)
  have hsym_pair : ∀ i j : Fin 3,
      ∑ u ∈ Pf i, #((Pf j).filter (H.Adj u)) = ∑ w ∈ Pf j, #((Pf i).filter (H.Adj w)) := by
    intro i j; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro u _; simp [H.adj_comm]
  have hpart2 : (H.induce ({v : V | col v = 0} ∪ {v : V | col v = 2})).edgeSet.ncard +
      (H.induce ({v : V | col v = 1} ∪ {v : V | col v = 2})).edgeSet.ncard =
      ∑ v : V, if col v = 2 then (H.neighborSet v).ncard else 0 := by
    rw [hpair_eq 0 2 (by decide), hpair_eq 1 2 (by decide), hsym_pair 0 2, hsym_pair 1 2,
      ← Finset.sum_add_distrib, ← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v hv
    have h0 := hzero_self 2 v hv
    have hd := hdeg_split v
    omega
  refine ⟨?_, hpart2⟩
  have h2e := two_mul_edgeSet_ncard H
  have huniv_sum : ∑ v : V, (H.neighborSet v).ncard =
      (∑ v ∈ Pf 0, (H.neighborSet v).ncard) + (∑ v ∈ Pf 1, (H.neighborSet v).ncard) +
      (∑ v ∈ Pf 2, (H.neighborSet v).ncard) := by
    have huniv : (Finset.univ : Finset V) = Pf 0 ∪ Pf 1 ∪ Pf 2 := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Pf, Finset.mem_filter, true_and, true_iff]
      generalize col x = c; fin_cases c <;> simp
    have hd01 : Disjoint (Pf 0) (Pf 1) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      exact absurd ((Finset.mem_filter.mp hx0).2.symm.trans (Finset.mem_filter.mp hx1).2) (by decide)
    have hd012 : Disjoint (Pf 0 ∪ Pf 1) (Pf 2) := by
      rw [Finset.disjoint_left]; intro x hx01 hx2
      have h2 := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx01 with h0 | h1
      · exact absurd ((Finset.mem_filter.mp h0).2.symm.trans h2) (by decide)
      · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans h2) (by decide)
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
  have hs0 : ∑ v ∈ Pf 0, (H.neighborSet v).ncard =
      (∑ v ∈ Pf 0, #((Pf 1).filter (H.Adj v))) + (∑ v ∈ Pf 0, #((Pf 2).filter (H.Adj v))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v hv; have := hzero_self 0 v hv; have := hdeg_split v; omega
  have hs1 : ∑ v ∈ Pf 1, (H.neighborSet v).ncard =
      (∑ v ∈ Pf 1, #((Pf 0).filter (H.Adj v))) + (∑ v ∈ Pf 1, #((Pf 2).filter (H.Adj v))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v hv; have := hzero_self 1 v hv; have := hdeg_split v; omega
  have hs2 : ∑ v ∈ Pf 2, (H.neighborSet v).ncard =
      (∑ v ∈ Pf 2, #((Pf 0).filter (H.Adj v))) + (∑ v ∈ Pf 2, #((Pf 1).filter (H.Adj v))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v hv; have := hzero_self 2 v hv; have := hdeg_split v; omega
  rw [hpair_eq 0 1 (by decide), hpair_eq 0 2 (by decide), hpair_eq 1 2 (by decide)]
  have h10 := hsym_pair 0 1; have h20 := hsym_pair 0 2; have h21 := hsym_pair 1 2
  omega

/-- Exact `C_5`-hyperbola, 3-part density floor, and Petersen-hyperbola couplings on ordered
    3-coloring classes `|P_2| ≤ |P_1| ≤ |P_0|`. -/
lemma three_partite_hyperbola_cuts {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHTF : H.CliqueFree 3) (col : V → Fin 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (h21 : {v : V | col v = 2}.ncard ≤ {v : V | col v = 1}.ncard)
    (h10 : {v : V | col v = 1}.ncard ≤ {v : V | col v = 0}.ncard) :
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun c => {v : V | col v = c}
    n < 5 * (P 2).ncard ∧ 5 * (P 0).ncard < 2 * n ∧
    n * (P 2).ncard < 5 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) ∧
    n ^ 2 * (((P 1).ncard + (P 2).ncard) * (n - 2 * (P 1).ncard) +
        (P 2).ncard * (n - 2 * (P 0).ncard)) <
      25 * (n - 2 * (P 0).ncard) * (n - 2 * (P 1).ncard) * H.edgeSet.ncard ∧
    n ^ 3 * (n - (P 0).ncard) < 50 * (P 0).ncard * (n - 2 * (P 0).ncard) * H.edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  let P : Fin 3 → Set V := fun c => {v : V | col v = c}
  have hP_indep : ∀ c : Fin 3, H.IsIndepSet (P c) := fun c u hu v hv _ huv =>
    hHcol u v huv (hu.trans hv.symm)
  have h5 : ∀ c : Fin 3, 5 * (P c).ncard < 2 * n := fun c => hα (P c) (hP_indep c)
  have hsum_P : (P 0).ncard + (P 1).ncard + (P 2).ncard = n := by
    let Pf : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
    have hEq : ∀ c : Fin 3, (P c).ncard = #(Pf c) := fun c => by
      have : P c = (Pf c : Set V) := by ext v; simp [P, Pf]
      rw [this, Set.ncard_coe_finset]
    rw [hEq 0, hEq 1, hEq 2]
    have hpart : ∑ c : Fin 3, #(Pf c) = n := by
      simp_rw [Pf, Finset.card_filter]; rw [Finset.sum_comm]
      have : ∀ v : V, ∑ c : Fin 3, (if col v = c then 1 else 0) = 1 := fun v => by simp [Finset.sum_ite_eq']
      simp_rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; rfl
    rw [Fin.sum_univ_three] at hpart; exact hpart
  have hP0_5 : 5 * (P 0).ncard < 2 * n := h5 0
  have hP1_5 : 5 * (P 1).ncard < 2 * n := h5 1
  have h21' : (P 2).ncard ≤ (P 1).ncard := h21
  have h10' : (P 1).ncard ≤ (P 0).ncard := h10
  have hP2_lo : n < 5 * (P 2).ncard := by omega
  have hP2_pos : 0 < (P 2).ncard := by omega
  have hP0_pos : 0 < (P 0).ncard := by omega
  have hn_pos : 0 < n := by omega
  have h20_lt : 2 * (P 0).ncard < n := by omega
  have h21_lt : 2 * (P 1).ncard < n := by omega
  set a := (P 0).ncard; set b := (P 1).ncard; set c := (P 2).ncard
  set e01 := (H.induce (P 0 ∪ P 1)).edgeSet.ncard
  set e02 := (H.induce (P 0 ∪ P 2)).edgeSet.ncard
  set e12 := (H.induce (P 1 ∪ P 2)).edgeSet.ncard
  have hf01 : b * n ^ 2 < 25 * (n - 2 * a) * e01 :=
    color_pair_edge_floor H col hHcol hHH hα 0 1 (by decide)
  have hf02 : c * n ^ 2 < 25 * (n - 2 * a) * e02 :=
    color_pair_edge_floor H col hHcol hHH hα 0 2 (by decide)
  have hf12 : c * n ^ 2 < 25 * (n - 2 * b) * e12 :=
    color_pair_edge_floor H col hHcol hHH hα 1 2 (by decide)
  obtain ⟨he_sum, he2_deg⟩ := three_colored_edge_decomps H col hHcol
  have hdeg2_ub : 5 * (e02 + e12) < 2 * n * c := by
    have hcard2 : #(Finset.univ.filter (fun v : V => col v = 2)) = c := by
      have : P 2 = ((Finset.univ.filter (fun v : V => col v = 2) : Finset V) : Set V) := by
        ext v; simp [P]
      rw [← Set.ncard_coe_finset, ← this]
    have hPf2_ne : (Finset.univ.filter (fun v : V => col v = 2)).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hsum_lt : ∑ v ∈ Finset.univ.filter (fun v : V => col v = 2), 5 * (H.neighborSet v).ncard <
        ∑ _v ∈ Finset.univ.filter (fun v : V => col v = 2), 2 * n := by
      apply Finset.sum_lt_sum_of_nonempty hPf2_ne
      intro v _
      exact deg_lt_two_fifths_of_alpha H hHTF hα v
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard2] at hsum_lt
    have he2_eq : e02 + e12 = ∑ v ∈ Finset.univ.filter (fun v : V => col v = 2), (H.neighborSet v).ncard := by
      rw [Finset.sum_filter]; exact he2_deg
    rw [he2_eq]; linarith
  have hC5_hyp : n * c < 5 * (n - 2 * a) * (n - 2 * b) := by
    have h1 : c * n ^ 2 * (n - 2 * b) < 25 * (n - 2 * a) * (n - 2 * b) * e02 := by
      have h := Nat.mul_lt_mul_of_pos_right hf02 (show 0 < n - 2 * b by omega)
      linarith
    have h2 : c * n ^ 2 * (n - 2 * a) < 25 * (n - 2 * a) * (n - 2 * b) * e12 := by
      have h := Nat.mul_lt_mul_of_pos_right hf12 (show 0 < n - 2 * a by omega)
      linarith
    have h3 : c * n ^ 2 * ((n - 2 * b) + (n - 2 * a)) <
        25 * (n - 2 * a) * (n - 2 * b) * (e02 + e12) := by linarith
    have h4 : (n - 2 * b) + (n - 2 * a) = 2 * c := by omega
    rw [h4] at h3
    have h5' : 25 * (n - 2 * a) * (n - 2 * b) * (e02 + e12) <
        5 * (n - 2 * a) * (n - 2 * b) * (2 * n * c) := by
      have hp : 0 < 5 * (n - 2 * a) * (n - 2 * b) := by
        have hna : 0 < n - 2 * a := by omega
        have hnb : 0 < n - 2 * b := by omega
        positivity
      have hmul := Nat.mul_lt_mul_of_pos_left hdeg2_ub hp
      have hL : 25 * (n - 2 * a) * (n - 2 * b) * (e02 + e12) =
          5 * (n - 2 * a) * (n - 2 * b) * (5 * (e02 + e12)) := by ring
      rw [hL]; exact hmul
    have h6 : (n * c) * (2 * n * c) < (5 * (n - 2 * a) * (n - 2 * b)) * (2 * n * c) := by
      have hL : (n * c) * (2 * n * c) = c * n ^ 2 * (2 * c) := by ring
      rw [hL]; exact lt_trans h3 h5'
    exact Nat.lt_of_mul_lt_mul_right h6
  have h3part : n ^ 2 * ((b + c) * (n - 2 * b) + c * (n - 2 * a)) <
      25 * (n - 2 * a) * (n - 2 * b) * H.edgeSet.ncard := by
    have h1 : (b + c) * n ^ 2 * (n - 2 * b) < 25 * (n - 2 * a) * (n - 2 * b) * (e01 + e02) := by
      have hsum0 : (b + c) * n ^ 2 < 25 * (n - 2 * a) * (e01 + e02) := by linarith
      have h := Nat.mul_lt_mul_of_pos_right hsum0 (show 0 < n - 2 * b by omega)
      linarith
    have h2 : c * n ^ 2 * (n - 2 * a) < 25 * (n - 2 * a) * (n - 2 * b) * e12 := by
      have h := Nat.mul_lt_mul_of_pos_right hf12 (show 0 < n - 2 * a by omega)
      linarith
    have h3 : n ^ 2 * ((b + c) * (n - 2 * b) + c * (n - 2 * a)) <
        25 * (n - 2 * a) * (n - 2 * b) * (e01 + e02 + e12) := by linarith
    rw [← he_sum] at h3; exact h3
  have hPet_hyp : n ^ 3 * (n - a) < 50 * a * (n - 2 * a) * H.edgeSet.ncard := by
    have halg : (b + c) * (n - 2 * b) ≤ 2 * a * c := by
      have hdiff : ((2 * a * c : ℕ) : ℤ) - (((b + c) * (n - 2 * b) : ℕ) : ℤ) =
          ((b : ℤ) - (c : ℤ)) * ((n : ℤ) - 2 * (a : ℤ)) := by
        have hnb : ((n - 2 * b : ℕ) : ℤ) = (n : ℤ) - 2 * (b : ℤ) := by
          rw [Nat.cast_sub h21_lt.le, Nat.cast_mul, Nat.cast_ofNat]
        have hsumz : (a : ℤ) + (b : ℤ) + (c : ℤ) = (n : ℤ) := by exact_mod_cast hsum_P
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, hnb, ← hsumz]
        ring
      have hnn : (0 : ℤ) ≤ ((b : ℤ) - (c : ℤ)) * ((n : ℤ) - 2 * (a : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      omega
    have hmul : n * (n - a) * (n - 2 * b) ≤
        2 * a * ((b + c) * (n - 2 * b) + c * (n - 2 * a)) := by
      have hna : n - a = b + c := by omega
      have hsum2a : 2 * a + (n - 2 * a) = n := by omega
      rw [hna]
      have h1 : (b + c) * (n - 2 * b) * (n - 2 * a) ≤ 2 * a * c * (n - 2 * a) :=
        Nat.mul_le_mul_right (n - 2 * a) halg
      calc n * (b + c) * (n - 2 * b)
          = (2 * a + (n - 2 * a)) * (b + c) * (n - 2 * b) := by rw [hsum2a]
        _ = 2 * a * ((b + c) * (n - 2 * b)) + (b + c) * (n - 2 * b) * (n - 2 * a) := by ring
        _ ≤ 2 * a * ((b + c) * (n - 2 * b)) + 2 * a * c * (n - 2 * a) := Nat.add_le_add_left h1 _
        _ = 2 * a * ((b + c) * (n - 2 * b) + c * (n - 2 * a)) := by ring
    have hstep1 : n ^ 2 * (n * (n - a) * (n - 2 * b)) <
        2 * a * (25 * (n - 2 * a) * (n - 2 * b) * H.edgeSet.ncard) := by
      have hlt := Nat.mul_lt_mul_of_pos_left h3part (show 0 < 2 * a by omega)
      have hle := Nat.mul_le_mul_left (n ^ 2) hmul
      linarith
    have hstep2 : (n ^ 3 * (n - a)) * (n - 2 * b) <
        (50 * a * (n - 2 * a) * H.edgeSet.ncard) * (n - 2 * b) := by
      have hL : (n ^ 3 * (n - a)) * (n - 2 * b) = n ^ 2 * (n * (n - a) * (n - 2 * b)) := by ring
      have hR : (50 * a * (n - 2 * a) * H.edgeSet.ncard) * (n - 2 * b) =
          2 * a * (25 * (n - 2 * a) * (n - 2 * b) * H.edgeSet.ncard) := by ring
      rw [hL, hR]; exact hstep1
    exact Nat.lt_of_mul_lt_mul_right hstep2
  exact ⟨hP2_lo, hP0_5, hC5_hyp, h3part, hPet_hyp⟩

/-- Exact 3-partite triangle-free cherry inequality:
    `S_i + S_j ≤ |P_k| * e(H[P_i ∪ P_j])` for distinct `i, j, k : Fin 3`. -/
lemma three_partite_cherry_bound {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHTF : H.CliqueFree 3) (col : V → Fin 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (i j k : Fin 3) (hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k) :
    let P : Fin 3 → Set V := fun c => {v : V | col v = c}
    (∑ u : V, if col u = i then (H.neighborSet u ∩ P j).ncard * (H.neighborSet u ∩ P k).ncard else 0) +
    (∑ w : V, if col w = j then (H.neighborSet w ∩ P i).ncard * (H.neighborSet w ∩ P k).ncard else 0) ≤
      (P k).ncard * (H.induce (P i ∪ P j)).edgeSet.ncard := by
  classical
  dsimp only
  let Pf : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  have hP_set : ∀ c : Fin 3, ({v : V | col v = c} : Set V) = (Pf c : Set V) := by
    intro c; ext v; simp [Pf]
  have hPk_card : ({v : V | col v = k} : Set V).ncard = #(Pf k) := by
    rw [hP_set k, Set.ncard_coe_finset]
  have hd_eq : ∀ (u : V) (c : Fin 3), (H.neighborSet u ∩ {v : V | col v = c}).ncard =
      #((Pf c).filter (H.Adj u)) := by
    intro u c
    have hset : H.neighborSet u ∩ {v : V | col v = c} = (((Pf c).filter (H.Adj u) : Finset V) : Set V) := by
      ext v; simp [Pf, SimpleGraph.mem_neighborSet, and_comm]
    rw [hset, Set.ncard_coe_finset]
  have hpair_eq : (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard =
      ∑ u ∈ Pf i, #((Pf j).filter (H.Adj u)) := by
    have hunion : ({v : V | col v = i} ∪ {v : V | col v = j} : Set V) =
        ((Pf i ∪ Pf j : Finset V) : Set V) := by rw [Finset.coe_union, ← hP_set i, ← hP_set j]
    rw [hunion]
    have h2 := two_mul_induce_edgeSet_ncard H (Pf i ∪ Pf j)
    have hdisj : Disjoint (Pf i) (Pf j) := by
      rw [Finset.disjoint_left]; intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    have hI : ∀ x ∈ Pf i, ∀ y ∈ Pf i, ¬ H.Adj x y := fun x hx y hy h =>
      hHcol x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hJ : ∀ x ∈ Pf j, ∀ y ∈ Pf j, ¬ H.Adj x y := fun x hx y hy h =>
      hHcol x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hsum := sum_adj_union_indep H hdisj hI
    have hJJ : ∑ u ∈ Pf j, #((Pf j).filter (H.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => hJ u hu v hv
    have hsym : ∑ w ∈ Pf j, #((Pf i).filter (H.Adj w)) = ∑ u ∈ Pf i, #((Pf j).filter (H.Adj u)) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; simp [H.adj_comm]
    omega
  rw [hPk_card, hpair_eq]
  have h1 : (∑ u : V, if col u = i then (H.neighborSet u ∩ {v : V | col v = j}).ncard *
      (H.neighborSet u ∩ {v : V | col v = k}).ncard else 0) =
      ∑ u ∈ Pf i, ∑ _w ∈ (Pf j).filter (H.Adj u), #((Pf k).filter (H.Adj u)) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    rw [hd_eq u j, hd_eq u k, Finset.sum_const, smul_eq_mul]
  have h2 : (∑ w : V, if col w = j then (H.neighborSet w ∩ {v : V | col v = i}).ncard *
      (H.neighborSet w ∩ {v : V | col v = k}).ncard else 0) =
      ∑ u ∈ Pf i, ∑ w ∈ (Pf j).filter (H.Adj u), #((Pf k).filter (H.Adj w)) := by
    rw [← Finset.sum_filter]
    have hrew : ∑ w ∈ Pf j, (H.neighborSet w ∩ {v : V | col v = i}).ncard *
        (H.neighborSet w ∩ {v : V | col v = k}).ncard =
        ∑ w ∈ Pf j, ∑ u ∈ Pf i, if H.Adj u w then #((Pf k).filter (H.Adj w)) else 0 := by
      apply Finset.sum_congr rfl; intro w _
      rw [hd_eq w i, hd_eq w k, ← Finset.sum_filter]
      have hflt : (Pf i).filter (fun u => H.Adj u w) = (Pf i).filter (H.Adj w) := by
        ext u; simp [H.adj_comm]
      rw [hflt, Finset.sum_const, smul_eq_mul]
    rw [hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_filter]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have h3 : ∑ u ∈ Pf i, ((∑ _w ∈ (Pf j).filter (H.Adj u), #((Pf k).filter (H.Adj u))) +
      ∑ w ∈ (Pf j).filter (H.Adj u), #((Pf k).filter (H.Adj w))) =
      ∑ u ∈ Pf i, ∑ w ∈ (Pf j).filter (H.Adj u), (#((Pf k).filter (H.Adj u)) + #((Pf k).filter (H.Adj w))) := by
    apply Finset.sum_congr rfl; intro u _; rw [← Finset.sum_add_distrib]
  rw [h3, Finset.mul_sum]
  apply Finset.sum_le_sum; intro u _
  calc ∑ w ∈ (Pf j).filter (H.Adj u), (#((Pf k).filter (H.Adj u)) + #((Pf k).filter (H.Adj w)))
      ≤ ∑ _w ∈ (Pf j).filter (H.Adj u), #(Pf k) := by
        apply Finset.sum_le_sum; intro w hw
        have huv : H.Adj u w := (Finset.mem_filter.mp hw).2
        have hdisj : Disjoint ((Pf k).filter (H.Adj u)) ((Pf k).filter (H.Adj w)) := by
          rw [Finset.disjoint_left]; intro z hzu hzw
          exact not_adj_of_cliqueFree_three hHTF huv (Finset.mem_filter.mp hzw).2
            (Finset.mem_filter.mp hzu).2
        calc #((Pf k).filter (H.Adj u)) + #((Pf k).filter (H.Adj w))
            = #((Pf k).filter (H.Adj u) ∪ (Pf k).filter (H.Adj w)) :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ #(Pf k) := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))
    _ = #(Pf k) * #((Pf j).filter (H.Adj u)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact monochromatic Case A 4-independent-set cut:
    for `u ≠ w` in the same color class `P k` with `2 * |N(u) ∪ N(w)| ≥ n`, the mixed set
    `I_i = (U ∩ P_i) ∪ (C' ∩ P_j)` is an independent set of size `< 2n/5`, and putting weight 1
    on `I_i` and uniform weight on `U \ I_i` gives
    `|U \ I_i| * n^2 < 25 * (n - 2 * |I_i|) * e(H[A' ∪ B'])`. -/
lemma mono_caseA_four_indep_cuts {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHTF : H.CliqueFree 3) (col : V → Fin 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (_huw : u ≠ w) (hcol_uw : col u = col w)
    (hcov : Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard)
    (i j : Fin 3) (hij : i ≠ j) (hiu : i ≠ col u) (hju : j ≠ col u) :
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun c => {v : V | col v = c}
    let U := H.neighborSet u ∪ H.neighborSet w
    let C' := H.neighborSet u ∩ H.neighborSet w
    let A' := H.neighborSet u \ H.neighborSet w
    let B' := H.neighborSet w \ H.neighborSet u
    let Ii := (U ∩ P i) ∪ (C' ∩ P j)
    H.IsIndepSet Ii ∧ 5 * Ii.ncard < 2 * n ∧
    (U \ Ii).ncard * n ^ 2 < 25 * (n - 2 * Ii.ncard) * (H.induce (A' ∪ B')).edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  let P : Fin 3 → Set V := fun c => {v : V | col v = c}
  let U := H.neighborSet u ∪ H.neighborSet w
  let C' := H.neighborSet u ∩ H.neighborSet w
  let A' := H.neighborSet u \ H.neighborSet w
  let B' := H.neighborSet w \ H.neighborSet u
  let Ii := (U ∩ P i) ∪ (C' ∩ P j)
  have hIi_indep : H.IsIndepSet Ii := by
    intro x hx y hy _ hxy
    rcases hx with ⟨hxU, hxi⟩ | ⟨hxC, hxj⟩ <;> rcases hy with ⟨hyU, hyi⟩ | ⟨hyC, hyj⟩
    · exact hHcol x y hxy (hxi.trans hyi.symm)
    · rcases hxU with hxu | hxw
      · exact not_adj_of_cliqueFree_three hHTF hxu hxy hyC.1
      · exact not_adj_of_cliqueFree_three hHTF hxw hxy hyC.2
    · rcases hyU with hyu | hyw
      · exact not_adj_of_cliqueFree_three hHTF hxC.1 hxy hyu
      · exact not_adj_of_cliqueFree_three hHTF hxC.2 hxy hyw
    · exact hHcol x y hxy (hxj.trans hyj.symm)
  have h5Ii : 5 * Ii.ncard < 2 * n := hα Ii hIi_indep
  refine ⟨hIi_indep, h5Ii, ?_⟩
  have hIi_sub_U : Ii ⊆ U := by
    intro z hz; rcases hz with ⟨hzU, _⟩ | ⟨hzC, _⟩
    · exact hzU
    · exact Or.inl hzC.1
  let If : Finset V := Ii.toFinset
  let Uf : Finset V := U.toFinset
  let Jf : Finset V := Uf \ If
  have hIf_eq : Ii = (If : Set V) := by ext z; simp [If]
  have hUf_eq : U = (Uf : Set V) := by ext z; simp [Uf]
  have hJf_eq : U \ Ii = (Jf : Set V) := by ext z; simp [Jf, Uf, If]
  have hIi_card : Ii.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hU_card : U.ncard = #Uf := by rw [hUf_eq, Set.ncard_coe_finset]
  have hJ_card : (U \ Ii).ncard = #Jf := by rw [hJf_eq, Set.ncard_coe_finset]
  have hUf_card : U.ncard = #Uf := by rw [hUf_eq, Set.ncard_coe_finset]
  have hIf_sub_Uf : If ⊆ Uf := by intro z hz; simp [Uf, If] at hz ⊢; exact hIi_sub_U hz
  have hcard_add : #If + #Jf = #Uf := by
    have := Finset.card_sdiff_add_card_eq_card hIf_sub_Uf
    change #Jf + #If = #Uf at this; omega
  have hcov' : n ≤ 2 * #Uf := by rw [← hUf_card]; exact hcov
  have hIi_5' : 5 * #If < 2 * n := by rw [← hIi_card]; exact h5Ii
  have h2Ii_lt : 2 * #If < n := by omega
  have hJf_pos : 0 < #Jf := by omega
  have hn_pos : 0 < n := by omega
  have hJf_indep : ∀ x ∈ Jf, ∀ y ∈ Jf, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hxU : x ∈ U := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
    have hxni : x ∉ Ii := fun h => (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr h)
    have hyU : y ∈ U := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
    have hyni : y ∉ Ii := fun h => (Finset.mem_sdiff.mp hy).2 (Set.mem_toFinset.mpr h)
    have hcol_ne_u : ∀ z ∈ U, col z ≠ col u := by
      intro z hz
      rcases hz with hzu | hzw
      · exact (hHcol u z hzu).symm
      · rw [hcol_uw]; exact (hHcol w z hzw).symm
    have hxj : col x = j := by
      have hxi : col x ≠ i := fun h => hxni (Or.inl ⟨hxU, h⟩)
      exact fin3_third hiu.symm hju.symm hij (hcol_ne_u x hxU) hxi
    have hyj : col y = j := by
      have hyi : col y ≠ i := fun h => hyni (Or.inl ⟨hyU, h⟩)
      exact fin3_third hiu.symm hju.symm hij (hcol_ne_u y hyU) hyi
    exact hHcol x y hxy (hxj.trans hyj.symm)
  have hAB_eq : A' ∪ B' = U \ C' := by
    ext z; simp only [A', B', U, C', Set.mem_union, Set.mem_diff, Set.mem_inter_iff]
    tauto
  have hC'_iso : ∀ x ∈ U, ∀ y ∈ C', ¬ H.Adj x y := by
    intro x hx y hy hxy
    rcases hx with hxu | hxw
    · exact not_adj_of_cliqueFree_three hHTF hxu hxy hy.1
    · exact not_adj_of_cliqueFree_three hHTF hxw hxy hy.2
  have hAB_edges_eq : (H.induce U).edgeSet.ncard = (H.induce (A' ∪ B')).edgeSet.ncard := by
    let ABf : Finset V := (A' ∪ B').toFinset
    have hABf_eq : A' ∪ B' = (ABf : Set V) := by ext z; simp [ABf]
    rw [hUf_eq, hABf_eq]
    have h2U := two_mul_induce_edgeSet_ncard H Uf
    have h2AB := two_mul_induce_edgeSet_ncard H ABf
    have hsub : ABf ⊆ Uf := by
      intro z hz; rw [Set.mem_toFinset] at hz ⊢
      rw [hAB_eq] at hz; exact hz.1
    have hsum_eq : ∑ x ∈ Uf, #(Uf.filter (H.Adj x)) = ∑ x ∈ ABf, #(ABf.filter (H.Adj x)) := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro x hx
        congr 1; ext y; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyU, hxy⟩
          refine ⟨?_, hxy⟩
          rw [Set.mem_toFinset, hAB_eq]
          refine ⟨Set.mem_toFinset.mp hyU, fun hyC => hC'_iso x (Set.mem_toFinset.mp (hsub hx)) y hyC hxy⟩
        · rintro ⟨hyAB, hxy⟩; exact ⟨hsub hyAB, hxy⟩
      · intro x hxU hxnot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hyU hxy
        have hxC : x ∈ C' := by
          have hxU' : x ∈ U := Set.mem_toFinset.mp hxU
          have hxnot' : x ∉ U \ C' := by rw [← hAB_eq]; exact fun h => hxnot (Set.mem_toFinset.mpr h)
          by_contra hnc; exact hxnot' ⟨hxU', hnc⟩
        exact hC'_iso y (Set.mem_toFinset.mp hyU) x hxC hxy.symm
    omega
  have hJf_pos_q : (0 : ℚ) < (#Jf : ℚ) := by exact_mod_cast hJf_pos
  have h2Jf_pos : (0 : ℚ) < 2 * (#Jf : ℚ) := by linarith
  let t : ℚ := ((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ))
  have ht_pos : 0 < t := by
    have hnum : (0 : ℚ) < (n : ℚ) - 2 * (#If : ℚ) := by
      have : (2 * (#If : ℚ)) < (n : ℚ) := by exact_mod_cast h2Ii_lt
      linarith
    exact div_pos hnum h2Jf_pos
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one h2Jf_pos]
    have : (n : ℚ) ≤ 2 * ((#If : ℚ) + (#Jf : ℚ)) := by
      have hle : n ≤ 2 * (#If + #Jf) := by omega
      exact_mod_cast hle
    linarith
  let x : V → ℚ := fun z => if z ∈ If then 1 else if z ∈ Jf then t else 0
  have hbox : ∀ z : V, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp [x]; split_ifs
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨ht_pos.le, ht_le1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hdisj : Disjoint If Jf := disjoint_sdiff_self_right
  have hunion_IJ : If ∪ Jf = Uf := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hIf_sub_Uf
  have hsum_x : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hsp : ∑ z : V, x z = (#If : ℚ) * 1 + (#Jf : ℚ) * t := by
      rw [← Finset.sum_subset (Finset.subset_univ Uf)]
      · rw [← hunion_IJ, Finset.sum_union hdisj]
        have hs1 : ∑ z ∈ If, x z = (#If : ℚ) * 1 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro z hz; simp [x, hz]
        have hs2 : ∑ z ∈ Jf, x z = (#Jf : ℚ) * t := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro z hz
          have hzni : z ∉ If := Finset.disjoint_right.mp hdisj hz
          simp [x, hz, hzni]
        rw [hs1, hs2]
      · intro z _ hzn
        have hz1 : z ∉ If := fun h => hzn (hIf_sub_Uf h)
        have hz2 : z ∉ Jf := fun h => hzn (Finset.sdiff_subset h)
        simp [x, hz1, hz2]
    rw [hsp]; dsimp [t]
    have hJf_ne : (#Jf : ℚ) ≠ 0 := by exact_mod_cast hJf_pos.ne'
    field_simp [hJf_ne]; linarith
  have hedge_eq : (∑ a : V, ∑ b : V, if H.Adj a b then x a * x b else 0) =
      2 * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) * t := by
    rw [← hAB_edges_eq, hUf_eq]
    have h2U := two_mul_induce_edgeSet_ncard H Uf
    have hq2U : (2 : ℚ) * ((H.induce (Uf : Set V)).edgeSet.ncard : ℚ) =
        ∑ a ∈ Uf, ∑ b ∈ Uf, if H.Adj a b then (1 : ℚ) else 0 := by
      have hcast : (2 : ℚ) * ((H.induce (Uf : Set V)).edgeSet.ncard : ℚ) =
          ∑ a ∈ Uf, (#(Uf.filter (H.Adj a)) : ℚ) := by
        exact_mod_cast h2U
      rw [hcast]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
    have hzero_out : ∀ a : V, a ∉ Uf → (∑ b : V, if H.Adj a b then x a * x b else 0) = 0 := by
      intro a ha
      have ha1 : a ∉ If := fun h => ha (hIf_sub_Uf h)
      have ha2 : a ∉ Jf := fun h => ha (Finset.sdiff_subset h)
      apply Finset.sum_eq_zero; intro b _; simp [x, ha1, ha2]
    rw [← Finset.sum_subset (Finset.subset_univ Uf) (fun a _ ha => hzero_out a ha)]
    have hinner : ∀ a ∈ Uf,
        (∑ b : V, if H.Adj a b then x a * x b else 0) =
        (∑ b ∈ Uf, if H.Adj a b then (1 : ℚ) else 0) * t := by
      intro a ha
      rw [← Finset.sum_subset (Finset.subset_univ Uf)]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b hb
        by_cases hadj : H.Adj a b
        · simp only [hadj, ↓reduceIte, one_mul]
          rw [← hunion_IJ] at ha hb
          rcases Finset.mem_union.mp ha with haI | haJ <;> rcases Finset.mem_union.mp hb with hbI | hbJ
          · exact (hIi_indep (Set.mem_toFinset.mp haI) (Set.mem_toFinset.mp hbI) hadj.ne hadj).elim
          · have hbni : b ∉ If := Finset.disjoint_right.mp hdisj hbJ
            simp [x, haI, hbJ, hbni]
          · have hani : a ∉ If := Finset.disjoint_right.mp hdisj haJ
            simp [x, haJ, hani, hbI]
          · exact (hJf_indep a haJ b hbJ hadj).elim
        · simp [hadj]
      · intro b _ hb
        have hb1 : b ∉ If := fun h => hb (hIf_sub_Uf h)
        have hb2 : b ∉ Jf := fun h => hb (Finset.sdiff_subset h)
        simp [x, hb1, hb2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← hq2U]
  by_contra hle; push Not at hle
  rw [hIi_card, hJ_card] at hle
  have hle_q : 25 * ((n - 2 * #If : ℕ) : ℚ) * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) ≤
      (#Jf : ℚ) * (n : ℚ) ^ 2 := by exact_mod_cast hle
  have hsub_cast : ((n - 2 * #If : ℕ) : ℚ) = (n : ℚ) - 2 * (#If : ℚ) := by
    rw [Nat.cast_sub h2Ii_lt.le]; push_cast; rfl
  rw [hsub_cast] at hle_q
  have hquad_le : 25 * (∑ a : V, ∑ b : V, if H.Adj a b then x a * x b else 0) ≤ (n : ℚ) ^ 2 := by
    rw [hedge_eq]; dsimp only [t]
    have h1 : 25 * (2 * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) *
        (((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ)))) =
        (25 * ((n : ℚ) - 2 * (#If : ℚ)) * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ)) / (#Jf : ℚ) := by
      rw [eq_div_iff hJf_pos_q.ne']
      calc 25 * (2 * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) *
            (((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ)))) * (#Jf : ℚ)
          = 25 * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) *
            ((((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ))) * (2 * (#Jf : ℚ))) := by ring
        _ = 25 * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) *
            ((n : ℚ) - 2 * (#If : ℚ)) := by rw [div_mul_cancel₀ _ h2Jf_pos.ne']
        _ = 25 * ((n : ℚ) - 2 * (#If : ℚ)) * ((H.induce (A' ∪ B')).edgeSet.ncard : ℚ) := by ring
    rw [h1, div_le_iff₀ hJf_pos_q]; linarith
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half H x hbox hsum_x hquad_le
  exact absurd hV2 (not_le.mpr (hHH V' hV1))

/- ## Section 4: Case B complement bounds and exact finite-n 5-vertex flag algebra (`FA1`, `FA2`) -/

/-- Any subset `U` with `2 * |U| ≤ n` in a counterexample forces `2 * (n - |U|)^2 < 25 * e(V \ U)`. -/
lemma complement_edge_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (U : Set V) (hU : 2 * U.ncard ≤ Fintype.card V) :
    2 * (Fintype.card V - U.ncard) ^ 2 <
      25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
  classical
  let Uf : Finset V := (Finset.univ : Finset V).filter (fun z => z ∈ U)
  let R : Finset V := (Finset.univ : Finset V) \ Uf
  have hU_fin : U = (Uf : Set V) := by
    ext z
    simp only [Uf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR_set : (R : Set V) = Set.univ \ U := by
    dsimp [R]
    rw [Finset.coe_sdiff, Finset.coe_univ, ← hU_fin]
  have hU_card : U.ncard = #Uf := by
    rw [hU_fin, Set.ncard_coe_finset]
  have hR_card : #R = Fintype.card V - U.ncard := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Uf), Finset.card_univ, hU_card]
  have hR_pos : 0 < #R := by omega
  have hR_half : Fintype.card V ≤ 2 * #R := by omega
  let n : ℕ := Fintype.card V
  let c : ℚ := ((n : ℚ) / 2) / (#R : ℚ)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
  have hc_pos : 0 < c := div_pos (by linarith) hRq_pos
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hRq_pos]
    have : (n : ℚ) ≤ 2 * (#R : ℚ) := by exact_mod_cast hR_half
    linarith
  let x : V → ℚ := fun z => if z ∈ R then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp [x]; split_ifs
    · exact ⟨hc_pos.le, hc_le1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hs : ∑ z : V, x z = (#R : ℚ) * c := by
      dsimp [x]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : (Finset.univ : Finset V).filter (fun z => z ∈ R) = R := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [this]
    rw [hs]; dsimp [c]; rw [mul_div_cancel₀ _ hRq_pos.ne']
  by_contra hle
  push Not at hle
  have h2e := two_mul_induce_edgeSet_ncard G R
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      c * c * ((2 * (G.induce (R : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
    rw [h2e]
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then x u * x v else 0) =
        if u ∈ R then c * c * (#(R.filter (G.Adj u)) : ℚ) else 0 := by
      intro u
      by_cases hu : u ∈ R
      · simp only [hu, ↓reduceIte]
        have hstep : (∑ v : V, if G.Adj u v then x u * x v else 0) =
            ∑ v ∈ R, if G.Adj u v then c * c else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ R)]
          · apply Finset.sum_congr rfl; intro v hv; simp only [x, hu, hv, ↓reduceIte]
          · intro v _ hv; simp only [x, hu, hv, ↓reduceIte, mul_zero, ite_self]
        rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      · simp only [hu, ↓reduceIte]
        apply Finset.sum_eq_zero; intro v _; simp only [x, hu, ↓reduceIte, zero_mul, ite_self]
    simp_rw [hinner, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset V).filter (fun u => u ∈ R) = R := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt, ← Finset.mul_sum, Nat.cast_sum]
  have hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ (n : ℚ) ^ 2 := by
    rw [hquad, hR_set]
    have hle_q : 25 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℚ) ≤
        2 * ((#R : ℚ) ^ 2) := by
      rw [hR_card]; exact_mod_cast hle
    have hc_eq : c = (n : ℚ) / (2 * (#R : ℚ)) := div_div _ _ _
    have hc2 : c * c = (n : ℚ) ^ 2 / (4 * (#R : ℚ) ^ 2) := by
      rw [hc_eq, div_mul_div_comm]
      congr 1 <;> ring
    rw [hc2]
    have hcast : ((2 * (G.induce (Set.univ \ U)).edgeSet.ncard : ℕ) : ℚ) =
        2 * ((G.induce (Set.univ \ U)).edgeSet.ncard : ℚ) := by push_cast; ring
    rw [hcast]
    have hr2_pos : (0 : ℚ) < 4 * (#R : ℚ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hRq_pos)
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hr2_pos]
    nlinarith [sq_nonneg (n : ℚ)]
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

/-- Pointwise Case B upper bound on `e(G[V \ N(v)])`:
`4 * e(G[V \ N(v)]) < (n - 1 - d(v)) * (n - 2 * d(v))`. -/
lemma caseB_complement_nbhd_upper {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 12 ≤ Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (v : V) :
    4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) *
        (Fintype.card V - 2 * (G.neighborSet v).ncard) := by
  classical
  set n := Fintype.card V
  let d : V → ℕ := fun x => #((Finset.univ : Finset V).filter (G.Adj x))
  have hd : ∀ x, (G.neighborSet x).ncard = d x := ncard_neighborSet_eq_card_filter G
  have hdv_lt : 5 * d v < 2 * n := by rw [← hd v]; exact deg_lt_two_fifths_of_alpha G hTF hα v
  let Nv : Finset V := (Finset.univ : Finset V).filter (G.Adj v)
  let R : Finset V := (Finset.univ : Finset V) \ Nv
  let W : Finset V := R.erase v
  have hv_mem_R : v ∈ R := by simp [R, Nv]
  have hR_card : #R = n - d v := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [n, d, Nv]
  have hW_card : #W = n - 1 - d v := by
    dsimp [W]; rw [Finset.card_erase_of_mem hv_mem_R, hR_card]; omega
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hper : ∀ w ∈ W,
      2 * (d v : ℤ) + 2 * (d w : ℤ) -
        2 * (#(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℤ) < (n : ℤ) := by
    intro w hw
    have hwR : w ∈ R := Finset.mem_of_mem_erase hw
    have hnw : ¬ G.Adj v w := by
      have := (Finset.mem_sdiff.mp hwR).2
      simpa [Nv] using this
    have hlt := hB v w hnw
    have hU : (G.neighborSet v ∪ G.neighborSet w).ncard =
        #(Nv ∪ (Finset.univ : Finset V).filter (G.Adj w)) := by
      have : G.neighborSet v ∪ G.neighborSet w =
          ((Nv ∪ (Finset.univ : Finset V).filter (G.Adj w) : Finset V) : Set V) := by
        ext z; simp [Nv, SimpleGraph.mem_neighborSet]
      rw [this, Set.ncard_coe_finset]
    have hie := Finset.card_union_add_card_inter Nv ((Finset.univ : Finset V).filter (G.Adj w))
    rw [hU] at hlt; dsimp [d, Nv] at *; omega
  have hsum_lt : (∑ w ∈ W, (2 * (d v : ℤ) + 2 * (d w : ℤ) -
      2 * (#(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℤ))) < ∑ _w ∈ W, (n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty hW_ne hper
  have hRHS : (∑ _w ∈ W, (n : ℤ)) = ((n - 1 - d v : ℕ) : ℤ) * (n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hW_card]
  have hsum_dv : (∑ _w ∈ W, (d v : ℤ)) = ((n - 1 - d v : ℕ) : ℤ) * (d v : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hW_card]
  have hsum_dw : (∑ w ∈ W, d w) + d v + (∑ u ∈ Nv, d u) = 2 * G.edgeSet.ncard := by
    have htot : ∑ x : V, d x = 2 * G.edgeSet.ncard := by
      have h := two_mul_edgeSet_ncard G
      change 2 * G.edgeSet.ncard = ∑ x : V, (G.neighborSet x).ncard at h
      rw [h]; apply Finset.sum_congr rfl; intro x _; exact (hd x).symm
    have hpart : ∑ x : V, d x = (∑ x ∈ R, d x) + (∑ u ∈ Nv, d u) := by
      have := Finset.sum_sdiff (f := d) (Finset.subset_univ Nv)
      dsimp [R]; omega
    have hRsplit : ∑ x ∈ R, d x = (∑ w ∈ W, d w) + d v := by
      dsimp [W]; rw [Finset.sum_erase_add _ _ hv_mem_R]
    omega
  have hsum_c : (∑ w ∈ W, #(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w))) + d v =
      ∑ u ∈ Nv, d u := by
    have h1 : ∀ w ∈ W, #(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) =
        ∑ u ∈ Nv, if G.Adj u w then 1 else 0 := by
      intro w _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have : Nv ∩ (Finset.univ : Finset V).filter (G.Adj w) = Nv.filter (fun u => G.Adj u w) := by
        ext u; simp [G.adj_comm]
      rw [this, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ u ∈ Nv, (∑ w ∈ W, if G.Adj u w then 1 else 0) + 1 = d u := by
      intro u hu
      have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
      have hpart : d u = ∑ x : V, if G.Adj u x then 1 else 0 := by
        dsimp [d]; rw [Finset.card_filter]
      have hsub : (∑ x : V, if G.Adj u x then 1 else 0) =
          (∑ x ∈ R, if G.Adj u x then 1 else 0) + (∑ x ∈ Nv, if G.Adj u x then 1 else 0) := by
        have := Finset.sum_sdiff (f := fun x => if G.Adj u x then 1 else 0) (Finset.subset_univ Nv)
        dsimp [R]; omega
      have hNv_zero : (∑ x ∈ Nv, if G.Adj u x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
        have hnux : ¬ G.Adj u x := not_adj_of_cliqueFree_three hTF huv.symm hvx
        simp [hnux]
      have hR_split : (∑ x ∈ R, if G.Adj u x then 1 else 0) =
          (∑ w ∈ W, if G.Adj u w then 1 else 0) + (if G.Adj u v then 1 else 0) := by
        dsimp [W]; rw [Finset.sum_erase_add _ _ hv_mem_R]
      have huv' : G.Adj u v := huv.symm
      simp only [huv', ↓reduceIte] at hR_split
      omega
    calc (∑ u ∈ Nv, ∑ w ∈ W, if G.Adj u w then 1 else 0) + d v
        = (∑ u ∈ Nv, ∑ w ∈ W, if G.Adj u w then 1 else 0) + ∑ _u ∈ Nv, 1 := by
          simp [d, Nv]
      _ = ∑ u ∈ Nv, ((∑ w ∈ W, if G.Adj u w then 1 else 0) + 1) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ u ∈ Nv, d u := Finset.sum_congr rfl hinner
  have heR : (G.induce (R : Set V)).edgeSet.ncard + (∑ u ∈ Nv, d u) = G.edgeSet.ncard := by
    have h2R := two_mul_induce_edgeSet_ncard G R
    have hsumR : ∑ x ∈ R, #(R.filter (G.Adj x)) + (∑ u ∈ Nv, d u) = ∑ x ∈ R, d x := by
      have h1 : ∀ x ∈ R, #(R.filter (G.Adj x)) + #(Nv.filter (G.Adj x)) = d x := by
        intro x _
        have hdisj : Disjoint (R.filter (G.Adj x)) (Nv.filter (G.Adj x)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy1).1).2 (Finset.mem_filter.mp hy2).1
        have hunion : R.filter (G.Adj x) ∪ Nv.filter (G.Adj x) =
            (Finset.univ : Finset V).filter (G.Adj x) := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            R, Finset.mem_sdiff]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h2 : ∑ x ∈ R, #(Nv.filter (G.Adj x)) = ∑ u ∈ Nv, d u := by
        calc ∑ x ∈ R, #(Nv.filter (G.Adj x))
            = ∑ x ∈ R, ∑ u ∈ Nv, if G.Adj x u then 1 else 0 := by
              apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
          _ = ∑ u ∈ Nv, ∑ x ∈ R, if G.Adj x u then 1 else 0 := Finset.sum_comm
          _ = ∑ u ∈ Nv, d u := by
              apply Finset.sum_congr rfl; intro u hu
              have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
              have hpart : d u = ∑ x : V, if G.Adj x u then 1 else 0 := by
                dsimp [d]; rw [Finset.card_filter]; apply Finset.sum_congr rfl
                intro x _; simp [G.adj_comm]
              have hsub : (∑ x : V, if G.Adj x u then 1 else 0) =
                  (∑ x ∈ R, if G.Adj x u then 1 else 0) + (∑ x ∈ Nv, if G.Adj x u then 1 else 0) := by
                have := Finset.sum_sdiff (f := fun x => if G.Adj x u then 1 else 0) (Finset.subset_univ Nv)
                dsimp [R]; omega
              have hNv0 : (∑ x ∈ Nv, if G.Adj x u then 1 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro x hx
                have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
                have hnxu : ¬ G.Adj x u := not_adj_of_cliqueFree_three hTF hvx.symm huv
                simp [hnxu]
              omega
      have hsum_add := Finset.sum_congr rfl h1
      rw [Finset.sum_add_distrib, h2] at hsum_add
      exact hsum_add
    have htot_R : ∑ x ∈ R, d x + ∑ u ∈ Nv, d u = 2 * G.edgeSet.ncard := by
      have h := two_mul_edgeSet_ncard G
      change 2 * G.edgeSet.ncard = ∑ x : V, (G.neighborSet x).ncard at h
      have hsd : ∑ x : V, d x = ∑ x ∈ R, d x + ∑ u ∈ Nv, d u := by
        have := Finset.sum_sdiff (f := d) (Finset.subset_univ Nv); dsimp [R]; omega
      have hcast : ∑ x : V, d x = ∑ x : V, (G.neighborSet x).ncard :=
        Finset.sum_congr rfl (fun x _ => (hd x).symm)
      omega
    omega
  have hR_set : (R : Set V) = Set.univ \ G.neighborSet v := by
    ext x; simp [R, Nv, SimpleGraph.mem_neighborSet]
  rw [← hR_set, hd v]
  have hLHS_expand : (∑ w ∈ W, (2 * (d v : ℤ) + 2 * (d w : ℤ) -
      2 * (#(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℤ))) =
      2 * ((n - 1 - d v : ℕ) : ℤ) * (d v : ℤ) +
      4 * ((G.induce (R : Set V)).edgeSet.ncard : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_dv]
    have hdw_z : (∑ w ∈ W, (d w : ℤ)) = ((∑ w ∈ W, d w : ℕ) : ℤ) := by simp
    have hc_z : (∑ w ∈ W, (#(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℤ)) =
        ((∑ w ∈ W, #(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℕ) : ℤ) := by simp
    rw [hdw_z, hc_z]
    have h1z : ((∑ w ∈ W, d w : ℕ) : ℤ) + (d v : ℤ) + ((∑ u ∈ Nv, d u : ℕ) : ℤ) =
        2 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast hsum_dw
    have h2z : ((∑ w ∈ W, #(Nv ∩ (Finset.univ : Finset V).filter (G.Adj w)) : ℕ) : ℤ) +
        (d v : ℤ) = ((∑ u ∈ Nv, d u : ℕ) : ℤ) := by exact_mod_cast hsum_c
    have h3z : ((G.induce (R : Set V)).edgeSet.ncard : ℤ) + ((∑ u ∈ Nv, d u : ℕ) : ℤ) =
        (G.edgeSet.ncard : ℤ) := by exact_mod_cast heR
    linarith
  rw [hLHS_expand, hRHS] at hsum_lt
  have hcast : ((4 * (G.induce (R : Set V)).edgeSet.ncard : ℕ) : ℤ) <
      (((n - 1 - d v) * (n - 2 * d v) : ℕ) : ℤ) := by
    have hsub : ((n - 2 * d v : ℕ) : ℤ) = (n : ℤ) - 2 * (d v : ℤ) := by omega
    have hmul : ((n - 1 - d v : ℕ) : ℤ) * ((n : ℤ) - 2 * (d v : ℤ)) =
        ((n - 1 - d v : ℕ) : ℤ) * (n : ℤ) - 2 * ((n - 1 - d v : ℕ) : ℤ) * (d v : ℤ) := by ring
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hsub, hmul]
    exact lt_sub_iff_add_lt'.mpr hsum_lt
  exact_mod_cast hcast

/- ## Section 3: Exact finite-n 5-vertex with-replacement flag algebra engine -/

/-- A 5-vertex simple graph adjacency pattern packed as 10 `Bool` fields. -/
private structure G5 where
  ab : Bool
  ac : Bool
  ad : Bool
  ae : Bool
  bc : Bool
  bd : Bool
  be : Bool
  cd : Bool
  ce : Bool
  de : Bool
  deriving DecidableEq

/-- Symmetric loopless edge lookup on `G5`. -/
private def edge5 (g : G5) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 => g.ab | 1, 0 => g.ab
  | 0, 2 => g.ac | 2, 0 => g.ac
  | 0, 3 => g.ad | 3, 0 => g.ad
  | 0, 4 => g.ae | 4, 0 => g.ae
  | 1, 2 => g.bc | 2, 1 => g.bc
  | 1, 3 => g.bd | 3, 1 => g.bd
  | 1, 4 => g.be | 4, 1 => g.be
  | 2, 3 => g.cd | 3, 2 => g.cd
  | 2, 4 => g.ce | 4, 2 => g.ce
  | 3, 4 => g.de | 4, 3 => g.de
  | _, _ => false

/-- Triangle-freeness test on `G5`. -/
private def isTF5 (g : G5) : Bool :=
  !(g.ab && g.ac && g.bc) && !(g.ab && g.ad && g.bd) && !(g.ab && g.ae && g.be) &&
  !(g.ac && g.ad && g.cd) && !(g.ac && g.ae && g.ce) && !(g.ad && g.ae && g.de) &&
  !(g.bc && g.bd && g.cd) && !(g.bc && g.be && g.ce) && !(g.bd && g.be && g.de) &&
  !(g.cd && g.ce && g.de)

/-- A map `Fin 5 → Fin 5` packed as 5 fields for fast kernel reduction. -/
private structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
  deriving DecidableEq

private def Perm5.apply (p : Perm5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | _ => p.p4

private def Perm5.isBij (p : Perm5) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 && p.p0 != p.p4 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p1 != p.p4 &&
  p.p2 != p.p3 && p.p2 != p.p4 && p.p3 != p.p4

private def Perm5.ofEquiv (σ : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨σ 0, σ 1, σ 2, σ 3, σ 4⟩

private def permG5 (p : Perm5) (g : G5) : G5 :=
  ⟨edge5 g p.p0 p.p1, edge5 g p.p0 p.p2, edge5 g p.p0 p.p3, edge5 g p.p0 p.p4,
   edge5 g p.p1 p.p2, edge5 g p.p1 p.p3, edge5 g p.p1 p.p4,
   edge5 g p.p2 p.p3, edge5 g p.p2 p.p4, edge5 g p.p3 p.p4⟩

private def allPerms5 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 1, 4, 3, 2⟩,
  ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 3, 4, 1⟩, ⟨0, 2, 4, 1, 3⟩, ⟨0, 2, 4, 3, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩,
  ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 2, 3, 1⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 4, 3, 2, 1⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 3⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 0, 4, 3, 2⟩,
  ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 3⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 3, 4, 0⟩, ⟨1, 2, 4, 0, 3⟩, ⟨1, 2, 4, 3, 0⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 3, 4, 2, 0⟩,
  ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 2, 3, 0⟩, ⟨1, 4, 3, 0, 2⟩, ⟨1, 4, 3, 2, 0⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 3⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 3, 4, 1⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 0, 4, 3, 1⟩,
  ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 3⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 3, 4, 0⟩, ⟨2, 1, 4, 0, 3⟩, ⟨2, 1, 4, 3, 0⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 3, 4, 1, 0⟩,
  ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 1, 3, 0⟩, ⟨2, 4, 3, 0, 1⟩, ⟨2, 4, 3, 1, 0⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 4, 2⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 0, 4, 2, 1⟩,
  ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 2, 4, 0⟩, ⟨3, 1, 4, 0, 2⟩, ⟨3, 1, 4, 2, 0⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 1, 4, 0⟩, ⟨3, 2, 4, 0, 1⟩, ⟨3, 2, 4, 1, 0⟩,
  ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 1, 2, 0⟩, ⟨3, 4, 2, 0, 1⟩, ⟨3, 4, 2, 1, 0⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 0, 3, 2, 1⟩,
  ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 2, 3, 0⟩, ⟨4, 1, 3, 0, 2⟩, ⟨4, 1, 3, 2, 0⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 2, 3, 0, 1⟩, ⟨4, 2, 3, 1, 0⟩,
  ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 1, 2, 0⟩, ⟨4, 3, 2, 0, 1⟩, ⟨4, 3, 2, 1, 0⟩
]

private def canonG5 (k : Nat) : G5 :=
  match k with
  | 0 => ⟨false, false, false, false, false, false, false, false, false, false⟩
  | 1 => ⟨true, false, false, false, false, false, false, false, false, false⟩
  | 2 => ⟨true, true, false, false, false, false, false, false, false, false⟩
  | 3 => ⟨true, true, true, false, false, false, false, false, false, false⟩
  | 4 => ⟨true, true, true, true, false, false, false, false, false, false⟩
  | 5 => ⟨false, false, true, false, true, false, false, false, false, false⟩
  | 6 => ⟨true, false, true, false, true, false, false, false, false, false⟩
  | 7 => ⟨false, false, true, true, true, false, false, false, false, false⟩
  | 8 => ⟨true, false, true, true, true, false, false, false, false, false⟩
  | 9 => ⟨false, true, true, false, true, true, false, false, false, false⟩
  | 10 => ⟨false, true, false, true, true, true, false, false, false, false⟩
  | 11 => ⟨false, true, true, true, true, true, false, false, false, false⟩
  | 12 => ⟨false, true, true, true, true, true, true, false, false, false⟩
  | _ => ⟨false, false, true, true, true, false, true, true, false, false⟩

private def toCanonInfo (g : G5) : Perm5 × Nat :=
  (if g.ab then (if g.ac then (if g.ad then (if g.ae then (if g.bc then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 4))))))) else (if g.bc then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨0, 4, 1, 2, 3⟩, 12) else (⟨0, 4, 1, 2, 3⟩, 11)) else (if g.de then (⟨0, 4, 1, 3, 2⟩, 11) else (⟨0, 1, 4, 2, 3⟩, 8)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨0, 4, 2, 3, 1⟩, 11) else (⟨0, 2, 4, 1, 3⟩, 8)) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 8) else (⟨0, 1, 2, 3, 4⟩, 3)))))))) else (if g.ae then (if g.bc then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.bd then (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 3, 1, 2, 4⟩, 12) else (⟨0, 3, 1, 2, 4⟩, 11))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 3, 1, 4, 2⟩, 11) else (⟨0, 1, 3, 2, 4⟩, 8))))) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 3, 2, 4, 1⟩, 11) else (⟨0, 2, 3, 1, 4⟩, 8))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 4, 3, 1, 2⟩, 8) else (⟨0, 1, 2, 4, 3⟩, 3))))))) else (if g.bc then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 0, 3, 4⟩, 12)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 0, 3, 4⟩, 11))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 0, 4, 3⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2, 3, 4⟩, 8)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 1, 0, 3, 4⟩, 11)) else (if g.de then (⟨3, 0, 1, 2, 4⟩, 11) else (⟨0, 3, 1, 2, 4⟩, 9))) else (if g.ce then (if g.de then (⟨0, 3, 4, 2, 1⟩, 13) else (⟨1, 2, 0, 4, 3⟩, 10)) else (if g.de then (⟨0, 3, 1, 4, 2⟩, 10) else (⟨0, 1, 3, 2, 4⟩, 6))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 1, 0, 4, 3⟩, 11)) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 13) else (⟨1, 2, 0, 3, 4⟩, 10))) else (if g.ce then (if g.de then (⟨4, 0, 1, 2, 3⟩, 11) else (⟨0, 4, 1, 2, 3⟩, 9)) else (if g.de then (⟨0, 4, 1, 3, 2⟩, 10) else (⟨0, 1, 4, 2, 3⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 1, 3, 4⟩, 8)) else (if g.de then (⟨0, 3, 2, 4, 1⟩, 10) else (⟨0, 2, 3, 1, 4⟩, 6))) else (if g.ce then (if g.de then (⟨0, 4, 2, 3, 1⟩, 10) else (⟨0, 2, 4, 1, 3⟩, 6)) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 7) else (⟨0, 1, 2, 3, 4⟩, 2))))))))) else (if g.ad then (if g.ae then (if g.bc then (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1, 3, 4⟩, 12)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1, 3, 4⟩, 11))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1, 4, 3⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 8)))))) else (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 4, 1⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 3, 2, 1, 4⟩, 8))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 4, 2, 1, 3⟩, 8)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 4, 2⟩, 3))))))) else (if g.bc then (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 3, 0, 2, 4⟩, 12) else (⟨1, 3, 0, 2, 4⟩, 11))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 3, 0, 4, 2⟩, 11) else (⟨1, 0, 3, 2, 4⟩, 8)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 1, 3, 4⟩, 11)) else (if g.de then (⟨3, 1, 0, 2, 4⟩, 11) else (⟨0, 2, 1, 3, 4⟩, 9))) else (if g.ce then (if g.de then (⟨0, 2, 4, 3, 1⟩, 13) else (⟨0, 2, 1, 4, 3⟩, 10)) else (if g.de then (⟨1, 3, 0, 4, 2⟩, 10) else (⟨0, 1, 2, 3, 4⟩, 6)))))) else (if g.bd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 4, 1, 3⟩, 13)) else (if g.de then (⟨3, 1, 0, 4, 2⟩, 11) else (⟨1, 3, 0, 2, 4⟩, 10))) else (if g.ce then (if g.de then (⟨4, 0, 1, 3, 2⟩, 11) else (⟨0, 4, 1, 2, 3⟩, 10)) else (if g.de then (⟨0, 4, 1, 3, 2⟩, 9) else (⟨0, 1, 4, 3, 2⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 4, 1⟩, 10)) else (if g.de then (⟨3, 0, 1, 2, 4⟩, 8) else (⟨0, 3, 2, 1, 4⟩, 6))) else (if g.ce then (if g.de then (⟨0, 4, 3, 2, 1⟩, 10) else (⟨0, 2, 4, 1, 3⟩, 7)) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 6) else (⟨0, 1, 3, 2, 4⟩, 2)))))))) else (if g.ae then (if g.bc then (if g.bd then (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨1, 4, 0, 2, 3⟩, 12) else (⟨1, 4, 0, 2, 3⟩, 11)) else (if g.de then (⟨1, 4, 0, 3, 2⟩, 11) else (⟨1, 0, 4, 2, 3⟩, 8))))) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 1, 4, 3⟩, 11)) else (if g.de then (⟨0, 2, 3, 4, 1⟩, 13) else (⟨0, 2, 1, 3, 4⟩, 10))) else (if g.ce then (if g.de then (⟨4, 1, 0, 2, 3⟩, 11) else (⟨0, 2, 1, 4, 3⟩, 9)) else (if g.de then (⟨1, 4, 0, 3, 2⟩, 10) else (⟨0, 1, 2, 4, 3⟩, 6)))))) else (if g.bd then (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 1, 4⟩, 13)) else (if g.de then (⟨3, 0, 1, 4, 2⟩, 11) else (⟨0, 3, 1, 2, 4⟩, 10))) else (if g.ce then (if g.de then (⟨4, 1, 0, 3, 2⟩, 11) else (⟨1, 4, 0, 2, 3⟩, 10)) else (if g.de then (⟨0, 3, 1, 4, 2⟩, 9) else (⟨0, 1, 3, 4, 2⟩, 6))))) else (if g.be then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 4, 3, 1⟩, 10)) else (if g.de then (⟨0, 3, 4, 2, 1⟩, 10) else (⟨0, 2, 3, 1, 4⟩, 7))) else (if g.ce then (if g.de then (⟨4, 0, 1, 2, 3⟩, 8) else (⟨0, 4, 2, 1, 3⟩, 6)) else (if g.de then (⟨0, 4, 3, 1, 2⟩, 6) else (⟨0, 1, 4, 2, 3⟩, 2))))))) else (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2, 3, 4⟩, 4)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨1, 4, 2, 3, 0⟩, 11) else (⟨1, 2, 4, 0, 3⟩, 8)) else (if g.de then (⟨1, 3, 4, 0, 2⟩, 8) else (⟨1, 0, 2, 3, 4⟩, 3))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 3, 2, 4, 0⟩, 11) else (⟨1, 2, 3, 0, 4⟩, 8))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 4, 3, 0, 2⟩, 8) else (⟨1, 0, 2, 4, 3⟩, 3)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 1, 0, 3, 4⟩, 8)) else (if g.de then (⟨1, 3, 2, 4, 0⟩, 10) else (⟨1, 2, 3, 0, 4⟩, 6))) else (if g.ce then (if g.de then (⟨1, 4, 2, 3, 0⟩, 10) else (⟨1, 2, 4, 0, 3⟩, 6)) else (if g.de then (⟨1, 3, 4, 0, 2⟩, 7) else (⟨1, 0, 2, 3, 4⟩, 2)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 3, 4, 0⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 3, 2, 0, 4⟩, 8))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 4, 2, 0, 3⟩, 8)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 3, 4, 2⟩, 3)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 3, 4, 0⟩, 10)) else (if g.de then (⟨3, 1, 0, 2, 4⟩, 8) else (⟨1, 3, 2, 0, 4⟩, 6))) else (if g.ce then (if g.de then (⟨1, 4, 3, 2, 0⟩, 10) else (⟨1, 2, 4, 0, 3⟩, 7)) else (if g.de then (⟨1, 3, 4, 0, 2⟩, 6) else (⟨1, 0, 3, 2, 4⟩, 2))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 4, 3, 0⟩, 10)) else (if g.de then (⟨1, 3, 4, 2, 0⟩, 10) else (⟨1, 2, 3, 0, 4⟩, 7))) else (if g.ce then (if g.de then (⟨4, 1, 0, 2, 3⟩, 8) else (⟨1, 4, 2, 0, 3⟩, 6)) else (if g.de then (⟨1, 4, 3, 0, 2⟩, 6) else (⟨1, 0, 4, 2, 3⟩, 2)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 1, 3, 4⟩, 7)) else (if g.de then (⟨3, 0, 1, 2, 4⟩, 7) else (⟨0, 2, 3, 1, 4⟩, 5))) else (if g.ce then (if g.de then (⟨4, 0, 1, 2, 3⟩, 7) else (⟨0, 2, 4, 1, 3⟩, 5)) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 5) else (⟨0, 1, 2, 3, 4⟩, 1)))))))))) else (if g.ac then (if g.ad then (if g.ae then (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 12)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 11))))) else (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 4, 3⟩, 11)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1, 3, 4⟩, 8)))))) else (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 4, 2⟩, 11)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 3, 1, 2, 4⟩, 8))))) else (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 4, 1, 2, 3⟩, 8)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 4, 1⟩, 3))))))) else (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2, 3, 4⟩, 11)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨2, 3, 0, 1, 4⟩, 12) else (⟨2, 3, 0, 1, 4⟩, 11)) else (if g.de then (⟨3, 2, 0, 1, 4⟩, 11) else (⟨0, 1, 2, 3, 4⟩, 9))))) else (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 4, 3, 2⟩, 13) else (⟨0, 1, 2, 4, 3⟩, 10)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨2, 3, 0, 4, 1⟩, 11) else (⟨2, 0, 3, 1, 4⟩, 8)) else (if g.de then (⟨2, 3, 0, 4, 1⟩, 10) else (⟨0, 2, 1, 3, 4⟩, 6)))))) else (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 4, 2, 3⟩, 13)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 4, 2⟩, 10)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨3, 2, 0, 4, 1⟩, 11) else (⟨2, 3, 0, 1, 4⟩, 10)) else (if g.de then (⟨3, 0, 2, 1, 4⟩, 8) else (⟨0, 3, 1, 2, 4⟩, 6))))) else (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨4, 0, 2, 3, 1⟩, 11) else (⟨0, 4, 2, 1, 3⟩, 10)) else (if g.de then (⟨0, 4, 3, 1, 2⟩, 10) else (⟨0, 1, 4, 2, 3⟩, 7)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨0, 4, 2, 3, 1⟩, 9) else (⟨0, 2, 4, 3, 1⟩, 6)) else (if g.de then (⟨0, 3, 4, 2, 1⟩, 6) else (⟨0, 2, 3, 1, 4⟩, 2)))))))) else (if g.ae then (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2, 4, 3⟩, 11)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 3, 4, 2⟩, 13) else (⟨0, 1, 2, 3, 4⟩, 10))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨2, 4, 0, 1, 3⟩, 12) else (⟨2, 4, 0, 1, 3⟩, 11))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨4, 2, 0, 1, 3⟩, 11) else (⟨0, 1, 2, 4, 3⟩, 9)))) else (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨2, 4, 0, 3, 1⟩, 11) else (⟨2, 0, 4, 1, 3⟩, 8))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨2, 4, 0, 3, 1⟩, 10) else (⟨0, 2, 1, 4, 3⟩, 6)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 2, 4⟩, 13))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 4, 3, 2⟩, 10)))) else (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨3, 0, 2, 4, 1⟩, 11) else (⟨0, 3, 2, 1, 4⟩, 10))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 3, 4, 1, 2⟩, 10) else (⟨0, 1, 3, 2, 4⟩, 7))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨4, 2, 0, 3, 1⟩, 11) else (⟨2, 4, 0, 1, 3⟩, 10))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨4, 0, 2, 1, 3⟩, 8) else (⟨0, 4, 1, 2, 3⟩, 6)))) else (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 3, 2, 4, 1⟩, 9) else (⟨0, 2, 3, 4, 1⟩, 6))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 4, 3, 2, 1⟩, 6) else (⟨0, 2, 4, 1, 3⟩, 2))))))) else (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 0, 3, 4⟩, 8)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨2, 3, 1, 4, 0⟩, 11) else (⟨2, 1, 3, 0, 4⟩, 8)) else (if g.de then (⟨2, 3, 1, 4, 0⟩, 10) else (⟨1, 2, 0, 3, 4⟩, 6))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨2, 4, 1, 3, 0⟩, 11) else (⟨2, 1, 4, 0, 3⟩, 8))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨2, 4, 1, 3, 0⟩, 10) else (⟨1, 2, 0, 4, 3⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 1, 3, 4⟩, 4)) else (if g.de then (⟨2, 3, 4, 0, 1⟩, 8) else (⟨2, 0, 1, 3, 4⟩, 3))) else (if g.ce then (if g.de then (⟨2, 4, 3, 0, 1⟩, 8) else (⟨2, 0, 1, 4, 3⟩, 3)) else (if g.de then (⟨2, 3, 4, 0, 1⟩, 7) else (⟨2, 0, 1, 3, 4⟩, 2)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 1, 3, 4, 0⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 3, 0, 4⟩, 10))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 4, 0, 3⟩, 10)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2, 3, 4⟩, 7)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 3, 1, 0, 4⟩, 8)) else (if g.de then (⟨3, 2, 0, 1, 4⟩, 8) else (⟨2, 3, 1, 0, 4⟩, 6))) else (if g.ce then (if g.de then (⟨2, 3, 4, 1, 0⟩, 10) else (⟨2, 1, 3, 0, 4⟩, 7)) else (if g.de then (⟨3, 0, 2, 1, 4⟩, 7) else (⟨0, 1, 3, 2, 4⟩, 5))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 4, 1, 0, 3⟩, 8)) else (if g.de then (⟨2, 4, 3, 1, 0⟩, 10) else (⟨2, 1, 4, 0, 3⟩, 7))) else (if g.ce then (if g.de then (⟨4, 2, 0, 1, 3⟩, 8) else (⟨2, 4, 1, 0, 3⟩, 6)) else (if g.de then (⟨4, 0, 2, 1, 3⟩, 7) else (⟨0, 1, 4, 2, 3⟩, 5)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 3, 4, 1⟩, 3)) else (if g.de then (⟨2, 3, 4, 0, 1⟩, 6) else (⟨2, 0, 3, 1, 4⟩, 2))) else (if g.ce then (if g.de then (⟨2, 4, 3, 0, 1⟩, 6) else (⟨2, 0, 4, 1, 3⟩, 2)) else (if g.de then (⟨0, 3, 4, 2, 1⟩, 5) else (⟨0, 2, 1, 3, 4⟩, 1))))))))) else (if g.ad then (if g.ae then (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 3, 4, 2⟩, 11)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 4, 3⟩, 13)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 2, 4⟩, 10))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 13))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 4, 2, 3⟩, 10)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 0, 3, 4, 1⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 1, 4⟩, 10))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 4, 1, 3⟩, 10)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2, 3, 4⟩, 7)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 0, 1, 2⟩, 12)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 0, 1, 2⟩, 11))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 3, 0, 1, 2⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 3, 4, 2⟩, 9)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 0, 2, 1⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 0, 4, 1, 2⟩, 8))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 0, 2, 1⟩, 10)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 3, 1, 4, 2⟩, 6))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 3, 0, 2, 1⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 0, 1, 2⟩, 10))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 0, 3, 1, 2⟩, 8)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 4, 1, 3, 2⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 3, 4, 1⟩, 9)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 3, 2, 4, 1⟩, 6))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 4, 2, 3, 1⟩, 6)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 3, 4, 1, 2⟩, 2))))))) else (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 3, 0, 2, 4⟩, 8)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨3, 2, 1, 4, 0⟩, 11) else (⟨2, 3, 1, 0, 4⟩, 10)) else (if g.de then (⟨3, 1, 2, 0, 4⟩, 8) else (⟨1, 3, 0, 2, 4⟩, 6))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨3, 1, 2, 4, 0⟩, 11) else (⟨1, 3, 2, 0, 4⟩, 10))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 3, 4, 0, 2⟩, 10) else (⟨1, 0, 3, 2, 4⟩, 7)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 3, 0, 1, 4⟩, 8)) else (if g.de then (⟨3, 2, 1, 0, 4⟩, 8) else (⟨2, 3, 0, 1, 4⟩, 6))) else (if g.ce then (if g.de then (⟨2, 3, 4, 0, 1⟩, 10) else (⟨2, 0, 3, 1, 4⟩, 7)) else (if g.de then (⟨3, 1, 2, 0, 4⟩, 7) else (⟨0, 1, 2, 3, 4⟩, 5)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 1, 2, 0⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 1, 4, 0, 2⟩, 8))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 1, 2, 0⟩, 10)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 3, 0, 4, 2⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 2, 4, 0, 1⟩, 8)) else (if g.de then (⟨3, 0, 1, 2, 4⟩, 4) else (⟨3, 0, 1, 2, 4⟩, 3))) else (if g.ce then (if g.de then (⟨3, 4, 2, 0, 1⟩, 8) else (⟨3, 2, 4, 0, 1⟩, 7)) else (if g.de then (⟨3, 0, 1, 4, 2⟩, 3) else (⟨3, 0, 1, 2, 4⟩, 2))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 2, 1, 0⟩, 10)) else (if g.de then (⟨3, 4, 1, 0, 2⟩, 8) else (⟨3, 1, 4, 0, 2⟩, 7))) else (if g.ce then (if g.de then (⟨4, 3, 0, 1, 2⟩, 8) else (⟨4, 0, 3, 1, 2⟩, 7)) else (if g.de then (⟨3, 4, 1, 0, 2⟩, 6) else (⟨0, 1, 4, 3, 2⟩, 5)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 3, 0, 4, 1⟩, 6)) else (if g.de then (⟨3, 0, 2, 4, 1⟩, 3) else (⟨3, 0, 2, 1, 4⟩, 2))) else (if g.ce then (if g.de then (⟨3, 4, 2, 0, 1⟩, 6) else (⟨0, 2, 4, 3, 1⟩, 5)) else (if g.de then (⟨3, 0, 4, 1, 2⟩, 2) else (⟨0, 3, 1, 2, 4⟩, 1)))))))) else (if g.ae then (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 4, 0, 2, 3⟩, 8)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨4, 1, 2, 3, 0⟩, 11) else (⟨1, 4, 2, 0, 3⟩, 10)) else (if g.de then (⟨1, 4, 3, 0, 2⟩, 10) else (⟨1, 0, 4, 2, 3⟩, 7))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨4, 2, 1, 3, 0⟩, 11) else (⟨2, 4, 1, 0, 3⟩, 10))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨4, 1, 2, 0, 3⟩, 8) else (⟨1, 4, 0, 2, 3⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 4, 0, 1, 3⟩, 8)) else (if g.de then (⟨2, 4, 3, 0, 1⟩, 10) else (⟨2, 0, 4, 1, 3⟩, 7))) else (if g.ce then (if g.de then (⟨4, 2, 1, 0, 3⟩, 8) else (⟨2, 4, 0, 1, 3⟩, 6)) else (if g.de then (⟨4, 1, 2, 0, 3⟩, 7) else (⟨0, 1, 2, 4, 3⟩, 5)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 3, 1, 2, 0⟩, 11)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 1, 0, 2⟩, 10))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 1, 3, 0, 2⟩, 8)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 4, 0, 3, 2⟩, 6)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨3, 4, 2, 0, 1⟩, 10)) else (if g.de then (⟨3, 4, 0, 1, 2⟩, 8) else (⟨3, 0, 4, 1, 2⟩, 7))) else (if g.ce then (if g.de then (⟨4, 3, 1, 0, 2⟩, 8) else (⟨4, 1, 3, 0, 2⟩, 7)) else (if g.de then (⟨3, 4, 0, 1, 2⟩, 6) else (⟨0, 1, 3, 4, 2⟩, 5))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨4, 2, 3, 0, 1⟩, 8)) else (if g.de then (⟨4, 3, 2, 0, 1⟩, 8) else (⟨4, 2, 3, 0, 1⟩, 7))) else (if g.ce then (if g.de then (⟨4, 0, 1, 2, 3⟩, 4) else (⟨4, 0, 1, 2, 3⟩, 3)) else (if g.de then (⟨4, 0, 1, 3, 2⟩, 3) else (⟨4, 0, 1, 2, 3⟩, 2)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 4, 0, 3, 1⟩, 6)) else (if g.de then (⟨3, 4, 0, 2, 1⟩, 6) else (⟨0, 2, 3, 4, 1⟩, 5))) else (if g.ce then (if g.de then (⟨4, 0, 2, 3, 1⟩, 3) else (⟨4, 0, 2, 1, 3⟩, 2)) else (if g.de then (⟨4, 0, 3, 1, 2⟩, 2) else (⟨0, 4, 1, 2, 3⟩, 1))))))) else (if g.bc then (if g.bd then (if g.be then (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 3, 4, 0⟩, 3)))) else (if g.cd then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.ce then (if g.de then (⟨1, 4, 2, 3, 0⟩, 9) else (⟨1, 2, 4, 3, 0⟩, 6)) else (if g.de then (⟨1, 3, 4, 2, 0⟩, 6) else (⟨1, 2, 3, 0, 4⟩, 2))))) else (if g.be then (if g.cd then (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 3, 2, 4, 0⟩, 9) else (⟨1, 2, 3, 4, 0⟩, 6))) else (if g.ce then (⟨0, 1, 2, 3, 4⟩, 0) else (if g.de then (⟨1, 4, 3, 2, 0⟩, 6) else (⟨1, 2, 4, 0, 3⟩, 2)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 1, 3, 4, 0⟩, 3)) else (if g.de then (⟨2, 3, 4, 1, 0⟩, 6) else (⟨2, 1, 3, 0, 4⟩, 2))) else (if g.ce then (if g.de then (⟨2, 4, 3, 1, 0⟩, 6) else (⟨2, 1, 4, 0, 3⟩, 2)) else (if g.de then (⟨1, 3, 4, 2, 0⟩, 5) else (⟨1, 2, 0, 3, 4⟩, 1)))))) else (if g.bd then (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 2, 3, 4, 0⟩, 9)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 3, 2, 4, 0⟩, 6))) else (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 4, 2, 3, 0⟩, 6)) else (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 3, 4, 0, 2⟩, 2)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 3, 1, 4, 0⟩, 6)) else (if g.de then (⟨3, 1, 2, 4, 0⟩, 3) else (⟨3, 1, 2, 0, 4⟩, 2))) else (if g.ce then (if g.de then (⟨3, 4, 2, 1, 0⟩, 6) else (⟨1, 2, 4, 3, 0⟩, 5)) else (if g.de then (⟨3, 1, 4, 0, 2⟩, 2) else (⟨1, 3, 0, 2, 4⟩, 1))))) else (if g.be then (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 4, 1, 3, 0⟩, 6)) else (if g.de then (⟨3, 4, 1, 2, 0⟩, 6) else (⟨1, 2, 3, 4, 0⟩, 5))) else (if g.ce then (if g.de then (⟨4, 1, 2, 3, 0⟩, 3) else (⟨4, 1, 2, 0, 3⟩, 2)) else (if g.de then (⟨4, 1, 3, 0, 2⟩, 2) else (⟨1, 4, 0, 2, 3⟩, 1)))) else (if g.cd then (if g.ce then (if g.de then (⟨0, 1, 2, 3, 4⟩, 0) else (⟨2, 3, 4, 0, 1⟩, 2)) else (if g.de then (⟨3, 2, 4, 0, 1⟩, 2) else (⟨2, 3, 0, 1, 4⟩, 1))) else (if g.ce then (if g.de then (⟨4, 2, 3, 0, 1⟩, 2) else (⟨2, 4, 0, 1, 3⟩, 1)) else (if g.de then (⟨3, 4, 0, 1, 2⟩, 1) else (⟨0, 1, 2, 3, 4⟩, 0)))))))))))

private def symEval (F : G5 → ℤ) (g : G5) : ℤ :=
  (allPerms5.map (fun p => F (permG5 p g))).sum

/-- The 10-bit adjacency pattern of a 5-tuple `v : Fin 5 → V` in `G`. -/
private def mask5 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 5 → V) : G5 :=
  ⟨decide (G.Adj (v 0) (v 1)), decide (G.Adj (v 0) (v 2)), decide (G.Adj (v 0) (v 3)),
   decide (G.Adj (v 0) (v 4)), decide (G.Adj (v 1) (v 2)), decide (G.Adj (v 1) (v 3)),
   decide (G.Adj (v 1) (v 4)), decide (G.Adj (v 2) (v 3)), decide (G.Adj (v 2) (v 4)),
   decide (G.Adj (v 3) (v 4))⟩

private lemma edge5_mask5 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 5 → V) (i j : Fin 5) :
    edge5 (mask5 G v) i j = decide (G.Adj (v i) (v j)) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [edge5, mask5] <;>
    first
    | rfl
    | exact (decide_eq_false (G.loopless.irrefl _)).symm
    | exact decide_eq_decide.mpr (G.adj_comm _ _)

private lemma mask5_comp {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 5 → V) (p : Perm5) :
    permG5 p (mask5 G v) = mask5 G (v ∘ p.apply) := by
  simp only [permG5, edge5_mask5]
  rfl

private lemma isTF5_mask5 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (v : Fin 5 → V) :
    isTF5 (mask5 G v) = true := by
  have hno : ∀ i j k : Fin 5,
      (!(decide (G.Adj (v i) (v j)) && decide (G.Adj (v i) (v k)) &&
        decide (G.Adj (v j) (v k)))) = true := by
    intro i j k
    by_cases h1 : G.Adj (v i) (v j) <;> by_cases h2 : G.Adj (v i) (v k) <;>
      by_cases h3 : G.Adj (v j) (v k)
    · exact (not_adj_of_cliqueFree_three hTF h1 h3 h2).elim
    all_goals simp [h1, h2, h3]
  unfold isTF5 mask5
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hno 0 1 2, hno 0 1 3⟩, hno 0 1 4⟩, hno 0 2 3⟩, hno 0 2 4⟩,
    hno 0 3 4⟩, hno 1 2 3⟩, hno 1 2 4⟩, hno 1 3 4⟩, hno 2 3 4⟩

private lemma allPerms5_nodup : allPerms5.Nodup := by decide +kernel
private lemma allPerms5_length : allPerms5.length = 120 := by decide +kernel
private lemma allPerms5_isBij : ∀ p ∈ allPerms5, p.isBij = true := by decide +kernel

private lemma toCanon_ok :
    ∀ ab ac ad ae bc bd be cd ce de : Bool,
      let g : G5 := ⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩
      isTF5 g = true →
      let info := toCanonInfo g
      info.1.isBij = true ∧ info.2 < 14 ∧ permG5 info.1 g = canonG5 info.2 := by
  decide +kernel

private lemma perm5_apply_inj (p : Perm5) (hp : p.isBij = true) : Function.Injective p.apply := by
  rcases p with ⟨p0, p1, p2, p3, p4⟩
  simp only [Perm5.isBij, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Perm5.apply] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h34 | exact absurd hij.symm h34

private lemma perm5_apply_bij_of_isBij (p : Perm5) (hp : p.isBij = true) : Function.Bijective p.apply :=
  (Finite.injective_iff_bijective).mp (perm5_apply_inj p hp)

private lemma Perm5.ofEquiv_apply (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (Perm5.ofEquiv σ).apply i = σ i := by
  fin_cases i <;> rfl

private lemma Perm5.ofEquiv_inj : Function.Injective Perm5.ofEquiv := by
  intro σ τ h
  apply Equiv.ext; intro i
  have h1 := congrArg (fun p => p.apply i) h
  simpa only [Perm5.ofEquiv_apply] using h1

private lemma perm5_ext {p q : Perm5} (h : ∀ i : Fin 5, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Perm5.apply] at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl

private lemma allPerms5_toFinset_eq_image :
    allPerms5.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 5))).image Perm5.ofEquiv := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hbij := perm5_apply_bij_of_isBij p (allPerms5_isBij p (List.mem_toFinset.mp hp))
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.apply hbij, Finset.mem_univ _, ?_⟩
    apply perm5_ext; intro i
    simp [Perm5.ofEquiv_apply]
  · rw [Finset.card_image_of_injective _ Perm5.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup allPerms5_nodup, allPerms5_length]
    decide

private lemma symEval_eq_sum_equiv (F : G5 → ℤ) (g : G5) :
    symEval F g = ∑ σ : Equiv.Perm (Fin 5), F (permG5 (Perm5.ofEquiv σ) g) := by
  dsimp [symEval]
  rw [← List.sum_toFinset _ allPerms5_nodup, allPerms5_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => Perm5.ofEquiv_inj h)]

private lemma symEval_permMask {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : G5 → ℤ) (v : Fin 5 → V) (q : Perm5) (hq : q.isBij = true) :
    symEval F (permG5 q (mask5 G v)) = symEval F (mask5 G v) := by
  rw [symEval_eq_sum_equiv, symEval_eq_sum_equiv]
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective q.apply (perm5_apply_bij_of_isBij q hq)
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [mask5_comp, mask5_comp, mask5_comp]
  exact congrArg (fun f => F (mask5 G f)) (funext fun i => by
    simp only [Function.comp_apply, Perm5.ofEquiv_apply]; rfl)

private lemma sum_symEval {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : G5 → ℤ) :
    (∑ v : Fin 5 → V, symEval F (mask5 G v)) = 120 * ∑ v : Fin 5 → V, F (mask5 G v) := by
  simp_rw [symEval_eq_sum_equiv]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin 5),
      (∑ v : Fin 5 → V, F (permG5 (Perm5.ofEquiv σ) (mask5 G v))) =
        ∑ v : Fin 5 → V, F (mask5 G v) := by
    intro σ
    let eFun : (Fin 5 → V) ≃ (Fin 5 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
    refine Fintype.sum_equiv eFun _ _ (fun v => ?_)
    rw [mask5_comp]
    exact congrArg (fun f => F (mask5 G f)) (funext fun i => by
      simp only [Function.comp_apply, Perm5.ofEquiv_apply, eFun, Equiv.arrowCongr_apply,
        Equiv.refl_apply, Equiv.symm_symm])
  simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  norm_num

/-- Master finite-`n` 5-vertex with-replacement flag algebra refutation theorem. -/
private theorem flag5_refute {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (F : G5 → ℤ)
    (hsum_nn : 0 ≤ ∑ v : Fin 5 → V, F (mask5 G v))
    (hcanon_neg : ∀ k : Fin 14, symEval F (canonG5 k.val) < 0) : False := by
  have hne : (Finset.univ : Finset (Fin 5 → V)).Nonempty := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by simpa using hn)
    exact ⟨fun _ => v0, Finset.mem_univ _⟩
  have hlt : (∑ v : Fin 5 → V, symEval F (mask5 G v)) < ∑ _v : Fin 5 → V, (0 : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro v _
    have htf := isTF5_mask5 G hTF v
    have hok := toCanon_ok (mask5 G v).ab (mask5 G v).ac (mask5 G v).ad (mask5 G v).ae
      (mask5 G v).bc (mask5 G v).bd (mask5 G v).be (mask5 G v).cd (mask5 G v).ce
      (mask5 G v).de htf
    rcases hok with ⟨hq_bij, hk_lt, hperm_eq⟩
    have hsym := symEval_permMask G F v (toCanonInfo (mask5 G v)).1 hq_bij
    rw [← hsym, hperm_eq]
    exact hcanon_neg ⟨(toCanonInfo (mask5 G v)).2, hk_lt⟩
  simp only [Finset.sum_const_zero] at hlt
  rw [sum_symEval] at hlt
  linarith

/- ## Section 4: Reusable 5-vertex flag term definitions and non-negativity lemmas -/

private def flag1 (ab ac bc : Bool) : Nat :=
  if ab && ac then 3 else if (ab || ac) && bc then 4 else if ab || ac then 1 else if bc then 2 else 0

private def k2i1 (a b c : Bool) : Nat :=
  match a, b, c with
  | false, false, false => 0 | true, false, false => 1 | false, true, false => 2
  | false, false, true => 3 | true, false, true => 4 | _, _, _ => 5

private def i3idx (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private def b2 (a b : Bool) : Nat :=
  match a, b with | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 3

private def b3 (a b : Bool) : Nat :=
  match a, b with | false, false => 0 | false, true => 1 | _, _ => 2

private def mkG5 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d e : V) : G5 :=
  ⟨decide (G.Adj a b), decide (G.Adj a c), decide (G.Adj a d), decide (G.Adj a e),
   decide (G.Adj b c), decide (G.Adj b d), decide (G.Adj b e),
   decide (G.Adj c d), decide (G.Adj c e), decide (G.Adj d e)⟩

private lemma sum_fin5_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : G5 → ℤ) :
    (∑ v : Fin 5 → V, F (mask5 G v)) =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, F (mkG5 G a b c d e) := by
  let e5 : (Fin 5 → V) ≃ V × V × V × V × V :=
    { toFun := fun v => (v 0, v 1, v 2, v 3, v 4),
       invFun := fun t i => match i.val with
         | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | _ => t.2.2.2.2,
       left_inv := fun v => by funext i; fin_cases i <;> rfl,
       right_inv := fun ⟨a, b, c, d, e⟩ => rfl }
  rw [Fintype.sum_equiv e5 (fun v => F (mask5 G v))
    (fun t => F (mkG5 G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

/-- Edge density term `den * ab - 2 * num`: non-negative when `num * n^2 ≤ den * e`. -/
private def term_e_ge (num den : ℤ) (g : G5) : ℤ :=
  if g.ab then den - 2 * num else -(2 * num)

private lemma sum_term_e_ge_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (num den : ℤ)
    (h : num * (Fintype.card V : ℤ) ^ 2 ≤ den * (G.edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, term_e_ge num den (mask5 G v) := by
  rw [sum_fin5_eq]
  set n := Fintype.card V
  have hinner : ∀ a b : V,
      (∑ _c : V, ∑ _d : V, ∑ _e : V, term_e_ge num den (mkG5 G a b _c _d _e)) =
        (n : ℤ) ^ 3 * (if G.Adj a b then den - 2 * num else -(2 * num)) := by
    intro a b
    simp only [term_e_ge, mkG5, decide_eq_true_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [n]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  apply mul_nonneg (by positivity)
  have hsum_ab : (∑ a : V, ∑ b : V, if G.Adj a b then (1 : ℤ) else 0) =
      2 * (G.edgeSet.ncard : ℤ) := by
    classical
    have h2 := two_mul_edgeSet_ncard G
    have h1 : ∀ a : V, (∑ b : V, if G.Adj a b then (1 : ℤ) else 0) =
        ((G.neighborSet a).ncard : ℤ) := by
      intro a
      rw [ncard_neighborSet_eq_card_filter G a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [h1]
    have : (∑ a : V, ((G.neighborSet a).ncard : ℤ)) =
        ((∑ a : V, (G.neighborSet a).ncard : ℕ) : ℤ) := by simp
    rw [this, ← h2]; push_cast; ring
  have hrew : (∑ a : V, ∑ b : V, if G.Adj a b then den - 2 * num else -(2 * num)) =
      den * (∑ a : V, ∑ b : V, if G.Adj a b then (1 : ℤ) else 0) - 2 * num * (n : ℤ) ^ 2 := by
    have : ∀ a b : V, (if G.Adj a b then den - 2 * num else -(2 * num)) =
        den * (if G.Adj a b then (1 : ℤ) else 0) - 2 * num := by
      intro a b; split_ifs <;> ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    dsimp [n]; ring
  rw [hrew, hsum_ab]; linarith

/-- Helper: `∑ e, (if G.Adj a e ∨ G.Adj b e then -1 else 1) = n - 2 * |N(a) ∪ N(b)|`. -/
lemma sum_caseB_factor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    (∑ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1)) =
      (Fintype.card V : ℤ) - 2 * ((G.neighborSet a ∪ G.neighborSet b).ncard : ℤ) := by
  classical
  have hU : (G.neighborSet a ∪ G.neighborSet b).ncard =
      #((Finset.univ : Finset V).filter (fun e => G.Adj a e ∨ G.Adj b e)) := by
    have : G.neighborSet a ∪ G.neighborSet b =
        (((Finset.univ : Finset V).filter (fun e => G.Adj a e ∨ G.Adj b e) : Finset V) : Set V) := by
      ext e; simp [SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  rw [hU]
  have h1 : ∀ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1) =
      1 - 2 * (if G.Adj a e ∨ G.Adj b e then (1 : ℤ) else 0) := by
    intro e
    by_cases h1 : G.Adj a e <;> by_cases h2 : G.Adj b e <;> simp [h1, h2]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Helper: `∑ e, (if G.Adj a e then -3 else 2) = 2 * n - 5 * d(a)`. -/
lemma sum_deg25_factor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) :
    (∑ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2)) =
      2 * (Fintype.card V : ℤ) - 5 * ((G.neighborSet a).ncard : ℤ) := by
  classical
  rw [ncard_neighborSet_eq_card_filter G a]
  have h1 : ∀ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2) =
      2 - 5 * (if G.Adj a e then (1 : ℤ) else 0) := by
    intro e; by_cases h : G.Adj a e <;> simp [h]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Case B linear term on non-edge `(a, b)` with 4-vertex pattern `(ac, ad, bc, bd, cd)`. -/
private def term_cb (pac pad pbc pbd pcd : Bool) (g : G5) : ℤ :=
  if !g.ab && g.ac == pac && g.ad == pad && g.bc == pbc && g.bd == pbd && g.cd == pcd then
    if g.ae || g.be then -1 else 1
  else 0

private lemma sum_term_cb_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (pac pad pbc pbd pcd : Bool) :
    0 ≤ ∑ v : Fin 5 → V, term_cb pac pad pbc pbd pcd (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro d _
  dsimp [term_cb, mkG5]
  by_cases hcond : (!decide (G.Adj a b) && (decide (G.Adj a c) == pac) &&
      (decide (G.Adj a d) == pad) && (decide (G.Adj b c) == pbc) &&
      (decide (G.Adj b d) == pbd) && (decide (G.Adj c d) == pcd)) = true
  · simp only [hcond, ↓reduceIte]
    have hnab : ¬ G.Adj a b := by
      have : (!decide (G.Adj a b)) = true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1.1
      simpa using this
    rw [sum_caseB_factor G a b]
    have := hB a b hnab; omega
  · simp [hcond]

/-- Minimum-degree linear term `(den * ae - num)` with 4-vertex pattern on `(a, b, c, d)`. -/
private def term_mindeg (pab pac pad pbc pbd pcd : Bool) (num den : ℤ) (g : G5) : ℤ :=
  if g.ab == pab && g.ac == pac && g.ad == pad && g.bc == pbc && g.bd == pbd && g.cd == pcd then
    if g.ae then den - num else -num
  else 0

private lemma sum_term_mindeg_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (num den : ℤ)
    (hmin : ∀ a : V, num * (Fintype.card V : ℤ) ≤ den * ((G.neighborSet a).ncard : ℤ))
    (pab pac pad pbc pbd pcd : Bool) :
    0 ≤ ∑ v : Fin 5 → V, term_mindeg pab pac pad pbc pbd pcd num den (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro d _
  dsimp [term_mindeg, mkG5]
  by_cases hcond : ((decide (G.Adj a b) == pab) && (decide (G.Adj a c) == pac) &&
      (decide (G.Adj a d) == pad) && (decide (G.Adj b c) == pbc) &&
      (decide (G.Adj b d) == pbd) && (decide (G.Adj c d) == pcd)) = true
  · simp only [hcond, ↓reduceIte]
    classical
    have h1 : ∀ e : V, (if decide (G.Adj a e) then den - num else -num) =
        den * (if G.Adj a e then (1 : ℤ) else 0) - num := by
      intro e; by_cases h : G.Adj a e <;> simp [h]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← ncard_neighborSet_eq_card_filter G a]
    linarith [hmin a]
  · simp [hcond]

/-- Complement-neighborhood `R_{a,b}` term weighted by 3-vertex flag `fe = b2 ae be`. -/
private def term_Rab (fe : Nat) (g : G5) : ℤ :=
  if !g.ab && b2 g.ae g.be == fe && !(g.ac || g.bc) && !(g.ad || g.bd) then
    if g.cd then 21 else -4
  else 0

private lemma sum_term_Rab_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hRab : ∀ u w : V, ¬ G.Adj u w →
      2 * (Fintype.card V - (G.neighborSet u ∪ G.neighborSet w).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet w))).edgeSet.ncard)
    (fe : Nat) :
    0 ≤ ∑ v : Fin 5 → V, term_Rab fe (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  rw [Finset.sum_comm]
  have hswap : (∑ d : V, ∑ c : V, ∑ e : V, term_Rab fe (mkG5 G a b c d e)) =
      ∑ e : V, ∑ c : V, ∑ d : V, term_Rab fe (mkG5 G a b c d e) := by
    calc (∑ d : V, ∑ c : V, ∑ e : V, term_Rab fe (mkG5 G a b c d e))
        = ∑ d : V, ∑ e : V, ∑ c : V, term_Rab fe (mkG5 G a b c d e) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e : V, ∑ d : V, ∑ c : V, term_Rab fe (mkG5 G a b c d e) := Finset.sum_comm
      _ = ∑ e : V, ∑ c : V, ∑ d : V, term_Rab fe (mkG5 G a b c d e) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  apply Finset.sum_nonneg; intro e _
  by_cases hcond : (!decide (G.Adj a b) && (b2 (decide (G.Adj a e)) (decide (G.Adj b e)) == fe)) = true
  · have hnab : ¬ G.Adj a b := by
      have : (!decide (G.Adj a b)) = true := (Bool.and_eq_true _ _).mp hcond |>.1
      simpa using this
    let Uf : Finset V := (Finset.univ : Finset V).filter (fun z => G.Adj a z ∨ G.Adj b z)
    let R : Finset V := (Finset.univ : Finset V) \ Uf
    have hR_set : (R : Set V) = Set.univ \ (G.neighborSet a ∪ G.neighborSet b) := by
      ext z; simp [R, Uf, SimpleGraph.mem_neighborSet]
    have hR_card : #R = Fintype.card V - (G.neighborSet a ∪ G.neighborSet b).ncard := by
      have hU : (G.neighborSet a ∪ G.neighborSet b).ncard = #Uf := by
        have : G.neighborSet a ∪ G.neighborSet b = (Uf : Set V) := by
          ext z; simp [Uf, SimpleGraph.mem_neighborSet]
        rw [this, Set.ncard_coe_finset]
      dsimp [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ Uf), Finset.card_univ, hU]
    have hmemR : ∀ z : V, z ∈ R ↔ ¬ G.Adj a z ∧ ¬ G.Adj b z := by
      intro z; simp [R, Uf, not_or]
    have hrew : (∑ c : V, ∑ d : V, term_Rab fe (mkG5 G a b c d e)) =
        25 * ((2 * (G.induce (R : Set V)).edgeSet.ncard : ℕ) : ℤ) - 4 * ((#R : ℤ) ^ 2) := by
      rw [two_mul_induce_edgeSet_ncard G R]
      have h1 : ∀ c d : V, term_Rab fe (mkG5 G a b c d e) =
          if c ∈ R ∧ d ∈ R then (25 * (if G.Adj c d then (1 : ℤ) else 0) - 4) else 0 := by
        intro c d
        dsimp [term_Rab, mkG5]
        have hcond_s : ((!decide (G.Adj a b) && (b2 (decide (G.Adj a e)) (decide (G.Adj b e)) == fe)) &&
            !(decide (G.Adj a c) || decide (G.Adj b c)) && !(decide (G.Adj a d) || decide (G.Adj b d))) =
            (!(decide (G.Adj a c) || decide (G.Adj b c)) && !(decide (G.Adj a d) || decide (G.Adj b d))) := by
          rw [hcond, Bool.true_and]
        rw [hcond_s]
        by_cases hc : c ∈ R <;> by_cases hd : d ∈ R
        · have hc' : (!(decide (G.Adj a c) || decide (G.Adj b c))) = true := by
            have h := (hmemR c).mp hc
            rw [decide_eq_false h.1, decide_eq_false h.2]; rfl
          have hd' : (!(decide (G.Adj a d) || decide (G.Adj b d))) = true := by
            have h := (hmemR d).mp hd
            rw [decide_eq_false h.1, decide_eq_false h.2]; rfl
          rw [hc', hd', Bool.and_self, if_pos rfl]
          rw [if_pos (show c ∈ R ∧ d ∈ R from ⟨hc, hd⟩)]
          by_cases hcd : G.Adj c d
          · rw [decide_eq_true hcd, if_pos rfl, if_pos hcd]; ring
          · rw [decide_eq_false hcd, if_neg (by decide), if_neg hcd]; ring
        · have hd' : (!(decide (G.Adj a d) || decide (G.Adj b d))) = false := by
            by_cases h1 : G.Adj a d
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b d
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · exact absurd ((hmemR d).mpr ⟨h1, h2⟩) hd
          rw [hd', Bool.and_false, if_neg (by decide), if_neg (fun h => hd h.2)]
        · have hc' : (!(decide (G.Adj a c) || decide (G.Adj b c))) = false := by
            by_cases h1 : G.Adj a c
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b c
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · exact absurd ((hmemR c).mpr ⟨h1, h2⟩) hc
          rw [hc', Bool.false_and, if_neg (by decide), if_neg (fun h => hc h.1)]
        · have hc' : (!(decide (G.Adj a c) || decide (G.Adj b c))) = false := by
            by_cases h1 : G.Adj a c
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b c
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · exact absurd ((hmemR c).mpr ⟨h1, h2⟩) hc
          rw [hc', Bool.false_and, if_neg (by decide), if_neg (fun h => hc h.1)]
      simp_rw [h1]
      have hsub : (∑ c : V, ∑ d : V, if c ∈ R ∧ d ∈ R then (25 * (if G.Adj c d then (1 : ℤ) else 0) - 4) else 0) =
          ∑ c ∈ R, ∑ d ∈ R, (25 * (if G.Adj c d then (1 : ℤ) else 0) - 4) := by
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · apply Finset.sum_congr rfl; intro c hc
          rw [← Finset.sum_subset (Finset.subset_univ R)]
          · apply Finset.sum_congr rfl; intro d hd; simp [hc, hd]
          · intro d _ hd; simp [hd]
        · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [hc]
      rw [hsub]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sum, Finset.mul_sum]; ring
    rw [hrew, hR_set, hR_card]
    have hlt := hRab a b hnab
    have hlt_z : 2 * ((Fintype.card V - (G.neighborSet a ∪ G.neighborSet b).ncard : ℕ) : ℤ) ^ 2 <
        25 * ((G.induce (Set.univ \ (G.neighborSet a ∪ G.neighborSet b))).edgeSet.ncard : ℤ) := by
      exact_mod_cast hlt
    push_cast; linarith
  · have hz : ∀ c d : V, term_Rab fe (mkG5 G a b c d e) = 0 := by
      intro c d; dsimp [term_Rab, mkG5]
      have hfalse : ((!decide (G.Adj a b) && (b2 (decide (G.Adj a e)) (decide (G.Adj b e)) == fe)) &&
          !(decide (G.Adj a c) || decide (G.Adj b c)) && !(decide (G.Adj a d) || decide (G.Adj b d))) = false := by
        have : (!decide (G.Adj a b) && (b2 (decide (G.Adj a e)) (decide (G.Adj b e)) == fe)) = false := by
          cases h : (!decide (G.Adj a b) && (b2 (decide (G.Adj a e)) (decide (G.Adj b e)) == fe))
          · rfl
          · exact absurd h hcond
        simp [this]
      rw [hfalse, if_neg (by decide)]
    simp [hz]

/- ### SOS terms -/

private def term_sos_1v (w : Nat → ℤ) (g : G5) : ℤ :=
  w (flag1 g.ab g.ac g.bc) * w (flag1 g.ad g.ae g.de)

private lemma sum_term_sos_1v_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_1v w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  have hfact : (∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, term_sos_1v w (mkG5 G a b c d e)) =
      (∑ b : V, ∑ c : V, w (flag1 (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj b c)))) ^ 2 := by
    dsimp [term_sos_1v, mkG5]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hfact]; exact sq_nonneg _

private def term_sos_I3 (w : Nat → ℤ) (g : G5) : ℤ :=
  if !g.ab && !g.ac && !g.bc then
    w (i3idx g.ad g.bd g.cd) * w (i3idx g.ae g.be g.ce)
  else 0

private lemma sum_term_sos_I3_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_I3 w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  dsimp [term_sos_I3, mkG5]
  by_cases h : (!decide (G.Adj a b) && !decide (G.Adj a c) && !decide (G.Adj b c)) = true
  · simp only [h, ↓reduceIte]
    have hfact : (∑ d : V, ∑ e : V,
        w (i3idx (decide (G.Adj a d)) (decide (G.Adj b d)) (decide (G.Adj c d))) *
        w (i3idx (decide (G.Adj a e)) (decide (G.Adj b e)) (decide (G.Adj c e)))) =
        (∑ d : V, w (i3idx (decide (G.Adj a d)) (decide (G.Adj b d)) (decide (G.Adj c d)))) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact]; exact sq_nonneg _
  · simp [h]

private def term_sos_K2I1 (w : Nat → ℤ) (g : G5) : ℤ :=
  if g.ab && !g.ac && !g.bc then
    w (k2i1 g.ad g.bd g.cd) * w (k2i1 g.ae g.be g.ce)
  else 0

private lemma sum_term_sos_K2I1_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_K2I1 w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  dsimp [term_sos_K2I1, mkG5]
  by_cases h : (decide (G.Adj a b) && !decide (G.Adj a c) && !decide (G.Adj b c)) = true
  · simp only [h, ↓reduceIte]
    have hfact : (∑ d : V, ∑ e : V,
        w (k2i1 (decide (G.Adj a d)) (decide (G.Adj b d)) (decide (G.Adj c d))) *
        w (k2i1 (decide (G.Adj a e)) (decide (G.Adj b e)) (decide (G.Adj c e)))) =
        (∑ d : V, w (k2i1 (decide (G.Adj a d)) (decide (G.Adj b d)) (decide (G.Adj c d)))) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact]; exact sq_nonneg _
  · simp [h]

private def term_sos_caseB_loc (w : Nat → ℤ) (g : G5) : ℤ :=
  if !g.ab then (if g.ae || g.be then -1 else 1) * w (b2 g.ac g.bc) * w (b2 g.ad g.bd) else 0

private lemma sum_term_sos_caseB_loc_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_caseB_loc w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  dsimp [term_sos_caseB_loc, mkG5]
  by_cases h : (!decide (G.Adj a b)) = true
  · simp only [h, ↓reduceIte]
    have hnab : ¬ G.Adj a b := by simpa using h
    have hfact : (∑ c : V, ∑ d : V, ∑ e : V,
        (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1) *
          w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
          w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
        (∑ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1)) *
        (∑ c : V, w (b2 (decide (G.Adj a c)) (decide (G.Adj b c)))) ^ 2 := by
      have hinner : ∀ c d : V, (∑ e : V,
          (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1) *
            w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
          (∑ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1)) *
            (w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) := by
        intro c d
        have : ∀ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1) *
            w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b2 (decide (G.Adj a d)) (decide (G.Adj b d))) =
            (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1) *
            (w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact, sum_caseB_factor G a b]
    have := hB a b hnab
    exact mul_nonneg (by omega) (sq_nonneg _)
  · simp [h]

private def term_sos_deg25_ne (w : Nat → ℤ) (g : G5) : ℤ :=
  if !g.ab then (if g.ae then -3 else 2) * w (b2 g.ac g.bc) * w (b2 g.ad g.bd) else 0

private lemma sum_term_sos_deg25_ne_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ a : V, 5 * (G.neighborSet a).ncard < 2 * Fintype.card V)
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_deg25_ne w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  dsimp [term_sos_deg25_ne, mkG5]
  by_cases h : (!decide (G.Adj a b)) = true
  · simp only [h, ↓reduceIte]
    have hfact : (∑ c : V, ∑ d : V, ∑ e : V,
        (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
          w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
          w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
        (∑ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2)) *
        (∑ c : V, w (b2 (decide (G.Adj a c)) (decide (G.Adj b c)))) ^ 2 := by
      have hinner : ∀ c d : V, (∑ e : V,
          (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
          (∑ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2)) *
            (w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) := by
        intro c d
        have : ∀ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b2 (decide (G.Adj a d)) (decide (G.Adj b d))) =
            (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            (w (b2 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b2 (decide (G.Adj a d)) (decide (G.Adj b d)))) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact, sum_deg25_factor G a]
    have := hdeg a
    exact mul_nonneg (by omega) (sq_nonneg _)
  · simp [h]

private def term_sos_deg25_e (w : Nat → ℤ) (g : G5) : ℤ :=
  if g.ab then (if g.ae then -3 else 2) * w (b3 g.ac g.bc) * w (b3 g.ad g.bd) else 0

private lemma sum_term_sos_deg25_e_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ a : V, 5 * (G.neighborSet a).ncard < 2 * Fintype.card V)
    (w : Nat → ℤ) :
    0 ≤ ∑ v : Fin 5 → V, term_sos_deg25_e w (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  dsimp [term_sos_deg25_e, mkG5]
  by_cases h : decide (G.Adj a b) = true
  · simp only [h, ↓reduceIte]
    have hfact : (∑ c : V, ∑ d : V, ∑ e : V,
        (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
          w (b3 (decide (G.Adj a c)) (decide (G.Adj b c))) *
          w (b3 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
        (∑ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2)) *
        (∑ c : V, w (b3 (decide (G.Adj a c)) (decide (G.Adj b c)))) ^ 2 := by
      have hinner : ∀ c d : V, (∑ e : V,
          (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            w (b3 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b3 (decide (G.Adj a d)) (decide (G.Adj b d)))) =
          (∑ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2)) *
            (w (b3 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b3 (decide (G.Adj a d)) (decide (G.Adj b d)))) := by
        intro c d
        have : ∀ e : V, (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            w (b3 (decide (G.Adj a c)) (decide (G.Adj b c))) *
            w (b3 (decide (G.Adj a d)) (decide (G.Adj b d))) =
            (if decide (G.Adj a e) then (-3 : ℤ) else 2) *
            (w (b3 (decide (G.Adj a c)) (decide (G.Adj b c))) *
             w (b3 (decide (G.Adj a d)) (decide (G.Adj b d)))) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact, sum_deg25_factor G a]
    have := hdeg a
    exact mul_nonneg (by omega) (sq_nonneg _)
  · simp [h]

/- ## Section 5: Certificate FA1 (`500 * e < 83 * n^2` universally in Case B) -/

private def fa1_w_cbl1 (x : Nat) : ℤ := match x with | 1 => -10 | 2 => 10 | _ => 0
private def fa1_w_i3 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => 6 | 2 => 6 | 3 => -10 | 4 => 6 | 5 => -10 | 6 => -10 | _ => 2
private def fa1_w_k1 (x : Nat) : ℤ := match x with | 1 => 10 | 2 => -10 | _ => 0
private def fa1_w_1a (x : Nat) : ℤ := match x with | 0 => 6 | 1 => 1 | 2 => -10 | 3 => -2 | _ => -5
private def fa1_w_1b (x : Nat) : ℤ := match x with | 0 => -2 | 1 => 3 | 2 => -4 | 3 => -50 | _ => 27
private def fa1_w_k2 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => -1 | 2 => -1 | 3 => -50 | 4 => 9 | _ => 9
private def fa1_w_cbl2 (x : Nat) : ℤ := match x with | 1 => -10 | 2 => -10 | _ => 0
private def fa1_w_dne (x : Nat) : ℤ := match x with | 0 => -3 | 1 => 4 | 2 => -12 | _ => 20
private def fa1_w_de (x : Nat) : ℤ := match x with | 0 => -10 | 1 => 9 | _ => 3

private def certFA1 (g : G5) : ℤ :=
  864 * term_e_ge 83 500 g +
  259843 * term_cb false false false true false g +
  3020115 * term_cb false true true false true g +
  3853010 * term_cb false true true true false g +
  226612 * term_Rab 3 g +
  19356 * term_sos_caseB_loc fa1_w_cbl1 g +
  4633 * term_sos_I3 fa1_w_i3 g +
  48361 * term_sos_K2I1 fa1_w_k1 g +
  3881 * term_sos_1v fa1_w_1a g +
  383 * term_sos_1v fa1_w_1b g +
  727 * term_sos_K2I1 fa1_w_k2 g +
  7164 * term_sos_caseB_loc fa1_w_cbl2 g +
  107 * term_sos_deg25_ne fa1_w_dne g +
  2679 * term_sos_deg25_e fa1_w_de g

private lemma certFA1_neg : ∀ k : Fin 14, symEval certFA1 (canonG5 k.val) < 0 := by
  decide +kernel

/-- Universal Case B sharp upper edge ceiling: `500 * e < 83 * n^2` (`e < 0.166 n^2 < n^2 / 6`). -/
theorem caseB_edge_lt_83_500 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hRab : ∀ u w : V, ¬ G.Adj u w →
      2 * (Fintype.card V - (G.neighborSet u ∪ G.neighborSet w).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet w))).edgeSet.ncard) :
    500 * G.edgeSet.ncard < 83 * Fintype.card V ^ 2 := by
  by_contra hge; push Not at hge
  apply flag5_refute G hTF hn certFA1 _ certFA1_neg
  dsimp [certFA1]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := sum_term_e_ge_nonneg G 83 500 (by exact_mod_cast hge)
  have h1 := sum_term_cb_nonneg G hB false false false true false
  have h2 := sum_term_cb_nonneg G hB false true true false true
  have h3 := sum_term_cb_nonneg G hB false true true true false
  have h4 := sum_term_Rab_nonneg G hRab 3
  have h5 := sum_term_sos_caseB_loc_nonneg G hB fa1_w_cbl1
  have h6 := sum_term_sos_I3_nonneg G fa1_w_i3
  have h7 := sum_term_sos_K2I1_nonneg G fa1_w_k1
  have h8 := sum_term_sos_1v_nonneg G fa1_w_1a
  have h9 := sum_term_sos_1v_nonneg G fa1_w_1b
  have h10 := sum_term_sos_K2I1_nonneg G fa1_w_k2
  have h11 := sum_term_sos_caseB_loc_nonneg G hB fa1_w_cbl2
  have h12 := sum_term_sos_deg25_ne_nonneg G hdeg fa1_w_dne
  have h13 := sum_term_sos_deg25_e_nonneg G hdeg fa1_w_de
  linarith

/- ## Section 5b: Certificate FA2 (`∃ v, 200 * d(v) < 63 * n` universally in Case B) -/

private def fa2_w_k1 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => 10 | 2 => -10 | 3 => 0 | 4 => -10 | _ => 10
private def fa2_w_i3 (x : Nat) : ℤ := match x with | 0 => 3 | 1 => -4 | 2 => -4 | 3 => 7 | 4 => -4 | 5 => 7 | 6 => 7 | _ => -10
private def fa2_w_k2 (x : Nat) : ℤ := match x with | 0 => -5 | 1 => 9 | 2 => 9 | 3 => 10 | 4 => -8 | _ => -8
private def fa2_w_cbl (x : Nat) : ℤ := match x with | 1 => -10 | 2 => 10 | _ => 0
private def fa2_w_de1 (x : Nat) : ℤ := match x with | 0 => -10 | 1 => 4 | _ => 7
private def fa2_w_de2 (x : Nat) : ℤ := match x with | 0 => 2 | 1 => -10 | _ => 8

private def certFA2 (g : G5) : ℤ :=
  177352 * term_cb false false false true false g +
  170502 * term_cb false false false true true g +
  166521 * term_cb false false true true false g +
  103197 * term_cb false true true true false g +
  53 * term_mindeg false false false false false false 63 200 g +
  3390 * term_mindeg false false false false false true 63 200 g +
  2647 * term_mindeg false false false false true true 63 200 g +
  90 * term_mindeg true true true false false false 63 200 g +
  129 * term_sos_K2I1 fa2_w_k1 g +
  368 * term_sos_I3 fa2_w_i3 g +
  393 * term_sos_K2I1 fa2_w_k2 g +
  2066 * term_sos_caseB_loc fa2_w_cbl g +
  158 * term_sos_deg25_e fa2_w_de1 g +
  2546 * term_sos_deg25_e fa2_w_de2 g

private lemma certFA2_neg : ∀ k : Fin 14, symEval certFA2 (canonG5 k.val) < 0 := by
  decide +kernel

/-- Universal Case B sharp minimum-degree ceiling: `∃ v, 200 * d(v) < 63 * n` (`δ(G) < 0.315 n`,
eliminating the entire Clebsch band `63 / 200 ≤ δ(G) / n < 1 / 3`). -/
theorem caseB_min_deg_lt_63_200 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    ∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V := by
  by_contra hge; push Not at hge
  have h63z : ∀ v : V, (63 : ℤ) * (Fintype.card V : ℤ) ≤ 200 * ((G.neighborSet v).ncard : ℤ) :=
    fun v => by exact_mod_cast hge v
  apply flag5_refute G hTF hn certFA2 _ certFA2_neg
  dsimp [certFA2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := sum_term_cb_nonneg G hB false false false true false
  have h1 := sum_term_cb_nonneg G hB false false false true true
  have h2 := sum_term_cb_nonneg G hB false false true true false
  have h3 := sum_term_cb_nonneg G hB false true true true false
  have h4 := sum_term_mindeg_nonneg G 63 200 h63z false false false false false false
  have h5 := sum_term_mindeg_nonneg G 63 200 h63z false false false false false true
  have h6 := sum_term_mindeg_nonneg G 63 200 h63z false false false false true true
  have h7 := sum_term_mindeg_nonneg G 63 200 h63z true true true false false false
  have h8 := sum_term_sos_K2I1_nonneg G fa2_w_k1
  have h9 := sum_term_sos_I3_nonneg G fa2_w_i3
  have h10 := sum_term_sos_K2I1_nonneg G fa2_w_k2
  have h11 := sum_term_sos_caseB_loc_nonneg G hB fa2_w_cbl
  have h12 := sum_term_sos_deg25_e_nonneg G hdeg fa2_w_de1
  have h13 := sum_term_sos_deg25_e_nonneg G hdeg fa2_w_de2
  linarith

/- ## Section 5: Main reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 V _ G hTF hn12 _ _ _ _ _ _ h3col _ _ _ _ _ hwit _
  classical
  by_contra hno
  push Not at hno
  have hHG : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  obtain ⟨col, hGcol, h21, h10, hG_nbr2⟩ := exists_optimal_ordered_threeColoring G h3col
  obtain ⟨H, hGH, hHTF, hHcol, hHmax⟩ :=
    exists_maximal_threeColorable_triangleFree G hTF col hGcol
  have hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    have hG_gt := hHG V' hV'
    have hsub : (G.induce V').edgeSet ⊆ (H.induce V').edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
        exact hGH he
    have hle : (G.induce V').edgeSet.ncard ≤ (H.induce V').edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hH3col : H.Colorable 3 := ⟨SimpleGraph.Coloring.mk col (fun {u v} h => hHcol u v h)⟩
  have hαH : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => five_mul_indep_lt_two_mul_card H hHTF hHH I hI
  have h3eH : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard :=
    three_colorable_density_floor H hHH hH3col
  have h5eH : 5 * H.edgeSet.ncard < Fintype.card V ^ 2 :=
    five_mul_edges_lt_sq H hHTF hHH
  have hcompH : ∀ I : Set V, H.IsIndepSet I →
      2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (H.induce Iᶜ).edgeSet.ncard :=
    fun I hI => OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.indep_complement_edge_bound H hHH hαH I hI
  have hcoupH : ∀ I : Set V, H.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * H.edgeSet.ncard :=
    fun I hI => OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.indep_density_coupling H hHH hαH I hI
  have hbipH : ∀ S : Set V, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * Fintype.card V :=
    fun S hS => induced_bipartite_lt_four_fifths H hαH S hS
  have hH_nbr2 : ∀ v : V, col v = 2 →
      (∃ u : V, col u = 0 ∧ H.Adj u v) ∧ (∃ u : V, col u = 1 ∧ H.Adj u v) := by
    intro v hv
    obtain ⟨⟨u0, hu0, ha0⟩, ⟨u1, hu1, ha1⟩⟩ := hG_nbr2 v hv
    exact ⟨⟨u0, hu0, hGH ha0⟩, ⟨u1, hu1, hGH ha1⟩⟩
  have hpairH : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard :=
    fun i j hij => color_pair_edge_floor H col hHcol hHH hαH i j hij
  obtain ⟨hP2_lo, hP0_hi, hC5_hyp, h3part, hPet_hyp⟩ :=
    three_partite_hyperbola_cuts H hHTF col hHcol hHH hαH h21 h10
  dsimp only at hP2_lo hP0_hi hC5_hyp h3part hPet_hyp
  have hP_ne_set : ∀ c : Fin 3, ∃ v : V, col v = c := by
    intro c
    have hpos : 0 < ({v : V | col v = c} : Set V).ncard := by
      match c with
      | 0 => omega
      | 1 => omega
      | 2 => omega
    exact Set.nonempty_of_ncard_ne_zero (s := {v : V | col v = c}) hpos.ne'
  have hcherryH : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∑ u : V, if col u = i then (H.neighborSet u ∩ {v : V | col v = j}).ncard *
        (H.neighborSet u ∩ {v : V | col v = k}).ncard else 0) +
      (∑ w : V, if col w = j then (H.neighborSet w ∩ {v : V | col v = i}).ncard *
        (H.neighborSet w ∩ {v : V | col v = k}).ncard else 0) ≤
        ({v : V | col v = k} : Set V).ncard *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard :=
    fun i j k hij hik hjk => three_partite_cherry_bound H hHTF col hHcol i j k hij hik hjk
  have hnoAndH : ∀ (d : ℕ), 1 ≤ d → ¬ ∃ φ : V → Fin (3 * d - 1), ∀ u v : V, H.Adj u v →
      d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
      ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d :=
    fun d hd ⟨φ, hφ⟩ => not_hom_andrasfai H hHH
      (fun K hKTF hKH => five_mul_edges_lt_sq K hKTF hKH) d hd φ hφ
  have hC6H := exists_threeColored_induced_C6 H hHTF col hHcol hHmax hP_ne_set hHH
  have h13H : ∃ v : V, 3 * (H.neighborSet v).ncard ≤ Fintype.card V := by
    obtain ⟨w, _, _, _, _, hsum_le⟩ := hC6H
    by_contra hgt; push Not at hgt
    have hlt : 6 * Fintype.card V < 3 * ∑ i : Fin 6, (H.neighborSet (w i)).ncard := by
      rw [Finset.mul_sum]
      have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 6))) (by simp)
        (fun i _ => hgt (w i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      omega
    omega
  have hall_caseA : ∀ u w : V, u ≠ w → ¬ H.Adj u w →
      Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      let A := H.neighborSet u \ H.neighborSet w
      let B := H.neighborSet w \ H.neighborSet u
      50 * (H.neighborSet u ∩ H.neighborSet w).ncard < 11 * Fintype.card V ∧
      B.ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * (H.neighborSet u).ncard) * (H.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * (H.neighborSet w).ncard) * (H.induce (A ∪ B)).edgeSet.ncard := by
    intro u w huw hnuw hcov
    obtain ⟨hC, hAB1, hAB2, _, _, _, _⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.caseA_four_part_cuts H hHTF hHH hαH u w huw hnuw hcov
    exact ⟨hC, hAB1, hAB2⟩
  have hall_mono : ∀ u w : V, u ≠ w → col u = col w →
      Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      ∀ i j : Fin 3, i ≠ j → i ≠ col u → j ≠ col u →
        let U := H.neighborSet u ∪ H.neighborSet w
        let C' := H.neighborSet u ∩ H.neighborSet w
        let A' := H.neighborSet u \ H.neighborSet w
        let B' := H.neighborSet w \ H.neighborSet u
        let Ii := (U ∩ {v : V | col v = i}) ∪ (C' ∩ {v : V | col v = j})
        H.IsIndepSet Ii ∧ 5 * Ii.ncard < 2 * Fintype.card V ∧
        (U \ Ii).ncard * Fintype.card V ^ 2 <
          25 * (Fintype.card V - 2 * Ii.ncard) * (H.induce (A' ∪ B')).edgeSet.ncard :=
    fun u w huw hcol_uw hcov i j hij hiu hju =>
      mono_caseA_four_indep_cuts H hHTF col hHcol hHH hαH u w huw hcol_uw hcov i j hij hiu hju
  have hdegH : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V :=
    fun v => deg_lt_two_fifths_of_alpha H hHTF hαH v
  have hcap11 : ∀ u w : V, u ≠ w → ¬ H.Adj u w →
      Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard →
      50 * (H.neighborSet u ∩ H.neighborSet w).ncard < 11 * Fintype.card V :=
    fun u w hne hna hcov => (hall_caseA u w hne hna hcov).1
  by_cases hmono : ∃ u w : V, u ≠ w ∧ col u = col w ∧
      Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard
  · by_cases hbichrom : ∃ u w : V, col u ≠ col w ∧ ¬ H.Adj u w ∧
        Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard
    · obtain ⟨V', hV1, hV2⟩ := h4 V H col hHTF hHcol hHmax hn12 h3eH h5eH hαH hbipH
        h21 h10 hP2_lo hH_nbr2 hpairH hC5_hyp hPet_hyp hC6H hmono hbichrom hcap11
      exact absurd hV2 (not_le.mpr (hHH V' hV1))
    · push Not at hbichrom
      obtain ⟨V', hV1, hV2⟩ := h3 V H col hHTF hHcol hHmax hn12 h3eH h5eH hαH hbipH
        h21 h10 hP2_lo hH_nbr2 hpairH hC5_hyp hPet_hyp hC6H hbichrom hmono hcap11
      exact absurd hV2 (not_le.mpr (hHH V' hV1))
  · push Not at hmono
    have hmono_all : ∀ u w : V, col u = col w →
        2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V := by
      intro u w hcuw
      by_cases huw : u = w
      · subst huw; rw [Set.union_self]; have := hdegH u; omega
      · exact hmono u w huw hcuw
    by_cases hbichrom : ∃ u w : V, col u ≠ col w ∧ ¬ H.Adj u w ∧
        Fintype.card V ≤ 2 * (H.neighborSet u ∪ H.neighborSet w).ncard
    · obtain ⟨V', hV1, hV2⟩ := h2 V H col hHTF hHcol hHmax hn12 h3eH h5eH hαH hbipH
        h21 h10 hP2_lo hH_nbr2 hpairH hC5_hyp hPet_hyp hC6H hmono_all hbichrom hcap11
      exact absurd hV2 (not_le.mpr (hHH V' hV1))
    · push Not at hbichrom
      have hCaseB : ∀ u w : V, ¬ H.Adj u w →
          2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V := by
        intro u w hna
        by_cases hcuw : col u = col w
        · exact hmono_all u w hcuw
        · exact hbichrom u w hcuw hna
      have hRab : ∀ u w : V, ¬ H.Adj u w →
          2 * (Fintype.card V - (H.neighborSet u ∪ H.neighborSet w).ncard) ^ 2 <
            25 * (H.induce (Set.univ \ (H.neighborSet u ∪ H.neighborSet w))).edgeSet.ncard :=
        fun u w hna => complement_edge_lower_bound H (by omega) hHH _ (hCaseB u w hna).le
      have h83 : 500 * H.edgeSet.ncard < 83 * Fintype.card V ^ 2 :=
        caseB_edge_lt_83_500 H hHTF (by omega) hdegH hCaseB hRab
      have h63 : ∃ v : V, 200 * (H.neighborSet v).ncard < 63 * Fintype.card V :=
        caseB_min_deg_lt_63_200 H hHTF (by omega) hdegH hCaseB
      have hcb_up : ∀ v : V, 4 * (H.induce (Set.univ \ H.neighborSet v)).edgeSet.ncard <
          (Fintype.card V - 1 - (H.neighborSet v).ncard) *
            (Fintype.card V - 2 * (H.neighborSet v).ncard) :=
        fun v => caseB_complement_nbhd_upper H hHTF (by omega) hαH hCaseB v
      have hheavy : ∃ u w : V, H.Adj u w ∧
          Fintype.card V ≤ 2 * ((H.neighborSet u).ncard + (H.neighborSet w).ncard) := by
        obtain ⟨u0, w0, _, _, hcov0⟩ := hwit
        have hsubU : G.neighborSet u0 ∪ G.neighborSet w0 ⊆ H.neighborSet u0 ∪ H.neighborSet w0 := by
          intro z hz; rcases hz with h1 | h2
          · exact Or.inl (hGH h1)
          · exact Or.inr (hGH h2)
        have hcovH : Fintype.card V ≤ 2 * (H.neighborSet u0 ∪ H.neighborSet w0).ncard := by
          have := Set.ncard_le_ncard hsubU (Set.toFinite _)
          omega
        have hadjH : H.Adj u0 w0 := by
          by_contra hna; have := hCaseB u0 w0 hna; omega
        have hdisj : Disjoint (H.neighborSet u0) (H.neighborSet w0) := by
          rw [Set.disjoint_left]; intro z hzu hzw
          exact not_adj_of_cliqueFree_three hHTF hadjH hzw hzu
        have hcardU : (H.neighborSet u0 ∪ H.neighborSet w0).ncard =
            (H.neighborSet u0).ncard + (H.neighborSet w0).ncard :=
          Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        exact ⟨u0, w0, hadjH, by omega⟩
      obtain ⟨V', hV1, hV2⟩ := h1 V H col hHTF hHcol hHmax hn12 h3eH h5eH hαH hbipH
        h21 h10 hP2_lo hH_nbr2 hpairH hC5_hyp hPet_hyp hC6H hCaseB h83 h63 hheavy hcb_up
      exact absurd hV2 (not_le.mpr (hHH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1
