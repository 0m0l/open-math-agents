import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R1.H2

/-!
# Erdős 128, Case B (`δ(G) < n/3`, sub-half pairwise neighborhood unions):
# exact 5-vertex with-replacement flag algebra bounds and edge/triple stratification

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.H4` is the low minimum-degree Case B
core of Erdős 128: triangle-free graphs on `n ≥ 12` vertices with `0.0934 n^2 < e < 0.191 n^2`,
`11240 D + 931 n^3 < 14163 n e`, `5 α(G) < 2 n`, `∀ u ≁ w, 2 |N(u) ∪ N(w)| < n`, quadratic and
cubic walk-counting moment bounds, and `δ(G) < n / 3`.

Directly inside this reduction (all finite `n`, zero `sorry`, standard axioms only), we build an
exact finite-`n` 5-vertex with-replacement flag algebra engine (with zero `O(1/n)` error terms)
and prove:
1. **Pointwise complement-neighborhood lower bound**: for every non-adjacent pair `(u, w)`,
   `2 * (n - |N(u) ∪ N(w)|)^2 < 25 * e(G[V \ (N(u) ∪ N(w))])`.
2. **Pointwise Case B neighborhood-complement upper bound**: for every vertex `v`,
   `4 * e(G[V \ N(v)]) < (n - 1 - d(v)) * (n - 2 * d(v))` (sharp equality on Petersen & Clebsch).
3. **Sharp universal Case B edge ceiling (`FA1`)**: `500 * e < 83 * n^2` (`e < 0.166 n^2 < n^2/6`),
   eliminating the entire high-density band `0.166 n^2 ≤ e < 0.191 n^2`.
4. **Sub-half-edge Case B1 (`∀ u ~ v, 2 (d(u) + d(v)) ≤ n`)**: proves `2 D ≤ n e`,
   `8 e ≤ n^2` (`e ≤ 0.125 n^2`), and `2 (n - d(u) - d(v))^2 < 25 e(G[V \ (N(u) ∪ N(v))])`.
5. **Heavy-edge bipartite cuts**: for every edge `u ~ v` with `n < 2 (d(u) + d(v))`, proves both
   asymmetric bipartite cut bounds `n^2 d(v) < 25 e(G[N(u) ∪ N(v)]) (n - 2 d(u))` and symmetric.
6. **Triple-sub-half Case B3 edge ceiling (`FA3`)**: if every independent triple `(a, b, c)`
   satisfies `2 |N(a) ∪ N(b) ∪ N(c)| < n`, proves `8 * e < n^2` (`e < 0.125 n^2`).
7. **All-edges-heavy edge floor (`FA4`)**: if every edge `u ~ v` satisfies `n ≤ 2 (d(u) + d(v))`,
   proves `57 * n^2 < 500 * e` (`e > 0.114 n^2`, raising the floor from `0.0934 n^2`).

The remaining tightened core is split into four disjoint structural leaves (after closing both the
high-density band `0.166 n^2 ≤ e < 0.191 n^2` via `FA1` and the Clebsch minimum-degree band
`63 / 200 ≤ δ(G) / n < 1 / 3` via `FA2` directly inside this reduction):
* `H1`: Sub-half-edge Case B1 (`δ < 63n/200`, `2 D ≤ n e`, `8 e ≤ n^2`; houses `M22`, Higman–Sims).
* `H2`: Heavy-edge + triple-sub-half Case B3 (`δ < 63n/200`, `8 e < n^2`).
* `H3`: All-edges-heavy + triple-covering (`δ < 63n/200`, `0.114 n^2 < e < 0.166 n^2`; houses
  `Cay(D_15, d=8)`, `Cay(D_25, d=13)`).
* `H4`: Mixed-edges + triple-covering (`δ < 63n/200`, `e < 0.166 n^2`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1

/- ## Section 1: Disjoint structural leaves H1..H4 -/

/-- `H1`: Sub-half-edge Case B1 (`δ < 63n/200`, `∀ u ~ v, 2(d(u)+d(v)) ≤ n`, `2D ≤ ne`, `8e ≤ n^2`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    2 * (∑ v, (G.neighborSet v).ncard ^ 2) ≤ Fintype.card V * G.edgeSet.ncard →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∀ u v : V, G.Adj u v → 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H2`: Heavy-edge + triple-sub-half Case B3 (`δ < 63n/200`, `8 * e < n ^ 2`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    8 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∃ u v : V, G.Adj u v ∧ Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H3`: All-edges-heavy + triple-covering (`δ < 63n/200`, `0.114 n^2 < e < 0.166 n^2`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 12 ≤ Fintype.card V →
    57 * Fintype.card V ^ 2 < 500 * G.edgeSet.ncard →
    500 * G.edgeSet.ncard < 83 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∀ u v : V, G.Adj u v → Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      Fintype.card V ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H4`: Mixed-edges + triple-covering (`δ < 63n/200`, `0.0934 n^2 < e < 0.166 n^2`). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    500 * G.edgeSet.ncard < 83 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∃ u v : V, G.Adj u v ∧ Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * ((G.neighborSet u').ncard + (G.neighborSet v').ncard) < Fintype.card V) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      Fintype.card V ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2


/- ## Section 1b: Parent bridges and universal Case B bounds -/

lemma two_mul_induce_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) :=
  OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v) : Finset V) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  have h1 : 2 * G.edgeSet.ncard =
      ∑ u ∈ (Finset.univ : Finset V), #((Finset.univ : Finset V).filter (G.Adj u)) :=
    (OMA.R_Erdos128_erdos_128_R1.deg_sum_univ G).symm
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (ncard_neighborSet_eq_card_filter G v).symm

lemma fractional_sparse_half_half {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℚ) (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hquad : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let xr : V → ℝ := fun v => (x v : ℝ)
  have hxr0 : ∀ v, 0 ≤ xr v := fun v => Rat.cast_nonneg.mpr (hbox v).1
  have hxr1 : ∀ v, xr v ≤ 1 := fun v => by
    simpa [xr] using (Rat.cast_le (K := ℝ)).mpr (hbox v).2
  have hsumr : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v : V, xr v := by
    have h1 : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have h2 : (2 : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 2 * (Fintype.card V / 2) ≤ Fintype.card V)
      linarith
    have h3 : (Fintype.card V : ℝ) / 2 ≤ ∑ v : V, xr v := by
      have hq : (((Fintype.card V : ℚ) / 2 : ℚ) : ℝ) ≤ ((∑ v : V, x v : ℚ) : ℝ) := Rat.cast_le.mpr hsum
      simpa [xr] using hq
    exact h1.trans h3
  have hquadr : 25 * ∑ u : V, ∑ v : V, (if G.Adj u v then xr u * xr v else 0) ≤
      (Fintype.card V : ℝ) ^ 2 := by
    have hq : ((25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) : ℚ) : ℝ) ≤
        (((Fintype.card V : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hquad
    have hrew : ((25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) : ℚ) : ℝ) =
        25 * ∑ u : V, ∑ v : V, (if G.Adj u v then xr u * xr v else 0) := by
      push_cast [xr]
      congr 1; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hrew] at hq
    simpa using hq
  exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.fractional_sparse_half G xr hxr0 hxr1 hsumr hquadr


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

private lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

private lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

private lemma avg_indep_union_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

private lemma avg_indep_union_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

private lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

lemma five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  -- Pick maximum independent Finset I
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  -- Step 1: α < k (else k-subset of I has 0 edges)
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  -- Step 2: every k-subset has 2 * e > α * r
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  -- Step 3: Partition V \ I into R₁ (high deg into I) and R₀ (low deg into I)
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  -- Step 4: Max independent subset J ⊆ R₀
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  -- Case 1: r ≤ β
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  -- Case 2: β < r
  · push Not at hβ
    -- Show 1 ≤ β (hence 2 ≤ r and 4 ≤ m₀)
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    -- (F1): e₁ + e₂ + d₀ ≤ m₀ * α
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    -- (F2): e₁ ≤ α * (r - 1)
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    -- (F3): averaging over r-subsets S ⊆ R₀ added to I
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    -- (F4): averaging over r₁-subsets S' ⊆ R₀ added to R₁
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    -- Exact integer cancellation ending in d² + (r+d)*s + 2r + 3d > 0
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma col_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) = ∑ i : Fin k, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma col_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, w i * w j *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  dsimp [crossEdges]; push_cast; rfl

private lemma col_pair_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                    ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj.le
  have hr1 : r ≤ 1 := (div_le_one haj).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i then 1 else if p = j then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    rw [hCi, hCj]; dsimp [r]; field_simp [haj']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) = 2 * r * E i j := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * r * E i j
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then r * E i j else 0) + (if p1 = j then r * E j i else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + r * E p1 j) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij]
          · by_cases h2j : p2 = j <;> simp [h2i, h2j, hij.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin r (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i]
        · rw [hin 0 (by dsimp [w]; simp [h1i, h1j])]; simp [h1i, h1j]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj
  have haj' : a j ≠ 0 := haj.ne'
  have hs : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj']; ring
  change (n : ℚ) ^ 2 * a j < 50 * (1 / 2 - a i) * E i j
  rw [← hs]; exact hmul

private lemma col_triple_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        ((crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) +
         (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = j))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat.le
  have hr1 : r ≤ 1 := (div_le_one hat).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t <;> simp [hpi, hpj, hpt, hit.symm, hjt.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t <;> simp [h2i, h2j, h2t, hit.symm, hjt.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin 1 (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]; ring
          · rw [hin 0 (by dsimp [w]; simp [h1i, h1j, h1t])]; simp [h1i, h1j, h1t]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat
  have hat' : a t ≠ 0 := hat.ne'
  have hs : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat']; ring
  change (n : ℚ) ^ 2 * a t < 50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t))
  rw [← hs]; exact hmul

private lemma titu_two {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  have hsum : 0 < x + y := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y) * (x + y) - 4 = (x - y) ^ 2 / (x * y) := by
    field_simp [hx.ne', hy.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
  linarith

private lemma titu_three' {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith


lemma deg_lt_two_fifths_of_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (v : V) :
    5 * (G.neighborSet v).ncard < 2 * Fintype.card V := by
  apply hα (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

lemma three_color_edge_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (h3 : G.Colorable 3) :
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  obtain ⟨c0⟩ := h3
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let sz0 : Fin 3 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 3) := Tuple.sort (fun i : Fin 3 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let C : Fin 3 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 3, #(C i) = sz0 (ord i) := by
    intro i; dsimp [C, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 3, i ≤ j → #(C j) ≤ #(C i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 3 => OrderDual.toDual (sz0 t)) hij
  have hC_lt : ∀ i : Fin 3, 5 * #(C i) < 2 * n := by
    intro i
    have hi : G.IsIndepSet (C i : Set V) := fun u hu v hv _ huv => by
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact c.valid huv (hu.trans hv.symm)
    have hlt := hα (C i : Set V) hi
    rwa [Set.ncard_coe_finset] at hlt
  have hcard : #(C 0) + #(C 1) + #(C 2) = n := by
    have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_three, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have : ((#(C 0) + #(C 1) + #(C 2) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hC2_pos : 0 < #(C 2) := by
    have h0 := hC_lt 0; have h1 := hC_lt 1; omega
  let a : Fin 3 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
  have ha_mono : a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha2_pos : 0 < a 2 := div_pos (by exact_mod_cast hC2_pos) hn_pos
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.1
  have ha0_lt : a 0 < 2 / 5 := by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (5 * #(C 0) : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hC_lt 0
    linarith
  have ha1_lt : a 1 < 2 / 5 := lt_of_le_of_lt ha_mono.2 ha0_lt
  have ha_sum : a 0 + a 1 + a 2 = 1 := by
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(C 0) : ℚ) + (#(C 1) : ℚ) + (#(C 2) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 3 → Fin 3 → ℚ := fun i j => (crossEdges G (C i) (C j) : ℚ)
  have hE_symm : ∀ i j : Fin 3, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (C i) (C j)
  have hE_diag : ∀ i : Fin 3, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have htotE : E 0 1 + E 0 2 + E 1 2 = (G.edgeSet.ncard : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_three] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (G.edgeSet.ncard : ℚ) =
      (E 0 0 + E 0 1 + E 0 2) + (E 1 0 + E 1 1 + E 1 2) + (E 2 0 + E 2 1 + E 2 2) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_symm 1 0, hE_symm 2 0, hE_symm 2 1] at hq
    linarith
  have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 3) ≠ 1 by decide) (by linarith) ha1_pos (by linarith)
  have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 3) ≠ 2 by decide) (by linarith) ha2_pos (by linarith)
  have hp12 := col_pair_cut G hH c hn_pos (show (1 : Fin 3) ≠ 2 by decide) (by linarith) ha2_pos (by linarith)
  change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
  change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
  change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 1) * E 1 2 at hp12
  have hx0 : 0 < 1 - 2 * a 0 := by linarith
  have hx1 : 0 < 1 - 2 * a 1 := by linarith
  have h012 : (n : ℚ) ^ 2 * (1 - a 0) < 25 * (1 - 2 * a 0) * (E 0 1 + E 0 2) := by
    have : a 1 + a 2 = 1 - a 0 := by linarith
    nlinarith only [hp01, hp02, this]
  have h12' : (n : ℚ) ^ 2 * a 2 < 25 * (1 - 2 * a 1) * E 1 2 := by
    rw [show 50 * (1 / 2 - a 1) * E 1 2 = 25 * (1 - 2 * a 1) * E 1 2 by ring] at hp12
    exact hp12
  have hstep1 := mul_lt_mul_of_pos_right h012 hx1
  have hstep2 := mul_lt_mul_of_pos_right h12' hx0
  have hpoly : 3 * (1 - 2 * a 0) * (1 - 2 * a 1) ≤ (1 - a 0) * (1 - 2 * a 1) + a 2 * (1 - 2 * a 0) := by
    have ha2eq : a 2 = 1 - a 0 - a 1 := by linarith only [ha_sum]
    rw [ha2eq]
    have hdiff : ((1 - a 0) * (1 - 2 * a 1) + (1 - a 0 - a 1) * (1 - 2 * a 0)) -
        3 * (1 - 2 * a 0) * (1 - 2 * a 1) =
        (2 * a 1 + a 0 - 1) * (1 - 2 * a 0) + (a 0 - a 1) * (4 * a 0 - 1) := by ring
    have ha1_ge_a2 : 0 ≤ 2 * a 1 + a 0 - 1 := by linarith only [ha_mono.1, ha_sum]
    have ha0_ge_third : 1 ≤ 3 * a 0 := by linarith only [ha_mono.1, ha_mono.2, ha_sum]
    have h1_nn : 0 ≤ (2 * a 1 + a 0 - 1) * (1 - 2 * a 0) := mul_nonneg ha1_ge_a2 hx0.le
    have h2_nn : 0 ≤ (a 0 - a 1) * (4 * a 0 - 1) :=
      mul_nonneg (by linarith only [ha_mono.2]) (by linarith only [ha0_ge_third])
    linarith only [hdiff, h1_nn, h2_nn]
  have hcomb : (n : ℚ) ^ 2 * (3 * (1 - 2 * a 0) * (1 - 2 * a 1)) <
      25 * (1 - 2 * a 0) * (1 - 2 * a 1) * (G.edgeSet.ncard : ℚ) := by
    have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    rw [← htotE]
    nlinarith only [hstep1, hstep2, hpoly, hn2]
  have hq : 3 * (n : ℚ) ^ 2 < 25 * (G.edgeSet.ncard : ℚ) := by
    have hpos : 0 < (1 - 2 * a 0) * (1 - 2 * a 1) := mul_pos hx0 hx1
    have hrew1 : (n : ℚ) ^ 2 * (3 * (1 - 2 * a 0) * (1 - 2 * a 1)) =
        (3 * (n : ℚ) ^ 2) * ((1 - 2 * a 0) * (1 - 2 * a 1)) := by ring
    have hrew2 : 25 * (1 - 2 * a 0) * (1 - 2 * a 1) * (G.edgeSet.ncard : ℚ) =
        (25 * (G.edgeSet.ncard : ℚ)) * ((1 - 2 * a 0) * (1 - 2 * a 1)) := by ring
    rw [hrew1, hrew2] at hcomb
    exact lt_of_mul_lt_mul_right hcomb hpos.le
  exact_mod_cast hq

private lemma four_color_alg (nq eq : ℚ) (he_nn : 0 ≤ eq) (a : Fin 4 → ℚ) (E : Fin 4 → Fin 4 → ℚ)
    (ha_pos : ∀ i : Fin 4, 0 < a i) (ha_lt_half : ∀ i : Fin 4, a i < 1 / 2)
    (hsum_a : a 0 + a 1 + a 2 + a 3 = 1)
    (htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = eq)
    (ht01 : nq ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)))
    (ht02 : nq ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)))
    (ht10 : nq ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)))
    (ht12 : nq ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)))
    (ht20 : nq ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)))
    (ht21 : nq ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)))
    (hp01_1 : nq ^ 2 * (a 1 / (1 / 2 - a 0)) < 50 * E 0 1)
    (hp01_2 : nq ^ 2 * (a 0 / (1 / 2 - a 1)) < 50 * E 0 1)
    (hp02_1 : nq ^ 2 * (a 2 / (1 / 2 - a 0)) < 50 * E 0 2)
    (hp02_2 : nq ^ 2 * (a 0 / (1 / 2 - a 2)) < 50 * E 0 2)
    (hp12_1 : nq ^ 2 * (a 2 / (1 / 2 - a 1)) < 50 * E 1 2)
    (hp12_2 : nq ^ 2 * (a 1 / (1 / 2 - a 2)) < 50 * E 1 2) :
    11196 * nq ^ 2 < 100000 * eq := by
  let x0 : ℚ := 1 / 2 - a 0; let x1 : ℚ := 1 / 2 - a 1; let x2 : ℚ := 1 / 2 - a 2
  have hx0 : 0 < x0 := by dsimp [x0]; linarith only [ha_lt_half 0]
  have hx1 : 0 < x1 := by dsimp [x1]; linarith only [ha_lt_half 1]
  have hx2 : 0 < x2 := by dsimp [x2]; linarith only [ha_lt_half 2]
  have ha0_pos := ha_pos 0; have ha1_pos := ha_pos 1; have ha2_pos := ha_pos 2; have ha3_pos := ha_pos 3
  have ha0_eq : a 0 = 1 - a 1 - a 2 - a 3 := by linarith only [hsum_a]
  have htri_sum : 2 * (1 - a 3) * nq ^ 2 <
      50 * ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) := by
    have hL : nq ^ 2 * a 1 + nq ^ 2 * a 2 + nq ^ 2 * a 0 +
        nq ^ 2 * a 2 + nq ^ 2 * a 0 + nq ^ 2 * a 1 = 2 * (1 - a 3) * nq ^ 2 := by
      rw [ha0_eq]; ring
    have hR : (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)) +
        (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)) +
        (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)) +
        (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
        (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)) +
        (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
        (1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2 := by rw [ha0_eq]; ring
    linarith only [ht01, ht02, ht10, ht12, ht20, ht21, hL, hR]
  have hpair_avg : ∀ {u1 u2 d1 d2 c e : ℚ}, 0 < u1 + u2 →
      c * d1 < 50 * e → c * d2 < 50 * e →
      c * ((u1 + u2) * (d1 + d2) / 2) < 50 * ((u1 + u2) * e) := by
    intro u1 u2 d1 d2 c e hu h1 h2
    have hsum : c * ((d1 + d2) / 2) < 50 * e := by linarith only [h1, h2]
    calc c * ((u1 + u2) * (d1 + d2) / 2)
        = (u1 + u2) * (c * ((d1 + d2) / 2)) := by ring
      _ < (u1 + u2) * (50 * e) := mul_lt_mul_of_pos_left hsum hu
      _ = 50 * ((u1 + u2) * e) := by ring
  have hp01 : nq ^ 2 * ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2) < 50 * ((a 0 + a 1) * E 0 1) :=
    hpair_avg (add_pos ha0_pos ha1_pos) hp01_1 hp01_2
  have hp02 : nq ^ 2 * ((a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2) < 50 * ((a 0 + a 2) * E 0 2) :=
    hpair_avg (add_pos ha0_pos ha2_pos) hp02_1 hp02_2
  have hp12 : nq ^ 2 * ((a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2) < 50 * ((a 1 + a 2) * E 1 2) :=
    hpair_avg (add_pos ha1_pos ha2_pos) hp12_1 hp12_2
  let s : ℚ := a 0 + a 1 + a 2
  have hs_def : s = a 0 + a 1 + a 2 := rfl
  have hs_eq : s = 1 - a 3 := by linarith only [hs_def, hsum_a]
  have hcomb : nq ^ 2 * (2 * s +
      ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
       (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
       (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2)) <
      50 * (1 - 2 * a 3) * eq := by
    have hR : ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
        (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) +
        (a 0 + a 1) * E 0 1 + (a 0 + a 2) * E 0 2 + (a 1 + a 2) * E 1 2 =
        (1 - 2 * a 3) * (E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3) := by rw [ha0_eq]; ring
    rw [← htotE, hs_eq]
    linarith only [htri_sum, hp01, hp02, hp12, hR]
  have hN0 : (s ^ 2 - a 0 ^ 2) / 4 ≤ ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 := by
    rw [hs_def]; nlinarith only [sq_nonneg (a 1 - a 2)]
  have hN1 : (s ^ 2 - a 1 ^ 2) / 4 ≤ ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 := by
    rw [hs_def]; nlinarith only [sq_nonneg (a 0 - a 2)]
  have hN2 : (s ^ 2 - a 2 ^ 2) / 4 ≤ ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 := by
    rw [hs_def]; nlinarith only [sq_nonneg (a 0 - a 1)]
  have hSp_ge : ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 ≤
      (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
      (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
      (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
    have h0 := div_le_div_of_nonneg_right hN0 hx0.le
    have h1 := div_le_div_of_nonneg_right hN1 hx1.le
    have h2 := div_le_div_of_nonneg_right hN2 hx2.le
    have hid : ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 / x0 +
        ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 / x1 +
        ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 / x2 =
        (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
        (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
        (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
      field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
    have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
    rw [hdiv4] at h0 h1 h2
    linarith only [h0, h1, h2, hid]
  have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x → (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
    intro t x hxt hx; rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
  have hSp_eq : 2 * s + ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 =
      (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
    rw [hdecomp (a 0) x0 rfl hx0, hdecomp (a 1) x1 rfl hx1, hdecomp (a 2) x2 rfl hx2, hs_eq]
    have h0eq : a 0 = 1 - a 3 - a 1 - a 2 := by linarith only [hsum_a]
    rw [h0eq]
    simp only [div_eq_mul_inv]
    ring
  have hinv_lt : nq ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
      (1 / x0 + 1 / x1 + 1 / x2)) < 50 * (1 - 2 * a 3) * eq := by
    have hn2 : (0 : ℚ) ≤ nq ^ 2 := sq_nonneg _
    rw [← hSp_eq]; nlinarith only [hcomb, hSp_ge, hn2]
  have hxs : x0 + x1 + x2 = 1 / 2 + a 3 := by dsimp [x0, x1, x2]; linarith only [hsum_a]
  have hxsum_pos : 0 < 1 / 2 + a 3 := by linarith only [ha3_pos]
  have hs2_nn : 0 ≤ (1 - a 3) ^ 2 - 1 / 4 := by nlinarith only [ha_lt_half 3]
  have htitu := titu_three' hx0 hx1 hx2
  rw [hxs] at htitu
  have hmain_lt : nq ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) <
      50 * (1 - 2 * a 3) * eq := by
    have hstep1 : 3 * (1 - a 3) / (1 / 2 + a 3) =
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (9 / (1 / 2 + a 3)) := by
      have h1 : (9 / (1 / 2 + a 3) : ℚ) * (1 / 2 + a 3) = 9 := div_mul_cancel₀ 9 hxsum_pos.ne'
      rw [div_eq_iff hxsum_pos.ne']
      linear_combination -(((1 - a 3) ^ 2 - 1 / 4) / 4) * h1
    have h1 : 3 * (1 - a 3) / (1 / 2 + a 3) ≤
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [hstep1]; nlinarith only [htitu, hs2_nn]
    have hn2 : (0 : ℚ) ≤ nq ^ 2 := sq_nonneg _
    nlinarith only [hinv_lt, h1, hn2]
  have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
  have hcancel : nq ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
      nq ^ 2 * (3 * (1 - a 3)) := by
    have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
      div_mul_cancel₀ _ hxsum_pos.ne'
    linear_combination nq ^ 2 * h1
  rw [hcancel] at hmul
  have hpoly : (2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3) < 3 * (1 - a 3) := by
    nlinarith only [sq_nonneg (5598 * a 3 - 750)]
  have h1m : 0 < 1 - a 3 := by linarith only [ha_lt_half 3]
  have h1 : nq ^ 2 * (3 * (1 - a 3)) <
      (50 * eq) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by linarith only [hmul]
  have h2 : (50 * eq) * ((1 / 2 + a 3) * (1 - 2 * a 3)) ≤
      (50 * eq) * (3 * (1 - a 3) / (2799 / 500)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hpoly]
  have h3 : nq ^ 2 * (3 * (1 - a 3)) <
      (50 * eq / (2799 / 500)) * (3 * (1 - a 3)) := by linarith only [h1, h2]
  have h4 := lt_of_mul_lt_mul_right h3 (by linarith only [h1m])
  linarith only [h4]

lemma four_color_edge_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h3 : G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard)
    (h4 : G.Colorable 4) :
    Fintype.card V ^ 2 < 9 * G.edgeSet.ncard := by
  by_cases hc3 : G.Colorable 3
  · have := h3 hc3; omega
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let C : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(C i) = sz0 (ord i) := by
    intro i; dsimp [C, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(C j) ≤ #(C i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  have hC3_pos : 0 < #(C 3) := by
    by_contra h0; push Not at h0
    apply hc3
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne3 : c v ≠ 3 := fun hv3 => by
        have hmem : v ∈ C 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  let a : Fin 4 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast hC3_pos) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have hC_lt_half : ∀ i : Fin 4, 2 * #(C i) < n := by
    intro i; by_contra hge; push Not at hge
    have hCi : ∀ u ∈ C i, ∀ v ∈ C i, ¬ G.Adj u v := fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq (show n / 2 ≤ #(C i) by omega)
    have hS0 : 2 * (S : Set V).ncard + 1 ≥ n := by rw [Set.ncard_coe_finset, hScard]; omega
    have hlt := hH (S : Set V) hS0
    have h2S := two_mul_induce_edgeSet_ncard G S
    have hzero : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv; exact hCi u (hSC hu) v (hSC hv)
    omega
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (2 * #(C i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt_half i
    linarith
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    have hcard : #(C 0) + #(C 1) + #(C 2) + #(C 3) = n := by
      have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
      simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      have : ((#(C 0) + #(C 1) + #(C 2) + #(C 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(C 0) : ℚ) + (#(C 1) : ℚ) + (#(C 2) : ℚ) + (#(C 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (C i) (C j) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (C i) (C j)
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (G.edgeSet.ncard : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (G.edgeSet.ncard : ℚ) =
      (E 0 0 + E 0 1 + E 0 2 + E 0 3) + (E 1 0 + E 1 1 + E 1 2 + E 1 3) +
      (E 2 0 + E 2 1 + E 2 2 + E 2 3) + (E 3 0 + E 3 1 + E 3 2 + E 3 3) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 2 1, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hq
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r → (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  by_cases h4B : a 1 + a 2 ≤ 1 / 2
  · have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith
    have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith [ha_mono.1]
    have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith [ha_mono.2.1]
    have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
    have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
    have hp03 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
    have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith [ha_lt_half 0]
    have ht3 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide) ha3_pos h4B h123
    have ht2 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos (by linarith [ha_mono.1]) (by linarith)
    have ht1 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos (by linarith [ha_mono.1, ha_mono.2.1]) (by linarith)
    change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
    change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
    change (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 at hp03
    change (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) at ht3
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht2
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht1
    rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
    have hx0 : 0 < 1 / 2 - a 0 := by linarith [ha_lt_half 0]
    have hsum0 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * (1 / 2 - a 0) * (E 0 1 + E 0 2 + E 0 3) := by
      have h123' : a 1 + a 2 + a 3 = 1 - a 0 := by linarith
      nlinarith only [hp01, hp02, hp03, h123']
    have hsum1 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * a 0 * (E 1 2 + E 1 3 + E 2 3) := by
      have ha1_eq : a 1 = 1 - a 0 - a 2 - a 3 := by linarith
      have hL : (n : ℚ) ^ 2 * a 3 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 1 = (n : ℚ) ^ 2 * (1 - a 0) := by rw [ha1_eq]; ring
      have hR : (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          a 0 * (E 1 2 + E 1 3 + E 2 3) := by rw [ha1_eq]; ring
      linarith
    have hdiv0 := hdiv_step hx0 hsum0
    have hdiv1 := hdiv_step ha0_pos hsum1
    have hsum_all : (n : ℚ) ^ 2 * ((1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0) < 50 * (G.edgeSet.ncard : ℚ) := by
      rw [← htotE]; linarith
    have hcoeff : (29 / 5 : ℚ) ≤ (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid, le_div_iff₀ hden]
      nlinarith only [sq_nonneg (58 * a 0 - 17)]
    have hn2 : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg _
    have hq : 29 * (n : ℚ) ^ 2 < 250 * (G.edgeSet.ncard : ℚ) := by nlinarith only [hsum_all, hcoeff, hn2]
    have hnat : 29 * n ^ 2 < 250 * G.edgeSet.ncard := by exact_mod_cast hq
    omega
  · push Not at h4B
    have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
    have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
    have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1]
    have ht01 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h03 (by linarith [ha_lt_half 2])
    have ht02 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h03 (by linarith [ha_lt_half 1])
    have ht10 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h13 (by linarith [ha_lt_half 2])
    have ht12 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h13 (by linarith [ha_lt_half 0])
    have ht20 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h23 (by linarith [ha_lt_half 1])
    have ht21 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h23 (by linarith [ha_lt_half 0])
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) at ht01
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) at ht02
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) at ht10
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht12
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) at ht20
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht21
    rw [hE_symm 3 1] at ht01 ht21; rw [hE_symm 3 2] at ht02 ht12; rw [hE_symm 3 0] at ht10 ht20
    rw [hE_symm 1 0] at ht10; rw [hE_symm 2 0] at ht20; rw [hE_symm 2 1] at ht21
    let x0 : ℚ := 1 / 2 - a 0; let x1 : ℚ := 1 / 2 - a 1; let x2 : ℚ := 1 / 2 - a 2
    have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
    have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
    have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
    have hp01_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos (by linarith [ha_mono.2.1, ha_mono.2.2]))
    have hp01_2 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide) (ha_lt_half 1) ha0_pos (by linarith [ha_mono.2.1, ha_mono.2.2]))
    have hp02_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos (by linarith [ha_mono.2.2]))
    have hp02_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide) (ha_lt_half 2) ha0_pos (by linarith [ha_mono.2.2]))
    have hp12_1 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (ha_lt_half 1) ha2_pos h4B.le)
    have hp12_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide) (ha_lt_half 2) ha1_pos (by linarith))
    change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at hp01_1
    change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at hp01_2
    change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at hp02_1
    change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at hp02_2
    change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at hp12_1
    change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at hp12_2
    rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
    have hq := four_color_alg (n : ℚ) (G.edgeSet.ncard : ℚ) (Nat.cast_nonneg _) a E
      (fun i => by fin_cases i <;> assumption) ha_lt_half hsum_a htotE
      ht01 ht02 ht10 ht12 ht20 ht21 hp01_1 hp01_2 hp02_1 hp02_2 hp12_1 hp12_2
    have hnat : 11196 * n ^ 2 < 100000 * G.edgeSet.ncard := by exact_mod_cast hq
    omega

lemma caseB_cubic_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (he_pos : 0 < G.edgeSet.ncard)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) := by
  set n := Fintype.card V
  let N : V → Finset V := fun v => (Finset.univ : Finset V).filter (G.Adj v)
  have hd_eq : ∀ v : V, (G.neighborSet v).ncard = (N v).card :=
    fun v => ncard_neighborSet_eq_card_filter G v
  have hpair_lt : ∀ u w : V, ¬ G.Adj u w →
      0 < (n : ℤ) - 2 * ((N u).card : ℤ) - 2 * ((N w).card : ℤ) +
        2 * ((N u ∩ N w).card : ℤ) := by
    intro u w hnuw
    have hunion_coe : ((N u ∪ N w : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      ext x; simp [N, SimpleGraph.mem_neighborSet]
    have hlt : 2 * (N u ∪ N w).card < n := by
      have := hB u w hnuw
      rwa [← hunion_coe, Set.ncard_coe_finset] at this
    have hinc := Finset.card_union_add_card_inter (N u) (N w)
    omega
  let P : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2)
  have hsum_d_eq : ∑ v : V, (N v).card = 2 * G.edgeSet.ncard := by
    have h := two_mul_edgeSet_ncard G
    rw [h]; exact Finset.sum_congr rfl fun v _ => (hd_eq v).symm
  obtain ⟨v0, _, hv0_pos⟩ : ∃ v0 ∈ (Finset.univ : Finset V), 0 < (N v0).card := by
    by_contra hall; push Not at hall
    have h0 : ∑ v : V, (N v).card = 0 := Finset.sum_eq_zero fun v hv => by have := hall v hv; omega
    omega
  have hv0_mem : (v0, v0) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩
  have hterm_nn : ∀ p ∈ P, (0 : ℤ) ≤ ((N p.1).card : ℤ) *
      ((n : ℤ) - 2 * ((N p.1).card : ℤ) - 2 * ((N p.2).card : ℤ) +
        2 * ((N p.1 ∩ N p.2).card : ℤ)) := fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (hpair_lt p.1 p.2 (Finset.mem_filter.mp hp).2).le
  have hv0_pos_term : (0 : ℤ) < ((N v0).card : ℤ) *
      ((n : ℤ) - 2 * ((N v0).card : ℤ) - 2 * ((N v0).card : ℤ) +
        2 * ((N v0 ∩ N v0).card : ℤ)) :=
    mul_pos (by exact_mod_cast hv0_pos) (hpair_lt v0 v0 (G.loopless.irrefl v0))
  have hsum_pos : (0 : ℤ) < ∑ p ∈ P, ((N p.1).card : ℤ) *
      ((n : ℤ) - 2 * ((N p.1).card : ℤ) - 2 * ((N p.2).card : ℤ) +
        2 * ((N p.1 ∩ N p.2).card : ℤ)) :=
    lt_of_lt_of_le hv0_pos_term (Finset.single_le_sum hterm_nn hv0_mem)
  set S : ℤ := ∑ v : V, ((N v).card : ℤ)
  set D : ℤ := ∑ v : V, ((N v).card : ℤ) ^ 2
  set C : ℤ := ∑ v : V, ((N v).card : ℤ) ^ 3
  set E2 : ℤ := ∑ u : V, ∑ w : V, if G.Adj u w then ((N u).card : ℤ) * ((N w).card : ℤ) else 0
  have hS_eq : S = 2 * (G.edgeSet.ncard : ℤ) := by
    have : ((∑ v : V, (N v).card : ℕ) : ℤ) = 2 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast hsum_d_eq
    simpa [S] using this
  have hnonadj_card : ∀ u : V,
      (((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) = (n : ℤ) - ((N u).card : ℤ) := by
    intro u
    have hdisj : Disjoint (N u) ((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    have hunion : N u ∪ (Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w) = Finset.univ := by
      ext w; simp only [N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h1 : (N u).card + ((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h1z : ((N u).card : ℤ) + (((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) =
        (n : ℤ) := by exact_mod_cast h1
    linarith
  have hsum_n : (∑ p ∈ P, ((N p.1).card : ℤ) * (n : ℤ)) = (n : ℤ) ^ 2 * S - (n : ℤ) * D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then ((N u).card : ℤ) * (n : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * (((N u).card : ℤ) * (n : ℤ)) := by
      intro u; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner]
    have hterm : ∀ u : V, ((n : ℤ) - ((N u).card : ℤ)) * (((N u).card : ℤ) * (n : ℤ)) =
        (n : ℤ) ^ 2 * ((N u).card : ℤ) - (n : ℤ) * ((N u).card : ℤ) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hsum_p1 : (∑ p ∈ P, ((N p.1).card : ℤ) * ((N p.1).card : ℤ)) = (n : ℤ) * D - C := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then ((N u).card : ℤ) * ((N u).card : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * (((N u).card : ℤ) * ((N u).card : ℤ)) := by
      intro u; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner]
    have hterm : ∀ u : V, ((n : ℤ) - ((N u).card : ℤ)) * (((N u).card : ℤ) * ((N u).card : ℤ)) =
        (n : ℤ) * ((N u).card : ℤ) ^ 2 - ((N u).card : ℤ) ^ 3 := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hsum_p2 : (∑ p ∈ P, ((N p.1).card : ℤ) * ((N p.2).card : ℤ)) = S ^ 2 - E2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit : ∀ u w : V, (if ¬ G.Adj u w then ((N u).card : ℤ) * ((N w).card : ℤ) else 0) =
        ((N u).card : ℤ) * ((N w).card : ℤ) -
        (if G.Adj u w then ((N u).card : ℤ) * ((N w).card : ℤ) else 0) := by
      intro u w; by_cases h : G.Adj u w <;> simp [h]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hprod : (∑ u : V, ∑ w : V, ((N u).card : ℤ) * ((N w).card : ℤ)) = S ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
    rw [hprod]
  have hsum_inter : (∑ p ∈ P, ((N p.1).card : ℤ) * ((N p.1 ∩ N p.2).card : ℤ)) = E2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hdrop : ∀ u w : V, (if ¬ G.Adj u w then ((N u).card : ℤ) * ((N u ∩ N w).card : ℤ) else 0) =
        ((N u).card : ℤ) * ((N u ∩ N w).card : ℤ) := by
      intro u w; by_cases hadj : G.Adj u w
      · have hempty : N u ∩ N w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
          obtain ⟨hvu, hvw⟩ := Finset.mem_inter.mp hv
          exact hcf {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨hadj, (Finset.mem_filter.mp hvu).2, (Finset.mem_filter.mp hvw).2⟩)
        simp [hadj, hempty]
      · simp [hadj]
    simp_rw [hdrop]
    have hcard_sum : ∀ u w : V, ((N u).card : ℤ) * ((N u ∩ N w).card : ℤ) =
        ∑ v : V, if G.Adj u v ∧ G.Adj w v then ((N u).card : ℤ) else 0 := by
      intro u w
      have hset : N u ∩ N w = (Finset.univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v) := by
        ext v; simp [N]
      have hcard : ((N u ∩ N w).card : ℤ) = ∑ v : V, if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0 := by
        rw [hset, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    simp_rw [hcard_sum]
    calc ∑ u : V, ∑ w : V, ∑ v : V, (if G.Adj u v ∧ G.Adj w v then ((N u).card : ℤ) else 0)
        = ∑ u : V, ∑ v : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then ((N u).card : ℤ) else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ v : V, ∑ u : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then ((N u).card : ℤ) else 0) :=
          Finset.sum_comm
      _ = ∑ v : V, ∑ u : V, if G.Adj u v then ((N u).card : ℤ) * ((N v).card : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          by_cases huv : G.Adj u v
          · have h1 : ∀ w : V, (if G.Adj u v ∧ G.Adj w v then ((N u).card : ℤ) else 0) =
                if G.Adj v w then ((N u).card : ℤ) else 0 := fun w => by
              simp [huv, G.adj_comm]
            simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [if_pos huv, mul_comm]
          · rw [if_neg huv]
            simp only [huv, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = E2 := by dsimp only [E2]; exact Finset.sum_comm
  have hLHS_exp : (∑ p ∈ P, ((N p.1).card : ℤ) *
        ((n : ℤ) - 2 * ((N p.1).card : ℤ) - 2 * ((N p.2).card : ℤ) +
          2 * ((N p.1 ∩ N p.2).card : ℤ))) =
      (n : ℤ) ^ 2 * S - 3 * (n : ℤ) * D - 2 * S ^ 2 + 2 * C + 4 * E2 := by
    have hsplit : ∀ p : V × V, ((N p.1).card : ℤ) *
        ((n : ℤ) - 2 * ((N p.1).card : ℤ) - 2 * ((N p.2).card : ℤ) +
          2 * ((N p.1 ∩ N p.2).card : ℤ)) =
        ((N p.1).card : ℤ) * (n : ℤ) - 2 * (((N p.1).card : ℤ) * ((N p.1).card : ℤ)) -
        2 * (((N p.1).card : ℤ) * ((N p.2).card : ℤ)) +
        2 * (((N p.1).card : ℤ) * ((N p.1 ∩ N p.2).card : ℤ)) := fun p => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_n, hsum_p1, hsum_p2, hsum_inter]
    ring
  have hE2_le : 2 * E2 ≤ 2 * C := by
    have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ w : V,
        if G.Adj u w then (((N u).card : ℤ) - ((N w).card : ℤ)) ^ 2 else 0 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by split_ifs <;> positivity
    have hexp : (∑ u : V, ∑ w : V,
          if G.Adj u w then (((N u).card : ℤ) - ((N w).card : ℤ)) ^ 2 else 0) =
        2 * C - 2 * E2 := by
      have h1 : ∀ u w : V, (if G.Adj u w then (((N u).card : ℤ) - ((N w).card : ℤ)) ^ 2 else 0) =
          (if G.Adj u w then ((N u).card : ℤ) ^ 2 else 0) +
          (if G.Adj u w then ((N w).card : ℤ) ^ 2 else 0) -
          2 * (if G.Adj u w then ((N u).card : ℤ) * ((N w).card : ℤ) else 0) := by
        intro u w; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : (∑ u : V, ∑ w : V, if G.Adj u w then ((N u).card : ℤ) ^ 2 else 0) = C := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change ((N u).card : ℤ) * ((N u).card : ℤ) ^ 2 = ((N u).card : ℤ) ^ 3; ring
      have hb : (∑ u : V, ∑ w : V, if G.Adj u w then ((N w).card : ℤ) ^ 2 else 0) = C := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : ∀ u : V, (if G.Adj u w then ((N w).card : ℤ) ^ 2 else 0) =
            if G.Adj w u then ((N w).card : ℤ) ^ 2 else 0 := fun u => by simp [G.adj_comm]
        simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change ((N w).card : ℤ) * ((N w).card : ℤ) ^ 2 = ((N w).card : ℤ) ^ 3; ring
      rw [ha, hb]; dsimp only [E2]; ring
    linarith
  have hineq_z : 3 * (n : ℤ) * D + 8 * (G.edgeSet.ncard : ℤ) ^ 2 <
      2 * (n : ℤ) ^ 2 * (G.edgeSet.ncard : ℤ) + 6 * C := by
    rw [hLHS_exp, hS_eq] at hsum_pos
    linarith
  have hD_eq : ∑ v : V, (G.neighborSet v).ncard ^ 2 = ∑ v : V, (N v).card ^ 2 :=
    Finset.sum_congr rfl fun v _ => by rw [hd_eq v]
  have hC_eq : ∑ v : V, (G.neighborSet v).ncard ^ 3 = ∑ v : V, (N v).card ^ 3 :=
    Finset.sum_congr rfl fun v _ => by rw [hd_eq v]
  rw [hD_eq, hC_eq]
  have hcast : ((3 * n * ∑ v : V, (N v).card ^ 2 + 8 * G.edgeSet.ncard ^ 2 : ℕ) : ℤ) <
      ((2 * n ^ 2 * G.edgeSet.ncard + 6 * ∑ v : V, (N v).card ^ 3 : ℕ) : ℤ) := by
    push_cast; exact hineq_z
  exact_mod_cast hcast


/- ## Section 2: Elementary structural & complement-neighborhood bounds -/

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

/-- Subcase B1 (`∀ u ~ v, 2 (d(u) + d(v)) ≤ n`) immediately implies `2 D ≤ n e` and `8 e ≤ n^2`. -/
lemma subcaseB1_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    (hB1 : ∀ u v : V, G.Adj u v →
      2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V) :
    2 * (∑ v, (G.neighborSet v).ncard ^ 2) ≤ Fintype.card V * G.edgeSet.ncard ∧
    8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let d : V → ℕ := fun v => #((Finset.univ : Finset V).filter (G.Adj v))
  have hd : ∀ v, (G.neighborSet v).ncard = d v := ncard_neighborSet_eq_card_filter G
  have hsum_d : ∑ v : V, d v = 2 * e := by
    have h := two_mul_edgeSet_ncard G
    change 2 * e = ∑ v : V, (G.neighborSet v).ncard at h
    rw [h]; apply Finset.sum_congr rfl; intro v _; exact (hd v).symm
  have hD_eq : (∑ v : V, (G.neighborSet v).ncard ^ 2) = ∑ v : V, d v ^ 2 :=
    Finset.sum_congr rfl (fun v _ => by rw [hd v])
  have h2D : 2 * (∑ v : V, d v ^ 2) ≤ n * e := by
    have hsum_le : (∑ u : V, ∑ v : V, if G.Adj u v then 2 * (d u + d v) else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then n else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs with h
      · have := hB1 u v h; rwa [hd u, hd v] at this
      · exact le_refl 0
    have hRHS : (∑ u : V, ∑ v : V, if G.Adj u v then n else 0) = 2 * n * e := by
      have : ∀ u : V, (∑ v : V, if G.Adj u v then n else 0) = d u * n := by
        intro u; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      simp_rw [this, ← Finset.sum_mul, hsum_d]; ring
    have hLHS : (∑ u : V, ∑ v : V, if G.Adj u v then 2 * (d u + d v) else 0) =
        4 * (∑ v : V, d v ^ 2) := by
      have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then d u else 0) = ∑ u : V, d u ^ 2 := by
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
      have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then d v else 0) = ∑ v : V, d v ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        have : (∑ u : V, if G.Adj u v then d v else 0) = ∑ u : V, if G.Adj v u then d v else 0 :=
          Finset.sum_congr rfl (fun u _ => by simp [G.adj_comm])
        rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
      have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then 2 * (d u + d v) else 0) =
          2 * (∑ u : V, ∑ v : V, if G.Adj u v then d u else 0) +
          2 * (∑ u : V, ∑ v : V, if G.Adj u v then d v else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        split_ifs <;> ring
      rw [hsplit, h1, h2]; ring
    rw [hLHS, hRHS] at hsum_le
    linarith
  have hcs : 4 * e ^ 2 ≤ n * (∑ v : V, d v ^ 2) := by
    have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ v : V, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : (∑ u : V, ∑ v : V, ((d u : ℤ) - (d v : ℤ)) ^ 2) =
        2 * (n : ℤ) * ((∑ v : V, d v ^ 2 : ℕ) : ℤ) - 2 * (2 * (e : ℤ)) ^ 2 := by
      have h1 : ∀ u v : V, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (d u : ℤ) ^ 2 + (d v : ℤ) ^ 2 - 2 * ((d u : ℤ) * (d v : ℤ)) := fun u v => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      have hd_z : (∑ v : V, (d v : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
      have hD_z : (∑ v : V, (d v : ℤ) ^ 2) = ((∑ v : V, d v ^ 2 : ℕ) : ℤ) := by simp
      rw [hd_z, hD_z]; dsimp [n]; ring
    have hcs_z : 4 * (e : ℤ) ^ 2 ≤ (n : ℤ) * ((∑ v : V, d v ^ 2 : ℕ) : ℤ) := by linarith
    exact_mod_cast hcs_z
  refine ⟨by rwa [hD_eq], ?_⟩
  by_cases he0 : e = 0
  · simp [he0]
  · have h8e2 : 8 * e ^ 2 ≤ n ^ 2 * e := by nlinarith
    have he_pos : 0 < e := Nat.pos_of_ne_zero he0
    nlinarith

/-- Asymmetric bipartite cut bound for a heavy edge `u ~ v` (`n < 2 * (d(u) + d(v))`). -/
lemma heavy_edge_bipartite_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    Fintype.card V ^ 2 * (G.neighborSet v).ncard <
      25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard *
        (Fintype.card V - 2 * (G.neighborSet u).ncard) := by
  classical
  set n := Fintype.card V
  let Nu : Finset V := (Finset.univ : Finset V).filter (G.Adj u)
  let Nv : Finset V := (Finset.univ : Finset V).filter (G.Adj v)
  have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro z hzu hzv
    exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hzv).2
      (Finset.mem_filter.mp hzu).2
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdv_pos : 0 < #Nv := by omega
  let c : ℚ := ((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ)
  have hNv_qpos : (0 : ℚ) < (#Nv : ℚ) := by exact_mod_cast hdv_pos
  have hc_pos : 0 < c := by
    dsimp [c]; apply div_pos _ hNv_qpos
    have : 2 * (#Nu : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 2 * #Nu < n)
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hNv_qpos]
    have : (n : ℚ) < 2 * ((#Nu : ℚ) + (#Nv : ℚ)) := by exact_mod_cast (by omega : n < 2 * (#Nu + #Nv))
    linarith
  let x : V → ℚ := fun z => if z ∈ Nu then 1 else if z ∈ Nv then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp [x]; split_ifs
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨hc_pos.le, hc_le1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hsplit : ∑ z : V, x z = ∑ z ∈ Nu ∪ Nv, x z := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz; simp only [Finset.mem_union, not_or] at hz; simp [x, hz.1, hz.2]
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ z ∈ Nu, x z = (#Nu : ℚ) := by
      have : ∀ z ∈ Nu, x z = 1 := fun z hz => by simp [x, hz]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ z ∈ Nv, x z = (#Nv : ℚ) * c := by
      have : ∀ z ∈ Nv, x z = c := fun z hz => by
        have hnot : z ∉ Nu := Finset.disjoint_right.mp hdisj hz
        simp [x, hnot, hz]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]; dsimp [c]; field_simp [hNv_qpos.ne']; linarith
  have hU_set : ((Nu ∪ Nv : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet v := by
    ext z; simp [Nu, Nv, SimpleGraph.mem_neighborSet]
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      c * ((2 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℕ) : ℚ) := by
    rw [← hU_set, two_mul_induce_edgeSet_ncard G (Nu ∪ Nv)]
    have hNu_indep : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2.symm (Finset.mem_filter.mp hb).2
    have hNv_indep : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b := fun a ha b hb =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2.symm (Finset.mem_filter.mp hb).2
    have hpair : ∀ a b : V, (if G.Adj a b then x a * x b else 0) =
        if a ∈ Nu ∪ Nv ∧ b ∈ Nu ∪ Nv ∧ G.Adj a b then c else 0 := by
      intro a b
      by_cases hab : G.Adj a b
      · by_cases ha1 : a ∈ Nu <;> by_cases ha2 : a ∈ Nv <;>
        by_cases hb1 : b ∈ Nu <;> by_cases hb2 : b ∈ Nv
        all_goals
          first
          | exact (Finset.disjoint_left.mp hdisj ha1 ha2).elim
          | exact (Finset.disjoint_left.mp hdisj hb1 hb2).elim
          | exact (hNu_indep a ha1 b hb1 hab).elim
          | exact (hNv_indep a ha2 b hb2 hab).elim
          | simp [x, hab, ha1, ha2, hb1, hb2]
      · simp [hab]
    simp_rw [hpair]
    have hsum_eq : (∑ a : V, ∑ b : V, if a ∈ Nu ∪ Nv ∧ b ∈ Nu ∪ Nv ∧ G.Adj a b then c else 0) =
        ∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then c else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Nu ∪ Nv))]
      · apply Finset.sum_congr rfl; intro a ha
        rw [← Finset.sum_subset (Finset.subset_univ (Nu ∪ Nv))]
        · apply Finset.sum_congr rfl; intro b hb; simp [ha, hb]
        · intro b _ hb; simp [hb]
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
    rw [hsum_eq, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  by_contra hle; push Not at hle
  have hedge : 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) ≤ (n : ℚ) ^ 2 := by
    rw [hquad]
    have hle_q : 25 * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℚ) *
        ((n : ℚ) - 2 * (#Nu : ℚ)) ≤ (n : ℚ) ^ 2 * (#Nv : ℚ) := by
      have hsub : ((n - 2 * #Nu : ℕ) : ℚ) = (n : ℚ) - 2 * (#Nu : ℚ) := by
        rw [Nat.cast_sub (by omega : 2 * #Nu ≤ n)]; push_cast; ring
      rw [← hsub, ← hNu, ← hNv]; exact_mod_cast hle
    dsimp [c]
    have hcast : ((2 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℕ) : ℚ) =
        2 * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℚ) := by push_cast; ring
    rw [hcast]
    have hrew : 25 * (((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ) *
        (2 * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℚ))) =
        (25 * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℚ) *
          ((n : ℚ) - 2 * (#Nu : ℚ))) / (#Nv : ℚ) := by
      field_simp [hNv_qpos.ne']
    rw [hrew, div_le_iff₀ hNv_qpos]
    exact hle_q
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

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

/-- Edge density term `2 * num - den * ab`: non-negative when `den * e ≤ num * n^2`. -/
private def term_e_le (num den : ℤ) (g : G5) : ℤ :=
  if g.ab then 2 * num - den else 2 * num

private lemma sum_term_e_le_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (num den : ℤ)
    (h : den * (G.edgeSet.ncard : ℤ) ≤ num * (Fintype.card V : ℤ) ^ 2) :
    0 ≤ ∑ v : Fin 5 → V, term_e_le num den (mask5 G v) := by
  rw [sum_fin5_eq]
  set n := Fintype.card V
  have hinner : ∀ a b : V,
      (∑ _c : V, ∑ _d : V, ∑ _e : V, term_e_le num den (mkG5 G a b _c _d _e)) =
        (n : ℤ) ^ 3 * (if G.Adj a b then 2 * num - den else 2 * num) := by
    intro a b
    simp only [term_e_le, mkG5, decide_eq_true_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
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
  have hrew : (∑ a : V, ∑ b : V, if G.Adj a b then 2 * num - den else 2 * num) =
      2 * num * (n : ℤ) ^ 2 - den * (∑ a : V, ∑ b : V, if G.Adj a b then (1 : ℤ) else 0) := by
    have : ∀ a b : V, (if G.Adj a b then 2 * num - den else 2 * num) =
        2 * num - den * (if G.Adj a b then (1 : ℤ) else 0) := by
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

/-- Triple-sub-half Case B3 linear term `(1 - 2 * 1[e ∈ N(a) ∪ N(b) ∪ N(c)])`. -/
private def term_tri_cb (md : Nat) (g : G5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && i3idx g.ad g.bd g.cd == md then
    if g.ae || g.be || g.ce then -1 else 1
  else 0

private lemma sum_term_tri_cb_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (md : Nat) :
    0 ≤ ∑ v : Fin 5 → V, term_tri_cb md (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro d _
  dsimp [term_tri_cb, mkG5]
  by_cases hcond : (!decide (G.Adj a b) && !decide (G.Adj a c) && !decide (G.Adj b c) &&
      (i3idx (decide (G.Adj a d)) (decide (G.Adj b d)) (decide (G.Adj c d)) == md)) = true
  · simp only [hcond, ↓reduceIte]
    have hnab : ¬ G.Adj a b := by
      have : (!decide (G.Adj a b)) = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1
      simpa using this
    have hnac : ¬ G.Adj a c := by
      have : (!decide (G.Adj a c)) = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.2
      simpa using this
    have hnbc : ¬ G.Adj b c := by
      have : (!decide (G.Adj b c)) = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
      simpa using this
    classical
    have hU : (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard =
        #((Finset.univ : Finset V).filter (fun e => G.Adj a e ∨ G.Adj b e ∨ G.Adj c e)) := by
      have : G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c =
          (((Finset.univ : Finset V).filter (fun e => G.Adj a e ∨ G.Adj b e ∨ G.Adj c e) : Finset V) : Set V) := by
        ext e; simp [SimpleGraph.mem_neighborSet, or_assoc]
      rw [this, Set.ncard_coe_finset]
    have h1 : ∀ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e) || decide (G.Adj c e)) then (-1 : ℤ) else 1) =
        1 - 2 * (if G.Adj a e ∨ G.Adj b e ∨ G.Adj c e then (1 : ℤ) else 0) := by
      intro e; by_cases h1 : G.Adj a e <;> by_cases h2 : G.Adj b e <;> by_cases h3 : G.Adj c e <;> simp [h1, h2, h3]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlt := hB3 a b c hnab hnac hnbc
    rw [hU] at hlt; omega
  · simp [hcond]

/-- Triple complement-neighborhood `R_{a,b,c}` term for Case B3. -/
private def term_Rabc (g : G5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && !(g.ad || g.bd || g.cd) && !(g.ae || g.be || g.ce) then
    if g.de then 21 else -4
  else 0

private lemma sum_term_Rabc_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hRabc : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (Fintype.card V - (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c))).edgeSet.ncard) :
    0 ≤ ∑ v : Fin 5 → V, term_Rabc (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  by_cases hind : ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c
  · rcases hind with ⟨hnab, hnac, hnbc⟩
    let Uf : Finset V := (Finset.univ : Finset V).filter (fun z => G.Adj a z ∨ G.Adj b z ∨ G.Adj c z)
    let R : Finset V := (Finset.univ : Finset V) \ Uf
    have hR_set : (R : Set V) = Set.univ \ (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c) := by
      ext z; simp [R, Uf, SimpleGraph.mem_neighborSet, or_assoc]
    have hR_card : #R = Fintype.card V - (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard := by
      have hU : (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard = #Uf := by
        have : G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c = (Uf : Set V) := by
          ext z; simp [Uf, SimpleGraph.mem_neighborSet, or_assoc]
        rw [this, Set.ncard_coe_finset]
      dsimp [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ Uf), Finset.card_univ, hU]
    have hmemR : ∀ z : V, z ∈ R ↔ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧ ¬ G.Adj c z := by
      intro z; simp [R, Uf, not_or]
    have hrew : (∑ d : V, ∑ e : V, term_Rabc (mkG5 G a b c d e)) =
        25 * ((2 * (G.induce (R : Set V)).edgeSet.ncard : ℕ) : ℤ) - 4 * ((#R : ℤ) ^ 2) := by
      rw [two_mul_induce_edgeSet_ncard G R]
      have h1 : ∀ d e : V, term_Rabc (mkG5 G a b c d e) =
          if d ∈ R ∧ e ∈ R then (25 * (if G.Adj d e then (1 : ℤ) else 0) - 4) else 0 := by
        intro d e
        dsimp [term_Rabc, mkG5]
        rw [decide_eq_false hnab, decide_eq_false hnac, decide_eq_false hnbc]
        change (if (true && !(decide (G.Adj a d) || decide (G.Adj b d) || decide (G.Adj c d)) &&
            !(decide (G.Adj a e) || decide (G.Adj b e) || decide (G.Adj c e))) = true then
            if decide (G.Adj d e) = true then (21 : ℤ) else -4 else 0) = _
        rw [Bool.true_and]
        by_cases hd : d ∈ R <;> by_cases he : e ∈ R
        · have hd' : (!(decide (G.Adj a d) || decide (G.Adj b d) || decide (G.Adj c d))) = true := by
            have h := (hmemR d).mp hd
            rw [decide_eq_false h.1, decide_eq_false h.2.1, decide_eq_false h.2.2]; rfl
          have he' : (!(decide (G.Adj a e) || decide (G.Adj b e) || decide (G.Adj c e))) = true := by
            have h := (hmemR e).mp he
            rw [decide_eq_false h.1, decide_eq_false h.2.1, decide_eq_false h.2.2]; rfl
          rw [hd', he', Bool.and_self, if_pos rfl]
          rw [if_pos (show d ∈ R ∧ e ∈ R from ⟨hd, he⟩)]
          by_cases hde : G.Adj d e
          · rw [decide_eq_true hde, if_pos rfl, if_pos hde]; ring
          · rw [decide_eq_false hde, if_neg (by decide), if_neg hde]; ring
        · have he' : (!(decide (G.Adj a e) || decide (G.Adj b e) || decide (G.Adj c e))) = false := by
            by_cases h1 : G.Adj a e
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b e
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · by_cases h3 : G.Adj c e
                · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3]; rfl
                · exact absurd ((hmemR e).mpr ⟨h1, h2, h3⟩) he
          rw [he', Bool.and_false, if_neg (by decide), if_neg (fun h => he h.2)]
        · have hd' : (!(decide (G.Adj a d) || decide (G.Adj b d) || decide (G.Adj c d))) = false := by
            by_cases h1 : G.Adj a d
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b d
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · by_cases h3 : G.Adj c d
                · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3]; rfl
                · exact absurd ((hmemR d).mpr ⟨h1, h2, h3⟩) hd
          rw [hd', Bool.false_and, if_neg (by decide), if_neg (fun h => hd h.1)]
        · have hd' : (!(decide (G.Adj a d) || decide (G.Adj b d) || decide (G.Adj c d))) = false := by
            by_cases h1 : G.Adj a d
            · rw [decide_eq_true h1]; rfl
            · by_cases h2 : G.Adj b d
              · rw [decide_eq_false h1, decide_eq_true h2]; rfl
              · by_cases h3 : G.Adj c d
                · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3]; rfl
                · exact absurd ((hmemR d).mpr ⟨h1, h2, h3⟩) hd
          rw [hd', Bool.false_and, if_neg (by decide), if_neg (fun h => hd h.1)]
      simp_rw [h1]
      have hsub : (∑ d : V, ∑ e : V, if d ∈ R ∧ e ∈ R then (25 * (if G.Adj d e then (1 : ℤ) else 0) - 4) else 0) =
          ∑ d ∈ R, ∑ e ∈ R, (25 * (if G.Adj d e then (1 : ℤ) else 0) - 4) := by
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · apply Finset.sum_congr rfl; intro d hd
          rw [← Finset.sum_subset (Finset.subset_univ R)]
          · apply Finset.sum_congr rfl; intro e he; simp [hd, he]
          · intro e _ he; simp [he]
        · intro d _ hd; apply Finset.sum_eq_zero; intro e _; simp [hd]
      rw [hsub]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sum, Finset.mul_sum]; ring
    rw [hrew, hR_set, hR_card]
    have hlt := hRabc a b c hnab hnac hnbc
    have hlt_z : 2 * ((Fintype.card V - (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard : ℕ) : ℤ) ^ 2 <
        25 * ((G.induce (Set.univ \ (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c))).edgeSet.ncard : ℤ) := by
      exact_mod_cast hlt
    push_cast; linarith
  · have hz : ∀ d e : V, term_Rabc (mkG5 G a b c d e) = 0 := by
      intro d e; dsimp [term_Rabc, mkG5]
      have hf : (!decide (G.Adj a b) && !decide (G.Adj a c) && !decide (G.Adj b c)) = false := by
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c <;> simp_all
      simp [hf]
    simp [hz]

/-- All-edges-heavy linear term on edge `(a, b)`: `(2 * 1[e ∈ N(a) ∪ N(b)] - 1)`. -/
private def term_he (pac pad pbc pbd pcd : Bool) (g : G5) : ℤ :=
  if g.ab && g.ac == pac && g.ad == pad && g.bc == pbc && g.bd == pbd && g.cd == pcd then
    if g.ae || g.be then 1 else -1
  else 0

private lemma sum_term_he_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hAllHeavy : ∀ u v : V, G.Adj u v →
      Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (pac pad pbc pbd pcd : Bool) :
    0 ≤ ∑ v : Fin 5 → V, term_he pac pad pbc pbd pcd (mask5 G v) := by
  rw [sum_fin5_eq]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro d _
  dsimp [term_he, mkG5]
  by_cases hcond : (decide (G.Adj a b) && (decide (G.Adj a c) == pac) &&
      (decide (G.Adj a d) == pad) && (decide (G.Adj b c) == pbc) &&
      (decide (G.Adj b d) == pbd) && (decide (G.Adj c d) == pcd)) = true
  · simp only [hcond, ↓reduceIte]
    have hab : G.Adj a b := by
      have : decide (G.Adj a b) = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1.1
      simpa using this
    have hdisj : Disjoint (G.neighborSet a) (G.neighborSet b) := by
      rw [Set.disjoint_left]; intro z hza hzb
      exact not_adj_of_cliqueFree_three hTF hab hzb hza
    have hunion : (G.neighborSet a ∪ G.neighborSet b).ncard =
        (G.neighborSet a).ncard + (G.neighborSet b).ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hneg : (∑ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (1 : ℤ) else -1)) =
        -(∑ e : V, (if (decide (G.Adj a e) || decide (G.Adj b e)) then (-1 : ℤ) else 1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
    rw [hneg, sum_caseB_factor G a b, hunion]
    have := hAllHeavy a b hab; omega
  · simp [hcond]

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

/- ## Section 6: Certificate FA3 (`8 * e < n^2` in triple-sub-half Case B3) -/

private def fa3_w_1a (x : Nat) : ℤ := match x with | 0 => 2 | 1 => -2 | 2 => -5 | 3 => -10 | _ => 5
private def fa3_w_cbl (x : Nat) : ℤ := match x with | 0 => -9 | 1 => 14 | 2 => 14 | _ => 20
private def fa3_w_1b (x : Nat) : ℤ := match x with | 0 => -6 | 1 => 6 | 2 => 10 | 3 => 0 | _ => 1
private def fa3_w_1c (x : Nat) : ℤ := match x with | 0 => -1 | 1 => 3 | 2 => -3 | 3 => -20 | _ => 10
private def fa3_w_1d (x : Nat) : ℤ := match x with | 0 => 4 | 1 => -3 | 2 => -10 | 3 => -4 | _ => 1
private def fa3_w_i3 (x : Nat) : ℤ := match x with | 0 => 4 | 1 => -9 | 2 => -9 | 3 => 10 | 4 => -9 | 5 => 10 | 6 => 10 | _ => -8
private def fa3_w_k1 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => -10 | 2 => 10 | 3 => 0 | 4 => 6 | _ => -6
private def fa3_w_k2 (x : Nat) : ℤ := match x with | 0 => -7 | 1 => 2 | 2 => 2 | 3 => 20 | 4 => 5 | _ => 5
private def fa3_w_de (x : Nat) : ℤ := match x with | 0 => -7 | 1 => 7 | _ => 10

private def certFA3 (g : G5) : ℤ :=
  3917 * term_e_ge 1 8 g +
  15373 * term_Rab 3 g +
  709493 * term_tri_cb 3 g +
  76377 * term_tri_cb 7 g +
  9896 * term_Rabc g +
  196 * term_sos_1v fa3_w_1a g +
  305 * term_sos_caseB_loc fa3_w_cbl g +
  592 * term_sos_1v fa3_w_1b g +
  298 * term_sos_1v fa3_w_1c g +
  16 * term_sos_1v fa3_w_1d g +
  2 * term_sos_I3 fa3_w_i3 g +
  794 * term_sos_K2I1 fa3_w_k1 g +
  666 * term_sos_K2I1 fa3_w_k2 g +
  123 * term_sos_deg25_e fa3_w_de g

private lemma certFA3_neg : ∀ k : Fin 14, symEval certFA3 (canonG5 k.val) < 0 := by
  decide +kernel

/-- Triple-sub-half Case B3 edge ceiling: `8 * e < n^2` (`e < 0.125 n^2`). -/
theorem caseB3_edge_lt_eighth {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hRab : ∀ u w : V, ¬ G.Adj u w →
      2 * (Fintype.card V - (G.neighborSet u ∪ G.neighborSet w).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet w))).edgeSet.ncard)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hRabc : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (Fintype.card V - (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c))).edgeSet.ncard) :
    8 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  by_contra hge; push Not at hge
  apply flag5_refute G hTF hn certFA3 _ certFA3_neg
  dsimp [certFA3]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := sum_term_e_ge_nonneg G 1 8 (by rw [one_mul]; exact_mod_cast hge)
  have h1 := sum_term_Rab_nonneg G hRab 3
  have h2 := sum_term_tri_cb_nonneg G hB3 3
  have h3 := sum_term_tri_cb_nonneg G hB3 7
  have h4 := sum_term_Rabc_nonneg G hRabc
  have h5 := sum_term_sos_1v_nonneg G fa3_w_1a
  have h6 := sum_term_sos_caseB_loc_nonneg G hB fa3_w_cbl
  have h7 := sum_term_sos_1v_nonneg G fa3_w_1b
  have h8 := sum_term_sos_1v_nonneg G fa3_w_1c
  have h9 := sum_term_sos_1v_nonneg G fa3_w_1d
  have h10 := sum_term_sos_I3_nonneg G fa3_w_i3
  have h11 := sum_term_sos_K2I1_nonneg G fa3_w_k1
  have h12 := sum_term_sos_K2I1_nonneg G fa3_w_k2
  have h13 := sum_term_sos_deg25_e_nonneg G hdeg fa3_w_de
  linarith

/- ## Section 7: Certificate FA4 (`57 * n^2 < 500 * e` in all-edges-heavy Case B) -/

private def fa4_w_k1 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => 10 | 2 => -10 | 3 => 0 | 4 => -2 | _ => 2
private def fa4_w_1v (x : Nat) : ℤ := match x with | 0 => 0 | 1 => -11 | 2 => -1 | 3 => 20 | _ => 12
private def fa4_w_k2 (x : Nat) : ℤ := match x with | 0 => -5 | 1 => 6 | 2 => 6 | 3 => 10 | 4 => -3 | _ => -3
private def fa4_w_k3 (x : Nat) : ℤ := match x with | 0 => 0 | 1 => 3 | 2 => -3 | 3 => 0 | 4 => -10 | _ => 10
private def fa4_w_de1 (x : Nat) : ℤ := match x with | 0 => -7 | 1 => 10 | _ => 4
private def fa4_w_i3 (x : Nat) : ℤ := match x with | 0 => 2 | 1 => -8 | 2 => -8 | 3 => 10 | 4 => -8 | 5 => 10 | 6 => 10 | _ => -6
private def fa4_w_de2 (x : Nat) : ℤ := match x with | 0 => -6 | 1 => 3 | _ => 10

private def certFA4 (g : G5) : ℤ :=
  220 * term_e_le 57 500 g +
  6599 * term_Rab 0 g +
  5862 * term_Rab 1 g +
  46791 * term_Rab 3 g +
  393339 * term_he false false false false false g +
  106187 * term_he false false false false true g +
  503928 * term_he false true true false true g +
  851 * term_sos_K2I1 fa4_w_k1 g +
  52 * term_sos_1v fa4_w_1v g +
  377 * term_sos_K2I1 fa4_w_k2 g +
  3205 * term_sos_K2I1 fa4_w_k3 g +
  2030 * term_sos_deg25_e fa4_w_de1 g +
  315 * term_sos_I3 fa4_w_i3 g +
  143 * term_sos_deg25_e fa4_w_de2 g

private lemma certFA4_neg : ∀ k : Fin 14, symEval certFA4 (canonG5 k.val) < 0 := by
  decide +kernel

/-- All-edges-heavy Case B lower edge floor: `57 * n^2 < 500 * e` (`e > 0.114 n^2`). -/
theorem allHeavy_edge_gt_57_500 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V)
    (hRab : ∀ u w : V, ¬ G.Adj u w →
      2 * (Fintype.card V - (G.neighborSet u ∪ G.neighborSet w).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet w))).edgeSet.ncard)
    (hAllHeavy : ∀ u v : V, G.Adj u v →
      Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    57 * Fintype.card V ^ 2 < 500 * G.edgeSet.ncard := by
  by_contra hle; push Not at hle
  apply flag5_refute G hTF hn certFA4 _ certFA4_neg
  dsimp [certFA4]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := sum_term_e_le_nonneg G 57 500 (by exact_mod_cast hle)
  have h1 := sum_term_Rab_nonneg G hRab 0
  have h2 := sum_term_Rab_nonneg G hRab 1
  have h3 := sum_term_Rab_nonneg G hRab 3
  have h4 := sum_term_he_nonneg G hTF hAllHeavy false false false false false
  have h5 := sum_term_he_nonneg G hTF hAllHeavy false false false false true
  have h6 := sum_term_he_nonneg G hTF hAllHeavy false true true false true
  have h7 := sum_term_sos_K2I1_nonneg G fa4_w_k1
  have h8 := sum_term_sos_1v_nonneg G fa4_w_1v
  have h9 := sum_term_sos_K2I1_nonneg G fa4_w_k2
  have h10 := sum_term_sos_K2I1_nonneg G fa4_w_k3
  have h11 := sum_term_sos_deg25_e_nonneg G hdeg fa4_w_de1
  have h12 := sum_term_sos_I3_nonneg G fa4_w_i3
  have h13 := sum_term_sos_deg25_e_nonneg G hdeg fa4_w_de2
  linarith

/- ## Section 8: Main reduction -/

/- ## Section 8: Main reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 V _ G hTF hn12 h934 h5e hmom _hα12 hnoC5 _hnoAnd3 hB hquad _hdeg3
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hn_pos : 0 < Fintype.card V := by omega
  have he_pos : 0 < G.edgeSet.ncard := by
    have : 0 < 934 * Fintype.card V ^ 2 := by positivity
    omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => five_mul_indep_lt_two_mul_card G hTF hH I hI
  have h3col : G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard :=
    fun h3c => three_color_edge_floor G hn_pos hH hα h3c
  have h4col : G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard :=
    fun h4c => four_color_edge_floor G hn_pos hH h3col h4c
  have hq2 : 10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 := by
    have hsum_d : ∑ v : V, ((G.neighborSet v).ncard : ℤ) = 2 * (G.edgeSet.ncard : ℤ) := by
      have h := two_mul_edgeSet_ncard G
      have hz : ((2 * G.edgeSet.ncard : ℕ) : ℤ) = ((∑ v : V, (G.neighborSet v).ncard : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at hz; exact hz.symm
    have hexp : (∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
          ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) =
        6 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) -
        5 * (Fintype.card V : ℤ) * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) +
        (Fintype.card V : ℤ) ^ 3 := by
      have ht : ∀ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
            ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) =
          6 * ((G.neighborSet v).ncard : ℤ) ^ 2 -
          5 * (Fintype.card V : ℤ) * ((G.neighborSet v).ncard : ℤ) + (Fintype.card V : ℤ) ^ 2 :=
        fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hexp, hsum_d] at hquad
    have hcast : ((10 * Fintype.card V * G.edgeSet.ncard : ℕ) : ℤ) <
        ((6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hcub : 3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) :=
    caseB_cubic_moment G hTF he_pos hB
  have hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V :=
    fun v => deg_lt_two_fifths_of_alpha G hTF hα v
  have hRab : ∀ u w : V, ¬ G.Adj u w →
      2 * (Fintype.card V - (G.neighborSet u ∪ G.neighborSet w).ncard) ^ 2 <
        25 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet w))).edgeSet.ncard :=
    fun u w hnuw => complement_edge_lower_bound G hn_pos hH _ (Nat.le_of_lt (hB u w hnuw))
  have hVNa : ∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) *
        (Fintype.card V - 2 * (G.neighborSet v).ncard) :=
    fun v => caseB_complement_nbhd_upper G hTF hn12 hα hB v
  have h83 : 500 * G.edgeSet.ncard < 83 * Fintype.card V ^ 2 :=
    caseB_edge_lt_83_500 G hTF hn_pos hdeg hB hRab
  have h63 : ∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V :=
    caseB_min_deg_lt_63_200 G hTF hn_pos hdeg hB
  by_cases hB1 : ∀ u v : V, G.Adj u v →
      2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ≤ Fintype.card V
  · obtain ⟨h2D, h8e⟩ := subcaseB1_bounds G hB1
    obtain ⟨V', hV1, hV2⟩ := h1 V G hTF hn12 h934 h8e h2D hmom hα h3col h4col hnoC5 hB
      hq2 hcub hVNa h63 hB1
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at hB1
    by_cases hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
        2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V
    · have hRabc : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
          2 * (Fintype.card V - (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) ^ 2 <
            25 * (G.induce (Set.univ \ (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c))).edgeSet.ncard :=
        fun a b c h1 h2 h3 =>
          complement_edge_lower_bound G hn_pos hH _ (Nat.le_of_lt (hB3 a b c h1 h2 h3))
      have h8lt : 8 * G.edgeSet.ncard < Fintype.card V ^ 2 :=
        caseB3_edge_lt_eighth G hTF hn_pos hdeg hB hRab hB3 hRabc
      obtain ⟨V', hV1, hV2⟩ := h2 V G hTF hn12 h934 h8lt hmom hα h3col h4col hnoC5 hB
        hq2 hcub hVNa h63 hB1 hB3
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · push Not at hB3
      by_cases hAllHeavy : ∀ u v : V, G.Adj u v →
          Fintype.card V ≤ 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)
      · have h57 : 57 * Fintype.card V ^ 2 < 500 * G.edgeSet.ncard :=
          allHeavy_edge_gt_57_500 G hTF hn_pos hdeg hRab hAllHeavy
        obtain ⟨V', hV1, hV2⟩ := h3 V G hTF hn12 h57 h83 hmom hα h3col h4col hnoC5 hB
          hq2 hcub hVNa h63 hAllHeavy hB3
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      · push Not at hAllHeavy
        obtain ⟨V', hV1, hV2⟩ := h4 V G hTF hn12 h934 h83 hmom hα h3col h4col hnoC5 hB
          hq2 hcub hVNa h63 hB1 hAllHeavy hB3
        exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1
