import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H1

/-!
# Erdős 128, 5-Colorable / 3-Colorable-`G[R]` Upper Band (`H3.R1.H1.R1.H1`):
# Sub-Half-Edge (`11 / 1000` Complement Floor & `312 / 1000` Degree Cap) vs
# Max-Weight Heavy-Edge (`4 / 575` Complement Floor & Neighborhood Degree Caps)

Splits `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.H1` (`51 / 500 < e / n ^ 2 ≤ 1 / 9`,
`G.Colorable 5`, `¬ G.Colorable 4`, `16 ≤ n`) cleanly on whether `G` has a heavy edge
(`∃ x ~ y, n < 2 * (d(x) + d(y))`):
* `H1`: All edges sub-half (`∀ x ~ y, 2 * (d(x) + d(y)) ≤ n`), proving `2 * ∑ d ^ 2 ≤ n * e`,
  `∀ v, 1000 * d(v) < 312 * n`, `1000 * |C| < 124 * n`, and `11 * n ^ 2 < 1000 * e(G[R])`
  (2.75x the `n ^ 2 / 250` floor) for every Case A pair `(u, w)`.
* `H2`: Maximum-weight heavy edge `x ~ y`, proving `∑ d ^ 2 ≤ (d(x) + d(y)) * e`,
  `∀ a ∈ N(x), d(a) ≤ d(y)`, `∀ b ∈ N(y), d(b) ≤ d(x)`, and `4 * n ^ 2 < 575 * e(G[Uᶜ])`
  (+74% over `n ^ 2 / 250`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1

open Finset SimpleGraph

/-- `H1`: 5-colorable upper band (`51/500 < e/n^2 ≤ 1/9`) with all sub-half edges and `11 * n^2 < 1000 * e(G[R])`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ v, 1000 * d v < 312 * n) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i0)) + #(univ.filter (fun v => c v = j0)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 124 * n ∧
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * eW ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * eW ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      11 * n ^ 2 < 1000 * eW (N u ∪ N w)ᶜ) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: 5-colorable upper band (`51/500 < e/n^2 ≤ 1/9`) with a maximum-weight heavy edge (`4 * n^2 < 575 * e(G[Uᶜ])`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i0)) + #(univ.filter (fun v => c v = j0)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v, 3 * d v ≤ n) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧
      (∀ x' y', G.Adj x' y' → d x' + d y' ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a ∈ N x, d a ≤ d y) ∧ (∀ b ∈ N y, d b ≤ d x) ∧
      23 * (d x + d y) < 14 * n ∧ ¬ (G.induce (N x ∪ N y)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 225 * eW (N x ∪ N y) < 7 * n ^ 2 ∧
      4 * n ^ 2 < 575 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 175 * n ∧
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * eW ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * eW ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      n ^ 2 < 250 * eW (N u ∪ N w)ᶜ) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1

private lemma sum_deg_sq_le_max_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (M : ℕ) (hmax : ∀ x' y' : V, G.Adj x' y' →
      (G.neighborSet x').ncard + (G.neighborSet y').ncard ≤ M) :
    ∑ v : V, (G.neighborSet v).ncard ^ 2 ≤ M * G.edgeSet.ncard := by
  classical
  let d : V → ℕ := fun v => (G.neighborSet v).ncard
  have hd_eq : ∀ v : V, d v = #(Finset.univ.filter (G.Adj v)) :=
    fun v => ncard_neighborSet_eq_card_filter G v
  have h1 : 2 * (∑ v : V, d v ^ 2) =
      ∑ v : V, ∑ w ∈ Finset.univ.filter (G.Adj v), (d v + d w) := by
    have hL : ∑ v : V, ∑ w ∈ Finset.univ.filter (G.Adj v), d v = ∑ v : V, d v ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_const, smul_eq_mul, ← hd_eq v, sq]
    have hR : ∑ v : V, ∑ w ∈ Finset.univ.filter (G.Adj v), d w = ∑ v : V, d v ^ 2 := by
      have hcomm : ∑ v : V, ∑ w ∈ Finset.univ.filter (G.Adj v), d w =
          ∑ w : V, ∑ v ∈ Finset.univ.filter (G.Adj w), d w := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h : G.Adj v w <;> simp [SimpleGraph.adj_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_const, smul_eq_mul, ← hd_eq w, sq]
    simp_rw [Finset.sum_add_distrib]
    omega
  have h2 : ∑ v : V, ∑ w ∈ Finset.univ.filter (G.Adj v), (d v + d w) ≤
      ∑ v : V, ∑ _w ∈ Finset.univ.filter (G.Adj v), M := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w hw => ?_
    exact hmax v w (Finset.mem_filter.mp hw).2
  have h3 : ∑ v : V, ∑ _w ∈ Finset.univ.filter (G.Adj v), M = M * (2 * G.edgeSet.ncard) := by
    have hsum : ∑ v : V, #(Finset.univ.filter (G.Adj v)) = 2 * G.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard G]
      exact Finset.sum_congr rfl fun v _ => (hd_eq v).symm
    calc ∑ v : V, ∑ _w ∈ Finset.univ.filter (G.Adj v), M
        = ∑ v : V, #(Finset.univ.filter (G.Adj v)) * M := by
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, smul_eq_mul]
      _ = (∑ v : V, #(Finset.univ.filter (G.Adj v))) * M := by rw [← Finset.sum_mul]
      _ = M * (2 * G.edgeSet.ncard) := by rw [hsum, mul_comm]
  have hmul : M * (2 * G.edgeSet.ncard) = 2 * (M * G.edgeSet.ncard) := by ring
  have hle : 2 * (∑ v : V, d v ^ 2) ≤ 2 * (M * G.edgeSet.ncard) := by omega
  have hle2 : ∑ v : V, d v ^ 2 ≤ M * G.edgeSet.ncard := Nat.le_of_mul_le_mul_left hle (by decide)
  exact hle2

private lemma three_part_weighted_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V) (hxy : G.Adj x y)
    (xA xB xR : ℚ)
    (hxA0 : 0 ≤ xA) (hxA1 : xA ≤ 1)
    (hxB0 : 0 ≤ xB) (hxB1 : xB ≤ 1)
    (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hmass : (Fintype.card V : ℚ) / 2 ≤
      xA * ((Finset.univ.filter (G.Adj x)).card : ℚ) +
      xB * ((Finset.univ.filter (G.Adj y)).card : ℚ) +
      xR * ((Finset.univ \ (Finset.univ.filter (G.Adj x) ∪ Finset.univ.filter (G.Adj y))).card : ℚ)) :
    let Af := Finset.univ.filter (G.Adj x)
    let Bf := Finset.univ.filter (G.Adj y)
    let Rf := Finset.univ \ (Af ∪ Bf)
    let eAB : ℚ := ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ)
    let eAR : ℚ := ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)
    let eBR : ℚ := ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)
    let eR : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
    50 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xR * xR * eR) >
      (Fintype.card V : ℚ) ^ 2 := by
  intro Af Bf Rf eAB eAR eBR eR
  have hdisj_AB : Disjoint Af Bf := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hz1).2.symm hxy
      (Finset.mem_filter.mp hz2).2.symm
  have hdisj_R : Disjoint (Af ∪ Bf) Rf := disjoint_sdiff_self_right
  have huniv : Af ∪ Bf ∪ Rf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hA_ind : ∀ a ∈ Af, ∀ b ∈ Af, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hB_ind : ∀ a ∈ Bf, ∀ b ∈ Bf, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  let w : V → ℚ := fun z => if z ∈ Af then xA else if z ∈ Bf then xB else xR
  have hbox : ∀ z : V, 0 ≤ w z ∧ w z ≤ 1 := by
    intro z; dsimp only [w]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hsum_w : ∑ z : V, w z =
      xA * (#Af : ℚ) + xB * (#Bf : ℚ) + xR * (#Rf : ℚ) := by
    have h1 : ∑ z : V, w z = (∑ z ∈ Af, w z) + (∑ z ∈ Bf, w z) + (∑ z ∈ Rf, w z) := by
      conv_lhs => rw [← huniv]
      rw [Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB]
    rw [h1]
    have hA : ∑ z ∈ Af, w z = xA * (#Af : ℚ) := by
      have hsub : ∀ z ∈ Af, w z = xA := fun z hz => by dsimp only [w]; simp [hz]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hB : ∑ z ∈ Bf, w z = xB * (#Bf : ℚ) := by
      have hsub : ∀ z ∈ Bf, w z = xB := fun z hz => by
        have hnotA : z ∉ Af := Finset.disjoint_right.mp hdisj_AB hz
        dsimp only [w]; simp [hnotA, hz]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hR : ∑ z ∈ Rf, w z = xR * (#Rf : ℚ) := by
      have hsub : ∀ z ∈ Rf, w z = xR := fun z hz => by
        have hnotU : z ∉ Af ∪ Bf := Finset.disjoint_right.mp hdisj_R hz
        have hnotA : z ∉ Af := fun h => hnotU (Finset.mem_union_left _ h)
        have hnotB : z ∉ Bf := fun h => hnotU (Finset.mem_union_right _ h)
        dsimp only [w]; simp [hnotA, hnotB]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hA, hB, hR]
  have hedge_w : ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) =
      2 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xR * xR * eR) := by
    have hsplit : ∀ S T : Finset V,
        ∀ cS cT : ℚ, (∀ s ∈ S, w s = cS) → (∀ t ∈ T, w t = cT) →
        ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then w s * w t else 0) =
          cS * cT * ((∑ s ∈ S, #(T.filter (G.Adj s)) : ℕ) : ℚ) := by
      intro S T cS cT hS hT
      have h1 : ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then w s * w t else 0) =
          ∑ s ∈ S, cS * cT * (#(T.filter (G.Adj s)) : ℚ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        by_cases h : G.Adj s t <;> simp [h, hS s hs, hT t ht]
      rw [h1, ← Finset.mul_sum, Nat.cast_sum]
    have hzero : ∀ S T : Finset V, (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
        ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then w s * w t else 0) = 0 := by
      intro S T hno
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => by simp [hno s hs t ht]
    have hsym : ∀ S T : Finset V,
        ∑ s ∈ S, #(T.filter (G.Adj s)) = ∑ t ∈ T, #(S.filter (G.Adj t)) := by
      intro S T; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : G.Adj s t <;> simp [SimpleGraph.adj_comm]
    have hwA : ∀ z ∈ Af, w z = xA := fun z hz => by dsimp only [w]; simp [hz]
    have hwB : ∀ z ∈ Bf, w z = xB := fun z hz => by
      have hnotA : z ∉ Af := Finset.disjoint_right.mp hdisj_AB hz
      dsimp only [w]; simp [hnotA, hz]
    have hwR : ∀ z ∈ Rf, w z = xR := fun z hz => by
      have hnotU : z ∉ Af ∪ Bf := Finset.disjoint_right.mp hdisj_R hz
      have hnotA : z ∉ Af := fun h => hnotU (Finset.mem_union_left _ h)
      have hnotB : z ∉ Bf := fun h => hnotU (Finset.mem_union_right _ h)
      dsimp only [w]; simp [hnotA, hnotB]
    have hinner : ∀ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) =
        (∑ v ∈ Af, if G.Adj u v then w u * w v else 0) +
        (∑ v ∈ Bf, if G.Adj u v then w u * w v else 0) +
        (∑ v ∈ Rf, if G.Adj u v then w u * w v else 0) := by
      intro u; conv_lhs => rw [← huniv]
      rw [Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB]
    simp_rw [hinner]
    conv_lhs => rw [← huniv]
    rw [Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB]
    simp_rw [Finset.sum_add_distrib]
    rw [hzero Af Af hA_ind, hzero Bf Bf hB_ind,
        hsplit Af Bf xA xB hwA hwB,
        hsplit Bf Af xB xA hwB hwA,
        hsplit Af Rf xA xR hwA hwR,
        hsplit Rf Af xR xA hwR hwA,
        hsplit Bf Rf xB xR hwB hwR,
        hsplit Rf Bf xR xB hwR hwB,
        hsplit Rf Rf xR xR hwR hwR,
        ← hsym Af Bf, ← hsym Af Rf, ← hsym Bf Rf]
    dsimp only [eAB, eAR, eBR, eR]; ring
  by_contra hle; push_neg at hle
  have hspar := fractional_sparse_half_half G w hbox (by rw [hsum_w]; linarith)
    (by rw [hedge_w]; linarith)
  rcases hspar with ⟨V', hV1, hV2⟩
  exact absurd (hH V' hV1) (not_lt.mpr hV2)

private lemma heavy_edge_eR_575 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hn16 : 16 ≤ Fintype.card V)
    (h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V) (hxy : G.Adj x y)
    (hhe : Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard))
    (hu23 : 23 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 14 * Fintype.card V) :
    4 * Fintype.card V ^ 2 < 575 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn_def
  let Af : Finset V := Finset.univ.filter (G.Adj x)
  let Bf : Finset V := Finset.univ.filter (G.Adj y)
  let Rf : Finset V := Finset.univ \ (Af ∪ Bf)
  have hdisj_AB : Disjoint Af Bf := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hz1).2.symm hxy
      (Finset.mem_filter.mp hz2).2.symm
  have hdisj_R : Disjoint (Af ∪ Bf) Rf := disjoint_sdiff_self_right
  have huniv : Af ∪ Bf ∪ Rf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdx : (G.neighborSet x).ncard = #Af := ncard_neighborSet_eq_card_filter G x
  have hdy : (G.neighborSet y).ncard = #Bf := ncard_neighborSet_eq_card_filter G y
  have hR_set : (G.neighborSet x ∪ G.neighborSet y)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Af, Bf, SimpleGraph.mem_neighborSet]
  have hcard_sum : #Af + #Bf + #Rf = n := by
    have h1 := Finset.card_union_of_disjoint hdisj_R
    rw [huniv, Finset.card_univ, Finset.card_union_of_disjoint hdisj_AB] at h1
    omega
  have hdx347 : 1000 * #Af < 347 * n := by
    rw [← hdx]; exact hα347 (G.neighborSet x) (fun a ha b hb _ hab =>
      not_adj_of_cliqueFree_three hTF ha hab hb)
  have hdy347 : 1000 * #Bf < 347 * n := by
    rw [← hdy]; exact hα347 (G.neighborSet y) (fun a ha b hb _ hab =>
      not_adj_of_cliqueFree_three hTF ha hab hb)
  set nq : ℚ := (n : ℚ)
  set aq : ℚ := (#Af : ℚ)
  set bq : ℚ := (#Bf : ℚ)
  set rq : ℚ := (#Rf : ℚ)
  set uq : ℚ := aq + bq
  set eq_tot : ℚ := (G.edgeSet.ncard : ℚ)
  set eAB : ℚ := ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ)
  set eAR : ℚ := ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)
  set eBR : ℚ := ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)
  set eR : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
  have hn_pos : (0 : ℚ) < nq := by dsimp only [nq]; exact_mod_cast (by omega : 0 < n)
  have hsum_q : uq + rq = nq := by
    dsimp only [uq, aq, bq, rq, nq]; exact_mod_cast hcard_sum
  have hhe_q : nq < 2 * uq := by
    dsimp only [nq, uq, aq, bq]; rw [hdx, hdy] at hhe; exact_mod_cast hhe
  have hu23_q : 23 * uq < 14 * nq := by
    dsimp only [nq, uq, aq, bq]; rw [hdx, hdy] at hu23; exact_mod_cast hu23
  have ha347 : 1000 * aq < 347 * nq := by dsimp only [aq, nq]; exact_mod_cast hdx347
  have hb347 : 1000 * bq < 347 * nq := by dsimp only [bq, nq]; exact_mod_cast hdy347
  have h9e_q : 9 * eq_tot ≤ nq ^ 2 := by dsimp only [eq_tot, nq]; exact_mod_cast h9e
  have ha_pos : 0 < aq := by linarith only [hhe_q, hb347, hn_pos]
  have hb_pos : 0 < bq := by linarith only [hhe_q, ha347, hn_pos]
  have hr_pos : 0 < rq := by linarith only [hsum_q, hu23_q, hn_pos]
  have heR_eq : eR = ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ) := by
    rw [hR_set]
    have h2 := two_mul_induce_edgeSet_ncard G Rf
    have h2q : (2 : ℚ) * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ) =
        ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) := by exact_mod_cast h2
    dsimp only [eR]; linarith
  have hetot_eq : eAB + eAR + eBR + eR = eq_tot := by
    have hA_i : ∀ a ∈ Af, ∀ b ∈ Af, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hB_i : ∀ a ∈ Bf, ∀ b ∈ Bf, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hsym : ∀ S T : Finset V,
        ∑ s ∈ S, #(T.filter (G.Adj s)) = ∑ t ∈ T, #(S.filter (G.Adj t)) := by
      intro S T; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : G.Adj s t <;> simp [SimpleGraph.adj_comm]
    have hdeg_split : ∀ z : V, #(Finset.univ.filter (G.Adj z)) =
        #(Af.filter (G.Adj z)) + #(Bf.filter (G.Adj z)) + #(Rf.filter (G.Adj z)) := by
      intro z
      have hf : Finset.univ.filter (G.Adj z) =
          Af.filter (G.Adj z) ∪ Bf.filter (G.Adj z) ∪ Rf.filter (G.Adj z) := by
        rw [← Finset.filter_union, ← Finset.filter_union, huniv]
      rw [hf, Finset.card_union_of_disjoint (by
          rw [← Finset.filter_union]; exact Finset.disjoint_filter_filter hdisj_R),
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AB)]
    have hzero : ∀ S : Finset V, (∀ s ∈ S, ∀ t ∈ S, ¬ G.Adj s t) →
        ∑ s ∈ S, #(S.filter (G.Adj s)) = 0 := by
      intro S hno
      refine Finset.sum_eq_zero fun s hs => Finset.card_eq_zero.mpr ?_
      rw [Finset.filter_eq_empty_iff]; exact fun t ht => hno s hs t ht
    have h2e : 2 * G.edgeSet.ncard =
        2 * (∑ a ∈ Af, #(Bf.filter (G.Adj a))) + 2 * (∑ a ∈ Af, #(Rf.filter (G.Adj a))) +
        2 * (∑ b ∈ Bf, #(Rf.filter (G.Adj b))) + ∑ z ∈ Rf, #(Rf.filter (G.Adj z)) := by
      have h2' : 2 * G.edgeSet.ncard = ∑ v : V, #(Finset.univ.filter (G.Adj v)) := by
        rw [two_mul_edgeSet_ncard G]
        exact Finset.sum_congr rfl fun v _ => ncard_neighborSet_eq_card_filter G v
      rw [h2']
      simp_rw [hdeg_split]
      rw [← huniv, Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB]
      simp_rw [Finset.sum_add_distrib]
      rw [hzero Af hA_i, hzero Bf hB_i, ← hsym Af Bf, ← hsym Af Rf, ← hsym Bf Rf]
      omega
    have h2q : (2 : ℚ) * eq_tot = 2 * eAB + 2 * eAR + 2 * eBR + 2 * eR := by
      dsimp only [eq_tot, eAB, eAR, eBR, eR]
      have hcast : (2 : ℚ) * (G.edgeSet.ncard : ℚ) =
          2 * ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ) +
          2 * ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ) +
          2 * ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ) +
          ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) := by exact_mod_cast h2e
      linarith
    linarith
  have hAB1 : bq * nq ^ 2 < 25 * (nq - 2 * aq) * eAB := by
    set t : ℚ := (nq / 2 - aq) / bq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [ha347, hn_pos]) (le_of_lt hb_pos)
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hhe_q])
    have hmass : nq / 2 ≤ 1 * aq + t * bq + 0 * rq := by
      have : t * bq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      linarith only [this]
    have hcut := three_part_weighted_cut G hTF hH x y hxy 1 t 0
      (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) hmass
    have hsimp : 1 * t * eAB + 1 * 0 * eAR + t * 0 * eBR + 0 * 0 * eR = t * eAB := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hb_pos
    have htb : t * bq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
    have hre : 50 * (t * eAB) * bq = 25 * (nq - 2 * aq) * eAB := by
      calc 50 * (t * eAB) * bq = 50 * (t * bq) * eAB := by ring
        _ = 50 * (nq / 2 - aq) * eAB := by rw [htb]
        _ = 25 * (nq - 2 * aq) * eAB := by ring
    linarith only [hmul, hre]
  have hAB2 : aq * nq ^ 2 < 25 * (nq - 2 * bq) * eAB := by
    set t : ℚ := (nq / 2 - bq) / aq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hb347, hn_pos]) (le_of_lt ha_pos)
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr (by linarith only [hhe_q])
    have hmass : nq / 2 ≤ t * aq + 1 * bq + 0 * rq := by
      have : t * aq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [this]
    have hcut := three_part_weighted_cut G hTF hH x y hxy t 1 0
      ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : t * 1 * eAB + t * 0 * eAR + 1 * 0 * eBR + 0 * 0 * eR = t * eAB := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut ha_pos
    have hta : t * aq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
    have hre : 50 * (t * eAB) * aq = 25 * (nq - 2 * bq) * eAB := by
      calc 50 * (t * eAB) * aq = 50 * (t * aq) * eAB := by ring
        _ = 50 * (nq / 2 - bq) * eAB := by rw [hta]
        _ = 25 * (nq - 2 * bq) * eAB := by ring
    linarith only [hmul, hre]
  have heAB_lb : uq * nq ^ 2 < 50 * rq * eAB := by
    have hadd := add_lt_add hAB1 hAB2
    have hre : 25 * (nq - 2 * aq) * eAB + 25 * (nq - 2 * bq) * eAB = 50 * rq * eAB := by
      linear_combination -50 * eAB * hsum_q
    linarith only [hadd, hre]
  have hcutR1 : (uq - nq / 2) * eAR + aq * eR > aq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - rq) / aq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hsum_q, hhe_q]) (le_of_lt ha_pos)
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr (by linarith only [hsum_q, hb347, hn_pos])
    have hmass : nq / 2 ≤ t * aq + 0 * bq + 1 * rq := by
      have : t * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [this]
    have hcut := three_part_weighted_cut G hTF hH x y hxy t 0 1
      ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : t * 0 * eAB + t * 1 * eAR + 0 * 1 * eBR + 1 * 1 * eR = t * eAR + eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut ha_pos
    have hta : t * aq = uq - nq / 2 := by
      have : t * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [this, hsum_q]
    have hre : 50 * (t * eAR + eR) * aq = 50 * ((uq - nq / 2) * eAR + aq * eR) := by
      calc 50 * (t * eAR + eR) * aq = 50 * ((t * aq) * eAR + aq * eR) := by ring
        _ = 50 * ((uq - nq / 2) * eAR + aq * eR) := by rw [hta]
    linarith only [hmul, hre]
  have hcutR2 : (uq - nq / 2) * eBR + bq * eR > bq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - rq) / bq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hsum_q, hhe_q]) (le_of_lt hb_pos)
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hsum_q, ha347, hn_pos])
    have hmass : nq / 2 ≤ 0 * aq + t * bq + 1 * rq := by
      have : t * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      linarith only [this]
    have hcut := three_part_weighted_cut G hTF hH x y hxy 0 t 1
      (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) hmass
    have hsimp : 0 * t * eAB + 0 * 1 * eAR + t * 1 * eBR + 1 * 1 * eR = t * eBR + eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hb_pos
    have htb : t * bq = uq - nq / 2 := by
      have : t * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      linarith only [this, hsum_q]
    have hre : 50 * (t * eBR + eR) * bq = 50 * ((uq - nq / 2) * eBR + bq * eR) := by
      calc 50 * (t * eBR + eR) * bq = 50 * ((t * bq) * eBR + bq * eR) := by ring
        _ = 50 * ((uq - nq / 2) * eBR + bq * eR) := by rw [htb]
    linarith only [hmul, hre]
  have hsumR : (uq - nq / 2) * (eAR + eBR) + uq * eR > uq * nq ^ 2 / 50 := by
    have hadd := add_lt_add hcutR1 hcutR2
    have hreL : (uq - nq / 2) * eAR + aq * eR + ((uq - nq / 2) * eBR + bq * eR) =
        (uq - nq / 2) * (eAR + eBR) + uq * eR := by dsimp only [uq]; ring
    have hreR : aq * nq ^ 2 / 50 + bq * nq ^ 2 / 50 = uq * nq ^ 2 / 50 := by dsimp only [uq]; ring
    linarith only [hadd, hreL, hreR]
  have hu_half_pos : 0 < uq - nq / 2 := by linarith only [hhe_q]
  have hrem_le : eAR + eBR ≤ nq ^ 2 / 9 - eAB - eR := by linarith only [hetot_eq, h9e_q]
  have hstep1 : nq / 2 * eR > uq * nq ^ 2 / 50 - (uq - nq / 2) * (nq ^ 2 / 9 - eAB) := by
    have hm := mul_le_mul_of_nonneg_left hrem_le (le_of_lt hu_half_pos)
    nlinarith only [hsumR, hm]
  have hmul_r : 50 * rq * (nq / 2 * eR) >
      50 * rq * (uq * nq ^ 2 / 50) - (uq - nq / 2) * (50 * rq * (nq ^ 2 / 9) - uq * nq ^ 2) := by
    have hm1 := mul_lt_mul_of_pos_left hstep1 (show (0 : ℚ) < 50 * rq by positivity)
    have hm2 := mul_lt_mul_of_pos_left heAB_lb hu_half_pos
    nlinarith only [hm1, hm2]
  have hpoly : 50 * rq * (uq * nq ^ 2 / 50) - (uq - nq / 2) * (50 * rq * (nq ^ 2 / 9) - uq * nq ^ 2) -
      50 * rq * (nq / 2 * (4 * nq ^ 2 / 575)) =
      (14 * nq - 23 * uq) * (77 * nq - 100 * uq) * nq ^ 2 / 414 := by
    have hr_eq : rq = nq - uq := by linarith only [hsum_q]
    rw [hr_eq]; ring
  have hpos_poly : 0 < (14 * nq - 23 * uq) * (77 * nq - 100 * uq) * nq ^ 2 / 414 := by
    have h1 : 0 < 14 * nq - 23 * uq := by linarith only [hu23_q]
    have h2 : 0 < 77 * nq - 100 * uq := by linarith only [hu23_q, hn_pos]
    positivity
  have heR_gt : 4 * nq ^ 2 < 575 * eR := by
    have h1 : 50 * rq * (nq / 2 * (4 * nq ^ 2 / 575)) < 50 * rq * (nq / 2 * eR) := by
      linarith only [hmul_r, hpoly, hpos_poly]
    have hfac : 0 < 25 * rq * nq := by positivity
    nlinarith only [h1, hfac]
  rw [heR_eq] at heR_gt
  dsimp only [nq] at heR_gt
  exact_mod_cast heR_gt


private lemma four_part_cut_subhalf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u w : V) (xA xB xC xR : ℚ)
    (hxA0 : 0 ≤ xA) (hxA1 : xA ≤ 1)
    (hxB0 : 0 ≤ xB) (hxB1 : xB ≤ 1)
    (hxC0 : 0 ≤ xC) (hxC1 : xC ≤ 1)
    (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hmass : (Fintype.card V : ℚ) / 2 ≤
      xA * (((Finset.univ.filter (G.Adj u)) \ (Finset.univ.filter (G.Adj w))).card : ℚ) +
      xB * (((Finset.univ.filter (G.Adj w)) \ (Finset.univ.filter (G.Adj u))).card : ℚ) +
      xC * (((Finset.univ.filter (G.Adj u)) ∩ (Finset.univ.filter (G.Adj w))).card : ℚ) +
      xR * ((Finset.univ \ ((Finset.univ.filter (G.Adj u)) ∪ (Finset.univ.filter (G.Adj w)))).card : ℚ)) :
    let Nu := Finset.univ.filter (G.Adj u)
    let Nw := Finset.univ.filter (G.Adj w)
    let Af := Nu \ Nw
    let Bf := Nw \ Nu
    let Cf := Nu ∩ Nw
    let Rf := Finset.univ \ (Nu ∪ Nw)
    let eAB : ℚ := ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ)
    let eAR : ℚ := ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)
    let eBR : ℚ := ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)
    let eCR : ℚ := ((∑ c ∈ Cf, #(Rf.filter (G.Adj c)) : ℕ) : ℚ)
    let eR : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
    50 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xC * xR * eCR + xR * xR * eR) >
      (Fintype.card V : ℚ) ^ 2 := by
  intro Nu Nw Af Bf Cf Rf eAB eAR eBR eCR eR
  have hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hNw_ind : ∀ a ∈ Nw, ∀ b ∈ Nw, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hd1 : Disjoint Af Bf := disjoint_sdiff_sdiff
  have hd2 : Disjoint (Af ∪ Bf) Cf := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with hA | hB
    · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hz2).2
    · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hz2).1
  have hABC : Af ∪ Bf ∪ Cf = Nu ∪ Nw := by
    ext z; simp only [Af, Bf, Cf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd3 : Disjoint (Af ∪ Bf ∪ Cf) Rf := by rw [hABC]; exact disjoint_sdiff_self_right
  have huniv : Af ∪ Bf ∪ Cf ∪ Rf = Finset.univ := by
    rw [hABC]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  let x : V → ℚ := fun z =>
    if z ∈ Af then xA else if z ∈ Bf then xB else if z ∈ Cf then xC else xR
  have hbox : ∀ z : V, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp only [x]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hxA : ∀ z ∈ Af, x z = xA := fun z hz => by dsimp only [x]; simp [hz]
  have hxB : ∀ z ∈ Bf, x z = xB := fun z hz => by
    have h1 : z ∉ Af := Finset.disjoint_right.mp hd1 hz
    dsimp only [x]; simp [h1, hz]
  have hxC : ∀ z ∈ Cf, x z = xC := fun z hz => by
    have h12 : z ∉ Af ∪ Bf := Finset.disjoint_right.mp hd2 hz
    have hnotA : z ∉ Af := fun h => h12 (Finset.mem_union_left _ h)
    have hnotB : z ∉ Bf := fun h => h12 (Finset.mem_union_right _ h)
    dsimp only [x]; simp [hnotA, hnotB, hz]
  have hxR : ∀ z ∈ Rf, x z = xR := fun z hz => by
    have h123 : z ∉ Af ∪ Bf ∪ Cf := Finset.disjoint_right.mp hd3 hz
    have hnotA : z ∉ Af := fun h => h123 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnotB : z ∉ Bf := fun h => h123 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotC : z ∉ Cf := fun h => h123 (Finset.mem_union_right _ h)
    dsimp only [x]; simp [hnotA, hnotB, hnotC]
  have hsum_x : ∑ z : V, x z =
      xA * (#Af : ℚ) + xB * (#Bf : ℚ) + xC * (#Cf : ℚ) + xR * (#Rf : ℚ) := by
    conv_lhs => rw [← huniv]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_congr rfl hxA, Finset.sum_congr rfl hxB,
      Finset.sum_congr rfl hxC, Finset.sum_congr rfl hxR]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hedge_x : ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) =
      2 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xC * xR * eCR + xR * xR * eR) := by
    have hsplit : ∀ S T : Finset V, ∀ cS cT : ℚ,
        (∀ s ∈ S, x s = cS) → (∀ t ∈ T, x t = cT) →
        ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then x s * x t else 0) =
          cS * cT * ((∑ s ∈ S, #(T.filter (G.Adj s)) : ℕ) : ℚ) := by
      intro S T cS cT hS hT
      have h1 : ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then x s * x t else 0) =
          ∑ s ∈ S, cS * cT * (#(T.filter (G.Adj s)) : ℚ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        by_cases h : G.Adj s t <;> simp [h, hS s hs, hT t ht]
      rw [h1, ← Finset.mul_sum, Nat.cast_sum]
    have hzero : ∀ S T : Finset V, (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
        ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then x s * x t else 0) = 0 := by
      intro S T hno
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => by simp [hno s hs t ht]
    have hsym : ∀ S T : Finset V,
        ∑ s ∈ S, #(T.filter (G.Adj s)) = ∑ t ∈ T, #(S.filter (G.Adj t)) := by
      intro S T; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : G.Adj s t <;> simp [SimpleGraph.adj_comm]
    have hinner : ∀ v : V, ∑ z : V, (if G.Adj v z then x v * x z else 0) =
        (∑ z ∈ Af, if G.Adj v z then x v * x z else 0) +
        (∑ z ∈ Bf, if G.Adj v z then x v * x z else 0) +
        (∑ z ∈ Cf, if G.Adj v z then x v * x z else 0) +
        (∑ z ∈ Rf, if G.Adj v z then x v * x z else 0) := by
      intro v; conv_lhs => rw [← huniv]
      rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    simp_rw [hinner]
    conv_lhs => rw [← huniv]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    simp_rw [Finset.sum_add_distrib]
    rw [hzero Af Af (fun s hs t ht => hNu_ind s (Finset.sdiff_subset hs) t (Finset.sdiff_subset ht)),
        hzero Af Cf (fun s hs t ht => hNu_ind s (Finset.sdiff_subset hs) t (Finset.inter_subset_left ht)),
        hzero Cf Af (fun s hs t ht => hNu_ind s (Finset.inter_subset_left hs) t (Finset.sdiff_subset ht)),
        hzero Cf Cf (fun s hs t ht => hNu_ind s (Finset.inter_subset_left hs) t (Finset.inter_subset_left ht)),
        hzero Bf Bf (fun s hs t ht => hNw_ind s (Finset.sdiff_subset hs) t (Finset.sdiff_subset ht)),
        hzero Bf Cf (fun s hs t ht => hNw_ind s (Finset.sdiff_subset hs) t (Finset.inter_subset_right ht)),
        hzero Cf Bf (fun s hs t ht => hNw_ind s (Finset.inter_subset_right hs) t (Finset.sdiff_subset ht)),
        hsplit Af Bf xA xB hxA hxB, hsplit Bf Af xB xA hxB hxA,
        hsplit Af Rf xA xR hxA hxR, hsplit Rf Af xR xA hxR hxA,
        hsplit Bf Rf xB xR hxB hxR, hsplit Rf Bf xR xB hxR hxB,
        hsplit Cf Rf xC xR hxC hxR, hsplit Rf Cf xR xC hxR hxC,
        hsplit Rf Rf xR xR hxR hxR,
        ← hsym Af Bf, ← hsym Af Rf, ← hsym Bf Rf, ← hsym Cf Rf]
    dsimp only [eAB, eAR, eBR, eCR, eR]; ring
  by_contra hle; push_neg at hle
  have hspar := fractional_sparse_half_half G x hbox (by rw [hsum_x]; linarith)
    (by rw [hedge_x]; linarith)
  rcases hspar with ⟨V', hV1, hV2⟩
  exact absurd (hH V' hV1) (not_lt.mpr hV2)

private lemma subhalf_eR_11_alg {a b c r eAB eAR eBR eR : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc_lt : c < 1 / 8)
    (hr_lo : 9 / 23 < r) (hr_hi : r ≤ 1 / 2)
    (hsum : a + b + c + r = 1)
    (hdu_lt : a + c < 1 / 2) (hdw_lt : b + c < 1 / 2)
    (hcapA : eAB + eAR ≤ a * (1 / 2 - a - c))
    (hcapB : eAB + eBR ≤ b * (1 / 2 - b - c))
    (hAB_lb : (a + b) < 50 * (r - c) * eAB)
    (hcut56 : (1 / 2 - r) * (eAR + eBR) + (a + b) * eR > (1 / 50 : ℚ) * (a + b))
    (hcompA : (1 / 2 - a) * eAR + ((1 / 2 - a) ^ 2 / r) * eR > (1 / 50 : ℚ) * r)
    (hcompB : (1 / 2 - b) * eBR + ((1 / 2 - b) ^ 2 / r) * eR > (1 / 50 : ℚ) * r) :
    (11 / 1000 : ℚ) < eR := by
  set s := a + b
  set d := r - c
  have hs_pos : 0 < s := add_pos ha hb
  have hd_pos : 0 < d := by dsimp only [d]; linarith only [hr_lo, hc_lt]
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hcap_sum : 2 * eAB + eAR + eBR ≤ s * d / 2 := by
    have hadd := add_le_add hcapA hcapB
    have hid : a * (1 / 2 - a - c) + b * (1 / 2 - b - c) - s * d / 2 = -(a - b) ^ 2 / 2 := by
      dsimp only [s, d]; linear_combination -(a + b) / 2 * hsum
    have hsq : -(a - b) ^ 2 / 2 ≤ 0 := by linarith only [sq_nonneg (a - b)]
    linarith only [hadd, hid, hsq]
  have heAB_div : s / (25 * d) < 2 * eAB := by
    rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * d)]
    dsimp only [s, d]; linarith only [hAB_lb]
  have hARBR_ub : eAR + eBR < s * d / 2 - s / (25 * d) := by linarith only [hcap_sum, heAB_div]
  by_cases hr17 : (17 / 40 : ℚ) ≤ r
  · -- Case 1: r ≥ 17/40. Use Cut 5 + Cut 6 and monotonicity of d/2 - 1/(25*d) in d ≤ r.
    have hmon : d / 2 - 1 / (25 * d) ≤ r / 2 - 1 / (25 * r) := by
      rw [← sub_nonneg]
      have hre : r / 2 - 1 / (25 * r) - (d / 2 - 1 / (25 * d)) =
          c * (1 / 2 + 1 / (25 * d * r)) := by
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hrc_ne : r - c ≠ 0 := by dsimp only [d] at hd_pos; linarith only [hd_pos]
        dsimp only [d]; field_simp; ring
      rw [hre]
      exact mul_nonneg hc (by positivity)
    have hARBR_r : eAR + eBR < s * (r / 2 - 1 / (25 * r)) := by
      have h1 : s * d / 2 - s / (25 * d) = s * (d / 2 - 1 / (25 * d)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hmon (le_of_lt hs_pos)
      linarith only [hARBR_ub, h1, h2]
    have hstep : s * eR > s * (1 / 50 - (1 / 2 - r) * (r / 2 - 1 / (25 * r))) := by
      have h12r_nn : 0 ≤ 1 / 2 - r := by linarith only [hr_hi]
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hARBR_r) h12r_nn
      nlinarith only [hcut56, hm]
    have heR_gt : 1 / 50 - (1 / 2 - r) * (r / 2 - 1 / (25 * r)) < eR := by
      nlinarith only [hstep, hs_pos]
    set t : ℚ := r - 17 / 40
    have ht_nn : 0 ≤ t := by dsimp only [t]; linarith only [hr17]
    have hr_t : r = 17 / 40 + t := by dsimp only [t]; ring
    have hdiff : (1 / 50 - (1 / 2 - r) * (r / 2 - 1 / (25 * r))) - 11 / 1000 =
        (500 * t ^ 3 + 775 / 2 * t ^ 2 + 439 / 16 * t + 33 / 640) / (1000 * r) := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      field_simp; rw [hr_t]; ring
    have hpos_d : 0 < (500 * t ^ 3 + 775 / 2 * t ^ 2 + 439 / 16 * t + 33 / 640) / (1000 * r) := by
      positivity
    linarith only [heR_gt, hdiff, hpos_d]
  · -- Case 2: 9/23 < r < 17/40. Use Comp_a + Comp_b via AM-HM and 30-term positive Bernstein!
    push_neg at hr17
    have h12a : 0 < 1 / 2 - a := by linarith only [hdu_lt, hc]
    have h12b : 0 < 1 / 2 - b := by linarith only [hdw_lt, hc]
    have h12ab : (1 / 2 - a) + (1 / 2 - b) = r + c := by linarith only [hsum]
    have hrc_pos : 0 < r + c := by linarith only [hr_pos, hc]
    have hcA' : eAR + ((1 / 2 - a) / r) * eR > (1 / 50 : ℚ) * r / (1 / 2 - a) := by
      rw [gt_iff_lt, div_lt_iff₀ h12a]
      have hre : (eAR + (1 / 2 - a) / r * eR) * (1 / 2 - a) =
          (1 / 2 - a) * eAR + (1 / 2 - a) ^ 2 / r * eR := by ring
      linarith only [hcompA, hre]
    have hcB' : eBR + ((1 / 2 - b) / r) * eR > (1 / 50 : ℚ) * r / (1 / 2 - b) := by
      rw [gt_iff_lt, div_lt_iff₀ h12b]
      have hre : (eBR + (1 / 2 - b) / r * eR) * (1 / 2 - b) =
          (1 / 2 - b) * eBR + (1 / 2 - b) ^ 2 / r * eR := by ring
      linarith only [hcompB, hre]
    have hamhm : 4 / (r + c) ≤ 1 / (1 / 2 - a) + 1 / (1 / 2 - b) := by
      rw [← sub_nonneg]
      have hre : 1 / (1 / 2 - a) + 1 / (1 / 2 - b) - 4 / (r + c) =
          (a - b) ^ 2 / ((r + c) * (1 / 2 - a) * (1 / 2 - b)) := by
        have h1 : 1 / 2 - a ≠ 0 := ne_of_gt h12a
        have h2 : 1 / 2 - b ≠ 0 := ne_of_gt h12b
        have h3 : r + c ≠ 0 := ne_of_gt hrc_pos
        rw [show (1 / 2 : ℚ) - a = (1 - 2 * a) / 2 by ring,
            show (1 / 2 : ℚ) - b = (1 - 2 * b) / 2 by ring]
        have h1' : 1 - 2 * a ≠ 0 := by linarith only [h12a]
        have h2' : 1 - 2 * b ≠ 0 := by linarith only [h12b]
        field_simp
        have hr_sub : r = 1 - a - b - c := by dsimp only [s] at hsum; linarith only [hsum]
        rw [hr_sub]; ring
      rw [hre]; positivity
    have hcomp_sum : eAR + eBR + ((r + c) / r) * eR > (2 / 25 : ℚ) * r / (r + c) := by
      have hadd := add_lt_add hcA' hcB'
      have hreL : eAR + (1 / 2 - a) / r * eR + (eBR + (1 / 2 - b) / r * eR) =
          eAR + eBR + ((r + c) / r) * eR := by
        linear_combination (eR / r) * h12ab
      have hreR : (1 / 50 : ℚ) * r / (1 / 2 - a) + (1 / 50 : ℚ) * r / (1 / 2 - b) =
          (1 / 50 : ℚ) * r * (1 / (1 / 2 - a) + 1 / (1 / 2 - b)) := by ring
      have hhm := mul_le_mul_of_nonneg_left hamhm (show (0 : ℚ) ≤ (1 / 50 : ℚ) * r by positivity)
      have hre4 : (1 / 50 : ℚ) * r * (4 / (r + c)) = (2 / 25 : ℚ) * r / (r + c) := by ring
      linarith only [hadd, hreL, hreR, hhm, hre4]
    have hcomb : ((r + c) / r) * (eR - 11 / 1000) >
        (2 / 25 : ℚ) * r / (r + c) - s * d / 2 + s / (25 * d) - (11 / 1000 : ℚ) * ((r + c) / r) := by
      linarith only [hcomp_sum, hARBR_ub]
    have hmul := mul_lt_mul_of_pos_left hcomb (show (0 : ℚ) < 1000 * r * (r + c) * d by positivity)
    have hLHS : 1000 * r * (r + c) * d * (((r + c) / r) * (eR - 11 / 1000)) =
        1000 * (r + c) ^ 2 * d * (eR - 11 / 1000) := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      field_simp
    have hRHS : 1000 * r * (r + c) * d *
        ((2 / 25 : ℚ) * r / (r + c) - s * d / 2 + s / (25 * d) - (11 / 1000 : ℚ) * ((r + c) / r)) =
        80 * r ^ 2 * (r - c) - 500 * r * (r + c) * (1 - r - c) * (r - c) ^ 2 +
        40 * r * (r + c) * (1 - r - c) - 11 * (r + c) ^ 2 * (r - c) := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      have hrc_ne : r + c ≠ 0 := ne_of_gt hrc_pos
      have hs_eq : s = 1 - r - c := by dsimp only [s]; linarith only [hsum]
      field_simp
      rw [hs_eq]; dsimp only [d]; ring
    set u0 : ℚ := (17 / 40 - r) / (31 / 920)
    set u1 : ℚ := (r - 9 / 23) / (31 / 920)
    set v0 : ℚ := 1 - 8 * c
    set v1 : ℚ := 8 * c
    have hu0 : 0 < u0 := div_pos (by linarith only [hr17]) (by norm_num)
    have hu1 : 0 < u1 := div_pos (by linarith only [hr_lo]) (by norm_num)
    have hv0 : 0 < v0 := by dsimp only [v0]; linarith only [hc_lt]
    have hv1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hc]
    have hU : u0 + u1 = 1 := by dsimp only [u0, u1]; ring
    have hV : v0 + v1 = 1 := by dsimp only [v0, v1]; ring
    have hr_b : r = (9 / 23 : ℚ) * u0 + (17 / 40 : ℚ) * u1 := by dsimp only [u0, u1]; ring
    have hc_b : c = (1 / 8 : ℚ) * v1 := by dsimp only [v1]; ring
    have hbern : 80 * r ^ 2 * (r - c) - 500 * r * (r + c) * (1 - r - c) * (r - c) ^ 2 +
        40 * r * (r + c) * (1 - r - c) - 11 * (r + c) ^ 2 * (r - c) =
        (4677669 / 6436343 : ℚ) * u0 ^ 5 * v0 ^ 4 +
        (274723551 / 51490744 : ℚ) * u0 ^ 5 * v0 ^ 3 * v1 +
        (4831224327 / 411925952 : ℚ) * u0 ^ 5 * v0 ^ 2 * v1 ^ 2 +
        (32944048825 / 3295407616 : ℚ) * u0 ^ 5 * v0 * v1 ^ 3 +
        (19278011015 / 6590815232 : ℚ) * u0 ^ 5 * v1 ^ 4 +
        (34416891 / 11193640 : ℚ) * u0 ^ 4 * u1 * v0 ^ 4 +
        (223986917 / 8954912 : ℚ) * u0 ^ 4 * u1 * v0 ^ 3 * v1 +
        (40800550403 / 716392960 : ℚ) * u0 ^ 4 * u1 * v0 ^ 2 * v1 ^ 2 +
        (70679120069 / 1432785920 : ℚ) * u0 ^ 4 * u1 * v0 * v1 ^ 3 +
        (33373846721 / 2292457472 : ℚ) * u0 ^ 4 * u1 * v1 ^ 4 +
        (96047303 / 19467200 : ℚ) * u0 ^ 3 * u1 ^ 2 * v0 ^ 4 +
        (313958041 / 6771200 : ℚ) * u0 ^ 3 * u1 ^ 2 * v0 ^ 3 * v1 +
        (6859201171 / 62295040 : ℚ) * u0 ^ 3 * u1 ^ 2 * v0 ^ 2 * v1 ^ 2 +
        (7562125111 / 77868800 : ℚ) * u0 ^ 3 * u1 ^ 2 * v0 * v1 ^ 3 +
        (18023427129 / 622950400 : ℚ) * u0 ^ 3 * u1 ^ 2 * v1 ^ 4 +
        (122604613 / 33856000 : ℚ) * u0 ^ 2 * u1 ^ 3 * v0 ^ 4 +
        (2869753899 / 67712000 : ℚ) * u0 ^ 2 * u1 ^ 3 * v0 ^ 3 * v1 +
        (28683218339 / 270848000 : ℚ) * u0 ^ 2 * u1 ^ 3 * v0 ^ 2 * v1 ^ 2 +
        (12911226253 / 135424000 : ℚ) * u0 ^ 2 * u1 ^ 3 * v0 * v1 ^ 3 +
        (3886736117 / 135424000 : ℚ) * u0 ^ 2 * u1 ^ 3 * v1 ^ 4 +
        (70839 / 64000 : ℚ) * u0 * u1 ^ 4 * v0 ^ 4 +
        (3503351 / 184000 : ℚ) * u0 * u1 ^ 4 * v0 ^ 3 * v1 +
        (298232843 / 5888000 : ℚ) * u0 * u1 ^ 4 * v0 ^ 2 * v1 ^ 2 +
        (137410121 / 2944000 : ℚ) * u0 * u1 ^ 4 * v0 * v1 ^ 3 +
        (10460071 / 736000 : ℚ) * u0 * u1 ^ 4 * v1 ^ 4 +
        (73117 / 1024000 : ℚ) * u1 ^ 5 * v0 ^ 4 +
        (856987 / 256000 : ℚ) * u1 ^ 5 * v0 ^ 3 * v1 +
        (2466173 / 256000 : ℚ) * u1 ^ 5 * v0 ^ 2 * v1 ^ 2 +
        (291719 / 32000 : ℚ) * u1 ^ 5 * v0 * v1 ^ 3 +
        (44973 / 16000 : ℚ) * u1 ^ 5 * v1 ^ 4 := by
      have hu0_e : u0 = 1 - u1 := by linarith only [hU]
      have hv0_e : v0 = 1 - v1 := by linarith only [hV]
      rw [hr_b, hc_b, hu0_e, hv0_e]; ring
    have hpos_bern : 0 < 80 * r ^ 2 * (r - c) - 500 * r * (r + c) * (1 - r - c) * (r - c) ^ 2 +
        40 * r * (r + c) * (1 - r - c) - 11 * (r + c) ^ 2 * (r - c) := by
      rw [hbern]; positivity
    have hprod_pos : 0 < 1000 * (r + c) ^ 2 * d * (eR - 11 / 1000) := by
      linarith only [hmul, hLHS, hRHS, hpos_bern]
    have hfac : 0 < 1000 * (r + c) ^ 2 * d := by positivity
    nlinarith only [hprod_pos, hfac]

set_option maxHeartbeats 800000 in
private lemma subhalf_caseA_eR_11 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hn16 : 16 ≤ Fintype.card V)
    (hdeg312 : ∀ v : V, 1000 * (G.neighborSet v).ncard < 312 * Fintype.card V)
    (hsub : ∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hu23 : 23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * Fintype.card V)
    (hC124 : 1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 124 * Fintype.card V) :
    11 * Fintype.card V ^ 2 < 1000 * (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn_def
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_set : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_set : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_set : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hR_set : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hdu_nat : (G.neighborSet u).ncard = #Nu := by rw [hNu_set, Set.ncard_coe_finset]
  have hdw_nat : (G.neighborSet w).ncard = #Nw := by rw [hNw_set, Set.ncard_coe_finset]
  have hC_nat : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hU_nat : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by rw [hU_set, Set.ncard_coe_finset]
  have hNu_part : #Af + #Cf = #Nu := by
    have hd : Disjoint Af Cf := by
      rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : Af ∪ Cf = Nu := by ext z; simp [Af, Cf]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hNw_part : #Bf + #Cf = #Nw := by
    have hd : Disjoint Bf Cf := by
      rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hu : Bf ∪ Cf = Nw := by ext z; simp [Bf, Cf]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hU_part : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have h1 := Finset.card_union_add_card_inter Nu Nw
    change #(Nu ∪ Nw) + #Cf = #Nu + #Nw at h1; omega
  have htot_nat : #Af + #Bf + #Cf + #Rf = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h1
    change #Rf + #(Nu ∪ Nw) = n at h1; omega
  set nq : ℚ := (n : ℚ)
  have hn_pos : (0 : ℚ) < nq := by dsimp only [nq]; exact_mod_cast (by omega : 0 < n)
  set aq : ℚ := (#Af : ℚ)
  set bq : ℚ := (#Bf : ℚ)
  set cq : ℚ := (#Cf : ℚ)
  set rq : ℚ := (#Rf : ℚ)
  set eAB : ℚ := ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ)
  set eAR : ℚ := ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)
  set eBR : ℚ := ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)
  set eCR : ℚ := ((∑ c ∈ Cf, #(Rf.filter (G.Adj c)) : ℕ) : ℚ)
  set eR : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
  have hsum_q : aq + bq + cq + rq = nq := by
    dsimp only [aq, bq, cq, rq, nq]; exact_mod_cast htot_nat
  have hcov_q : nq ≤ 2 * (aq + bq + cq) := by
    dsimp only [aq, bq, cq, nq]; rw [hU_nat, ← hU_part] at hcov; exact_mod_cast hcov
  have hu23_q : 23 * (aq + bq + cq) < 14 * nq := by
    dsimp only [aq, bq, cq, nq]; rw [hU_nat, ← hU_part] at hu23; exact_mod_cast hu23
  have hC124_q : 1000 * cq < 124 * nq := by
    dsimp only [cq, nq]; rw [hC_nat] at hC124; exact_mod_cast hC124
  have hdu312_q : 1000 * (aq + cq) < 312 * nq := by
    have h1 := hdeg312 u; rw [hdu_nat, ← hNu_part] at h1
    dsimp only [aq, cq, nq]; exact_mod_cast h1
  have hdw312_q : 1000 * (bq + cq) < 312 * nq := by
    have h1 := hdeg312 w; rw [hdw_nat, ← hNw_part] at h1
    dsimp only [bq, cq, nq]; exact_mod_cast h1
  have ha_pos : 0 < aq := by linarith only [hcov_q, hdw312_q, hn_pos]
  have hb_pos : 0 < bq := by linarith only [hcov_q, hdu312_q, hn_pos]
  have hc_nn : 0 ≤ cq := by dsimp only [cq]; exact Nat.cast_nonneg _
  have hr_pos : 0 < rq := by linarith only [hsum_q, hu23_q, hn_pos]
  -- Sub-half caps on Af and Bf
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
  have hNw_ind : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
  have hd1 : Disjoint Af Bf := disjoint_sdiff_sdiff
  have hd2 : Disjoint (Af ∪ Bf) Cf := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with hA | hB
    · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hz2).2
    · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hz2).1
  have hABC : Af ∪ Bf ∪ Cf = Nu ∪ Nw := by
    ext z; simp only [Af, Bf, Cf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd3 : Disjoint (Af ∪ Bf ∪ Cf) Rf := by rw [hABC]; exact disjoint_sdiff_self_right
  have huniv : Af ∪ Bf ∪ Cf ∪ Rf = Finset.univ := by
    rw [hABC]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdeg_split : ∀ z : V, #(Finset.univ.filter (G.Adj z)) =
      #(Af.filter (G.Adj z)) + #(Bf.filter (G.Adj z)) + #(Cf.filter (G.Adj z)) + #(Rf.filter (G.Adj z)) := by
    intro z
    have hf : Finset.univ.filter (G.Adj z) =
        Af.filter (G.Adj z) ∪ Bf.filter (G.Adj z) ∪ Cf.filter (G.Adj z) ∪ Rf.filter (G.Adj z) := by
      rw [← Finset.filter_union, ← Finset.filter_union, ← Finset.filter_union, huniv]
    rw [hf, Finset.card_union_of_disjoint (by
        rw [← Finset.filter_union, ← Finset.filter_union]; exact Finset.disjoint_filter_filter hd3),
      Finset.card_union_of_disjoint (by
        rw [← Finset.filter_union]; exact Finset.disjoint_filter_filter hd2),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1)]
  have hcapA_q : 2 * (eAB + eAR) ≤ aq * (nq - 2 * (aq + cq)) := by
    have hnat : 2 * (∑ a ∈ Af, #(Bf.filter (G.Adj a)) + ∑ a ∈ Af, #(Rf.filter (G.Adj a))) +
        2 * #Af * #Nu ≤ #Af * n := by
      have h1 : ∀ a ∈ Af, 2 * (#(Bf.filter (G.Adj a)) + #(Rf.filter (G.Adj a))) + 2 * #Nu ≤ n := by
        intro a ha
        have hau : G.Adj u a := (Finset.mem_filter.mp (Finset.sdiff_subset ha)).2
        have hs := hsub u a hau
        rw [hdu_nat, ncard_neighborSet_eq_card_filter G a, hdeg_split a] at hs
        have hAA : #(Af.filter (G.Adj a)) = 0 := Finset.card_eq_zero.mpr (by
          rw [Finset.filter_eq_empty_iff]; exact fun t ht =>
            hNu_ind a (Finset.sdiff_subset ha) t (Finset.sdiff_subset ht))
        have hAC : #(Cf.filter (G.Adj a)) = 0 := Finset.card_eq_zero.mpr (by
          rw [Finset.filter_eq_empty_iff]; exact fun t ht =>
            hNu_ind a (Finset.sdiff_subset ha) t (Finset.inter_subset_left ht))
        omega
      have hsum_le := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_le
      have hassoc : #Af * (2 * #Nu) = 2 * #Af * #Nu := by ring
      omega
    have hq : (2 : ℚ) * (eAB + eAR) + 2 * aq * (aq + cq) ≤ aq * nq := by
      have hcast : (2 : ℚ) * (((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ) +
          ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)) + 2 * (#Af : ℚ) * (#Nu : ℚ) ≤ (#Af : ℚ) * (n : ℚ) := by
        exact_mod_cast hnat
      have hNuq : (#Nu : ℚ) = aq + cq := by dsimp only [aq, cq]; exact_mod_cast hNu_part.symm
      rw [hNuq] at hcast; exact hcast
    linarith only [hq]
  have hcapB_q : 2 * (eAB + eBR) ≤ bq * (nq - 2 * (bq + cq)) := by
    have hnat : 2 * (∑ b ∈ Bf, #(Af.filter (G.Adj b)) + ∑ b ∈ Bf, #(Rf.filter (G.Adj b))) +
        2 * #Bf * #Nw ≤ #Bf * n := by
      have h1 : ∀ b ∈ Bf, 2 * (#(Af.filter (G.Adj b)) + #(Rf.filter (G.Adj b))) + 2 * #Nw ≤ n := by
        intro b hb
        have hbw : G.Adj w b := (Finset.mem_filter.mp (Finset.sdiff_subset hb)).2
        have hs := hsub w b hbw
        rw [hdw_nat, ncard_neighborSet_eq_card_filter G b, hdeg_split b] at hs
        have hBB : #(Bf.filter (G.Adj b)) = 0 := Finset.card_eq_zero.mpr (by
          rw [Finset.filter_eq_empty_iff]; exact fun t ht =>
            hNw_ind b (Finset.sdiff_subset hb) t (Finset.sdiff_subset ht))
        have hBC : #(Cf.filter (G.Adj b)) = 0 := Finset.card_eq_zero.mpr (by
          rw [Finset.filter_eq_empty_iff]; exact fun t ht =>
            hNw_ind b (Finset.sdiff_subset hb) t (Finset.inter_subset_right ht))
        omega
      have hsum_le := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_le
      have hassoc : #Bf * (2 * #Nw) = 2 * #Bf * #Nw := by ring
      omega
    have hsym_AB : ∑ b ∈ Bf, #(Af.filter (G.Adj b)) = ∑ a ∈ Af, #(Bf.filter (G.Adj a)) := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : G.Adj b a <;> simp [SimpleGraph.adj_comm]
    rw [hsym_AB] at hnat
    have hq : (2 : ℚ) * (eAB + eBR) + 2 * bq * (bq + cq) ≤ bq * nq := by
      have hcast : (2 : ℚ) * (((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ) +
          ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)) + 2 * (#Bf : ℚ) * (#Nw : ℚ) ≤ (#Bf : ℚ) * (n : ℚ) := by
        exact_mod_cast hnat
      have hNwq : (#Nw : ℚ) = bq + cq := by dsimp only [bq, cq]; exact_mod_cast hNw_part.symm
      rw [hNwq] at hcast; exact hcast
    linarith only [hq]
  -- 6 fractional cuts on (Af, Bf, Cf, Rf)
  have hAB1 : bq * nq ^ 2 < 25 * (nq - 2 * (aq + cq)) * eAB := by
    set t : ℚ := (nq / 2 - aq - cq) / bq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hdu312_q, hn_pos]) (le_of_lt hb_pos)
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hcov_q])
    have hmass : nq / 2 ≤ 1 * aq + t * bq + 1 * cq + 0 * rq := by
      have : t * bq = nq / 2 - aq - cq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w 1 t 1 0
      (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : 1 * t * eAB + 1 * 0 * eAR + t * 0 * eBR + 1 * 0 * eCR + 0 * 0 * eR = t * eAB := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hb_pos
    have htb : t * bq = nq / 2 - aq - cq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
    have hre : 50 * (t * eAB) * bq = 25 * (nq - 2 * (aq + cq)) * eAB := by
      calc 50 * (t * eAB) * bq = 50 * (t * bq) * eAB := by ring
        _ = 50 * (nq / 2 - aq - cq) * eAB := by rw [htb]
        _ = 25 * (nq - 2 * (aq + cq)) * eAB := by ring
    linarith only [hmul, hre]
  have hAB2 : aq * nq ^ 2 < 25 * (nq - 2 * (bq + cq)) * eAB := by
    set t : ℚ := (nq / 2 - bq - cq) / aq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hdw312_q, hn_pos]) (le_of_lt ha_pos)
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr (by linarith only [hcov_q])
    have hmass : nq / 2 ≤ t * aq + 1 * bq + 1 * cq + 0 * rq := by
      have : t * aq = nq / 2 - bq - cq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w t 1 1 0
      ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : t * 1 * eAB + t * 0 * eAR + 1 * 0 * eBR + 1 * 0 * eCR + 0 * 0 * eR = t * eAB := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut ha_pos
    have hta : t * aq = nq / 2 - bq - cq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
    have hre : 50 * (t * eAB) * aq = 25 * (nq - 2 * (bq + cq)) * eAB := by
      calc 50 * (t * eAB) * aq = 50 * (t * aq) * eAB := by ring
        _ = 50 * (nq / 2 - bq - cq) * eAB := by rw [hta]
        _ = 25 * (nq - 2 * (bq + cq)) * eAB := by ring
    linarith only [hmul, hre]
  have hcut5 : (nq / 2 - rq) * eAR + aq * eR > aq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - rq) / aq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hsum_q, hcov_q]) (le_of_lt ha_pos)
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr (by linarith only [hsum_q, hdw312_q, hn_pos])
    have hmass : nq / 2 ≤ t * aq + 0 * bq + 0 * cq + 1 * rq := by
      have : t * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w t 0 0 1
      ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : t * 0 * eAB + t * 1 * eAR + 0 * 1 * eBR + 0 * 1 * eCR + 1 * 1 * eR = t * eAR + eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut ha_pos
    have hta : t * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt ha_pos)
    have hre : 50 * (t * eAR + eR) * aq = 50 * ((nq / 2 - rq) * eAR + aq * eR) := by
      calc 50 * (t * eAR + eR) * aq = 50 * ((t * aq) * eAR + aq * eR) := by ring
        _ = 50 * ((nq / 2 - rq) * eAR + aq * eR) := by rw [hta]
    linarith only [hmul, hre]
  have hcut6 : (nq / 2 - rq) * eBR + bq * eR > bq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - rq) / bq
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hsum_q, hcov_q]) (le_of_lt hb_pos)
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hsum_q, hdu312_q, hn_pos])
    have hmass : nq / 2 ≤ 0 * aq + t * bq + 0 * cq + 1 * rq := by
      have : t * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w 0 t 0 1
      (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : 0 * t * eAB + 0 * 1 * eAR + t * 1 * eBR + 0 * 1 * eCR + 1 * 1 * eR = t * eBR + eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hb_pos
    have htb : t * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hb_pos)
    have hre : 50 * (t * eBR + eR) * bq = 50 * ((nq / 2 - rq) * eBR + bq * eR) := by
      calc 50 * (t * eBR + eR) * bq = 50 * ((t * bq) * eBR + bq * eR) := by ring
        _ = 50 * ((nq / 2 - rq) * eBR + bq * eR) := by rw [htb]
    linarith only [hmul, hre]
  have hcompA : (nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - aq) / rq
    have ht0 : 0 < t := div_pos (by linarith only [hdu312_q, hc_nn, hn_pos]) hr_pos
    have ht1 : t ≤ 1 := (div_le_one hr_pos).mpr (by linarith only [hsum_q, hdw312_q, hn_pos])
    have hmass : nq / 2 ≤ 1 * aq + 0 * bq + 0 * cq + t * rq := by
      have : t * rq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hr_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w 1 0 0 t
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt ht0) ht1 hmass
    have hsimp : 1 * 0 * eAB + 1 * t * eAR + 0 * t * eBR + 0 * t * eCR + t * t * eR =
        t * eAR + t ^ 2 * eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hr_pos
    have htr : t * rq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hr_pos)
    have ht2r : t ^ 2 * rq = (nq / 2 - aq) ^ 2 / rq := by
      have hr_ne : rq ≠ 0 := ne_of_gt hr_pos
      dsimp only [t]; field_simp
    have hre : 50 * (t * eAR + t ^ 2 * eR) * rq =
        50 * ((nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR) := by
      calc 50 * (t * eAR + t ^ 2 * eR) * rq
          = 50 * ((t * rq) * eAR + (t ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR) := by rw [htr, ht2r]
    linarith only [hmul, hre]
  have hcompB : (nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set t : ℚ := (nq / 2 - bq) / rq
    have ht0 : 0 < t := div_pos (by linarith only [hdw312_q, hc_nn, hn_pos]) hr_pos
    have ht1 : t ≤ 1 := (div_le_one hr_pos).mpr (by linarith only [hsum_q, hdu312_q, hn_pos])
    have hmass : nq / 2 ≤ 0 * aq + 1 * bq + 0 * cq + t * rq := by
      have : t * rq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt hr_pos)
      linarith only [this]
    have hcut := four_part_cut_subhalf G hTF hH u w 0 1 0 t
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt ht0) ht1 hmass
    have hsimp : 0 * 1 * eAB + 0 * t * eAR + 1 * t * eBR + 0 * t * eCR + t * t * eR =
        t * eBR + t ^ 2 * eR := by ring
    dsimp only at hcut; rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hr_pos
    have htr : t * rq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt hr_pos)
    have ht2r : t ^ 2 * rq = (nq / 2 - bq) ^ 2 / rq := by
      have hr_ne : rq ≠ 0 := ne_of_gt hr_pos
      dsimp only [t]; field_simp
    have hre : 50 * (t * eBR + t ^ 2 * eR) * rq =
        50 * ((nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR) := by
      calc 50 * (t * eBR + t ^ 2 * eR) * rq
          = 50 * ((t * rq) * eBR + (t ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR) := by rw [htr, ht2r]
    linarith only [hmul, hre]
  -- Normalize by nq and invoke subhalf_eR_11_alg
  set a := aq / nq; set b := bq / nq; set c := cq / nq; set r := rq / nq
  set eAB' := eAB / nq ^ 2; set eAR' := eAR / nq ^ 2; set eBR' := eBR / nq ^ 2; set eR' := eR / nq ^ 2
  have hn_ne : nq ≠ 0 := ne_of_gt hn_pos
  have hn2_pos : 0 < nq ^ 2 := sq_pos_of_pos hn_pos
  have hn3_pos : 0 < nq ^ 3 := pow_pos hn_pos 3
  have h11 : (11 / 1000 : ℚ) < eR' := by
    apply subhalf_eR_11_alg (a := a) (b := b) (c := c) (r := r) (eAB := eAB') (eAR := eAR') (eBR := eBR') (eR := eR')
    · exact div_pos ha_pos hn_pos
    · exact div_pos hb_pos hn_pos
    · exact div_nonneg hc_nn (le_of_lt hn_pos)
    · dsimp only [c]; rw [div_lt_iff₀ hn_pos]; linarith only [hC124_q, hn_pos]
    · dsimp only [r]; rw [lt_div_iff₀ hn_pos]; linarith only [hsum_q, hu23_q]
    · dsimp only [r]; rw [div_le_iff₀ hn_pos]; linarith only [hsum_q, hcov_q]
    · dsimp only [a, b, c, r]; field_simp; exact hsum_q
    · dsimp only [a, c]; rw [← add_div, div_lt_iff₀ hn_pos]; linarith only [hdu312_q, hn_pos]
    · dsimp only [b, c]; rw [← add_div, div_lt_iff₀ hn_pos]; linarith only [hdw312_q, hn_pos]
    · dsimp only [a, c, eAB', eAR']
      have := div_le_div_of_nonneg_right hcapA_q (show (0 : ℚ) ≤ 2 * nq ^ 2 by positivity)
      have hL : 2 * (eAB + eAR) / (2 * nq ^ 2) = eAB / nq ^ 2 + eAR / nq ^ 2 := by field_simp
      have hR : aq * (nq - 2 * (aq + cq)) / (2 * nq ^ 2) = aq / nq * (1 / 2 - aq / nq - cq / nq) := by
        field_simp; ring
      linarith only [this, hL, hR]
    · dsimp only [b, c, eAB', eBR']
      have := div_le_div_of_nonneg_right hcapB_q (show (0 : ℚ) ≤ 2 * nq ^ 2 by positivity)
      have hL : 2 * (eAB + eBR) / (2 * nq ^ 2) = eAB / nq ^ 2 + eBR / nq ^ 2 := by field_simp
      have hR : bq * (nq - 2 * (bq + cq)) / (2 * nq ^ 2) = bq / nq * (1 / 2 - bq / nq - cq / nq) := by
        field_simp; ring
      linarith only [this, hL, hR]
    · dsimp only [a, b, c, r, eAB']
      have hadd := add_lt_add hAB1 hAB2
      have hre : 25 * (nq - 2 * (aq + cq)) * eAB + 25 * (nq - 2 * (bq + cq)) * eAB =
          50 * (rq - cq) * eAB := by linear_combination -50 * eAB * hsum_q
      have h1 : (aq + bq) * nq ^ 2 < 50 * (rq - cq) * eAB := by linarith only [hadd, hre]
      have h2 := div_lt_div_of_pos_right h1 hn3_pos
      have hL : (aq + bq) * nq ^ 2 / nq ^ 3 = aq / nq + bq / nq := by field_simp
      have hR : 50 * (rq - cq) * eAB / nq ^ 3 = 50 * (rq / nq - cq / nq) * (eAB / nq ^ 2) := by field_simp
      linarith only [h2, hL, hR]
    · dsimp only [a, b, r, eAR', eBR', eR']
      have hadd := add_lt_add hcut5 hcut6
      have h2 := div_lt_div_of_pos_right hadd hn3_pos
      have hL : ((nq / 2 - rq) * eAR + aq * eR + ((nq / 2 - rq) * eBR + bq * eR)) / nq ^ 3 =
          (1 / 2 - rq / nq) * (eAR / nq ^ 2 + eBR / nq ^ 2) + (aq / nq + bq / nq) * (eR / nq ^ 2) := by
        field_simp; ring
      have hR : (aq * nq ^ 2 / 50 + bq * nq ^ 2 / 50) / nq ^ 3 = (1 / 50 : ℚ) * (aq / nq + bq / nq) := by
        field_simp
      linarith only [h2, hL, hR]
    · dsimp only [a, r, eAR', eR']
      have h2 := div_lt_div_of_pos_right hcompA hn3_pos
      have hr_ne : rq ≠ 0 := ne_of_gt hr_pos
      have hL : ((nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR) / nq ^ 3 =
          (1 / 2 - aq / nq) * (eAR / nq ^ 2) + (1 / 2 - aq / nq) ^ 2 / (rq / nq) * (eR / nq ^ 2) := by
        field_simp
      have hR : (rq * nq ^ 2 / 50) / nq ^ 3 = (1 / 50 : ℚ) * (rq / nq) := by field_simp
      linarith only [h2, hL, hR]
    · dsimp only [b, r, eBR', eR']
      have h2 := div_lt_div_of_pos_right hcompB hn3_pos
      have hr_ne : rq ≠ 0 := ne_of_gt hr_pos
      have hL : ((nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR) / nq ^ 3 =
          (1 / 2 - bq / nq) * (eBR / nq ^ 2) + (1 / 2 - bq / nq) ^ 2 / (rq / nq) * (eR / nq ^ 2) := by
        field_simp
      have hR : (rq * nq ^ 2 / 50) / nq ^ 3 = (1 / 50 : ℚ) * (rq / nq) := by field_simp
      linarith only [h2, hL, hR]
  have heR_eq : eR = ((G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard : ℚ) := by
    rw [hR_set]
    have h2 := two_mul_induce_edgeSet_ncard G Rf
    have h2q : (2 : ℚ) * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ) =
        ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) := by exact_mod_cast h2
    dsimp only [eR]; linarith
  have heR_gt : 11 * nq ^ 2 < 1000 * eR := by
    dsimp only [eR'] at h11
    rw [lt_div_iff₀ hn2_pos] at h11
    linarith only [h11]
  rw [heR_eq] at heR_gt
  dsimp only [nq] at heR_gt
  exact_mod_cast heR_gt

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 V _ G hTF hn16 h10e h9e hmom hα347 hcol5 hpair5 hnot4 hnoC5 hδ hcaseA3 hcaseA_all
  classical
  by_contra hno_sparse
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    by_contra hle; push_neg at hle
    exact hno_sparse ⟨V', hV', hle⟩
  by_cases hheavy_ex : ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)
  · obtain ⟨x, y, hxy, hhe, hmax⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.exists_max_heavy_edge G hheavy_ex
    have hhb := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.heavy_edge_H1_bounds
      G hTF (by omega) h9e hα347 hnot4 hH x y hxy hhe
    have hD_max : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤
        ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard :=
      sum_deg_sq_le_max_edge G _ hmax
    have hcap_x : ∀ a ∈ G.neighborSet x, (G.neighborSet a).ncard ≤ (G.neighborSet y).ncard := by
      intro a ha; have h1 := hmax x a ha; omega
    have hcap_y : ∀ b ∈ G.neighborSet y, (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard := by
      intro b hb; have h1 := hmax y b hb; omega
    have heR575 : 4 * Fintype.card V ^ 2 <
        575 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard :=
      heavy_edge_eR_575 G hTF hn16 h9e hα347 hH x y hxy hhe hhb.1
    exact hno_sparse (hH2 V G hTF hn16 h10e h9e hmom hα347 hcol5 hpair5 hnot4 hnoC5 hδ
      ⟨x, y, hxy, hhe, hmax, hD_max, hcap_x, hcap_y, hhb.1, hhb.2.2.2.2.2.1,
        hhb.2.2.2.2.2.2.1, hhb.2.2.2.2.2.2.2.1, heR575⟩
      hcaseA3 hcaseA_all)
  · push_neg at hheavy_ex
    obtain ⟨hD_le, hdeg312, hR_sub⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.subhalf_edge_H1_bounds
        G hTF (by omega) h9e hα347 hH hheavy_ex
    apply hno_sparse
    refine hH1 V G hTF hn16 h10e h9e hmom hD_le hdeg312 hα347 hcol5 hpair5 hnot4 hnoC5
      (fun x y hxy => ⟨hheavy_ex x y hxy, hR_sub x y hxy⟩) hcaseA3 ?_
    intro u w huw hnuw hcov
    have hp := hcaseA_all u w huw hnuw hcov
    have hdu312 := hdeg312 u
    have hdw312 := hdeg312 w
    have hU_eq : (G.neighborSet u ∪ G.neighborSet w).ncard +
        (G.neighborSet u ∩ G.neighborSet w).ncard =
        (G.neighborSet u).ncard + (G.neighborSet w).ncard := by
      let Nu : Finset V := Finset.univ.filter (G.Adj u)
      let Nw : Finset V := Finset.univ.filter (G.Adj w)
      have hNu : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
      have hNw : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
      rw [hNu, hNw, ← Finset.coe_union, ← Finset.coe_inter, Set.ncard_coe_finset,
        Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_union_add_card_inter Nu Nw
    have hC124 : 1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 124 * Fintype.card V := by omega
    have heR11 := subhalf_caseA_eR_11 G hTF hn16 hdeg312 hheavy_ex hH u w hcov hp.1 hC124
    exact ⟨hp.1, hC124, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, heR11⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1
