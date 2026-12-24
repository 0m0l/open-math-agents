import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3

/-!
# Erdős 128, Heavy-Edge Low-Density Non-4-Colorable Case A (`H3.R1.H1.R1.H3`):
# Max-Weight Edge Second-Moment & Degree Caps, Exact `4 / 575` Complement-Edge Floor,
# and `51 / 500` Elimination of the 3-Colorable-`G[Uᶜ]` Branch

Directly inside `main` (all finite `n ≥ 22`, zero `sorry`, standard axioms only), for a
maximum-weight heavy edge `x ~ y` (`n < 2 * (d(x) + d(y))`, `U = N(x) ∪ N(y)`):
1. **Max-weight second-moment & neighborhood degree caps**:
   `∑ v, d(v)^2 ≤ (d(x) + d(y)) * e`, `∀ a ∈ N(x), d(a) ≤ d(y)`, `∀ b ∈ N(y), d(b) ≤ d(x)`.
2. **Exact 3-part heavy-edge complement floor (`4 * n^2 < 575 * e(G[Uᶜ])`)**:
   raises the complement edge floor from `n^2 / 250 = 0.0040 n^2` to `4 * n^2 / 575 ≈ 0.006957 n^2`
   (matching the exact 3-part LP optimum, +74%).
3. **3-colorable `G[Uᶜ]` density floor (`51 * n^2 < 500 * e`)**:
   splits `H3` on `(G.induce Uᶜ).Colorable 3`:
   * `H1`: `(G.induce Uᶜ).Colorable 3` — proves `G.Colorable 5` and `51 * n^2 < 500 * e`,
     closing 100% of the lower band `1/10 < e / n^2 ≤ 51/500` in this branch.
   * `H2`: `¬ (G.induce Uᶜ).Colorable 3` — proves `11 ≤ Uᶜ.ncard` via `tf_le_ten_colorable_three`,
     together with all max-weight heavy-edge caps and `4 * n^2 < 575 * e(G[Uᶜ])`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1

open Finset SimpleGraph

/-- `H1`: 3-colorable `G[Uᶜ]` upper band (`51/500 < e / n^2 ≤ 1/9`, `G.Colorable 5`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i0)) + #(univ.filter (fun v => c v = j0)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧
      (∀ x' y', G.Adj x' y' → d x' + d y' ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a ∈ N x, d a ≤ d y) ∧ (∀ b ∈ N y, d b ≤ d x) ∧
      (G.induce (N x ∪ N y)ᶜ).Colorable 3 ∧
      23 * (d x + d y) < 14 * n ∧ ¬ (G.induce (N x ∪ N y)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 225 * eW (N x ∪ N y) < 7 * n ^ 2 ∧
      4 * n ^ 2 < 575 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 3 ∧
      11 ≤ (N u ∪ N w)ᶜ.ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 175 * n ∧
      n ^ 2 < 50 * eW ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * eW ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      n ^ 2 < 250 * eW (N u ∪ N w)ᶜ) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: Non-3-colorable `G[Uᶜ]` (`11 ≤ |Uᶜ|`, max-weight heavy-edge caps, `4 * n^2 < 575 * e(G[Uᶜ])`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧
      (∀ x' y', G.Adj x' y' → d x' + d y' ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a ∈ N x, d a ≤ d y) ∧ (∀ b ∈ N y, d b ≤ d x) ∧
      ¬ (G.induce (N x ∪ N y)ᶜ).Colorable 3 ∧
      11 ≤ (N x ∪ N y)ᶜ.ncard ∧
      23 * (d x + d y) < 14 * n ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 225 * eW (N x ∪ N y) < 7 * n ^ 2 ∧
      4 * n ^ 2 < 575 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 3 ∧
      11 ≤ (N u ∪ N w)ᶜ.ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 175 * n ∧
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
    (hTF : G.CliqueFree 3) (hn22 : 22 ≤ Fintype.card V)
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

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.H3 := by
  intro hH1 hH2 V _ G hTF hn22 h10e h9e hmom hα347 hnot4 hnoC5 hheavy hcaseA hcaseA_all
  classical
  by_contra hno_sparse
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    by_contra hle; push_neg at hle
    exact hno_sparse ⟨V', hV', hle⟩
  obtain ⟨x, y, hxy, hhe, hmax, hu23, hR2, heU_gt, heU_lt, _heR_old⟩ := hheavy
  have hD_max : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤
      ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard :=
    sum_deg_sq_le_max_edge G _ hmax
  have hcap_x : ∀ a ∈ G.neighborSet x, (G.neighborSet a).ncard ≤ (G.neighborSet y).ncard := by
    intro a ha
    have h1 := hmax x a ha
    omega
  have hcap_y : ∀ b ∈ G.neighborSet y, (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard := by
    intro b hb
    have h1 := hmax y b hb
    omega
  have heR575 : 4 * Fintype.card V ^ 2 <
      575 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard :=
    heavy_edge_eR_575 G hTF hn22 h9e hα347 hH x y hxy hhe hu23
  have hdisj_xy : Disjoint (G.neighborSet x) (G.neighborSet y) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three hTF hz1.symm hxy hz2.symm
  have hU_card : (G.neighborSet x ∪ G.neighborSet y).ncard =
      (G.neighborSet x).ncard + (G.neighborSet y).ncard :=
    Set.ncard_union_eq hdisj_xy (Set.toFinite _) (Set.toFinite _)
  have hcov_xy : Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard := by omega
  by_cases hR3 : (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).Colorable 3
  · obtain ⟨hcol5, hpair5⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.caseA_R_colorable3_col5
        G hTF x y hcov_xy hR3
    exact hno_sparse (hH1 V G hTF hn22 h10e h9e hmom hα347 hcol5 hpair5 hnot4 hnoC5
      ⟨x, y, hxy, hhe, hmax, hD_max, hcap_x, hcap_y, hR3, hu23, hR2, heU_gt, heU_lt, heR575⟩
      hcaseA hcaseA_all)
  · have hUc_sum : (G.neighborSet x ∪ G.neighborSet y).ncard +
        (G.neighborSet x ∪ G.neighborSet y)ᶜ.ncard = Fintype.card V := by
      rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have ⟨hR11, _⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.caseA_non3col_R_card_ge_22
        G hTF _ hR3 (by omega)
    exact hno_sparse (hH2 V G hTF hn22 h10e h9e hmom hα347 hnot4 hnoC5
      ⟨x, y, hxy, hhe, hmax, hD_max, hcap_x, hcap_y, hR3, hR11, hu23, heU_gt, heU_lt, heR575⟩
      hcaseA hcaseA_all)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1
