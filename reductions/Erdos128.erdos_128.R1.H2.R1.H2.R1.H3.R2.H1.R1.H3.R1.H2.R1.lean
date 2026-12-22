import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R1.H3.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R1.H3.R1.H2

/-!
# Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R1.H3.R1.H2.R1

Splits `H2` (non-3-colorable Case A) on whether there exists a Case-A pair `(u, w)`
whose residual `R = (N u ∪ N w)ᶜ` is bipartite (`Colorable 2`), yielding `G.Colorable 4`
and a balanced 2-partition `R1 ∪ R2 = R` in `H1`, or non-bipartite `R` for all Case-A pairs in `H2`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H2_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    G.CliqueFree 3 → 12 ≤ n → 3 * n ^ 2 < 20 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * G.edgeSet.ncard →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Set V, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * G.edgeSet.ncard) →
    ¬ G.Colorable 3 →
    G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ u v : V, G.Adj u v ∧ n < 2 * ((N u).ncard + (N v).ncard)) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧
      ∃ R1 R2 : Set V,
        R1 ∪ R2 = (N u ∪ N w)ᶜ ∧ Disjoint R1 R2 ∧
        G.IsIndepSet R1 ∧ G.IsIndepSet R2 ∧
        0 < R2.ncard ∧ R2.ncard ≤ R1.ncard) →
      False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    G.CliqueFree 3 → 12 ≤ n → 3 * n ^ 2 < 20 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * G.edgeSet.ncard →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Set V, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * G.edgeSet.ncard) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ u v : V, G.Adj u v ∧ n < 2 * ((N u).ncard + (N v).ncard)) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      0 < (G.induce (N u ∪ N w)ᶜ).edgeSet.ncard ∧
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 2) →
      False

private lemma fin2_eq_one_of_ne_zero (a : Fin 2) (ha : a ≠ 0) : a = 1 :=
  Fin.ext (by have := a.isLt; have h0 : a.val ≠ 0 := fun h => ha (Fin.ext h); omega)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1.H2 := by
  intro h1 h2 V _ G n N hTF hn12 hlow hhigh hmom hα hcomp hcoup hnc3 hnoC5 h13 hHE hC4 hC5 h2K2 hwit hall_pairs
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hnoAnd3 : ¬ ∃ φ : V → Fin 8,
      ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5 := by
    rintro ⟨φ, hφ⟩
    obtain ⟨V', hV1, hV2⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1.and3_hom_sparse_half G φ hφ
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  by_cases hRbip_ex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2
  · obtain ⟨u, w, huw, hnuw, hcov, hRbip⟩ := hRbip_ex
    have hc4 : G.Colorable 4 :=
      OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1.caseA_R_bipartite_colorable4
        G hTF u w hRbip
    obtain ⟨col⟩ := hRbip
    let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    let P0 : Set V := {v | ∃ hv : v ∈ R, col ⟨v, hv⟩ = 0}
    let P1 : Set V := {v | ∃ hv : v ∈ R, col ⟨v, hv⟩ = 1}
    have hP_union : P0 ∪ P1 = R := by
      ext v; simp only [Set.mem_union, Set.mem_setOf_eq, P0, P1]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        by_cases h : col ⟨v, hv⟩ = 0
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, fin2_eq_one_of_ne_zero _ h⟩
    have hP_disj : Disjoint P0 P1 := by
      rw [Set.disjoint_left]
      rintro v ⟨hv0, h0⟩ ⟨hv1, h1⟩
      exact absurd (h0.symm.trans h1) (by decide)
    have hP0_ind : G.IsIndepSet P0 := by
      rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ hne hadj
      have hval := col.valid (show (G.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
      rw [hx0, hy0] at hval; exact hval rfl
    have hP1_ind : G.IsIndepSet P1 := by
      rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hne hadj
      have hval := col.valid (show (G.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
      rw [hx1, hy1] at hval; exact hval rfl
    have hRpos := (hall_pairs u w huw hnuw hcov).2.1
    have hRne : (G.induce R).edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp hRpos
    obtain ⟨e, he⟩ := hRne
    have hP0_pos : 0 < P0.ncard := by
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (G.induce R).Adj x y := he
        have hval := col.valid hadj
        rw [Set.ncard_pos (Set.toFinite _)]
        by_cases hx : col x = 0 <;> by_cases hy : col y = 0
        · exact absurd (hx.trans hy.symm) hval
        · exact ⟨x.1, x.2, hx⟩
        · exact ⟨y.1, y.2, hy⟩
        · exfalso; apply hval; omega
    have hP1_pos : 0 < P1.ncard := by
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (G.induce R).Adj x y := he
        have hval := col.valid hadj
        rw [Set.ncard_pos (Set.toFinite _)]
        by_cases hx : col x = 0 <;> by_cases hy : col y = 0
        · exact absurd (hx.trans hy.symm) hval
        · exact ⟨y.1, y.2, fin2_eq_one_of_ne_zero _ hy⟩
        · exact ⟨x.1, x.2, fin2_eq_one_of_ne_zero _ hx⟩
        · exfalso; apply hval; omega
    refine h1 V G hTF hn12 hlow hhigh hmom hH hα hcomp hcoup hnc3 hc4 hnoC5 hnoAnd3
      h13 hHE hC4 hC5 h2K2 ?_
    by_cases hle : P1.ncard ≤ P0.ncard
    · exact ⟨u, w, huw, hnuw, hcov, P0, P1, hP_union, hP_disj, hP0_ind, hP1_ind, hP1_pos, hle⟩
    · exact ⟨u, w, huw, hnuw, hcov, P1, P0, by rw [Set.union_comm]; exact hP_union,
        hP_disj.symm, hP1_ind, hP0_ind, hP0_pos, by omega⟩
  · push Not at hRbip_ex
    refine h2 V G hTF hn12 hlow hhigh hmom hH hα hcomp hcoup hnc3 hnoC5 hnoAnd3
      h13 hHE hC4 hC5 h2K2 hwit ?_
    intro u w huw hnuw hcov
    exact ⟨(hall_pairs u w huw hnuw hcov).2.1, hRbip_ex u w huw hnuw hcov⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H2_R1
