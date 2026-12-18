import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R1.H1

/-!
# Erdős 128, Case A (`R1.H2.R2.H2.R1.H1`): upper-middle closure (δ ≥ 5n/14),
# Vega band split, and Case A (δ ≤ n/3) density-chromatic stratification

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.H1` is Case A of the tightened
small-second-moment middle range (`n ≥ 12`, `934 n^2 < 10000 e`, `5 e < n^2`,
`11240 D + 931 n^3 < 14163 n e`, `α < 5n/12`, `¬ Hom(C_5)`, `¬ Hom(And(3))`, `δ ≤ 3n/8`,
and a Case A pair `u ≠ w` with `¬ G.Adj u w` and `2 |N(u) ∪ N(w)| ≥ n`).

Directly inside `main`, we prove for all finite `n ≥ 12` (zero `sorry`, standard axioms only):
1. `5 α < 2 n` (`five_mul_indep_lt_two_mul_card`) and `5 e < n^2`.
2. **Upper-middle closure (`5 n ≤ 14 δ`)**: every counterexample with `δ ≥ 5n/14` is
   3-colorable (`colorable_three_of_fourteen_fifths`) and also non-3-colorable via
   Chen-Jin-Koh + Andrásfai elimination (`not_colorable_three_of_gt_third`), closing `δ ≥ 5n/14`.
3. **Case A (`δ ≤ n/3`) structural tightenings**: exact 4-part and 5-part fractional cuts,
   global density floor `n^2 < 10 e`, `C_4` / `C_5` / induced `2K_2` containment, residual
   `G[R]` colorability bridges, and exact 3-colorable (`3 n^2 < 25 e`) and 4-colorable
   (`n^2 < 9 e`) density floors.

The remaining regime `δ < 5n/14` is split into four disjoint leaves:
* `H1`: Vega band (`n / 3 < δ < 5 n / 14`).
* `H2`: Low-density non-4-colorable Case A (`δ ≤ n/3`, `n^2 < 10 e`, `9 e ≤ n^2`, `¬ G.Colorable 4`).
* `H3`: 3-colorable Case A (`δ ≤ n/3`, `G.Colorable 3`, `3 n^2 < 25 e`, `5 e < n^2`).
* `H4`: Higher-density non-3-colorable Case A (`δ ≤ n/3`, `¬ G.Colorable 3`, `n^2 < 9 e`, `5 e < n^2`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1

/-- `H1`: Vega band (`1/3 < δ/n < 5/14`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∃ v : V, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H2`: Low-density non-4-colorable Case A (`1/10 < e/n^2 ≤ 1/9`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    (∀ I : Set V, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w
      let B := N w \ N u
      50 * (N u ∩ N w).ncard < 11 * n ∧
      1000 * (N u ∪ N w).ncard < 612 * n ∧
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 2 ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (N u).ncard) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (N w).ncard) * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: 3-colorable Case A (`3/25 < e/n^2 < 1/5`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 3 * n ^ 2 < 25 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Set V, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ) →
    (∀ I : Set V, G.IsIndepSet I → 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w
      let B := N w \ N u
      50 * (N u ∩ N w).ncard < 11 * n ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (N u).ncard) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (N w).ncard) * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H4`: Higher-density non-3-colorable Case A (`1/9 < e/n^2 < 1/5`). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 9 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Set V, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ) →
    (∀ I : Set V, G.IsIndepSet I → 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w
      let B := N w \ N u
      50 * (N u ∩ N w).ncard < 11 * n ∧
      0 < eW (N u ∪ N w)ᶜ ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (N u).ncard) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (N w).ncard) * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2


namespace R2

open Finset SimpleGraph

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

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

lemma card_powersetCard_mem {V : Type} [DecidableEq V]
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

lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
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

lemma avg_indep_union_ge {V : Type} [DecidableEq V]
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

lemma avg_indep_union_gt {V : Type} [DecidableEq V]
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

lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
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

theorem five_mul_deg_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (v : V) :
    5 * (G.neighborSet v).ncard < 2 * Fintype.card V := by
  apply five_mul_indep_lt_two_mul_card G hTF hH (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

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
  have hedge : 2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
  have hsum : ∑ v : V, 5 * (G.neighborSet v).ncard < ∑ _v : V, 2 * Fintype.card V := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by simpa using hne))
    intro v _
    exact five_mul_deg_lt_two_mul_card G hTF hH v
  rw [← Finset.mul_sum, ← hedge, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  nlinarith

lemma six_le_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    6 ≤ Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Fintype.card V
  by_cases hn3 : n ≤ 3
  · have hle : n / 2 ≤ #(Finset.univ : Finset V) := by simp; omega
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
    have hpos := hH (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      by_cases h0 : #S = 0
      · rw [Finset.card_eq_zero.mp h0]; simp
      · have h1 : #S = 1 := by omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        simp
    omega
  · -- n = 4 or 5: every pair is adjacent, so any 3 distinct vertices form a triangle
    have hn4 : 4 ≤ n := by omega
    have hall : ∀ a b : V, a ≠ b → G.Adj a b := by
      intro a b hab
      have hcard2 : #({a, b} : Finset V) = 2 := Finset.card_pair hab
      have hpos := hH (({a, b} : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard2]; omega)
      by_contra hnadj
      have hzero : 2 * (G.induce (({a, b} : Finset V) : Set V)).edgeSet.ncard = 0 := by
        rw [two_mul_induce_edgeSet_ncard]
        rw [Finset.sum_pair hab]
        have ha : ({a, b} : Finset V).filter (G.Adj a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact G.loopless.irrefl _
          · rw [Finset.mem_singleton.mp hx']; exact hnadj
        have hb : ({a, b} : Finset V).filter (G.Adj b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact fun h => hnadj h.symm
          · rw [Finset.mem_singleton.mp hx']; exact G.loopless.irrefl _
        rw [ha, hb]; simp
      omega
    have h3le : 3 ≤ #(Finset.univ : Finset V) := by simp; omega
    obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq h3le
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    exact not_adj_of_cliqueFree_three hTF (hall a b hab) (hall b c hbc) (hall a c hac)

lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩

lemma not_colorable_two_of_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.Colorable 2 := by
  classical
  rintro ⟨col⟩
  let C0 : Set V := {v | col v = 0}
  let C1 : Set V := {v | col v = 1}
  have hC0 : G.IsIndepSet C0 := fun x hx y hy _ hxy => by
    have hne := col.valid hxy; exact hne (hx.trans hy.symm)
  have hC1 : G.IsIndepSet C1 := fun x hx y hy _ hxy => by
    have hne := col.valid hxy; exact hne (hx.trans hy.symm)
  have h50 := five_mul_indep_lt_two_mul_card G hTF hH C0 hC0
  have h51 := five_mul_indep_lt_two_mul_card G hTF hH C1 hC1
  have hsum : C0.ncard + C1.ncard = Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    have hdisj : Disjoint C0.toFinset C1.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      have h0 : col v = 0 := by simpa [C0] using hv0
      have h1 : col v = 1 := by simpa [C1] using hv1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : C0.toFinset ∪ C1.toFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Set.mem_toFinset, C0, C1, Finset.mem_univ, iff_true]
      change col v = 0 ∨ col v = 1
      cases hcv : col v with
      | mk val hlt =>
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hunion, Finset.card_univ]
  have hpos := six_le_card G hTF hH
  omega

lemma exists_shortest_odd_walk {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) :=
  exists_shortest_odd_walk_of_nonbip G hTF (not_colorable_two_of_counterexample G hTF hH)

lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm

set_option maxHeartbeats 600000 in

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

lemma int_eq_of_dvd_sub {n a b : ℤ} (hn : 0 < n) (hdvd : n ∣ (a - b))
    (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith only [hn, hq, h1, h2]
  rw [hq0, mul_zero] at hq; omega

lemma int_eq_of_emod_eq {n x y : ℤ} (hn : 0 < n) (hmod : x % n = y % n)
    (h1 : x - y < n) (h2 : y - x < n) : x = y :=
  int_eq_of_dvd_sub hn (Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])) h1 h2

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

lemma fin3_third {a b c x : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (hx1 : x ≠ a) (hx2 : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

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

theorem chen_jin_koh_hom_andrasfai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (h3col : G.Colorable 3)
    (h3d : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, G.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d := by
  classical
  obtain ⟨c3⟩ := h3col
  let col : V → Fin 3 := fun v => c3 v
  have hcol : ∀ u v : V, G.Adj u v → col u ≠ col v := fun u v h => c3.valid h
  obtain ⟨H, hGH, hHTF, hHcol, hHmax⟩ := exists_maximal_threeColorable_triangleFree G hTF col hcol
  -- Sufficient to find And(d) homomorphism for H
  suffices hH : ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, H.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d by
    obtain ⟨d, hd, φ, hφ⟩ := hH
    exact ⟨d, hd, φ, fun u v huv => hφ u v (hGH huv)⟩
  set n := Fintype.card V
  have hH3d : ∀ v : V, n < 3 * #(Finset.univ.filter (H.Adj v)) := by
    intro v
    have h1 := h3d v
    rw [Set.ncard_eq_toFinset_card'] at h1
    have hsub : (G.neighborSet v).toFinset ⊆ Finset.univ.filter (H.Adj v) := by
      intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH (Set.mem_toFinset.mp hw)⟩
    have := Finset.card_le_card hsub; omega
  let P : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  -- If any color class is empty, H is bipartite -> And(1) = K_2!
  by_cases h0 : P 0 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu0 : col u ≠ 0 := fun hc => Finset.notMem_empty u (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hv0 : col v ≠ 0 := fun hc => Finset.notMem_empty v (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    generalize hcu : col u = cu at hne hu0 ⊢; generalize hcv : col v = cv at hne hv0 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  by_cases h1 : P 1 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu1 : col u ≠ 1 := fun hc => Finset.notMem_empty u (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hv1 : col v ≠ 1 := fun hc => Finset.notMem_empty v (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    generalize hcu : col u = cu at hne hu1 ⊢; generalize hcv : col v = cv at hne hv1 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  by_cases h2 : P 2 = ∅
  · refine ⟨1, le_refl 1, fun v => if col v = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu2 : col u ≠ 2 := fun hc => Finset.notMem_empty u (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hv2 : col v ≠ 2 := fun hc => Finset.notMem_empty v (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    generalize hcu : col u = cu at hne hu2 ⊢; generalize hcv : col v = cv at hne hv2 ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  have hP_ne : ∀ c : Fin 3, (P c).Nonempty := fun c => by
    fin_cases c
    · exact Finset.nonempty_iff_ne_empty.mpr h0
    · exact Finset.nonempty_iff_ne_empty.mpr h1
    · exact Finset.nonempty_iff_ne_empty.mpr h2
  -- Step 1: No induced 2K_2 between any two distinct color classes (6-line C_6 cap-2 proof!)
  have hno2K2 : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1, ∀ y1 ∈ P c2, ∀ y2 ∈ P c2,
      H.Adj x1 y1 → H.Adj x2 y2 → ¬ H.Adj x1 y2 → ¬ H.Adj x2 y1 → False := by
    intro c1 c2 hc12 x1 hx1 x2 hx2 y1 hy1 y2 hy2 h11 h22 h12 h21
    have hcx1 : col x1 = c1 := (Finset.mem_filter.mp hx1).2
    have hcx2 : col x2 = c1 := (Finset.mem_filter.mp hx2).2
    have hcy1 : col y1 = c2 := (Finset.mem_filter.mp hy1).2
    have hcy2 : col y2 = c2 := (Finset.mem_filter.mp hy2).2
    obtain ⟨z1, hz1x, hz1y⟩ := hHmax x1 y2 (by rw [hcx1, hcy2]; exact hc12) h12
    obtain ⟨z2, hz2x, hz2y⟩ := hHmax x2 y1 (by rw [hcx2, hcy1]; exact hc12) h21
    let c3' : Fin 3 := 0 - c1 - c2
    have hc3_ne1 : c1 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
    have hc3_ne2 : c2 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
    have hc3_eq : ∀ z : V, col z ≠ c1 → col z ≠ c2 → col z = c3' := fun z hz1 hz2 =>
      fin3_third hc12 hc3_ne1 hc3_ne2 hz1 hz2
    have hcz1 : col z1 = c3' := hc3_eq z1 (by rw [← hcx1]; exact hHcol z1 x1 hz1x.symm)
      (by rw [← hcy2]; exact hHcol z1 y2 hz1y.symm)
    have hcz2 : col z2 = c3' := hc3_eq z2 (by rw [← hcx2]; exact hHcol z2 x2 hz2x.symm)
      (by rw [← hcy1]; exact hHcol z2 y1 hz2y.symm)
    let w : Fin 6 → V := ![x1, y1, z2, x2, y2, z1]
    have hw_cap2 : ∀ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) ≤ 2 := by
      intro u
      let b : Fin 6 → ℕ := fun i => if H.Adj u (w i) then 1 else 0
      have hcard : #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) =
          b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := by rw [Finset.card_filter, Fin.sum_univ_six]
      rw [hcard]
      have hna : ∀ {i j : Fin 6}, H.Adj (w i) (w j) → b i + b j ≤ 1 := by
        intro i j hij; dsimp only [b]
        by_cases hi : H.Adj u (w i) <;> by_cases hj : H.Adj u (w j)
        · exact (not_adj_of_cliqueFree_three hHTF hi hij hj).elim
        all_goals simp [hi, hj]
      have h01 := hna (show H.Adj (w 0) (w 1) from h11)
      have h12' := hna (show H.Adj (w 1) (w 2) from hz2y)
      have h23 := hna (show H.Adj (w 2) (w 3) from hz2x.symm)
      have h34 := hna (show H.Adj (w 3) (w 4) from h22)
      have h45 := hna (show H.Adj (w 4) (w 5) from hz1y)
      have h50 := hna (show H.Adj (w 5) (w 0) from hz1x.symm)
      have hcol_zero : ∀ {i : Fin 6}, col u = col (w i) → b i = 0 := by
        intro i hc; dsimp only [b]; rw [if_neg (fun h => hHcol u (w i) h hc)]
      have hcu : col u = c1 ∨ col u = c2 ∨ col u = c3' := by
        by_cases h1' : col u = c1
        · exact Or.inl h1'
        · by_cases h2' : col u = c2
          · exact Or.inr (Or.inl h2')
          · exact Or.inr (Or.inr (hc3_eq u h1' h2'))
      rcases hcu with hc | hc | hc
      · have : b 0 = 0 := hcol_zero (show col u = col x1 by rw [hc, hcx1])
        have : b 3 = 0 := hcol_zero (show col u = col x2 by rw [hc, hcx2])
        omega
      · have : b 1 = 0 := hcol_zero (show col u = col y1 by rw [hc, hcy1])
        have : b 4 = 0 := hcol_zero (show col u = col y2 by rw [hc, hcy2])
        omega
      · have : b 2 = 0 := hcol_zero (show col u = col z2 by rw [hc, hcz2])
        have : b 5 = 0 := hcol_zero (show col u = col z1 by rw [hc, hcz1])
        omega
    have hsum_le : ∑ i : Fin 6, #(Finset.univ.filter (H.Adj (w i))) ≤ 2 * n := by
      have hswap : ∑ i : Fin 6, #(Finset.univ.filter (H.Adj (w i))) =
          ∑ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro i _; simp [H.adj_comm]
      rw [hswap]
      calc _ ≤ ∑ _u : V, 2 := Finset.sum_le_sum (fun u _ => hw_cap2 u)
        _ = 2 * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hsum_gt : 6 * n < 3 * ∑ i : Fin 6, #(Finset.univ.filter (H.Adj (w i))) := by
      rw [Finset.mul_sum]
      have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 6))) (by simp)
        (fun i _ => hH3d (w i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    omega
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

theorem not_colorable_three_of_gt_third {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h3d : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) :
    ¬ G.Colorable 3 := fun h3col => by
  obtain ⟨d, hd, φ, hφ⟩ := chen_jin_koh_hom_andrasfai G hTF h3col h3d
  exact not_hom_andrasfai G hH (fun H hHTF hHH => five_mul_edges_lt_sq H hHTF hHH) d hd φ hφ

lemma v8_indep_subset_nbhd (J : Finset (Fin 8))
    (hJ_indep : ∀ i ∈ J, ∀ j ∈ J, ¬ (j = i + 1 ∨ j = i + 4 ∨ j = i + 7)) :
    ∃ c : Fin 8, ∀ j ∈ J, j = c + 1 ∨ j = c + 4 ∨ j = c + 7 := by
  by_contra hall
  push Not at hall
  let b : Fin 8 → ℕ := fun i => if i ∈ J then 1 else 0
  have hna : ∀ i j : Fin 8, (j = i + 1 ∨ j = i + 4 ∨ j = i + 7) → b i + b j ≤ 1 := by
    intro i j hij; dsimp only [b]
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · exact (hJ_indep i hi j hj hij).elim
    all_goals simp [hi, hj]
  have hnot_cov : ∀ c : Fin 8, b c + b (c + 2) + b (c + 3) + b (c + 5) + b (c + 6) ≥ 1 := by
    intro c
    obtain ⟨j, hjJ, hjnot⟩ := hall c
    have hj_in : j = c ∨ j = c + 2 ∨ j = c + 3 ∨ j = c + 5 ∨ j = c + 6 := by
      fin_cases c <;> fin_cases j <;> simp at hjnot ⊢
    have hbj : b j = 1 := by dsimp only [b]; simp [hjJ]
    rcases hj_in with rfl | rfl | rfl | rfl | rfl <;> omega
  have hc0 : b 0 + b 2 + b 3 + b 5 + b 6 ≥ 1 := hnot_cov 0
  have hc1 : b 1 + b 3 + b 4 + b 6 + b 7 ≥ 1 := hnot_cov 1
  have hc2 : b 2 + b 4 + b 5 + b 7 + b 0 ≥ 1 := hnot_cov 2
  have hc3 : b 3 + b 5 + b 6 + b 0 + b 1 ≥ 1 := hnot_cov 3
  have hc4 : b 4 + b 6 + b 7 + b 1 + b 2 ≥ 1 := hnot_cov 4
  have hc5 : b 5 + b 7 + b 0 + b 2 + b 3 ≥ 1 := hnot_cov 5
  have hc6 : b 6 + b 0 + b 1 + b 3 + b 4 ≥ 1 := hnot_cov 6
  have hc7 : b 7 + b 1 + b 2 + b 4 + b 5 ≥ 1 := hnot_cov 7
  have := hna 0 1 (by decide); have := hna 1 2 (by decide); have := hna 2 3 (by decide)
  have := hna 3 4 (by decide); have := hna 4 5 (by decide); have := hna 5 6 (by decide)
  have := hna 6 7 (by decide); have := hna 7 0 (by decide)
  have := hna 0 4 (by decide); have := hna 1 5 (by decide)
  have := hna 2 6 (by decide); have := hna 3 7 (by decide)
  have hle1 : ∀ i : Fin 8, b i ≤ 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  have := hle1 0; have := hle1 1; have := hle1 2; have := hle1 3
  have := hle1 4; have := hle1 5; have := hle1 6; have := hle1 7
  omega

lemma exists_maximal_triangleFree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w := by
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V, G.CliqueFree 3 →
      Fintype.card (Sym2 V) - #G.edgeFinset ≤ m →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w from
    h (Fintype.card (Sym2 V) - #G.edgeFinset) G hTF (le_refl _)
  intro m
  induction m with
  | zero =>
    intro G hTF hm
    refine ⟨G, le_refl _, hTF, ?_⟩
    intro u v huv hna
    exfalso
    have hcard : #G.edgeFinset ≤ Fintype.card (Sym2 V) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have heq : G.edgeFinset = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hmem : s(u, v) ∈ G.edgeFinset := by rw [heq]; exact Finset.mem_univ _
    exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
  | succ m ih =>
    intro G hTF hm
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
    · exact ⟨G, le_refl _, hTF, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hna, hno_cn⟩ := hmax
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
        refine ⟨?_, ?_⟩
        · intro e he
          exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hGG' (SimpleGraph.mem_edgeFinset.mp he))
        · intro heq
          have hmem : s(u, v) ∈ G'.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr ((hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          rw [← heq] at hmem
          exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
      have hcard_G' : #G'.edgeFinset ≤ Fintype.card (Sym2 V) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      have hstep_m : Fintype.card (Sym2 V) - #G'.edgeFinset ≤ m := by omega
      obtain ⟨H, hG'H, hHTF, hHmax⟩ := ih G' hG'_TF (by convert hstep_m)
      exact ⟨H, hGG'.trans hG'H, hHTF, hHmax⟩

lemma fin5_add_1_1 (i : Fin 5) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide

lemma fin5_add_1_4 (i : Fin 5) : i + 1 + 4 = i := by fin_cases i <;> decide

lemma fin5_add_2_1 (i : Fin 5) : i + 2 + 1 = i + 3 := by fin_cases i <;> decide

lemma fin5_add_3_1 (i : Fin 5) : i + 3 + 1 = i + 4 := by fin_cases i <;> decide

lemma fin5_add_4_1 (i : Fin 5) : i + 4 + 1 = i := by fin_cases i <;> decide

lemma fin5_add_4_4 (i : Fin 5) : i + 4 + 4 = i + 3 := by fin_cases i <;> decide

lemma fin5_add_2_4 (i : Fin 5) : i + 2 + 4 = i + 1 := by fin_cases i <;> decide

lemma fin5_add_3_4 (i : Fin 5) : i + 3 + 4 = i + 2 := by fin_cases i <;> decide

lemma fin5_cases_rel (r j : Fin 5) : j = r ∨ j = r + 1 ∨ j = r + 2 ∨ j = r + 3 ∨ j = r + 4 := by fin_cases r <;> fin_cases j <;> decide

lemma fin5_neg_add (k : Fin 5) : -(k + 1) + 1 = -k := by fin_cases k <;> decide

lemma fin5_neg_neg_1 (r : Fin 5) : -(-r + 1) = r + 4 := by fin_cases r <;> decide

lemma fin5_neg_neg_4 (r : Fin 5) : -(-r + 4) = r + 1 := by fin_cases r <;> decide

lemma fin5_neg_neg_2 (r : Fin 5) : -(-r + 2) = r + 3 := by fin_cases r <;> decide

lemma exists_v8_minus_e_of_edges {V : Type} {G : SimpleGraph V}
    (u0 u1 u2 u3 u4 u5 u6 u7 : V)
    (e01 : G.Adj u0 u1) (e12 : G.Adj u1 u2) (e23 : G.Adj u2 u3) (e34 : G.Adj u3 u4)
    (e45 : G.Adj u4 u5) (e56 : G.Adj u5 u6) (e67 : G.Adj u6 u7) (e70 : G.Adj u7 u0)
    (e04 : G.Adj u0 u4) (e15 : G.Adj u1 u5) (e37 : G.Adj u3 u7) :
    ∃ v : Fin 8 → V, ∀ i j : Fin 8, (j = i + 1 ∨ j = i + 4 ∨ j = i + 7) →
      ¬ (i = 2 ∧ j = 6) → ¬ (i = 6 ∧ j = 2) → G.Adj (v i) (v j) := by
  refine ⟨fun k => if k = 0 then u0 else if k = 1 then u1 else if k = 2 then u2 else
    if k = 3 then u3 else if k = 4 then u4 else if k = 5 then u5 else if k = 6 then u6 else u7, ?_⟩
  intro i j hij h26 h62
  rcases hij with rfl | rfl | rfl
  · fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e67
    · exact e70
  · fin_cases i
    · exact e04
    · exact e15
    · exact (h26 ⟨rfl, rfl⟩).elim
    · exact e37
    · exact e04.symm
    · exact e15.symm
    · exact (h62 ⟨rfl, rfl⟩).elim
    · exact e37.symm
  · fin_cases i
    · exact e70.symm
    · exact e01.symm
    · exact e12.symm
    · exact e23.symm
    · exact e34.symm
    · exact e45.symm
    · exact e56.symm
    · exact e67.symm

end R2


namespace Erdos128R2H1

open Finset SimpleGraph

/-- Indicator bound: `(if p then 1 else 0) <= 1`. -/
lemma ite_one_le (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by split_ifs <;> omega

lemma fin5_shift_1 (i r : Fin 5) : i + 1 + r = i + r + 1 := by fin_cases i <;> fin_cases r <;> decide
lemma fin5_shift_4 (i r : Fin 5) : i + r + 4 = i + 4 + r := by fin_cases i <;> fin_cases r <;> decide

/-- The 11 independent-set indicator vectors of C_5. -/
lemma c5_indep_cases {b0 b1 b2 b3 b4 : ℕ}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1)
    (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1) :
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) ∨
    (b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 1) ∨
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0) := by
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  have hb1 : b1 = 0 ∨ b1 = 1 := by omega
  have hb2 : b2 = 0 ∨ b2 = 1 := by omega
  have hb3 : b3 = 0 ∨ b3 = 1 := by omega
  have hb4 : b4 = 0 ∨ b4 = 1 := by omega
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
    rcases hb3 with rfl | rfl <;> rcases hb4 with rfl | rfl <;> omega

-- Top-level pure-ℕ local weight caps for the 8 canonical J-orbits
lemma cap_case0 {b0 b1 b2 b3 b4 bv : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n0 : bv + b4 + b1 ≤ 2) (n1 : bv + b0 + b2 ≤ 2) (n2 : bv + b1 + b3 ≤ 2)
    (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2) :
    b0 + (b1 + (b2 + (b3 + (b4 + bv)))) ≤ 2 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case1 {b0 b1 b2 b3 b4 bv bw0 bz0 bz2 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n1 : bv + b0 + b2 ≤ 2) (n2 : bv + b1 + b3 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (z0v : bv + bz0 ≤ 1) (z00 : b0 + bz0 ≤ 1)
    (z2v : bv + bz2 ≤ 1) (z22 : b2 + bz2 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (2 * b3 + (b4 + (4 * bv + (bw0 + (2 * bz0 + (bz2 + bz3)))))))) ≤ 6 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case2 {b0 b1 b2 b3 b4 bv bw0 bw1 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n2 : bv + b1 + b3 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    b0 + (b1 + (2 * b2 + (3 * b3 + (2 * b4 + (2 * bv + (bw0 + (bw1 + bz3))))))) ≤ 5 := by
  rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma cap_case3 {b0 b1 b2 b3 b4 bv bw0 bw2 bz0 bz2 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n1 : bv + b0 + b2 ≤ 2) (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (z0v : bv + bz0 ≤ 1) (z00 : b0 + bz0 ≤ 1)
    (z2v : bv + bz2 ≤ 1) (z22 : b2 + bz2 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (b3 + (b4 + (4 * bv + (bw0 + (bw2 + (2 * bz0 + 2 * bz2)))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case4 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n3 : bv + b2 + b4 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1) :
    2 * b0 + (b1 + (2 * b2 + (3 * b3 + (3 * b4 + (2 * bv + (bw0 + (2 * bw1 + bw2))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case5 {b0 b1 b2 b3 b4 bv bw0 bw1 bw3 bz3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n2 : bv + b1 + b3 ≤ 2) (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1)
    (z3v : bv + bz3 ≤ 1) (z33 : b3 + bz3 ≤ 1) :
    b0 + (b1 + (b2 + (2 * b3 + (b4 + (3 * bv + (bw0 + (bw1 + (bw3 + 2 * bz3)))))))) ≤ 5 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case6 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 bw3 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (n4 : bv + b3 + b0 ≤ 2)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1) :
    2 * b0 + (b1 + (b2 + (2 * b3 + (2 * b4 + (3 * bv + (bw0 + (2 * bw1 + (2 * bw2 + bw3)))))))) ≤ 6 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

lemma cap_case7 {b0 b1 b2 b3 b4 bv bw0 bw1 bw2 bw3 bw4 : ℕ}
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hbv : bv ≤ 1)
    (e01 : b0 + b1 ≤ 1) (e12 : b1 + b2 ≤ 1) (e23 : b2 + b3 ≤ 1) (e34 : b3 + b4 ≤ 1) (e40 : b4 + b0 ≤ 1)
    (w0v : bv + bw0 ≤ 1) (w04 : b4 + bw0 ≤ 1) (w01 : b1 + bw0 ≤ 1)
    (w1v : bv + bw1 ≤ 1) (w10 : b0 + bw1 ≤ 1) (w12 : b2 + bw1 ≤ 1)
    (w2v : bv + bw2 ≤ 1) (w21 : b1 + bw2 ≤ 1) (w23 : b3 + bw2 ≤ 1)
    (w3v : bv + bw3 ≤ 1) (w32 : b2 + bw3 ≤ 1) (w34 : b4 + bw3 ≤ 1)
    (w4v : bv + bw4 ≤ 1) (w43 : b3 + bw4 ≤ 1) (w40 : b0 + bw4 ≤ 1) :
    3 * b0 + (3 * b1 + (3 * b2 + (3 * b3 + (3 * b4 + (4 * bv +
      (2 * bw0 + (2 * bw1 + (2 * bw2 + (2 * bw3 + 2 * bw4))))))))) ≤ 10 := by
  have hbv' : bv = 0 ∨ bv = 1 := by omega
  rcases hbv' with rfl | rfl
  · rcases c5_indep_cases hb0 hb1 hb2 hb3 hb4 e01 e12 e23 e34 e40 with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> linarith
  · omega

/-- All 32 subsets of Z_5 are cyclic rotations of 8 canonical subsets (no reflection needed). -/
lemma bool5_orbit (p : Fin 5 → Bool) :
    ∃ r : Fin 5,
      (p (0 + r) = false ∧ p (1 + r) = false ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = false ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = false ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = false ∧ p (2 + r) = true  ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = false ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = false ∧ p (3 + r) = true  ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = true  ∧ p (4 + r) = false) ∨
      (p (0 + r) = true  ∧ p (1 + r) = true  ∧ p (2 + r) = true  ∧ p (3 + r) = true  ∧ p (4 + r) = true) := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool),
      let q : Fin 5 → Bool := fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
      ∃ r : Fin 5,
        (q (0 + r) = false ∧ q (1 + r) = false ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = false ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = false ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = false ∧ q (2 + r) = true  ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = false ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = false ∧ q (3 + r) = true  ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = true  ∧ q (4 + r) = false) ∨
        (q (0 + r) = true  ∧ q (1 + r) = true  ∧ q (2 + r) = true  ∧ q (3 + r) = true  ∧ q (4 + r) = true) := by
    decide
  have heq : (fun i : Fin 5 => match i.val with | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3 | _ => p 4) = p := by
    funext i; fin_cases i <;> rfl
  have hinst := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rwa [heq] at hinst

/-- Pure double-counting contradiction for a weighted vertex list `L : List (V × ℕ)`. -/
lemma weighted_list_contra {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h14d : ∀ x : V, 5 * Fintype.card V ≤ 14 * #(Finset.univ.filter (G.Adj x)))
    (L : List (V × ℕ)) (S M : ℕ)
    (hS : (L.map Prod.snd).sum = S)
    (hpt : ∀ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum ≤ M)
    (hkill : (0 < Fintype.card V ∧ 14 * M < 5 * S) ∨
      (14 * M ≤ 5 * S ∧ ∃ y₀ : V, (L.map (fun p => p.2 * if G.Adj y₀ p.1 then 1 else 0)).sum < M)) :
    False := by
  set n := Fintype.card V
  have hswap : ∀ K : List (V × ℕ),
      ∑ y : V, (K.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum =
      (K.map (fun p => p.2 * #(Finset.univ.filter (G.Adj p.1)))).sum := by
    intro K; induction K with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      rw [← Finset.mul_sum, ← Finset.card_filter]
      congr 2; ext y; simp [G.adj_comm]
  have hlo : ∀ K : List (V × ℕ),
      5 * n * (K.map Prod.snd).sum ≤ 14 * (K.map (fun p => p.2 * #(Finset.univ.filter (G.Adj p.1)))).sum := by
    intro K; induction K with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := Nat.mul_le_mul_left p.2 (h14d p.1)
      have h1 : 5 * n * p.2 ≤ 14 * (p.2 * #(Finset.univ.filter (G.Adj p.1))) := by linarith
      have h2 : 5 * n * (p.2 + (rest.map Prod.snd).sum) = 5 * n * p.2 + 5 * n * (rest.map Prod.snd).sum := by ring
      have h3 : 14 * (p.2 * #(Finset.univ.filter (G.Adj p.1)) +
          (rest.map (fun p => p.2 * #(Finset.univ.filter (G.Adj p.1)))).sum) =
          14 * (p.2 * #(Finset.univ.filter (G.Adj p.1))) +
          14 * (rest.map (fun p => p.2 * #(Finset.univ.filter (G.Adj p.1)))).sum := by ring
      omega
  have hloL : 5 * n * S ≤ 14 * (L.map (fun p => p.2 * #(Finset.univ.filter (G.Adj p.1)))).sum := by
    rw [← hS]; exact hlo L
  rcases hkill with ⟨hn_pos, hstrict⟩ | ⟨hle, y₀, hy₀⟩
  · have hup : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum ≤ M * n := by
      calc _ ≤ ∑ _y : V, M := Finset.sum_le_sum (fun y _ => hpt y)
        _ = M * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [hswap L] at hup
    have h1 : 5 * n * S ≤ 14 * M * n := by nlinarith only [hloL, hup]
    nlinarith only [h1, hstrict, hn_pos]
  · have hup : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum < M * n := by
      have hlt : ∑ y : V, (L.map (fun p => p.2 * if G.Adj y p.1 then 1 else 0)).sum < ∑ _y : V, M :=
        Finset.sum_lt_sum (fun y _ => hpt y) ⟨y₀, Finset.mem_univ y₀, hy₀⟩
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    rw [hswap L] at hup
    nlinarith only [hloL, hup, hle]

/-- Theorem I1 (Elementary All-Finite-n 3-Colorability for 14δ >= 5n):
    Every triangle-free graph `G` with `5 * n <= 14 * d(v)` for all `v` is 3-colorable. -/
theorem colorable_three_of_fourteen_fifths {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (h14d : ∀ v : V, 5 * Fintype.card V ≤ 14 * (G.neighborSet v).ncard) :
    G.Colorable 3 := by
  classical
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    exact ⟨SimpleGraph.Coloring.mk (fun x => (hE.false x).elim) (fun {a _} _ => (hE.false a).elim)⟩
  have hn_pos : 0 < n := by omega
  obtain ⟨M, hGM, hMTF, hMmax⟩ := R2.exists_maximal_triangleFree G hTF
  suffices hM3 : M.Colorable 3 by
    obtain ⟨c⟩ := hM3
    exact ⟨SimpleGraph.Coloring.mk (fun x => c x) (fun h => c.valid (hGM h))⟩
  by_contra hnot3
  have hdeg : ∀ x : V, 5 * n ≤ 14 * #(Finset.univ.filter (M.Adj x)) := by
    intro x
    have h1 := h14d x
    rw [Set.ncard_eq_toFinset_card'] at h1
    have hsub : (G.neighborSet x).toFinset ⊆ Finset.univ.filter (M.Adj x) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGM (Set.mem_toFinset.mp hy)⟩
    have hle := Finset.card_le_card hsub
    omega
  have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos)
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun x => #(Finset.univ.filter (M.Adj x))) huniv_ne
  let I : Finset V := Finset.univ.filter (M.Adj v)
  have hdv_le : ∀ x : V, #I ≤ #(Finset.univ.filter (M.Adj x)) := fun x => hv_min x (Finset.mem_univ x)
  have h3dv : n < 3 * #I := by have := hdeg v; change 5 * n ≤ 14 * #I at this; omega
  let S : Set V := {w : V | w ∉ I}
  let H : SimpleGraph S := M.induce S
  have hH_TF : H.CliqueFree 3 := by
    intro t ht
    apply hMTF (t.image Subtype.val)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ht.1 ha hb (fun hab => hxy (congrArg Subtype.val hab))
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht.2]
  have hH_not2 : ¬ H.Colorable 2 := by
    rintro ⟨c2⟩
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun w =>
      if hw : w ∈ I then (2 : Fin 3) else ⟨(c2 ⟨w, hw⟩).val, by have := (c2 ⟨w, hw⟩).isLt; omega⟩) ?_⟩
    intro a b hab
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exfalso; exact R2.not_adj_of_cliqueFree_three hMTF
        (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    · simp only [ha, hb, dite_true, dite_false]; intro heq
      have hval := congrArg Fin.val heq; have hlt := (c2 ⟨b, hb⟩).isLt; dsimp only at hval; omega
    · simp only [ha, hb, dite_true, dite_false]; intro heq
      have hval := congrArg Fin.val heq; have hlt := (c2 ⟨a, ha⟩).isLt; dsimp only at hval; omega
    · simp only [ha, hb, dite_false]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      exact c2.valid (show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.ext hval)
  obtain ⟨L, hL_odd, hL5, hL_min, fH, hfH_loop, hfH_adj, _, _⟩ :=
    R2.exists_shortest_odd_walk_of_nonbip H hH_TF hH_not2
  let f : ℕ → V := fun i => (fH i).val
  have hf_loop : f L = f 0 := congrArg Subtype.val hfH_loop
  have hf_adj : ∀ i < L, M.Adj (f i) (f (i + 1)) := fun i hi => hfH_adj i hi
  have hf_notI : ∀ i : ℕ, f i ∉ I := fun i => (fH i).property
  -- Eliminate all L >= 7 using min-degree v: (L + 5) * #I <= 4 * n => 3 * #I <= n
  have hL_eq5 : L = 5 := by
    have hdeg_out : ∀ w : V, w ∉ I → #((Finset.range L).filter (fun i => M.Adj w (f i))) ≤ 2 := fun w hw =>
      R2.shortest_odd_walk_deg_le_two H hH_TF hL_odd hL5 hL_min hfH_loop hfH_adj ⟨w, hw⟩
    have hdeg_in : ∀ w : V, 2 * #((Finset.range L).filter (fun i => M.Adj w (f i))) ≤ L - 1 := by
      intro w
      set T := (Finset.range L).filter (fun i => M.Adj w (f i))
      have hinj : Set.InjOn (fun i : ℕ => (i + 1) % L) (T : Set ℕ) := by
        intro a ha b hb heq; dsimp only at heq
        have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        by_cases ha1 : a + 1 < L <;> by_cases hb1 : b + 1 < L
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
        · rw [Nat.mod_eq_of_lt ha1, show b + 1 = L by omega, Nat.mod_self] at heq; omega
        · rw [show a + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
        · omega
      have hdisj : Disjoint T (T.image (fun i => (i + 1) % L)) := by
        rw [Finset.disjoint_left]; intro j hjT hjIm
        obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hjIm
        have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiT).1
        have hwi := (Finset.mem_filter.mp hiT).2; have hwj := (Finset.mem_filter.mp hjT).2
        by_cases hi1 : i + 1 < L
        · rw [Nat.mod_eq_of_lt hi1] at hwj
          exact R2.not_adj_of_cliqueFree_three hMTF hwi (hf_adj i hiL) hwj
        · rw [show i + 1 = L by omega, Nat.mod_self] at hwj
          have hadj := hf_adj i hiL; rw [show i + 1 = L by omega, hf_loop] at hadj
          exact R2.not_adj_of_cliqueFree_three hMTF hwi hadj hwj
      have hsub : T ∪ T.image (fun i => (i + 1) % L) ⊆ Finset.range L := by
        refine Finset.union_subset (Finset.filter_subset _ _) ?_
        intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      have h2T : 2 * #T ≤ L := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Finset.card_range] at h1; omega
      obtain ⟨m, hm⟩ := hL_odd; omega
    have hsum_swap : ∑ i ∈ Finset.range L, #(Finset.univ.filter (M.Adj (f i))) =
        ∑ w : V, #((Finset.range L).filter (fun i => M.Adj w (f i))) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro i _; simp [M.adj_comm]
    have hsum_up : 2 * ∑ i ∈ Finset.range L, #(Finset.univ.filter (M.Adj (f i))) ≤ 4 * (n - #I) + (L - 1) * #I := by
      rw [hsum_swap]
      have hpart : ∑ w : V, #((Finset.range L).filter (fun i => M.Adj w (f i))) =
          ∑ w ∈ Finset.univ \ I, #((Finset.range L).filter (fun i => M.Adj w (f i))) +
          ∑ w ∈ I, #((Finset.range L).filter (fun i => M.Adj w (f i))) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ I)]
      have h1 : ∑ w ∈ Finset.univ \ I, #((Finset.range L).filter (fun i => M.Adj w (f i))) ≤ 2 * (n - #I) := by
        calc _ ≤ ∑ _w ∈ Finset.univ \ I, 2 := Finset.sum_le_sum (fun w hw => hdeg_out w (Finset.mem_sdiff.mp hw).2)
          _ = #(Finset.univ \ I) * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * (n - #I) := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, mul_comm]
      have h2 : 2 * ∑ w ∈ I, #((Finset.range L).filter (fun i => M.Adj w (f i))) ≤ (L - 1) * #I := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ _w ∈ I, (L - 1) := Finset.sum_le_sum (fun w _ => hdeg_in w)
          _ = (L - 1) * #I := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hsum_lo : L * #I ≤ ∑ i ∈ Finset.range L, #(Finset.univ.filter (M.Adj (f i))) := by
      calc L * #I = ∑ _i ∈ Finset.range L, #I := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range L, #(Finset.univ.filter (M.Adj (f i))) := Finset.sum_le_sum (fun i _ => hdv_le (f i))
    have hI_le : #I ≤ n := (Finset.card_le_card (Finset.subset_univ I)).trans (by simp [n])
    have hlin : (L + 5) * #I ≤ 4 * n := by
      have h4n : 4 * (n - #I) + (L - 1) * #I = 4 * n + (L - 5) * #I := by
        zify [hI_le, hL5, show 1 ≤ L by omega]; ring
      rw [h4n] at hsum_up
      zify [hL5] at hsum_lo hsum_up ⊢; nlinarith only [hsum_lo, hsum_up]
    by_contra hne5
    obtain ⟨m, hm⟩ := hL_odd
    have hL7 : 7 ≤ L := by omega
    have h12 : 12 * #I ≤ (L + 5) * #I := Nat.mul_le_mul_right #I (by omega)
    omega
  -- Now L = 5: extract C_5 and rotate cyclically so J is canonical
  let a₀ : Fin 5 → V := fun i => f i.val
  have ha0_adj : ∀ i : Fin 5, M.Adj (a₀ i) (a₀ (i + 1)) := by
    intro i; fin_cases i
    · exact hf_adj 0 (by omega)
    · exact hf_adj 1 (by omega)
    · exact hf_adj 2 (by omega)
    · exact hf_adj 3 (by omega)
    · have h4 := hf_adj 4 (by omega); rw [show 4 + 1 = L by omega, hf_loop] at h4; exact h4
  have hv_a0 : ∀ i : Fin 5, ¬ M.Adj v (a₀ i) := fun i h =>
    hf_notI i.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let P₀ : Fin 5 → Prop := fun i => ∃ w : V, M.Adj v w ∧ M.Adj w (a₀ (i + 4)) ∧ M.Adj w (a₀ (i + 1))
  obtain ⟨rot, horbit⟩ := bool5_orbit (fun i => decide (P₀ i))
  let a : Fin 5 → V := fun i => a₀ (i + rot)
  have ha_adj : ∀ i : Fin 5, M.Adj (a i) (a (i + 1)) := fun i => by
    dsimp only [a]; rw [fin5_shift_1]; exact ha0_adj (i + rot)
  have hv_a : ∀ i : Fin 5, ¬ M.Adj v (a i) := fun i => hv_a0 (i + rot)
  let J : Fin 5 → Prop := fun i => ∃ w : V, M.Adj v w ∧ M.Adj w (a (i + 4)) ∧ M.Adj w (a (i + 1))
  have hJ_iff : ∀ i : Fin 5, P₀ (i + rot) ↔ J i := fun i => by
    dsimp only [P₀, J, a]; rw [fin5_shift_4, ← fin5_shift_1]
  have hz_ex : ∀ k : Fin 5, ∃ z : V, M.Adj v z ∧ M.Adj z (a k) := fun k => by
    have hne : v ≠ a k := fun heq => hv_a (k + 1) (heq ▸ ha_adj k)
    obtain ⟨z, hvz, haz⟩ := hMmax v (a k) hne (hv_a k)
    exact ⟨z, hvz, haz.symm⟩
  have h_edge_le : ∀ (y x1 x2 : V), M.Adj x1 x2 →
      (if M.Adj y x1 then 1 else 0) + (if M.Adj y x2 then 1 else 0) ≤ 1 := fun y x1 x2 h12 => by
    by_cases h1 : M.Adj y x1 <;> by_cases h2 : M.Adj y x2
    · exact (R2.not_adj_of_cliqueFree_three hMTF h1 h12 h2).elim
    all_goals simp [h1, h2]
  have h_notJ_le : ∀ (i : Fin 5), ¬ J i → ∀ y : V,
      (if M.Adj y v then 1 else 0) + (if M.Adj y (a (i + 4)) then 1 else 0) +
      (if M.Adj y (a (i + 1)) then 1 else 0) ≤ 2 := fun i hni y => by
    by_cases hv' : M.Adj y v <;> by_cases h4 : M.Adj y (a (i + 4)) <;> by_cases h1 : M.Adj y (a (i + 1))
    · exact (hni ⟨y, hv'.symm, h4, h1⟩).elim
    all_goals simp [hv', h4, h1]
  have hJ_true : ∀ {i : Fin 5}, decide (P₀ (i + rot)) = true → J i := fun h => (hJ_iff _).mp (of_decide_eq_true h)
  have hJ_false : ∀ {i : Fin 5}, decide (P₀ (i + rot)) = false → ¬ J i := fun h hji =>
    of_decide_eq_false h ((hJ_iff _).mpr hji)
  have ha01 : M.Adj (a 0) (a 1) := ha_adj 0
  have ha12 : M.Adj (a 1) (a 2) := ha_adj 1
  have ha23 : M.Adj (a 2) (a 3) := ha_adj 2
  have ha34 : M.Adj (a 3) (a 4) := ha_adj 3
  have ha40 : M.Adj (a 4) (a 0) := ha_adj 4
  -- Dispatch the 8 canonical cyclic orbits of J via top-level cap lemmas
  rcases horbit with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · -- Case 1: J = ∅; S = 6, M = 2
    refine weighted_list_contra M hdeg [(a 0, 1), (a 1, 1), (a 2, 1), (a 3, 1), (a 4, 1), (v, 1)] 6 2
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact cap_case0 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 0 (hJ_false h0) y) (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 2 (hJ_false h2) y)
      (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
  · -- Case 2: J = {0}, K = {0, 2, 3}; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨z0, hz0v, hz0a⟩ := hz_ex 0
    obtain ⟨z2, hz2v, hz2a⟩ := hz_ex 2
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 2), (a 4, 1), (v, 4), (w0, 1), (z0, 2), (z2, 1), (z3, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact cap_case1 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hz0v) (h_edge_le y _ _ hz0a.symm)
      (h_edge_le y _ _ hz2v) (h_edge_le y _ _ hz2a.symm)
      (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
  · -- Case 3: J = {0, 1}, K = {3}; S = 14, M = 5, SLACK at y = v
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 1), (a 1, 1), (a 2, 2), (a 3, 3), (a 4, 2), (v, 2), (w0, 1), (w1, 1), (z3, 1)] 14 5
      rfl (fun y => ?_) (Or.inr ⟨by decide, v, ?_⟩)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      exact cap_case2 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
        (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
        (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
        (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
        (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
        (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        hv_a 0, hv_a 1, hv_a 2, hv_a 3, hv_a 4, M.loopless.irrefl v, hw0v, hw1v, hz3v, ite_false, ite_true]
      decide
  · -- Case 4: J = {0, 2}, K = {0, 2}; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨z0, hz0v, hz0a⟩ := hz_ex 0
    obtain ⟨z2, hz2v, hz2a⟩ := hz_ex 2
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 1), (a 4, 1), (v, 4), (w0, 1), (w2, 1), (z0, 2), (z2, 2)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact cap_case3 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 1 (hJ_false h1) y) (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hz0v) (h_edge_le y _ _ hz0a.symm)
      (h_edge_le y _ _ hz2v) (h_edge_le y _ _ hz2a.symm)
  · -- Case 5: J = {0, 1, 2}, K = ∅; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 2), (a 3, 3), (a 4, 3), (v, 2), (w0, 1), (w1, 2), (w2, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact cap_case4 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 3 (hJ_false h3) y) (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
  · -- Case 6: J = {0, 1, 3}, K = {3}; S = 14, M = 5, SLACK at y = a 0
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    obtain ⟨z3, hz3v, hz3a⟩ := hz_ex 3
    refine weighted_list_contra M hdeg
      [(a 0, 1), (a 1, 1), (a 2, 1), (a 3, 2), (a 4, 1), (v, 3), (w0, 1), (w1, 1), (w3, 1), (z3, 2)] 14 5
      rfl (fun y => ?_) (Or.inr ⟨by decide, a 0, ?_⟩)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      exact cap_case5 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
        (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
        (h_notJ_le 2 (hJ_false h2) y) (h_notJ_le 4 (hJ_false h4) y)
        (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
        (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
        (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
        (h_edge_le y _ _ hz3v) (h_edge_le y _ _ hz3a.symm)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      have hna02 : ¬ M.Adj (a 0) (a 2) := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha01 ha12 h
      have hna03 : ¬ M.Adj (a 0) (a 3) := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF h ha34 ha40.symm
      have hna0v : ¬ M.Adj (a 0) v := fun h => hv_a 0 h.symm
      have hna0w0 : ¬ M.Adj (a 0) w0 := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha01 hw01.symm h
      have hna0w3 : ¬ M.Adj (a 0) w3 := fun h =>
        R2.not_adj_of_cliqueFree_three hMTF ha40.symm hw34.symm h
      have hna0z3 : ¬ M.Adj (a 0) z3 := fun h => (hJ_false h4) ⟨z3, hz3v, hz3a, h.symm⟩
      have hw10' : M.Adj (a 0) w1 := hw10.symm
      simp only [M.loopless.irrefl (a 0), ha01, hna02, hna03, ha40.symm, hna0v, hna0w0,
        hw10', hna0w3, hna0z3, ite_false, ite_true]
      decide
  · -- Case 7: J = {0, 1, 2, 3}, K = ∅; S = 17, M = 6
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    refine weighted_list_contra M hdeg
      [(a 0, 2), (a 1, 1), (a 2, 1), (a 3, 2), (a 4, 2), (v, 3), (w0, 1), (w1, 2), (w2, 2), (w3, 1)] 17 6
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact cap_case6 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_notJ_le 4 (hJ_false h4) y)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
  · -- Case 8: J = {0, 1, 2, 3, 4} (Grötzsch); S = 29, M = 10
    obtain ⟨w0, hw0v, hw04, hw01⟩ := hJ_true h0
    obtain ⟨w1, hw1v, hw10, hw12⟩ := hJ_true h1
    obtain ⟨w2, hw2v, hw21, hw23⟩ := hJ_true h2
    obtain ⟨w3, hw3v, hw32, hw34⟩ := hJ_true h3
    obtain ⟨w4, hw4v, hw43, hw40⟩ := hJ_true h4
    refine weighted_list_contra M hdeg
      [(a 0, 3), (a 1, 3), (a 2, 3), (a 3, 3), (a 4, 3), (v, 4),
       (w0, 2), (w1, 2), (w2, 2), (w3, 2), (w4, 2)] 29 10
      rfl (fun y => ?_) (Or.inl ⟨hn_pos, by decide⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact cap_case7 (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _) (ite_one_le _)
      (h_edge_le y _ _ ha01) (h_edge_le y _ _ ha12) (h_edge_le y _ _ ha23) (h_edge_le y _ _ ha34) (h_edge_le y _ _ ha40)
      (h_edge_le y _ _ hw0v) (h_edge_le y _ _ hw04.symm) (h_edge_le y _ _ hw01.symm)
      (h_edge_le y _ _ hw1v) (h_edge_le y _ _ hw10.symm) (h_edge_le y _ _ hw12.symm)
      (h_edge_le y _ _ hw2v) (h_edge_le y _ _ hw21.symm) (h_edge_le y _ _ hw23.symm)
      (h_edge_le y _ _ hw3v) (h_edge_le y _ _ hw32.symm) (h_edge_le y _ _ hw34.symm)
      (h_edge_le y _ _ hw4v) (h_edge_le y _ _ hw43.symm) (h_edge_le y _ _ hw40.symm)

end Erdos128R2H1


/- ## Shared helpers exported for downstream reductions and proofs -/

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) :=
  R2.two_mul_induce_edgeSet_ncard G S

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False :=
  R2.not_adj_of_cliqueFree_three hTF hab hbc hac

lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) :=
  R2.sum_adj_union_indep G hdisj hI

lemma five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V :=
  R2.five_mul_indep_lt_two_mul_card G hTF hH I₀ hI₀

lemma five_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 :=
  R2.five_mul_edges_lt_sq G hTF hH

lemma not_colorable_three_of_gt_third {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hδ : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) :
    ¬ G.Colorable 3 :=
  R2.not_colorable_three_of_gt_third G hTF hH hδ

lemma exists_maximal_triangleFree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w :=
  R2.exists_maximal_triangleFree G hTF

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  have h1 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v) : Finset V) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma deg_lt_two_fifths_of_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) (v : V) :
    5 * (G.neighborSet v).ncard < 2 * Fintype.card V := by
  apply hα (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

lemma fractional_sparse_half_half {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℚ) (hx01 : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hquad : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  let xr : V → ℝ := fun v => ((x v : ℚ) : ℝ)
  have hxr0 : ∀ v, 0 ≤ xr v := fun v => by dsimp only [xr]; exact_mod_cast (hx01 v).1
  have hxr1 : ∀ v, xr v ≤ 1 := fun v => by dsimp only [xr]; exact_mod_cast (hx01 v).2
  have hsumr : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v : V, xr v := by
    have hfloor : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hnat : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ _
      have hreal : (2 : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hq : ((Fintype.card V : ℝ) / 2) ≤ ∑ v : V, xr v := by
      have hq' : ((Fintype.card V : ℚ) / 2 : ℝ) ≤ ((∑ v : V, x v : ℚ) : ℝ) := by
        exact_mod_cast hsum
      push_cast at hq'
      exact hq'
    linarith
  have hquadr : 25 * ∑ u : V, ∑ v : V, (if G.Adj u v then xr u * xr v else 0) ≤
      (Fintype.card V : ℝ) ^ 2 := by
    have hq' : ((25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) : ℚ) : ℝ) ≤
        (((Fintype.card V : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hquad
    push_cast at hq'
    convert hq' using 3
    rename_i u
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [xr]
  exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.fractional_sparse_half G xr hxr0 hxr1 hsumr hquadr


section Helpers

private lemma h1_induce_edge_card_le_prod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A B : Finset V)
    (hcover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ A.card * B.card := by
  classical
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hinj : Function.Injective (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have hsub : Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
      (G.induce (S : Set V)).edgeSet ⊆ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      rcases hcover u.1 u.2 v.1 v.2 hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(u.1, v.1), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(v.1, u.1), Finset.mem_product.mpr ⟨hv, hu⟩, by simp [g, Sym2.eq_swap]⟩)
  calc
    (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
        (G.induce (S : Set V)).edgeSet).ncard
      ≤ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((A ×ˢ B).image g).card := Set.ncard_coe_finset _
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B

private lemma h1_caseA_cut_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn4 : 4 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hcut : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let Nu : Finset V := (Finset.univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (Finset.univ : Finset V).filter (G.Adj w)
  have hNu_coe : (Nu : Set V) = G.neighborSet u := by
    ext x; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_coe : (Nw : Set V) = G.neighborSet w := by
    ext x; simp [Nw, SimpleGraph.mem_neighborSet]
  have hNu_card : Nu.card = (G.neighborSet u).ncard := by
    rw [← hNu_coe, Set.ncard_coe_finset]
  have hdiff_card : (Nu \ Nw).card = (G.neighborSet u \ G.neighborSet w).ncard := by
    have : ((Nu \ Nw : Finset V) : Set V) = G.neighborSet u \ G.neighborSet w := by
      rw [Finset.coe_sdiff, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hunion_card : (Nu ∪ Nw).card = (G.neighborSet u ∪ G.neighborSet w).ncard := by
    have : ((Nu ∪ Nw : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      rw [Finset.coe_union, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hdu_lt : Nu.card < Fintype.card V / 2 := by
    have hdu_deg : 5 * (G.neighborSet u).ncard < 2 * Fintype.card V :=
      deg_lt_two_fifths_of_alpha G hcf halpha u
    omega
  have hB_ge : Fintype.card V / 2 - Nu.card ≤ (Nw \ Nu).card := by
    have hdisj : Disjoint Nu (Nw \ Nu) := Finset.disjoint_sdiff
    have hunion : Nu ∪ (Nw \ Nu) = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have hc : Nu.card + (Nw \ Nu).card = (Nu ∪ Nw).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB_ge
  let S : Finset V := Nu ∪ B'
  have hdisj_SB : Disjoint Nu B' := Finset.disjoint_of_subset_right hB'sub Finset.disjoint_sdiff
  have hScard : S.card = Fintype.card V / 2 := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj_SB, hB'card]
    omega
  have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ (Nu \ Nw).card * B'.card := by
    apply h1_induce_edge_card_le_prod G S (Nu \ Nw) B'
    intro x hx y hy hxy
    dsimp only [S] at hx hy
    rcases Finset.mem_union.mp hx with hxNu | hxB <;> rcases Finset.mem_union.mp hy with hyNu | hyB
    · exfalso
      exact hcf {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNu).2, (Finset.mem_filter.mp hyNu).2, hxy⟩)
    · left
      refine ⟨Finset.mem_sdiff.mpr ⟨hxNu, fun hxNw => ?_⟩, hyB⟩
      have hyNw : y ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hyB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
    · right
      refine ⟨hxB, Finset.mem_sdiff.mpr ⟨hyNu, fun hyNw => ?_⟩⟩
      have hxNw : x ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hxB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
    · exfalso
      have hxNw : x ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hxB)).1
      have hyNw : y ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hyB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
  refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hScard]; omega, ?_⟩
  rw [hB'card, hNu_card, hdiff_card] at hedg
  calc 50 * (G.induce (S : Set V)).edgeSet.ncard
      ≤ 50 * ((G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard)) := Nat.mul_le_mul_left 50 hedg
    _ = 50 * (G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard) := by ring
    _ ≤ Fintype.card V ^ 2 := hcut

private lemma h1_caseA_common_nbhd_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn4 : 4 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (hcut : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard)) :
    50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V := by
  let Nu : Finset V := (Finset.univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (Finset.univ : Finset V).filter (G.Adj w)
  have hNu_coe : (Nu : Set V) = G.neighborSet u := by
    ext x; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_coe : (Nw : Set V) = G.neighborSet w := by
    ext x; simp [Nw, SimpleGraph.mem_neighborSet]
  have hdu : Nu.card = (G.neighborSet u).ncard := by rw [← hNu_coe, Set.ncard_coe_finset]
  have hdiff : (Nu \ Nw).card = (G.neighborSet u \ G.neighborSet w).ncard := by
    have : ((Nu \ Nw : Finset V) : Set V) = G.neighborSet u \ G.neighborSet w := by
      rw [Finset.coe_sdiff, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hinter : (Nu ∩ Nw).card = (G.neighborSet u ∩ G.neighborSet w).ncard := by
    have : ((Nu ∩ Nw : Finset V) : Set V) = G.neighborSet u ∩ G.neighborSet w := by
      rw [Finset.coe_inter, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hsplit : (Nu \ Nw).card + (Nu ∩ Nw).card = Nu.card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hdu_lt : Nu.card < Fintype.card V / 2 := by
    have hdu_deg : 5 * (G.neighborSet u).ncard < 2 * Fintype.card V :=
      deg_lt_two_fifths_of_alpha G hcf halpha u
    omega
  set n := Fintype.card V
  set k := n / 2
  set a := (Nu \ Nw).card
  set c := (Nu ∩ Nw).card
  set b := k - Nu.card
  have hab_sum : a + b = k - c := by omega
  have hcut' : n ^ 2 < 50 * a * b := by
    rw [← hdiff, ← hdu] at hcut
    exact hcut
  have hamgm : 4 * (a * b) ≤ (k - c) ^ 2 := by
    have hsq : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    have hsum_z : (a : ℤ) + (b : ℤ) = ((k - c : ℕ) : ℤ) := by exact_mod_cast hab_sum
    have : 4 * ((a : ℤ) * (b : ℤ)) ≤ ((k - c : ℕ) : ℤ) ^ 2 := by nlinarith
    exact_mod_cast this
  have h2n2 : 2 * n ^ 2 < 25 * (k - c) ^ 2 := by nlinarith
  by_contra hge
  push Not at hge
  rw [← hinter] at hge
  have hkc_le : 50 * (k - c) ≤ 14 * n := by omega
  have hsq_le : 2500 * (k - c) ^ 2 ≤ 196 * n ^ 2 := by nlinarith
  nlinarith

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ∑ u ∈ S, #(T.filter (G.Adj u))

private lemma crossEdges_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  simp [G.adj_comm]

private lemma crossEdges_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_eq_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (h : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    crossEdges G S T = 0 := by
  unfold crossEdges
  apply Finset.sum_eq_zero; intro u hu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v hv => h u hu v hv

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ T : Finset V} (hd : Disjoint S₁ S₂) :
    crossEdges G (S₁ ∪ S₂) T = crossEdges G S₁ T + crossEdges G S₂ T := by
  unfold crossEdges
  exact Finset.sum_union hd

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T₁ T₂ : Finset V} (hd : Disjoint T₁ T₂) :
    crossEdges G S (T₁ ∪ T₂) = crossEdges G S T₁ + crossEdges G S T₂ := by
  rw [crossEdges_symm, crossEdges_union_left G hd, crossEdges_symm G T₁ S, crossEdges_symm G T₂ S]

private lemma induce_union_edgeSet_ncard {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (hd : Disjoint S T) :
    (G.induce ((S ∪ T : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S T +
        (G.induce (T : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self G (S ∪ T)
  rw [crossEdges_union_left G hd, crossEdges_union_right G hd, crossEdges_union_right G hd,
    crossEdges_self G S, crossEdges_self G T, crossEdges_symm G T S] at h1
  omega

private lemma induce_indep_edgeSet_ncard {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hI : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (G.induce (S : Set V)).edgeSet.ncard = 0 := by
  have h1 := crossEdges_self G S
  rw [crossEdges_eq_zero G hI] at h1
  omega

private lemma crossEdges_univ_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  unfold crossEdges
  rw [two_mul_edgeSet_ncard]
  apply Finset.sum_congr rfl; intro v _
  exact (ncard_neighborSet_eq_card_filter G v).symm

private lemma sum_blocks {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (f : V → ι) (w : ι → ℚ) :
    ∑ v : V, w (f v) = ∑ i : ι, (#(Finset.univ.filter (fun v => f v = i)) : ℚ) * w i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have hcongr : ∑ v ∈ Finset.univ.filter (fun v => f v = i), w (f v) =
      ∑ _v ∈ Finset.univ.filter (fun v => f v = i), w i := by
    apply Finset.sum_congr rfl; intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma quad_sum_blocks {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ι) (w : ι → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
      ∑ i : ι, ∑ j : ι,
        (crossEdges G (Finset.univ.filter (fun v => f v = i))
                      (Finset.univ.filter (fun v => f v = j)) : ℚ) * (w i * w j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have hinner : ∀ u ∈ Finset.univ.filter (fun v => f v = i),
      (∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
        ∑ j : ι, (#((Finset.univ.filter (fun v => f v = j)).filter (G.Adj u)) : ℚ) *
          (w i * w j) := by
    intro u hu
    have hfu : f u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v hv
    have hfv : f v = j := (Finset.mem_filter.mp hv).2
    by_cases hadj : G.Adj u v
    · simp [hadj, hfu, hfv]
    · simp [hadj]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_mul]
  congr 1
  unfold crossEdges
  exact (Nat.cast_sum _ _).symm

/-- Mantel's theorem for every induced subgraph of a triangle-free graph. -/
lemma mantel_edge_bound {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (S : Finset V) :
    4 * (G.induce (S : Set V)).edgeSet.ncard ≤ S.card ^ 2 := by
  set eS := (G.induce (S : Set V)).edgeSet.ncard
  let d : V → ℕ := fun u => #(S.filter (G.Adj u))
  have hsum : ∑ u ∈ S, d u = 2 * eS := (two_mul_induce_edgeSet_ncard G S).symm
  have hadj_sum : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → d u + d v ≤ S.card := by
    intro u _ v _ huv
    have hdisj : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro z hzu hzv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hzv).2
        (Finset.mem_filter.mp hzu).2
    have hsub : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc d u + d v = #(S.filter (G.Adj u) ∪ S.filter (G.Adj v)) :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hD_le : ∑ u ∈ S, d u ^ 2 ≤ S.card * eS := by
    have h1 : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) ≤
        ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card := by
      apply Finset.sum_le_sum; intro u hu
      apply Finset.sum_le_sum; intro v hv
      exact hadj_sum u hu v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    have h2 : ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card = 2 * eS * S.card := by
      simp_rw [Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_mul, hsum]
    have h3 : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) = 2 * ∑ u ∈ S, d u ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hleft : ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), d u = ∑ u ∈ S, d u ^ 2 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_const, smul_eq_mul, sq]
      have hright : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), d v = ∑ u ∈ S, d u ^ 2 := by
        have hrew : ∀ u ∈ S, ∑ v ∈ S.filter (G.Adj u), d v =
            ∑ v ∈ S, if G.Adj u v then d v else 0 := by
          intro u _; rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        have : ∑ u ∈ S, (if G.Adj u v then d v else 0) =
            ∑ _u ∈ S.filter (G.Adj v), d v := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          simp [G.adj_comm]
        rw [this, Finset.sum_const, smul_eq_mul, sq]
      omega
    have h4 : 2 * ∑ u ∈ S, d u ^ 2 ≤ 2 * (S.card * eS) := by
      calc 2 * ∑ u ∈ S, d u ^ 2 = ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) := h3.symm
        _ ≤ ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card := h1
        _ = 2 * eS * S.card := h2
        _ = 2 * (S.card * eS) := by ring
    omega
  have hcs : (∑ u ∈ S, d u) ^ 2 ≤ S.card * ∑ u ∈ S, d u ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * (S.card : ℤ) * (∑ u ∈ S, (d u : ℤ) ^ 2) - 2 * (∑ u ∈ S, (d u : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]; ring
    have hiz : (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 := by linarith
    exact_mod_cast hiz
  rw [hsum] at hcs
  by_cases he0 : eS = 0
  · simp [he0]
  · have : 4 * eS * eS ≤ S.card ^ 2 * eS := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero he0)

/- ## Section 2: Exact independent-set / degree-density coupling -/

private lemma indep_comp_alg {n w eW : ℚ} (hn : 0 ≤ n) (hw : 0 < w)
    (hnw : n ≤ 2 * w) (hle : 25 * eW ≤ 2 * w ^ 2) :
    let t := n / (2 * w)
    0 ≤ t ∧ t ≤ 1 ∧ n / 2 ≤ w * t ∧ 25 * (2 * eW * (t * t)) ≤ n ^ 2 := by
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · field_simp [hw.ne']; linarith
  · have h1 : 25 * (2 * eW * (n / (2 * w) * (n / (2 * w)))) =
        (25 * eW) * n ^ 2 / (2 * w ^ 2) := by field_simp [hw.ne']; try ring
    rw [h1, div_le_iff₀ (by positivity)]; nlinarith

lemma indep_complement_edge_bound {V : Type} [Fintype V]
    (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Iᶜ = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h
    change #Wf + #If = n at h
    omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hn_pos : 0 < n := by omega
  have hw_pos : 0 < #Wf := by omega
  let f : V → Fin 2 := fun v => if v ∈ If then 0 else 1
  have hP0 : Finset.univ.filter (fun v => f v = 0) = If := by
    ext v; dsimp only [f]; simp
  have hP1 : Finset.univ.filter (fun v => f v = 1) = Wf := by
    ext v; dsimp only [f, Wf]; simp
  by_contra hle; push Not at hle
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnw_q : (n : ℚ) ≤ 2 * (#Wf : ℚ) := by exact_mod_cast (show n ≤ 2 * #Wf by omega)
  have hle_q : 25 * ((G.induce Iᶜ).edgeSet.ncard : ℚ) ≤ 2 * ((#Wf : ℚ) ^ 2) := by
    have : 25 * (G.induce Iᶜ).edgeSet.ncard ≤ 2 * (#Wf) ^ 2 := by rw [hw, ← hi]; exact hle
    exact_mod_cast this
  obtain ⟨ht_pos, ht_le1, hsum_w, hedge_w⟩ :=
    indep_comp_alg (Nat.cast_nonneg n) hwq_pos hnw_q hle_q
  let t : ℚ := (n : ℚ) / (2 * (#Wf : ℚ))
  let w : Fin 2 → ℚ := fun j => match j with | 0 => 0 | 1 => t
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = k; fin_cases k <;> dsimp [w]
    · exact ⟨le_refl 0, by norm_num⟩
    · exact ⟨ht_pos, ht_le1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    linarith
  have hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) ≤
      (n : ℚ) ^ 2 := by
    rw [quad_sum_blocks G f w, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    rw [crossEdges_self G Wf, ← hWf_eq]
    calc _ = 25 * (2 * ((G.induce Iᶜ).edgeSet.ncard : ℚ) * (t * t)) := by push_cast; ring
      _ ≤ (n : ℚ) ^ 2 := hedge_w
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

private lemma indep_density_alg {n i w e c eW : ℚ}
    (hn : 0 < n) (hw : 0 < w) (hsum_iw : i + w = n) (h2i : 2 * i < n)
    (he : e = c + eW) (hcomp : 2 * w ^ 2 < 25 * eW) :
    let t := (n - 2 * i) / (2 * w)
    0 < t ∧ t ≤ 1 ∧ n / 2 ≤ i * 1 + w * t ∧
    (n ^ 2 < 25 * (0 * (1 * 1) + c * (1 * t) + (c * (t * 1) + 2 * eW * (t * t))) →
      2 * n * w ^ 2 < 25 * (n - 2 * i) * e) := by
  dsimp only
  set t : ℚ := (n - 2 * i) / (2 * w)
  have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
  have ht_le1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hsum : n / 2 ≤ i * 1 + w * t := by dsimp [t]; field_simp [hw.ne']; linarith
  refine ⟨ht_pos, ht_le1, hsum, fun hgt => ?_⟩
  have h1mt : 1 - t = n / (2 * w) := by dsimp [t]; field_simp [hw.ne']; linarith
  have hgt' : n ^ 2 < 50 * t * e - 50 * t * (1 - t) * eW := by
    have hrew : 25 * (0 * (1 * 1) + c * (1 * t) + (c * (t * 1) + 2 * eW * (t * t))) =
        50 * t * e - 50 * t * (1 - t) * eW := by rw [he]; ring
    linarith
  have h1mt_pos : 0 < 1 - t := by rw [h1mt]; positivity
  have hsub_gt : 4 * t * (1 - t) * w ^ 2 < 50 * t * (1 - t) * eW := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht_pos h1mt_pos
    nlinarith
  have hprod : 4 * t * (1 - t) * w ^ 2 = n * (n - 2 * i) := by
    rw [h1mt]; dsimp [t]; field_simp [hw.ne']; ring
  have h50t : 2 * n * w < 50 * t * e := by
    have : n ^ 2 + n * (n - 2 * i) = 2 * n * w := by nlinarith [hsum_iw]
    linarith
  have hmul : 50 * t * e * w = 25 * (n - 2 * i) * e := by
    dsimp [t]; field_simp [hw.ne']; ring
  have := mul_lt_mul_of_pos_right h50t hw
  linarith

lemma indep_density_coupling {V : Type} [Fintype V]
    (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
      25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Iᶜ = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h
    change #Wf + #If = n at h
    omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hn_pos : 0 < n := by omega
  have hw_pos : 0 < #Wf := by omega
  have hIf_indep : ∀ u ∈ If, ∀ v ∈ If, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact hI (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) (G.ne_of_adj huv) huv
  have he_part : G.edgeSet.ncard = crossEdges G If Wf + (G.induce (Wf : Set V)).edgeSet.ncard := by
    have hdisj : Disjoint If Wf := Finset.disjoint_sdiff
    have hunion : If ∪ Wf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ If)
    have h1 := induce_union_edgeSet_ncard G hdisj
    rw [hunion, induce_indep_edgeSet_ncard G hIf_indep, zero_add] at h1
    have hall : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
      have h2 := crossEdges_self G Finset.univ
      rw [crossEdges_univ_eq G] at h2; omega
    omega
  have hcomp := indep_complement_edge_bound G hH hα I hI
  rw [hi, hWf_eq] at hcomp
  let f : V → Fin 2 := fun v => if v ∈ If then 0 else 1
  have hP0 : Finset.univ.filter (fun v => f v = 0) = If := by ext v; dsimp only [f]; simp
  have hP1 : Finset.univ.filter (fun v => f v = 1) = Wf := by ext v; dsimp only [f, Wf]; simp
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have hsum_iw : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by
    exact_mod_cast (show #If + #Wf = n by omega)
  have h2i_q : 2 * (#If : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #If < n by omega)
  have he_q : (G.edgeSet.ncard : ℚ) =
      (crossEdges G If Wf : ℚ) + ((G.induce (Wf : Set V)).edgeSet.ncard : ℚ) := by
    exact_mod_cast he_part
  have hcomp_q : 2 * (#Wf : ℚ) ^ 2 < 25 * ((G.induce (Wf : Set V)).edgeSet.ncard : ℚ) := by
    have : 2 * (#Wf) ^ 2 < 25 * (G.induce (Wf : Set V)).edgeSet.ncard := by rw [hw]; exact hcomp
    exact_mod_cast this
  obtain ⟨ht_pos, ht_le1, hsum_w, hfinal_step⟩ :=
    indep_density_alg hnq_pos hwq_pos hsum_iw h2i_q he_q hcomp_q
  let t : ℚ := ((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Wf : ℚ))
  let w : Fin 2 → ℚ := fun j => match j with | 0 => 1 | 1 => t
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = k; fin_cases k <;> dsimp [w]
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨ht_pos.le, ht_le1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    exact hsum_w
  have hgt : (n : ℚ) ^ 2 <
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  rw [quad_sum_blocks G f w, Fin.sum_univ_two] at hgt
  simp only [Fin.sum_univ_two, hP0, hP1] at hgt
  dsimp only [w] at hgt
  rw [crossEdges_eq_zero G hIf_indep, crossEdges_symm G Wf If, crossEdges_self G Wf] at hgt
  push_cast at hgt
  have hfinal_q : 2 * (n : ℚ) * (#Wf : ℚ) ^ 2 <
      25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ) := hfinal_step hgt
  have h2i_le : 2 * #If ≤ n := by omega
  have hfinal_n : 2 * n * (#Wf) ^ 2 < 25 * (n - 2 * #If) * G.edgeSet.ncard := by
    have : ((2 * n * (#Wf) ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #If) * G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2i_le]; linarith
    exact_mod_cast this
  rw [hi, ← hw]; exact hfinal_n

/- ## Section 3: Exact 4-part fractional cuts & global density floor `10 * e > n ^ 2` -/

private lemma caseA_four_part_alg {n a b c r du dw EAB EAR EBR ECR ERR e : ℚ}
    (hnq : 0 < n) (haq : 0 < a) (hbq : 0 < b) (hrq : 0 < r)
    (hEAB_nn : 0 ≤ EAB)
    (hpu_q : a + c = du) (hpw_q : b + c = dw) (htot_q : a + b + c + r = n)
    (hcov_q : n ≤ 2 * (a + b + c))
    (hp_pos : 0 < n - 2 * du) (hpw_pos : 0 < n - 2 * dw) (hqb_pos : 0 < n - 2 * b)
    (he_q : e = EAB + EAR + EBR + ECR + ERR)
    (h4cut : ∀ xA xB xC xR : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xB → xB ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xR → xR ≤ 1 →
      n / 2 ≤ a * xA + b * xB + c * xC + r * xR →
      n ^ 2 < 50 * (xA * xB * EAB + xA * xR * EAR +
        xB * xR * EBR + xC * xR * ECR + xR * xR * ERR)) :
    b * n ^ 2 < 25 * (n - 2 * du) * EAB ∧
    a * n ^ 2 < 25 * (n - 2 * dw) * EAB ∧
    n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) <
      25 * (n - 2 * du) * (n - 2 * b) * e ∧
    n ^ 2 < 10 * e ∧
    4 * n ^ 2 * r + n ^ 3 < 100 * e * r ∧
    8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 := by
  have hW1_q : b * n ^ 2 < 25 * (n - 2 * du) * EAB := by
    let y : ℚ := (n - 2 * du) / (2 * b)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by dsimp [y]; rw [div_le_one (by positivity)]; linarith
    have hmass : n / 2 ≤ a * 1 + b * y + c * 1 + r * 0 := by
      dsimp only [y]; field_simp [hbq.ne']; linarith
    have h1 := h4cut 1 y 1 0 (by norm_num) (by norm_num) hy0 hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmass
    simp only [one_mul, mul_zero, zero_mul, add_zero] at h1
    have hrew : 50 * (y * EAB) * b = 25 * (n - 2 * du) * EAB := by
      dsimp only [y]; field_simp [hbq.ne']; ring
    have := mul_lt_mul_of_pos_right h1 hbq
    linarith
  have hW2_q : a * n ^ 2 < 25 * (n - 2 * dw) * EAB := by
    let x : ℚ := (n - 2 * dw) / (2 * a)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one (by positivity)]; linarith
    have hmass : n / 2 ≤ a * x + b * 1 + c * 1 + r * 0 := by
      dsimp only [x]; field_simp [haq.ne']; linarith
    have h2 := h4cut x 1 1 0 hx0 hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmass
    simp only [mul_one, mul_zero, zero_mul, add_zero] at h2
    have hrew : 50 * (x * EAB) * a = 25 * (n - 2 * dw) * EAB := by
      dsimp only [x]; field_simp [haq.ne']; ring
    have := mul_lt_mul_of_pos_right h2 haq
    linarith
  let t1 : ℚ := (n - 2 * du) / (2 * r)
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have ht1_le1 : t1 ≤ 1 := by dsimp [t1]; rw [div_le_one (by positivity)]; linarith
  have hW3 : n ^ 2 / (50 * t1) < EAR + ECR + t1 * ERR := by
    have hmass : n / 2 ≤ a * 1 + b * 0 + c * 1 + r * t1 := by
      dsimp only [t1]; field_simp [hrq.ne']; linarith
    have h3 := h4cut 1 0 1 t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht1_pos.le ht1_le1 hmass
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let t2 : ℚ := (n - 2 * b) / (2 * r)
  have ht2_pos : 0 < t2 := by dsimp [t2]; positivity
  have ht2_le1 : t2 ≤ 1 := by dsimp [t2]; rw [div_le_one (by positivity)]; linarith
  have hW4 : n ^ 2 / (50 * t2) < EBR + t2 * ERR := by
    have hmass : n / 2 ≤ a * 0 + b * 1 + c * 0 + r * t2 := by
      dsimp only [t2]; field_simp [hrq.ne']; linarith
    have h4 := h4cut 0 1 0 t2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht2_pos.le ht2_le1 hmass
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ht12 : t1 + t2 = 1 := by
    dsimp only [t1, t2]; field_simp [hrq.ne']; linarith
  have hEAB_lb : b * n ^ 2 / (25 * (n - 2 * du)) < EAB := by
    rw [div_lt_iff₀ (by positivity)]; linarith [hW1_q]
  have hsum34 : n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) < EAR + EBR + ECR + ERR := by
    have : EAR + ECR + t1 * ERR + (EBR + t2 * ERR) = EAR + EBR + ECR + (t1 + t2) * ERR := by ring
    rw [ht12, one_mul] at this; linarith
  have hLP_q : n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) <
      25 * (n - 2 * du) * (n - 2 * b) * e := by
    have hsum_all : b * n ^ 2 / (25 * (n - 2 * du)) +
        n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) < e := by
      linarith [hEAB_lb, hsum34, he_q]
    have hT1 : (b * n ^ 2 / (25 * (n - 2 * du))) * (25 * (n - 2 * du) * (n - 2 * b)) =
        b * n ^ 2 * (n - 2 * b) := by
      have h25p : 25 * (n - 2 * du) ≠ 0 := by positivity
      field_simp [h25p]; try ring
    have hT2 : (n ^ 2 / (50 * t1)) * (25 * (n - 2 * du) * (n - 2 * b)) =
        r * n ^ 2 * (n - 2 * b) := by
      dsimp only [t1]
      have : 50 * ((n - 2 * du) / (2 * r)) = 25 * (n - 2 * du) / r := by ring
      rw [this]
      have h25p : 25 * (n - 2 * du) ≠ 0 := by positivity
      field_simp [h25p, hrq.ne']; try ring
    have hT3 : (n ^ 2 / (50 * t2)) * (25 * (n - 2 * du) * (n - 2 * b)) =
        r * n ^ 2 * (n - 2 * du) := by
      dsimp only [t2]
      have : 50 * ((n - 2 * b) / (2 * r)) = 25 * (n - 2 * b) / r := by ring
      rw [this]
      have h25q : 25 * (n - 2 * b) ≠ 0 := by positivity
      field_simp [h25q, hrq.ne']; try ring
    have hLHS_eq : (b * n ^ 2 / (25 * (n - 2 * du)) +
        n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2)) *
        (25 * (n - 2 * du) * (n - 2 * b)) =
        n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) := by
      have hbr : b + r = n - du := by linarith
      calc _ = b * n ^ 2 * (n - 2 * b) + r * n ^ 2 * (n - 2 * b) + r * n ^ 2 * (n - 2 * du) := by
            linear_combination hT1 + hT2 + hT3
        _ = n ^ 2 * ((b + r) * (n - 2 * b) + r * (n - 2 * du)) := by ring
        _ = n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) := by rw [hbr]
    have hpos_mul : 0 < 25 * (n - 2 * du) * (n - 2 * b) := by positivity
    have := mul_lt_mul_of_pos_right hsum_all hpos_mul
    linarith
  have h10e_q : n ^ 2 < 10 * e := by
    have hEAB50 : n ^ 2 / 50 < EAB := by
      have hle_b : n - 2 * du ≤ 2 * b := by linarith
      have h1 : b * n ^ 2 < 50 * b * EAB := by
        have := mul_le_mul_of_nonneg_right hle_b hEAB_nn
        linarith [hW1_q]
      have h2 : n ^ 2 < 50 * EAB := by
        have : b * n ^ 2 < b * (50 * EAB) := by linarith
        exact lt_of_mul_lt_mul_left this hbq.le
      linarith
    have hR25 : 2 * n ^ 2 / 25 < EAR + EBR + ECR + ERR := by
      have hamhm : 4 ≤ 1 / t1 + 1 / t2 := by
        have hsq : 0 ≤ (t1 - t2) ^ 2 := sq_nonneg _
        have : 4 * (t1 * t2) ≤ (t1 + t2) ^ 2 := by linarith
        rw [ht12] at this
        have h1 : 1 / t1 + 1 / t2 = (t1 + t2) / (t1 * t2) := by
          field_simp [ht1_pos.ne', ht2_pos.ne']; ring
        rw [h1, ht12, le_div_iff₀ (mul_pos ht1_pos ht2_pos)]; linarith
      have : 2 * n ^ 2 / 25 ≤ n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) := by
        have hrew : n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) = (n ^ 2 / 50) * (1 / t1 + 1 / t2) := by ring
        rw [hrew]
        have := mul_le_mul_of_nonneg_left hamhm (show 0 ≤ n ^ 2 / 50 by positivity)
        linarith
      linarith
    linarith [hEAB50, hR25, he_q]
  set p : ℚ := n - 2 * du
  set q : ℚ := n - 2 * b
  have hpq_sum : p + q = 2 * r := by dsimp [p, q]; linarith
  have h2 : n ^ 2 * (n * q + p * q + 2 * r * p) < 50 * p * q * e := by
    have hnd : 2 * (n - du) = n + p := by dsimp [p]; ring
    have heq : n ^ 2 * (n * q + p * q + 2 * r * p) =
        2 * (n ^ 2 * ((n - du) * q + r * p)) := by
      linear_combination - n ^ 2 * q * hnd
    linarith [hLP_q]
  have hdiv : n ^ 2 * (n / p + 1 + 2 * r / q) < 50 * e := by
    have hrew : n ^ 2 * (n / p + 1 + 2 * r / q) * (p * q) =
        n ^ 2 * (n * q + p * q + 2 * r * p) := by field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    have hpq_pos : 0 < p * q := mul_pos hp_pos hqb_pos
    have : n ^ 2 * (n / p + 1 + 2 * r / q) * (p * q) < (50 * e) * (p * q) := by linarith
    exact lt_of_mul_lt_mul_right this hpq_pos.le
  have hmul2r : n ^ 2 * (4 * r + n + n * q / p + 2 * r * p / q) < 100 * e * r := by
    have hrew : n ^ 2 * (n / p + 1 + 2 * r / q) * (2 * r) =
        n ^ 2 * (4 * r + n + n * q / p + 2 * r * p / q) := by
      have hr : r = (p + q) / 2 := by linarith [hpq_sum]
      rw [hr]; field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    have := mul_lt_mul_of_pos_right hdiv (show 0 < 2 * r by positivity)
    linarith
  have hlin : 4 * n ^ 2 * r + n ^ 3 < 100 * e * r := by
    have h1 : 0 < n ^ 2 * (n * q / p + 2 * r * p / q) := by positivity
    linarith
  have hamgm : 8 * n * r ≤ (n * q / p + 2 * r * p / q) ^ 2 := by
    have hsq : 0 ≤ (n * q / p - 2 * r * p / q) ^ 2 := sq_nonneg _
    have hprod : (n * q / p) * (2 * r * p / q) = 2 * n * r := by
      field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    nlinarith only [hsq, hprod]
  have hsq_gt : 8 * n ^ 5 * r < (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 := by
    have h1 : 8 * n ^ 5 * r ≤ (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 := by
      have hrew : (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 =
          n ^ 4 * (n * q / p + 2 * r * p / q) ^ 2 := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hamgm (pow_nonneg hnq.le 4)
      linarith
    have hposL : 0 < n ^ 2 * (n * q / p + 2 * r * p / q) := by positivity
    have hdiff_gt : n ^ 2 * (n * q / p + 2 * r * p / q) <
        100 * e * r - (4 * n ^ 2 * r + n ^ 3) := by linarith
    have hsq_lt : (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 <
        (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 := by
      nlinarith only [hposL, hdiff_gt]
    linarith
  have hpoly_q : 8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 := by
    have hexp : (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 =
        (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 -
        2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) := by ring
    linarith
  exact ⟨hW1_q, hW2_q, hLP_q, h10e_q, hlin, hpoly_q⟩

lemma caseA_four_part_cuts {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (_huw : u ≠ w) (_hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let B := G.neighborSet w \ G.neighborSet u
    let C := G.neighborSet u ∩ G.neighborSet w
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    50 * C.ncard < 11 * n ∧
    B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
    A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
    n ^ 2 * ((n - (G.neighborSet u).ncard) * (n - 2 * B.ncard) +
      R.ncard * (n - 2 * (G.neighborSet u).ncard)) <
      25 * (n - 2 * (G.neighborSet u).ncard) * (n - 2 * B.ncard) * G.edgeSet.ncard ∧
    n ^ 2 < 10 * G.edgeSet.ncard ∧
    4 * n ^ 2 * R.ncard + n ^ 3 < 100 * G.edgeSet.ncard * R.ncard ∧
    8 * n ^ 5 * R.ncard + 2 * (100 * G.edgeSet.ncard * R.ncard) * (4 * n ^ 2 * R.ncard + n ^ 3) <
      (100 * G.edgeSet.ncard * R.ncard) ^ 2 + (4 * n ^ 2 * R.ncard + n ^ 3) ^ 2 := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_set : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_set : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_set : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_set : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hR_set : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_set, hB_set]; norm_cast
  have hNu_c : (G.neighborSet u).ncard = #Nu := by rw [hNu_set, Set.ncard_coe_finset]
  have hNw_c : (G.neighborSet w).ncard = #Nw := by rw [hNw_set, Set.ncard_coe_finset]
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_set, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    rw [hU_set, Set.ncard_coe_finset]
  have hR_c : (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = #Rf := by
    rw [hR_set, Set.ncard_coe_finset]
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdw_lt : 5 * #Nw < 2 * n := by rw [← hNw_c]; exact deg_lt_two_fifths_of_alpha G hTF hα w
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hpart_w : #Bf + #Cf = #Nw := by
    have := Finset.card_sdiff_add_card_inter Nw Nu
    rw [Finset.inter_comm] at this
    exact this
  have hpart_U : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have hd : Disjoint Nu Bf := Finset.disjoint_sdiff
    have hu : Nu ∪ Bf = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hpart_V : #(Nu ∪ Nw) + #Rf = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h
    change #Rf + #(Nu ∪ Nw) = n at h
    omega
  have hcov_f : n ≤ 2 * (#Af + #Bf + #Cf) := by rw [hpart_U, ← hU_c]; exact hcov
  have hn_pos : 0 < n := by omega
  have ha_pos : 0 < #Af := by omega
  have hb_pos : 0 < #Bf := by omega
  have hr_pos : 0 < #Rf := by omega
  have hn4 : 4 ≤ n := by
    have h3 : 3 ≤ n := by
      have hu1 := hα ({u} : Set V) (fun x hx y hy hxy => absurd (hx.trans hy.symm) hxy)
      rw [Set.ncard_singleton] at hu1; omega
    by_contra hn_lt
    have hn3 : n = 3 := by omega
    have h2uw : ({u, w} : Set V).ncard = 2 := Set.ncard_pair _huw
    have hHuw := hH ({u, w} : Set V) (by rw [h2uw]; omega)
    have he0 : (G.induce ({u, w} : Set V)).edgeSet = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hx : (x : V) = u ∨ (x : V) = w := x.2
        have hy : (y : V) = u ∨ (y : V) = w := y.2
        have hadj : G.Adj (x : V) (y : V) := he
        rcases hx with hxu | hxw <;> rcases hy with hyu | hyw
        · rw [hxu, hyu] at hadj; exact G.loopless.irrefl _ hadj
        · rw [hxu, hyw] at hadj; exact _hnuw hadj
        · rw [hxw, hyu] at hadj; exact _hnuw hadj.symm
        · rw [hxw, hyw] at hadj; exact G.loopless.irrefl _ hadj
    rw [he0, Set.ncard_empty] at hHuw
    omega
  have hC_lt : 50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n := by
    apply h1_caseA_common_nbhd_bound G hTF hn4 hα u w
    by_contra hcut; push Not at hcut
    obtain ⟨V', hV1, hV2⟩ := h1_caseA_cut_sparse_half G hTF hn4 hα u w hcov hcut
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ u
  have hNw_ind : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ w
  have hAA : crossEdges G Af Af = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hBB : crossEdges G Bf Bf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hCC : crossEdges G Cf Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAC : crossEdges G Af Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hBC : crossEdges G Bf Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).2
  have hCA : crossEdges G Cf Af = 0 := by rw [crossEdges_symm, hAC]
  have hCB : crossEdges G Cf Bf = 0 := by rw [crossEdges_symm, hBC]
  have hAB_ind : (G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard = crossEdges G Af Bf := by
    have hd : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      exact (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1
    rw [induce_union_edgeSet_ncard G hd,
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1),
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)]
    omega
  set EAB := crossEdges G Af Bf
  set EAR := crossEdges G Af Rf
  set EBR := crossEdges G Bf Rf
  set ECR := crossEdges G Cf Rf
  set ERR := (G.induce (Rf : Set V)).edgeSet.ncard
  let f : V → Fin 4 := fun z =>
    if z ∈ Af then 0 else if z ∈ Bf then 1 else if z ∈ Cf then 2 else 3
  have hP0 : Finset.univ.filter (fun z => f z = 0) = Af := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af <;> [simp [hA]; simp [hA]]
    by_cases hB : z ∈ Bf <;> [simp [hB]; simp [hB]]
    by_cases hC : z ∈ Cf <;> simp [hC]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = Bf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af
    · have hnotB : z ∉ Bf := fun hB => (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
      simp [hA, hnotB]
    · by_cases hB : z ∈ Bf
      · simp [hA, hB]
      · by_cases hC : z ∈ Cf <;> simp [hA, hB, hC]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = Cf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af
    · have hnotC : z ∉ Cf := fun hC => (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hC).2
      simp [hA, hnotC]
    · by_cases hB : z ∈ Bf
      · have hnotC : z ∉ Cf := fun hC => (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hC).1
        simp [hA, hB, hnotC]
      · by_cases hC : z ∈ Cf <;> simp [hA, hB, hC]
  have hP3 : Finset.univ.filter (fun z => f z = 3) = Rf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Rf, Af, Bf, Cf,
      Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    by_cases hu : z ∈ Nu <;> by_cases hw : z ∈ Nw <;> simp [hu, hw]
  have he_decomp : G.edgeSet.ncard = EAB + EAR + EBR + ECR + ERR := by
    have h1 := quad_sum_blocks G f (fun _ => (1 : ℚ))
    have hL : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) * 1 else 0) =
        ((2 * G.edgeSet.ncard : ℕ) : ℚ) := by
      rw [← crossEdges_univ_eq G]
      unfold crossEdges; rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
    rw [hL, Fin.sum_univ_four] at h1
    simp only [Fin.sum_univ_four, hP0, hP1, hP2, hP3, mul_one, hAA, hBB, hCC, hAC, hBC, hCA, hCB,
      Nat.cast_zero, add_zero, zero_add, crossEdges_symm G Bf Af,
      crossEdges_symm G Rf Af, crossEdges_symm G Rf Bf, crossEdges_symm G Rf Cf,
      crossEdges_self G Rf] at h1
    have h1q : ((2 * G.edgeSet.ncard : ℕ) : ℚ) =
        ((2 * (EAB + EAR + EBR + ECR + ERR) : ℕ) : ℚ) := by
      dsimp only [EAB, EAR, EBR, ECR, ERR]; push_cast at h1 ⊢; linarith
    have h1n : 2 * G.edgeSet.ncard = 2 * (EAB + EAR + EBR + ECR + ERR) := by exact_mod_cast h1q
    omega
  have h4cut : ∀ xA xB xC xR : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xB → xB ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xR → xR ≤ 1 →
      (n : ℚ) / 2 ≤ (#Af : ℚ) * xA + (#Bf : ℚ) * xB + (#Cf : ℚ) * xC + (#Rf : ℚ) * xR →
      (n : ℚ) ^ 2 < 50 * (xA * xB * (EAB : ℚ) + xA * xR * (EAR : ℚ) +
        xB * xR * (EBR : ℚ) + xC * xR * (ECR : ℚ) + xR * xR * (ERR : ℚ)) := by
    intro xA xB xC xR hA0 hA1 hB0 hB1 hC0 hC1 hR0 hR1 hmass
    let wv : Fin 4 → ℚ := fun i => match i with | 0 => xA | 1 => xB | 2 => xC | 3 => xR
    have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
      intro z
      generalize f z = k
      fin_cases k <;> dsimp [wv]
      · exact ⟨hA0, hA1⟩
      · exact ⟨hB0, hB1⟩
      · exact ⟨hC0, hC1⟩
      · exact ⟨hR0, hR1⟩
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
      rw [sum_blocks f wv, Fin.sum_univ_four, hP0, hP1, hP2, hP3]
      dsimp [wv]; linarith
    by_contra hle; push Not at hle
    have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
        (n : ℚ) ^ 2 := by
      rw [quad_sum_blocks G f wv, Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, hP0, hP1, hP2, hP3, hAA, hBB, hCC, hAC, hBC, hCA, hCB,
        Nat.cast_zero, zero_mul, add_zero, zero_add, crossEdges_symm G Bf Af,
        crossEdges_symm G Rf Af, crossEdges_symm G Rf Bf, crossEdges_symm G Rf Cf,
        crossEdges_self G Rf]
      dsimp only [wv, EAB, EAR, EBR, ECR, ERR] at hle ⊢
      calc _ = 50 * (xA * xB * (crossEdges G Af Bf : ℚ) + xA * xR * (crossEdges G Af Rf : ℚ) +
            xB * xR * (crossEdges G Bf Rf : ℚ) + xC * xR * (crossEdges G Cf Rf : ℚ) +
            xR * xR * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ)) := by push_cast; ring
        _ ≤ (n : ℚ) ^ 2 := hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have haq : (0 : ℚ) < (#Af : ℚ) := by exact_mod_cast ha_pos
  have hbq : (0 : ℚ) < (#Bf : ℚ) := by exact_mod_cast hb_pos
  have hrq : (0 : ℚ) < (#Rf : ℚ) := by exact_mod_cast hr_pos
  have hpu_q : (#Af : ℚ) + (#Cf : ℚ) = (#Nu : ℚ) := by exact_mod_cast hpart_u
  have hpw_q : (#Bf : ℚ) + (#Cf : ℚ) = (#Nw : ℚ) := by exact_mod_cast hpart_w
  have htot_q : (#Af : ℚ) + (#Bf : ℚ) + (#Cf : ℚ) + (#Rf : ℚ) = (n : ℚ) := by
    exact_mod_cast (show #Af + #Bf + #Cf + #Rf = n by omega)
  have hcov_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Bf : ℚ) + (#Cf : ℚ)) := by exact_mod_cast hcov_f
  have hp_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Nu : ℚ) := by
    have : 2 * (#Nu : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nu < n by omega)
    linarith
  have hpw_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Nw : ℚ) := by
    have : 2 * (#Nw : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nw < n by omega)
    linarith
  have hqb_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Bf : ℚ) := by
    have : 2 * (#Bf : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Bf < n by omega)
    linarith
  have he_q : (G.edgeSet.ncard : ℚ) =
      (EAB : ℚ) + (EAR : ℚ) + (EBR : ℚ) + (ECR : ℚ) + (ERR : ℚ) := by
    exact_mod_cast he_decomp
  obtain ⟨hW1_q, hW2_q, hLP_q, h10e_q, hlin_q, hpoly_q⟩ :=
    caseA_four_part_alg hnq haq hbq hrq (Nat.cast_nonneg EAB) hpu_q hpw_q htot_q hcov_q
      hp_pos hpw_pos hqb_pos he_q h4cut
  have h2u_le : 2 * #Nu ≤ n := by omega
  have h2w_le : 2 * #Nw ≤ n := by omega
  have h2b_le : 2 * #Bf ≤ n := by omega
  have hdu_le : #Nu ≤ n := by omega
  refine ⟨hC_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_c, hNu_c, hAB_set, hAB_ind]
    have : ((#Bf * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Nu) * EAB : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2u_le]; linarith
    exact_mod_cast this
  · rw [hA_c, hNw_c, hAB_set, hAB_ind]
    have : ((#Af * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Nw) * EAB : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2w_le]; linarith
    exact_mod_cast this
  · rw [hNu_c, hB_c, hR_c]
    have : ((n ^ 2 * ((n - #Nu) * (n - 2 * #Bf) + #Rf * (n - 2 * #Nu)) : ℕ) : ℚ) <
        ((25 * (n - 2 * #Nu) * (n - 2 * #Bf) * G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hdu_le, Nat.cast_sub h2b_le, Nat.cast_sub h2u_le]; linarith
    exact_mod_cast this
  · exact_mod_cast h10e_q
  · rw [hR_c]; exact_mod_cast hlin_q
  · rw [hR_c]; exact_mod_cast hpoly_q

/- ## Section 4: 5-part `(A, B, C, R_A, R_B)` fractional cuts (eliminates `Q34`) -/

private lemma caseA_half_split_alg1 {n a c s eAS eCS eS eA_S : ℚ}
    (hs : 0 < s) (h2a : 2 * a < n) (hge : n ≤ 2 * (a + s)) (hAS : eA_S = eAS + eS)
    (h3cut : ∀ xA xC xS : ℚ, 0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      n / 2 ≤ a * xA + c * xC + s * xS →
      n ^ 2 < 50 * (xA * xS * eAS + xC * xS * eCS + xS * xS * eS)) :
    2 * s ^ 2 * n ^ 2 + 25 * (n - 2 * a) * (2 * (a + s) - n) * eS <
      50 * s * (n - 2 * a) * eA_S := by
  let t : ℚ := (n - 2 * a) / (2 * s)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hmass : n / 2 ≤ a * 1 + c * 0 + s * t := by
    dsimp only [t]; field_simp [hs.ne']; linarith
  have hcut := h3cut 1 0 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1 hmass
  simp only [one_mul, zero_mul, add_zero] at hcut
  have hrew : 50 * (t * eAS + t * t * eS) * (2 * s ^ 2) =
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by
    dsimp only [t]; field_simp [hs.ne']; try ring
  have hmul := mul_lt_mul_of_pos_right hcut (show 0 < 2 * s ^ 2 by positivity)
  have hlin : 2 * s ^ 2 * n ^ 2 <
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by linarith
  have hid : 50 * s * (n - 2 * a) * eA_S - 25 * (n - 2 * a) * (2 * (a + s) - n) * eS =
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by rw [hAS]; ring
  linarith

private lemma caseA_half_split_alg2 {n a c s eAS eCS eS eA_S eACS : ℚ}
    (hc : 0 < c) (hlt : 2 * (a + s) < n) (hge : n ≤ 2 * (a + s + c))
    (hAS : eA_S = eAS + eS) (hACS : eACS = eA_S + eCS)
    (h3cut : ∀ xA xC xS : ℚ, 0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      n / 2 ≤ a * xA + c * xC + s * xS →
      n ^ 2 < 50 * (xA * xS * eAS + xC * xS * eCS + xS * xS * eS)) :
    c * n ^ 2 <
      25 * (2 * (a + s + c) - n) * eA_S + 25 * (n - 2 * (a + s)) * eACS := by
  let t : ℚ := (n - 2 * (a + s)) / (2 * c)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hmass : n / 2 ≤ a * 1 + c * t + s * 1 := by
    dsimp only [t]; field_simp [hc.ne']; linarith
  have hcut := h3cut 1 t 1 (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) hmass
  simp only [one_mul, mul_one] at hcut
  have hrew : 50 * (eAS + t * eCS + eS) * c =
      25 * (2 * (a + s + c) - n) * eA_S + 25 * (n - 2 * (a + s)) * eACS := by
    rw [hACS, hAS]; dsimp only [t]; field_simp [hc.ne']; try ring
  have hmul := mul_lt_mul_of_pos_right hcut hc
  linarith

lemma caseA_half_split_cuts {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (S : Set V) (hSsub : S ⊆ (G.neighborSet u ∪ G.neighborSet w)ᶜ) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let C := G.neighborSet u ∩ G.neighborSet w
    (n ≤ 2 * (A.ncard + S.ncard) →
      2 * S.ncard ^ 2 * n ^ 2 +
        25 * (n - 2 * A.ncard) * (2 * (A.ncard + S.ncard) - n) * (G.induce S).edgeSet.ncard <
        50 * S.ncard * (n - 2 * A.ncard) * (G.induce (A ∪ S)).edgeSet.ncard) ∧
    (2 * (A.ncard + S.ncard) < n → n ≤ 2 * (A.ncard + S.ncard + C.ncard) →
      C.ncard * n ^ 2 <
        25 * (2 * (A.ncard + S.ncard + C.ncard) - n) * (G.induce (A ∪ S)).edgeSet.ncard +
        25 * (n - 2 * (A.ncard + S.ncard)) * (G.induce (A ∪ C ∪ S)).edgeSet.ncard) := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Cf : Finset V := Nu ∩ Nw
  let Sf : Finset V := S.toFinset
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hS_set : S = (Sf : Set V) := by ext z; simp [Sf]
  have hAS_set : (G.neighborSet u \ G.neighborSet w) ∪ S = ((Af ∪ Sf : Finset V) : Set V) := by
    rw [hA_set, hS_set]; norm_cast
  have hACS_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet u ∩ G.neighborSet w) ∪ S =
      ((Af ∪ Cf ∪ Sf : Finset V) : Set V) := by
    rw [hA_set, hC_set, hS_set]; norm_cast
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hS_c : S.ncard = #Sf := by rw [hS_set, Set.ncard_coe_finset]
  have hNu_c : (G.neighborSet u).ncard = #Nu := by
    have : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hdisj_AC : Disjoint Af Cf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdisj_AS : Disjoint Af Sf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hzS : z ∈ S := Set.mem_toFinset.mp h2
    have hzR := hSsub hzS
    have hzu : z ∈ G.neighborSet u := by
      have := (Finset.mem_sdiff.mp h1).1
      simpa [Nu, SimpleGraph.mem_neighborSet] using this
    exact hzR (Or.inl hzu)
  have hdisj_CS : Disjoint Cf Sf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hzS : z ∈ S := Set.mem_toFinset.mp h2
    have hzR := hSsub hzS
    have hzu : z ∈ G.neighborSet u := by
      have := (Finset.mem_inter.mp h1).1
      simpa [Nu, SimpleGraph.mem_neighborSet] using this
    exact hzR (Or.inl hzu)
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ u
  have hA_ind : ∀ x ∈ Af, ∀ y ∈ Af, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hC_ind : ∀ x ∈ Cf, ∀ y ∈ Cf, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAC_zero : crossEdges G Af Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAS_edges : (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard =
      crossEdges G Af Sf + (G.induce (Sf : Set V)).edgeSet.ncard := by
    rw [induce_union_edgeSet_ncard G hdisj_AS, induce_indep_edgeSet_ncard G hA_ind, zero_add]
  have hACS_edges : (G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard =
      (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard + crossEdges G Cf Sf := by
    have hdisj1 : Disjoint (Af ∪ Cf) Sf := Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_CS⟩
    rw [induce_union_edgeSet_ncard G hdisj1, induce_union_edgeSet_ncard G hdisj_AC,
      induce_indep_edgeSet_ncard G hA_ind, induce_indep_edgeSet_ncard G hC_ind,
      hAC_zero, crossEdges_union_left G hdisj_AC, hAS_edges]
    omega
  let f : V → Fin 4 := fun z =>
    if z ∈ Af then 0 else if z ∈ Cf then 1 else if z ∈ Sf then 2 else 3
  have hP0 : Finset.univ.filter (fun z => f z = 0) = Af := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af <;> [simp [h1]; simp [h1]]
    by_cases h2 : z ∈ Cf <;> [simp [h2]; simp [h2]]
    by_cases h3 : z ∈ Sf <;> simp [h3]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = Cf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af
    · have hnot : z ∉ Cf := Finset.disjoint_left.mp hdisj_AC h1
      simp [h1, hnot]
    · by_cases h2 : z ∈ Cf
      · simp [h1, h2]
      · by_cases h3 : z ∈ Sf <;> simp [h1, h2, h3]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = Sf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af
    · have hnot : z ∉ Sf := Finset.disjoint_left.mp hdisj_AS h1
      simp [h1, hnot]
    · by_cases h2 : z ∈ Cf
      · have hnot : z ∉ Sf := Finset.disjoint_left.mp hdisj_CS h2
        simp [h1, h2, hnot]
      · by_cases h3 : z ∈ Sf <;> simp [h1, h2, h3]
  have h3cut : ∀ xA xC xS : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      (n : ℚ) / 2 ≤ (#Af : ℚ) * xA + (#Cf : ℚ) * xC + (#Sf : ℚ) * xS →
      (n : ℚ) ^ 2 < 50 * (xA * xS * (crossEdges G Af Sf : ℚ) +
        xC * xS * (crossEdges G Cf Sf : ℚ) +
        xS * xS * ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ)) := by
    intro xA xC xS hA0 hA1 hC0 hC1 hS0 hS1 hmass
    let wv : Fin 4 → ℚ := fun i => match i with | 0 => xA | 1 => xC | 2 => xS | 3 => 0
    have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
      intro z
      generalize f z = k
      fin_cases k <;> dsimp [wv]
      · exact ⟨hA0, hA1⟩
      · exact ⟨hC0, hC1⟩
      · exact ⟨hS0, hS1⟩
      · exact ⟨le_refl 0, by norm_num⟩
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
      rw [sum_blocks f wv, Fin.sum_univ_four, hP0, hP1, hP2]
      dsimp [wv]; linarith
    by_contra hle; push Not at hle
    have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
        (n : ℚ) ^ 2 := by
      rw [quad_sum_blocks G f wv, Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, hP0, hP1, hP2,
        crossEdges_eq_zero G hA_ind, crossEdges_eq_zero G hC_ind, hAC_zero,
        crossEdges_symm G Cf Af, crossEdges_symm G Sf Af, crossEdges_symm G Sf Cf,
        crossEdges_self G Sf]
      dsimp only [wv]
      calc _ = 50 * (xA * xS * (crossEdges G Af Sf : ℚ) + xC * xS * (crossEdges G Cf Sf : ℚ) +
            xS * xS * ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ)) := by push_cast; ring
        _ ≤ (n : ℚ) ^ 2 := hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  constructor
  · intro hge
    rw [hA_c, hS_c] at hge ⊢
    rw [hAS_set, hS_set]
    have h2a_lt : 2 * #Af < n := by omega
    have hS_pos : 0 < #Sf := by omega
    have hSq : (0 : ℚ) < (#Sf : ℚ) := by exact_mod_cast hS_pos
    have h2a_q : 2 * (#Af : ℚ) < (n : ℚ) := by exact_mod_cast h2a_lt
    have hge_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Sf : ℚ)) := by exact_mod_cast hge
    have hAS_q : ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        (crossEdges G Af Sf : ℚ) + ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hAS_edges
    have hq_final := caseA_half_split_alg1 hSq h2a_q hge_q hAS_q h3cut
    have h2a_le : 2 * #Af ≤ n := by omega
    have : ((2 * (#Sf) ^ 2 * n ^ 2 +
        25 * (n - 2 * #Af) * (2 * (#Af + #Sf) - n) *
          (G.induce (Sf : Set V)).edgeSet.ncard : ℕ) : ℚ) <
        ((50 * #Sf * (n - 2 * #Af) *
          (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2a_le, Nat.cast_sub hge]
      exact hq_final
    exact_mod_cast this
  · intro hlt hge
    rw [hA_c, hS_c] at hlt hge ⊢
    rw [hC_c] at hge ⊢
    rw [hACS_set, hAS_set]
    have hC_pos : 0 < #Cf := by omega
    have hCq : (0 : ℚ) < (#Cf : ℚ) := by exact_mod_cast hC_pos
    have hlt_q : 2 * ((#Af : ℚ) + (#Sf : ℚ)) < (n : ℚ) := by exact_mod_cast hlt
    have hge_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Sf : ℚ) + (#Cf : ℚ)) := by exact_mod_cast hge
    have hAS_q : ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        (crossEdges G Af Sf : ℚ) + ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hAS_edges
    have hACS_q : ((G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) +
          (crossEdges G Cf Sf : ℚ) := by
      exact_mod_cast hACS_edges
    have hq_final := caseA_half_split_alg2 hCq hlt_q hge_q hAS_q hACS_q h3cut
    have hlt_le : 2 * (#Af + #Sf) ≤ n := by omega
    have : ((#Cf * n ^ 2 : ℕ) : ℚ) <
        ((25 * (2 * (#Af + #Sf + #Cf) - n) *
            (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard +
          25 * (n - 2 * (#Af + #Sf)) *
            (G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hge, Nat.cast_sub hlt_le]
      exact hq_final
    exact_mod_cast this

/- ## Section 5: Complete elimination of `C₄`-free, `C₅`-free, and induced `2K₂`-free graphs -/

lemma exists_C4_of_caseA {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (huw : u ≠ w) (hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  by_contra hnoC4; push Not at hnoC4
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_c : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNw_c : (G.neighborSet w).ncard = #Nw := ncard_neighborSet_eq_card_filter G w
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_set : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_set, hB_set]; norm_cast
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_set, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    have : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hdegA_le1 : ∀ z : V, z ≠ u → #(Af.filter (G.Adj z)) ≤ 1 := by
    intro z hzu
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have hx₁A := (Finset.mem_filter.mp hx₁).1
    have hzx₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂A := (Finset.mem_filter.mp hx₂).1
    have hzx₂ := (Finset.mem_filter.mp hx₂).2
    have hux₁ : G.Adj u x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁A).1).2
    have hux₂ : G.Adj u x₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂A).1).2
    exact hnoC4 u x₁ z x₂ hzu.symm hne hux₁ hzx₁.symm hzx₂ hux₂.symm
  have hdegB_le1 : ∀ z : V, z ≠ w → #(Bf.filter (G.Adj z)) ≤ 1 := by
    intro z hzw
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have hx₁B := (Finset.mem_filter.mp hx₁).1
    have hzx₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂B := (Finset.mem_filter.mp hx₂).1
    have hzx₂ := (Finset.mem_filter.mp hx₂).2
    have hwx₁ : G.Adj w x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁B).1).2
    have hwx₂ : G.Adj w x₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂B).1).2
    exact hnoC4 w x₁ z x₂ hzw.symm hne hwx₁ hzx₁.symm hzx₂ hwx₂.symm
  have hAB_ind : (G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard = crossEdges G Af Bf := by
    have hd : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hNu_ind := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ u
    have hNw_ind := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ w
    rw [induce_union_edgeSet_ncard G hd,
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1),
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)]
    omega
  have hEAB_le_B : crossEdges G Af Bf ≤ #Bf := by
    rw [crossEdges_symm]
    calc ∑ y ∈ Bf, #(Af.filter (G.Adj y))
        ≤ ∑ _y ∈ Bf, 1 := by
          apply Finset.sum_le_sum; intro y hy
          have hyu : y ≠ u := by
            intro heq; subst heq
            exact hnuw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm
          exact hdegA_le1 y hyu
      _ = #Bf := by simp
  have hEAB_le_A : crossEdges G Af Bf ≤ #Af := by
    calc ∑ x ∈ Af, #(Bf.filter (G.Adj x))
        ≤ ∑ _x ∈ Af, 1 := by
          apply Finset.sum_le_sum; intro x hx
          have hxw : x ≠ w := by
            intro heq; subst heq
            exact hnuw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          exact hdegB_le1 x hxw
      _ = #Af := by simp
  obtain ⟨_, hcutU, hcutW, _, _, _, _⟩ := caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
  rw [hB_c, hNu_c, hAB_set, hAB_ind] at hcutU
  rw [hA_c, hNw_c, hAB_set, hAB_ind] at hcutW
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdw_lt : 5 * #Nw < 2 * n := by rw [← hNw_c]; exact deg_lt_two_fifths_of_alpha G hTF hα w
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hpart_w : #Bf + #Cf = #Nw := by
    have := Finset.card_sdiff_add_card_inter Nw Nu
    rw [Finset.inter_comm] at this
    exact this
  have hpart_U : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have hd : Disjoint Nu Bf := Finset.disjoint_sdiff
    have hu : Nu ∪ Bf = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hcov_f : n ≤ 2 * (#Af + #Bf + #Cf) := by rw [hpart_U, ← hU_c]; exact hcov
  have hnu_bnd : n ^ 2 < 25 * (n - 2 * #Nu) := by
    have h1 : #Bf * n ^ 2 < #Bf * (25 * (n - 2 * #Nu)) :=
      calc #Bf * n ^ 2 < 25 * (n - 2 * #Nu) * crossEdges G Af Bf := hcutU
        _ ≤ 25 * (n - 2 * #Nu) * #Bf := Nat.mul_le_mul_left _ hEAB_le_B
        _ = #Bf * (25 * (n - 2 * #Nu)) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  have hnw_bnd : n ^ 2 < 25 * (n - 2 * #Nw) := by
    have h1 : #Af * n ^ 2 < #Af * (25 * (n - 2 * #Nw)) :=
      calc #Af * n ^ 2 < 25 * (n - 2 * #Nw) * crossEdges G Af Bf := hcutW
        _ ≤ 25 * (n - 2 * #Nw) * #Af := Nat.mul_le_mul_left _ hEAB_le_A
        _ = #Af * (25 * (n - 2 * #Nw)) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  have hn_eq12 : n = 12 := by
    have hsum_deg : n ≤ 2 * (#Nu + #Nw) := by omega
    have h2 : 2 * n ^ 2 < 25 * n := by omega
    have h13 : n < 13 := by
      by_contra hge; push Not at hge
      have : 2 * 13 * n ≤ 2 * n ^ 2 := by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega)
      omega
    omega
  have h144 : n ^ 2 = 144 := by rw [hn_eq12]; norm_num
  rw [h144, hn_eq12] at hnu_bnd hnw_bnd
  have hdu3 : #Nu = 3 := by omega
  have hdw3 : #Nw = 3 := by omega
  have hc0 : #Cf = 0 := by omega
  have ha3 : #Af = 3 := by omega
  have hb3 : #Bf = 3 := by omega
  have hr6 : #Rf = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h
    change #Rf + #(Nu ∪ Nw) = n at h
    omega
  have huR : u ∈ Rf := by
    simp only [Rf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Nu, Nw, not_or]
    exact ⟨G.loopless.irrefl u, fun h => hnuw h.symm⟩
  have hwR : w ∈ Rf := by
    simp only [Rf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Nu, Nw, not_or]
    exact ⟨hnuw, G.loopless.irrefl w⟩
  let R2 : Finset V := Rf \ {u, w}
  have hR2_card : #R2 = 4 := by
    have hsub : ({u, w} : Finset V) ⊆ Rf := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair huw, hr6] at h
    change #R2 + 2 = 6 at h
    omega
  have hnonadj : ∃ x ∈ R2, ∃ y ∈ R2, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall; push Not at hall
    obtain ⟨T, hTR2, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ #R2 by omega)
    apply hTF T
    refine ⟨?_, hTcard⟩
    intro x hx y hy hxy
    exact hall x (hTR2 hx) y (hTR2 hy) hxy
  obtain ⟨x, hxR2, y, hyR2, hxy_ne, hxy_nadj⟩ := hnonadj
  have hxR : x ∈ Rf := (Finset.mem_sdiff.mp hxR2).1
  have hyR : y ∈ Rf := (Finset.mem_sdiff.mp hyR2).1
  have hxu : x ≠ u := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hxR2).2 (by simp)
  have hxw : x ≠ w := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hxR2).2 (by simp)
  have hyu : y ≠ u := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hyR2).2 (by simp)
  have hyw : y ≠ w := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hyR2).2 (by simp)
  let T : Finset V := {w, x, y}
  have hT_card : #T = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy_ne]
    simp [hxw.symm, hyw.symm]
  have hdisj_AT : Disjoint Af T := by
    rw [Finset.disjoint_left]; intro z hzA hzT
    have hzNu : z ∈ Nu := (Finset.mem_sdiff.mp hzA).1
    have hzRf : z ∈ Rf := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl <;> assumption
    exact (Finset.mem_sdiff.mp hzRf).2 (Finset.mem_union_left _ hzNu)
  have hT_ind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b := by
    intro a ha b hb hab
    have hnotw : ∀ z ∈ Rf, ¬ G.Adj w z := fun z hz h =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab
    · exact G.loopless.irrefl w hab
    · exact hnotw x hxR hab
    · exact hnotw y hyR hab
    · exact hnotw x hxR hab.symm
    · exact G.loopless.irrefl x hab
    · exact hxy_nadj hab
    · exact hnotw y hyR hab.symm
    · exact hxy_nadj hab.symm
    · exact G.loopless.irrefl y hab
  have hA_ind : ∀ a ∈ Af, ∀ b ∈ Af, ¬ G.Adj a b := fun a ha b hb =>
    _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ u a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
  have hS_edges : (G.induce ((Af ∪ T : Finset V) : Set V)).edgeSet.ncard ≤ 2 := by
    rw [induce_union_edgeSet_ncard G hdisj_AT, induce_indep_edgeSet_ncard G hA_ind,
      induce_indep_edgeSet_ncard G hT_ind, zero_add, add_zero, crossEdges_symm]
    unfold crossEdges
    rw [Finset.sum_insert (by simp [hxw.symm, hyw.symm]), Finset.sum_pair hxy_ne]
    have hwA : #(Af.filter (G.Adj w)) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz h
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hxA : #(Af.filter (G.Adj x)) ≤ 1 := hdegA_le1 x hxu
    have hyA : #(Af.filter (G.Adj y)) ≤ 1 := hdegA_le1 y hyu
    omega
  have hS_card : ((Af ∪ T : Finset V) : Set V).ncard = 6 := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_AT, ha3, hT_card]
  have hgt := hH ((Af ∪ T : Finset V) : Set V) (by rw [hS_card]; omega)
  change 50 * (G.induce ((Af ∪ T : Finset V) : Set V)).edgeSet.ncard > n ^ 2 at hgt
  rw [h144] at hgt
  omega

lemma exists_C5_of_caseA {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
  classical
  by_contra hnoC5; push Not at hnoC5
  set n := Fintype.card V
  have hmax : ∃ v0 : V, n ≤ 4 * (G.neighborSet v0).ncard := by
    have hunion : (G.neighborSet u ∪ G.neighborSet w).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet w).ncard := Set.ncard_union_le _ _
    by_cases h : n ≤ 4 * (G.neighborSet u).ncard
    · exact ⟨u, h⟩
    · exact ⟨w, by omega⟩
  obtain ⟨v0, hv0_deg⟩ := hmax
  let I1 : Finset V := Finset.univ.filter (G.Adj v0)
  let I2 : Finset V := Finset.univ.filter (fun x => x ∉ I1 ∧ (x = v0 ∨ ∃ y ∈ I1, G.Adj x y))
  let W3 : Finset V := Finset.univ \ (I1 ∪ I2)
  have hd_eq : (G.neighborSet v0).ncard = #I1 := ncard_neighborSet_eq_card_filter G v0
  have h4d : n ≤ 4 * #I1 := by rwa [← hd_eq]
  have h5d : 5 * #I1 < 2 * n := by rw [← hd_eq]; exact deg_lt_two_fifths_of_alpha G hTF hα v0
  have hI1_ind : ∀ x ∈ I1, ∀ y ∈ I1, ¬ G.Adj x y := _root_.OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.filter_adj_indep hTF Finset.univ v0
  have hI2_ind : ∀ x ∈ I2, ∀ y ∈ I2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hx_not1 : x ∉ I1 := (Finset.mem_filter.mp hx).2.1
    have hy_not1 : y ∉ I1 := (Finset.mem_filter.mp hy).2.1
    rcases (Finset.mem_filter.mp hx).2.2 with rfl | ⟨x', hx', hxx'⟩
    · exact hy_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
    · rcases (Finset.mem_filter.mp hy).2.2 with rfl | ⟨y', hy', hyy'⟩
      · exact hx_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
      · by_cases heq : x' = y'
        · subst heq; exact not_adj_of_cliqueFree_three hTF hxy hyy' hxx'
        · have hvx' : G.Adj v0 x' := (Finset.mem_filter.mp hx').2
          have hvy' : G.Adj v0 y' := (Finset.mem_filter.mp hy').2
          have hx_ne_v0 : x ≠ v0 := by
            intro h; subst h; exact hy_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
          have hy_ne_v0 : y ≠ v0 := by
            intro h; subst h; exact hx_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
          have hx'_ne_v0 : x' ≠ v0 := G.ne_of_adj hvx'.symm
          have hy'_ne_v0 : y' ≠ v0 := G.ne_of_adj hvy'.symm
          have hx_ne_x' : x ≠ x' := G.ne_of_adj hxx'
          have hy_ne_y' : y ≠ y' := G.ne_of_adj hyy'
          have hx_ne_y' : x ≠ y' := fun h => hx_not1 (h ▸ hy')
          have hy_ne_x' : y ≠ x' := fun h => hy_not1 (h ▸ hx')
          have hx_ne_y : x ≠ y := G.ne_of_adj hxy
          have hx'_ne_y' : x' ≠ y' := heq
          let c5 : Fin 5 → V := ![v0, x', x, y, y']
          have hinj : Function.Injective c5 := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp [c5] at hij ⊢
            all_goals first
              | exact absurd hij hx'_ne_v0.symm | exact absurd hij hx'_ne_v0
              | exact absurd hij hx_ne_v0.symm | exact absurd hij hx_ne_v0
              | exact absurd hij hy_ne_v0.symm | exact absurd hij hy_ne_v0
              | exact absurd hij hy'_ne_v0.symm | exact absurd hij hy'_ne_v0
              | exact absurd hij hx_ne_x'.symm | exact absurd hij hx_ne_x'
              | exact absurd hij hy_ne_x'.symm | exact absurd hij hy_ne_x'
              | exact absurd hij hx'_ne_y' | exact absurd hij hx'_ne_y'.symm
              | exact absurd hij hx_ne_y | exact absurd hij hx_ne_y.symm
              | exact absurd hij hx_ne_y' | exact absurd hij hx_ne_y'.symm
              | exact absurd hij hy_ne_y' | exact absurd hij hy_ne_y'.symm
          obtain ⟨i, hi⟩ := hnoC5 c5 hinj
          fin_cases i <;> simp [c5] at hi
          · exact hi hvx'
          · exact hi hxx'.symm
          · exact hi hxy
          · exact hi hyy'
          · exact hi hvy'.symm
  have hI2_isIndep : G.IsIndepSet (I2 : Set V) := by
    intro x hx y hy _ hxy
    exact hI2_ind x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  have h5I2 : 5 * #I2 < 2 * n := by
    have := hα (I2 : Set V) hI2_isIndep
    rwa [Set.ncard_coe_finset] at this
  have hI1W3 : crossEdges G I1 W3 = 0 := by
    apply crossEdges_eq_zero; intro y hy z hz hyz
    have hz_not : z ∉ I1 ∪ I2 := (Finset.mem_sdiff.mp hz).2
    have hz1 : z ∉ I1 := fun h => hz_not (Finset.mem_union_left _ h)
    have hz2 : z ∈ I2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, Or.inr ⟨y, hy, hyz.symm⟩⟩
    exact hz_not (Finset.mem_union_right _ hz2)
  have hdisj12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2.1 hz1
  have hcard_W3 : #I1 + #I2 + #W3 = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I1 ∪ I2))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj12] at h1
    change #W3 + (#I1 + #I2) = n at h1
    omega
  have hW3_pos : 0 < #W3 := by omega
  have hW3q : (0 : ℚ) < (#W3 : ℚ) := by exact_mod_cast hW3_pos
  let f : V → Fin 3 := fun z => if z ∈ I1 then 0 else if z ∈ I2 then 1 else 2
  have hP0 : Finset.univ.filter (fun z => f z = 0) = I1 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ I1 <;> [simp [h1]; simp [h1]]
    by_cases h2 : z ∈ I2 <;> simp [h2]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = I2 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ I1
    · simp [h1, Finset.disjoint_left.mp hdisj12 h1]
    · by_cases h2 : z ∈ I2 <;> simp [h1, h2]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = W3 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, W3, Finset.mem_sdiff,
      Finset.mem_union]
    by_cases h1 : z ∈ I1 <;> by_cases h2 : z ∈ I2 <;> simp [h1, h2]
  let t : ℚ := ((n : ℚ) - 2 * (#I1 : ℚ)) / (2 * (#W3 : ℚ))
  let wv : Fin 3 → ℚ := fun i => match i with | 0 => 1 | 1 => 0 | 2 => t
  have ht0 : 0 ≤ t := by
    dsimp [t]; apply div_nonneg _ (by positivity)
    have : 2 * (#I1 : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #I1 < n by omega)
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]
    have : (n : ℚ) ≤ 2 * (#I1 : ℚ) + 2 * (#W3 : ℚ) := by
      exact_mod_cast (show n ≤ 2 * #I1 + 2 * #W3 by omega)
    linarith
  have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
    intro z
    generalize f z = k
    fin_cases k <;> dsimp [wv]
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨ht0, ht1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
    rw [sum_blocks f wv, Fin.sum_univ_three, hP0, hP1, hP2]
    dsimp only [wv, t]; field_simp [hW3q.ne']; linarith
  have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
      (n : ℚ) ^ 2 := by
    rw [quad_sum_blocks G f wv, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hP0, hP1, hP2, crossEdges_eq_zero G hI1_ind,
      hI1W3, crossEdges_symm G W3 I1, crossEdges_self G W3]
    dsimp only [wv]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hmantel : 4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ) ≤ (#W3 : ℚ) ^ 2 := by
      exact_mod_cast mantel_edge_bound G hTF W3
    have h4d_q : (n : ℚ) ≤ 4 * (#I1 : ℚ) := by exact_mod_cast h4d
    have h2d_le : 2 * (#I1 : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (show 2 * #I1 ≤ n by omega)
    have hnd_le : 2 * ((n : ℚ) - 2 * (#I1 : ℚ)) ≤ (n : ℚ) := by linarith
    have hrew : 25 * (((2 * (G.induce (W3 : Set V)).edgeSet.ncard : ℕ) : ℚ) * (t * t)) =
        25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ)) /
          (8 * (#W3 : ℚ) ^ 2) := by
      dsimp only [t]; push_cast; field_simp [hW3q.ne']; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have h1 : 25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ)) ≤
        25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (#W3 : ℚ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left hmantel (by positivity)
    have h2 : 4 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 ≤ (n : ℚ) ^ 2 := by nlinarith
    have h3 : 25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 ≤ 8 * (n : ℚ) ^ 2 := by
      linarith [h2, sq_nonneg (n : ℚ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (#W3 : ℚ))
    linarith
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

private lemma fin5_indep_cases (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) :
    S = ∅ ∨ (∃ i : Fin 5, S = {i}) ∨ (∃ i : Fin 5, S = {i - 1, i + 1}) := by
  decide +revert

private lemma fin5_adj_of_disj_pairs (i j : Fin 5)
    (h : Disjoint ({i - 1, i + 1} : Finset (Fin 5)) {j - 1, j + 1}) :
    i + 1 = j ∨ j + 1 = i := by
  revert i j; decide

private lemma fin5_miss_edge (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) :
    ∃ i : Fin 5, i ∉ S ∧ i + 1 ∉ S := by
  decide +revert

private lemma fin5_hit_three_edges (i : Fin 5) (S : Finset (Fin 5))
    (hind : ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b)
    (h1 : i + 1 ∈ S ∨ i + 2 ∈ S)
    (h2 : i + 2 ∈ S ∨ i + 3 ∈ S)
    (h3 : i + 3 ∈ S ∨ i + 4 ∈ S) :
    S = {i + 1, i + 3} ∨ S = {i + 2, i + 4} := by
  revert i; decide +revert

private lemma fin5_not_adj_cases (i j : Fin 5) (h1 : j ≠ i - 1) (h2 : j ≠ i + 1) :
    j = i ∨ j = i + 2 ∨ j = i + 3 := by
  revert i j h1 h2; decide

private lemma fin5_pair_eq_inj (i j : Fin 5)
    (h : ({i - 1, i + 1} : Finset (Fin 5)) = {j - 1, j + 1}) : j = i := by
  revert i j h; decide

private lemma fin5_single_ne_pair (i j : Fin 5) :
    ({i} : Finset (Fin 5)) ≠ {j - 1, j + 1} := by
  revert i j; decide

private lemma fin5_pair_shift1 (i : Fin 5) :
    ({i + 1, i + 3} : Finset (Fin 5)) = {(i + 2) - 1, (i + 2) + 1} := by
  revert i; decide

private lemma fin5_pair_shift2 (i : Fin 5) :
    ({i + 2, i + 4} : Finset (Fin 5)) = {(i - 2) - 1, (i - 2) + 1} := by
  revert i; decide

private lemma fin5_excl_facts (i : Fin 5) :
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧
    i + 3 + 2 = i ∧ i + 4 + 2 = i + 1 ∧
    i + 1 ≠ i ∧ i + 1 + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 + 1 ≠ i ∧ i + 3 ≠ i ∧ i + 3 + 1 ≠ i ∧
    i + 4 ∉ ({i + 1, i + 3} : Finset (Fin 5)) ∧
    i + 1 ∉ ({i + 2, i + 4} : Finset (Fin 5)) ∧
    ({i + 1, i + 3} : Finset (Fin 5)) ≠ {i + 2, i + 4} ∧
    ({(i + 4) - 1, (i + 4) + 1} : Finset (Fin 5)) ≠ {i + 1, i + 3} ∧
    ({(i + 1) - 1, (i + 1) + 1} : Finset (Fin 5)) ≠ {i + 2, i + 4} ∧
    i + 1 ≠ i + 4 ∧
    (i - 1) + 1 = i ∧ (i + 1) + 1 = i + 2 ∧ (i - 2) + 1 = i - 1 := by
  revert i; decide

lemma exists_induced_2K2_of_C5 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hnoC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u)
    (c5 : Fin 5 → V) (hinj : Function.Injective c5)
    (hc5 : ∀ i : Fin 5, G.Adj (c5 i) (c5 (i + 1))) :
    ∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d := by
  classical
  by_contra hno2K2; push Not at hno2K2
  have hcross : ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      G.Adj a b → G.Adj c d → G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
    intro a b c d h1 h2 h3 h4 hab hcd
    by_contra h; push Not at h
    exact h.2.2.2 (hno2K2 a b c d h1 h2 h3 h4 hab hcd h.1 h.2.1 h.2.2.1)
  have hc5_nonadj : ∀ i : Fin 5, ¬ G.Adj (c5 i) (c5 (i + 2)) := by
    intro i h
    have h1 := hc5 i
    have h2 := hc5 (i + 1)
    rw [(fin5_excl_facts i).1] at h2
    exact not_adj_of_cliqueFree_three hTF h1 h2 h
  let S : V → Finset (Fin 5) := fun x => Finset.univ.filter (fun i => G.Adj x (c5 i))
  have hS_ind : ∀ x : V, ∀ i ∈ S x, ∀ j ∈ S x, i + 1 ≠ j := by
    intro x i hi j hj hij
    subst hij
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hi).2 (hc5 i)
      (Finset.mem_filter.mp hj).2
  have hS_c5 : ∀ i : Fin 5, S (c5 i) = {i - 1, i + 1} := by
    intro i
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hadj
      by_contra hne; push Not at hne
      rcases fin5_not_adj_cases i j hne.1 hne.2 with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hc5_nonadj i hadj
      · have := hc5_nonadj (i + 3); rw [(fin5_excl_facts i).2.2.2.1] at this
        exact this hadj.symm
    · rintro (rfl | rfl)
      · have := hc5 (i - 1); rw [(fin5_excl_facts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
        exact this.symm
      · exact hc5 i
  have hS_empty_iso : ∀ x y : V, S x = ∅ → ¬ G.Adj x y := by
    intro x y hx hxy
    obtain ⟨i, hi1, hi2⟩ := fin5_miss_edge (S y) (hS_ind y)
    have hnx1 : ¬ G.Adj x (c5 i) := fun h => by
      have : i ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩; rw [hx] at this; simp at this
    have hnx2 : ¬ G.Adj x (c5 (i + 1)) := fun h => by
      have : i + 1 ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩; rw [hx] at this; simp at this
    have hny1 : ¬ G.Adj y (c5 i) := fun h => hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hny2 : ¬ G.Adj y (c5 (i + 1)) := fun h => hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : x ≠ c5 i := fun h => hnx2 (h ▸ hc5 i)
    have h2 : x ≠ c5 (i + 1) := fun h => hnx1 (h ▸ (hc5 i).symm)
    have h3 : y ≠ c5 i := fun h => hny2 (h ▸ hc5 i)
    have h4 : y ≠ c5 (i + 1) := fun h => hny1 (h ▸ (hc5 i).symm)
    rcases hcross x y (c5 i) (c5 (i + 1)) h1 h2 h3 h4 hxy (hc5 i) with h | h | h | h
    · exact hnx1 h
    · exact hnx2 h
    · exact hny1 h
    · exact hny2 h
  have hS_single_nbr : ∀ (x y : V) (i : Fin 5), S x = {i} → G.Adj x y → y ≠ c5 i →
      S y = {i + 1, i + 3} ∨ S y = {i + 2, i + 4} := by
    intro x y i hx hxy _
    have hf := fin5_excl_facts i
    have hhit : ∀ k : Fin 5, k ≠ i → k + 1 ≠ i → k ∈ S y ∨ k + 1 ∈ S y := by
      intro k hk1 hk2
      have hnx1 : ¬ G.Adj x (c5 k) := fun h => by
        have : k ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hx, Finset.mem_singleton] at this; exact hk1 this
      have hnx2 : ¬ G.Adj x (c5 (k + 1)) := fun h => by
        have : k + 1 ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hx, Finset.mem_singleton] at this; exact hk2 this
      have h1 : x ≠ c5 k := fun h => hnx2 (h ▸ hc5 k)
      have h2 : x ≠ c5 (k + 1) := fun h => hnx1 (h ▸ (hc5 k).symm)
      by_cases hy1 : y = c5 k
      · right; subst hy1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc5 k⟩
      · by_cases hy2 : y = c5 (k + 1)
        · left; subst hy2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc5 k).symm⟩
        · rcases hcross x y (c5 k) (c5 (k + 1)) h1 h2 hy1 hy2 hxy (hc5 k) with h | h | h | h
          · exact absurd h hnx1
          · exact absurd h hnx2
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := hhit (i + 1) hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1
    have h2 := hhit (i + 2) hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
    have h3 := hhit (i + 3) hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    rw [hf.1] at h1; rw [hf.2.1] at h2; rw [hf.2.2.1] at h3
    exact fin5_hit_three_edges i (S y) (hS_ind y) h1 h2 h3
  have hS_single_excl : ∀ (x y1 y2 : V) (i : Fin 5), S x = {i} →
      G.Adj x y1 → S y1 = {i + 1, i + 3} →
      G.Adj x y2 → S y2 = {i + 2, i + 4} → False := by
    intro x y1 y2 i _ hxy1 hy1 hxy2 hy2
    have hf := fin5_excl_facts i
    have hy1_adj : G.Adj y1 (c5 (i + 1)) := by
      have : i + 1 ∈ S y1 := by rw [hy1]; simp
      exact (Finset.mem_filter.mp this).2
    have hy2_adj : G.Adj y2 (c5 (i + 4)) := by
      have : i + 4 ∈ S y2 := by rw [hy2]; simp
      exact (Finset.mem_filter.mp this).2
    have hy1y2_nadj : ¬ G.Adj y1 y2 := fun h => not_adj_of_cliqueFree_three hTF hxy1 h hxy2
    have hy1_n4 : ¬ G.Adj y1 (c5 (i + 4)) := fun h => by
      have : i + 4 ∈ S y1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hy1] at this; exact hf.2.2.2.2.2.2.2.2.2.2.2.1 this
    have hy2_n1 : ¬ G.Adj y2 (c5 (i + 1)) := fun h => by
      have : i + 1 ∈ S y2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hy2] at this; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.1 this
    have hc14_nadj : ¬ G.Adj (c5 (i + 1)) (c5 (i + 4)) := by
      have := hc5_nonadj (i + 4); rw [hf.2.2.2.2.1] at this; exact fun h => this h.symm
    have hne1 : y1 ≠ y2 := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hy1.symm.trans hy2)
    have hne2 : y1 ≠ c5 (i + 4) := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((hS_c5 (i + 4)).symm.trans hy1)
    have hne3 : c5 (i + 1) ≠ y2 := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((hS_c5 (i + 1)).symm.trans hy2)
    have hne4 : c5 (i + 1) ≠ c5 (i + 4) := fun h =>
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hinj h)
    rcases hcross y1 (c5 (i + 1)) y2 (c5 (i + 4)) hne1 hne2 hne3 hne4 hy1_adj hy2_adj with
      h | h | h | h
    · exact hy1y2_nadj h
    · exact hy1_n4 h
    · exact hy2_n1 h.symm
    · exact hc14_nadj h
  let φ : V → Fin 5 := fun x =>
    if h2 : ∃ i : Fin 5, S x = {i - 1, i + 1} then h2.choose
    else if h1 : ∃ i : Fin 5, S x = {i} then
      let i := h1.choose
      if ∃ y : V, G.Adj x y ∧ S y = {i + 1, i + 3} then i + 1 else i - 1
    else 0
  have hφ_pair : ∀ (x : V) (i : Fin 5), S x = {i - 1, i + 1} → φ x = i := by
    intro x i hxi
    have hex : ∃ j : Fin 5, S x = {j - 1, j + 1} := ⟨i, hxi⟩
    dsimp [φ]; rw [dif_pos hex]
    exact fin5_pair_eq_inj i hex.choose (hxi.symm.trans hex.choose_spec)
  have hφ_single_not_pair : ∀ (x : V) (i : Fin 5), S x = {i} → ¬ ∃ j : Fin 5, S x = {j - 1, j + 1} := by
    intro x i hxi ⟨j, hxj⟩; exact fin5_single_ne_pair i j (hxi.symm.trans hxj)
  have hφ_single : ∀ (x : V) (i : Fin 5), S x = {i} →
      φ x = if ∃ y : V, G.Adj x y ∧ S y = {i + 1, i + 3} then i + 1 else i - 1 := by
    intro x i hxi
    have hnp := hφ_single_not_pair x i hxi
    have hex : ∃ j : Fin 5, S x = {j} := ⟨i, hxi⟩
    dsimp [φ]; rw [dif_neg hnp, dif_pos hex]
    have hch : hex.choose = i := Finset.singleton_injective (hex.choose_spec.symm.trans hxi)
    simp only [hch]
  apply hnoC5
  refine ⟨φ, fun x y hxy => ?_⟩
  rcases fin5_indep_cases (S x) (hS_ind x) with hx0 | ⟨i, hxi⟩ | ⟨i, hxi⟩
  · exact absurd hxy (hS_empty_iso x y hx0)
  · rw [hφ_single x i hxi]
    have hf := fin5_excl_facts i
    by_cases hy_eq : y = c5 i
    · subst hy_eq
      rw [hφ_pair (c5 i) i (hS_c5 i)]
      split_ifs
      · right; rfl
      · left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rcases hS_single_nbr x y i hxi hxy hy_eq with hy1 | hy2
      · have hex1 : ∃ z : V, G.Adj x z ∧ S z = {i + 1, i + 3} := ⟨y, hxy, hy1⟩
        rw [if_pos hex1]
        rw [hφ_pair y (i + 2) (hy1.trans (fin5_pair_shift1 i))]
        left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · have hnex1 : ¬ ∃ z : V, G.Adj x z ∧ S z = {i + 1, i + 3} := by
          rintro ⟨z, hxz, hz⟩; exact hS_single_excl x z y i hxi hxz hz hxy hy2
        rw [if_neg hnex1]
        rw [hφ_pair y (i - 2) (hy2.trans (fin5_pair_shift2 i))]
        right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rcases fin5_indep_cases (S y) (hS_ind y) with hy0 | ⟨j, hyj⟩ | ⟨j, hyj⟩
    · exact absurd hxy.symm (hS_empty_iso y x hy0)
    · rw [hφ_single y j hyj]
      have hf := fin5_excl_facts j
      by_cases hx_eq : x = c5 j
      · subst hx_eq
        rw [hφ_pair (c5 j) j (hS_c5 j)]
        split_ifs
        · left; rfl
        · right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rcases hS_single_nbr y x j hyj hxy.symm hx_eq with hx1 | hx2
        · have hex1 : ∃ z : V, G.Adj y z ∧ S z = {j + 1, j + 3} := ⟨x, hxy.symm, hx1⟩
          rw [if_pos hex1]
          rw [hφ_pair x (j + 2) (hx1.trans (fin5_pair_shift1 j))]
          right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · have hnex1 : ¬ ∃ z : V, G.Adj y z ∧ S z = {j + 1, j + 3} := by
            rintro ⟨z, hyz, hz⟩; exact hS_single_excl y z x j hyj hyz hz hxy.symm hx2
          rw [if_neg hnex1]
          rw [hφ_pair x (j - 2) (hx2.trans (fin5_pair_shift2 j))]
          left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · rw [hφ_pair x i hxi, hφ_pair y j hyj]
      apply fin5_adj_of_disj_pairs i j
      rw [← hxi, ← hyj, Finset.disjoint_left]
      intro k hkx hky
      exact not_adj_of_cliqueFree_three hTF hxy (Finset.mem_filter.mp hky).2
        (Finset.mem_filter.mp hkx).2

/- ## Section 6: Residual colorability bridges & low-density tightenings -/

lemma caseA_R_edgeless_colorable3 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3) (u w : V)
    (hR0 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard = 0) :
    G.Colorable 3 := by
  classical
  have hR_ind : ∀ x y : V, x ∈ (G.neighborSet u ∪ G.neighborSet w)ᶜ →
      y ∈ (G.neighborSet u ∪ G.neighborSet w)ᶜ → ¬ G.Adj x y := by
    intro x y hx hy hxy
    let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    have hne : (G.induce R).edgeSet.Nonempty := by
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
      simpa using hxy
    have hpos : 0 < (G.induce R).edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    dsimp only [R] at hpos
    omega
  let c : V → Fin 3 := fun z =>
    if G.Adj u z then 0 else if G.Adj w z then 1 else 2
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  dsimp [c]
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hux h huy)
    · by_cases hwy : G.Adj w y <;> simp [hux, huy, hwy]
  · by_cases hwx : G.Adj w x
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hwx h hwy)
        · simp [hux, hwx, huy, hwy]
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · simp [hux, hwx, huy, hwy]
        · exact absurd hxy (hR_ind x y (by simp [SimpleGraph.mem_neighborSet, hux, hwx])
            (by simp [SimpleGraph.mem_neighborSet, huy, hwy]))

lemma caseA_R_bipartite_colorable4 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3) (u w : V)
    (hRbip : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2) :
    G.Colorable 4 := by
  classical
  obtain ⟨cR⟩ := hRbip
  let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
  let c : V → Fin 4 := fun z =>
    if G.Adj u z then 0
    else if G.Adj w z then 1
    else if hz : z ∈ R then if cR ⟨z, hz⟩ = 0 then 2 else 3
    else 2
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  dsimp [c]
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hux h huy)
    · by_cases hwy : G.Adj w y
      · simp [hux, huy, hwy]
      · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
        simp only [hux, ↓reduceIte, huy, hwy, hyR]
        split_ifs <;> decide
  · by_cases hwx : G.Adj w x
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hwx h hwy)
        · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
          simp only [hux, ↓reduceIte, hwx, huy, hwy, hyR]
          split_ifs <;> decide
    · have hxR : x ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hux, hwx]
      by_cases huy : G.Adj u y
      · simp only [hux, ↓reduceIte, hwx, hxR, huy]
        split_ifs <;> decide
      · by_cases hwy : G.Adj w y
        · simp only [hux, ↓reduceIte, hwx, hxR, huy, hwy]
          split_ifs <;> decide
        · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
          simp only [hux, ↓reduceIte, hwx, hxR, huy, hwy, hyR]
          have hne : cR ⟨x, hxR⟩ ≠ cR ⟨y, hyR⟩ := cR.valid hxy
          have hfin2 : ∀ a b : Fin 2, a ≠ b →
              (if a = 0 then (2 : Fin 4) else 3) ≠ (if b = 0 then 2 else 3) := by decide
          exact hfin2 (cR ⟨x, hxR⟩) (cR ⟨y, hyR⟩) hne

private lemma low_density_indep_347 {n e i : ℕ}
    (hn : 0 < n) (h9e : 9 * e ≤ n ^ 2) (h5i : 5 * i < 2 * n)
    (hcoup : 2 * n * (n - i) ^ 2 < 25 * (n - 2 * i) * e) :
    1000 * i < 347 * n := by
  have hi_le : i ≤ n := by omega
  have h2i_le : 2 * i ≤ n := by omega
  have h1 : 18 * n * (n - i) ^ 2 < 25 * (n - 2 * i) * n ^ 2 := by nlinarith
  have h1z : 18 * (n : ℤ) * ((n : ℤ) - (i : ℤ)) ^ 2 <
      25 * ((n : ℤ) - 2 * (i : ℤ)) * (n : ℤ) ^ 2 := by
    have : ((18 * n * (n - i) ^ 2 : ℕ) : ℤ) < ((25 * (n - 2 * i) * n ^ 2 : ℕ) : ℤ) :=
      Nat.cast_lt.mpr h1
    push_cast [Nat.cast_sub hi_le, Nat.cast_sub h2i_le] at this
    exact this
  have hnq : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hquad : 18 * (i : ℤ) ^ 2 + 14 * (n : ℤ) * (i : ℤ) < 7 * (n : ℤ) ^ 2 := by nlinarith
  by_contra hge; push Not at hge
  have hiz : 347 * (n : ℤ) ≤ 1000 * (i : ℤ) := by exact_mod_cast hge
  nlinarith

private lemma low_density_union_612 {n e u r : ℕ}
    (hn : 0 < n) (h9e : 9 * e ≤ n ^ 2) (hur : u + r = n) (hr_pos : 0 < r)
    (hlin : 4 * n ^ 2 * r + n ^ 3 < 100 * e * r)
    (hquad : 8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2) :
    1000 * u < 612 * n := by
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hrz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
  have hlin_z : (0 : ℤ) < 100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3) := by
    have : ((4 * n ^ 2 * r + n ^ 3 : ℕ) : ℤ) < ((100 * e * r : ℕ) : ℤ) := Nat.cast_lt.mpr hlin
    push_cast at this; linarith
  have hsq_z : 8 * (n : ℤ) ^ 5 * (r : ℤ) <
      (100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3)) ^ 2 := by
    have : ((8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) : ℕ) : ℤ) <
        (((100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr hquad
    push_cast at this; linarith
  have h9e_z : 9 * (e : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast h9e
  have hdiff_le : 9 * (100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3)) ≤
      (64 * (r : ℤ) - 9 * (n : ℤ)) * (n : ℤ) ^ 2 := by nlinarith
  have hpos_rhs : (0 : ℤ) < 64 * (r : ℤ) - 9 * (n : ℤ) := by nlinarith
  have hsq2 : 81 * (8 * (n : ℤ) ^ 5 * (r : ℤ)) <
      ((64 * (r : ℤ) - 9 * (n : ℤ)) * (n : ℤ) ^ 2) ^ 2 := by nlinarith
  have hpoly : 0 < 4096 * (r : ℤ) ^ 2 - 1800 * (n : ℤ) * (r : ℤ) + 81 * (n : ℤ) ^ 2 := by
    have hn4 : (0 : ℤ) < (n : ℤ) ^ 4 := by positivity
    nlinarith
  by_contra hge; push Not at hge
  have hle_r : 1000 * (r : ℤ) ≤ 388 * (n : ℤ) := by
    have : (u : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hur
    have : 612 * (n : ℤ) ≤ 1000 * (u : ℤ) := by exact_mod_cast hge
    linarith
  have hneg : 4096 * (r : ℤ) ^ 2 - 1800 * (n : ℤ) * (r : ℤ) + 81 * (n : ℤ) ^ 2 ≤ 0 := by
    have hprod1 : (64 * (r : ℤ) - 9 * (n : ℤ)) * (1000 * (r : ℤ) - 388 * (n : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos_rhs.le (by linarith)
    nlinarith
  linarith

end Helpers


/- ## Section 6b: Exact 3-colorable and 4-colorable density floors -/

section ChromaticFloors

private lemma pair_floor_of_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hB_pos : 0 < #B) (h2A : 2 * #A < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#A + #B)) :
    (#B : ℚ) * (Fintype.card V : ℚ) ^ 2 <
      25 * ((Fintype.card V : ℚ) - 2 * (#A : ℚ)) * (crossEdges G A B : ℚ) := by
  set n := Fintype.card V
  let t : ℚ := ((n : ℚ) / 2 - (#A : ℚ)) / (#B : ℚ)
  have hB_qpos : (0 : ℚ) < (#B : ℚ) := by exact_mod_cast hB_pos
  have ht0 : 0 ≤ t := by
    have : 2 * (#A : ℚ) ≤ (n : ℚ) := by exact_mod_cast h2A.le
    dsimp [t]; exact div_nonneg (by linarith) hB_qpos.le
  have ht1 : t ≤ 1 := by
    have : (n : ℚ) ≤ 2 * ((#A : ℚ) + (#B : ℚ)) := by exact_mod_cast hcov
    dsimp [t]; rw [div_le_one hB_qpos]; linarith
  let f : V → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hP0 : Finset.univ.filter (fun v => f v = 0) = A := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs <;> simp_all
  have hP1 : Finset.univ.filter (fun v => f v = 1) = B := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hvA
      simp [hvA, hvB]
    · by_cases hvB : v ∈ B <;> simp [hvA, hvB]
  let w : Fin 3 → ℚ := fun j => match j with | 0 => 1 | 1 => t | 2 => 0
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = j; fin_cases j <;> dsimp [w]
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨ht0, ht1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_three, hP0, hP1]
    dsimp only [w]
    have hBt : (#B : ℚ) * t = (n : ℚ) / 2 - (#A : ℚ) := by
      dsimp [t]; field_simp [hB_qpos.ne']
    linarith
  have hquad_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad_eq : (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
      2 * (crossEdges G A B : ℚ) * t := by
    rw [quad_sum_blocks G f w, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hP0, hP1]
    dsimp only [w]
    rw [crossEdges_eq_zero G hA, crossEdges_eq_zero G hB, crossEdges_symm G B A]
    push_cast; try ring
  rw [hquad_eq] at hquad_gt
  have hmul := mul_lt_mul_of_pos_right hquad_gt hB_qpos
  have hrew : 25 * (2 * (crossEdges G A B : ℚ) * t) * (#B : ℚ) =
      25 * ((n : ℚ) - 2 * (#A : ℚ)) * (crossEdges G A B : ℚ) := by
    dsimp [t]; field_simp [hB_qpos.ne']; try ring
  linarith

private lemma triple_floor_of_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (hC_pos : 0 < #C) (hAB_le : 2 * (#A + #B) ≤ Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#A + #B + #C)) :
    (#C : ℚ) * (Fintype.card V : ℚ) ^ 2 <
      50 * (#C : ℚ) * (crossEdges G A B : ℚ) +
      50 * ((Fintype.card V : ℚ) / 2 - (#A : ℚ) - (#B : ℚ)) *
        ((crossEdges G A C : ℚ) + (crossEdges G B C : ℚ)) := by
  set n := Fintype.card V
  let t : ℚ := ((n : ℚ) / 2 - (#A : ℚ) - (#B : ℚ)) / (#C : ℚ)
  have hC_qpos : (0 : ℚ) < (#C : ℚ) := by exact_mod_cast hC_pos
  have ht0 : 0 ≤ t := by
    have : 2 * ((#A : ℚ) + (#B : ℚ)) ≤ (n : ℚ) := by exact_mod_cast hAB_le
    dsimp [t]; exact div_nonneg (by linarith) hC_qpos.le
  have ht1 : t ≤ 1 := by
    have : (n : ℚ) ≤ 2 * ((#A : ℚ) + (#B : ℚ) + (#C : ℚ)) := by exact_mod_cast hcov
    dsimp [t]; rw [div_le_one hC_qpos]; linarith
  let f : V → Fin 4 := fun v =>
    if v ∈ A then 0 else if v ∈ B then 1 else if v ∈ C then 2 else 3
  have hP0 : Finset.univ.filter (fun v => f v = 0) = A := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hvA : v ∈ A
    · simp [hvA]
    · simp only [hvA, ↓reduceIte]; split_ifs <;> simp
  have hP1 : Finset.univ.filter (fun v => f v = 1) = B := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := Finset.disjoint_left.mp hAB hvA
      simp [hvA, hvB]
    · by_cases hvB : v ∈ B
      · simp [hvA, hvB]
      · simp only [hvA, hvB, ↓reduceIte]; split_ifs <;> simp
  have hP2 : Finset.univ.filter (fun v => f v = 2) = C := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hvA : v ∈ A
    · have hvC : v ∉ C := Finset.disjoint_left.mp hAC hvA
      simp [hvA, hvC]
    · by_cases hvB : v ∈ B
      · have hvC : v ∉ C := Finset.disjoint_left.mp hBC hvB
        simp [hvA, hvB, hvC]
      · by_cases hvC : v ∈ C <;> simp [hvA, hvB, hvC]
  let w : Fin 4 → ℚ := fun j => match j with | 0 => 1 | 1 => 1 | 2 => t | 3 => 0
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = j; fin_cases j <;> dsimp [w]
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨ht0, ht1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_four, hP0, hP1, hP2]
    dsimp only [w]
    have hCt : (#C : ℚ) * t = (n : ℚ) / 2 - (#A : ℚ) - (#B : ℚ) := by
      dsimp [t]; field_simp [hC_qpos.ne']
    linarith
  have hquad_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad_eq : (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
      2 * (crossEdges G A B : ℚ) + 2 * t * ((crossEdges G A C : ℚ) + (crossEdges G B C : ℚ)) := by
    rw [quad_sum_blocks G f w, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hP0, hP1, hP2]
    dsimp only [w]
    rw [crossEdges_eq_zero G hA, crossEdges_eq_zero G hB, crossEdges_eq_zero G hC,
      crossEdges_symm G B A, crossEdges_symm G C A, crossEdges_symm G C B]
    push_cast; try ring
  rw [hquad_eq] at hquad_gt
  have hmul := mul_lt_mul_of_pos_right hquad_gt hC_qpos
  have hrew : 25 * (2 * (crossEdges G A B : ℚ) + 2 * t * ((crossEdges G A C : ℚ) + (crossEdges G B C : ℚ))) *
      (#C : ℚ) = 50 * (#C : ℚ) * (crossEdges G A B : ℚ) +
      50 * ((n : ℚ) / 2 - (#A : ℚ) - (#B : ℚ)) * ((crossEdges G A C : ℚ) + (crossEdges G B C : ℚ)) := by
    dsimp [t]; field_simp [hC_qpos.ne']; try ring
  linarith

private lemma exists_sorted_equiv_fin (k : ℕ) (key : Fin k → ℕ) :
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → key (e i) ≤ key (e j) := by
  obtain ⟨e0, he0⟩ := R2.exists_sorted_equiv key
  let iso : Fin k ≃o Fin (Fintype.card (Fin k)) := (Fin.castOrderIso (Fintype.card_fin k)).symm
  refine ⟨iso.toEquiv.trans e0, fun i j hij => he0 (iso i) (iso j) (iso.map_rel_iff.mpr hij)⟩

private lemma scale_pair_rat {b n a e : ℚ} (hn : 0 < n)
    (h : b * n ^ 2 < 25 * (n - 2 * a) * e) :
    b / n < 25 * (1 - 2 * (a / n)) * (e / n ^ 2) := by
  have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr (by positivity : (0 : ℚ) < n ^ 3))
  have hL : b * n ^ 2 * (n ^ 3)⁻¹ = b / n := by field_simp [hn.ne']; try ring
  have hR : 25 * (n - 2 * a) * e * (n ^ 3)⁻¹ = 25 * (1 - 2 * (a / n)) * (e / n ^ 2) := by
    field_simp [hn.ne']; try ring
  rw [hL, hR] at hm
  exact hm

private lemma scale_triple_rat {c n a b e1 e2 e3 : ℚ} (hn : 0 < n)
    (h : c * n ^ 2 < 50 * c * e1 + 50 * (n / 2 - a - b) * (e2 + e3)) :
    c / n < 50 * (c / n) * (e1 / n ^ 2) + 50 * (1 / 2 - a / n - b / n) * (e2 / n ^ 2 + e3 / n ^ 2) := by
  have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr (by positivity : (0 : ℚ) < n ^ 3))
  have hL : c * n ^ 2 * (n ^ 3)⁻¹ = c / n := by field_simp [hn.ne']; try ring
  have hR : (50 * c * e1 + 50 * (n / 2 - a - b) * (e2 + e3)) * (n ^ 3)⁻¹ =
      50 * (c / n) * (e1 / n ^ 2) + 50 * (1 / 2 - a / n - b / n) * (e2 / n ^ 2 + e3 / n ^ 2) := by
    field_simp [hn.ne']; try ring
  rw [hL, hR] at hm
  exact hm

lemma three_colorable_density_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (_hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hc3 : G.Colorable 3) :
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0; have h0' : n = 0 := by omega
    have h := hH ∅ (by simp [h0'])
    have he0 : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty] at h2; simp at h2; omega
    omega
  obtain ⟨c⟩ := hc3
  let Pf : Fin 3 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  obtain ⟨e3, he3⟩ := exists_sorted_equiv_fin 3 (fun i : Fin 3 => #(Pf i))
  let P : Fin 3 → Finset V := fun i => Pf (e3 i.rev)
  have hP_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvj
    simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Fin.rev_inj.mp (e3.injective (hvi.symm.trans hvj)))
  have hP_indep : ∀ i : Fin 3, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y := by
    intro i x hx y hy hadj
    simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact c.valid hadj (hx.trans hy.symm)
  have hP_iso : ∀ i : Fin 3, G.IsIndepSet (P i : Set V) := fun i x hx y hy _ =>
    hP_indep i x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  have hP_5 : ∀ i : Fin 3, 5 * #(P i) < 2 * n := fun i => by
    have := hα (P i : Set V) (hP_iso i)
    rwa [Set.ncard_coe_finset] at this
  have h10 : #(P 1) ≤ #(P 0) := he3 (1 : Fin 3).rev (0 : Fin 3).rev (by decide)
  have h21 : #(P 2) ≤ #(P 1) := he3 (2 : Fin 3).rev (1 : Fin 3).rev (by decide)
  let σ : Fin 3 ≃ Fin 3 := Fin.revPerm.trans e3
  have hsum : #(P 0) + #(P 1) + #(P 2) = n := by
    have hpart : ∑ i : Fin 3, #(Pf i) = n := by
      simp_rw [Pf, Finset.card_filter]; rw [Finset.sum_comm]
      have : ∀ v : V, ∑ i : Fin 3, (if c v = i then 1 else 0) = 1 := fun v => by simp
      simp_rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; rfl
    have hsum_e : ∑ j : Fin 3, #(P j) = ∑ i : Fin 3, #(Pf i) :=
      Fintype.sum_equiv σ (fun j => #(P j)) (fun i => #(Pf i)) (fun _ => rfl)
    rw [Fin.sum_univ_three] at hsum_e
    omega
  have hP2_pos : 0 < #(P 2) := by have := hP_5 0; have := hP_5 1; omega
  have hP1_pos : 0 < #(P 1) := by omega
  have hP0_pos : 0 < #(P 0) := by omega
  set a := #(P 0); set b := #(P 1); set d := #(P 2)
  set e01 := crossEdges G (P 0) (P 1)
  set e02 := crossEdges G (P 0) (P 2)
  set e12 := crossEdges G (P 1) (P 2)
  have he_sum : G.edgeSet.ncard = e01 + e02 + e12 := by
    have hU : P 0 ∪ (P 1 ∪ P 2) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have hv : v ∈ P (σ.symm (c v)) := by
        simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and]
        change c v = σ (σ.symm (c v))
        simp
      have h02 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases h02 (σ.symm (c v)) with h | h | h <;> rw [h] at hv <;> tauto
    have h2e : 2 * G.edgeSet.ncard = crossEdges G Finset.univ Finset.univ := (crossEdges_univ_eq G).symm
    rw [← hU, crossEdges_union_left G (Finset.disjoint_union_right.mpr ⟨hP_disj 0 1 (by decide), hP_disj 0 2 (by decide)⟩),
      crossEdges_union_left G (hP_disj 1 2 (by decide)),
      crossEdges_union_right G (Finset.disjoint_union_right.mpr ⟨hP_disj 0 1 (by decide), hP_disj 0 2 (by decide)⟩),
      crossEdges_union_right G (Finset.disjoint_union_right.mpr ⟨hP_disj 0 1 (by decide), hP_disj 0 2 (by decide)⟩),
      crossEdges_union_right G (Finset.disjoint_union_right.mpr ⟨hP_disj 0 1 (by decide), hP_disj 0 2 (by decide)⟩),
      crossEdges_union_right G (hP_disj 1 2 (by decide)),
      crossEdges_union_right G (hP_disj 1 2 (by decide)),
      crossEdges_union_right G (hP_disj 1 2 (by decide)),
      crossEdges_eq_zero G (hP_indep 0), crossEdges_eq_zero G (hP_indep 1), crossEdges_eq_zero G (hP_indep 2),
      crossEdges_symm G (P 1) (P 0), crossEdges_symm G (P 2) (P 0), crossEdges_symm G (P 2) (P 1)] at h2e
    omega
  have hf01 : (b : ℚ) * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * (a : ℚ)) * (e01 : ℚ) :=
    pair_floor_of_indep G hH (hP_disj 0 1 (by decide)) (hP_indep 0) (hP_indep 1) hP1_pos (by have := hP_5 0; omega) (by omega)
  have hf02 : (d : ℚ) * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * (a : ℚ)) * (e02 : ℚ) :=
    pair_floor_of_indep G hH (hP_disj 0 2 (by decide)) (hP_indep 0) (hP_indep 2) hP2_pos (by have := hP_5 0; omega) (by have := hP_5 1; omega)
  have hf12 : (d : ℚ) * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * (b : ℚ)) * (e12 : ℚ) :=
    pair_floor_of_indep G hH (hP_disj 1 2 (by decide)) (hP_indep 1) (hP_indep 2) hP2_pos (by have := hP_5 1; omega) (by have := hP_5 0; omega)
  have hna_pos : (0 : ℚ) < (n : ℚ) - 2 * (a : ℚ) := by
    have : (2 * (a : ℚ)) < (n : ℚ) := by exact_mod_cast (show 2 * a < n by have := hP_5 0; omega)
    linarith
  have hnb_pos : (0 : ℚ) < (n : ℚ) - 2 * (b : ℚ) := by
    have : (2 * (b : ℚ)) < (n : ℚ) := by exact_mod_cast (show 2 * b < n by have := hP_5 1; omega)
    linarith
  have h3part : (n : ℚ) ^ 2 * (((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) +
      (d : ℚ) * ((n : ℚ) - 2 * (a : ℚ))) <
      25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * (G.edgeSet.ncard : ℚ) := by
    have h1 : ((b : ℚ) + (d : ℚ)) * (n : ℚ) ^ 2 * ((n : ℚ) - 2 * (b : ℚ)) <
        25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * ((e01 : ℚ) + (e02 : ℚ)) := by
      have hs : ((b : ℚ) + (d : ℚ)) * (n : ℚ) ^ 2 <
          25 * ((n : ℚ) - 2 * (a : ℚ)) * ((e01 : ℚ) + (e02 : ℚ)) := by linarith
      have hm := mul_lt_mul_of_pos_right hs hnb_pos
      linarith
    have h2 : (d : ℚ) * (n : ℚ) ^ 2 * ((n : ℚ) - 2 * (a : ℚ)) <
        25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * (e12 : ℚ) := by
      have hm := mul_lt_mul_of_pos_right hf12 hna_pos
      linarith
    have he_q : (G.edgeSet.ncard : ℚ) = (e01 : ℚ) + (e02 : ℚ) + (e12 : ℚ) := by exact_mod_cast he_sum
    calc (n : ℚ) ^ 2 * (((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) +
            (d : ℚ) * ((n : ℚ) - 2 * (a : ℚ)))
        < 25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * ((e01 : ℚ) + (e02 : ℚ)) +
            25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * (e12 : ℚ) := by linarith [h1, h2]
      _ = 25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * (G.edgeSet.ncard : ℚ) := by
        rw [he_q]; ring
  have ha_qpos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast hP0_pos
  have hsum_q : (a : ℚ) + (b : ℚ) + (d : ℚ) = (n : ℚ) := by exact_mod_cast hsum
  have halg : ((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) ≤ 2 * (a : ℚ) * (d : ℚ) := by
    have hbd : (0 : ℚ) ≤ ((b : ℚ) - (d : ℚ)) * ((n : ℚ) - 2 * (a : ℚ)) :=
      mul_nonneg (by have : d ≤ b := h21; exact_mod_cast (show 0 ≤ (b : ℤ) - d by omega)) hna_pos.le
    nlinarith [hsum_q]
  have hpet_lhs : (n : ℚ) ^ 3 * ((n : ℚ) - (a : ℚ)) <
      50 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) * (G.edgeSet.ncard : ℚ) := by
    have hmul : (n : ℚ) * ((n : ℚ) - (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) ≤
        2 * (a : ℚ) * (((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) + (d : ℚ) * ((n : ℚ) - 2 * (a : ℚ))) := by
      have hdiff : 2 * (a : ℚ) * (((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) + (d : ℚ) * ((n : ℚ) - 2 * (a : ℚ))) -
          (n : ℚ) * ((n : ℚ) - (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) =
          ((n : ℚ) - 2 * (a : ℚ)) * (2 * (a : ℚ) * (d : ℚ) - ((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ))) := by
        rw [← hsum_q]; ring
      have hprod_nn : 0 ≤ ((n : ℚ) - 2 * (a : ℚ)) * (2 * (a : ℚ) * (d : ℚ) - ((b : ℚ) + (d : ℚ)) * ((n : ℚ) - 2 * (b : ℚ))) :=
        mul_nonneg hna_pos.le (sub_nonneg.mpr halg)
      linarith only [hdiff, hprod_nn]
    have hstep1 : (n : ℚ) ^ 2 * ((n : ℚ) * ((n : ℚ) - (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ))) <
        2 * (a : ℚ) * (25 * ((n : ℚ) - 2 * (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) * (G.edgeSet.ncard : ℚ)) := by
      have hlt := mul_lt_mul_of_pos_left h3part (by linarith : (0 : ℚ) < 2 * (a : ℚ))
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      have hle := mul_le_mul_of_nonneg_left hmul hn2
      linarith
    have hL : (n : ℚ) ^ 3 * ((n : ℚ) - (a : ℚ)) * ((n : ℚ) - 2 * (b : ℚ)) <
        50 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) * (G.edgeSet.ncard : ℚ) * ((n : ℚ) - 2 * (b : ℚ)) := by
      nlinarith [hstep1]
    exact lt_of_mul_lt_mul_right hL hnb_pos.le
  have h3a : (n : ℚ) ≤ 3 * (a : ℚ) := by
    have : n ≤ 3 * a := by omega
    exact_mod_cast this
  have hquad_a : 0 ≤ (3 * (a : ℚ) - (n : ℚ)) * (4 * (a : ℚ) - (n : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hcomp_a : 6 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) ≤ (n : ℚ) * ((n : ℚ) - (a : ℚ)) := by
    nlinarith
  have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    positivity
  have hkey : 6 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) * (n : ℚ) ^ 2 <
      50 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) * (G.edgeSet.ncard : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hcomp_a hn2_pos.le
    linarith
  have hpos_fac : 0 < 2 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ)) := by positivity
  have hfinal_q : 3 * (n : ℚ) ^ 2 < 25 * (G.edgeSet.ncard : ℚ) := by
    have : (3 * (n : ℚ) ^ 2) * (2 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ))) <
        (25 * (G.edgeSet.ncard : ℚ)) * (2 * (a : ℚ) * ((n : ℚ) - 2 * (a : ℚ))) := by
      linarith
    exact lt_of_mul_lt_mul_right this hpos_fac.le
  exact_mod_cast hfinal_q

private lemma case3_w1_id (p0 p2 p3 t1 t2 t3 t4 : ℚ)
    (hp0 : p0 = 1 / 2 - t1 / 6 - t3 / 4)
    (hp2 : p2 = 1 / 4 + t1 / 12 - t2 / 4)
    (hp3 : p3 = t3 / 4)
    (ht4 : t4 = 1 - t1 - t2 - t3) :
    (1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3) =
      (1 / 3 : ℚ) * t1 ^ 2 +
        (4 / 3 : ℚ) * t1 * t2 +
        (1 / 2 : ℚ) * t1 * t3 +
        (5 / 6 : ℚ) * t1 * t4 +
        (1 : ℚ) * t2 ^ 2 +
        (1 : ℚ) * t2 * t3 +
        (3 / 2 : ℚ) * t2 * t4 +
        (1 / 4 : ℚ) * t3 ^ 2 +
        (3 / 4 : ℚ) * t3 * t4 +
        (1 / 2 : ℚ) * t4 ^ 2 := by
  subst hp0 hp2 hp3 ht4; ring

private lemma case3_c01_id (p0 p1 p2 p3 t1 t2 t3 t4 : ℚ)
    (hp0 : p0 = 1 / 2 - t1 / 6 - t3 / 4)
    (hp1 : p1 = 1 / 4 + t1 / 12 + t2 / 4)
    (hp2 : p2 = 1 / 4 + t1 / 12 - t2 / 4)
    (hp3 : p3 = t3 / 4)
    (ht4 : t4 = 1 - t1 - t2 - t3) :
    p0 * ((1 - 2 * p2) * (1 - 2 * p3)) -
      (1 / 2 - p1 - p3) * ((1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3)) -
      p0 * (4 * p3 * (1 / 2 - p0 - p3)) =
      (1 / 18 : ℚ) * t1 ^ 3 +
        (7 / 18 : ℚ) * t1 ^ 2 * t2 +
        (1 / 6 : ℚ) * t1 ^ 2 * t3 +
        (2 / 9 : ℚ) * t1 ^ 2 * t4 +
        (5 / 6 : ℚ) * t1 * t2 ^ 2 +
        (3 / 4 : ℚ) * t1 * t2 * t3 +
        (1 : ℚ) * t1 * t2 * t4 +
        (1 / 6 : ℚ) * t1 * t3 ^ 2 +
        (11 / 24 : ℚ) * t1 * t3 * t4 +
        (7 / 24 : ℚ) * t1 * t4 ^ 2 +
        (1 / 2 : ℚ) * t2 ^ 3 +
        (3 / 4 : ℚ) * t2 ^ 2 * t3 +
        (1 : ℚ) * t2 ^ 2 * t4 +
        (3 / 8 : ℚ) * t2 * t3 ^ 2 +
        (1 : ℚ) * t2 * t3 * t4 +
        (5 / 8 : ℚ) * t2 * t4 ^ 2 +
        (1 / 16 : ℚ) * t3 ^ 3 +
        (1 / 4 : ℚ) * t3 ^ 2 * t4 +
        (5 / 16 : ℚ) * t3 * t4 ^ 2 +
        (1 / 8 : ℚ) * t4 ^ 3 := by
  subst hp0 hp1 hp2 hp3 ht4; ring

private lemma case3_poly_id (p0 p1 p2 p3 t1 t2 t3 t4 : ℚ)
    (hp0 : p0 = 1 / 2 - t1 / 6 - t3 / 4)
    (hp1 : p1 = 1 / 4 + t1 / 12 + t2 / 4)
    (hp2 : p2 = 1 / 4 + t1 / 12 - t2 / 4)
    (hp3 : p3 = t3 / 4)
    (ht4 : t4 = 1 - t1 - t2 - t3) :
    9 * p0 * (1 - 2 * p0) * (1 - 2 * p1) *
        (2 * ((1 - 2 * p2) * (1 - 2 * p3)) - 4 * p3 * (1 / 2 - p0 - p3) + 4 * p1 * p3) +
      18 * (1 - 2 * p1) * (p0 * ((1 - 2 * p2) * (1 - 2 * p3)) -
        (1 / 2 - p1 - p3) * ((1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3)) -
        p0 * (4 * p3 * (1 / 2 - p0 - p3))) * p1 +
      18 * (1 - 2 * p1) * ((1 - 2 * p2) * (1 - 2 * p3)) * (p0 - (1 / 2 - p2 - p3)) * p2 +
      18 * p0 * (1 - 2 * p0) * ((1 - 2 * p2) * (1 - 2 * p3)) * p2 -
      50 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * ((1 - 2 * p2) * (1 - 2 * p3)) =
      (1 / 16 : ℚ) * t3 * (t1 ^ 2 - 3 / 4 * t3 ^ 2) ^ 2 +
      (3 / 16 : ℚ) * t3 ^ 2 * t2 * (t1 - 1 / 2 * t3) ^ 2 +
      (3 / 16 : ℚ) * t1 * t3 ^ 2 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t2 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 36 : ℚ) * t4 * (t1 ^ 2 - 1 / 2 * t3 ^ 2) ^ 2 +
      ((4 / 81 : ℚ) * t1 ^ 5 +
        (71 / 162 : ℚ) * t1 ^ 4 * t2 +
        (71 / 1296 : ℚ) * t1 ^ 4 * t3 +
        (79 / 324 : ℚ) * t1 ^ 4 * t4 +
        (29 / 18 : ℚ) * t1 ^ 3 * t2 ^ 2 +
        (25 / 27 : ℚ) * t1 ^ 3 * t2 * t3 +
        (73 / 36 : ℚ) * t1 ^ 3 * t2 * t4 +
        (1 / 216 : ℚ) * t1 ^ 3 * t3 ^ 2 +
        (55 / 108 : ℚ) * t1 ^ 3 * t3 * t4 +
        (29 / 36 : ℚ) * t1 ^ 3 * t4 ^ 2 +
        (49 / 18 : ℚ) * t1 ^ 2 * t2 ^ 3 +
        (41 / 12 : ℚ) * t1 ^ 2 * t2 ^ 2 * t3 +
        (215 / 36 : ℚ) * t1 ^ 2 * t2 ^ 2 * t4 +
        (7 / 144 : ℚ) * t1 ^ 2 * t2 * t3 ^ 2 +
        (257 / 72 : ℚ) * t1 ^ 2 * t2 * t3 * t4 +
        (19 / 4 : ℚ) * t1 ^ 2 * t2 * t4 ^ 2 +
        (1 / 96 : ℚ) * t1 ^ 2 * t3 ^ 3 +
        (1 / 72 : ℚ) * t1 ^ 2 * t3 ^ 2 * t4 +
        (203 / 144 : ℚ) * t1 ^ 2 * t3 * t4 ^ 2 +
        (3 / 2 : ℚ) * t1 ^ 2 * t4 ^ 3 +
        (3 / 2 : ℚ) * t1 * t2 ^ 4 +
        (31 / 6 : ℚ) * t1 * t2 ^ 3 * t3 +
        (85 / 12 : ℚ) * t1 * t2 ^ 3 * t4 +
        (13 / 8 : ℚ) * t1 * t2 ^ 2 * t3 ^ 2 +
        (229 / 24 : ℚ) * t1 * t2 ^ 2 * t3 * t4 +
        (227 / 24 : ℚ) * t1 * t2 ^ 2 * t4 ^ 2 +
        (15 / 16 : ℚ) * t1 * t2 * t3 ^ 2 * t4 +
        (105 / 16 : ℚ) * t1 * t2 * t3 * t4 ^ 2 +
        (71 / 12 : ℚ) * t1 * t2 * t4 ^ 3 +
        (1 / 192 : ℚ) * t1 * t3 ^ 4 +
        (3 / 16 : ℚ) * t1 * t3 ^ 2 * t4 ^ 2 +
        (67 / 32 : ℚ) * t1 * t3 * t4 ^ 3 +
        (71 / 48 : ℚ) * t1 * t4 ^ 4 +
        (9 / 4 : ℚ) * t2 ^ 4 * t3 +
        (9 / 4 : ℚ) * t2 ^ 4 * t4 +
        (13 / 8 : ℚ) * t2 ^ 3 * t3 ^ 2 +
        (29 / 4 : ℚ) * t2 ^ 3 * t3 * t4 +
        (45 / 8 : ℚ) * t2 ^ 3 * t4 ^ 2 +
        (3 / 16 : ℚ) * t2 ^ 2 * t3 ^ 3 +
        (5 / 2 : ℚ) * t2 ^ 2 * t3 ^ 2 * t4 +
        (8 : ℚ) * t2 ^ 2 * t3 * t4 ^ 2 +
        (45 / 8 : ℚ) * t2 ^ 2 * t4 ^ 3 +
        (3 / 64 : ℚ) * t2 * t3 ^ 4 +
        (45 / 32 : ℚ) * t2 * t3 ^ 2 * t4 ^ 2 +
        (35 / 8 : ℚ) * t2 * t3 * t4 ^ 3 +
        (45 / 16 : ℚ) * t2 * t4 ^ 4 +
        (7 / 256 : ℚ) * t3 ^ 5 +
        (1 / 18 : ℚ) * t3 ^ 4 * t4 +
        (1 / 32 : ℚ) * t3 ^ 3 * t4 ^ 2 +
        (13 / 32 : ℚ) * t3 ^ 2 * t4 ^ 3 +
        (35 / 32 : ℚ) * t3 * t4 ^ 4 +
        (9 / 16 : ℚ) * t4 ^ 5) := by
  subst hp0 hp1 hp2 hp3 ht4; ring

private lemma case3_R_nonneg (t1 t2 t3 t4 : ℚ)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) :
    0 ≤ (1 / 16 : ℚ) * t3 * (t1 ^ 2 - 3 / 4 * t3 ^ 2) ^ 2 +
      (3 / 16 : ℚ) * t3 ^ 2 * t2 * (t1 - 1 / 2 * t3) ^ 2 +
      (3 / 16 : ℚ) * t1 * t3 ^ 2 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t2 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 36 : ℚ) * t4 * (t1 ^ 2 - 1 / 2 * t3 ^ 2) ^ 2 +
      ((4 / 81 : ℚ) * t1 ^ 5 +
        (71 / 162 : ℚ) * t1 ^ 4 * t2 +
        (71 / 1296 : ℚ) * t1 ^ 4 * t3 +
        (79 / 324 : ℚ) * t1 ^ 4 * t4 +
        (29 / 18 : ℚ) * t1 ^ 3 * t2 ^ 2 +
        (25 / 27 : ℚ) * t1 ^ 3 * t2 * t3 +
        (73 / 36 : ℚ) * t1 ^ 3 * t2 * t4 +
        (1 / 216 : ℚ) * t1 ^ 3 * t3 ^ 2 +
        (55 / 108 : ℚ) * t1 ^ 3 * t3 * t4 +
        (29 / 36 : ℚ) * t1 ^ 3 * t4 ^ 2 +
        (49 / 18 : ℚ) * t1 ^ 2 * t2 ^ 3 +
        (41 / 12 : ℚ) * t1 ^ 2 * t2 ^ 2 * t3 +
        (215 / 36 : ℚ) * t1 ^ 2 * t2 ^ 2 * t4 +
        (7 / 144 : ℚ) * t1 ^ 2 * t2 * t3 ^ 2 +
        (257 / 72 : ℚ) * t1 ^ 2 * t2 * t3 * t4 +
        (19 / 4 : ℚ) * t1 ^ 2 * t2 * t4 ^ 2 +
        (1 / 96 : ℚ) * t1 ^ 2 * t3 ^ 3 +
        (1 / 72 : ℚ) * t1 ^ 2 * t3 ^ 2 * t4 +
        (203 / 144 : ℚ) * t1 ^ 2 * t3 * t4 ^ 2 +
        (3 / 2 : ℚ) * t1 ^ 2 * t4 ^ 3 +
        (3 / 2 : ℚ) * t1 * t2 ^ 4 +
        (31 / 6 : ℚ) * t1 * t2 ^ 3 * t3 +
        (85 / 12 : ℚ) * t1 * t2 ^ 3 * t4 +
        (13 / 8 : ℚ) * t1 * t2 ^ 2 * t3 ^ 2 +
        (229 / 24 : ℚ) * t1 * t2 ^ 2 * t3 * t4 +
        (227 / 24 : ℚ) * t1 * t2 ^ 2 * t4 ^ 2 +
        (15 / 16 : ℚ) * t1 * t2 * t3 ^ 2 * t4 +
        (105 / 16 : ℚ) * t1 * t2 * t3 * t4 ^ 2 +
        (71 / 12 : ℚ) * t1 * t2 * t4 ^ 3 +
        (1 / 192 : ℚ) * t1 * t3 ^ 4 +
        (3 / 16 : ℚ) * t1 * t3 ^ 2 * t4 ^ 2 +
        (67 / 32 : ℚ) * t1 * t3 * t4 ^ 3 +
        (71 / 48 : ℚ) * t1 * t4 ^ 4 +
        (9 / 4 : ℚ) * t2 ^ 4 * t3 +
        (9 / 4 : ℚ) * t2 ^ 4 * t4 +
        (13 / 8 : ℚ) * t2 ^ 3 * t3 ^ 2 +
        (29 / 4 : ℚ) * t2 ^ 3 * t3 * t4 +
        (45 / 8 : ℚ) * t2 ^ 3 * t4 ^ 2 +
        (3 / 16 : ℚ) * t2 ^ 2 * t3 ^ 3 +
        (5 / 2 : ℚ) * t2 ^ 2 * t3 ^ 2 * t4 +
        (8 : ℚ) * t2 ^ 2 * t3 * t4 ^ 2 +
        (45 / 8 : ℚ) * t2 ^ 2 * t4 ^ 3 +
        (3 / 64 : ℚ) * t2 * t3 ^ 4 +
        (45 / 32 : ℚ) * t2 * t3 ^ 2 * t4 ^ 2 +
        (35 / 8 : ℚ) * t2 * t3 * t4 ^ 3 +
        (45 / 16 : ℚ) * t2 * t4 ^ 4 +
        (7 / 256 : ℚ) * t3 ^ 5 +
        (1 / 18 : ℚ) * t3 ^ 4 * t4 +
        (1 / 32 : ℚ) * t3 ^ 3 * t4 ^ 2 +
        (13 / 32 : ℚ) * t3 ^ 2 * t4 ^ 3 +
        (35 / 32 : ℚ) * t3 * t4 ^ 4 +
        (9 / 16 : ℚ) * t4 ^ 5) := by
  positivity

set_option maxHeartbeats 800000 in
private lemma four_color_case3_alg (p0 p1 p2 p3 e01 e02 e03 e12 e13 e23 : ℚ)
    (hp0_pos : 0 < p0) (hp1_pos : 0 < p1) (hp3_nn : 0 ≤ p3)
    (hp0_le : p0 < 1 / 2) (hp1_le : p1 < 1 / 2)
    (hp12_ge : p2 ≤ p1) (hp01_ge : p1 ≤ p0) (hp23_ge : p3 ≤ p2)
    (hsum : p0 + p1 + p2 + p3 = 1)
    (hc1 : p0 + p3 < 1 / 2) (hc2 : 1 / 2 ≤ p1 + p2)
    (_he01_nn : 0 ≤ e01) (_he02_nn : 0 ≤ e02) (_he03_nn : 0 ≤ e03)
    (_he12_nn : 0 ≤ e12) (_he13_nn : 0 ≤ e13) (_he23_nn : 0 ≤ e23)
    (hA01 : p1 < 25 * (1 - 2 * p0) * e01)
    (hA02 : p2 < 25 * (1 - 2 * p0) * e02)
    (hA12 : p2 < 25 * (1 - 2 * p1) * e12)
    (hC130 : p0 < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03))
    (hC230 : p0 < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03))
    (hC031 : p3 = 0 ∨ p1 < 50 * p1 * e03 + 50 * (1 / 2 - p0 - p3) * (e01 + e13)) :
    1 / 9 < e01 + e02 + e03 + e12 + e13 + e23 := by
  have hp2_lt : p2 < 1 / 2 := by linarith only [hp12_ge, hp1_le]
  have hp3_lt : p3 < 1 / 2 := by linarith only [hp23_ge, hp2_lt]
  have h1m2p0 : 0 < 1 - 2 * p0 := by linarith only [hp0_le]
  have h1m2p1 : 0 < 1 - 2 * p1 := by linarith only [hp1_le]
  have h1m2p2 : 0 < 1 - 2 * p2 := by linarith only [hp2_lt]
  have h1m2p3 : 0 < 1 - 2 * p3 := by linarith only [hp3_lt]
  let alp : ℚ := (1 / 2 - p0 - p3) / p1
  let bet : ℚ := (1 / 2 - p1 - p3) / p0
  let gam : ℚ := (1 / 2 - p2 - p3) / p0
  have halp_nn : 0 ≤ alp := div_nonneg (by linarith only [hc1]) hp1_pos.le
  have hbet_nn : 0 ≤ bet := div_nonneg (by linarith only [hsum, hc2, hp01_ge]) hp0_pos.le
  have hgam_nn : 0 ≤ gam := div_nonneg (by linarith only [hsum, hc2, hp12_ge, hp01_ge]) hp0_pos.le
  have halp_m : p1 * alp = 1 / 2 - p0 - p3 := by dsimp [alp]; rw [mul_comm]; exact div_mul_cancel₀ _ hp1_pos.ne'
  have hbet_m : p0 * bet = 1 / 2 - p1 - p3 := by dsimp [bet]; rw [mul_comm]; exact div_mul_cancel₀ _ hp0_pos.ne'
  have hgam_m : p0 * gam = 1 / 2 - p2 - p3 := by dsimp [gam]; rw [mul_comm]; exact div_mul_cancel₀ _ hp0_pos.ne'
  have hq : (1 - 2 * p2) * (1 - 2 * p3) = 4 * p0 * p1 * (1 - alp * bet) := by
    symm
    calc 4 * p0 * p1 * (1 - alp * bet)
        = 4 * p0 * p1 - 4 * (p1 * alp) * (p0 * bet) := by ring
      _ = 4 * p0 * p1 - 4 * (1 / 2 - p0 - p3) * (1 / 2 - p1 - p3) := by rw [halp_m, hbet_m]
      _ = (1 - 2 * p2) * (1 - 2 * p3) := by
        have hp2_s : p2 = 1 - p0 - p1 - p3 := by linarith only [hsum]
        rw [hp2_s]; ring
  have hden_pos : 0 < 1 - alp * bet := by
    have hmul_pos : 0 < 4 * p0 * p1 * (1 - alp * bet) := by rw [← hq]; positivity
    by_contra hle; push Not at hle
    have hnonpos : 4 * p0 * p1 * (1 - alp * bet) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith only [hmul_pos, hnonpos]
  let lam : ℚ := (p3 / p0) / (1 - alp * bet)
  let eps : ℚ := lam * alp
  let w1 : ℚ := 1 - eps
  have hlam_nn : 0 ≤ lam := div_nonneg (div_nonneg hp3_nn hp0_pos.le) hden_pos.le
  have heps_nn : 0 ≤ eps := mul_nonneg hlam_nn halp_nn
  have hQ_pos : 0 < (1 - 2 * p2) * (1 - 2 * p3) := by positivity
  have hlamQ : lam * ((1 - 2 * p2) * (1 - 2 * p3)) = 4 * p1 * p3 := by
    rw [hq]
    calc lam * (4 * p0 * p1 * (1 - alp * bet))
        = 4 * p1 * (p0 * (lam * (1 - alp * bet))) := by ring
      _ = 4 * p1 * (p0 * (p3 / p0)) := by dsimp [lam]; rw [div_mul_cancel₀ _ hden_pos.ne']
      _ = 4 * p1 * p3 := by rw [mul_comm p0 (p3 / p0), div_mul_cancel₀ _ hp0_pos.ne']
  have hepsQ : eps * ((1 - 2 * p2) * (1 - 2 * p3)) = 4 * p3 * (1 / 2 - p0 - p3) := by
    calc eps * ((1 - 2 * p2) * (1 - 2 * p3))
        = (lam * ((1 - 2 * p2) * (1 - 2 * p3))) * alp := by dsimp [eps]; ring
      _ = 4 * p3 * (p1 * alp) := by rw [hlamQ]; ring
      _ = 4 * p3 * (1 / 2 - p0 - p3) := by rw [halp_m]
  -- Tetrahedron coordinates t1, t2, t3, t4 >= 0
  let u : ℚ := 1 / 2 - p0 - p3
  let y : ℚ := p1 - p2
  let w : ℚ := p3
  let t1 : ℚ := 6 * u
  let t2 : ℚ := 2 * y
  let t3 : ℚ := 4 * w
  let t4 : ℚ := 1 - t1 - t2 - t3
  have ht1 : 0 ≤ t1 := by dsimp [t1, u]; linarith only [hc1]
  have ht2 : 0 ≤ t2 := by dsimp [t2, y]; linarith only [hp12_ge]
  have ht3 : 0 ≤ t3 := by dsimp [t3, w]; linarith only [hp3_nn]
  have ht4 : 0 ≤ t4 := by dsimp [t4, t1, t2, t3, u, y, w]; linarith only [hsum, hp01_ge, hp23_ge]
  have hp0_eq : p0 = 1 / 2 - t1 / 6 - t3 / 4 := by dsimp [t1, t3, u, w]; ring
  have hp1_eq : p1 = 1 / 4 + t1 / 12 + t2 / 4 := by dsimp [t1, t2, u, y]; linarith only [hsum]
  have hp2_eq : p2 = 1 / 4 + t1 / 12 - t2 / 4 := by dsimp [t1, t2, u, y]; linarith only [hsum]
  have hp3_eq : p3 = t3 / 4 := by dsimp [t3, w]; ring
  have hw1_nn : 0 ≤ w1 := by
    have hw1Q_eq : w1 * ((1 - 2 * p2) * (1 - 2 * p3)) =
        (1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3) := by
      dsimp [w1]; rw [sub_mul, one_mul, hepsQ]
    have hid : w1 = ((1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3)) /
        ((1 - 2 * p2) * (1 - 2 * p3)) := by
      rw [eq_div_iff hQ_pos.ne']; exact hw1Q_eq
    rw [hid]
    apply div_nonneg _ hQ_pos.le
    have hw1_p : (1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3) = (1 / 3 : ℚ) * t1 ^ 2 +
        (4 / 3 : ℚ) * t1 * t2 +
        (1 / 2 : ℚ) * t1 * t3 +
        (5 / 6 : ℚ) * t1 * t4 +
        (1 : ℚ) * t2 ^ 2 +
        (1 : ℚ) * t2 * t3 +
        (3 / 2 : ℚ) * t2 * t4 +
        (1 / 4 : ℚ) * t3 ^ 2 +
        (3 / 4 : ℚ) * t3 * t4 +
        (1 / 2 : ℚ) * t4 ^ 2 :=
      case3_w1_id p0 p2 p3 t1 t2 t3 t4 hp0_eq hp2_eq hp3_eq rfl
    rw [hw1_p]
    positivity
  have hC130' : 1 / 50 < e13 + bet * (e01 + e03) := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03) := hC130
      _ = 50 * p0 * e13 + 50 * ((1 / 2 - p1 - p3) / p0 * p0) * (e01 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e13 + bet * (e01 + e03)) := by dsimp [bet]; ring
  have hC230' : 1 / 50 < e23 + gam * (e02 + e03) := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03) := hC230
      _ = 50 * p0 * e23 + 50 * ((1 / 2 - p2 - p3) / p0 * p0) * (e02 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e23 + gam * (e02 + e03)) := by dsimp [gam]; ring
  have hC031_le : lam * (1 / 50) ≤ lam * (e03 + alp * (e01 + e13)) := by
    rcases hC031 with hp30 | hC031'
    · have hlam0 : lam = 0 := by dsimp [lam]; simp [hp30]
      simp [hlam0]
    · have h1 : 1 / 50 < e03 + alp * (e01 + e13) := by
        refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p1)
        calc 50 * p1 * (1 / 50) = p1 := by ring
          _ < 50 * p1 * e03 + 50 * (1 / 2 - p0 - p3) * (e01 + e13) := hC031'
          _ = 50 * p1 * e03 + 50 * ((1 / 2 - p0 - p3) / p1 * p1) * (e01 + e13) := by
            rw [div_mul_cancel₀ _ hp1_pos.ne']
          _ = 50 * p1 * (e03 + alp * (e01 + e13)) := by dsimp [alp]; ring
      exact mul_le_mul_of_nonneg_left h1.le hlam_nn
  have hcomb_edges : (w1 + 1 + lam) / 50 <
      e01 + e02 + e03 + e12 + e13 + e23 -
        ((1 - w1 * bet - eps) * e01 + (1 - gam) * e02 + e12) := by
    have h1 := mul_le_mul_of_nonneg_left hC130'.le hw1_nn
    have h2 : lam * (1 / 50) ≤ lam * (e03 + alp * (e01 + e13)) := hC031_le
    have hlam_eq : lam - eps * bet = p3 / p0 := by
      have he1 : eps * bet = lam * (alp * bet) := by dsimp [eps]; ring
      rw [he1, ← mul_one_sub]
      dsimp [lam]
      rw [div_mul_cancel₀ _ hden_pos.ne']
    have heps_mul : eps = lam * alp := rfl
    have hsum_bet_gam : bet + gam = 1 - p3 / p0 := by
      dsimp [bet, gam]
      rw [← add_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hp0_pos.ne']
      linarith only [hsum]
    have hid : e01 + e02 + e03 + e12 + e13 + e23 -
        ((1 - w1 * bet - eps) * e01 + (1 - gam) * e02 + e12) =
        w1 * (e13 + bet * (e01 + e03)) + (e23 + gam * (e02 + e03)) +
        lam * (e03 + alp * (e01 + e13)) := by
      have he03_coeff : 1 = w1 * bet + gam + lam := by
        have hw1b : w1 * bet = bet - eps * bet := by dsimp [w1]; ring
        linarith only [hw1b, hlam_eq, hsum_bet_gam]
      have he13_coeff : 1 = w1 + lam * alp := by dsimp [w1, eps]; ring
      calc e01 + e02 + e03 + e12 + e13 + e23 -
            ((1 - w1 * bet - eps) * e01 + (1 - gam) * e02 + e12)
          = (w1 * bet + lam * alp) * e01 + gam * e02 + (w1 * bet + gam + lam) * e03 +
              (w1 + lam * alp) * e13 + e23 := by rw [← he03_coeff, ← he13_coeff, ← heps_mul]; ring
        _ = w1 * (e13 + bet * (e01 + e03)) + (e23 + gam * (e02 + e03)) +
              lam * (e03 + alp * (e01 + e13)) := by ring
    linarith only [h1, hC230', h2, hid]
  have hc01_nn : 0 ≤ 1 - w1 * bet - eps := by
    have hid : 1 - w1 * bet - eps =
        (p0 * ((1 - 2 * p2) * (1 - 2 * p3)) -
          (1 / 2 - p1 - p3) * ((1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3)) -
          p0 * (4 * p3 * (1 / 2 - p0 - p3))) /
        (p0 * ((1 - 2 * p2) * (1 - 2 * p3))) := by
      rw [eq_div_iff (by positivity)]
      set Q := (1 - 2 * p2) * (1 - 2 * p3)
      calc (1 - w1 * bet - eps) * (p0 * Q)
          = p0 * Q - (p0 * bet) * (w1 * Q) - p0 * (eps * Q) := by ring
        _ = p0 * Q - (1 / 2 - p1 - p3) * (Q - eps * Q) - p0 * (eps * Q) := by
          dsimp [w1]; rw [hbet_m]; ring
        _ = p0 * Q - (1 / 2 - p1 - p3) * (Q - 4 * p3 * (1 / 2 - p0 - p3)) -
              p0 * (4 * p3 * (1 / 2 - p0 - p3)) := by rw [hepsQ]
    rw [hid]
    apply div_nonneg _ (by positivity)
    have hc01_p : p0 * ((1 - 2 * p2) * (1 - 2 * p3)) -
        (1 / 2 - p1 - p3) * ((1 - 2 * p2) * (1 - 2 * p3) - 4 * p3 * (1 / 2 - p0 - p3)) -
        p0 * (4 * p3 * (1 / 2 - p0 - p3)) = (1 / 18 : ℚ) * t1 ^ 3 +
        (7 / 18 : ℚ) * t1 ^ 2 * t2 +
        (1 / 6 : ℚ) * t1 ^ 2 * t3 +
        (2 / 9 : ℚ) * t1 ^ 2 * t4 +
        (5 / 6 : ℚ) * t1 * t2 ^ 2 +
        (3 / 4 : ℚ) * t1 * t2 * t3 +
        (1 : ℚ) * t1 * t2 * t4 +
        (1 / 6 : ℚ) * t1 * t3 ^ 2 +
        (11 / 24 : ℚ) * t1 * t3 * t4 +
        (7 / 24 : ℚ) * t1 * t4 ^ 2 +
        (1 / 2 : ℚ) * t2 ^ 3 +
        (3 / 4 : ℚ) * t2 ^ 2 * t3 +
        (1 : ℚ) * t2 ^ 2 * t4 +
        (3 / 8 : ℚ) * t2 * t3 ^ 2 +
        (1 : ℚ) * t2 * t3 * t4 +
        (5 / 8 : ℚ) * t2 * t4 ^ 2 +
        (1 / 16 : ℚ) * t3 ^ 3 +
        (1 / 4 : ℚ) * t3 ^ 2 * t4 +
        (5 / 16 : ℚ) * t3 * t4 ^ 2 +
        (1 / 8 : ℚ) * t4 ^ 3 :=
      case3_c01_id p0 p1 p2 p3 t1 t2 t3 t4 hp0_eq hp1_eq hp2_eq hp3_eq rfl
    rw [hc01_p]
    positivity
  have hc02_nn : 0 ≤ 1 - gam := by
    have : 1 - gam = (1 / 2 - p1) / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, mul_comm gam p0, hgam_m]
      linarith only [hsum]
    rw [this]; exact div_nonneg (by linarith only [hp1_le]) hp0_pos.le
  have he01_lb : p1 / (25 * (1 - 2 * p0)) < e01 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA01)
  have he02_lb : p2 / (25 * (1 - 2 * p0)) < e02 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA02)
  have he12_lb : p2 / (25 * (1 - 2 * p1)) < e12 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p1))).mpr (by rw [mul_comm]; exact hA12)
  have hlower : (w1 + 1 + lam) / 50 + (1 - w1 * bet - eps) * (p1 / (25 * (1 - 2 * p0))) +
      (1 - gam) * (p2 / (25 * (1 - 2 * p0))) + p2 / (25 * (1 - 2 * p1)) <
      e01 + e02 + e03 + e12 + e13 + e23 := by
    have t1_le : (1 - w1 * bet - eps) * (p1 / (25 * (1 - 2 * p0))) ≤
        (1 - w1 * bet - eps) * e01 := mul_le_mul_of_nonneg_left he01_lb.le hc01_nn
    have t2_le : (1 - gam) * (p2 / (25 * (1 - 2 * p0))) ≤ (1 - gam) * e02 :=
      mul_le_mul_of_nonneg_left he02_lb.le hc02_nn
    linarith only [hcomb_edges, he12_lb, t1_le, t2_le]
  suffices hge : 1 / 9 ≤ (w1 + 1 + lam) / 50 + (1 - w1 * bet - eps) * (p1 / (25 * (1 - 2 * p0))) +
      (1 - gam) * (p2 / (25 * (1 - 2 * p0))) + p2 / (25 * (1 - 2 * p1)) by linarith only [hlower, hge]
  rw [← sub_nonneg]
  have hden_val : 0 < 450 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * ((1 - 2 * p2) * (1 - 2 * p3)) := by
    positivity
  let R_poly : ℚ := (1 / 16 : ℚ) * t3 * (t1 ^ 2 - 3 / 4 * t3 ^ 2) ^ 2 +
      (3 / 16 : ℚ) * t3 ^ 2 * t2 * (t1 - 1 / 2 * t3) ^ 2 +
      (3 / 16 : ℚ) * t1 * t3 ^ 2 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t2 - 1 / 2 * t3) ^ 2 +
      (1 / 16 : ℚ) * t3 ^ 2 * t4 * (t4 - 1 / 2 * t3) ^ 2 +
      (1 / 36 : ℚ) * t4 * (t1 ^ 2 - 1 / 2 * t3 ^ 2) ^ 2 +
      ((4 / 81 : ℚ) * t1 ^ 5 +
        (71 / 162 : ℚ) * t1 ^ 4 * t2 +
        (71 / 1296 : ℚ) * t1 ^ 4 * t3 +
        (79 / 324 : ℚ) * t1 ^ 4 * t4 +
        (29 / 18 : ℚ) * t1 ^ 3 * t2 ^ 2 +
        (25 / 27 : ℚ) * t1 ^ 3 * t2 * t3 +
        (73 / 36 : ℚ) * t1 ^ 3 * t2 * t4 +
        (1 / 216 : ℚ) * t1 ^ 3 * t3 ^ 2 +
        (55 / 108 : ℚ) * t1 ^ 3 * t3 * t4 +
        (29 / 36 : ℚ) * t1 ^ 3 * t4 ^ 2 +
        (49 / 18 : ℚ) * t1 ^ 2 * t2 ^ 3 +
        (41 / 12 : ℚ) * t1 ^ 2 * t2 ^ 2 * t3 +
        (215 / 36 : ℚ) * t1 ^ 2 * t2 ^ 2 * t4 +
        (7 / 144 : ℚ) * t1 ^ 2 * t2 * t3 ^ 2 +
        (257 / 72 : ℚ) * t1 ^ 2 * t2 * t3 * t4 +
        (19 / 4 : ℚ) * t1 ^ 2 * t2 * t4 ^ 2 +
        (1 / 96 : ℚ) * t1 ^ 2 * t3 ^ 3 +
        (1 / 72 : ℚ) * t1 ^ 2 * t3 ^ 2 * t4 +
        (203 / 144 : ℚ) * t1 ^ 2 * t3 * t4 ^ 2 +
        (3 / 2 : ℚ) * t1 ^ 2 * t4 ^ 3 +
        (3 / 2 : ℚ) * t1 * t2 ^ 4 +
        (31 / 6 : ℚ) * t1 * t2 ^ 3 * t3 +
        (85 / 12 : ℚ) * t1 * t2 ^ 3 * t4 +
        (13 / 8 : ℚ) * t1 * t2 ^ 2 * t3 ^ 2 +
        (229 / 24 : ℚ) * t1 * t2 ^ 2 * t3 * t4 +
        (227 / 24 : ℚ) * t1 * t2 ^ 2 * t4 ^ 2 +
        (15 / 16 : ℚ) * t1 * t2 * t3 ^ 2 * t4 +
        (105 / 16 : ℚ) * t1 * t2 * t3 * t4 ^ 2 +
        (71 / 12 : ℚ) * t1 * t2 * t4 ^ 3 +
        (1 / 192 : ℚ) * t1 * t3 ^ 4 +
        (3 / 16 : ℚ) * t1 * t3 ^ 2 * t4 ^ 2 +
        (67 / 32 : ℚ) * t1 * t3 * t4 ^ 3 +
        (71 / 48 : ℚ) * t1 * t4 ^ 4 +
        (9 / 4 : ℚ) * t2 ^ 4 * t3 +
        (9 / 4 : ℚ) * t2 ^ 4 * t4 +
        (13 / 8 : ℚ) * t2 ^ 3 * t3 ^ 2 +
        (29 / 4 : ℚ) * t2 ^ 3 * t3 * t4 +
        (45 / 8 : ℚ) * t2 ^ 3 * t4 ^ 2 +
        (3 / 16 : ℚ) * t2 ^ 2 * t3 ^ 3 +
        (5 / 2 : ℚ) * t2 ^ 2 * t3 ^ 2 * t4 +
        (8 : ℚ) * t2 ^ 2 * t3 * t4 ^ 2 +
        (45 / 8 : ℚ) * t2 ^ 2 * t4 ^ 3 +
        (3 / 64 : ℚ) * t2 * t3 ^ 4 +
        (45 / 32 : ℚ) * t2 * t3 ^ 2 * t4 ^ 2 +
        (35 / 8 : ℚ) * t2 * t3 * t4 ^ 3 +
        (45 / 16 : ℚ) * t2 * t4 ^ 4 +
        (7 / 256 : ℚ) * t3 ^ 5 +
        (1 / 18 : ℚ) * t3 ^ 4 * t4 +
        (1 / 32 : ℚ) * t3 ^ 3 * t4 ^ 2 +
        (13 / 32 : ℚ) * t3 ^ 2 * t4 ^ 3 +
        (35 / 32 : ℚ) * t3 * t4 ^ 4 +
        (9 / 16 : ℚ) * t4 ^ 5)
  have hR_nn : 0 ≤ R_poly := case3_R_nonneg t1 t2 t3 t4 ht1 ht2 ht3 ht4
  have hfrac : ((w1 + 1 + lam) / 50 + (1 - w1 * bet - eps) * (p1 / (25 * (1 - 2 * p0))) +
      (1 - gam) * (p2 / (25 * (1 - 2 * p0))) + p2 / (25 * (1 - 2 * p1))) - 1 / 9 =
      R_poly / (450 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * ((1 - 2 * p2) * (1 - 2 * p3))) := by
    rw [eq_div_iff hden_val.ne']
    set Q := (1 - 2 * p2) * (1 - 2 * p3)
    have hw1Q : w1 * Q = Q - 4 * p3 * (1 / 2 - p0 - p3) := by
      dsimp [w1]; rw [sub_mul, one_mul, hepsQ]
    have hc1' : (1 - w1 * bet - eps) * (p0 * Q) =
        p0 * Q - (1 / 2 - p1 - p3) * (Q - 4 * p3 * (1 / 2 - p0 - p3)) -
          p0 * (4 * p3 * (1 / 2 - p0 - p3)) := by
      calc (1 - w1 * bet - eps) * (p0 * Q)
          = p0 * Q - (p0 * bet) * (w1 * Q) - p0 * (eps * Q) := by ring
        _ = p0 * Q - (1 / 2 - p1 - p3) * (Q - 4 * p3 * (1 / 2 - p0 - p3)) -
              p0 * (4 * p3 * (1 / 2 - p0 - p3)) := by rw [hbet_m, hw1Q, hepsQ]
    have hc2' : (1 - gam) * p0 = p0 - (1 / 2 - p2 - p3) := by
      calc (1 - gam) * p0 = p0 - p0 * gam := by ring
        _ = p0 - (1 / 2 - p2 - p3) := by rw [hgam_m]
    have hd20 : p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p1 :=
      div_mul_cancel₀ _ (by positivity)
    have hd20' : p2 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p2 :=
      div_mul_cancel₀ _ (by positivity)
    have hd21 : p2 / (25 * (1 - 2 * p1)) * (25 * (1 - 2 * p1)) = p2 :=
      div_mul_cancel₀ _ (by positivity)
    calc (((w1 + 1 + lam) / 50 + (1 - w1 * bet - eps) * (p1 / (25 * (1 - 2 * p0))) +
            (1 - gam) * (p2 / (25 * (1 - 2 * p0))) + p2 / (25 * (1 - 2 * p1))) - 1 / 9) *
          (450 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * Q)
        = 9 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * (w1 * Q + Q + lam * Q) +
            18 * (1 - 2 * p1) * ((1 - w1 * bet - eps) * (p0 * Q)) *
              (p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
            18 * (1 - 2 * p1) * Q * ((1 - gam) * p0) *
              (p2 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
            18 * p0 * (1 - 2 * p0) * Q * (p2 / (25 * (1 - 2 * p1)) * (25 * (1 - 2 * p1))) -
            50 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * Q := by ring
      _ = 9 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * (2 * Q - 4 * p3 * (1 / 2 - p0 - p3) + 4 * p1 * p3) +
            18 * (1 - 2 * p1) * (p0 * Q - (1 / 2 - p1 - p3) * (Q - 4 * p3 * (1 / 2 - p0 - p3)) -
              p0 * (4 * p3 * (1 / 2 - p0 - p3))) * p1 +
            18 * (1 - 2 * p1) * Q * (p0 - (1 / 2 - p2 - p3)) * p2 +
            18 * p0 * (1 - 2 * p0) * Q * p2 -
            50 * p0 * (1 - 2 * p0) * (1 - 2 * p1) * Q := by
          rw [hw1Q, hlamQ, hc1', hd20, hc2', hd20', hd21]; ring
      _ = R_poly := by
        dsimp [Q, R_poly]
        exact case3_poly_id p0 p1 p2 p3 t1 t2 t3 t4 hp0_eq hp1_eq hp2_eq hp3_eq rfl
  rw [hfrac]
  exact div_nonneg hR_nn hden_val.le

private lemma four_color_case1_alg (p0 p1 p2 p3 e01 e02 e03 e12 e13 e23 : ℚ)
    (hp0_pos : 0 < p0) (hp1_pos : 0 < p1) (hp2_pos : 0 < p2) (hp3_nn : 0 ≤ p3)
    (hp0_lt : p0 < 1 / 2) (hp1_lt : p1 < 1 / 2)
    (hsum : p0 + p1 + p2 + p3 = 1)
    (hc1 : 1 / 2 ≤ p0 + p3) (hc2 : 1 / 2 ≤ p1 + p2)
    (hA01 : p1 < 25 * (1 - 2 * p0) * e01)
    (hA02 : p2 < 25 * (1 - 2 * p0) * e02)
    (hA03 : p3 < 25 * (1 - 2 * p0) * e03)
    (hA12 : p2 < 25 * (1 - 2 * p1) * e12)
    (hC130 : p0 < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03))
    (hC230 : p0 < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03)) :
    1 / 9 < e01 + e02 + e03 + e12 + e13 + e23 := by
  have hp3_eq : p3 = 1 / 2 - p0 := by linarith
  have hp2_eq : p2 = 1 / 2 - p1 := by linarith
  have h1m2p0 : 0 < 1 - 2 * p0 := by linarith
  have h1m2p1 : 0 < 1 - 2 * p1 := by linarith
  have he01_lb : p1 / (25 * (1 - 2 * p0)) < e01 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA01)
  have he02_lb : p2 / (25 * (1 - 2 * p0)) < e02 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA02)
  have he03_lb : p3 / (25 * (1 - 2 * p0)) < e03 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA03)
  have he12_lb : p2 / (25 * (1 - 2 * p1)) < e12 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p1))).mpr (by rw [mul_comm]; exact hA12)
  have hc130' : 1 / 50 - (1 / 2 - p1 - p3) / p0 * (e01 + e03) < e13 := by
    rw [sub_lt_iff_lt_add]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03) := hC130
      _ = 50 * p0 * e13 + 50 * ((1 / 2 - p1 - p3) / p0 * p0) * (e01 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e13 + (1 / 2 - p1 - p3) / p0 * (e01 + e03)) := by ring
  have hc230' : 1 / 50 - (1 / 2 - p2 - p3) / p0 * (e02 + e03) < e23 := by
    rw [sub_lt_iff_lt_add]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03) := hC230
      _ = 50 * p0 * e23 + 50 * ((1 / 2 - p2 - p3) / p0 * p0) * (e02 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e23 + (1 / 2 - p2 - p3) / p0 * (e02 + e03)) := by ring
  have hsub1 : (1 / 2 - p2) / p0 * (p1 / (25 * (1 - 2 * p0))) ≤ (1 / 2 - p2) / p0 * e01 :=
    mul_le_mul_of_nonneg_left he01_lb.le (div_nonneg (by linarith only [hp2_eq, hp1_pos]) hp0_pos.le)
  have hsub2 : (1 / 2 - p1) / p0 * (p2 / (25 * (1 - 2 * p0))) ≤ (1 / 2 - p1) / p0 * e02 :=
    mul_le_mul_of_nonneg_left he02_lb.le (div_nonneg (by linarith only [hp1_lt]) hp0_pos.le)
  have hsub3 : p3 / p0 * (p3 / (25 * (1 - 2 * p0))) ≤ p3 / p0 * e03 :=
    mul_le_mul_of_nonneg_left he03_lb.le (div_nonneg hp3_nn hp0_pos.le)
  have hsum_id : e01 + e02 + e03 + e12 + e13 + e23 >
      1 / 25 + (1 / 2 - p2) / p0 * e01 + (1 / 2 - p1) / p0 * e02 + p3 / p0 * e03 + e12 := by
    have hid1 : 1 - (1 / 2 - p1 - p3) / p0 = (1 / 2 - p2) / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hid2 : 1 - (1 / 2 - p2 - p3) / p0 = (1 / 2 - p1) / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hid3 : 1 - (1 / 2 - p1 - p3) / p0 - (1 / 2 - p2 - p3) / p0 = p3 / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne',
        div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hstep : e01 + e02 + e03 + e12 + e13 + e23 >
        1 / 25 + (1 - (1 / 2 - p1 - p3) / p0) * e01 + (1 - (1 / 2 - p2 - p3) / p0) * e02 +
        (1 - (1 / 2 - p1 - p3) / p0 - (1 / 2 - p2 - p3) / p0) * e03 + e12 := by linarith
    rw [hid3, hid1, hid2] at hstep; exact hstep
  have hval : 1 / 9 < 1 / 25 + (1 / 2 - p2) / p0 * (p1 / (25 * (1 - 2 * p0))) +
      (1 / 2 - p1) / p0 * (p2 / (25 * (1 - 2 * p0))) + p3 / p0 * (p3 / (25 * (1 - 2 * p0))) +
      p2 / (25 * (1 - 2 * p1)) := by
    rw [← sub_pos]
    have hfrac : 1 / 25 + (1 / 2 - p2) / p0 * (p1 / (25 * (1 - 2 * p0))) +
        (1 / 2 - p1) / p0 * (p2 / (25 * (1 - 2 * p0))) + p3 / p0 * (p3 / (25 * (1 - 2 * p0))) +
        p2 / (25 * (1 - 2 * p1)) - 1 / 9 =
        (2 * (64 * p0 ^ 2 - 41 * p0 + 36 * p1 ^ 2 - 18 * p1 + 9)) / (900 * p0 * (1 - 2 * p0)) := by
      rw [hp2_eq, hp3_eq]
      have h50 : (1 / 2 - p1) / (25 * (1 - 2 * p1)) = 1 / 50 := by
        rw [div_eq_iff (by positivity)]; ring
      rw [h50]
      rw [eq_div_iff (by positivity)]
      have hd0a : (1 / 2 - (1 / 2 - p1)) / p0 * p0 = 1 / 2 - (1 / 2 - p1) :=
        div_mul_cancel₀ _ hp0_pos.ne'
      have hd0b : (1 / 2 - p1) / p0 * p0 = 1 / 2 - p1 := div_mul_cancel₀ _ hp0_pos.ne'
      have hd0c : (1 / 2 - p0) / p0 * p0 = 1 / 2 - p0 := div_mul_cancel₀ _ hp0_pos.ne'
      have hd1 : p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p1 := div_mul_cancel₀ _ (by positivity)
      have hd2 : (1 / 2 - p1) / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = 1 / 2 - p1 :=
        div_mul_cancel₀ _ (by positivity)
      have hd3 : (1 / 2 - p0) / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = 1 / 2 - p0 :=
        div_mul_cancel₀ _ (by positivity)
      calc (1 / 25 + (1 / 2 - (1 / 2 - p1)) / p0 * (p1 / (25 * (1 - 2 * p0))) +
              (1 / 2 - p1) / p0 * ((1 / 2 - p1) / (25 * (1 - 2 * p0))) +
              (1 / 2 - p0) / p0 * ((1 / 2 - p0) / (25 * (1 - 2 * p0))) + 1 / 50 - 1 / 9) *
            (900 * p0 * (1 - 2 * p0))
          = (3 / 50 - 1 / 9) * (900 * p0 * (1 - 2 * p0)) +
              36 * ((1 / 2 - (1 / 2 - p1)) / p0 * p0) *
                (p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
              36 * ((1 / 2 - p1) / p0 * p0) *
                ((1 / 2 - p1) / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
              36 * ((1 / 2 - p0) / p0 * p0) *
                ((1 / 2 - p0) / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) := by ring
        _ = (3 / 50 - 1 / 9) * (900 * p0 * (1 - 2 * p0)) +
              36 * (1 / 2 - (1 / 2 - p1)) * p1 +
              36 * (1 / 2 - p1) * (1 / 2 - p1) +
              36 * (1 / 2 - p0) * (1 / 2 - p0) := by rw [hd0a, hd0b, hd0c, hd1, hd2, hd3]
        _ = 2 * (64 * p0 ^ 2 - 41 * p0 + 36 * p1 ^ 2 - 18 * p1 + 9) := by ring
    rw [hfrac]
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (8 * p0 - 41 / 16 : ℚ), sq_nonneg (6 * p1 - 3 / 2 : ℚ)]
  linarith

private lemma four_color_case2_alg (p0 p1 p2 p3 e01 e02 e03 e12 e13 e23 : ℚ)
    (hp0_pos : 0 < p0) (hp1_pos : 0 < p1) (hp2_pos : 0 < p2) (hp3_nn : 0 ≤ p3)
    (hp0_lt : p0 < 1 / 2)
    (hsum : p0 + p1 + p2 + p3 = 1)
    (hA01 : p1 < 25 * (1 - 2 * p0) * e01)
    (hA02 : p2 < 25 * (1 - 2 * p0) * e02)
    (hA03 : p3 < 25 * (1 - 2 * p0) * e03)
    (hC120 : p0 < 50 * p0 * e12 + 50 * (1 / 2 - p1 - p2) * (e01 + e02))
    (hC130 : p0 < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03))
    (hC230 : p0 < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03)) :
    1 / 9 < e01 + e02 + e03 + e12 + e13 + e23 := by
  have h1m2p0 : 0 < 1 - 2 * p0 := by linarith
  have he01_lb : p1 / (25 * (1 - 2 * p0)) < e01 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA01)
  have he02_lb : p2 / (25 * (1 - 2 * p0)) < e02 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA02)
  have he03_lb : p3 / (25 * (1 - 2 * p0)) < e03 :=
    (div_lt_iff₀ (by positivity : (0 : ℚ) < 25 * (1 - 2 * p0))).mpr (by rw [mul_comm]; exact hA03)
  have hc120' : 1 / 50 - (1 / 2 - p1 - p2) / p0 * (e01 + e02) < e12 := by
    rw [sub_lt_iff_lt_add]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e12 + 50 * (1 / 2 - p1 - p2) * (e01 + e02) := hC120
      _ = 50 * p0 * e12 + 50 * ((1 / 2 - p1 - p2) / p0 * p0) * (e01 + e02) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e12 + (1 / 2 - p1 - p2) / p0 * (e01 + e02)) := by ring
  have hc130' : 1 / 50 - (1 / 2 - p1 - p3) / p0 * (e01 + e03) < e13 := by
    rw [sub_lt_iff_lt_add]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03) := hC130
      _ = 50 * p0 * e13 + 50 * ((1 / 2 - p1 - p3) / p0 * p0) * (e01 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e13 + (1 / 2 - p1 - p3) / p0 * (e01 + e03)) := by ring
  have hc230' : 1 / 50 - (1 / 2 - p2 - p3) / p0 * (e02 + e03) < e23 := by
    rw [sub_lt_iff_lt_add]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℚ) ≤ 50 * p0)
    calc 50 * p0 * (1 / 50) = p0 := by ring
      _ < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03) := hC230
      _ = 50 * p0 * e23 + 50 * ((1 / 2 - p2 - p3) / p0 * p0) * (e02 + e03) := by
        rw [div_mul_cancel₀ _ hp0_pos.ne']
      _ = 50 * p0 * (e23 + (1 / 2 - p2 - p3) / p0 * (e02 + e03)) := by ring
  have hsum_id : e01 + e02 + e03 + e12 + e13 + e23 >
      3 / 50 + p1 / p0 * e01 + p2 / p0 * e02 + p3 / p0 * e03 := by
    have hid1 : 1 - (1 / 2 - p1 - p2) / p0 - (1 / 2 - p1 - p3) / p0 = p1 / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne',
        div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hid2 : 1 - (1 / 2 - p1 - p2) / p0 - (1 / 2 - p2 - p3) / p0 = p2 / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne',
        div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hid3 : 1 - (1 / 2 - p1 - p3) / p0 - (1 / 2 - p2 - p3) / p0 = p3 / p0 := by
      rw [eq_div_iff hp0_pos.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0_pos.ne',
        div_mul_cancel₀ _ hp0_pos.ne']; linarith
    have hstep : e01 + e02 + e03 + e12 + e13 + e23 >
        3 / 50 + (1 - (1 / 2 - p1 - p2) / p0 - (1 / 2 - p1 - p3) / p0) * e01 +
        (1 - (1 / 2 - p1 - p2) / p0 - (1 / 2 - p2 - p3) / p0) * e02 +
        (1 - (1 / 2 - p1 - p3) / p0 - (1 / 2 - p2 - p3) / p0) * e03 := by linarith
    rw [hid1, hid2, hid3] at hstep; exact hstep
  have hsub1 : p1 / p0 * (p1 / (25 * (1 - 2 * p0))) ≤ p1 / p0 * e01 :=
    mul_le_mul_of_nonneg_left he01_lb.le (div_nonneg hp1_pos.le hp0_pos.le)
  have hsub2 : p2 / p0 * (p2 / (25 * (1 - 2 * p0))) ≤ p2 / p0 * e02 :=
    mul_le_mul_of_nonneg_left he02_lb.le (div_nonneg hp2_pos.le hp0_pos.le)
  have hsub3 : p3 / p0 * (p3 / (25 * (1 - 2 * p0))) ≤ p3 / p0 * e03 :=
    mul_le_mul_of_nonneg_left he03_lb.le (div_nonneg hp3_nn hp0_pos.le)
  have hcs : (1 - p0) ^ 2 ≤ 3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) := by
    have hnn : 0 ≤ (p1 - p2) ^ 2 + (p1 - p3) ^ 2 + (p2 - p3) ^ 2 := by positivity
    nlinarith [hsum]
  have hcs_div : (1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) ≤
      p1 / p0 * (p1 / (25 * (1 - 2 * p0))) + p2 / p0 * (p2 / (25 * (1 - 2 * p0))) +
      p3 / p0 * (p3 / (25 * (1 - 2 * p0))) := by
    have hrew : p1 / p0 * (p1 / (25 * (1 - 2 * p0))) + p2 / p0 * (p2 / (25 * (1 - 2 * p0))) +
        p3 / p0 * (p3 / (25 * (1 - 2 * p0))) =
        (3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) / (75 * p0 * (1 - 2 * p0)) := by
      rw [eq_div_iff (by positivity)]
      have hd1 : p1 / p0 * p0 = p1 := div_mul_cancel₀ _ hp0_pos.ne'
      have hd2 : p2 / p0 * p0 = p2 := div_mul_cancel₀ _ hp0_pos.ne'
      have hd3 : p3 / p0 * p0 = p3 := div_mul_cancel₀ _ hp0_pos.ne'
      have he1 : p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p1 := div_mul_cancel₀ _ (by positivity)
      have he2 : p2 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p2 := div_mul_cancel₀ _ (by positivity)
      have he3 : p3 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0)) = p3 := div_mul_cancel₀ _ (by positivity)
      calc (p1 / p0 * (p1 / (25 * (1 - 2 * p0))) + p2 / p0 * (p2 / (25 * (1 - 2 * p0))) +
              p3 / p0 * (p3 / (25 * (1 - 2 * p0)))) * (75 * p0 * (1 - 2 * p0))
          = 3 * (p1 / p0 * p0) * (p1 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
              3 * (p2 / p0 * p0) * (p2 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) +
              3 * (p3 / p0 * p0) * (p3 / (25 * (1 - 2 * p0)) * (25 * (1 - 2 * p0))) := by ring
        _ = 3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) := by rw [hd1, hd2, hd3, he1, he2, he3]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  have hval : 1 / 9 < 3 / 50 + (1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) := by
    rw [← sub_pos]
    have hfrac : 3 / 50 + (1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) - 1 / 9 =
        (52 * p0 ^ 2 - 35 * p0 + 6) / (450 * p0 * (1 - 2 * p0)) := by
      rw [eq_div_iff (by positivity)]
      have hd : (1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) * (75 * p0 * (1 - 2 * p0)) = (1 - p0) ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      calc (3 / 50 + (1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) - 1 / 9) * (450 * p0 * (1 - 2 * p0))
          = (3 / 50 - 1 / 9) * (450 * p0 * (1 - 2 * p0)) +
              6 * ((1 - p0) ^ 2 / (75 * p0 * (1 - 2 * p0)) * (75 * p0 * (1 - 2 * p0))) := by ring
        _ = (3 / 50 - 1 / 9) * (450 * p0 * (1 - 2 * p0)) + 6 * (1 - p0) ^ 2 := by rw [hd]
        _ = 52 * p0 ^ 2 - 35 * p0 + 6 := by ring
    rw [hfrac]
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (104 * p0 - 35 : ℚ)]
  linarith

lemma four_colorable_density_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hc4 : G.Colorable 4) :
    Fintype.card V ^ 2 < 9 * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0; have h0' : n = 0 := by omega
    have h := hH ∅ (by simp [h0'])
    have he0 : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty] at h2; simp at h2; omega
    omega
  obtain ⟨c⟩ := hc4
  let Pf : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  obtain ⟨e4, he4⟩ := exists_sorted_equiv_fin 4 (fun i : Fin 4 => #(Pf i))
  let P : Fin 4 → Finset V := fun i => Pf (e4 i.rev)
  have hP_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvj
    simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Fin.rev_inj.mp (e4.injective (hvi.symm.trans hvj)))
  have hP_indep : ∀ i : Fin 4, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y := by
    intro i x hx y hy hadj
    simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact c.valid hadj (hx.trans hy.symm)
  have hP_iso : ∀ i : Fin 4, G.IsIndepSet (P i : Set V) := fun i x hx y hy _ =>
    hP_indep i x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  have hP_5 : ∀ i : Fin 4, 5 * #(P i) < 2 * n := fun i => by
    have := hα (P i : Set V) (hP_iso i)
    rwa [Set.ncard_coe_finset] at this
  have h10 : #(P 1) ≤ #(P 0) := he4 (1 : Fin 4).rev (0 : Fin 4).rev (by decide)
  have h21 : #(P 2) ≤ #(P 1) := he4 (2 : Fin 4).rev (1 : Fin 4).rev (by decide)
  have h32 : #(P 3) ≤ #(P 2) := he4 (3 : Fin 4).rev (2 : Fin 4).rev (by decide)
  let σ : Fin 4 ≃ Fin 4 := Fin.revPerm.trans e4
  have hsum : #(P 0) + #(P 1) + #(P 2) + #(P 3) = n := by
    have hpart : ∑ i : Fin 4, #(Pf i) = n := by
      simp_rw [Pf, Finset.card_filter]; rw [Finset.sum_comm]
      have : ∀ v : V, ∑ i : Fin 4, (if c v = i then 1 else 0) = 1 := fun v => by simp
      simp_rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; rfl
    have hsum_e : ∑ j : Fin 4, #(P j) = ∑ i : Fin 4, #(Pf i) :=
      Fintype.sum_equiv σ (fun j => #(P j)) (fun i => #(Pf i)) (fun _ => rfl)
    rw [Fin.sum_univ_four] at hsum_e
    omega
  have hP0_pos : 0 < #(P 0) := by omega
  have hP1_pos : 0 < #(P 1) := by have := hP_5 0; omega
  have hP2_pos : 0 < #(P 2) := by have := hP_5 0; have := hP_5 1; omega
  have he_sum : G.edgeSet.ncard =
      crossEdges G (P 0) (P 1) + crossEdges G (P 0) (P 2) + crossEdges G (P 0) (P 3) +
      crossEdges G (P 1) (P 2) + crossEdges G (P 1) (P 3) + crossEdges G (P 2) (P 3) := by
    have hU : P 0 ∪ (P 1 ∪ (P 2 ∪ P 3)) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have hv : v ∈ P (σ.symm (c v)) := by
        simp only [P, Pf, Finset.mem_filter, Finset.mem_univ, true_and]
        change c v = σ (σ.symm (c v))
        simp
      have h03 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases h03 (σ.symm (c v)) with h | h | h | h <;> rw [h] at hv <;> tauto
    have h2e : 2 * G.edgeSet.ncard = crossEdges G Finset.univ Finset.univ := (crossEdges_univ_eq G).symm
    have hd123 : Disjoint (P 1) (P 2 ∪ P 3) := Finset.disjoint_union_right.mpr ⟨hP_disj 1 2 (by decide), hP_disj 1 3 (by decide)⟩
    have hd0123 : Disjoint (P 0) (P 1 ∪ (P 2 ∪ P 3)) :=
      Finset.disjoint_union_right.mpr ⟨hP_disj 0 1 (by decide), Finset.disjoint_union_right.mpr ⟨hP_disj 0 2 (by decide), hP_disj 0 3 (by decide)⟩⟩
    rw [← hU, crossEdges_union_left G hd0123, crossEdges_union_left G hd123, crossEdges_union_left G (hP_disj 2 3 (by decide))] at h2e
    simp_rw [crossEdges_union_right G hd0123, crossEdges_union_right G hd123, crossEdges_union_right G (hP_disj 2 3 (by decide))] at h2e
    rw [crossEdges_eq_zero G (hP_indep 0), crossEdges_eq_zero G (hP_indep 1),
      crossEdges_eq_zero G (hP_indep 2), crossEdges_eq_zero G (hP_indep 3),
      crossEdges_symm G (P 1) (P 0), crossEdges_symm G (P 2) (P 0), crossEdges_symm G (P 3) (P 0),
      crossEdges_symm G (P 2) (P 1), crossEdges_symm G (P 3) (P 1), crossEdges_symm G (P 3) (P 2)] at h2e
    omega
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have hnq2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  let p0 : ℚ := (#(P 0) : ℚ) / n
  let p1 : ℚ := (#(P 1) : ℚ) / n
  let p2 : ℚ := (#(P 2) : ℚ) / n
  let p3 : ℚ := (#(P 3) : ℚ) / n
  let e01 : ℚ := (crossEdges G (P 0) (P 1) : ℚ) / n ^ 2
  let e02 : ℚ := (crossEdges G (P 0) (P 2) : ℚ) / n ^ 2
  let e03 : ℚ := (crossEdges G (P 0) (P 3) : ℚ) / n ^ 2
  let e12 : ℚ := (crossEdges G (P 1) (P 2) : ℚ) / n ^ 2
  let e13 : ℚ := (crossEdges G (P 1) (P 3) : ℚ) / n ^ 2
  let e23 : ℚ := (crossEdges G (P 2) (P 3) : ℚ) / n ^ 2
  have hp0_pos : 0 < p0 := div_pos (by exact_mod_cast hP0_pos) hnq_pos
  have hp1_pos : 0 < p1 := div_pos (by exact_mod_cast hP1_pos) hnq_pos
  have hp2_pos : 0 < p2 := div_pos (by exact_mod_cast hP2_pos) hnq_pos
  have hp3_nn : 0 ≤ p3 := div_nonneg (Nat.cast_nonneg _) hnq_pos.le
  have hp0_lt : p0 < 1 / 2 := by
    have : 5 * (#(P 0) : ℚ) < 2 * n := by exact_mod_cast hP_5 0
    dsimp [p0]; rw [div_lt_div_iff₀ hnq_pos (by norm_num)]; linarith
  have hp1_lt : p1 < 1 / 2 := by
    have : 5 * (#(P 1) : ℚ) < 2 * n := by exact_mod_cast hP_5 1
    dsimp [p1]; rw [div_lt_div_iff₀ hnq_pos (by norm_num)]; linarith
  have hp01_ge : p1 ≤ p0 := by dsimp [p0, p1]; rw [div_le_div_iff₀ hnq_pos hnq_pos]; exact_mod_cast (by nlinarith [h10])
  have hp12_ge : p2 ≤ p1 := by dsimp [p1, p2]; rw [div_le_div_iff₀ hnq_pos hnq_pos]; exact_mod_cast (by nlinarith [h21])
  have hp23_ge : p3 ≤ p2 := by dsimp [p2, p3]; rw [div_le_div_iff₀ hnq_pos hnq_pos]; exact_mod_cast (by nlinarith [h32])
  have hp_sum : p0 + p1 + p2 + p3 = 1 := by
    dsimp [p0, p1, p2, p3]; rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hnq_pos.ne']; exact_mod_cast hsum
  have he01_nn : 0 ≤ e01 := by positivity
  have he02_nn : 0 ≤ e02 := by positivity
  have he03_nn : 0 ≤ e03 := by positivity
  have he12_nn : 0 ≤ e12 := by positivity
  have he13_nn : 0 ≤ e13 := by positivity
  have he23_nn : 0 ≤ e23 := by positivity
  have hA01 : p1 < 25 * (1 - 2 * p0) * e01 :=
    scale_pair_rat hnq_pos (pair_floor_of_indep G hH (hP_disj 0 1 (by decide)) (hP_indep 0) (hP_indep 1) hP1_pos (by have := hP_5 0; omega) (by omega))
  have hA02 : p2 < 25 * (1 - 2 * p0) * e02 :=
    scale_pair_rat hnq_pos (pair_floor_of_indep G hH (hP_disj 0 2 (by decide)) (hP_indep 0) (hP_indep 2) hP2_pos (by have := hP_5 0; omega) (by omega))
  have hC130 : p0 < 50 * p0 * e13 + 50 * (1 / 2 - p1 - p3) * (e01 + e03) := by
    have h := triple_floor_of_indep G hH (hP_disj 1 3 (by decide)) (hP_disj 1 0 (by decide)) (hP_disj 3 0 (by decide))
      (hP_indep 1) (hP_indep 3) (hP_indep 0) hP0_pos (by omega) (by omega)
    rw [crossEdges_symm G (P 1) (P 0), crossEdges_symm G (P 3) (P 0)] at h
    exact scale_triple_rat hnq_pos h
  have hC230 : p0 < 50 * p0 * e23 + 50 * (1 / 2 - p2 - p3) * (e02 + e03) := by
    have h := triple_floor_of_indep G hH (hP_disj 2 3 (by decide)) (hP_disj 2 0 (by decide)) (hP_disj 3 0 (by decide))
      (hP_indep 2) (hP_indep 3) (hP_indep 0) hP0_pos (by omega) (by omega)
    rw [crossEdges_symm G (P 2) (P 0), crossEdges_symm G (P 3) (P 0)] at h
    exact scale_triple_rat hnq_pos h
  have he_sum_q : (G.edgeSet.ncard : ℚ) / n ^ 2 = e01 + e02 + e03 + e12 + e13 + e23 := by
    dsimp [e01, e02, e03, e12, e13, e23]
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
    congr 1; exact_mod_cast he_sum
  suffices hgt : 1 / 9 < e01 + e02 + e03 + e12 + e13 + e23 by
    rw [← he_sum_q] at hgt
    have hmul := mul_lt_mul_of_pos_right hgt hnq2_pos
    have h9 : (1 / 9 : ℚ) * (n : ℚ) ^ 2 < ((G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2) * (n : ℚ) ^ 2 := hmul
    have hc : ((G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2) * (n : ℚ) ^ 2 = (G.edgeSet.ncard : ℚ) := by
      field_simp [hnq_pos.ne']
    rw [hc] at h9
    have hq9 : (n : ℚ) ^ 2 < 9 * (G.edgeSet.ncard : ℚ) := by linarith
    exact_mod_cast hq9
  by_cases hc1 : 1 / 2 ≤ p0 + p3
  · have h03_cov : n ≤ 2 * (#(P 0) + #(P 3)) := by
      have hc1' : (n : ℚ) / 2 ≤ (#(P 0) : ℚ) + (#(P 3) : ℚ) := by
        dsimp [p0, p3] at hc1; rw [← add_div, le_div_iff₀ hnq_pos] at hc1; linarith
      exact_mod_cast (by linarith : (n : ℚ) ≤ 2 * ((#(P 0) : ℚ) + (#(P 3) : ℚ)))
    have hP3_pos : 0 < #(P 3) := by have := hP_5 0; omega
    have hA03 : p3 < 25 * (1 - 2 * p0) * e03 :=
      scale_pair_rat hnq_pos (pair_floor_of_indep G hH (hP_disj 0 3 (by decide)) (hP_indep 0) (hP_indep 3) hP3_pos (by have := hP_5 0; omega) h03_cov)
    by_cases hc2 : 1 / 2 ≤ p1 + p2
    · have h12_cov : n ≤ 2 * (#(P 1) + #(P 2)) := by
        have hc2' : (n : ℚ) / 2 ≤ (#(P 1) : ℚ) + (#(P 2) : ℚ) := by
          dsimp [p1, p2] at hc2; rw [← add_div, le_div_iff₀ hnq_pos] at hc2; linarith
        exact_mod_cast (by linarith : (n : ℚ) ≤ 2 * ((#(P 1) : ℚ) + (#(P 2) : ℚ)))
      have hA12 : p2 < 25 * (1 - 2 * p1) * e12 :=
        scale_pair_rat hnq_pos (pair_floor_of_indep G hH (hP_disj 1 2 (by decide)) (hP_indep 1) (hP_indep 2) hP2_pos (by have := hP_5 1; omega) h12_cov)
      exact four_color_case1_alg p0 p1 p2 p3 e01 e02 e03 e12 e13 e23
        hp0_pos hp1_pos hp2_pos hp3_nn hp0_lt hp1_lt hp_sum hc1 hc2 hA01 hA02 hA03 hA12 hC130 hC230
    · push Not at hc2
      have hC120 : p0 < 50 * p0 * e12 + 50 * (1 / 2 - p1 - p2) * (e01 + e02) := by
        have h := triple_floor_of_indep G hH (hP_disj 1 2 (by decide)) (hP_disj 1 0 (by decide)) (hP_disj 2 0 (by decide))
          (hP_indep 1) (hP_indep 2) (hP_indep 0) hP0_pos (by
            have : (#(P 1) : ℚ) + (#(P 2) : ℚ) < (n : ℚ) / 2 := by
              dsimp [p1, p2] at hc2; rw [← add_div, div_lt_iff₀ hnq_pos] at hc2; linarith
            exact_mod_cast (by linarith : (2 : ℚ) * ((#(P 1) : ℚ) + (#(P 2) : ℚ)) ≤ (n : ℚ))) (by omega)
        rw [crossEdges_symm G (P 1) (P 0), crossEdges_symm G (P 2) (P 0)] at h
        exact scale_triple_rat hnq_pos h
      exact four_color_case2_alg p0 p1 p2 p3 e01 e02 e03 e12 e13 e23
        hp0_pos hp1_pos hp2_pos hp3_nn hp0_lt hp_sum hA01 hA02 hA03 hC120 hC130 hC230
  · push Not at hc1
    have hc2 : 1 / 2 ≤ p1 + p2 := by linarith
    have hA12 : p2 < 25 * (1 - 2 * p1) * e12 := by
      have hcov12 : n ≤ 2 * (#(P 1) + #(P 2)) := by
        have hc2' : (n : ℚ) / 2 ≤ (#(P 1) : ℚ) + (#(P 2) : ℚ) := by
          dsimp [p1, p2] at hc2; rw [← add_div, le_div_iff₀ hnq_pos] at hc2; linarith
        exact_mod_cast (by linarith : (n : ℚ) ≤ 2 * ((#(P 1) : ℚ) + (#(P 2) : ℚ)))
      exact scale_pair_rat hnq_pos (pair_floor_of_indep G hH (hP_disj 1 2 (by decide)) (hP_indep 1) (hP_indep 2) hP2_pos (by have := hP_5 1; omega) hcov12)
    have hC031 : p3 = 0 ∨ p1 < 50 * p1 * e03 + 50 * (1 / 2 - p0 - p3) * (e01 + e13) := by
      by_cases hp3z : #(P 3) = 0
      · left; dsimp [p3]; simp [hp3z]
      · right
        have hP3_pos : 0 < #(P 3) := Nat.pos_of_ne_zero hp3z
        have h03_le : 2 * (#(P 0) + #(P 3)) ≤ n := by
          have hc1' : (#(P 0) : ℚ) + (#(P 3) : ℚ) < (n : ℚ) / 2 := by
            dsimp [p0, p3] at hc1; rw [← add_div, div_lt_iff₀ hnq_pos] at hc1; linarith
          exact_mod_cast (by linarith : 2 * ((#(P 0) : ℚ) + (#(P 3) : ℚ)) ≤ (n : ℚ))
        have h := triple_floor_of_indep G hH (hP_disj 0 3 (by decide)) (hP_disj 0 1 (by decide)) (hP_disj 3 1 (by decide))
          (hP_indep 0) (hP_indep 3) (hP_indep 1) hP1_pos h03_le (by omega)
        rw [crossEdges_symm G (P 3) (P 1)] at h
        exact scale_triple_rat hnq_pos h
    exact four_color_case3_alg p0 p1 p2 p3 e01 e02 e03 e12 e13 e23
      hp0_pos hp1_pos hp3_nn hp0_lt hp1_lt hp12_ge hp01_ge hp23_ge hp_sum hc1 hc2
      he01_nn he02_nn he03_nn he12_nn he13_nn he23_nn hA01 hA02 hA12 hC130 hC230 hC031

end ChromaticFloors


/- ## Section 7: Main reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 V _ G hTF hn12 h934 hhigh hmom _ hnoC5 hAnd3 _ hCaseA
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => five_mul_indep_lt_two_mul_card G hTF hH I hI
  by_cases h14 : ∀ v : V, 5 * Fintype.card V ≤ 14 * (G.neighborSet v).ncard
  · have h3col : G.Colorable 3 := Erdos128R2H1.colorable_three_of_fourteen_fifths G hTF h14
    have hgt3 : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard := by
      intro v; have hv := h14 v; omega
    exact not_colorable_three_of_gt_third G hTF hH hgt3 h3col
  · push Not at h14
    by_cases hgt3 : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard
    · obtain ⟨V', hV1, hV2⟩ := h1 V G hTF hn12 h934 hhigh hα hgt3 h14
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · push Not at hgt3
      have h13 : ∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V := hgt3
      obtain ⟨u0, w0, huw0, hnuw0, hcov0, _, _, _⟩ := hCaseA
      have hcomp : ∀ I : Set V, G.IsIndepSet I →
          2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard :=
        fun I hI => indep_complement_edge_bound G hH hα I hI
      have hcoup : ∀ I : Set V, G.IsIndepSet I →
          2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
            25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard :=
        fun I hI => indep_density_coupling G hH hα I hI
      have hC4 := exists_C4_of_caseA G hTF hn12 hH hα u0 w0 huw0 hnuw0 hcov0
      obtain ⟨c5, hc5_inj, hc5_adj⟩ := exists_C5_of_caseA G hTF hH hα u0 w0 hcov0
      have hC5 : ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) :=
        ⟨c5, hc5_inj, hc5_adj⟩
      have h2K2 := exists_induced_2K2_of_C5 G hTF hnoC5 c5 hc5_inj hc5_adj
      have h10e : Fintype.card V ^ 2 < 10 * G.edgeSet.ncard :=
        (caseA_four_part_cuts G hTF hH hα u0 w0 huw0 hnuw0 hcov0).2.2.2.2.1
      have hwit : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
          Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard :=
        ⟨u0, w0, huw0, hnuw0, hcov0⟩
      have hall_pairs : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
          Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
          let n := Fintype.card V
          let A := G.neighborSet u \ G.neighborSet w
          let B := G.neighborSet w \ G.neighborSet u
          50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
          B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
          A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
        intro u w huw hnuw hcov
        obtain ⟨hC, hAB1, hAB2, _, _, _, _⟩ :=
          caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
        exact ⟨hC, hAB1, hAB2⟩
      by_cases h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
      · have hno4 : ¬ G.Colorable 4 := fun hc4 => by
          have := four_colorable_density_floor G hH hα hc4; omega
        have h347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V :=
          fun I hI => low_density_indep_347 (by omega) h9e (hα I hI) (hcoup I hI)
        have hall1 : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
            Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
            let n := Fintype.card V
            let A := G.neighborSet u \ G.neighborSet w
            let B := G.neighborSet w \ G.neighborSet u
            50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
            1000 * (G.neighborSet u ∪ G.neighborSet w).ncard < 612 * n ∧
            ¬ (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2 ∧
            B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
            A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
          intro u w huw hnuw hcov
          obtain ⟨hC, hAB1, hAB2, _, _, hlin, hquad⟩ :=
            caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
          have hUR : (G.neighborSet u ∪ G.neighborSet w).ncard +
              (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = Fintype.card V := by
            rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
              Nat.card_eq_fintype_card]
          have hRpos : 0 < (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard := by
            have hdu := deg_lt_two_fifths_of_alpha G hTF hα u
            have hdw := deg_lt_two_fifths_of_alpha G hTF hα w
            have hle := Set.ncard_union_le (G.neighborSet u) (G.neighborSet w)
            omega
          have h612 := low_density_union_612 (by omega) h9e hUR hRpos hlin hquad
          have hRbip : ¬ (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2 :=
            fun hb => hno4 (caseA_R_bipartite_colorable4 G hTF u w hb)
          exact ⟨hC, h612, hRbip, hAB1, hAB2⟩
        obtain ⟨V', hV1, hV2⟩ :=
          h2 V G hTF hn12 h10e h9e hmom h347 hcomp hno4 hnoC5 hAnd3 h13 hC4 hC5 h2K2 hwit hall1
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      · push Not at h9e
        by_cases hc3 : G.Colorable 3
        · have h12e : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard :=
            three_colorable_density_floor G hTF hH hα hc3
          obtain ⟨V', hV1, hV2⟩ :=
            h3 V G hTF hn12 h12e hhigh hmom hα hcomp hcoup hc3 hnoC5 hAnd3 h13 hC4 hC5 h2K2 hwit hall_pairs
          exact absurd hV2 (not_le.mpr (hH V' hV1))
        · have hall3 : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
              Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
              let n := Fintype.card V
              let A := G.neighborSet u \ G.neighborSet w
              let B := G.neighborSet w \ G.neighborSet u
              50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
              0 < (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard ∧
              B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
              A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
            intro u w huw hnuw hcov
            obtain ⟨hC, hAB1, hAB2⟩ := hall_pairs u w huw hnuw hcov
            have hRpos : 0 < (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
              by_contra h0
              have heq0 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard = 0 := by omega
              exact hc3 (caseA_R_edgeless_colorable3 G hTF u w heq0)
            exact ⟨hC, hRpos, hAB1, hAB2⟩
          obtain ⟨V', hV1, hV2⟩ :=
            h4 V G hTF hn12 h9e hhigh hmom hα hcomp hcoup hc3 hnoC5 hAnd3 h13 hC4 hC5 h2K2 hwit hall3
          exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1
