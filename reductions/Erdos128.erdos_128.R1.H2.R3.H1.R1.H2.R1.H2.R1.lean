import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1
import Mathlib


-- Reduction Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    (∀ v : V, 5 * Fintype.card V ≤ 14 * (G.neighborSet v).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    False

def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    G.CliqueFree 3 → 12 ≤ n → 934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 14 * deg v < 5 * n) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      n ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard * (n / 2 - deg u) ∧
      n ^ 2 < 50 * (G.neighborSet w \ G.neighborSet u).ncard * (n / 2 - deg w) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n) →
    ∀ S : Finset V, S.card = n / 2 → n ^ 2 < 25 * E S →
    n * E S ≤ S.card * e →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card → 25 * (E A + 6 * p) ≤ n ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

def H3 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    G.CliqueFree 3 → 12 ≤ n → 934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (0 < ∑ v : V, ((3 * deg v : ℤ) - n) * ((2 * deg v : ℤ) - n)) →
    (∃ v : V, 3 * deg v < n) →
    ∀ S : Finset V, S.card = n / 2 → n ^ 2 < 25 * E S →
    n * E S ≤ S.card * e →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card → 25 * (E A + 6 * p) ≤ n ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

namespace Erdos128R2Excerpt
open Finset SimpleGraph

section CoreLemmas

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

lemma neighborhood_avg_ineq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    let n : ℤ := Fintype.card V
    let k : ℤ := (Fintype.card V / 2 : ℕ)
    let m : ℤ := G.edgeSet.ncard
    let T0 : ℤ := (Fintype.card V ^ 2 / 50 + 1 : ℕ)
    T0 * (n ^ 2 * (n - 1) * (n - 2) - 2 * n * (2 * n - 3) * m + 4 * m ^ 2) +
      (k - 1) * (k - 2) * (4 * m ^ 2) ≤ (k - 1) * (k - 2) * n ^ 2 * m := by
  classical
  set nN := Fintype.card V
  set kN := nN / 2
  set mN := G.edgeSet.ncard
  set T0N := nN ^ 2 / 50 + 1
  have hn6 : 6 ≤ nN := six_le_card G hTF hH
  have hk3 : 3 ≤ kN := by omega
  have hdeg_lt : ∀ v : V, G.degree v < kN := by
    intro v
    have h5 := five_mul_deg_lt_two_mul_card G hTF hH v
    have hdeq : G.degree v = (G.neighborSet v).ncard := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
    omega
  have hm_eq : 2 * mN = ∑ v : V, G.degree v := by
    have h1 : mN = #G.edgeFinset := by
      show G.edgeSet.ncard = #G.edgeFinset
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  -- Per-vertex inequality
  have hper_v : ∀ v : V,
      T0N * (nN - 1 - G.degree v) * (nN - 2 - G.degree v) +
        (kN - 1) * (kN - 2) * (∑ x ∈ G.neighborFinset v, G.degree x) ≤
      (kN - 1) * (kN - 2) * mN := by
    intro v
    let Nv : Finset V := G.neighborFinset v
    let Mv : Finset V := (Finset.univ.erase v) \ Nv
    have hv_not_Nv : v ∉ Nv := by simp [Nv]
    have hNv_sub : Nv ⊆ Finset.univ.erase v := by
      intro x hx
      have hadj : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ _⟩
    have hMv_card : #Mv = nN - 1 - G.degree v := by
      have h1 : #Mv + #Nv = #(Finset.univ.erase v) := Finset.card_sdiff_add_card_eq_card hNv_sub
      have h2 : #(Finset.univ.erase v) = nN - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have h3 : #Nv = G.degree v := rfl
      omega
    have hdv_lt : G.degree v < kN := hdeg_lt v
    have hMv_ge : kN ≤ #Mv := by omega
    have hdisj_vM : Disjoint ({v} : Finset V) Mv := by
      rw [Finset.disjoint_singleton_left]
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hv_indep : ∀ x ∈ ({v} : Finset V), ∀ y ∈ ({v} : Finset V), ¬ G.Adj x y := by
      rintro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact G.loopless.irrefl v
    have havg := avg_indep_union_ge G hdisj_vM hv_indep (r := kN - 1) (T := 2 * T0N)
      (by omega) (by omega) (by omega) (by
        intro S hS
        have hScard : #({v} ∪ S) = kN := by
          rw [Finset.card_union_of_disjoint (hdisj_vM.mono_right (Finset.mem_powersetCard.mp hS).1),
            Finset.card_singleton, (Finset.mem_powersetCard.mp hS).2]
          omega
        have h50 := hH (({v} ∪ S : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
        omega)
    have hzero_v : ∑ w ∈ Mv, #(({v} : Finset V).filter (G.Adj w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      intro hadj
      exact (Finset.mem_sdiff.mp hw).2 ((SimpleGraph.mem_neighborFinset G v w).mpr hadj.symm)
    rw [hzero_v, mul_zero, zero_add] at havg
    -- Exact triangle-free identity: ∑ u ∈ Mv, #(Mv.filter (G.Adj u)) + 2 * ∑ x ∈ Nv, deg x = 2 * mN
    have htf_id : ∑ u ∈ Mv, #(Mv.filter (G.Adj u)) + 2 * ∑ x ∈ Nv, G.degree x = 2 * mN := by
      have hpart_univ : Finset.univ = insert v (Nv ∪ Mv) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Mv, Finset.mem_sdiff,
          Finset.mem_erase, true_iff]
        by_cases hxv : x = v
        · exact Or.inl hxv
        · by_cases hxN : x ∈ Nv
          · exact Or.inr (Or.inl hxN)
          · exact Or.inr (Or.inr ⟨⟨hxv, trivial⟩, hxN⟩)
      have hdisj_NM : Disjoint Nv Mv := Finset.disjoint_sdiff
      have hv_not_NM : v ∉ Nv ∪ Mv := by
        simp only [Finset.mem_union, not_or]
        exact ⟨hv_not_Nv, fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl⟩
      have hsum_all : 2 * mN = G.degree v + (∑ x ∈ Nv, G.degree x) + (∑ u ∈ Mv, G.degree u) := by
        rw [hm_eq, hpart_univ, Finset.sum_insert hv_not_NM, Finset.sum_union hdisj_NM]
        omega
      have hdeg_M : ∀ u ∈ Mv, G.degree u = #(Nv.filter (G.Adj u)) + #(Mv.filter (G.Adj u)) := by
        intro u hu
        have hnuv : ¬ G.Adj u v := fun hadj =>
          (Finset.mem_sdiff.mp hu).2 ((SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm)
        have heq : G.neighborFinset u = Nv.filter (G.Adj u) ∪ Mv.filter (G.Adj u) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
            Mv, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hadj
            by_cases hwN : w ∈ Nv
            · exact Or.inl ⟨hwN, hadj⟩
            · exact Or.inr ⟨⟨fun h => hnuv (h ▸ hadj), hwN⟩, hadj⟩
          · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
        rw [SimpleGraph.degree, heq, Finset.card_union_of_disjoint
          (hdisj_NM.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hswap : ∑ u ∈ Mv, #(Nv.filter (G.Adj u)) = ∑ x ∈ Nv, #(Mv.filter (G.Adj x)) := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro u _
        simp [G.adj_comm]
      have hdeg_N : ∀ x ∈ Nv, G.degree x = 1 + #(Mv.filter (G.Adj x)) := by
        intro x hx
        have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
        have hxv : G.Adj x v := hvx.symm
        have heq : G.neighborFinset x = insert v (Mv.filter (G.Adj x)) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter,
            Mv, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hadj
            by_cases hwv : w = v
            · exact Or.inl hwv
            · refine Or.inr ⟨⟨hwv, ?_⟩, hadj⟩
              intro hwN
              exact not_adj_of_cliqueFree_three hTF hvx hadj ((SimpleGraph.mem_neighborFinset G v w).mp hwN)
          · rintro (rfl | ⟨_, hadj⟩)
            · exact hxv
            · exact hadj
        have hv_not : v ∉ Mv.filter (G.Adj x) := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl
        rw [SimpleGraph.degree, heq, Finset.card_insert_of_notMem hv_not]
        omega
      have hsum_N : ∑ x ∈ Nv, G.degree x = G.degree v + ∑ x ∈ Nv, #(Mv.filter (G.Adj x)) := by
        calc ∑ x ∈ Nv, G.degree x
            = ∑ x ∈ Nv, (1 + #(Mv.filter (G.Adj x))) := Finset.sum_congr rfl hdeg_N
          _ = ∑ _x ∈ Nv, 1 + ∑ x ∈ Nv, #(Mv.filter (G.Adj x)) := Finset.sum_add_distrib
          _ = G.degree v + ∑ x ∈ Nv, #(Mv.filter (G.Adj x)) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
      have hsum_M : ∑ u ∈ Mv, G.degree u =
          (∑ x ∈ Nv, #(Mv.filter (G.Adj x))) + ∑ u ∈ Mv, #(Mv.filter (G.Adj u)) := by
        rw [Finset.sum_congr rfl hdeg_M, Finset.sum_add_distrib, hswap]
      omega
    have hMv_sub1 : #Mv - 1 = nN - 2 - G.degree v := by omega
    rw [hMv_sub1, hMv_card, show kN - 1 - 1 = kN - 2 by omega] at havg
    have hmul_id : (kN - 1) * (kN - 2) * (∑ u ∈ Mv, #(Mv.filter (G.Adj u))) +
        2 * ((kN - 1) * (kN - 2) * (∑ x ∈ Nv, G.degree x)) =
        2 * ((kN - 1) * (kN - 2) * mN) := by
      have := congrArg (fun t => (kN - 1) * (kN - 2) * t) htf_id
      linarith
    have hstep : 2 * (T0N * (nN - 1 - G.degree v) * (nN - 2 - G.degree v) +
        (kN - 1) * (kN - 2) * (∑ x ∈ Nv, G.degree x)) ≤ 2 * ((kN - 1) * (kN - 2) * mN) := by
      linarith
    have hstep' : T0N * (nN - 1 - G.degree v) * (nN - 2 - G.degree v) +
        (kN - 1) * (kN - 2) * (∑ x ∈ Nv, G.degree x) ≤ (kN - 1) * (kN - 2) * mN := by omega
    exact hstep'
  -- Sum hper_v over all v : V and apply Cauchy-Schwarz
  have hsum_v : ∑ v : V, (T0N * (nN - 1 - G.degree v) * (nN - 2 - G.degree v) +
        (kN - 1) * (kN - 2) * (∑ x ∈ G.neighborFinset v, G.degree x)) ≤
      ∑ _v : V, (kN - 1) * (kN - 2) * mN :=
    Finset.sum_le_sum (fun v _ => hper_v v)
  have hsum_deg_sq : ∑ v : V, ∑ x ∈ G.neighborFinset v, G.degree x = ∑ x : V, G.degree x ^ 2 := by
    have h1 : ∀ v : V, ∑ x ∈ G.neighborFinset v, G.degree x =
        ∑ x : V, if G.Adj v x then G.degree x else 0 := by
      intro v
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hf : #(Finset.univ.filter (fun v => G.Adj v x)) = G.degree x := by
      rw [SimpleGraph.degree]
      congr 1
      ext v
      simp [G.adj_comm]
    rw [hf, sq]
  have hsum_v' : T0N * (∑ v : V, (nN - 1 - G.degree v) * (nN - 2 - G.degree v)) +
      (kN - 1) * (kN - 2) * (∑ x : V, G.degree x ^ 2) ≤ nN * ((kN - 1) * (kN - 2) * mN) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg_sq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_v
    have hpull : ∑ v : V, T0N * (nN - 1 - G.degree v) * (nN - 2 - G.degree v) =
        T0N * ∑ v : V, (nN - 1 - G.degree v) * (nN - 2 - G.degree v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _; ring
    rw [hpull] at hsum_v
    exact hsum_v
  -- Cast to ℤ cleanly
  have hsum_d_z : ∑ v : V, (G.degree v : ℤ) = 2 * (mN : ℤ) := by
    have : ((∑ v : V, G.degree v : ℕ) : ℤ) = ((2 * mN : ℕ) : ℤ) := congrArg Nat.cast hm_eq.symm
    simpa using this
  have hhk3 : (3 : ℤ) ≤ (kN : ℤ) := by exact_mod_cast hk3
  set n : ℤ := (nN : ℤ)
  set k : ℤ := (kN : ℤ)
  set m : ℤ := (mN : ℤ)
  set T0 : ℤ := (T0N : ℤ)
  set S2 : ℤ := ((∑ x : V, G.degree x ^ 2 : ℕ) : ℤ)
  have hS2_eq : S2 = ∑ x : V, (G.degree x : ℤ) ^ 2 := by simp [S2]
  have hsum_M_z : ((∑ v : V, (nN - 1 - G.degree v) * (nN - 2 - G.degree v) : ℕ) : ℤ) =
      n * (n - 1) * (n - 2) - 2 * (2 * n - 3) * m + S2 := by
    have hterm : ∀ v : V, (((nN - 1 - G.degree v) * (nN - 2 - G.degree v) : ℕ) : ℤ) =
        (n - 1) * (n - 2) - (2 * n - 3) * (G.degree v : ℤ) + (G.degree v : ℤ) ^ 2 := by
      intro v
      have hd := hdeg_lt v
      push_cast [Nat.cast_sub (show G.degree v ≤ nN - 1 by omega),
        Nat.cast_sub (show G.degree v ≤ nN - 2 by omega),
        Nat.cast_sub (show 1 ≤ nN by omega),
        Nat.cast_sub (show 2 ≤ nN by omega)]
      ring
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun v _ => hterm v),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← hS2_eq, hsum_d_z]
    ring
  have hsum_z : T0 * (n * (n - 1) * (n - 2) - 2 * (2 * n - 3) * m + S2) +
      (k - 1) * (k - 2) * S2 ≤ n * ((k - 1) * (k - 2) * m) := by
    have hcast : ((T0N * ∑ v : V, (nN - 1 - G.degree v) * (nN - 2 - G.degree v) +
        (kN - 1) * (kN - 2) * ∑ x : V, G.degree x ^ 2 : ℕ) : ℤ) ≤
        ((nN * ((kN - 1) * (kN - 2) * mN) : ℕ) : ℤ) := Nat.cast_le.mpr hsum_v'
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hsum_M_z] at hcast
    simpa [n, k, m, T0, S2] using hcast
  -- Cauchy-Schwarz: (2 * m)^2 ≤ n * S2
  have hCS : 4 * m ^ 2 ≤ n * S2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v => (G.degree v : ℤ))
    rw [hsum_d_z, Finset.card_univ, ← hS2_eq] at hcs
    linarith
  have hn_pos : 0 ≤ n := Nat.cast_nonneg nN
  have hmul_n := mul_le_mul_of_nonneg_left hsum_z hn_pos
  have hcoeff_nonneg : 0 ≤ T0 + (k - 1) * (k - 2) := by
    have : 0 ≤ T0 := Nat.cast_nonneg T0N
    nlinarith
  have hcs_mul := mul_le_mul_of_nonneg_left hCS hcoeff_nonneg
  linarith

lemma induce_edgeSet_ncard_sdiff_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S J : Finset V}
    (hJS : J ⊆ S) (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    (G.induce ((S \ J : Finset V) : Set V)).edgeSet.ncard + ∑ w ∈ J, #(S.filter (G.Adj w)) =
      (G.induce (S : Set V)).edgeSet.ncard := by
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  have hdisj : Disjoint J (S \ J) := Finset.disjoint_sdiff
  have h2S := two_mul_induce_edgeSet_ncard G S
  have h2R := two_mul_induce_edgeSet_ncard G (S \ J)
  have hsum := sum_adj_union_indep G hdisj hJ
  rw [hunion] at hsum
  have hcross : ∑ w ∈ S \ J, #(J.filter (G.Adj w)) = ∑ w ∈ J, #(S.filter (G.Adj w)) := by
    have h1 : ∑ w ∈ S \ J, #(J.filter (G.Adj w)) = ∑ x ∈ J, #((S \ J).filter (G.Adj x)) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro w _; simp [G.adj_comm]
    rw [h1]
    apply Finset.sum_congr rfl; intro x hx
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hyS, _⟩, hadj⟩ => ⟨hyS, hadj⟩, fun ⟨hyS, hadj⟩ => ⟨⟨hyS, fun hyJ => hJ x hx y hyJ hadj⟩, hadj⟩⟩
  omega

lemma exists_indep_three_of_six_le {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) {A : Finset V} (hA : 6 ≤ #A) :
    ∃ J : Finset V, J ⊆ A ∧ #J = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  let Nv := (A.erase v).filter (G.Adj v)
  let Mv := (A.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : #Nv + #Mv = #A - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
  by_cases hN3 : 3 ≤ #Nv
  · obtain ⟨J, hJN, hJ3⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨J, hJN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hJ3, ?_⟩
    intro x hx y hy
    exact filter_adj_indep hTF (A.erase v) v x (hJN hx) y (hJN hy)
  · have hM3 : 3 ≤ #Mv := by omega
    obtain ⟨T, hTM, hT3⟩ := Finset.exists_subset_card_eq hM3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hnon : ¬ G.Adj a b ∨ ¬ G.Adj b c ∨ ¬ G.Adj a c := by
      by_contra hall
      push Not at hall
      exact not_adj_of_cliqueFree_three hTF hall.1 hall.2.1 hall.2.2
    have hv_not : ∀ x ∈ ({a, b, c} : Finset V), x ≠ v ∧ ¬ G.Adj v x := by
      intro x hx
      have hxM := Finset.mem_filter.mp (hTM hx)
      exact ⟨(Finset.mem_erase.mp hxM.1).1, hxM.2⟩
    have hpair_ext : ∀ p q : V, p ∈ ({a, b, c} : Finset V) → q ∈ ({a, b, c} : Finset V) →
        p ≠ q → ¬ G.Adj p q → ∃ J : Finset V, J ⊆ A ∧ #J = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      intro p q hp hq hpq hnpq
      refine ⟨{v, p, q}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact Finset.erase_subset _ _ (Finset.mem_filter.mp (hTM hp)).1
        · exact Finset.erase_subset _ _ (Finset.mem_filter.mp (hTM hq)).1
      · have hvp := (hv_not p hp).1.symm
        have hvq := (hv_not q hq).1.symm
        rw [Finset.card_insert_of_notMem (by simp [hvp, hvq]), Finset.card_pair hpq]
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hxe | hxe | hxe <;> rcases hy with hye | hye | hye <;> rw [hxe, hye]
        · exact G.loopless.irrefl _
        · exact (hv_not p hp).2
        · exact (hv_not q hq).2
        · exact fun h => (hv_not p hp).2 h.symm
        · exact G.loopless.irrefl _
        · exact hnpq
        · exact fun h => (hv_not q hq).2 h.symm
        · exact fun h => hnpq h.symm
        · exact G.loopless.irrefl _
    rcases hnon with h1 | h2 | h3
    · exact hpair_ext a b (by simp) (by simp) hab h1
    · exact hpair_ext b c (by simp) (by simp) hbc h2
    · exact hpair_ext a c (by simp) (by simp) hac h3

theorem twelve_le_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    12 ≤ Fintype.card V := by
  classical
  have hn6 := six_le_card G hTF hH
  have hineq := neighborhood_avg_ineq G hTF hH
  by_contra hlt
  push Not at hlt
  -- Eliminate n = 6, 7, 9, 11 directly by negative discriminant in hineq,
  -- n = 10 by R(3, 4) = 9 + Theorem A (5*4 < 20 false), and n = 8 by R(3, 3) = 6!
  have hn_cases : Fintype.card V = 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 8 ∨
      Fintype.card V = 9 ∨ Fintype.card V = 10 ∨ Fintype.card V = 11 := by omega
  rcases hn_cases with hn | hn | hn | hn | hn | hn
  · simp only [hn] at hineq; norm_num at hineq; nlinarith [sq_nonneg ((G.edgeSet.ncard : ℤ) - 10)]
  · simp only [hn] at hineq; norm_num at hineq; nlinarith [sq_nonneg ((G.edgeSet.ncard : ℤ) - 10)]
  · -- n = 8: pick independent set I of size 3 via R(3, 3) = 6
    obtain ⟨I, -, hI3, hI⟩ := exists_indep_three_of_six_le G hTF (A := Finset.univ) (by simp [hn])
    have hdeg2 : ∀ v ∈ Finset.univ \ I, 2 ≤ #(I.filter (G.Adj v)) := by
      intro v hv
      have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
      have hcard4 : #(insert v I) = 4 := by rw [Finset.card_insert_of_notMem hvI, hI3]
      have h50 := hH ((insert v I : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard4, hn]; omega)
      rw [hn] at h50
      have hedge : 2 * (G.induce ((insert v I : Finset V) : Set V)).edgeSet.ncard =
          2 * #(I.filter (G.Adj v)) := by
        rw [show insert v I = I ∪ {v} by ext x; simp, two_mul_induce_edgeSet_ncard,
          sum_adj_union_indep G (Finset.disjoint_singleton_right.mpr hvI) hI]
        simp
      omega
    have hcomp_indep : G.IsIndepSet ((Finset.univ \ I : Finset V) : Set V) := by
      intro u hu v hv _ huv
      have hu2 := hdeg2 u hu
      have hv2 := hdeg2 v hv
      have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
        rw [Finset.disjoint_left]
        intro x hxu hxv
        exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
      have hle : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      omega
    have h5 := five_mul_indep_lt_two_mul_card G hTF hH _ hcomp_indep
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hn, hI3] at h5
    omega
  · simp only [hn] at hineq; norm_num at hineq; nlinarith [sq_nonneg ((G.edgeSet.ncard : ℤ) - 16)]
  · -- n = 10: R(3, 4) = 9 <= 10 gives independent set of size 4, contradicting 5 * 4 < 20!
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdv : (G.neighborSet v).ncard ≤ 3 := by
      have h5 := five_mul_deg_lt_two_mul_card G hTF hH v
      omega
    let Mv := (Finset.univ.erase v).filter (fun w => ¬ G.Adj v w)
    have hMv_card : 6 ≤ #Mv := by
      have hNv_card : #((Finset.univ.erase v).filter (G.Adj v)) = (G.neighborSet v).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_toFinset,
          SimpleGraph.mem_neighborSet]
        exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
      have hsum : #((Finset.univ.erase v).filter (G.Adj v)) + #Mv = #(Finset.univ.erase v) :=
        Finset.card_filter_add_card_filter_not _
      have herase : #(Finset.univ.erase v) = 9 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
      omega
    obtain ⟨J, hJM, hJ3, hJ⟩ := exists_indep_three_of_six_le G hTF hMv_card
    have hvJ : v ∉ J := fun hv => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJM hv)).1).1 rfl
    have hI4_indep : G.IsIndepSet ((insert v J : Finset V) : Set V) := by
      intro x hx y hy _ hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact (Finset.mem_filter.mp (hJM hy')).2 hxy
      · exact (Finset.mem_filter.mp (hJM hx')).2 hxy.symm
      · exact hJ x hx' y hy' hxy
    have h5 := five_mul_indep_lt_two_mul_card G hTF hH _ hI4_indep
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hvJ, hJ3, hn] at h5
    omega
  · simp only [hn] at hineq; norm_num at hineq; nlinarith [sq_nonneg ((G.edgeSet.ncard : ℤ) - 21)]

end CoreLemmas

end Erdos128R2Excerpt


/-!
# A cubic-potential density subcase of Erdos 128

This file proves the sparse-half conclusion for every triangle-free graph with
edge density at most (14163 - sqrt(33159529))/89920, approximately 0.09346718.
It does NOT prove the full sparse-half conjecture or claim the cash prize.
Mathematical novelty and priority have not been established.

The independent-neighborhood induction generalizes the proof of @iskamag in
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10355
(commit 09fefbae5281b39bbb8a0f193b4856677bc5db02).
The cubic/quadratic potential, exact Bernstein certificates, rescaling argument,
and final degree-moment bound were developed in this research workspace.
Only the merged R2 reduction is imported. All additional ingredients are proved
below; there are no imports of pending submissions or temporary research modules.
The final declarations print their full axiom closures.
-/
namespace Erdos128CubicAlgebra
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_0 (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 20))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ u := by linarith
  have h1 : 0 ≤ ((1 / 20) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = (102400*(((1/20)+(-1*u)) ^ 6)*((1+(-1*y)) ^ 3))+(307200*(((1/20)+(-1*u)) ^ 6)*(y ^ 1)*((1+(-1*y)) ^ 2))+(307200*(((1/20)+(-1*u)) ^ 6)*(y ^ 2)*((1+(-1*y)) ^ 1))+(102400*(((1/20)+(-1*u)) ^ 6)*(y ^ 3))+(655360*(u ^ 1)*(((1/20)+(-1*u)) ^ 5)*((1+(-1*y)) ^ 3))+(1838080*(u ^ 1)*(((1/20)+(-1*u)) ^ 5)*(y ^ 1)*((1+(-1*y)) ^ 2))+(1710080*(u ^ 1)*(((1/20)+(-1*u)) ^ 5)*(y ^ 2)*((1+(-1*y)) ^ 1))+(527360*(u ^ 1)*(((1/20)+(-1*u)) ^ 5)*(y ^ 3))+(1749216*(u ^ 2)*(((1/20)+(-1*u)) ^ 4)*((1+(-1*y)) ^ 3))+(4562848*(u ^ 2)*(((1/20)+(-1*u)) ^ 4)*(y ^ 1)*((1+(-1*y)) ^ 2))+(3924448*(u ^ 2)*(((1/20)+(-1*u)) ^ 4)*(y ^ 2)*((1+(-1*y)) ^ 1))+(1110816*(u ^ 2)*(((1/20)+(-1*u)) ^ 4)*(y ^ 3))+(2492528*(u ^ 3)*(((1/20)+(-1*u)) ^ 3)*((1+(-1*y)) ^ 3))+(6010984*(u ^ 3)*(((1/20)+(-1*u)) ^ 3)*(y ^ 1)*((1+(-1*y)) ^ 2))+(4740764*(u ^ 3)*(((1/20)+(-1*u)) ^ 3)*(y ^ 2)*((1+(-1*y)) ^ 1))+(1221808*(u ^ 3)*(((1/20)+(-1*u)) ^ 3)*(y ^ 3))+((50000336/25)*(u ^ 4)*(((1/20)+(-1*u)) ^ 2)*((1+(-1*y)) ^ 3))+((110708008/25)*(u ^ 4)*(((1/20)+(-1*u)) ^ 2)*(y ^ 1)*((1+(-1*y)) ^ 2))+((79202608/25)*(u ^ 4)*(((1/20)+(-1*u)) ^ 2)*(y ^ 2)*((1+(-1*y)) ^ 1))+((18454936/25)*(u ^ 4)*(((1/20)+(-1*u)) ^ 2)*(y ^ 3))+((85691523/100)*(u ^ 5)*(((1/20)+(-1*u)) ^ 1)*((1+(-1*y)) ^ 3))+((172787569/100)*(u ^ 5)*(((1/20)+(-1*u)) ^ 1)*(y ^ 1)*((1+(-1*y)) ^ 2))+((110448869/100)*(u ^ 5)*(((1/20)+(-1*u)) ^ 1)*(y ^ 2)*((1+(-1*y)) ^ 1))+((23182323/100)*(u ^ 5)*(((1/20)+(-1*u)) ^ 1)*(y ^ 3))+((30634833/200)*(u ^ 6)*((1+(-1*y)) ^ 3))+((55714499/200)*(u ^ 6)*(y ^ 1)*((1+(-1*y)) ^ 2))+((31116299/200)*(u ^ 6)*(y ^ 2)*((1+(-1*y)) ^ 1))+((5915633/200)*(u ^ 6)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_1 (u y : ℚ)
    (hu0 : (1 / 20) ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 2)) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 20) + u) := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 2) + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((30634833/25)*(((1/10)+(-1*u)) ^ 6)*(((1/2)+(-1*y)) ^ 3))+((73809499/25)*(((1/10)+(-1*u)) ^ 6)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((58612449/25)*(((1/10)+(-1*u)) ^ 6)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((15422658/25)*(((1/10)+(-1*u)) ^ 6)*(y ^ 3))+(7849398*(((-1/20)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((1/2)+(-1*y)) ^ 3))+(18234074*(((-1/20)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+(13872004*(((-1/20)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+(3481773*(((-1/20)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(y ^ 3))+((524262208/25)*(((-1/20)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((1/2)+(-1*y)) ^ 3))+((1172784624/25)*(((-1/20)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((852493324/25)*(((-1/20)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((203449658/25)*(((-1/20)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(y ^ 3))+((747767344/25)*(((-1/20)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((1/2)+(-1*y)) ^ 3))+((1608866032/25)*(((-1/20)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((1113918632/25)*(((-1/20)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((251797444/25)*(((-1/20)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(y ^ 3))+((600590352/25)*(((-1/20)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((1/2)+(-1*y)) ^ 3))+((1241283056/25)*(((-1/20)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((815581856/25)*(((-1/20)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((173784152/25)*(((-1/20)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(y ^ 3))+((257563872/25)*(((-1/20)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((1/2)+(-1*y)) ^ 3))+((510707616/25)*(((-1/20)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((317056416/25)*(((-1/20)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((63288672/25)*(((-1/20)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(y ^ 3))+((46078848/25)*(((-1/20)+u) ^ 6)*(((1/2)+(-1*y)) ^ 3))+((87548544/25)*(((-1/20)+u) ^ 6)*(y ^ 1)*(((1/2)+(-1*y)) ^ 2))+((51087744/25)*(((-1/20)+u) ^ 6)*(y ^ 2)*(((1/2)+(-1*y)) ^ 1))+((9474048/25)*(((-1/20)+u) ^ 6)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_2 (u y : ℚ)
    (hu0 : (1 / 20) ≤ u) (hu1 : u ≤ (3 / 40))
    (hy0 : (1 / 2) ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 20) + u) := by linarith
  have h1 : 0 ≤ ((3 / 40) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 2) + y) := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((987050112/25)*(((3/40)+(-1*u)) ^ 6)*((1+(-1*y)) ^ 3))+((2171103936/25)*(((3/40)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((1563622336/25)*(((3/40)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((378600512/25)*(((3/40)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 3))+((5746568736/25)*(((-1/20)+u) ^ 1)*(((3/40)+(-1*u)) ^ 5)*((1+(-1*y)) ^ 3))+((12128219008/25)*(((-1/20)+u) ^ 1)*(((3/40)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((8312734208/25)*(((-1/20)+u) ^ 1)*(((3/40)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((1923735936/25)*(((-1/20)+u) ^ 1)*(((3/40)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 3))+((13920178448/25)*(((-1/20)+u) ^ 2)*(((3/40)+(-1*u)) ^ 4)*((1+(-1*y)) ^ 3))+((28070181744/25)*(((-1/20)+u) ^ 2)*(((3/40)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((18185567344/25)*(((-1/20)+u) ^ 2)*(((3/40)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((4012484048/25)*(((-1/20)+u) ^ 2)*(((3/40)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 3))+((17955939888/25)*(((-1/20)+u) ^ 3)*(((3/40)+(-1*u)) ^ 3)*((1+(-1*y)) ^ 3))+((34422504064/25)*(((-1/20)+u) ^ 3)*(((3/40)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((20896441664/25)*(((-1/20)+u) ^ 3)*(((3/40)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((4391487488/25)*(((-1/20)+u) ^ 3)*(((3/40)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 3))+((13006630208/25)*(((-1/20)+u) ^ 4)*(((3/40)+(-1*u)) ^ 2)*((1+(-1*y)) ^ 3))+((23561839524/25)*(((-1/20)+u) ^ 4)*(((3/40)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((13248795124/25)*(((-1/20)+u) ^ 4)*(((3/40)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((2657923308/25)*(((-1/20)+u) ^ 4)*(((3/40)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 3))+((5015611026/25)*(((-1/20)+u) ^ 5)*(((3/40)+(-1*u)) ^ 1)*((1+(-1*y)) ^ 3))+((8522417128/25)*(((-1/20)+u) ^ 5)*(((3/40)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((4368589328/25)*(((-1/20)+u) ^ 5)*(((3/40)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((844239976/25)*(((-1/20)+u) ^ 5)*(((3/40)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 3))+((804260957/25)*(((-1/20)+u) ^ 6)*((1+(-1*y)) ^ 3))+((1270015221/25)*(((-1/20)+u) ^ 6)*(((-1/2)+y) ^ 1)*((1+(-1*y)) ^ 2))+((579780621/25)*(((-1/20)+u) ^ 6)*(((-1/2)+y) ^ 2)*((1+(-1*y)) ^ 1))+((110455607/25)*(((-1/20)+u) ^ 6)*(((-1/2)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_3 (u y : ℚ)
    (hu0 : (3 / 40) ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : (1 / 2) ≤ y) (hy1 : y ≤ (3 / 4)) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-3 / 40) + u) := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 2) + y) := by linarith
  have h3 : 0 ≤ ((3 / 4) + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((6434087656/25)*(((1/10)+(-1*u)) ^ 6)*(((3/4)+(-1*y)) ^ 3))+((14731192368/25)*(((1/10)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((11065187868/25)*(((1/10)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((2764512406/25)*(((1/10)+(-1*u)) ^ 6)*(((-1/2)+y) ^ 3))+((37084163664/25)*(((-3/40)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((3/4)+(-1*y)) ^ 3))+((82497307592/25)*(((-3/40)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((59861741092/25)*(((-3/40)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((14423291414/25)*(((-3/40)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-1/2)+y) ^ 3))+((88849418944/25)*(((-3/40)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((3/4)+(-1*y)) ^ 3))+((191428454432/25)*(((-3/40)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((133490868432/25)*(((-3/40)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((30837357944/25)*(((-3/40)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-1/2)+y) ^ 3))+((113235310848/25)*(((-3/40)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((3/4)+(-1*y)) ^ 3))+((235364815744/25)*(((-3/40)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((156668823744/25)*(((-3/40)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((34422818848/25)*(((-3/40)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-1/2)+y) ^ 3))+((80939293696/25)*(((-3/40)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((3/4)+(-1*y)) ^ 3))+((161527295488/25)*(((-3/40)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((101699231488/25)*(((-3/40)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((21009069696/25)*(((-3/40)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-1/2)+y) ^ 3))+((6150807552/5)*(((-3/40)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((3/4)+(-1*y)) ^ 3))+((11714912256/5)*(((-3/40)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((6887571456/5)*(((-3/40)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((1313943552/5)*(((-3/40)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-1/2)+y) ^ 3))+((4850712576/25)*(((-3/40)+u) ^ 6)*(((3/4)+(-1*y)) ^ 3))+((8749744128/25)*(((-3/40)+u) ^ 6)*(((-1/2)+y) ^ 1)*(((3/4)+(-1*y)) ^ 2))+((4713136128/25)*(((-3/40)+u) ^ 6)*(((-1/2)+y) ^ 2)*(((3/4)+(-1*y)) ^ 1))+((804888576/25)*(((-3/40)+u) ^ 6)*(((-1/2)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_4 (u y : ℚ)
    (hu0 : (3 / 40) ≤ u) (hu1 : u ≤ (7 / 80))
    (hy0 : (3 / 4) ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-3 / 40) + u) := by linarith
  have h1 : 0 ≤ ((7 / 80) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 4) + y) := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((176928793984/25)*(((7/80)+(-1*u)) ^ 6)*((1+(-1*y)) ^ 3))+((353400740352/25)*(((7/80)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((233253745152/25)*(((7/80)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((56553270784/25)*(((7/80)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 3))+(39693268288*(((-3/40)+u) ^ 1)*(((7/80)+(-1*u)) ^ 5)*((1+(-1*y)) ^ 3))+(76555938304*(((-3/40)+u) ^ 1)*(((7/80)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+(48636644864*(((-3/40)+u) ^ 1)*(((7/80)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+(11714160128*(((-3/40)+u) ^ 1)*(((7/80)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 3))+((2310744017664/25)*(((-3/40)+u) ^ 2)*(((7/80)+(-1*u)) ^ 4)*((1+(-1*y)) ^ 3))+((4284025835392/25)*(((-3/40)+u) ^ 2)*(((7/80)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((2605301176192/25)*(((-3/40)+u) ^ 2)*(((7/80)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((627946318464/25)*(((-3/40)+u) ^ 2)*(((7/80)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 3))+((2858363303072/25)*(((-3/40)+u) ^ 3)*(((7/80)+(-1*u)) ^ 3)*((1+(-1*y)) ^ 3))+((5065752092416/25)*(((-3/40)+u) ^ 3)*(((7/80)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((2928053186816/25)*(((-3/40)+u) ^ 3)*(((7/80)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((714753417472/25)*(((-3/40)+u) ^ 3)*(((7/80)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 3))+((1980009096536/25)*(((-3/40)+u) ^ 4)*(((7/80)+(-1*u)) ^ 2)*((1+(-1*y)) ^ 3))+((3331070010208/25)*(((-3/40)+u) ^ 4)*(((7/80)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((1812704605408/25)*(((-3/40)+u) ^ 4)*(((7/80)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((456823176736/25)*(((-3/40)+u) ^ 4)*(((7/80)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 3))+((727818553956/25)*(((-3/40)+u) ^ 5)*(((7/80)+(-1*u)) ^ 1)*((1+(-1*y)) ^ 3))+((1151899127968/25)*(((-3/40)+u) ^ 5)*(((7/80)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((582396083168/25)*(((-3/40)+u) ^ 5)*(((7/80)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((156220930656/25)*(((-3/40)+u) ^ 5)*(((7/80)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 3))+((110831656644/25)*(((-3/40)+u) ^ 6)*((1+(-1*y)) ^ 3))+((163053093832/25)*(((-3/40)+u) ^ 6)*(((-3/4)+y) ^ 1)*((1+(-1*y)) ^ 2))+((75105866632/25)*(((-3/40)+u) ^ 6)*(((-3/4)+y) ^ 2)*((1+(-1*y)) ^ 1))+((22505585944/25)*(((-3/40)+u) ^ 6)*(((-3/4)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_5 (u y : ℚ)
    (hu0 : (7 / 80) ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : (3 / 4) ≤ y) (hy1 : y ≤ (7 / 8)) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-7 / 80) + u) := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 4) + y) := by linarith
  have h3 : 0 ≤ ((7 / 8) + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((886653253152/25)*(((1/10)+(-1*u)) ^ 6)*(((7/8)+(-1*y)) ^ 3))+((1982192255056/25)*(((1/10)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((1467414048456/25)*(((1/10)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((371496203052/25)*(((1/10)+(-1*u)) ^ 6)*(((-3/4)+y) ^ 3))+((4817290606176/25)*(((-7/80)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((7/8)+(-1*y)) ^ 3))+((10444887901328/25)*(((-7/80)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((7469668579528/25)*(((-7/80)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((1839619740876/25)*(((-7/80)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-3/4)+y) ^ 3))+((10813783644928/25)*(((-7/80)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((7/8)+(-1*y)) ^ 3))+((22601732909184/25)*(((-7/80)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((15481586718784/25)*(((-7/80)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((3687032114528/25)*(((-7/80)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-3/4)+y) ^ 3))+((12816258992128/25)*(((-7/80)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((7/8)+(-1*y)) ^ 3))+((25605740022784/25)*(((-7/80)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((16582903760384/25)*(((-7/80)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((3783937769728/25)*(((-7/80)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-3/4)+y) ^ 3))+((8439166353408/25)*(((-7/80)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((7/8)+(-1*y)) ^ 3))+((15922772762624/25)*(((-7/80)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((9544625844224/25)*(((-7/80)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((2053363755008/25)*(((-7/80)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-3/4)+y) ^ 3))+((2918156599296/25)*(((-7/80)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((7/8)+(-1*y)) ^ 3))+((5103970418688/25)*(((-7/80)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((2723027877888/25)*(((-7/80)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((533920874496/25)*(((-7/80)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-3/4)+y) ^ 3))+((412102950912/25)*(((-7/80)+u) ^ 6)*(((7/8)+(-1*y)) ^ 3))+((647900430336/25)*(((-7/80)+u) ^ 6)*(((-3/4)+y) ^ 1)*(((7/8)+(-1*y)) ^ 2))+((281973620736/25)*(((-7/80)+u) ^ 6)*(((-3/4)+y) ^ 2)*(((7/8)+(-1*y)) ^ 1))+((45586317312/25)*(((-7/80)+u) ^ 6)*(((-3/4)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_6 (u y : ℚ)
    (hu0 : (7 / 80) ≤ u) (hu1 : u ≤ (3 / 32))
    (hy0 : (7 / 8) ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-7 / 80) + u) := by linarith
  have h1 : 0 ≤ ((3 / 32) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 8) + y) := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = ((23775756995328/25)*(((3/32)+(-1*u)) ^ 6)*((1+(-1*y)) ^ 3))+((48740042870784/25)*(((3/32)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+((36511391862784/25)*(((3/32)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+((11522860003328/25)*(((3/32)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 3))+((130195102694016/25)*(((-7/80)+u) ^ 1)*(((3/32)+(-1*u)) ^ 5)*((1+(-1*y)) ^ 3))+((260397724315648/25)*(((-7/80)+u) ^ 1)*(((3/32)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+((194066990747648/25)*(((-7/80)+u) ^ 1)*(((3/32)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+((63713181782016/25)*(((-7/80)+u) ^ 1)*(((3/32)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 3))+((295321181835008/25)*(((-7/80)+u) ^ 2)*(((3/32)+(-1*u)) ^ 4)*((1+(-1*y)) ^ 3))+((574468845517824/25)*(((-7/80)+u) ^ 2)*(((3/32)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+((426966099917824/25)*(((-7/80)+u) ^ 2)*(((3/32)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+((147425704875008/25)*(((-7/80)+u) ^ 2)*(((3/32)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 3))+((70973100316224/5)*(((-7/80)+u) ^ 3)*(((3/32)+(-1*u)) ^ 3)*((1+(-1*y)) ^ 3))+((133751854057472/5)*(((-7/80)+u) ^ 3)*(((3/32)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+((99498845673472/5)*(((-7/80)+u) ^ 3)*(((3/32)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+((36611294132224/5)*(((-7/80)+u) ^ 3)*(((3/32)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 3))+(9519361632944*(((-7/80)+u) ^ 4)*(((3/32)+(-1*u)) ^ 2)*((1+(-1*y)) ^ 3))+(17293649164032*(((-7/80)+u) ^ 4)*(((3/32)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+(12947401560832*(((-7/80)+u) ^ 4)*(((3/32)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+(5156163519744*(((-7/80)+u) ^ 4)*(((3/32)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 3))+(3373413285960*(((-7/80)+u) ^ 5)*(((3/32)+(-1*u)) ^ 1)*((1+(-1*y)) ^ 3))+(5869266522880*(((-7/80)+u) ^ 5)*(((3/32)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+(4459407514880*(((-7/80)+u) ^ 5)*(((3/32)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+(1956513352960*(((-7/80)+u) ^ 5)*(((3/32)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 3))+(492598271000*(((-7/80)+u) ^ 6)*((1+(-1*y)) ^ 3))+(813541608000*(((-7/80)+u) ^ 6)*(((-7/8)+y) ^ 1)*((1+(-1*y)) ^ 2))+(635355048000*(((-7/80)+u) ^ 6)*(((-7/8)+y) ^ 2)*((1+(-1*y)) ^ 1))+(313193336000*(((-7/80)+u) ^ 6)*(((-7/8)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_7 (u y : ℚ)
    (hu0 : (3 / 32) ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : (7 / 8) ≤ y) (hy1 : y ≤ (15 / 16)) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-3 / 32) + u) := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 8) + y) := by linarith
  have h3 : 0 ≤ ((15 / 16) + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = (3940786168000*(((1/10)+(-1*u)) ^ 6)*(((15/16)+(-1*y)) ^ 3))+(9165345684000*(((1/10)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+(7480466154000*(((1/10)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+(2254688263000*(((1/10)+(-1*u)) ^ 6)*(((-7/8)+y) ^ 3))+(20302127728320*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((15/16)+(-1*y)) ^ 3))+(46026122684960*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+(37129233010960*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+(11397658479320*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-7/8)+y) ^ 3))+(42729000266752*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((15/16)+(-1*y)) ^ 3))+(93747422061056*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+(74649930445056*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+(23611864890752*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-7/8)+y) ^ 3))+((233578596876288/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((15/16)+(-1*y)) ^ 3))+((490264272625664/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+((384679829336064/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+((127858415986688/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-7/8)+y) ^ 3))+((692065649557504/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((15/16)+(-1*y)) ^ 3))+((1361375772147712/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+((1049840383885312/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+((380002757935104/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-7/8)+y) ^ 3))+((206704327262208/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((15/16)+(-1*y)) ^ 3))+((365066163585024/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+((275392153780224/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+((116811689361408/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-7/8)+y) ^ 3))+((23340194463744/25)*(((-3/32)+u) ^ 6)*(((15/16)+(-1*y)) ^ 3))+((32845628178432/25)*(((-3/32)+u) ^ 6)*(((-7/8)+y) ^ 1)*(((15/16)+(-1*y)) ^ 2))+((23921826988032/25)*(((-3/32)+u) ^ 6)*(((-7/8)+y) ^ 2)*(((15/16)+(-1*y)) ^ 1))+((14378644537344/25)*(((-3/32)+u) ^ 6)*(((-7/8)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_cross_cell_8 (u y : ℚ)
    (hu0 : (3 / 32) ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : (15 / 16) ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-3 / 32) + u) := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-15 / 16) + y) := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) = (2254688263000*(((1/10)+(-1*u)) ^ 6)*((1+(-1*y)) ^ 3))+(6047663424000*(((1/10)+(-1*u)) ^ 6)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+(6299740224000*(((1/10)+(-1*u)) ^ 6)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+(2505546688000*(((1/10)+(-1*u)) ^ 6)*(((-15/16)+y) ^ 3))+(11397658479320*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*((1+(-1*y)) ^ 3))+(31256717864960*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+(34281092392960*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+(14414453432320*(((-3/32)+u) ^ 1)*(((1/10)+(-1*u)) ^ 5)*(((-15/16)+y) ^ 3))+(23611864890752*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*((1+(-1*y)) ^ 3))+(67021258899456*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+(78490078969856*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+(35061041201152*(((-3/32)+u) ^ 2)*(((1/10)+(-1*u)) ^ 4)*(((-15/16)+y) ^ 3))+((127858415986688/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*((1+(-1*y)) ^ 3))+((382470666584064/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+((485845947121664/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+((231097958924288/5)*(((-3/32)+u) ^ 3)*(((1/10)+(-1*u)) ^ 3)*(((-15/16)+y) ^ 3))+((380002757935104/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*((1+(-1*y)) ^ 3))+((1230176163725312/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+((1722047331827712/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+((871346422677504/25)*(((-3/32)+u) ^ 4)*(((1/10)+(-1*u)) ^ 2)*(((-15/16)+y) ^ 3))+((116811689361408/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*((1+(-1*y)) ^ 3))+((425477982388224/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+((665237820801024/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+((356352899678208/25)*(((-3/32)+u) ^ 5)*(((1/10)+(-1*u)) ^ 1)*(((-15/16)+y) ^ 3))+((14378644537344/25)*(((-3/32)+u) ^ 6)*((1+(-1*y)) ^ 3))+((62350040236032/25)*(((-3/32)+u) ^ 6)*(((-15/16)+y) ^ 1)*((1+(-1*y)) ^ 2))+((109702054674432/25)*(((-3/32)+u) ^ 6)*(((-15/16)+y) ^ 2)*((1+(-1*y)) ^ 1))+((61692910239744/25)*(((-3/32)+u) ^ 6)*(((-15/16)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem low_cross (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
  0 ≤ ((1/625)+((3/8)*(u ^ 6))+((8/625)*u)+((79/500)*(u ^ 3))+((167/400)*(u ^ 5))+((196/625)*(u ^ 4))+((263/5000)*(u ^ 2))+((-37/40)*y*(u ^ 3))+((-9/5)*y*(u ^ 4))+((-7/25)*y*(u ^ 2))+((-3/2)*y*(u ^ 5))+((-1/4)*(u ^ 4)*(y ^ 3))+((-1/4)*(u ^ 5)*(y ^ 3))+((-1/16)*(u ^ 3)*(y ^ 3))+((-1/25)*u*y)+((3/4)*(u ^ 5)*(y ^ 2))+((29/100)*(u ^ 2)*(y ^ 2))+((191/100)*(u ^ 4)*(y ^ 2))+((539/400)*(u ^ 3)*(y ^ 2))) := by
  by_cases hU1 : u ≤ (1 / 20)
  ·
    exact low_cross_cell_0 u y hu0 hU1 hy0 hy1
  ·
    by_cases hY2 : y ≤ (1 / 2)
    ·
      exact low_cross_cell_1 u y (le_of_not_ge hU1) hu1 hy0 hY2
    ·
      by_cases hU3 : u ≤ (3 / 40)
      ·
        exact low_cross_cell_2 u y (le_of_not_ge hU1) hU3 (le_of_not_ge hY2) hy1
      ·
        by_cases hY4 : y ≤ (3 / 4)
        ·
          exact low_cross_cell_3 u y (le_of_not_ge hU3) hu1 (le_of_not_ge hY2) hY4
        ·
          by_cases hU5 : u ≤ (7 / 80)
          ·
            exact low_cross_cell_4 u y (le_of_not_ge hU3) hU5 (le_of_not_ge hY4) hy1
          ·
            by_cases hY6 : y ≤ (7 / 8)
            ·
              exact low_cross_cell_5 u y (le_of_not_ge hU5) hu1 (le_of_not_ge hY4) hY6
            ·
              by_cases hU7 : u ≤ (3 / 32)
              ·
                exact low_cross_cell_6 u y (le_of_not_ge hU5) hU7 (le_of_not_ge hY6) hy1
              ·
                by_cases hY8 : y ≤ (15 / 16)
                ·
                  exact low_cross_cell_7 u y (le_of_not_ge hU7) hu1 (le_of_not_ge hY6) hY8
                ·
                  exact low_cross_cell_8 u y (le_of_not_ge hU7) hu1 (le_of_not_ge hY8) hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_lambda_cell_0 (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((1 / 25) + ((3 / 4) * (u ^ 3)) + ((4 / 25) * u) + ((71 / 200) * (u ^ 2))) := by
  have h0 : 0 ≤ u := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((1/25)+((3/4)*(u ^ 3))+((4/25)*u)+((71/200)*(u ^ 2))) = (40*(((1/10)+(-1*u)) ^ 3))+(136*(u ^ 1)*(((1/10)+(-1*u)) ^ 2))+((3111/20)*(u ^ 2)*(((1/10)+(-1*u)) ^ 1))+((603/10)*(u ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem low_lambda (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((1 / 25) + ((3 / 4) * (u ^ 3)) + ((4 / 25) * u) + ((71 / 200) * (u ^ 2))) := by
  exact low_lambda_cell_0 u y hu0 hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_order_cell_0 (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((179 / 1200) + ((-3 / 2) * (u ^ 3)) + ((29 / 100) * (u ^ 2)) + ((383 / 600) * u)) := by
  have h0 : 0 ≤ u := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : ((179/1200)+((-3/2)*(u ^ 3))+((29/100)*(u ^ 2))+((383/600)*u)) = ((895/6)*(((1/10)+(-1*u)) ^ 3))+((1534/3)*(u ^ 1)*(((1/10)+(-1*u)) ^ 2))+((8671/15)*(u ^ 2)*(((1/10)+(-1*u)) ^ 1))+((1072/5)*(u ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem low_order (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((179 / 1200) + ((-3 / 2) * (u ^ 3)) + ((29 / 100) * (u ^ 2)) + ((383 / 600) * u)) := by
  exact low_order_cell_0 u y hu0 hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem low_tail_cell_0 (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (((1 / 4) * (u ^ 3)) + ((7 / 200) * (u ^ 2))) := by
  have h0 : 0 ≤ u := by linarith
  have h1 : 0 ≤ ((1 / 10) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ (1 + (-1 * y)) := by linarith
  have heq : (((1/4)*(u ^ 3))+((7/200)*(u ^ 2))) = ((7/20)*(u ^ 2)*(((1/10)+(-1*u)) ^ 1))+((3/5)*(u ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem low_tail (u y : ℚ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10))
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (((1 / 4) * (u ^ 3)) + ((7 / 200) * (u ^ 2))) := by
  exact low_tail_cell_0 u y hu0 hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_0 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((486739319281680384/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((1/80)+(-1*y)) ^ 3))+((1260007268812849152/123288765625)*(((149/960)+(-1*u)) ^ 4)*(y ^ 1)*(((1/80)+(-1*y)) ^ 2))+((1503155484100657152/123288765625)*(((149/960)+(-1*u)) ^ 4)*(y ^ 2)*(((1/80)+(-1*y)) ^ 1))+((13793998644707328/2326203125)*(((149/960)+(-1*u)) ^ 4)*(y ^ 3))+((2020594474939318272/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((1/80)+(-1*y)) ^ 3))+((2181724463029026816/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(y ^ 1)*(((1/80)+(-1*y)) ^ 2))+((156691472440098816/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(y ^ 2)*(((1/80)+(-1*y)) ^ 1))+((10544534913024/2326203125)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(y ^ 3))+((8560420915979649024/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((1/80)+(-1*y)) ^ 3))+((14698135667826819072/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(y ^ 1)*(((1/80)+(-1*y)) ^ 2))+((6623686798274691072/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(y ^ 2)*(((1/80)+(-1*y)) ^ 1))+((9317130664670208/2326203125)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(y ^ 3))+((2788375293889880064/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((1/80)+(-1*y)) ^ 3))+((6134909696790945792/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(y ^ 1)*(((1/80)+(-1*y)) ^ 2))+((4309836336872251392/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(y ^ 2)*(((1/80)+(-1*y)) ^ 1))+((18196101410777088/465240625)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(y ^ 3))+((278236612528797696/4931550625)*(((-1/10)+u) ^ 4)*(((1/80)+(-1*y)) ^ 3))+((680797752904869888/4931550625)*(((-1/10)+u) ^ 4)*(y ^ 1)*(((1/80)+(-1*y)) ^ 2))+((548033787468146688/4931550625)*(((-1/10)+u) ^ 4)*(y ^ 2)*(((1/80)+(-1*y)) ^ 1))+((2745841875397632/93048125)*(((-1/10)+u) ^ 4)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_1 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (49 / 384))
    (hy0 : (1 / 80) ≤ y) (hy1 : y ≤ (1 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((49 / 384) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((220703978315317248/2326203125)*(((49/384)+(-1*u)) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((46133377358660370432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((64325895527105298432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((29908939316756742144/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 3))+((441492312909938688/2326203125)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((1/40)+(-1*y)) ^ 3))+((91040048234618683392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((141145110233997115392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((73582354186805182464/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 3))+((368451024550612992/2326203125)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((1/40)+(-1*y)) ^ 3))+((52716649326299209728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((91745156370170953728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((58676388818654232576/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 3))+((65928958626717696/465240625)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((1/40)+(-1*y)) ^ 3))+((4453708189442801664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((4546423984757489664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((3603310068130725888/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 3))+((7309929111324672/93048125)*(((-1/10)+u) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((583215052366030848/4931550625)*(((-1/10)+u) ^ 4)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((317119682911438848/4931550625)*(((-1/10)+u) ^ 4)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((122167239845615616/4931550625)*(((-1/10)+u) ^ 4)*(((-1/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_2 (u y : ℚ)
    (hu0 : (49 / 384) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (1 / 80) ≤ y) (hy1 : y ≤ (1 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-49 / 384) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((7309929111324672/93048125)*(((149/960)+(-1*u)) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((583215052366030848/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((317119682911438848/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((122167239845615616/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-1/80)+y) ^ 3))+((226468205826269184/465240625)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((1/40)+(-1*y)) ^ 3))+((18874893905198432256/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((8138363331700064256/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((1283379525693898752/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/80)+y) ^ 3))+((2776539732543885312/2326203125)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((1/40)+(-1*y)) ^ 3))+((269034435062633668608/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((145624246574309572608/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((23877430682101825536/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/80)+y) ^ 3))+((584903511349837824/465240625)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((1/40)+(-1*y)) ^ 3))+((63835219919366946816/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((41349164498077679616/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((8531677775292137472/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/80)+y) ^ 3))+((43933470006362112/93048125)*(((-49/384)+u) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((5202302862532804608/4931550625)*(((-49/384)+u) ^ 4)*(((-1/80)+y) ^ 1)*(((1/40)+(-1*y)) ^ 2))+((3760288572562833408/4931550625)*(((-49/384)+u) ^ 4)*(((-1/80)+y) ^ 2)*(((1/40)+(-1*y)) ^ 1))+((887371177231220736/4931550625)*(((-49/384)+u) ^ 4)*(((-1/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_3 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((34779576566099712/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((65860708527918336/4931550625)*(((101/480)+(-1*u)) ^ 4)*(y ^ 1)*(((1/40)+(-1*y)) ^ 2))+((716165037357312/93048125)*(((101/480)+(-1*u)) ^ 4)*(y ^ 2)*(((1/40)+(-1*y)) ^ 1))+((6932587322118912/4931550625)*(((101/480)+(-1*u)) ^ 4)*(y ^ 3))+((1042636150907753472/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((1/40)+(-1*y)) ^ 3))+((2146341652127702016/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(y ^ 1)*(((1/40)+(-1*y)) ^ 2))+((26135204225436672/465240625)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(y ^ 2)*(((1/40)+(-1*y)) ^ 1))+((282647774088195072/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(y ^ 3))+((11481391202070233088/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((1/40)+(-1*y)) ^ 3))+((25338200520544395264/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(y ^ 1)*(((1/40)+(-1*y)) ^ 2))+((338752074324492288/2326203125)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(y ^ 2)*(((1/40)+(-1*y)) ^ 1))+((4106326657923929088/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(y ^ 3))+((10938482697328078848/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((1/40)+(-1*y)) ^ 3))+((25473161589195116544/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(y ^ 1)*(((1/40)+(-1*y)) ^ 2))+((364635499453698048/2326203125)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(y ^ 2)*(((1/40)+(-1*y)) ^ 1))+((4797440113578958848/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(y ^ 3))+((3805858411155689472/123288765625)*(((-149/960)+u) ^ 4)*(((1/40)+(-1*y)) ^ 3))+((9235378342625980416/123288765625)*(((-149/960)+u) ^ 4)*(y ^ 1)*(((1/40)+(-1*y)) ^ 2))+((138942617049526272/2326203125)*(((-149/960)+u) ^ 4)*(y ^ 2)*(((1/40)+(-1*y)) ^ 1))+((1936113218554601472/123288765625)*(((-149/960)+u) ^ 4)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_4 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (49 / 384))
    (hy0 : (1 / 40) ≤ y) (hy1 : y ≤ (3 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((49 / 384) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 40) + y) := by linarith
  have h3 : 0 ≤ ((3 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((29908939316756742144/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((115127740373435154432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((147737067051320082432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((62537376292241670144/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 3))+((73582354186805182464/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((3/80)+(-1*y)) ^ 3))+((300349014886833979392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((409447857540292411392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((182759396443463614464/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 3))+((58676388818654232576/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((3/80)+(-1*y)) ^ 3))+((260313176541754441728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((389852689669466185728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((188335879419965976576/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 3))+((3603310068130725888/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((3/80)+(-1*y)) ^ 3))+((17073436424026865664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((29507733067981553664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((16053966177685413888/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 3))+((122167239845615616/4931550625)*(((-1/10)+u) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((415883756162254848/4931550625)*(((-1/10)+u) ^ 4)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((780743198867662848/4931550625)*(((-1/10)+u) ^ 4)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((487863048951023616/4931550625)*(((-1/10)+u) ^ 4)*(((-1/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_5 (u y : ℚ)
    (hu0 : (49 / 384) ≤ u) (hu1 : u ≤ (181 / 1280))
    (hy0 : (1 / 40) ≤ y) (hy1 : y ≤ (1 / 32)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-49 / 384) + u) := by linarith
  have h1 : 0 ≤ ((181 / 1280) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 40) + y) := by linarith
  have h3 : 0 ≤ ((1 / 32) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((15637406700238798848/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((1/32)+(-1*y)) ^ 3))+((50072670444742508544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((63328397783328620544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((545405960400470016/93048125)*(((181/1280)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 3))+((238510356646797508608/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((1/32)+(-1*y)) ^ 3))+((609912381232865869824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((708419355573019213824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((6363922851587751936/465240625)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 3))+((1966502705419284774912/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((1/32)+(-1*y)) ^ 3))+((3804979790602359668736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((3258166922191025012736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((26825309842534907904/2326203125)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 3))+((1950090673770150100992/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((1/32)+(-1*y)) ^ 3))+((3561154160720456318976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((2315109968359582334976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((13309983674227851264/2326203125)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 3))+((785529420911623323648/123288765625)*(((-49/384)+u) ^ 4)*(((1/32)+(-1*y)) ^ 3))+((1554894025662084562944/123288765625)*(((-49/384)+u) ^ 4)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((1016804389948659154944/123288765625)*(((-49/384)+u) ^ 4)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((4675268076464111616/2326203125)*(((-49/384)+u) ^ 4)*(((-1/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_6 (u y : ℚ)
    (hu0 : (181 / 1280) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (1 / 40) ≤ y) (hy1 : y ≤ (1 / 32)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-181 / 1280) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 40) + y) := by linarith
  have h3 : 0 ≤ ((1 / 32) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((785529420911623323648/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((1/32)+(-1*y)) ^ 3))+((1554894025662084562944/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((1016804389948659154944/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((4675268076464111616/2326203125)*(((149/960)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 3))+((4334144693522836488192/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((1/32)+(-1*y)) ^ 3))+((8877998044576220184576/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((5819325151229690904576/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((24092160937485041664/2326203125)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 3))+((9118664764677343936512/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((1/32)+(-1*y)) ^ 3))+((19755511442169651265536/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((13770812470801350721536/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((59171841632306479104/2326203125)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 3))+((1681862484474659340288/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((1/32)+(-1*y)) ^ 3))+((3838623229757267902464/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((2849398353788221784064/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((13074079893663645696/465240625)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 3))+((113583510685596254208/4931550625)*(((-181/1280)+u) ^ 4)*(((1/32)+(-1*y)) ^ 3))+((270467329441161805824/4931550625)*(((-181/1280)+u) ^ 4)*(((-1/40)+y) ^ 1)*(((1/32)+(-1*y)) ^ 2))+((211186982796760449024/4931550625)*(((-181/1280)+u) ^ 4)*(((-1/40)+y) ^ 2)*(((1/32)+(-1*y)) ^ 1))+((1024863187755073536/93048125)*(((-181/1280)+u) ^ 4)*(((-1/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_7 (u y : ℚ)
    (hu0 : (49 / 384) ≤ u) (hu1 : u ≤ (181 / 1280))
    (hy0 : (1 / 32) ≤ y) (hy1 : y ≤ (3 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-49 / 384) + u) := by linarith
  have h1 : 0 ≤ ((181 / 1280) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 32) + y) := by linarith
  have h3 : 0 ≤ ((3 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((545405960400470016/93048125)*(((181/1280)+(-1*u)) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((110110697624020844544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((143637270126126956544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((62446470265731022848/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 3))+((6363922851587751936/465240625)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((3/80)+(-1*y)) ^ 3))+((1315308111231885901824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((1823689892550599245824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((845940272600064196608/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 3))+((26825309842534907904/2326203125)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((3/80)+(-1*y)) ^ 3))+((5272281607735075700736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((7833209161690461044736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((3984720560256135462912/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 3))+((13309983674227851264/2326203125)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((3/80)+(-1*y)) ^ 3))+((1917464840044874366976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((2765863904091040382976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((1555210852105042132992/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 3))+((4675268076464111616/2326203125)*(((-49/384)+u) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((469930858366928338944/123288765625)*(((-49/384)+u) ^ 4)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((461146962498622930944/123288765625)*(((-49/384)+u) ^ 4)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((239354735038692507648/123288765625)*(((-49/384)+u) ^ 4)*(((-1/32)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_8 (u y : ℚ)
    (hu0 : (181 / 1280) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (1 / 32) ≤ y) (hy1 : y ≤ (3 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-181 / 1280) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 32) + y) := by linarith
  have h3 : 0 ≤ ((3 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((4675268076464111616/2326203125)*(((149/960)+(-1*u)) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((469930858366928338944/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((461146962498622930944/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((239354735038692507648/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/32)+y) ^ 3))+((24092160937485041664/2326203125)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((3/80)+(-1*y)) ^ 3))+((1841982026890552344576/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((923311795897943064576/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((359627028204497928192/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/32)+y) ^ 3))+((59171841632306479104/2326203125)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((3/80)+(-1*y)) ^ 3))+((5045833168272109633536/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((2305552837111169089536/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((397969088554502848512/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/32)+y) ^ 3))+((13074079893663645696/465240625)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((3/80)+(-1*y)) ^ 3))+((1308159052396817547264/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((756144626974459428864/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((141200434800375103488/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/32)+y) ^ 3))+((1024863187755073536/93048125)*(((-181/1280)+u) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((114719510909352935424/4931550625)*(((-181/1280)+u) ^ 4)*(((-1/32)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((77532385666346778624/4931550625)*(((-181/1280)+u) ^ 4)*(((-1/32)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((17145208617836740608/4931550625)*(((-181/1280)+u) ^ 4)*(((-1/32)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_9 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (49 / 384))
    (hy0 : (3 / 80) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((49 / 384) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((62537376292241670144/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((227487190702129938432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((274627987675054866432/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((109697283562766598144/123288765625)*(((49/384)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 3))+((182759396443463614464/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((687108521120489275392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((855670342047227707392/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((351399416973402046464/123288765625)*(((-1/10)+u) ^ 1)*(((49/384)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 3))+((188335879419965976576/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((740162586850329673728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((960932970903481417728/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((409226240946717720576/123288765625)*(((-1/10)+u) ^ 2)*(((49/384)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 3))+((16053966177685413888/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((66816063998130929664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((91690098284325617664/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((40944359929480101888/24657753125)*(((-1/10)+u) ^ 3)*(((49/384)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 3))+((487863048951023616/4931550625)*(((-1/10)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((2146435094838478848/4931550625)*(((-1/10)+u) ^ 4)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((3147267548103886848/4931550625)*(((-1/10)+u) ^ 4)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((1489531868616431616/4931550625)*(((-1/10)+u) ^ 4)*(((-3/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_10 (u y : ℚ)
    (hu0 : (49 / 384) ≤ u) (hu1 : u ≤ (181 / 1280))
    (hy0 : (3 / 80) ≤ y) (hy1 : y ≤ (7 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-49 / 384) + u) := by linarith
  have h1 : 0 ≤ ((181 / 1280) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 80) + y) := by linarith
  have h3 : 0 ≤ ((7 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((62446470265731022848/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((231041551468259180544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((284919260308285292544/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((116337560968157134848/4931550625)*(((181/1280)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 3))+((845940272600064196608/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((7/160)+(-1*y)) ^ 3))+((3251951743049785933824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((4171831812230259277824/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((1766090921927737540608/24657753125)*(((-49/384)+u) ^ 1)*(((181/1280)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 3))+((3984720560256135462912/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((7/160)+(-1*y)) ^ 3))+((16075114199846351732736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((21756091684046857076736/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((9667749629103040806912/123288765625)*(((-49/384)+u) ^ 2)*(((181/1280)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 3))+((1555210852105042132992/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((7/160)+(-1*y)) ^ 3))+((6565401208539212414976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((9516539448941218430976/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((4507731745831848148992/123288765625)*(((-49/384)+u) ^ 3)*(((181/1280)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 3))+((239354735038692507648/123288765625)*(((-49/384)+u) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((974981447733532114944/123288765625)*(((-49/384)+u) ^ 4)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((1497599828836746706944/123288765625)*(((-49/384)+u) ^ 4)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((762322538996307099648/123288765625)*(((-49/384)+u) ^ 4)*(((-3/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_11 (u y : ℚ)
    (hu0 : (181 / 1280) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (3 / 80) ≤ y) (hy1 : y ≤ (13 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-181 / 1280) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 80) + y) := by linarith
  have h3 : 0 ≤ ((13 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1914837880309540061184/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((13/320)+(-1*y)) ^ 3))+((6772182611398438551552/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 1)*(((13/320)+(-1*y)) ^ 2))+((8331253858839776919552/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 2)*(((13/320)+(-1*y)) ^ 1))+((3474258550605278429184/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 3))+((2877016225635983425536/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((13/320)+(-1*y)) ^ 3))+((9253325831770153156608/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 1)*(((13/320)+(-1*y)) ^ 2))+((12024082026048676036608/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 2)*(((13/320)+(-1*y)) ^ 1))+((5649185149424906305536/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 3))+((3183752708436022788096/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((13/320)+(-1*y)) ^ 3))+((5104675839517426188288/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 1)*(((13/320)+(-1*y)) ^ 2))+((3915363073153344012288/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 2)*(((13/320)+(-1*y)) ^ 1))+((1996581755275140612096/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 3))+((1129603478403000827904/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((13/320)+(-1*y)) ^ 3))+((2058637144915666010112/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 1)*(((13/320)+(-1*y)) ^ 2))+((1167406060320377536512/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 2)*(((13/320)+(-1*y)) ^ 1))+((238661019666272354304/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 3))+((137161668942693924864/4931550625)*(((-181/1280)+u) ^ 4)*(((13/320)+(-1*y)) ^ 3))+((307097967576735547392/4931550625)*(((-181/1280)+u) ^ 4)*(((-3/80)+y) ^ 1)*(((13/320)+(-1*y)) ^ 2))+((224891659185728520192/4931550625)*(((-181/1280)+u) ^ 4)*(((-3/80)+y) ^ 2)*(((13/320)+(-1*y)) ^ 1))+((54969945461510897664/4931550625)*(((-181/1280)+u) ^ 4)*(((-3/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_12 (u y : ℚ)
    (hu0 : (181 / 1280) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (13 / 320) ≤ y) (hy1 : y ≤ (7 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-181 / 1280) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-13 / 320) + y) := by linarith
  have h3 : 0 ≤ ((7 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((3474258550605278429184/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((12514297444791893655552/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-13/320)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((15138269783302672023552/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-13/320)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((6098580311970456797184/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-13/320)+y) ^ 3))+((5649185149424906305536/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((7/160)+(-1*y)) ^ 3))+((21871028870500761796608/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-13/320)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((28947219520674324676608/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-13/320)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((12726788529108869185536/123288765625)*(((-181/1280)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-13/320)+y) ^ 3))+((1996581755275140612096/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((7/160)+(-1*y)) ^ 3))+((8064127458497499660288/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-13/320)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((13402204610205737484288/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-13/320)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((7336800720186578436096/123288765625)*(((-181/1280)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-13/320)+y) ^ 3))+((238661019666272354304/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((7/160)+(-1*y)) ^ 3))+((264560057677256589312/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-13/320)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((252945139629424115712/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-13/320)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((227334727476999880704/24657753125)*(((-181/1280)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-13/320)+y) ^ 3))+((54969945461510897664/4931550625)*(((-181/1280)+u) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((104928013583336865792/4931550625)*(((-181/1280)+u) ^ 4)*(((-13/320)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((67170676371952238592/4931550625)*(((-181/1280)+u) ^ 4)*(((-13/320)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((17227193159950270464/4931550625)*(((-181/1280)+u) ^ 4)*(((-13/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_13 (u y : ℚ)
    (hu0 : (49 / 384) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (7 / 160) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-49 / 384) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 160) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((7271097560509820928/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((25819131593791094784/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((30463452615812726784/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((11916254948931452928/4931550625)*(((149/960)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 3))+((75339414030770774016/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((286706583041198850048/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((360445392341445378048/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((149095318521417302016/24657753125)*(((-49/384)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 3))+((196181562737725452288/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((889133037956199972864/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((1289736975730263588864/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((596916513857389068288/123288765625)*(((-49/384)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 3))+((860356185585893376/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((20829506423088611328/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((52702416642955542528/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((32751113500492824576/24657753125)*(((-49/384)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 3))+((134587446562111488/4931550625)*(((-49/384)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((161745200747249664/4931550625)*(((-49/384)+u) ^ 4)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((615610571785764864/4931550625)*(((-49/384)+u) ^ 4)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((589364374464626688/4931550625)*(((-49/384)+u) ^ 4)*(((-7/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_14 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (1 / 40) ≤ y) (hy1 : y ≤ (3 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 40) + y) := by linarith
  have h3 : 0 ≤ ((3 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((55460698576951296/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((97746155676530688/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((50600168691007488/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((8371683895428096/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/40)+y) ^ 3))+((2261182192705560576/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((3/80)+(-1*y)) ^ 3))+((4634656571382448128/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((2933673217640214528/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((561386290323326976/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/40)+y) ^ 3))+((32850613263391432704/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((3/80)+(-1*y)) ^ 3))+((76012319928469082112/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((56971721298603866112/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((13819290670726216704/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/40)+y) ^ 3))+((38379520908631670784/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((3/80)+(-1*y)) ^ 3))+((95405118204658532352/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((78099911659102052352/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((21080751897475190784/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/40)+y) ^ 3))+((15488905748436811776/123288765625)*(((-149/960)+u) ^ 4)*(((3/80)+(-1*y)) ^ 3))+((40244241053466083328/123288765625)*(((-149/960)+u) ^ 4)*(((-1/40)+y) ^ 1)*(((3/80)+(-1*y)) ^ 2))+((34653366043701731328/123288765625)*(((-149/960)+u) ^ 4)*(((-1/40)+y) ^ 2)*(((3/80)+(-1*y)) ^ 1))+((9899705185072459776/123288765625)*(((-149/960)+u) ^ 4)*(((-1/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_15 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (3 / 80) ≤ y) (hy1 : y ≤ (7 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 80) + y) := by linarith
  have h3 : 0 ≤ ((7 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1071575538614796288/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((1583679127542104064/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((645779478625419264/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((134587446562111488/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 3))+((46644477966840889344/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((7/160)+(-1*y)) ^ 3))+((83638499924052344832/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((41498548454590021632/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((4523141676898566144/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 3))+((751866803516490743808/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((7/160)+(-1*y)) ^ 3))+((1646331097954477031424/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((1145445104932601831424/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((251123345107415543808/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 3))+((927636735733125414912/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((7/160)+(-1*y)) ^ 3))+((2245497555678954356736/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((1781841589638212468736/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((464077766911583526912/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 3))+((382527770418209636352/123288765625)*(((-149/960)+u) ^ 4)*(((7/160)+(-1*y)) ^ 3))+((978741489654407725056/123288765625)*(((-149/960)+u) ^ 4)*(((-3/80)+y) ^ 1)*(((7/160)+(-1*y)) ^ 2))+((828719250511146541056/123288765625)*(((-149/960)+u) ^ 4)*(((-3/80)+y) ^ 2)*(((7/160)+(-1*y)) ^ 1))+((232530280857348452352/123288765625)*(((-149/960)+u) ^ 4)*(((-3/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_16 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (83 / 512))
    (hy0 : (7 / 160) ≤ y) (hy1 : y ≤ (3 / 64)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((83 / 512) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 160) + y) := by linarith
  have h3 : 0 ≤ ((3 / 64) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((275635090559204327424/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((3/64)+(-1*y)) ^ 3))+((579079721403990147072/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((687546016238898511872/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((384334743951296692224/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 3))+((6450374896960130777088/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((3/64)+(-1*y)) ^ 3))+((8483885840259103064064/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((4780010656098485796864/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((2751191462646553509888/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 3))+((81453794998617795723264/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((3/64)+(-1*y)) ^ 3))+((117922424275638076833792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((45491129921241646497792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((9057873755542965387264/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 3))+((3769379929158507823104/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((3/64)+(-1*y)) ^ 3))+((6721940335362335834112/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((3583503373072380198912/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((631891200094792187904/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 3))+((61030878633323790336/197262025)*(((-149/960)+u) ^ 4)*(((3/64)+(-1*y)) ^ 3))+((124922106173762961408/197262025)*(((-149/960)+u) ^ 4)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((81305045382517751808/197262025)*(((-149/960)+u) ^ 4)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((17423349849502580736/197262025)*(((-149/960)+u) ^ 4)*(((-7/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_17 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (7 / 160) ≤ y) (hy1 : y ≤ (3 / 64)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 160) + y) := by linarith
  have h3 : 0 ≤ ((3 / 64) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((61030878633323790336/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((3/64)+(-1*y)) ^ 3))+((124922106173762961408/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((81305045382517751808/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((17423349849502580736/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 3))+((8436795797506250244096/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((3/64)+(-1*y)) ^ 3))+((18262480899390256447488/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((12677505703431170162688/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((2852778769805723959296/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 3))+((431509985124698477297664/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((3/64)+(-1*y)) ^ 3))+((983462966577732122836992/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((727541304698150893780992/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((175624441483862848241664/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 3))+((383366899428593988796416/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((3/64)+(-1*y)) ^ 3))+((911130290767815269941248/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((709114362133115133493248/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((181375174670553052348416/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 3))+((124635108790386322046976/123288765625)*(((-83/512)+u) ^ 4)*(((3/64)+(-1*y)) ^ 3))+((306160826400223477628928/123288765625)*(((-83/512)+u) ^ 4)*(((-7/160)+y) ^ 1)*(((3/64)+(-1*y)) ^ 2))+((247702842740655669116928/123288765625)*(((-83/512)+u) ^ 4)*(((-7/160)+y) ^ 2)*(((3/64)+(-1*y)) ^ 1))+((66183207470556113534976/123288765625)*(((-83/512)+u) ^ 4)*(((-7/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_18 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (83 / 512))
    (hy0 : (3 / 64) ≤ y) (hy1 : y ≤ (31 / 640)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((83 / 512) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 64) + y) := by linarith
  have h3 : 0 ≤ ((31 / 640) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((3074677951610373537792/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((31/640)+(-1*y)) ^ 3))+((11085866717291086872576/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 1)*(((31/640)+(-1*y)) ^ 2))+((13661683421311219531776/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 2)*(((31/640)+(-1*y)) ^ 1))+((5650728014187690196992/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 3))+((22009531701172428079104/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((31/640)+(-1*y)) ^ 3))+((79922850030881983168512/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 1)*(((31/640)+(-1*y)) ^ 2))+((108171982790250266099712/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 2)*(((31/640)+(-1*y)) ^ 1))+((50263356210387751010304/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 3))+((72462990044343723098112/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((31/640)+(-1*y)) ^ 3))+((144118935514580167950336/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 1)*(((31/640)+(-1*y)) ^ 2))+((179076472295696526606336/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 2)*(((31/640)+(-1*y)) ^ 1))+((107455899936781681754112/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 3))+((5055129600758337503232/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((31/640)+(-1*y)) ^ 3))+((8414069711122997968896/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 1)*(((31/640)+(-1*y)) ^ 2))+((4563964998974887428096/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 2)*(((31/640)+(-1*y)) ^ 1))+((1205973121836466962432/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 3))+((139386798796020645888/197262025)*(((-149/960)+u) ^ 4)*(((31/640)+(-1*y)) ^ 3))+((302020413052021899264/197262025)*(((-149/960)+u) ^ 4)*(((-3/64)+y) ^ 1)*(((31/640)+(-1*y)) ^ 2))+((215044559630452260864/197262025)*(((-149/960)+u) ^ 4)*(((-3/64)+y) ^ 2)*(((31/640)+(-1*y)) ^ 1))+((52420477381875007488/197262025)*(((-149/960)+u) ^ 4)*(((-3/64)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_19 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (83 / 512))
    (hy0 : (31 / 640) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((83 / 512) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-31 / 640) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((5650728014187690196992/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((20242684663814921650176/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-31/640)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((24247869202298491109376/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-31/640)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((9656145911228443656192/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-31/640)+y) ^ 3))+((50263356210387751010304/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((193408154472076239962112/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-31/640)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((250395193394533930893312/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-31/640)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((107255086882692481941504/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-31/640)+y) ^ 3))+((107455899936781681754112/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((465658927324993563918336/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-31/640)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((717283845573174242574336/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-31/640)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((359116191296283960410112/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-31/640)+y) ^ 3))+((1205973121836466962432/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((2671873732043914346496/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-31/640)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((4629887177261051805696/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-31/640)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((3164934800279844421632/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-31/640)+y) ^ 3))+((52420477381875007488/197262025)*(((-149/960)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((99478304660797784064/197262025)*(((-149/960)+u) ^ 4)*(((-31/640)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((70887903112712945664/197262025)*(((-149/960)+u) ^ 4)*(((-31/640)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((23839607841214169088/197262025)*(((-149/960)+u) ^ 4)*(((-31/640)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_20 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (3 / 64) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 64) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((17423349849502580736/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((23235053714497732608/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((8782122837722923008/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((2979950980151771136/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-3/64)+y) ^ 3))+((2852778769805723959296/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((4439166915403173593088/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((1785803323334263308288/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((200373345995373674496/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-3/64)+y) ^ 3))+((175624441483862848241664/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((326205344205026195668992/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((180791045591482726612992/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((30246261109064979185664/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-3/64)+y) ^ 3))+((181375174670553052348416/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((379136685890203180597248/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((251174938281991364149248/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((53437630939000435900416/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-3/64)+y) ^ 3))+((66183207470556113534976/123288765625)*(((-83/512)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((149396402082681012092928/123288765625)*(((-83/512)+u) ^ 4)*(((-3/64)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((109547945084274163580928/123288765625)*(((-83/512)+u) ^ 4)*(((-3/64)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((26340832811886865022976/123288765625)*(((-83/512)+u) ^ 4)*(((-3/64)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_21 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (7 / 160) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 160) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((973711787424893140992/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((1862627550228812414976/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((1094323372913185406976/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((205787756342866132992/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-7/160)+y) ^ 3))+((1138886729105387323392/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((2369806485393373003776/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((1557510520782328037376/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((326898018538502356992/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-7/160)+y) ^ 3))+((12154153323945027354624/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((27071778436013690191872/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((19458364668385578319872/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((4543067651376115482624/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-7/160)+y) ^ 3))+((2230718224545563738112/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((5229559600580904615936/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((4006361330651390017536/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((1007833547494129139712/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-7/160)+y) ^ 3))+((3720484493717575237632/123288765625)*(((-649/3840)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((9063398954127106768896/123288765625)*(((-649/3840)+u) ^ 4)*(((-7/160)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((7267645726368047824896/123288765625)*(((-649/3840)+u) ^ 4)*(((-7/160)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((1925127259276916293632/123288765625)*(((-649/3840)+u) ^ 4)*(((-7/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_22 (u y : ℚ)
    (hu0 : (117 / 640) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (3 / 80) ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-117 / 640) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((47815971302276204544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((101237458506773317632/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((68436794335198021632/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((15040056713100908544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/80)+y) ^ 3))+((266573178451568959488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((596389055034369982464/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((431458561802033086464/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((101743684659232063488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/80)+y) ^ 3))+((545839109894346190848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((1278268049213595500544/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((977775361575192428544/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((245500963531143118848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/80)+y) ^ 3))+((485436581102120239104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((1178912479941449613312/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((941467605888538509312/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((248096789609209135104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/80)+y) ^ 3))+((158395282961159356416/123288765625)*(((-117/640)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((395917841067728437248/123288765625)*(((-117/640)+u) ^ 4)*(((-3/80)+y) ^ 1)*(((1/20)+(-1*y)) ^ 2))+((326835825592458805248/123288765625)*(((-117/640)+u) ^ 4)*(((-3/80)+y) ^ 2)*(((1/20)+(-1*y)) ^ 1))+((89340058628289724416/123288765625)*(((-117/640)+u) ^ 4)*(((-3/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_23 (u y : ℚ)
    (hu0 : (101 / 480) ≤ u) (hu1 : u ≤ (77 / 240))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 20)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-101 / 480) + u) := by linarith
  have h1 : 0 ≤ ((77 / 240) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 20) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((29733268837153824/123288765625)*(((77/240)+(-1*u)) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((55102980092069472/123288765625)*(((77/240)+(-1*u)) ^ 4)*(y ^ 1)*(((1/20)+(-1*y)) ^ 2))+((30717942792677472/123288765625)*(((77/240)+(-1*u)) ^ 4)*(y ^ 2)*(((1/20)+(-1*y)) ^ 1))+((5452884437761824/123288765625)*(((77/240)+(-1*u)) ^ 4)*(y ^ 3))+((185885433900094656/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((1/20)+(-1*y)) ^ 3))+((377940837879739968/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(y ^ 1)*(((1/20)+(-1*y)) ^ 2))+((240091444459195968/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(y ^ 2)*(((1/20)+(-1*y)) ^ 1))+((48487183479550656/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(y ^ 3))+((426165862959240192/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((1/20)+(-1*y)) ^ 3))+((933163723285848576/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(y ^ 1)*(((1/20)+(-1*y)) ^ 2))+((655391941853976576/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(y ^ 2)*(((1/20)+(-1*y)) ^ 1))+((149122121227368192/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(y ^ 3))+((423457699706825472/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((1/20)+(-1*y)) ^ 3))+((981709425801820416/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(y ^ 1)*(((1/20)+(-1*y)) ^ 2))+((741418866083164416/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(y ^ 2)*(((1/20)+(-1*y)) ^ 1))+((183688401988169472/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(y ^ 3))+((154078448749472256/123288765625)*(((-101/480)+u) ^ 4)*(((1/20)+(-1*y)) ^ 3))+((373286901120480768/123288765625)*(((-101/480)+u) ^ 4)*(y ^ 1)*(((1/20)+(-1*y)) ^ 2))+((297303766712544768/123288765625)*(((-101/480)+u) ^ 4)*(y ^ 2)*(((1/20)+(-1*y)) ^ 1))+((78235026741536256/123288765625)*(((-101/480)+u) ^ 4)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_24 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (3 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((3 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((857010027834114048/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((3422027943084294144/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((4501871616426246144/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((1938048094776066048/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((2062575778872950784/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((3/40)+(-1*y)) ^ 3))+((8987733050571620352/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((12745236006124388352/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((5825076110425718784/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((1458532525961392128/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((3/40)+(-1*y)) ^ 3))+((7541202774576144384/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((12208162349348112384/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((6133327979533360128/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((52455995616887808/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((3/40)+(-1*y)) ^ 3))+((423196880150989824/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((898145830731316224/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((528496386997214208/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((575551146938112/4931550625)*(((-1/10)+u) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((6228538408033536/4931550625)*(((-1/10)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((21646316821652736/4931550625)*(((-1/10)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((16050301864557312/4931550625)*(((-1/10)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_25 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (83 / 512))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (17 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((83 / 512) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((17 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1207018238903555457024/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((4801196849557376335872/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((6339030978855721500672/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((51794070316209143808/93048125)*(((83/512)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((13406885860336560242688/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((17/320)+(-1*y)) ^ 3))+((58063174394395559460864/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((83097205373324350193664/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((725388841304007376896/465240625)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((44889523912035495051264/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((17/320)+(-1*y)) ^ 3))+((224684753815025894817792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((368920840927693784481792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((3569075172377829900288/2326203125)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((395616850034980552704/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((17/320)+(-1*y)) ^ 3))+((2403079855999562022912/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((5072761051074854387712/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((57853703364839866368/93048125)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((2979950980151771136/197262025)*(((-149/960)+u) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((9097583043187703808/197262025)*(((-149/960)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((23865974125427294208/197262025)*(((-149/960)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((335054227732365312/3721925)*(((-149/960)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_26 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (2543 / 15360))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (33 / 640)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((2543 / 15360) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((33 / 640) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((381433725459426705408/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((33/640)+(-1*y)) ^ 3))+((1154395902953153101824/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1632031780872256487424/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((859222115497314091008/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((31895580416675250438144/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((33/640)+(-1*y)) ^ 3))+((58281612447628847480832/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((67752426119975751647232/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((41381685041029834604544/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((1806370503497188689051648/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((33/640)+(-1*y)) ^ 3))+((2566119178009134124498944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1475551149738424421842944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((716377378770389386395648/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((2182528504914605563183104/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((33/640)+(-1*y)) ^ 3))+((3672197585641054050189312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1974815457716526290829312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((485530642974282603823104/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((935172222979451831451648/123288765625)*(((-83/512)+u) ^ 4)*(((33/640)+(-1*y)) ^ 3))+((1841683648148806585810944/123288765625)*(((-83/512)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1173117466604221517266944/123288765625)*(((-83/512)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((266702357601113162907648/123288765625)*(((-83/512)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_27 (u y : ℚ)
    (hu0 : (2543 / 15360) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (33 / 640)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-2543 / 15360) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((33 / 640) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((935172222979451831451648/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((33/640)+(-1*y)) ^ 3))+((1841683648148806585810944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1173117466604221517266944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((266702357601113162907648/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((1059769855784201817686016/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((33/640)+(-1*y)) ^ 3))+((2212254319909879727259648/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((1482024855023449169461248/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((329617643566924539887616/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((11155332825516399264792576/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((33/640)+(-1*y)) ^ 3))+((24733341219734167882825728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((17781477601940583091273728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((4204050103351409673240576/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((2032652315987813068701696/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((33/640)+(-1*y)) ^ 3))+((4734988422782995490930688/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((3610073476938215391756288/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((907815023320008329527296/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((3371626599921518722940928/123288765625)*(((-2543/15360)+u) ^ 4)*(((33/640)+(-1*y)) ^ 3))+((8161251214253287784054784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((33/640)+(-1*y)) ^ 2))+((6505958959935404359286784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((33/640)+(-1*y)) ^ 1))+((1716431663039436898172928/123288765625)*(((-2543/15360)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_28 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (2543 / 15360))
    (hy0 : (33 / 640) ≤ y) (hy1 : y ≤ (17 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((2543 / 15360) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-33 / 640) + y) := by linarith
  have h3 : 0 ≤ ((17 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((859222115497314091008/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((3523300912111628058624/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((4936934165431896244224/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((42886941149742759936/3721925)*(((2543/15360)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 3))+((41381685041029834604544/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((17/320)+(-1*y)) ^ 3))+((180537684126203255980032/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((283852128460083856146432/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((2730404157111662542848/93048125)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 3))+((716377378770389386395648/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((17/320)+(-1*y)) ^ 3))+((2822713122883911896530944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((5260443124300109073874944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((59522307240198055919616/2326203125)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 3))+((485530642974282603823104/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((17/320)+(-1*y)) ^ 3))+((938368400129169332109312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((1599303470466340132749312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((21638678854635060461568/2326203125)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 3))+((266702357601113162907648/123288765625)*(((-83/512)+u) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((427096679002457460178944/123288765625)*(((-83/512)+u) ^ 4)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((349642072945278471634944/123288765625)*(((-83/512)+u) ^ 4)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((67406218479950364672/43890625)*(((-83/512)+u) ^ 4)*(((-33/640)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_29 (u y : ℚ)
    (hu0 : (2543 / 15360) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (33 / 640) ≤ y) (hy1 : y ≤ (17 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-2543 / 15360) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-33 / 640) + y) := by linarith
  have h3 : 0 ≤ ((17 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((266702357601113162907648/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((427096679002457460178944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((349642072945278471634944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((67406218479950364672/43890625)*(((649/3840)+(-1*u)) ^ 4)*(((-33/640)+y) ^ 3))+((329617643566924539887616/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((17/320)+(-1*y)) ^ 3))+((495681006378098069864448/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((239566622619177528066048/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((1388311556172778831872/465240625)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-33/640)+y) ^ 3))+((4204050103351409673240576/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((17/320)+(-1*y)) ^ 3))+((7442823018167874948169728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((4056032052188751596617728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((15430944018884557012992/2326203125)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-33/640)+y) ^ 3))+((907815023320008329527296/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((17/320)+(-1*y)) ^ 3))+((1836816662981834585407488/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((1188474794870233878233088/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((4897185063875150610432/465240625)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-33/640)+y) ^ 3))+((1716431663039436898172928/123288765625)*(((-2543/15360)+u) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((3792631018301217029750784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-33/640)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((2734595330984913124982784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-33/640)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((12424401757715747045376/2326203125)*(((-2543/15360)+u) ^ 4)*(((-33/640)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_30 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (83 / 512))
    (hy0 : (17 / 320) ≤ y) (hy1 : y ≤ (9 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((83 / 512) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-17 / 320) + y) := by linarith
  have h3 : 0 ≤ ((9 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((51794070316209143808/93048125)*(((83/512)+(-1*u)) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((10131483381698786230272/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((12386101655243505795072/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((4999937358860988186624/4931550625)*(((83/512)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 3))+((725388841304007376896/465240625)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((9/160)+(-1*y)) ^ 3))+((147576446161349995659264/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((187021655970446850392064/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((77895510148056285708288/24657753125)*(((-149/960)+u) ^ 1)*(((83/512)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 3))+((3569075172377829900288/2326203125)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((9/160)+(-1*y)) ^ 3))+((766045063888456123809792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1018933199736550573473792/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((442084493095441034379264/123288765625)*(((-149/960)+u) ^ 2)*(((83/512)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 3))+((57853703364839866368/93048125)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((9/160)+(-1*y)) ^ 3))+((13324716618944223117312/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((18906990991738299482112/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((8649468884356829282304/4931550625)*(((-149/960)+u) ^ 3)*(((83/512)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 3))+((335054227732365312/3721925)*(((-149/960)+u) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((82681270293464875008/197262025)*(((-149/960)+u) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((126728175379262865408/197262025)*(((-149/960)+u) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((61814311163037351936/197262025)*(((-149/960)+u) ^ 4)*(((-17/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_31 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (2543 / 15360))
    (hy0 : (17 / 320) ≤ y) (hy1 : y ≤ (7 / 128)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((2543 / 15360) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-17 / 320) + y) := by linarith
  have h3 : 0 ≤ ((7 / 128) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((42886941149742759936/3721925)*(((2543/15360)+(-1*u)) ^ 4)*(((7/128)+(-1*y)) ^ 3))+((8701113120186301415424/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((11051658821620438401024/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((4623706094489287262208/197262025)*(((2543/15360)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 3))+((2730404157111662542848/93048125)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((7/128)+(-1*y)) ^ 3))+((584416393501424832479232/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((781666214208885208645632/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((341976531986386170937344/4931550625)*(((-83/512)+u) ^ 1)*(((2543/15360)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 3))+((59522307240198055919616/2326203125)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((7/128)+(-1*y)) ^ 3))+((13667650578082872708562944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((19637128030449439165906944/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((9124734639640973821083648/123288765625)*(((-83/512)+u) ^ 2)*(((2543/15360)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 3))+((21638678854635060461568/2326203125)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((7/128)+(-1*y)) ^ 3))+((5281796405307609094029312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((8303354269811707254669312/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((4168792109783961165103104/123288765625)*(((-83/512)+u) ^ 3)*(((2543/15360)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 3))+((67406218479950364672/43890625)*(((-83/512)+u) ^ 4)*(((7/128)+(-1*y)) ^ 3))+((786422333315804974546944/123288765625)*(((-83/512)+u) ^ 4)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((1300657199743510466002944/123288765625)*(((-83/512)+u) ^ 4)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((703675250304132465819648/123288765625)*(((-83/512)+u) ^ 4)*(((-17/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_32 (u y : ℚ)
    (hu0 : (2543 / 15360) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (17 / 320) ≤ y) (hy1 : y ≤ (7 / 128)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-2543 / 15360) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-17 / 320) + y) := by linarith
  have h3 : 0 ≤ ((7 / 128) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((67406218479950364672/43890625)*(((649/3840)+(-1*u)) ^ 4)*(((7/128)+(-1*y)) ^ 3))+((786422333315804974546944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((1300657199743510466002944/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((703675250304132465819648/123288765625)*(((649/3840)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 3))+((1388311556172778831872/465240625)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((7/128)+(-1*y)) ^ 3))+((201916452243766140469248/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((420380665627275294670848/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((292121978529819712290816/24657753125)*(((-2543/15360)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 3))+((15430944018884557012992/2326203125)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((7/128)+(-1*y)) ^ 3))+((851008145816537533513728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((1032775205423446821961728/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((1000187988236386010136576/123288765625)*(((-2543/15360)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 3))+((4897185063875150610432/465240625)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((7/128)+(-1*y)) ^ 3))+((368830055442064015884288/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((197527184125494860709888/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((88325590245789187178496/24657753125)*(((-2543/15360)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 3))+((12424401757715747045376/2326203125)*(((-2543/15360)+u) ^ 4)*(((7/128)+(-1*y)) ^ 3))+((1216364427968694435446784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-17/320)+y) ^ 1)*(((7/128)+(-1*y)) ^ 2))+((756169212268779650678784/123288765625)*(((-2543/15360)+u) ^ 4)*(((-17/320)+y) ^ 2)*(((7/128)+(-1*y)) ^ 1))+((198395394894821408636928/123288765625)*(((-2543/15360)+u) ^ 4)*(((-17/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_33 (u y : ℚ)
    (hu0 : (83 / 512) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (7 / 128) ≤ y) (hy1 : y ≤ (9 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-83 / 512) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 128) + y) := by linarith
  have h3 : 0 ≤ ((9 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((288981630905580453888/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((1043161109082205323264/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/128)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1248684435473499684864/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/128)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((494514489304298815488/197262025)*(((649/3840)+(-1*u)) ^ 4)*(((-7/128)+y) ^ 3))+((13848903407740225978368/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((9/160)+(-1*y)) ^ 3))+((54458011305458444795904/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/128)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((70315296515464787656704/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/128)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((29707146786005128839168/4931550625)*(((-83/512)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-7/128)+y) ^ 3))+((158834788433799804813312/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((9/160)+(-1*y)) ^ 3))+((781614944881447618215936/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/128)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1197774661308717581991936/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/128)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((575030623099815368589312/123288765625)*(((-83/512)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-7/128)+y) ^ 3))+((5604645179912889827328/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((9/160)+(-1*y)) ^ 3))+((99215684068237963689984/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/128)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((256034671773113577897984/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/128)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((162447836761447704035328/123288765625)*(((-83/512)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-7/128)+y) ^ 3))+((12399712180926338039808/123288765625)*(((-83/512)+u) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((27137697318759300071424/123288765625)*(((-83/512)+u) ^ 4)*(((-7/128)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((35777019851964546023424/123288765625)*(((-83/512)+u) ^ 4)*(((-7/128)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((21045117053869183991808/123288765625)*(((-83/512)+u) ^ 4)*(((-7/128)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_34 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (17 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((17 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1646302050742929063936/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((3031065736690439159808/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((1705913468014171127808/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((6066602420759642112/2326203125)*(((117/640)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((2615184148308018855936/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((17/320)+(-1*y)) ^ 3))+((5538286584256772702208/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((3701979722477936836608/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((14701595105157414912/465240625)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((36344541211008923860992/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((17/320)+(-1*y)) ^ 3))+((85716976775997844094976/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((65968834025710676606976/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((313183519920395403264/2326203125)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((8062668379953033117696/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((17/320)+(-1*y)) ^ 3))+((20256562387183088959488/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((16805794798028102565888/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((87022912899549560832/465240625)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((15401018074215330349056/123288765625)*(((-649/3840)+u) ^ 4)*(((17/320)+(-1*y)) ^ 3))+((40233998428496795271168/123288765625)*(((-649/3840)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((17/320)+(-1*y)) ^ 2))+((34871921192791119495168/123288765625)*(((-649/3840)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((17/320)+(-1*y)) ^ 1))+((189421449657133105152/2326203125)*(((-649/3840)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_35 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (1351 / 7680))
    (hy0 : (17 / 320) ≤ y) (hy1 : y ≤ (9 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((1351 / 7680) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-17 / 320) + y) := by linarith
  have h3 : 0 ≤ ((9 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((97065638732154273792/2326203125)*(((1351/7680)+(-1*u)) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((3572257628598321020928/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1052336067790192508928/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((2630639631733647998976/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 3))+((782195081670605144064/2326203125)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((9/160)+(-1*y)) ^ 3))+((46069616095681486258176/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((5327959384586034610176/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((739137458688220987392/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 3))+((2280428244089257918464/2326203125)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((9/160)+(-1*y)) ^ 3))+((198240138936524994379776/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((90518872345300219723776/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((13178301477998695022592/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 3))+((2612543881197876805632/2326203125)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((9/160)+(-1*y)) ^ 3))+((274148970719349617983488/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((170848628832597783871488/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((35189190916946836586496/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 3))+((1017294112021823029248/2326203125)*(((-649/3840)+u) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((118413986333893559058432/123288765625)*(((-649/3840)+u) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((84613175888079176466432/123288765625)*(((-649/3840)+u) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((20121985960564637958144/123288765625)*(((-649/3840)+u) ^ 4)*(((-17/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_36 (u y : ℚ)
    (hu0 : (1351 / 7680) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (17 / 320) ≤ y) (hy1 : y ≤ (9 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1351 / 7680) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-17 / 320) + y) := by linarith
  have h3 : 0 ≤ ((9 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1017294112021823029248/2326203125)*(((117/640)+(-1*u)) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((118413986333893559058432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((84613175888079176466432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((20121985960564637958144/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-17/320)+y) ^ 3))+((5525809014976707428352/2326203125)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((9/160)+(-1*y)) ^ 3))+((673162919951798854483968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((506056778272035627859968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((125786696767570267078656/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-17/320)+y) ^ 3))+((11020223645425749786624/2326203125)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((9/160)+(-1*y)) ^ 3))+((1395281986633872703881216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1096143320663613751689216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((284970819029868986499072/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-17/320)+y) ^ 3))+((9542402905010241798144/2326203125)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((9/160)+(-1*y)) ^ 3))+((1246350853702816965328896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((1014185612423975084752896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((273607328188012934725632/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-17/320)+y) ^ 3))+((3030743194514129682432/2326203125)*(((-1351/7680)+u) ^ 4)*(((9/160)+(-1*y)) ^ 3))+((405825596770835327090688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-17/320)+y) ^ 1)*(((9/160)+(-1*y)) ^ 2))+((339493690228303554674688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-17/320)+y) ^ 2)*(((9/160)+(-1*y)) ^ 1))+((94303818659811500752896/123288765625)*(((-1351/7680)+u) ^ 4)*(((-17/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_37 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (9 / 160) ≤ y) (hy1 : y ≤ (1 / 16)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-9 / 160) + y) := by linarith
  have h3 : 0 ≤ ((1 / 16) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((39062010616101470208/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((158025257181733453824/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((210086112133748097024/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((91137450477940113408/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 3))+((435877133741350060032/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((1/16)+(-1*y)) ^ 3))+((1949124221859282026496/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((2817413491661873872896/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((1304461174078341906432/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 3))+((1417681810697060892672/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((1/16)+(-1*y)) ^ 3))+((7712286794409131606016/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((12890354939138600534016/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((6597983938767329820672/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 3))+((235073442683026046976/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((1/16)+(-1*y)) ^ 3))+((2084846702204886908928/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((4622342865531895676928/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((2774074505658034814976/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 3))+((20551872122919124992/123288765625)*(((-149/960)+u) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((168524098047050366976/123288765625)*(((-149/960)+u) ^ 4)*(((-9/160)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((567877091857183358976/123288765625)*(((-149/960)+u) ^ 4)*(((-9/160)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((420285012166652116992/123288765625)*(((-149/960)+u) ^ 4)*(((-9/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_38 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (1351 / 7680))
    (hy0 : (9 / 160) ≤ y) (hy1 : y ≤ (37 / 640)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((1351 / 7680) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-9 / 160) + y) := by linarith
  have h3 : 0 ≤ ((37 / 640) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((21045117053869183991808/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((37/640)+(-1*y)) ^ 3))+((90493682471250557927424/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 1)*(((37/640)+(-1*y)) ^ 2))+((136571022557331323879424/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 2)*(((37/640)+(-1*y)) ^ 1))+((67128539479687549943808/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 3))+((5913099669505767899136/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((37/640)+(-1*y)) ^ 3))+((5297110974431817105408/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 1)*(((37/640)+(-1*y)) ^ 2))+((68117142345494490513408/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 2)*(((37/640)+(-1*y)) ^ 1))+((68757585881810041307136/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 3))+((105426411823989560180736/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((37/640)+(-1*y)) ^ 3))+((112343363826752141918208/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 1)*(((37/640)+(-1*y)) ^ 2))+((21882089541376883294208/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 2)*(((37/640)+(-1*y)) ^ 1))+((15002008671107101556736/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 3))+((281513527335574692691968/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((37/640)+(-1*y)) ^ 3))+((583416357679694981627904/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 1)*(((37/640)+(-1*y)) ^ 2))+((398330704962655005179904/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 2)*(((37/640)+(-1*y)) ^ 1))+((96452581718745916243968/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 3))+((160975887684517103665152/123288765625)*(((-649/3840)+u) ^ 4)*(((37/640)+(-1*y)) ^ 3))+((385938791028010260627456/123288765625)*(((-649/3840)+u) ^ 4)*(((-9/160)+y) ^ 1)*(((37/640)+(-1*y)) ^ 2))+((308057103881327450259456/123288765625)*(((-649/3840)+u) ^ 4)*(((-9/160)+y) ^ 2)*(((37/640)+(-1*y)) ^ 1))+((83100409007056693297152/123288765625)*(((-649/3840)+u) ^ 4)*(((-9/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_39 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (1351 / 7680))
    (hy0 : (37 / 640) ≤ y) (hy1 : y ≤ (19 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((1351 / 7680) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-37 / 640) + y) := by linarith
  have h3 : 0 ≤ ((19 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((67128539479687549943808/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((19/320)+(-1*y)) ^ 3))+((266200214320793975783424/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-37/640)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((349752065998175861735424/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-37/640)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((150686473496807035895808/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-37/640)+y) ^ 3))+((68757585881810041307136/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((19/320)+(-1*y)) ^ 3))+((344428372945365757329408/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-37/640)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((557919572174174350737408/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-37/640)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((282273239951860234715136/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-37/640)+y) ^ 3))+((15002008671107101556736/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((19/320)+(-1*y)) ^ 3))+((68129962485265726046208/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-37/640)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((204839109714529827422208/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-37/640)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((151748027032864002932736/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-37/640)+y) ^ 3))+((96452581718745916243968/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((19/320)+(-1*y)) ^ 3))+((180384785349820492283904/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-37/640)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((147524518454025955835904/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-37/640)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((63617021923162579795968/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-37/640)+y) ^ 3))+((83100409007056693297152/123288765625)*(((-649/3840)+u) ^ 4)*(((19/320)+(-1*y)) ^ 3))+((190545350161012709523456/123288765625)*(((-649/3840)+u) ^ 4)*(((-37/640)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((150915283587380779155456/123288765625)*(((-649/3840)+u) ^ 4)*(((-37/640)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((43476550902647162929152/123288765625)*(((-649/3840)+u) ^ 4)*(((-37/640)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_40 (u y : ℚ)
    (hu0 : (1351 / 7680) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (9 / 160) ≤ y) (hy1 : y ≤ (19 / 320)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1351 / 7680) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-9 / 160) + y) := by linarith
  have h3 : 0 ≤ ((19 / 320) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((20121985960564637958144/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((19/320)+(-1*y)) ^ 3))+((36118739875308651282432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((21425114308352508690432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((5434568862830895366144/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-9/160)+y) ^ 3))+((125786696767570267078656/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((19/320)+(-1*y)) ^ 3))+((248663402333385974611968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((158376168074499547987968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((35524423162251840454656/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-9/160)+y) ^ 3))+((284970819029868986499072/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((19/320)+(-1*y)) ^ 3))+((613681593515600167305216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((430358532337845535113216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((101685389644677554307072/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-9/160)+y) ^ 3))+((273607328188012934725632/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((19/320)+(-1*y)) ^ 3))+((627458356704102523600896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((472896342263071843024896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((119070529248294254149632/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-9/160)+y) ^ 3))+((94303818659811500752896/123288765625)*(((-1351/7680)+u) ^ 4)*(((19/320)+(-1*y)) ^ 3))+((226329221730565449842688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-9/160)+y) ^ 1)*(((19/320)+(-1*y)) ^ 2))+((179496659775359117426688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-9/160)+y) ^ 2)*(((19/320)+(-1*y)) ^ 1))+((47477592597699568336896/123288765625)*(((-1351/7680)+u) ^ 4)*(((-9/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_41 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (1351 / 7680))
    (hy0 : (19 / 320) ≤ y) (hy1 : y ≤ (1 / 16)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((1351 / 7680) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-19 / 320) + y) := by linarith
  have h3 : 0 ≤ ((1 / 16) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((18835809187100879486976/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((82084266184363949948928/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((117038856214856941436928/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((53796481557331470974976/123288765625)*(((1351/7680)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 3))+((35284154993982529339392/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((1/16)+(-1*y)) ^ 3))+((178077501902299176370176/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((288007013048949644722176/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((145238120981874597691392/123288765625)*(((-649/3840)+u) ^ 1)*(((1351/7680)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 3))+((18968503379108000366592/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((1/16)+(-1*y)) ^ 3))+((119506752983339546443776/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((238955907906754131787776/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((138454529435015385710592/123288765625)*(((-649/3840)+u) ^ 2)*(((1351/7680)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 3))+((7952127740395322474496/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((1/16)+(-1*y)) ^ 3))+((34688020050051413311488/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((83613063984545019199488/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((56901878775100128362496/123288765625)*(((-649/3840)+u) ^ 3)*(((1351/7680)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 3))+((5434568862830895366144/123288765625)*(((-649/3840)+u) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((11182298868632863506432/123288765625)*(((-649/3840)+u) ^ 4)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((15633108995869360914432/123288765625)*(((-649/3840)+u) ^ 4)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((9891587459289792774144/123288765625)*(((-649/3840)+u) ^ 4)*(((-19/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_42 (u y : ℚ)
    (hu0 : (1351 / 7680) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (19 / 320) ≤ y) (hy1 : y ≤ (1 / 16)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1351 / 7680) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-19 / 320) + y) := by linarith
  have h3 : 0 ≤ ((1 / 16) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((5434568862830895366144/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((11182298868632863506432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((15633108995869360914432/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((9891587459289792774144/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-19/320)+y) ^ 3))+((35524423162251840454656/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((1/16)+(-1*y)) ^ 3))+((54770370899011494739968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((41451807982409868115968/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((22230820899218213830656/123288765625)*(((-1351/7680)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-19/320)+y) ^ 3))+((101685389644677554307072/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((1/16)+(-1*y)) ^ 3))+((179753805530219790729216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((112472139900348678537216/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((34441355807369642115072/123288765625)*(((-1351/7680)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-19/320)+y) ^ 3))+((119070529248294254149632/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((1/16)+(-1*y)) ^ 3))+((241526833226693681872896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((164719338631346201296896/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((42288250154258773573632/123288765625)*(((-1351/7680)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-19/320)+y) ^ 3))+((47477592597699568336896/123288765625)*(((-1351/7680)+u) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((105368895810838292594688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-19/320)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((78073693801523800178688/123288765625)*(((-1351/7680)+u) ^ 4)*(((-19/320)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((20188726481479475920896/123288765625)*(((-1351/7680)+u) ^ 4)*(((-19/320)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_43 (u y : ℚ)
    (hu0 : (117 / 640) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (1 / 16)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-117 / 640) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((1 / 16) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((15040056713100908544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((411387659309574144/2326203125)*(((101/480)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((7970961723192133632/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((1232222075285612544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((101743684659232063488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((1/16)+(-1*y)) ^ 3))+((3377425399119986688/2326203125)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((91479023737022398464/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((14320161682895167488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((245500963531143118848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((1/16)+(-1*y)) ^ 3))+((9343970181352194048/2326203125)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((313178165286543212544/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((63603250481220046848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((248096789609209135104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((1/16)+(-1*y)) ^ 3))+((10322889278617288704/2326203125)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((390203531697805197312/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((91292272100298031104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((89340058628289724416/123288765625)*(((-117/640)+u) ^ 4)*(((1/16)+(-1*y)) ^ 3))+((3947255210892066816/2326203125)*(((-117/640)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((1/16)+(-1*y)) ^ 2))+((160655242237369909248/123288765625)*(((-117/640)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((1/16)+(-1*y)) ^ 1))+((40817565830780092416/123288765625)*(((-117/640)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_44 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (649 / 3840))
    (hy0 : (1 / 16) ≤ y) (hy1 : y ≤ (11 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((649 / 3840) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 16) + y) := by linarith
  have h3 : 0 ≤ ((11 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((91137450477940113408/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((336738590733892583424/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((411330214382022426624/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((165743659035893956608/4931550625)*(((649/3840)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 3))+((1304461174078341906432/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((11/160)+(-1*y)) ^ 3))+((5009353552808177565696/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((6333004344151889412096/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((2628406735956453752832/24657753125)*(((-149/960)+u) ^ 1)*(((649/3840)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 3))+((6597983938767329820672/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((11/160)+(-1*y)) ^ 3))+((26697548693465378390016/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((35326674303062687318016/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((15229343531705438748672/123288765625)*(((-149/960)+u) ^ 2)*(((649/3840)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 3))+((2774074505658034814976/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((11/160)+(-1*y)) ^ 3))+((12022104168416313212928/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((16884369307973721980928/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((7637844544863443582976/123288765625)*(((-149/960)+u) ^ 3)*(((649/3840)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 3))+((420285012166652116992/123288765625)*(((-149/960)+u) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((1953832981142729342976/123288765625)*(((-149/960)+u) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((2940435876618142334976/123288765625)*(((-149/960)+u) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((1407268053875665108992/123288765625)*(((-149/960)+u) ^ 4)*(((-1/16)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_45 (u y : ℚ)
    (hu0 : (649 / 3840) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (1 / 16) ≤ y) (hy1 : y ≤ (11 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-649 / 3840) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 16) + y) := by linarith
  have h3 : 0 ≤ ((11 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((420285012166652116992/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((1953832981142729342976/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((2940435876618142334976/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((1407268053875665108992/123288765625)*(((117/640)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 3))+((117641118335036424192/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((11/160)+(-1*y)) ^ 3))+((721711936145104306176/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((1327823540994283339776/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((724059977228375457792/24657753125)*(((-649/3840)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 3))+((40377196818771738624/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((11/160)+(-1*y)) ^ 3))+((1456915230393003343872/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((4590919494055771471872/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((3176709555540739866624/123288765625)*(((-649/3840)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 3))+((5971241222811942912/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((11/160)+(-1*y)) ^ 3))+((166477078441230336/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((224638369517438631936/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((230756726539889344512/24657753125)*(((-649/3840)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 3))+((157724425636558405632/123288765625)*(((-649/3840)+u) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((199618365080216272896/123288765625)*(((-649/3840)+u) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((231928692382917328896/123288765625)*(((-649/3840)+u) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((190430746257659461632/123288765625)*(((-649/3840)+u) ^ 4)*(((-1/16)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_46 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (11 / 160) ≤ y) (hy1 : y ≤ (3 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-11 / 160) + y) := by linarith
  have h3 : 0 ≤ ((3 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((10358978689743372288/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((36445733739583832064/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((42521352602283147264/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((16435509109306687488/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 3))+((121371268199689273344/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((3/40)+(-1*y)) ^ 3))+((450764834156677496832/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((551850073914095173632/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((222475123136626950144/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 3))+((432920056469514743808/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((3/40)+(-1*y)) ^ 3))+((1784014148504749031424/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((2379789466366073831424/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((1028837908943639543808/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 3))+((96615267523015974912/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((3/40)+(-1*y)) ^ 3))+((497274797285426036736/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((779915435769484148736/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((379352903226274086912/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 3))+((11901921641103716352/123288765625)*(((-149/960)+u) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((56915986572689965056/123288765625)*(((-149/960)+u) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((97317034415028781056/123288765625)*(((-149/960)+u) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((52327719065842532352/123288765625)*(((-149/960)+u) ^ 4)*(((-11/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_47 (u y : ℚ)
    (hu0 : (117 / 640) ≤ u) (hu1 : u ≤ (151 / 768))
    (hy0 : (1 / 16) ≤ y) (hy1 : y ≤ (11 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-117 / 640) + u) := by linarith
  have h1 : 0 ≤ ((151 / 768) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 16) + y) := by linarith
  have h3 : 0 ≤ ((11 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((157724425636558405632/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((199618365080216272896/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((231928692382917328896/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((190430746257659461632/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 3))+((1231939198978407530496/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((11/160)+(-1*y)) ^ 3))+((1596114535249524031488/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((732237691476145471488/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((369662337361828970496/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 3))+((3646626175411815186432/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((11/160)+(-1*y)) ^ 3))+((6242761679964956983296/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((3418057025722628407296/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((824345669527886610432/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 3))+((852442068520211447808/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((11/160)+(-1*y)) ^ 3))+((1719380059741387751424/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((1133595251291741159424/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((266983724774564855808/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 3))+((67604951094553264128/4931550625)*(((-117/640)+u) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((150064371976380432384/4931550625)*(((-117/640)+u) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((110048109613101072384/4931550625)*(((-117/640)+u) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((27605175291273904128/4931550625)*(((-117/640)+u) ^ 4)*(((-1/16)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_48 (u y : ℚ)
    (hu0 : (151 / 768) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (1 / 16) ≤ y) (hy1 : y ≤ (11 / 160)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-151 / 768) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 16) + y) := by linarith
  have h3 : 0 ≤ ((11 / 160) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((67604951094553264128/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((150064371976380432384/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((110048109613101072384/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((27605175291273904128/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-1/16)+y) ^ 3))+((1851755975261919117312/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((11/160)+(-1*y)) ^ 3))+((4283194819313829543936/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((3268329133232301735936/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((837223286876391309312/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-1/16)+y) ^ 3))+((18636334776537430228992/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((11/160)+(-1*y)) ^ 3))+((44699983073551583870976/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((35439065254831037054976/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((9377939101055283412992/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-1/16)+y) ^ 3))+((16292002267098777649152/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((11/160)+(-1*y)) ^ 3))+((40263626181231384723456/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((32962763024390756499456/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((8992837087294949425152/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-1/16)+y) ^ 3))+((5224648426339851829248/123288765625)*(((-151/768)+u) ^ 4)*(((11/160)+(-1*y)) ^ 3))+((13228982415337659039744/123288765625)*(((-151/768)+u) ^ 4)*(((-1/16)+y) ^ 1)*(((11/160)+(-1*y)) ^ 2))+((11115115205891922591744/123288765625)*(((-151/768)+u) ^ 4)*(((-1/16)+y) ^ 2)*(((11/160)+(-1*y)) ^ 1))+((3111209875172515381248/123288765625)*(((-151/768)+u) ^ 4)*(((-1/16)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_49 (u y : ℚ)
    (hu0 : (117 / 640) ≤ u) (hu1 : u ≤ (151 / 768))
    (hy0 : (11 / 160) ≤ y) (hy1 : y ≤ (3 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-117 / 640) + u) := by linarith
  have h1 : 0 ≤ ((151 / 768) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-11 / 160) + y) := by linarith
  have h3 : 0 ≤ ((3 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((190430746257659461632/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((910655785163039440896/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((1557072550640460496896/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((837243505053480517632/123288765625)*(((151/768)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 3))+((369662337361828970496/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((3/40)+(-1*y)) ^ 3))+((1485736332694828351488/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((3103111817686889791488/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((1988637804510690410496/123288765625)*(((-117/640)+u) ^ 1)*(((151/768)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 3))+((824345669527886610432/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((3/40)+(-1*y)) ^ 3))+((1528016991444691255296/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((2462681611409082679296/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((1761434437850678034432/123288765625)*(((-117/640)+u) ^ 2)*(((151/768)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 3))+((266983724774564855808/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((3/40)+(-1*y)) ^ 3))+((468307097355647975424/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((388803751869201383424/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((187806843992118263808/24657753125)*(((-117/640)+u) ^ 3)*(((151/768)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 3))+((27605175291273904128/4931550625)*(((-117/640)+u) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((55582942134542352384/4931550625)*(((-117/640)+u) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((41134037019262992384/4931550625)*(((-117/640)+u) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((13172756735994544128/4931550625)*(((-117/640)+u) ^ 4)*(((-11/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_50 (u y : ℚ)
    (hu0 : (151 / 768) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (11 / 160) ≤ y) (hy1 : y ≤ (3 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-151 / 768) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-11 / 160) + y) := by linarith
  have h3 : 0 ≤ ((3 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((27605175291273904128/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((55582942134542352384/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((41134037019262992384/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((13172756735994544128/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-11/160)+y) ^ 3))+((837223286876391309312/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((3/40)+(-1*y)) ^ 3))+((1755010588026046119936/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((1256557728901318311936/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((339103425447663501312/24657753125)*(((-151/768)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-11/160)+y) ^ 3))+((9377939101055283412992/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((3/40)+(-1*y)) ^ 3))+((20828569351500663422976/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((15478991266890836606976/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((4030883159683856596992/123288765625)*(((-151/768)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-11/160)+y) ^ 3))+((8992837087294949425152/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((3/40)+(-1*y)) ^ 3))+((20994259499378940051456/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((16326619131207751827456/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((4326894696160561201152/123288765625)*(((-151/768)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-11/160)+y) ^ 3))+((3111209875172515381248/123288765625)*(((-151/768)+u) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((7552144045143169695744/123288765625)*(((-151/768)+u) ^ 4)*(((-11/160)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((6103040093840153247744/123288765625)*(((-151/768)+u) ^ 4)*(((-11/160)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((1662534582147898933248/123288765625)*(((-151/768)+u) ^ 4)*(((-11/160)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_51 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (149 / 960))
    (hy0 : (3 / 40) ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((149 / 960) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 40) + y) := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1938048094776066048/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((7126416952230150144/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((8671118614692102144/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((3483944150838018048/123288765625)*(((149/960)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 3))+((5825076110425718784/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((1/10)+(-1*y)) ^ 3))+((22205220656429924352/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((27907702351182692352/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((11532555181178486784/123288765625)*(((-1/10)+u) ^ 1)*(((149/960)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 3))+((6133327979533360128/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((1/10)+(-1*y)) ^ 3))+((24591805527852048384/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((32308489131584016384/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((13857847462065328128/123288765625)*(((-1/10)+u) ^ 2)*(((149/960)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 3))+((528496386997214208/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((1/10)+(-1*y)) ^ 3))+((2272832491251969024/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((3172570201192295424/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1429325537737540608/24657753125)*(((-1/10)+u) ^ 3)*(((149/960)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 3))+((16050301864557312/4931550625)*(((-1/10)+u) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((74655494365691136/4931550625)*(((-1/10)+u) ^ 4)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((112246893496110336/4931550625)*(((-1/10)+u) ^ 4)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((53698673298976512/4931550625)*(((-1/10)+u) ^ 4)*(((-3/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_52 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (117 / 640))
    (hy0 : (3 / 40) ≤ y) (hy1 : y ≤ (7 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((117 / 640) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 40) + y) := by linarith
  have h3 : 0 ≤ ((7 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((2054438638663335936/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((7859609597399236608/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((9910681210277265408/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((4106421808405364736/4931550625)*(((117/640)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 3))+((27809390392078368768/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((7/80)+(-1*y)) ^ 3))+((112321995050181525504/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((148460846793311944704/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((63966857314728787968/24657753125)*(((-149/960)+u) ^ 1)*(((117/640)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 3))+((128604738617954942976/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((7/80)+(-1*y)) ^ 3))+((562495280970076028928/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((794650817388047228928/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((360902809648726142976/123288765625)*(((-149/960)+u) ^ 2)*(((117/640)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 3))+((47419112903284260864/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((7/80)+(-1*y)) ^ 3))+((231793157187187310592/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((359080293377161838592/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((174803246312458788864/123288765625)*(((-149/960)+u) ^ 3)*(((117/640)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 3))+((6540964883230316544/123288765625)*(((-149/960)+u) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((34539425345315653632/123288765625)*(((-149/960)+u) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((59088493511020357632/123288765625)*(((-149/960)+u) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((31114782631335020544/123288765625)*(((-149/960)+u) ^ 4)*(((-3/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_53 (u y : ℚ)
    (hu0 : (117 / 640) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (3 / 40) ≤ y) (hy1 : y ≤ (7 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-117 / 640) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 40) + y) := by linarith
  have h3 : 0 ≤ ((7 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((6540964883230316544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((34539425345315653632/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((59088493511020357632/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((31114782631335020544/123288765625)*(((101/480)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 3))+((4908606162558271488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((7/80)+(-1*y)) ^ 3))+((44522245575337918464/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((113627654711001022464/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((74115014738221375488/123288765625)*(((-117/640)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 3))+((1073218395776974848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((7/80)+(-1*y)) ^ 3))+((682546134527852544/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((58292901389564780544/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((58838114926013902848/123288765625)*(((-117/640)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 3))+((15653523935386927104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((7/80)+(-1*y)) ^ 3))+((12114873433249677312/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((18167307412338573312/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((21811040474475823104/123288765625)*(((-117/640)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 3))+((12988551423030460416/123288765625)*(((-117/640)+u) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((21536961341021749248/123288765625)*(((-117/640)+u) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((14535381035032117248/123288765625)*(((-117/640)+u) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((6013762259440828416/123288765625)*(((-117/640)+u) ^ 4)*(((-3/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_54 (u y : ℚ)
    (hu0 : (149 / 960) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : (7 / 80) ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-149 / 960) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((256651363025335296/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((920490602509682688/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((1093371653572159488/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((429589386391812096/4931550625)*(((101/480)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 3))+((2862829903834392576/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((1/10)+(-1*y)) ^ 3))+((11007725086688944128/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((13892678885266710528/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((5748971153772158976/24657753125)*(((-149/960)+u) ^ 1)*(((101/480)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 3))+((8785549400865352704/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((1/10)+(-1*y)) ^ 3))+((39502043449290842112/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((56285500485825626112/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((25578282474600136704/123288765625)*(((-149/960)+u) ^ 2)*(((101/480)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 3))+((1222939494449270784/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((1/10)+(-1*y)) ^ 3))+((8700568798911332352/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((16257120106154852352/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((8785928336092790784/123288765625)*(((-149/960)+u) ^ 3)*(((101/480)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 3))+((375860141215051776/123288765625)*(((-149/960)+u) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((1346699532600803328/123288765625)*(((-149/960)+u) ^ 4)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((2222536519636451328/123288765625)*(((-149/960)+u) ^ 4)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1253371574650699776/123288765625)*(((-149/960)+u) ^ 4)*(((-7/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_55 (u y : ℚ)
    (hu0 : (101 / 480) ≤ u) (hu1 : u ≤ (77 / 240))
    (hy0 : (1 / 20) ≤ y) (hy1 : y ≤ (3 / 40)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-101 / 480) + u) := by linarith
  have h1 : 0 ≤ ((77 / 240) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-1 / 20) + y) := by linarith
  have h3 : 0 ≤ ((3 / 40) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((43623075502094592/123288765625)*(((77/240)+(-1*u)) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((73432068588715776/123288765625)*(((77/240)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((36046406311147776/123288765625)*(((77/240)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((6342066124526592/123288765625)*(((77/240)+(-1*u)) ^ 4)*(((-1/20)+y) ^ 3))+((387897467836405248/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((3/40)+(-1*y)) ^ 3))+((785172827427039744/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((493092250144863744/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((96268033554229248/123288765625)*(((-101/480)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-1/20)+y) ^ 3))+((1192976969818945536/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((3/40)+(-1*y)) ^ 3))+((2746828596769348608/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((2054218690601860608/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((501095103351457536/123288765625)*(((-101/480)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-1/20)+y) ^ 3))+((1469507215905355776/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((3/40)+(-1*y)) ^ 3))+((3647107007241443328/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((2985566165966819328/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((808487636630731776/123288765625)*(((-101/480)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-1/20)+y) ^ 3))+((625880213932290048/123288765625)*(((-101/480)+u) ^ 4)*(((3/40)+(-1*y)) ^ 3))+((1627245895845126144/123288765625)*(((-101/480)+u) ^ 4)*(((-1/20)+y) ^ 1)*(((3/40)+(-1*y)) ^ 2))+((1403620045733382144/123288765625)*(((-101/480)+u) ^ 4)*(((-1/20)+y) ^ 2)*(((3/40)+(-1*y)) ^ 1))+((402394076220546048/123288765625)*(((-101/480)+u) ^ 4)*(((-1/20)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_56 (u y : ℚ)
    (hu0 : (101 / 480) ≤ u) (hu1 : u ≤ (17 / 64))
    (hy0 : (3 / 40) ≤ y) (hy1 : y ≤ (7 / 80)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-101 / 480) + u) := by linarith
  have h1 : 0 ≤ ((17 / 64) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 40) + y) := by linarith
  have h3 : 0 ≤ ((7 / 80) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((811784463939403776/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((1346060083813859328/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((908461314689507328/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((375860141215051776/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 3))+((7784723075349479424/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((7/80)+(-1*y)) ^ 3))+((14638361826610102272/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((8630622349731766272/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((1783941635271143424/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 3))+((26494451224361754624/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((7/80)+(-1*y)) ^ 3))+((59228648447174479872/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((43191915501743695872/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((10468555823330970624/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 3))+((6799520667182211072/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((7/80)+(-1*y)) ^ 3))+((16649897525760393216/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((13484936839734153216/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((3636059733955971072/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 3))+((580667813082077184/4931550625)*(((-101/480)+u) ^ 4)*(((7/80)+(-1*y)) ^ 3))+((1497398189468055552/4931550625)*(((-101/480)+u) ^ 4)*(((-3/40)+y) ^ 1)*(((7/80)+(-1*y)) ^ 2))+((1283069741769879552/4931550625)*(((-101/480)+u) ^ 4)*(((-3/40)+y) ^ 2)*(((7/80)+(-1*y)) ^ 1))+((366417157783901184/4931550625)*(((-101/480)+u) ^ 4)*(((-3/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_57 (u y : ℚ)
    (hu0 : (101 / 480) ≤ u) (hu1 : u ≤ (17 / 64))
    (hy0 : (7 / 80) ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-101 / 480) + u) := by linarith
  have h1 : 0 ≤ ((17 / 64) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-7 / 80) + y) := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((375860141215051776/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((1346699532600803328/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((2222536519636451328/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1253371574650699776/123288765625)*(((17/64)+(-1*u)) ^ 4)*(((-7/80)+y) ^ 3))+((1783941635271143424/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((1/10)+(-1*y)) ^ 3))+((2073027461895094272/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((1523172050936758272/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1241044261112807424/123288765625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 3)*(((-7/80)+y) ^ 3))+((10468555823330970624/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((1/10)+(-1*y)) ^ 3))+((19619419438242127872/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((12083656320171343872/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((2943630249660186624/123288765625)*(((-101/480)+u) ^ 2)*(((17/64)+(-1*u)) ^ 2)*(((-7/80)+y) ^ 3))+((3636059733955971072/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((1/10)+(-1*y)) ^ 3))+((8331421564001673216/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((6342866974295433216/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1649004897049731072/24657753125)*(((-101/480)+u) ^ 3)*(((17/64)+(-1*u)) ^ 1)*(((-7/80)+y) ^ 3))+((366417157783901184/4931550625)*(((-101/480)+u) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((915433204933527552/4931550625)*(((-101/480)+u) ^ 4)*(((-7/80)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((762125115795351552/4931550625)*(((-101/480)+u) ^ 4)*(((-7/80)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((213186861045725184/4931550625)*(((-101/480)+u) ^ 4)*(((-7/80)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_58 (u y : ℚ)
    (hu0 : (17 / 64) ≤ u) (hu1 : u ≤ (77 / 240))
    (hy0 : (3 / 40) ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-17 / 64) + u) := by linarith
  have h1 : 0 ≤ ((77 / 240) + (-1 * u)) := by linarith
  have h2 : 0 ≤ ((-3 / 40) + y) := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((72583476635259648/4931550625)*(((77/240)+(-1*u)) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((156599117461234944/4931550625)*(((77/240)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((110586206056690944/4931550625)*(((77/240)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((26648357630715648/4931550625)*(((77/240)+(-1*u)) ^ 4)*(((-3/40)+y) ^ 3))+((2053398982012609536/24657753125)*(((-17/64)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((1/10)+(-1*y)) ^ 3))+((4651310567202628608/24657753125)*(((-17/64)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((3456108335087428608/24657753125)*(((-17/64)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((859808693097409536/24657753125)*(((-17/64)+u) ^ 1)*(((77/240)+(-1*u)) ^ 3)*(((-3/40)+y) ^ 3))+((21363689882267716608/123288765625)*(((-17/64)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((1/10)+(-1*y)) ^ 3))+((50451589441995853824/123288765625)*(((-17/64)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((39248579155028557824/123288765625)*(((-17/64)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((10173199995700420608/123288765625)*(((-17/64)+u) ^ 2)*(((77/240)+(-1*u)) ^ 2)*(((-3/40)+y) ^ 3))+((19344511532103327744/123288765625)*(((-17/64)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((1/10)+(-1*y)) ^ 3))+((47266698401417183232/123288765625)*(((-17/64)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((38181379945404383232/123288765625)*(((-17/64)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((10267833968890527744/123288765625)*(((-17/64)+u) ^ 3)*(((77/240)+(-1*u)) ^ 1)*(((-3/40)+y) ^ 3))+((6438305219528736768/123288765625)*(((-17/64)+u) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((16171910585438306304/123288765625)*(((-17/64)+u) ^ 4)*(((-3/40)+y) ^ 1)*(((1/10)+(-1*y)) ^ 2))+((13463914040930402304/123288765625)*(((-17/64)+u) ^ 4)*(((-3/40)+y) ^ 2)*(((1/10)+(-1*y)) ^ 1))+((3732544073420832768/123288765625)*(((-17/64)+u) ^ 4)*(((-3/40)+y) ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_cross_cell_59 (u y : ℚ)
    (hu0 : (77 / 240) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  have h0 : 0 ≤ ((-77 / 240) + u) := by linarith
  have h1 : 0 ≤ ((13 / 24) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) = ((1203737880855252/123288765625)*(((13/24)+(-1*u)) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((2221394187441756/123288765625)*(((13/24)+(-1*u)) ^ 4)*(y ^ 1)*(((1/10)+(-1*y)) ^ 2))+((1236740692317756/123288765625)*(((13/24)+(-1*u)) ^ 4)*(y ^ 2)*(((1/10)+(-1*y)) ^ 1))+((227816410731252/123288765625)*(((13/24)+(-1*u)) ^ 4)*(y ^ 3))+((7828328012343876/123288765625)*(((-77/240)+u) ^ 1)*(((13/24)+(-1*u)) ^ 3)*(((1/10)+(-1*y)) ^ 3))+((15827890366751628/123288765625)*(((-77/240)+u) ^ 1)*(((13/24)+(-1*u)) ^ 3)*(y ^ 1)*(((1/10)+(-1*y)) ^ 2))+((10009468616471628/123288765625)*(((-77/240)+u) ^ 1)*(((13/24)+(-1*u)) ^ 3)*(y ^ 2)*(((1/10)+(-1*y)) ^ 1))+((2049532812063876/123288765625)*(((-77/240)+u) ^ 1)*(((13/24)+(-1*u)) ^ 3)*(y ^ 3))+((18770789762387532/123288765625)*(((-77/240)+u) ^ 2)*(((13/24)+(-1*u)) ^ 2)*(((1/10)+(-1*y)) ^ 3))+((40865410231846596/123288765625)*(((-77/240)+u) ^ 2)*(((13/24)+(-1*u)) ^ 2)*(y ^ 1)*(((1/10)+(-1*y)) ^ 2))+((28532797136530596/123288765625)*(((-77/240)+u) ^ 2)*(((13/24)+(-1*u)) ^ 2)*(y ^ 2)*(((1/10)+(-1*y)) ^ 1))+((6505296192071532/123288765625)*(((-77/240)+u) ^ 2)*(((13/24)+(-1*u)) ^ 2)*(y ^ 3))+((3929146750930368/24657753125)*(((-77/240)+u) ^ 3)*(((13/24)+(-1*u)) ^ 1)*(((1/10)+(-1*y)) ^ 3))+((9072181570759104/24657753125)*(((-77/240)+u) ^ 3)*(((13/24)+(-1*u)) ^ 1)*(y ^ 1)*(((1/10)+(-1*y)) ^ 2))+((6823590888727104/24657753125)*(((-77/240)+u) ^ 3)*(((13/24)+(-1*u)) ^ 1)*(y ^ 2)*(((1/10)+(-1*y)) ^ 1))+((1690613568898368/24657753125)*(((-77/240)+u) ^ 3)*(((13/24)+(-1*u)) ^ 1)*(y ^ 3))+((303153599644848/4931550625)*(((-77/240)+u) ^ 4)*(((1/10)+(-1*y)) ^ 3))+((733596456134544/4931550625)*(((-77/240)+u) ^ 4)*(y ^ 1)*(((1/10)+(-1*y)) ^ 2))+((583832113334544/4931550625)*(((-77/240)+u) ^ 4)*(y ^ 2)*(((1/10)+(-1*y)) ^ 1))+((153951756844848/4931550625)*(((-77/240)+u) ^ 4)*(y ^ 3)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem high_cross (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((191444387/100000000000)+((-94231013/3125000000)*u)+((1/16)*(y ^ 3))+((29/100)*(y ^ 2))+((439787/10000000)*y)+((2512707/3906250)*(u ^ 4))+((175376827/312500000)*(u ^ 3))+((1367629453/25000000000)*(u ^ 2))+((-3987649/2500000)*y*(u ^ 2))+((-717371/2500000)*u*y)+((-26414/15625)*y*(u ^ 3))+((1/4)*u*(y ^ 3))+((1/4)*(u ^ 2)*(y ^ 3))+((29/25)*u*(y ^ 2))+((29/25)*(u ^ 2)*(y ^ 2))) := by
  by_cases hU1 : u ≤ (77 / 240)
  ·
    by_cases hY2 : y ≤ (1 / 20)
    ·
      by_cases hU3 : u ≤ (101 / 480)
      ·
        by_cases hY4 : y ≤ (1 / 40)
        ·
          by_cases hU5 : u ≤ (149 / 960)
          ·
            by_cases hY6 : y ≤ (1 / 80)
            ·
              exact high_cross_cell_0 u y hu0 hU5 hy0 hY6
            ·
              by_cases hU7 : u ≤ (49 / 384)
              ·
                exact high_cross_cell_1 u y hu0 hU7 (le_of_not_ge hY6) hY4
              ·
                exact high_cross_cell_2 u y (le_of_not_ge hU7) hU5 (le_of_not_ge hY6) hY4
          ·
            exact high_cross_cell_3 u y (le_of_not_ge hU5) hU3 hy0 hY4
        ·
          by_cases hU5 : u ≤ (149 / 960)
          ·
            by_cases hY6 : y ≤ (3 / 80)
            ·
              by_cases hU7 : u ≤ (49 / 384)
              ·
                exact high_cross_cell_4 u y hu0 hU7 (le_of_not_ge hY4) hY6
              ·
                by_cases hY8 : y ≤ (1 / 32)
                ·
                  by_cases hU9 : u ≤ (181 / 1280)
                  ·
                    exact high_cross_cell_5 u y (le_of_not_ge hU7) hU9 (le_of_not_ge hY4) hY8
                  ·
                    exact high_cross_cell_6 u y (le_of_not_ge hU9) hU5 (le_of_not_ge hY4) hY8
                ·
                  by_cases hU9 : u ≤ (181 / 1280)
                  ·
                    exact high_cross_cell_7 u y (le_of_not_ge hU7) hU9 (le_of_not_ge hY8) hY6
                  ·
                    exact high_cross_cell_8 u y (le_of_not_ge hU9) hU5 (le_of_not_ge hY8) hY6
            ·
              by_cases hU7 : u ≤ (49 / 384)
              ·
                exact high_cross_cell_9 u y hu0 hU7 (le_of_not_ge hY6) hY2
              ·
                by_cases hY8 : y ≤ (7 / 160)
                ·
                  by_cases hU9 : u ≤ (181 / 1280)
                  ·
                    exact high_cross_cell_10 u y (le_of_not_ge hU7) hU9 (le_of_not_ge hY6) hY8
                  ·
                    by_cases hY10 : y ≤ (13 / 320)
                    ·
                      exact high_cross_cell_11 u y (le_of_not_ge hU9) hU5 (le_of_not_ge hY6) hY10
                    ·
                      exact high_cross_cell_12 u y (le_of_not_ge hU9) hU5 (le_of_not_ge hY10) hY8
                ·
                  exact high_cross_cell_13 u y (le_of_not_ge hU7) hU5 (le_of_not_ge hY8) hY2
          ·
            by_cases hY6 : y ≤ (3 / 80)
            ·
              exact high_cross_cell_14 u y (le_of_not_ge hU5) hU3 (le_of_not_ge hY4) hY6
            ·
              by_cases hU7 : u ≤ (117 / 640)
              ·
                by_cases hY8 : y ≤ (7 / 160)
                ·
                  exact high_cross_cell_15 u y (le_of_not_ge hU5) hU7 (le_of_not_ge hY6) hY8
                ·
                  by_cases hU9 : u ≤ (649 / 3840)
                  ·
                    by_cases hY10 : y ≤ (3 / 64)
                    ·
                      by_cases hU11 : u ≤ (83 / 512)
                      ·
                        exact high_cross_cell_16 u y (le_of_not_ge hU5) hU11 (le_of_not_ge hY8) hY10
                      ·
                        exact high_cross_cell_17 u y (le_of_not_ge hU11) hU9 (le_of_not_ge hY8) hY10
                    ·
                      by_cases hU11 : u ≤ (83 / 512)
                      ·
                        by_cases hY12 : y ≤ (31 / 640)
                        ·
                          exact high_cross_cell_18 u y (le_of_not_ge hU5) hU11 (le_of_not_ge hY10) hY12
                        ·
                          exact high_cross_cell_19 u y (le_of_not_ge hU5) hU11 (le_of_not_ge hY12) hY2
                      ·
                        exact high_cross_cell_20 u y (le_of_not_ge hU11) hU9 (le_of_not_ge hY10) hY2
                  ·
                    exact high_cross_cell_21 u y (le_of_not_ge hU9) hU7 (le_of_not_ge hY8) hY2
              ·
                exact high_cross_cell_22 u y (le_of_not_ge hU7) hU3 (le_of_not_ge hY6) hY2
      ·
        exact high_cross_cell_23 u y (le_of_not_ge hU3) hU1 hy0 hY2
    ·
      by_cases hU3 : u ≤ (101 / 480)
      ·
        by_cases hY4 : y ≤ (3 / 40)
        ·
          by_cases hU5 : u ≤ (149 / 960)
          ·
            exact high_cross_cell_24 u y hu0 hU5 (le_of_not_ge hY2) hY4
          ·
            by_cases hY6 : y ≤ (1 / 16)
            ·
              by_cases hU7 : u ≤ (117 / 640)
              ·
                by_cases hY8 : y ≤ (9 / 160)
                ·
                  by_cases hU9 : u ≤ (649 / 3840)
                  ·
                    by_cases hY10 : y ≤ (17 / 320)
                    ·
                      by_cases hU11 : u ≤ (83 / 512)
                      ·
                        exact high_cross_cell_25 u y (le_of_not_ge hU5) hU11 (le_of_not_ge hY2) hY10
                      ·
                        by_cases hY12 : y ≤ (33 / 640)
                        ·
                          by_cases hU13 : u ≤ (2543 / 15360)
                          ·
                            exact high_cross_cell_26 u y (le_of_not_ge hU11) hU13 (le_of_not_ge hY2) hY12
                          ·
                            exact high_cross_cell_27 u y (le_of_not_ge hU13) hU9 (le_of_not_ge hY2) hY12
                        ·
                          by_cases hU13 : u ≤ (2543 / 15360)
                          ·
                            exact high_cross_cell_28 u y (le_of_not_ge hU11) hU13 (le_of_not_ge hY12) hY10
                          ·
                            exact high_cross_cell_29 u y (le_of_not_ge hU13) hU9 (le_of_not_ge hY12) hY10
                    ·
                      by_cases hU11 : u ≤ (83 / 512)
                      ·
                        exact high_cross_cell_30 u y (le_of_not_ge hU5) hU11 (le_of_not_ge hY10) hY8
                      ·
                        by_cases hY12 : y ≤ (7 / 128)
                        ·
                          by_cases hU13 : u ≤ (2543 / 15360)
                          ·
                            exact high_cross_cell_31 u y (le_of_not_ge hU11) hU13 (le_of_not_ge hY10) hY12
                          ·
                            exact high_cross_cell_32 u y (le_of_not_ge hU13) hU9 (le_of_not_ge hY10) hY12
                        ·
                          exact high_cross_cell_33 u y (le_of_not_ge hU11) hU9 (le_of_not_ge hY12) hY8
                  ·
                    by_cases hY10 : y ≤ (17 / 320)
                    ·
                      exact high_cross_cell_34 u y (le_of_not_ge hU9) hU7 (le_of_not_ge hY2) hY10
                    ·
                      by_cases hU11 : u ≤ (1351 / 7680)
                      ·
                        exact high_cross_cell_35 u y (le_of_not_ge hU9) hU11 (le_of_not_ge hY10) hY8
                      ·
                        exact high_cross_cell_36 u y (le_of_not_ge hU11) hU7 (le_of_not_ge hY10) hY8
                ·
                  by_cases hU9 : u ≤ (649 / 3840)
                  ·
                    exact high_cross_cell_37 u y (le_of_not_ge hU5) hU9 (le_of_not_ge hY8) hY6
                  ·
                    by_cases hY10 : y ≤ (19 / 320)
                    ·
                      by_cases hU11 : u ≤ (1351 / 7680)
                      ·
                        by_cases hY12 : y ≤ (37 / 640)
                        ·
                          exact high_cross_cell_38 u y (le_of_not_ge hU9) hU11 (le_of_not_ge hY8) hY12
                        ·
                          exact high_cross_cell_39 u y (le_of_not_ge hU9) hU11 (le_of_not_ge hY12) hY10
                      ·
                        exact high_cross_cell_40 u y (le_of_not_ge hU11) hU7 (le_of_not_ge hY8) hY10
                    ·
                      by_cases hU11 : u ≤ (1351 / 7680)
                      ·
                        exact high_cross_cell_41 u y (le_of_not_ge hU9) hU11 (le_of_not_ge hY10) hY6
                      ·
                        exact high_cross_cell_42 u y (le_of_not_ge hU11) hU7 (le_of_not_ge hY10) hY6
              ·
                exact high_cross_cell_43 u y (le_of_not_ge hU7) hU3 (le_of_not_ge hY2) hY6
            ·
              by_cases hU7 : u ≤ (117 / 640)
              ·
                by_cases hY8 : y ≤ (11 / 160)
                ·
                  by_cases hU9 : u ≤ (649 / 3840)
                  ·
                    exact high_cross_cell_44 u y (le_of_not_ge hU5) hU9 (le_of_not_ge hY6) hY8
                  ·
                    exact high_cross_cell_45 u y (le_of_not_ge hU9) hU7 (le_of_not_ge hY6) hY8
                ·
                  exact high_cross_cell_46 u y (le_of_not_ge hU5) hU7 (le_of_not_ge hY8) hY4
              ·
                by_cases hY8 : y ≤ (11 / 160)
                ·
                  by_cases hU9 : u ≤ (151 / 768)
                  ·
                    exact high_cross_cell_47 u y (le_of_not_ge hU7) hU9 (le_of_not_ge hY6) hY8
                  ·
                    exact high_cross_cell_48 u y (le_of_not_ge hU9) hU3 (le_of_not_ge hY6) hY8
                ·
                  by_cases hU9 : u ≤ (151 / 768)
                  ·
                    exact high_cross_cell_49 u y (le_of_not_ge hU7) hU9 (le_of_not_ge hY8) hY4
                  ·
                    exact high_cross_cell_50 u y (le_of_not_ge hU9) hU3 (le_of_not_ge hY8) hY4
        ·
          by_cases hU5 : u ≤ (149 / 960)
          ·
            exact high_cross_cell_51 u y hu0 hU5 (le_of_not_ge hY4) hy1
          ·
            by_cases hY6 : y ≤ (7 / 80)
            ·
              by_cases hU7 : u ≤ (117 / 640)
              ·
                exact high_cross_cell_52 u y (le_of_not_ge hU5) hU7 (le_of_not_ge hY4) hY6
              ·
                exact high_cross_cell_53 u y (le_of_not_ge hU7) hU3 (le_of_not_ge hY4) hY6
            ·
              exact high_cross_cell_54 u y (le_of_not_ge hU5) hU3 (le_of_not_ge hY6) hy1
      ·
        by_cases hY4 : y ≤ (3 / 40)
        ·
          exact high_cross_cell_55 u y (le_of_not_ge hU3) hU1 (le_of_not_ge hY2) hY4
        ·
          by_cases hU5 : u ≤ (17 / 64)
          ·
            by_cases hY6 : y ≤ (7 / 80)
            ·
              exact high_cross_cell_56 u y (le_of_not_ge hU3) hU5 (le_of_not_ge hY4) hY6
            ·
              exact high_cross_cell_57 u y (le_of_not_ge hU3) hU5 (le_of_not_ge hY6) hy1
          ·
            exact high_cross_cell_58 u y (le_of_not_ge hU5) hU1 (le_of_not_ge hY4) hy1
  ·
    exact high_cross_cell_59 u y (le_of_not_ge hU1) hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_regular_cell_0 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (101 / 480))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((101 / 480) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((7353/2500000)+((-11863/625000)*u)+((961/31250)*(u ^ 2))) = ((4862304/43890625)*(((101/480)+(-1*u)) ^ 2))+((4624524/43890625)*(((-1/10)+u) ^ 1)*(((101/480)+(-1*u)) ^ 1))+((2223889/87781250)*(((-1/10)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_regular_cell_1 (u y : ℚ)
    (hu0 : (101 / 480) ≤ u) (hu1 : u ≤ (17 / 64))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  have h0 : 0 ≤ ((-101 / 480) + u) := by linarith
  have h1 : 0 ≤ ((17 / 64) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((7353/2500000)+((-11863/625000)*u)+((961/31250)*(u ^ 2))) = ((4447778/43890625)*(((17/64)+(-1*u)) ^ 2))+((4094286/43890625)*(((-101/480)+u) ^ 1)*(((17/64)+(-1*u)) ^ 1))+((398493/17556250)*(((-101/480)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_regular_cell_2 (u y : ℚ)
    (hu0 : (17 / 64) ≤ u) (hu1 : u ≤ (563 / 1920))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  have h0 : 0 ≤ ((-17 / 64) + u) := by linarith
  have h1 : 0 ≤ ((563 / 1920) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((7353/2500000)+((-11863/625000)*u)+((961/31250)*(u ^ 2))) = ((796986/8778125)*(((563/1920)+(-1*u)) ^ 2))+((3766218/43890625)*(((-17/64)+u) ^ 1)*(((563/1920)+(-1*u)) ^ 1))+((90481/3511250)*(((-17/64)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_regular_cell_3 (u y : ℚ)
    (hu0 : (563 / 1920) ≤ u) (hu1 : u ≤ (77 / 240))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  have h0 : 0 ≤ ((-563 / 1920) + u) := by linarith
  have h1 : 0 ≤ ((77 / 240) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((7353/2500000)+((-11863/625000)*u)+((961/31250)*(u ^ 2))) = ((90481/3511250)*(((77/240)+(-1*u)) ^ 2))+((757832/43890625)*(((-563/1920)+u) ^ 1)*(((77/240)+(-1*u)) ^ 1))+((976544/43890625)*(((-563/1920)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_regular_cell_4 (u y : ℚ)
    (hu0 : (77 / 240) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  have h0 : 0 ≤ ((-77 / 240) + u) := by linarith
  have h1 : 0 ≤ ((13 / 24) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((7353/2500000)+((-11863/625000)*u)+((961/31250)*(u ^ 2))) = ((30517/87781250)*(((13/24)+(-1*u)) ^ 2))+((179924/43890625)*(((-77/240)+u) ^ 1)*(((13/24)+(-1*u)) ^ 1))+((302878/8778125)*(((-77/240)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem high_regular (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((7353 / 2500000) + ((-11863 / 625000) * u) + ((961 / 31250) * (u ^ 2))) := by
  by_cases hU1 : u ≤ (77 / 240)
  ·
    by_cases hU2 : u ≤ (101 / 480)
    ·
      exact high_regular_cell_0 u y hu0 hU2 hy0 hy1
    ·
      by_cases hU3 : u ≤ (17 / 64)
      ·
        exact high_regular_cell_1 u y (le_of_not_ge hU2) hU3 hy0 hy1
      ·
        by_cases hU4 : u ≤ (563 / 1920)
        ·
          exact high_regular_cell_2 u y (le_of_not_ge hU3) hU4 hy0 hy1
        ·
          exact high_regular_cell_3 u y (le_of_not_ge hU4) hU1 hy0 hy1
  ·
    exact high_regular_cell_4 u y (le_of_not_ge hU1) hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_lambda_cell_0 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((239787 / 5000000) + ((4836 / 15625) * (u ^ 2)) + ((425471 / 2500000) * u)) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((13 / 24) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((239787/5000000)+((4836/15625)*(u ^ 2))+((425471/2500000)*u)) = ((15316038/43890625)*(((13/24)+(-1*u)) ^ 2))+((214783761/175562500)*(((-1/10)+u) ^ 1)*(((13/24)+(-1*u)) ^ 1))+((41571381/35112500)*(((-1/10)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem high_lambda (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((239787 / 5000000) + ((4836 / 15625) * (u ^ 2)) + ((425471 / 2500000) * u)) := by
  exact high_lambda_cell_0 u y hu0 hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_order_cell_0 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((999389 / 7500000) + ((5953 / 15625) * (u ^ 2)) + ((2317337 / 3750000) * u)) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((13 / 24) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((999389/7500000)+((5953/15625)*(u ^ 2))+((2317337/3750000)*u)) = ((44742924/43890625)*(((13/24)+(-1*u)) ^ 2))+((316934989/87781250)*(((-1/10)+u) ^ 1)*(((13/24)+(-1*u)) ^ 1))+((52178619/17556250)*(((-1/10)+u) ^ 2)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem high_order (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
    0 ≤ ((999389 / 7500000) + ((5953 / 15625) * (u ^ 2)) + ((2317337 / 3750000) * u)) := by
  exact high_order_cell_0 u y hu0 hu1 hy0 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem high_tail_cell_0 (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((-1/6400000000)+((-10886706869/25000000000000)*(u ^ 2))+((-450287/200000000000)*u)+((116310791/976562500)*(u ^ 6))+((2010098869/19531250000)*(u ^ 5))+((8003244099/3125000000000)*(u ^ 3))+((52463504541/1562500000000)*(u ^ 4))) := by
  have h0 : 0 ≤ ((-1 / 10) + u) := by linarith
  have h1 : 0 ≤ ((13 / 24) + (-1 * u)) := by linarith
  have h2 : 0 ≤ y := by linarith
  have h3 : 0 ≤ ((1 / 10) + (-1 * y)) := by linarith
  have heq : ((-1/6400000000)+((-10886706869/25000000000000)*(u ^ 2))+((-450287/200000000000)*u)+((116310791/976562500)*(u ^ 6))+((2010098869/19531250000)*(u ^ 5))+((8003244099/3125000000000)*(u ^ 3))+((52463504541/1562500000000)*(u ^ 4))) = ((1813017733424064/5411220978759765625)*(((13/24)+(-1*u)) ^ 6))+((68961524192421264/5411220978759765625)*(((-1/10)+u) ^ 1)*(((13/24)+(-1*u)) ^ 5))+((823191139997456391/5411220978759765625)*(((-1/10)+u) ^ 2)*(((13/24)+(-1*u)) ^ 4))+((177592570193042289/216448839150390625)*(((-1/10)+u) ^ 3)*(((13/24)+(-1*u)) ^ 3))+((1903547717466331257/865795356601562500)*(((-1/10)+u) ^ 4)*(((13/24)+(-1*u)) ^ 2))+((24912306968051037/8657953566015625)*(((-1/10)+u) ^ 5)*(((13/24)+(-1*u)) ^ 1))+((25604092274834677/17315907132031250)*(((-1/10)+u) ^ 6)) := by ring
  rw [heq]
  positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem high_tail (u y : ℚ)
    (hu0 : (1 / 10) ≤ u) (hu1 : u ≤ (13 / 24))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10)) :
  0 ≤ ((-1/6400000000)+((-10886706869/25000000000000)*(u ^ 2))+((-450287/200000000000)*u)+((116310791/976562500)*(u ^ 6))+((2010098869/19531250000)*(u ^ 5))+((8003244099/3125000000000)*(u ^ 3))+((52463504541/1562500000000)*(u ^ 4))) := by
  exact high_tail_cell_0 u y hu0 hu1 hy0 hy1
end Erdos128CubicAlgebra
/- A generic form of the independent-neighborhood induction in @iskamag's
PR #10355. The separator is an explicit hypothesis, not an axiom. -/
namespace Erdos128AbstractPotential
open Finset SimpleGraph Erdos128R2Excerpt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma moment_step {W : Type} [DecidableEq W] (S : Finset W)
    (k M : ℕ) (F : ℚ → ℚ) (hN : k < #S) (hM : 0 < M)
    (d Sv : W → ℕ)
    (hsum_d : ∑ v ∈ S, d v = 2 * M)
    (hsum_Sv : ∑ v ∈ S, Sv v = ∑ v ∈ S, (d v) ^ 2)
    (hd0 : ∀ v ∈ S, d v = 0 → Sv v = 0)
    (T : ℚ)
    (hb1 : ∀ v ∈ S, 1 ≤ d v → d v ≤ #S - k →
      (Sv v : ℚ) - (d v : ℚ)^2 < (M : ℚ) - F ((#S-d v-k : ℕ) : ℚ) - (d v : ℚ)^2)
    (hb2 : ∀ v ∈ S, #S - k < d v →
      (Sv v : ℚ) - (d v : ℚ)^2 < ((M : ℚ)-T) / ((#S-k : ℕ) : ℚ) * (d v : ℚ) - (d v : ℚ)^2)
    (hsep : ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ ((#S-k : ℕ) : ℚ) →
        (M : ℚ) - F (((#S-k : ℕ) : ℚ)-x) - x^2 ≤ lam*(x-2*(M : ℚ)/(#S : ℚ))) ∧
      (∀ x : ℚ, ((#S-k : ℕ) : ℚ) ≤ x →
        ((M : ℚ)-T) / ((#S-k : ℕ) : ℚ) * x - x^2 ≤ lam*(x-2*(M : ℚ)/(#S : ℚ)))) : False := by
  set N : ℚ := (#S : ℚ)
  set Mq : ℚ := (M : ℚ)
  set u : ℚ := ((#S-k : ℕ) : ℚ)
  set dbar : ℚ := 2 * Mq / N
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < #S by omega)
  have hdbar_pos : 0 < dbar := by dsimp [dbar, Mq]; positivity
  obtain ⟨lam, hlam0, hP1_le, hP2_le⟩ := hsep
  have hex_pos : ∃ v0 ∈ S, 1 ≤ d v0 := by
    by_contra hall0
    push Not at hall0
    have hzero : ∑ v ∈ S, d v = 0 := Finset.sum_eq_zero (fun v hv => by have := hall0 v hv; omega)
    omega
  obtain ⟨v0, hv0S, hv0_pos⟩ := hex_pos
  have hsub_cast : ∀ x : ℕ, x ≤ #S-k → ((#S-x-k : ℕ) : ℚ) = u - (x : ℚ) := by
    intro x hx
    have hnat : (#S-x-k)+x = #S-k := by omega
    have hq : ((#S-x-k : ℕ) : ℚ)+(x : ℚ)=u := by dsimp [u]; exact_mod_cast hnat
    linarith
  have hbound_pos : ∀ v ∈ S, 1 ≤ d v → ((Sv v : ℚ) - (d v : ℚ)^2) < lam*((d v : ℚ)-dbar) := by
    intro v hv hdv1
    by_cases hdv_u : d v ≤ #S-k
    · have h1 := hb1 v hv hdv1 hdv_u
      rw [hsub_cast (d v) hdv_u] at h1
      exact h1.trans_le (hP1_le _ (Nat.cast_nonneg _) (by dsimp [u]; exact_mod_cast hdv_u))
    · exact (hb2 v hv (by omega)).trans_le (hP2_le _ (by dsimp [u]; exact_mod_cast (show #S-k ≤ d v by omega)))
  have hle_all : ∀ v ∈ S, ((Sv v : ℚ) - (d v : ℚ)^2) ≤ lam*((d v : ℚ)-dbar) := by
    intro v hv
    by_cases hdv0 : d v = 0
    · rw [hd0 v hv hdv0, hdv0]; simp
      exact mul_nonpos_of_nonpos_of_nonneg hlam0 hdbar_pos.le
    · exact (hbound_pos v hv (by omega)).le
  have hsum_lt := Finset.sum_lt_sum hle_all ⟨v0, hv0S, hbound_pos v0 hv0S hv0_pos⟩
  have hLHS0 : ∑ v ∈ S, ((Sv v : ℚ) - (d v : ℚ)^2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ v ∈ S, (Sv v : ℚ)) = ((∑ v ∈ S, Sv v : ℕ) : ℚ) := by simp
    have h2 : (∑ v ∈ S, (d v : ℚ)^2) = ((∑ v ∈ S, (d v)^2 : ℕ) : ℚ) := by simp
    rw [h1,h2,hsum_Sv]; ring
  have hRHS0 : ∑ v ∈ S, lam*((d v : ℚ)-dbar) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ v ∈ S, (d v : ℚ)) = ((∑ v ∈ S, d v : ℕ) : ℚ) := by simp
    rw [h1,hsum_d]
    have h2 : ((2*M : ℕ) : ℚ) = 2*Mq := by push_cast; rfl
    have h3 : ((#S : ℕ) : ℚ) = N := rfl
    rw [h2,h3]
    dsimp only [dbar]
    field_simp [hN_pos.ne']
    ring
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem induce_edgeSet_gt_potential {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (F : ℚ → ℚ) (hF0 : F 0 ≤ (Fintype.card V : ℚ)^2 / 50)
    (hstep : ∀ N M : ℕ, Fintype.card V / 2 < N → N ≤ Fintype.card V →
      Fintype.card V^2 < 50*M → (M : ℚ) ≤ F (((N-Fintype.card V/2 : ℕ) : ℚ)) →
      ∃ lam : ℚ, lam ≤ 0 ∧
        (∀ x : ℚ, 0 ≤ x → x ≤ ((N-Fintype.card V/2 : ℕ) : ℚ) →
          (M : ℚ)-F (((N-Fintype.card V/2 : ℕ) : ℚ)-x)-x^2 ≤ lam*(x-2*(M : ℚ)/(N : ℚ))) ∧
        (∀ x : ℚ, ((N-Fintype.card V/2 : ℕ) : ℚ) ≤ x →
          ((M : ℚ)-(Fintype.card V : ℚ)^2/50) / ((N-Fintype.card V/2 : ℕ) : ℚ)*x-x^2 ≤
            lam*(x-2*(M : ℚ)/(N : ℚ))))
    (S : Finset V) (hSk : Fintype.card V / 2 ≤ #S) :
    F (((#S - Fintype.card V / 2 : ℕ) : ℚ)) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  classical
  set n := Fintype.card V
  set k := n / 2
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hk_lo : 2 * k ≤ n := by omega
  have hk_hi : n ≤ 2 * k + 1 := by omega
  suffices hind : ∀ N : ℕ, k ≤ N → N ≤ n →
      ∀ S : Finset V, #S = N →
        F (((N - k : ℕ) : ℚ)) <
          ((G.induce (S : Set V)).edgeSet.ncard : ℚ) by
    exact hind #S hSk (by simpa [n] using Finset.card_le_univ S) S rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNk hNn S hSN
    by_cases hbase : N = k
    · subst hbase
      have h50 : 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
        apply hH (S : Set V); rw [Set.ncard_coe_finset, hSN]; omega
      have h50q : (n : ℚ) ^ 2 < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by exact_mod_cast h50
      simp only [Nat.sub_self, Nat.cast_zero]
      exact hF0.trans_lt (by linarith)
    · by_contra hle
      push Not at hle
      set M := (G.induce (S : Set V)).edgeSet.ncard
      have hM_gt : n ^ 2 < 50 * M := by
        obtain ⟨S₀, hS₀S, hS₀k⟩ := Finset.exists_subset_card_eq (by omega : k ≤ #S)
        have h50 := hH (S₀ : Set V) (by rw [Set.ncard_coe_finset, hS₀k]; omega)
        have hmono : (G.induce (S₀ : Set V)).edgeSet.ncard ≤ M := by
          have h1 := two_mul_induce_edgeSet_ncard G S₀
          have h2 := two_mul_induce_edgeSet_ncard G S
          have hle2 : ∑ u ∈ S₀, #(S₀.filter (G.Adj u)) ≤ ∑ u ∈ S, #(S.filter (G.Adj u)) :=
            (Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hS₀S))).trans
              (Finset.sum_le_sum_of_subset hS₀S)
          omega
        omega
      let d : V → ℕ := fun v => #(S.filter (G.Adj v))
      let Sv : V → ℕ := fun v => ∑ w ∈ S.filter (G.Adj v), d w
      have hsum_d : ∑ v ∈ S, d v = 2 * M := (two_mul_induce_edgeSet_ncard G S).symm
      have hsum_Sv : ∑ v ∈ S, Sv v = ∑ v ∈ S, (d v) ^ 2 := by
        calc ∑ v ∈ S, ∑ w ∈ S.filter (G.Adj v), d w
            = ∑ v ∈ S, ∑ w ∈ S, if G.Adj v w then d w else 0 := by
              apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
          _ = ∑ w ∈ S, ∑ v ∈ S, if G.Adj v w then d w else 0 := Finset.sum_comm
          _ = ∑ w ∈ S, ∑ v ∈ S, if G.Adj w v then d w else 0 := by
              apply Finset.sum_congr rfl; intro w _
              apply Finset.sum_congr rfl; intro v _; simp [G.adj_comm]
          _ = ∑ w ∈ S, ∑ _v ∈ S.filter (G.Adj w), d w := by
              apply Finset.sum_congr rfl; intro w _; rw [← Finset.sum_filter]
          _ = ∑ w ∈ S, (d w) ^ 2 := by
              apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_const, smul_eq_mul]; ring
      have hd0 : ∀ v ∈ S, d v = 0 → Sv v = 0 := by
        intro v _ hdv; dsimp only [Sv]; rw [Finset.card_eq_zero.mp hdv, Finset.sum_empty]
      have hNv_indep : ∀ v ∈ S, ∀ x ∈ S.filter (G.Adj v), ∀ y ∈ S.filter (G.Adj v), ¬ G.Adj x y := by
        intro v _ x hx y hy hxy
        exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
      have hb1 : ∀ v ∈ S, 1 ≤ d v → d v ≤ #S - k →
          ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
            (M : ℚ) - F (((#S - d v - k : ℕ) : ℚ)) - (d v : ℚ) ^ 2 := by
        intro v hv hdv1 hdv_u
        let J := S.filter (G.Adj v)
        have hJS : J ⊆ S := Finset.filter_subset _ _
        have hcard_sdiff : #(S \ J) = N - d v := by rw [Finset.card_sdiff_of_subset hJS, hSN]
        have hih := ih (N - d v) (by omega) (by omega) (by omega) (S \ J) hcard_sdiff
        have hedge := induce_edgeSet_ncard_sdiff_indep G hJS (hNv_indep v hv)
        have hedge_q : ((G.induce ((S \ J : Finset V) : Set V)).edgeSet.ncard : ℚ) + (Sv v : ℚ) = (M : ℚ) := by
          exact_mod_cast hedge
        rw [← hSN] at hih
        linarith
      have hb2 : ∀ v ∈ S, #S - k < d v →
          ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
            (((M : ℚ) - (n : ℚ) ^ 2 / 50) / ((#S - k : ℕ) : ℚ)) * (d v : ℚ) - (d v : ℚ) ^ 2 := by
        intro v hv hdv_gt
        let Nv := S.filter (G.Adj v)
        set uN := #S - k
        have huN1 : 1 ≤ uN := by omega
        have huN_le : uN ≤ #Nv := by change #S - k ≤ d v; omega
        have hperJ : ∀ J ∈ Nv.powersetCard uN, n ^ 2 + 50 * ∑ w ∈ J, d w < 50 * M := by
          intro J hJ
          have hJsub : J ⊆ Nv := (Finset.mem_powersetCard.mp hJ).1
          have hJcard : #J = uN := (Finset.mem_powersetCard.mp hJ).2
          have hJS : J ⊆ S := hJsub.trans (Finset.filter_subset _ _)
          have hJindep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y :=
            fun x hx y hy => hNv_indep v hv x (hJsub hx) y (hJsub hy)
          have hcard_k : #(S \ J) = k := by rw [Finset.card_sdiff_of_subset hJS, hJcard]; omega
          have h50 := hH ((S \ J : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard_k]; omega)
          have hedge := induce_edgeSet_ncard_sdiff_indep G hJS hJindep
          change (G.induce ((S \ J : Finset V) : Set V)).edgeSet.ncard + ∑ w ∈ J, d w = M at hedge
          omega
        have hne_pow : (Nv.powersetCard uN).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have h0 : (#Nv).choose uN = 0 := by rw [← Finset.card_powersetCard, hemp, Finset.card_empty]
          have hpos := Nat.choose_pos huN_le
          omega
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_pow hperJ
        have hsum_J : ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ J, d w = (#Nv - 1).choose (uN - 1) * Sv v := by
          calc ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ J, d w
              = ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ Nv, if w ∈ J then d w else 0 := by
                apply Finset.sum_congr rfl; intro J hJ
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hJ).1]
            _ = ∑ w ∈ Nv, ∑ J ∈ Nv.powersetCard uN, if w ∈ J then d w else 0 := Finset.sum_comm
            _ = ∑ w ∈ Nv, #((Nv.powersetCard uN).filter (w ∈ ·)) * d w := by
                apply Finset.sum_congr rfl; intro w _
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            _ = ∑ w ∈ Nv, (#Nv - 1).choose (uN - 1) * d w := by
                apply Finset.sum_congr rfl; intro w hw; rw [card_powersetCard_mem Nv hw huN1]
            _ = (#Nv - 1).choose (uN - 1) * Sv v := (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_J, Finset.sum_const, Finset.sum_const,
          Finset.card_powersetCard, smul_eq_mul, smul_eq_mul] at hsum_lt
        have hchoose : (#Nv).choose uN * uN = #Nv * (#Nv - 1).choose (uN - 1) := by
          have := Nat.add_one_mul_choose_eq (#Nv - 1) (uN - 1)
          rw [show #Nv - 1 + 1 = #Nv by omega, show uN - 1 + 1 = uN by omega] at this
          linarith
        have hmul_lt := Nat.mul_lt_mul_of_pos_left hsum_lt (by omega : 0 < #Nv)
        have hnat_lt : (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) <
            (#Nv).choose uN * (#Nv * (50 * M)) := by
          have hL : #Nv * ((#Nv).choose uN * n ^ 2 + 50 * ((#Nv - 1).choose (uN - 1) * Sv v)) =
              (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) := by
            calc #Nv * ((#Nv).choose uN * n ^ 2 + 50 * ((#Nv - 1).choose (uN - 1) * Sv v))
                = (#Nv).choose uN * (#Nv * n ^ 2) + (#Nv * (#Nv - 1).choose (uN - 1)) * (50 * Sv v) := by ring
              _ = (#Nv).choose uN * (#Nv * n ^ 2) + ((#Nv).choose uN * uN) * (50 * Sv v) := by rw [← hchoose]
              _ = (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) := by ring
          have hR : #Nv * ((#Nv).choose uN * (50 * M)) = (#Nv).choose uN * (#Nv * (50 * M)) := by ring
          omega
        have hclean : uN * (50 * Sv v) + d v * n ^ 2 < d v * (50 * M) := Nat.lt_of_mul_lt_mul_left hnat_lt
        have hq : (uN : ℚ) * (50 * (Sv v : ℚ)) + (d v : ℚ) * (n : ℚ) ^ 2 < (d v : ℚ) * (50 * (M : ℚ)) := by
          exact_mod_cast hclean
        have huq_pos : (0 : ℚ) < (uN : ℚ) := by exact_mod_cast huN1
        have hSv_lt : (Sv v : ℚ) < (((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ) := by
          have h1 : (uN : ℚ) * (Sv v : ℚ) < (uN : ℚ) * ((((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ)) := by
            have hR : (uN : ℚ) * ((((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ)) =
                ((M : ℚ) - (n : ℚ) ^ 2 / 50) * (d v : ℚ) := by field_simp [huq_pos.ne']
            linarith
          exact lt_of_mul_lt_mul_left h1 huq_pos.le
        linarith
      apply moment_step S k M F (by omega) (by omega) d Sv hsum_d hsum_Sv hd0
        ((n : ℚ)^2/50) hb1 hb2
      have hh := hstep N M (by omega) (by omega) hM_gt hle
      simpa only [hSN] using hh

end Erdos128AbstractPotential

namespace Erdos128CubicPotential
open Finset SimpleGraph Erdos128R2Excerpt
open Erdos128CubicAlgebra Erdos128AbstractPotential


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma low_shape {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 1/10) :
    let q1 : ℚ → ℚ := fun t => 1/50 + 2*t/25 + 4*t^2/25 + t^3/4
    let ell1u : ℚ := 2/25 + 4*u/25 + u^2/4 - 4*q1 u/(1/2+u)
    ell1u ≤ 0 ∧ 0 ≤ 11/24 + u + 2*ell1u ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q1 u - q1 (u-x) - x^2 ≤ ell1u*(x-2*q1 u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x →
      (q1 u-1/50)/u*x-x^2 ≤ ell1u*(x-2*q1 u/(1/2+u))) := by
  intro q1 ell1u
  have hq1_pos : ∀ t, 0 ≤ t → 0 < q1 t := fun t ht => by dsimp [q1]; positivity
  have hN : 0 < (1/2:ℚ)+u := by linarith
  have hn := low_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell1u*((1/2:ℚ)+u) = ((1 / 25) + ((3 / 4) * (u ^ 3)) + ((4 / 25) * u) + ((71 / 200) * (u ^ 2))) := by
    dsimp [ell1u,q1]; field_simp [hN.ne']; ring
  have hL : ell1u ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := low_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11/24+u+2*ell1u)*((1/2:ℚ)+u) = ((179 / 1200) + ((-3 / 2) * (u ^ 3)) + ((29 / 100) * (u ^ 2)) + ((383 / 600) * u)) := by
    dsimp [ell1u,q1]; field_simp [hN.ne']; ring
  have hO : 0 ≤ 11/24+u+2*ell1u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL,hO,?_,?_⟩
  · intro x hx0 hxu
    have hy0 : 0 ≤ x/u := div_nonneg hx0 hu.le
    have hy1 : x/u ≤ 1 := (div_le_one hu).2 hxu
    have hp := low_cross u (x/u) hu.le hu1 hy0 hy1
    have hp' : 0 ≤ -(q1 u-q1 (u-x)-x^2-ell1u*(x-2*q1 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
      convert hp using 1 <;> dsimp [q1,ell1u] <;> field_simp [hu.ne',hN.ne'] <;> ring
    have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
    linarith
  · intro x _
    let D : ℚ := 2*q1 u/(1/2+u)
    let p : ℚ := (q1 u-1/50)/u
    have hD : 0 ≤ D := by dsimp [D]; exact div_nonneg (mul_nonneg (by norm_num) (hq1_pos u hu.le).le) hN.le
    have ht := low_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    have htid : (D-p)*((1/2:ℚ)+u) = (((1 / 4) * (u ^ 3)) + ((7 / 200) * (u ^ 2))) := by
      dsimp [D,p,q1]; field_simp [hu.ne',hN.ne']; ring
    rw [← htid] at ht
    have hdp : p ≤ D := by have := nonneg_of_mul_nonneg_left ht hN; linarith
    have hid : p*x-x^2-ell1u*(x-D) = -(x-D)^2+D*(p-D) := by
      dsimp [D,p,ell1u,q1]; field_simp [hu.ne',hN.ne']; ring
    have hprod := mul_nonpos_of_nonneg_of_nonpos hD (show p-D ≤ 0 by linarith)
    change p*x-x^2 ≤ ell1u*(x-D)
    nlinarith [sq_nonneg (x-D)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma high_shape (f : ℚ → ℚ)
    (hf : ∀ t, f t = if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250)
    {u : ℚ} (hu : 1/10 < u) (hu1 : u ≤ 13/24) :
    let q2 : ℚ → ℚ := fun t => 801/40000 + 1683*t/20000 + 31*t^2/250
    let ell2u : ℚ := 1683/20000 + 31*u/125 - (281/125)*(2*q2 u/(1/2+u))
    ell2u ≤ 0 ∧ 0 ≤ 11/24+u+2*ell2u ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q2 u - f (u-x) - x^2 ≤ ell2u*(x-2*q2 u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x →
      (q2 u-1/50)/u*x-x^2 ≤ ell2u*(x-2*q2 u/(1/2+u))) := by
  intro q2 ell2u
  have hq2_pos : ∀ t, 0 ≤ t → 0 < q2 t := fun t ht => by dsimp [q2]; positivity
  have hu0 : 0 < u := by linarith
  have hN : 0 < (1/2:ℚ)+u := by linarith
  have hn := high_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell2u*((1/2:ℚ)+u) = ((239787 / 5000000) + ((4836 / 15625) * (u ^ 2)) + ((425471 / 2500000) * u)) := by
    dsimp [ell2u,q2]; field_simp [hN.ne']; ring
  have hL : ell2u ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := high_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11/24+u+2*ell2u)*((1/2:ℚ)+u) = ((999389 / 7500000) + ((5953 / 15625) * (u ^ 2)) + ((2317337 / 3750000) * u)) := by
    dsimp [ell2u,q2]; field_simp [hN.ne']; ring
  have hO : 0 ≤ 11/24+u+2*ell2u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL,hO,?_,?_⟩
  · intro x hx0 hxu
    rw [hf (u-x)]
    split
    · rename_i hy
      have hp := high_cross u (u-x) hu.le hu1 (by linarith) hy
      have hp' : 0 ≤ -(q2 u-(1/50 + 2*(u-x)/25 + 4*(u-x)^2/25 + (u-x)^3/4)-x^2-ell2u*(x-2*q2 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
        convert hp using 1 <;> dsimp [q2,ell2u] <;> field_simp [hN.ne'] <;> ring
      have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
      linarith
    · have hp := high_regular u 0 hu.le hu1 (by norm_num) (by norm_num)
      let R : ℚ := 2*(281/250)*q2 u-(1/2+u)*(1683/20000+31*u/125)
      have hr : 0 ≤ R := by convert hp using 1 <;> dsimp [R,q2] <;> ring
      have hid : q2 u-q2 (u-x)-x^2-ell2u*(x-2*q2 u/(1/2+u)) =
          -(281/250)*(x-2*q2 u/(1/2+u))^2 - 2*q2 u/((1/2:ℚ)+u)^2*R := by
        dsimp [R,q2,ell2u]; field_simp [hN.ne']; ring
      have hcoef : 0 ≤ 2*q2 u/((1/2:ℚ)+u)^2 := by
        exact div_nonneg (by have := hq2_pos u hu0.le; positivity) (sq_nonneg _)
      have hprod := mul_nonneg hcoef hr
      change q2 u - q2 (u-x) - x^2 ≤ ell2u*(x-2*q2 u/(1/2+u))
      nlinarith [sq_nonneg (x-2*q2 u/(1/2+u))]
  · intro x _
    let D : ℚ := 2*q2 u/(1/2+u)
    let p : ℚ := (q2 u-1/50)/u
    have ht := high_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    have htid : -((p-ell2u)^2+4*ell2u*D)*u^2*((1/2:ℚ)+u)^2 = ((-1 / 6400000000) + ((-10886706869 / 25000000000000) * (u ^ 2)) + ((-450287 / 200000000000) * u) + ((116310791 / 976562500) * (u ^ 6)) + ((2010098869 / 19531250000) * (u ^ 5)) + ((8003244099 / 3125000000000) * (u ^ 3)) + ((52463504541 / 1562500000000) * (u ^ 4))) := by
      dsimp [p,D,q2,ell2u]; field_simp [hu0.ne',hN.ne']; ring
    rw [← htid] at ht
    have hs : 0 ≤ -((p-ell2u)^2+4*ell2u*D) :=
      nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ht (sq_pos_of_pos hN)) (sq_pos_of_pos hu0)
    have hid : 4*(p*x-x^2-ell2u*(x-D)) =
        (p-ell2u)^2+4*ell2u*D-(2*x-p+ell2u)^2 := by ring
    change p*x-x^2 ≤ ell2u*(x-D)
    nlinarith [sq_nonneg (2*x-p+ell2u)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma normalized_separator (f : ℚ → ℚ)
    (hf : ∀ t, f t = if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250)
    {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 13/24) :
    ∃ L : ℚ, L ≤ 0 ∧ 0 ≤ 11/24+u+2*L ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u → f u-f (u-x)-x^2 ≤ L*(x-2*f u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x → (f u-1/50)/u*x-x^2 ≤ L*(x-2*f u/(1/2+u))) := by
  by_cases h : u ≤ 1/10
  · obtain ⟨hL,hO,hc,ht⟩ := low_shape hu h
    refine ⟨2/25 + 4*u/25 + u^2/4 - 4*(1/50 + 2*u/25 + 4*u^2/25 + u^3/4)/(1/2+u),hL,hO,?_,?_⟩
    · intro x hx0 hxu
      have hyr : u-x ≤ 1/10 := by linarith
      simpa only [hf u,hf (u-x),if_pos h,if_pos hyr] using hc x hx0 hxu
    · simpa only [hf u,if_pos h] using ht
  · obtain ⟨hL,hO,hc,ht⟩ := high_shape f hf (by linarith) hu1
    refine ⟨_,hL,hO,?_,?_⟩
    · intro x hx0 hxu
      simpa only [hf u,if_neg h] using hc x hx0 hxu
    · simpa only [hf u,if_neg h] using ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma shrink_separator {a b Q M L t r x : ℚ}
    (ha : 0 < a) (hab : a ≤ b) (hL : L ≤ 0) (hLA : 0 ≤ a+2*L)
    (hQ : 0 ≤ Q) (hM : M ≤ Q) (ht : 1 ≤ t)
    (hbase : t*Q-r-x^2 ≤ L*(x-2*Q/b)) :
    t*M-r-x^2 ≤ L*(x-2*M/a) := by
  have hb : 0 < b := ha.trans_le hab
  have htA : 0 ≤ t*a+2*L := by nlinarith
  have hprod1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le htA) (show M-Q ≤ 0 by linarith)
  have hprod2 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (show 2*L ≤ 0 by linarith) hQ) (show 0 ≤ b-a by linarith)
  have hid : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) =
      b*(t*a+2*L)*(M-Q)+2*L*Q*(b-a) := by field_simp [ha.ne',hb.ne']; ring
  have hdiff : (t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b)) ≤ 0 := by
    have hp : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hp (mul_pos ha hb)
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma graph_separator (f : ℚ → ℚ)
    (hf : ∀ t, f t = if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250)
    (n N M : ℕ) (hn12 : 12 ≤ n)
    (hNk : n/2 < N) (hNn : N ≤ n) (hMgt : n^2 < 50*M)
    (hMle : (M : ℚ) ≤ (n : ℚ)^2*f (((N-n/2 : ℕ) : ℚ)/(n : ℚ))) :
    ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ ((N-n/2 : ℕ) : ℚ) →
        (M : ℚ)-(n : ℚ)^2*f ((((N-n/2 : ℕ) : ℚ)-x)/(n : ℚ))-x^2 ≤
          lam*(x-2*(M : ℚ)/(N : ℚ))) ∧
      (∀ x : ℚ, ((N-n/2 : ℕ) : ℚ) ≤ x →
        ((M : ℚ)-(n : ℚ)^2/50)/((N-n/2 : ℕ) : ℚ)*x-x^2 ≤
          lam*(x-2*(M : ℚ)/(N : ℚ))) := by
  let nq : ℚ := n
  let Nq : ℚ := N
  let un : ℚ := ((N-n/2 : ℕ) : ℚ)
  let u : ℚ := un/nq
  let a : ℚ := Nq/nq
  let mu : ℚ := (M : ℚ)/nq^2
  have hn : 0 < nq := by dsimp [nq]; exact_mod_cast (show 0 < n by omega)
  have hN : 0 < Nq := by dsimp [Nq]; exact_mod_cast (show 0 < N by omega)
  have hun : 0 < un := by dsimp [un]; exact_mod_cast (show 0 < N-n/2 by omega)
  have hhalf : 2*(n/2) ≤ n := by omega
  have hhalflo : 11*n ≤ 24*(n/2) := by omega
  have hsum : Nq = (n/2 : ℕ)+un := by
    have h := Nat.sub_add_cancel (show n/2 ≤ N by omega)
    have hq : un+((n/2 : ℕ) : ℚ)=Nq := by dsimp [un,Nq]; exact_mod_cast h
    linarith
  have hhalfq : 2*((n/2 : ℕ) : ℚ) ≤ nq := by dsimp [nq]; exact_mod_cast hhalf
  have hhalfloq : 11*nq ≤ 24*((n/2 : ℕ) : ℚ) := by dsimp [nq]; exact_mod_cast hhalflo
  have hNnq : Nq ≤ nq := by dsimp [nq,Nq]; exact_mod_cast hNn
  have hu : 0 < u := div_pos hun hn
  have hu1 : u ≤ 13/24 := by apply (div_le_iff₀ hn).2; nlinarith
  have ha : 0 < a := div_pos hN hn
  have hab : a ≤ 1/2+u := by
    have heq : 1/2+u = (nq/2+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
    rw [heq]
    exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
  have halo : 11/24+u ≤ a := by
    have heq : 11/24+u = (11*nq/24+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
    rw [heq]
    exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
  obtain ⟨L,hL,hLO,hc,ht⟩ := normalized_separator f hf hu hu1
  have hLA : 0 ≤ a+2*L := by linarith
  have hQ : 0 ≤ f u := by
    rw [hf u]
    split_ifs <;> positivity
  have hm : mu ≤ f u := by
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    simpa only [u,un,nq,mul_comm] using hMle
  refine ⟨nq*L,mul_nonpos_of_nonneg_of_nonpos hn.le hL,?_,?_⟩
  · intro x hx0 hxu
    have hz0 : 0 ≤ x/nq := div_nonneg hx0 hn.le
    have hzu : x/nq ≤ u := (div_le_div_iff_of_pos_right hn).2 hxu
    have hbase := hc (x/nq) hz0 hzu
    have hh := shrink_separator ha hab hL hLA hQ hm (le_refl (1:ℚ))
      (by simpa only [one_mul] using hbase)
    have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
    have harg : (un-x)/nq = u-x/nq := by dsimp [u]; ring
    change (M : ℚ)-nq^2*f ((un-x)/nq)-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
    rw [harg]
    convert hs using 1 <;> (try dsimp [mu,a]) <;> (try field_simp [hn.ne',hN.ne']) <;> rfl
  · intro x hxu
    have hzu : u ≤ x/nq := (div_le_div_iff_of_pos_right hn).2 hxu
    have hrat : 1 ≤ (x/nq)/u := (one_le_div hu).2 hzu
    have hbase := ht (x/nq) hzu
    have hbase' : ((x/nq)/u)*f u-(1/50)*((x/nq)/u)-(x/nq)^2 ≤
        L*((x/nq)-2*f u/(1/2+u)) := by convert hbase using 1 <;> ring
    have hh := shrink_separator ha hab hL hLA hQ hm hrat hbase'
    have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
    change ((M : ℚ)-nq^2/50)/un*x-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
    convert hs using 1 <;> (try dsimp [mu,a,u]) <;> (try field_simp [hn.ne',hN.ne',hun.ne']) <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem induce_edgeSet_gt_cubic (f : ℚ → ℚ)
    (hf : ∀ t, f t = if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2*V'.ncard+1 ≥ Fintype.card V →
      50*(G.induce V').edgeSet.ncard > Fintype.card V^2)
    (S : Finset V) (hSk : Fintype.card V/2 ≤ #S) :
    (Fintype.card V : ℚ)^2*f (((#S-Fintype.card V/2 : ℕ) : ℚ)/(Fintype.card V : ℚ)) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  apply induce_edgeSet_gt_potential G hTF hH
    (fun t => (Fintype.card V : ℚ)^2*f (t/(Fintype.card V : ℚ)))
  · simp [hf]; ring_nf; rfl
  · intro N M hNk hNn hMgt hMle
    exact graph_separator f hf (Fintype.card V) N M (twelve_le_card G hTF hH) hNk hNn hMgt hMle
  · exact hSk

end Erdos128CubicPotential

namespace Erdos128DegreeMoment
open Finset SimpleGraph Erdos128R2Excerpt Erdos128CubicPotential

set_option maxHeartbeats 1000000 in
theorem counterexample_degree_moment {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard := by
  classical
  let f : ℚ → ℚ := fun t => if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250
  have hf : ∀ t, f t = if t ≤ 1/10 then 1/50 + 2*t/25 + 4*t^2/25 + t^3/4 else 801/40000 + 1683*t/20000 + 31*t^2/250 := fun _ => rfl

  let n := Fintype.card V
  let m := G.edgeSet.ncard
  let d : V → ℕ := fun v => #(Finset.univ.filter (G.Adj v))
  let Sv : V → ℕ := fun v => ∑ w ∈ Finset.univ.filter (G.Adj v), d w
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdeg : ∀ v, d v = (G.neighborSet v).ncard := by
    intro v
    dsimp [d]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hd : ∀ v, 5 * d v < 2 * n := by
    intro v
    rw [hdeg v]
    exact five_mul_deg_lt_two_mul_card G hTF hH v
  have hMuniv : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = m := by
    have h1 := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
    have h2 : 2 * m = ∑ u : V, #(Finset.univ.filter (G.Adj u)) := by
      have hcard : G.edgeSet.ncard = #G.edgeFinset := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      dsimp [m]
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl
      intro u _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext v
      simp
    omega
  have hsum_d : ∑ v, d v = 2 * m := by
    have h := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
    rw [hMuniv] at h
    exact h.symm
  have hsum_Sv : ∑ v, Sv v = ∑ v, (d v) ^ 2 := by
    calc
      ∑ v, Sv v = ∑ v, ∑ w, if G.Adj v w then d w else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_filter _ _
      _ = ∑ w, ∑ v, if G.Adj v w then d w else 0 := Finset.sum_comm
      _ = ∑ w, ∑ v, if G.Adj w v then d w else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro v _
        simp [G.adj_comm]
      _ = ∑ w, (d w)^2 := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        change d w * d w = d w ^ 2
        ring
  have hper : ∀ v, (Sv v : ℚ) < (m : ℚ) - 931 * (n : ℚ)^2 / 10000 +
      4163 * (n : ℚ) * (d v : ℚ) / 20000 - 31 * (d v : ℚ)^2 / 250 := by
    intro v
    let J := Finset.univ.filter (G.Adj v)
    let R := (Finset.univ : Finset V) \ J
    have hJS : J ⊆ Finset.univ := Finset.subset_univ _
    have hcard : #R = n - d v := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hJS]
      rfl
    have hdv := hd v
    have hsize : n / 2 ≤ #R := by rw [hcard]; omega
    have hbranch : n < 10 * (#R - n / 2) := by rw [hcard]; omega
    have hp := induce_edgeSet_gt_cubic f hf G hTF hH R hsize
    have hJindep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy
        (Finset.mem_filter.mp hy).2
    have he := induce_edgeSet_ncard_sdiff_indep G hJS hJindep
    rw [hMuniv] at he
    have heq : ((G.induce (R : Set V)).edgeSet.ncard : ℚ) + (Sv v : ℚ) = m := by
      exact_mod_cast he
    let t : ℚ := ((#R - n / 2 : ℕ) : ℚ)
    have hhalf : (n : ℚ) / 2 - (d v : ℚ) ≤ t := by
      have hnat : n ≤ 2 * ((#R - n / 2) + d v) := by rw [hcard]; omega
      have hq : (n : ℚ) ≤ 2 * (t + (d v : ℚ)) := by
        dsimp [t]
        exact_mod_cast hnat
      linarith
    have hdq : 5 * (d v : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hdv
    have hbase : 0 ≤ (n : ℚ) / 2 - (d v : ℚ) := by linarith
    have hpot : 801 * (n : ℚ)^2 / 40000 + 1683 * (n : ℚ) *
        ((n : ℚ) / 2 - (d v : ℚ)) / 20000 + 31 * ((n : ℚ) / 2 - (d v : ℚ))^2 / 250 ≤
        801 * (n : ℚ)^2 / 40000 + 1683 * (n : ℚ) * t / 20000 + 31 * t^2 / 250 := by
      nlinarith
    change (n : ℚ)^2*f (t/(n : ℚ)) < _ at hp
    have htbranch : (1/10 : ℚ) < t/(n : ℚ) := by
      apply (lt_div_iff₀ hn).2
      have h : (n : ℚ) < 10*t := by dsimp [t]; exact_mod_cast hbranch
      linarith
    rw [hf (t / (n : ℚ)), if_neg (not_le.mpr htbranch)] at hp
    have hscale : (n : ℚ)^2*(801/40000 + 1683*(t/(n : ℚ))/20000 + 31*(t/(n : ℚ))^2/250) =
        801*(n : ℚ)^2/40000+1683*(n : ℚ)*t/20000+31*t^2/250 := by
      field_simp [hn.ne'] <;> ring
    rw [hscale] at hp
    nlinarith [hp, heq, hpot]
  have hsum_dq : (∑ v, (d v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hsum_d
  have hsum_Svq : (∑ v, (Sv v : ℚ)) = ∑ v, (d v : ℚ)^2 := by
    exact_mod_cast hsum_Sv
  have hne : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    simpa [n] using (show 0 < n by omega)
  have htotal := Finset.sum_lt_sum_of_nonempty hne (fun v _ => hper v)
  have hsumR : (∑ v, ((m : ℚ) - 931 * (n : ℚ)^2 / 10000 +
      4163 * (n : ℚ) * (d v : ℚ) / 20000 - 31 * (d v : ℚ)^2 / 250)) =
      (n : ℚ) * ((m : ℚ) - 931 * (n : ℚ)^2 / 10000) +
      4163 * (n : ℚ) * (m : ℚ) / 10000 - 31 * (∑ v, (d v : ℚ)^2) / 250 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_dq, ← Finset.sum_div, ← Finset.mul_sum]
    dsimp [n]
    ring
  rw [hsum_Svq, hsumR] at htotal
  have hq : 11240 * (∑ v, (d v : ℚ)^2) + 931 * (n : ℚ)^3 < 14163 * (n : ℚ) * (m : ℚ) := by
    nlinarith [htotal]
  have hsum_eq : (∑ v, (G.neighborSet v).ncard ^ 2) = ∑ v, (d v) ^ 2 := by
    apply Finset.sum_congr rfl
    intro v _
    rw [hdeg v]
  rw [hsum_eq]
  have hcast : (((11240 * (∑ v, (d v) ^ 2) + 931 * n ^ 3 : ℕ)) : ℚ) <
      ((14163 * n * m : ℕ) : ℚ) := by
    push_cast
    exact hq
  exact_mod_cast hcast

end Erdos128DegreeMoment

namespace Erdos128Middle
open Finset OMA.R_Erdos128_erdos_128_R1
lemma sparse_of_finset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : S.card = Fintype.card V / 2)
    (hD : 25 * ∑ u ∈ S, (S.filter (G.Adj u)).card ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hS]; omega, ?_⟩
  have := two_mul_induce G S
  omega

lemma D_indep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w) :
    ∑ u ∈ S, (S.filter (G.Adj u)).card = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw; exact hS u hu w hw

lemma sparse_of_indep_ge_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hcard : Fintype.card V / 2 ≤ I.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hSI, hS⟩ := Finset.exists_subset_card_eq hcard
  refine sparse_of_finset G S hS ?_
  rw [D_indep G S fun u hu w hw => hI u (hSI hu) w (hSI hw)]
  simp

lemma D_union {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I Y : Finset V) (hdisj : Disjoint I Y)
    (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) :
    ∑ u ∈ I ∪ Y, ((I ∪ Y).filter (G.Adj u)).card =
      ∑ u ∈ Y, (Y.filter (G.Adj u)).card + 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card := by
  have hsplit : ∀ u, ((I ∪ Y).filter (G.Adj u)).card =
      (I.filter (G.Adj u)).card + (Y.filter (G.Adj u)).card := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
  simp_rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, (I.filter (G.Adj u)).card = 0 := D_indep G I hI
  have hswap : ∑ u ∈ I, (Y.filter (G.Adj u)).card = ∑ u ∈ Y, (I.filter (G.Adj u)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [G.adj_comm]
  rw [hII, hswap]
  ring

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = ((univ : Finset V).filter (G.Adj v)).card := by
  have : G.neighborSet v = (((univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma induce_edge_card_le_prod {V : Type} [Fintype V] [DecidableEq V]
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

lemma sum_sum_erase {V : Type} [DecidableEq V] (S : Finset V) (c : V → ℕ) :
    ∑ v ∈ S, ∑ u ∈ S.erase v, c u + ∑ u ∈ S, c u = S.card * ∑ u ∈ S, c u := by
  calc ∑ v ∈ S, ∑ u ∈ S.erase v, c u + ∑ u ∈ S, c u
      = ∑ v ∈ S, (∑ u ∈ S.erase v, c u + c v) := by rw [Finset.sum_add_distrib]
    _ = ∑ _v ∈ S, ∑ u ∈ S, c u := Finset.sum_congr rfl fun v hv => Finset.sum_erase_add S c hv
    _ = S.card * ∑ u ∈ S, c u := by rw [Finset.sum_const, smul_eq_mul]

lemma avg_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z Y : Finset V) (y m : ℕ) (hY : Y.card = m + 2) :
    ∃ v ∈ Y, (m + 2) * (2 * y * m * ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card) ≤
      m * (2 * y * (m + 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) := by
  have hne : Y.Nonempty := by rw [← Finset.card_pos, hY]; omega
  apply Finset.exists_le_of_sum_le hne
  have ha := sum_sum_erase Y (fun u => (Z.filter (G.Adj u)).card)
  have hD := deg_sum_erase_total G Y
  rw [hY] at ha hD
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, hY, smul_eq_mul]
  generalize ∑ v ∈ Y, ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card = A at ha ⊢
  generalize ∑ u ∈ Y, (Z.filter (G.Adj u)).card = a at ha ⊢
  generalize ∑ v ∈ Y, ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card = B at hD ⊢
  generalize ∑ u ∈ Y, (Y.filter (G.Adj u)).card = D at hD ⊢
  have hA : A = (m + 1) * a := by nlinarith
  have hB : B = m * D := by nlinarith
  subst hA hB
  apply le_of_eq
  ring

lemma avg_descend {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Z : Finset V) (y : ℕ) (hy : 1 ≤ y) : ∀ d, d + y ≤ X.card →
    ∃ Y ⊆ X, Y.card = X.card - d ∧
      (2 * y * (X.card - d - 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)) ≤
      (X.card - d) * (X.card - d - 1) * (2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨X, subset_refl _, by simp, ?_⟩
    simp only [Nat.sub_zero]
    exact le_of_eq (by ring)
  | succ d ih =>
    intro hd
    obtain ⟨Y, hYX, hY, hb⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, X.card - d = m + 2 := ⟨X.card - d - 2, by omega⟩
    obtain ⟨v, hv, hstep⟩ := avg_step G Z Y y m (by rw [hY, hm])
    refine ⟨Y.erase v, (Finset.erase_subset v Y).trans hYX, by
      rw [Finset.card_erase_of_mem hv, hY]; omega, ?_⟩
    have e1 : X.card - d - 1 = m + 1 := by omega
    have e2 : X.card - (d + 1) = m + 1 := by omega
    have e3 : X.card - (d + 1) - 1 = m := by omega
    rw [e1, hm] at hb
    rw [e3, e2]
    set P' := 2 * y * m * ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card
    set P := 2 * y * (m + 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card
    set Q := 2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card
    set N := X.card * (X.card - 1)
    have hmul : (m + 2) * (P' * N) ≤ (m + 2) * ((m + 1) * m * Q) := by
      calc (m + 2) * (P' * N) = ((m + 2) * P') * N := by ring
        _ ≤ (m * P) * N := Nat.mul_le_mul_right _ hstep
        _ = m * (P * N) := by ring
        _ ≤ m * ((m + 2) * (m + 1) * Q) := Nat.mul_le_mul_left _ hb
        _ = (m + 2) * ((m + 1) * m * Q) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma avg_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Z : Finset V) (y : ℕ) (hy : 1 ≤ y) (hyx : y ≤ X.card) :
    ∃ Y ⊆ X, Y.card = y ∧
      (2 * ∑ u ∈ Y, (Z.filter (G.Adj u)).card + ∑ u ∈ Y, (Y.filter (G.Adj u)).card) *
          (X.card * (X.card - 1)) ≤
        2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
          y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card := by
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · have hy1 : y = 1 := by omega
    subst hy1
    have hne : X.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨u, hu, hle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun u => X.card * (Z.filter (G.Adj u)).card)
      (g := fun _ => ∑ w ∈ X, (Z.filter (G.Adj w)).card)
      (by rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul])
    refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, by simp, ?_⟩
    simp only [Finset.sum_singleton, Nat.sub_self, mul_zero, zero_mul, add_zero]
    have h0 : (({u} : Finset V).filter (G.Adj u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [Finset.mem_singleton] at hw; subst hw; exact G.loopless.irrefl _
    rw [h0, add_zero]
    calc 2 * (Z.filter (G.Adj u)).card * (X.card * (X.card - 1))
        = 2 * (X.card - 1) * (X.card * (Z.filter (G.Adj u)).card) := by ring
      _ ≤ 2 * (X.card - 1) * ∑ w ∈ X, (Z.filter (G.Adj w)).card := Nat.mul_le_mul_left _ hle
      _ = 2 * 1 * (X.card - 1) * ∑ w ∈ X, (Z.filter (G.Adj w)).card := by ring
  · obtain ⟨Y, hYX, hY, hb⟩ := avg_descend G X Z y hy (X.card - y) (by omega)
    have e1 : X.card - (X.card - y) = y := by omega
    rw [e1] at hY hb
    refine ⟨Y, hYX, hY, ?_⟩
    have hyy : 0 < y * (y - 1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hyy
    calc y * (y - 1) * ((2 * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
          ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)))
        = (2 * y * (y - 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
          y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)) := by ring
      _ ≤ _ := hb

lemma two_fifths_prod (n k s : ℕ) (hk : 2 * k ≤ n) (hsk : s ≤ k) (h5 : 2 * n ≤ 5 * s) :
    25 * ((k - s) * s) ≤ n ^ 2 := by
  have h1 : (2 : ℤ) * (k : ℤ) ≤ n := by exact_mod_cast hk
  have h2 : (s : ℤ) ≤ k := by exact_mod_cast hsk
  have h3 : 2 * (n : ℤ) ≤ 5 * s := by exact_mod_cast h5
  have h4 : 0 ≤ (5 * (s : ℤ) - 2 * n) * (10 * s - n) :=
    mul_nonneg (by linarith) (by linarith)
  have h5' : 25 * (((k : ℤ) - s) * s) ≤ (n : ℤ) ^ 2 := by nlinarith
  have : ((25 * ((k - s) * s) : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hsk]; exact h5'
  exact_mod_cast this

/- ## Section 4: Cauchy-Schwarz density floor (`934 n ^ 2 < 10000 e`) -/

lemma density_floor_of_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard) :
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard := by
  set n := Fintype.card V with hn_def
  set e := G.edgeSet.ncard with he_def
  set D := ∑ v : V, (G.neighborSet v).ncard ^ 2 with hD_def
  have hsum_deg : ∑ v : V, (G.neighborSet v).ncard = 2 * e := by
    have h1 := deg_sum_univ G
    have h2 : ∑ v : V, (G.neighborSet v).ncard =
        ∑ v ∈ (univ : Finset V), ((univ : Finset V).filter (G.Adj v)).card :=
      Finset.sum_congr rfl fun v _ => ncard_neighborSet_eq_card_filter G v
    rw [h2, h1]
  have hcs_int : 4 * (e : ℤ) ^ 2 ≤ (n : ℤ) * (D : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ ∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hexp : (∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
        2 * (n : ℤ) * (D : ℤ) - 2 * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) ^ 2 := by
      have hinner : ∀ u : V,
          (∑ v : V, (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
          (n : ℤ) * ((G.neighborSet u).ncard : ℤ) ^ 2 -
            2 * ((G.neighborSet u).ncard : ℤ) * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) +
            (D : ℤ) := by
        intro u
        have hsub : ∀ v : V,
            (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 =
            ((G.neighborSet u).ncard : ℤ) ^ 2 -
              2 * ((G.neighborSet u).ncard : ℤ) * ((G.neighborSet v).ncard : ℤ) +
              ((G.neighborSet v).ncard : ℤ) ^ 2 := fun v => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.mul_sum]
        have hDcast : (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) = (D : ℤ) := by
          dsimp only [D]; push_cast; rfl
        rw [hDcast, nsmul_eq_mul]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ← Finset.mul_sum, ← Finset.sum_mul]
      have hDcast : (∑ u : V, ((G.neighborSet u).ncard : ℤ) ^ 2) = (D : ℤ) := by
        dsimp only [D]; push_cast; rfl
      rw [hDcast, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [n]
      ring
    have hScast : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (e : ℤ) := by
      exact_mod_cast hsum_deg
    rw [hexp, hScast] at hnonneg
    linarith
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0] at hmom
    simp at hmom
  have hquad_int : 44960 * (e : ℤ) ^ 2 + 931 * (n : ℤ) ^ 4 < 14163 * (n : ℤ) ^ 2 * (e : ℤ) := by
    have hmom_int : 11240 * (D : ℤ) + 931 * (n : ℤ) ^ 3 < 14163 * (n : ℤ) * (e : ℤ) := by
      exact_mod_cast hmom
    have hmul := mul_lt_mul_of_pos_left hmom_int (by exact_mod_cast hn_pos : (0 : ℤ) < n)
    nlinarith [hcs_int, hmul]
  by_contra hle
  push Not at hle
  have hle_int : 10000 * (e : ℤ) ≤ 934 * (n : ℤ) ^ 2 := by exact_mod_cast hle
  have hid : 100000000 * (44960 * (e : ℤ) ^ 2 + 931 * (n : ℤ) ^ 4 - 14163 * (n : ℤ) ^ 2 * (e : ℤ)) =
      (934 * (n : ℤ) ^ 2 - 10000 * (e : ℤ)) *
        (141630000 * (n : ℤ) ^ 2 - 44960 * (934 * (n : ℤ) ^ 2 + 10000 * (e : ℤ))) +
      38705760 * (n : ℤ) ^ 4 := by ring
  have hfac1 : 0 ≤ 934 * (n : ℤ) ^ 2 - 10000 * (e : ℤ) := by linarith
  have hfac2 : 0 ≤ 141630000 * (n : ℤ) ^ 2 - 44960 * (934 * (n : ℤ) ^ 2 + 10000 * (e : ℤ)) := by
    nlinarith [sq_nonneg (n : ℤ)]
  have hprod := mul_nonneg hfac1 hfac2
  have hn4 : 0 ≤ (n : ℤ) ^ 4 := by positivity
  linarith

/- ## Section 5: Large independent set (`α(G) ≥ 5 n / 12`) -/

lemma hys_bound_int (n y s : ℤ) (hs0 : 0 ≤ s) (h12 : 5 * n ≤ 12 * s)
    (h2ys : 2 * (y + s) ≤ n) :
    144 * y * s ≤ 5 * n ^ 2 := by
  have hA : 0 ≤ 12 * s - 5 * n := by linarith
  have hB : 0 ≤ 12 * s - n := by linarith
  have hprod : 0 ≤ (12 * s - 5 * n) * (12 * s - n) := mul_nonneg hA hB
  have hys2 : 2 * y * s ≤ (n - 2 * s) * s := by nlinarith
  nlinarith

lemma five_twelfths_int (n y z s p m e aIP D1 D2 : ℤ)
    (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hm0 : 0 < m)
    (hn12 : 12 ≤ n) (hy12 : 12 * y ≤ n) (h12 : 5 * n ≤ 12 * s)
    (h2ys : 2 * (y + s) ≤ n) (h2pz : n ≤ 2 * p + 2 * z + 1) (hyzm : y + z ≤ m)
    (he : 5 * e ≤ n ^ 2) (haIP : p * (s + 1) ≤ 2 * aIP)
    (hD1 : D1 * m ≤ y * m * s + y ^ 3)
    (hcombo : (z * D1 + y * D2) * m + y * z * (2 * aIP) ≤ y * z * (2 * e))
    (h1 : n ^ 2 < 25 * D1) (h2 : n ^ 2 < 25 * D2) : False := by
  have hcand1_fail : (n ^ 2 - 25 * y * s) * m < 25 * y ^ 3 := by
    have hm1 : n ^ 2 * m < 25 * D1 * m := mul_lt_mul_of_pos_right h1 hm0
    have hid : (n ^ 2 - 25 * y * s) * m = n ^ 2 * m - 25 * (y * m * s) := by ring
    have hassoc : 25 * D1 * m = 25 * (D1 * m) := by ring
    linarith only [hm1, hid, hassoc, hD1]
  have hys : 144 * y * s ≤ 5 * n ^ 2 := hys_bound_int n y s hs0 h12 h2ys
  have hgap : 19 * n ^ 2 ≤ 144 * (n ^ 2 - 25 * y * s) := by linarith only [hys]
  have hzy : 19 * z < 6 * y := by
    have hmy : (n ^ 2 - 25 * y * s) * (m - y) < y * (25 * y * (y + s) - n ^ 2) := by
      have hid : (n ^ 2 - 25 * y * s) * (m - y) - y * (25 * y * (y + s) - n ^ 2) =
          (n ^ 2 - 25 * y * s) * m - 25 * y ^ 3 := by ring
      linarith only [hcand1_fail, hid]
    have hnonneg : 0 ≤ n ^ 2 - 25 * y * s := by linarith only [hgap, sq_nonneg n]
    have hstep1 : (n ^ 2 - 25 * y * s) * z < y * (25 * y * (y + s) - n ^ 2) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hyzm]) hnonneg) hmy
    have hstep2 : 24 * (25 * y * (y + s) - n ^ 2) ≤ n ^ 2 := by
      have hmul : (12 * y) * (2 * (y + s)) ≤ n * n :=
        mul_le_mul hy12 h2ys (by linarith only [hy1, hs0]) (by linarith only [hn12])
      have hid1 : (12 * y) * (2 * (y + s)) = 24 * (y * (y + s)) := by ring
      have hid2 : n * n = n ^ 2 := by ring
      linarith only [hmul, hid1, hid2]
    have hstep3 : n ^ 2 * (19 * z) < n ^ 2 * (6 * y) := by
      have hL : 19 * n ^ 2 * z ≤ 144 * (n ^ 2 - 25 * y * s) * z :=
        mul_le_mul_of_nonneg_right hgap (by linarith only [hz1])
      have hM : 144 * ((n ^ 2 - 25 * y * s) * z) < 144 * (y * (25 * y * (y + s) - n ^ 2)) :=
        mul_lt_mul_of_pos_left hstep1 (by norm_num)
      have hR : 24 * (y * (25 * y * (y + s) - n ^ 2)) ≤ y * n ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hstep2 (by linarith only [hy1])
        have hid : 24 * (y * (25 * y * (y + s) - n ^ 2)) =
            y * (24 * (25 * y * (y + s) - n ^ 2)) := by ring
        linarith only [h, hid]
      have hidL : 144 * (n ^ 2 - 25 * y * s) * z = 144 * ((n ^ 2 - 25 * y * s) * z) := by ring
      have hid1 : n ^ 2 * (19 * z) = 19 * n ^ 2 * z := by ring
      have hid2 : n ^ 2 * (6 * y) = 6 * (y * n ^ 2) := by ring
      linarith only [hL, hM, hR, hidL, hid1, hid2]
    exact lt_of_mul_lt_mul_left hstep3 (sq_nonneg n)
  have haIP_lb : 15 * n ^ 2 ≤ 76 * (2 * aIP) := by
    have h2p : 18 * n - 19 ≤ 19 * (2 * p) := by linarith only [hzy, hy12, h2pz]
    have hs1 : 5 * n + 12 ≤ 12 * (s + 1) := by linarith only [h12]
    have hprod : (18 * n - 19) * (5 * n + 12) ≤ (19 * (2 * p)) * (12 * (s + 1)) :=
      mul_le_mul h2p hs1 (by linarith only [hn12]) (by linarith only [hp0])
    have hidL : (18 * n - 19) * (5 * n + 12) = 90 * n ^ 2 + 121 * n - 228 := by ring
    have hidR : (19 * (2 * p)) * (12 * (s + 1)) = 456 * (p * (s + 1)) := by ring
    linarith only [hprod, hidL, hidR, haIP, hn12]
  have hLHS : (y + z) * m * n ^ 2 < 25 * ((z * D1 + y * D2) * m) := by
    have h1' : z * n ^ 2 < z * (25 * D1) := mul_lt_mul_of_pos_left h1 (by linarith only [hz1])
    have h2' : y * n ^ 2 < y * (25 * D2) := mul_lt_mul_of_pos_left h2 (by linarith only [hy1])
    have h3' : (y + z) * n ^ 2 < 25 * (z * D1 + y * D2) := by
      have hid1 : (y + z) * n ^ 2 = z * n ^ 2 + y * n ^ 2 := by ring
      have hid2 : 25 * (z * D1 + y * D2) = z * (25 * D1) + y * (25 * D2) := by ring
      linarith only [h1', h2', hid1, hid2]
    have h4' := mul_lt_mul_of_pos_right h3' hm0
    have hid1 : (y + z) * n ^ 2 * m = (y + z) * m * n ^ 2 := by ring
    have hid2 : 25 * (z * D1 + y * D2) * m = 25 * ((z * D1 + y * D2) * m) := by ring
    linarith only [h4', hid1, hid2]
  have hRHS : 76 * (25 * ((z * D1 + y * D2) * m)) ≤ 385 * y * z * n ^ 2 := by
    have hB : 25 * (2 * e) ≤ 10 * n ^ 2 := by linarith only [he]
    have hyz_nn : 0 ≤ y * z := mul_nonneg (by linarith only [hy1]) (by linarith only [hz1])
    have hC : 76 * (25 * (y * z * (2 * e))) ≤ 760 * (y * z * n ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hB hyz_nn
      have hid1 : 76 * (25 * (y * z * (2 * e))) = 76 * (y * z * (25 * (2 * e))) := by ring
      have hid2 : 760 * (y * z * n ^ 2) = 76 * (y * z * (10 * n ^ 2)) := by ring
      linarith only [h, hid1, hid2]
    have hD : 375 * (y * z * n ^ 2) ≤ 76 * (25 * (y * z * (2 * aIP))) := by
      have h := mul_le_mul_of_nonneg_left haIP_lb hyz_nn
      have hid1 : y * z * (15 * n ^ 2) = 15 * (y * z * n ^ 2) := by ring
      have hid2 : y * z * (76 * (2 * aIP)) = 76 * (y * z * (2 * aIP)) := by ring
      linarith only [h, hid1, hid2]
    have hidF : 385 * y * z * n ^ 2 = 385 * (y * z * n ^ 2) := by ring
    linarith only [hcombo, hC, hD, hidF]
  have hpoly : 385 * y * z ≤ 76 * ((y + z) * m) := by
    have h2 : 76 * (y + z) ^ 2 - 385 * y * z =
        (6 * y - 19 * z) * (12 * y - 4 * z) + 4 * y ^ 2 + 19 * (y * z) := by ring
    have h3 : 0 ≤ (6 * y - 19 * z) * (12 * y - 4 * z) :=
      mul_nonneg (by linarith only [hzy]) (by linarith only [hzy, hz1])
    have h4 : (y + z) ^ 2 ≤ (y + z) * m := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hyzm (by linarith only [hy1, hz1])
    have h5 : 0 ≤ y * z := mul_nonneg (by linarith only [hy1]) (by linarith only [hz1])
    linarith only [h2, h3, h4, h5, sq_nonneg y]
  have hpoly_n : 385 * y * z * n ^ 2 ≤ 76 * ((y + z) * m * n ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hpoly (sq_nonneg n)
    have hid1 : 76 * ((y + z) * m) * n ^ 2 = 76 * ((y + z) * m * n ^ 2) := by ring
    linarith only [h, hid1]
  linarith only [hLHS, hRHS, hpoly_n]

lemma five_twelfths_endgame (n k s p m e aIP aIM aPM DM D1 D2 : ℕ)
    (hk1 : 2 * k ≤ n) (hk2 : n ≤ 2 * k + 1)
    (h12 : 5 * n ≤ 12 * s) (hsk : s + 1 ≤ k) (hpk : p + 1 ≤ k)
    (hm : m + s + p = n)
    (he : 5 * e < n ^ 2)
    (hdecomp : 2 * e = 2 * aIP + 2 * aIM + 2 * aPM + DM)
    (haIP : p * (s + 1) ≤ 2 * aIP)
    (haIM : 2 * aIM ≤ m * s)
    (hDM : DM ≤ m * (k - s - 1))
    (hD1 : D1 * (m * (m - 1)) ≤ 2 * (k - s) * (m - 1) * aIM + (k - s) * (k - s - 1) * DM)
    (hD2 : D2 * (m * (m - 1)) ≤ 2 * (k - p) * (m - 1) * aPM + (k - p) * (k - p - 1) * DM) :
    25 * D1 ≤ n ^ 2 ∨ 25 * D2 ≤ n ^ 2 := by
  set y := k - s with hy_def
  set z := k - p with hz_def
  have hy1 : 1 ≤ y := by omega
  have hz1 : 1 ≤ z := by omega
  have hyzm : y + z ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hy12 : 12 * y ≤ n := by omega
  have hn12 : 12 ≤ n := by omega
  have hD1_bound : D1 * m ≤ y * m * s + y ^ 3 := by
    have hstep1 : D1 * (m * (m - 1)) ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by
      calc D1 * (m * (m - 1))
          ≤ 2 * y * (m - 1) * aIM + y * (y - 1) * DM := hD1
        _ = y * (m - 1) * (2 * aIM) + y * (y - 1) * DM := by ring
        _ ≤ y * (m - 1) * (m * s) + y * (y - 1) * (m * (y - 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ haIM) (Nat.mul_le_mul_left _ hDM)
        _ = m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by ring
    have hstep2 : D1 * (m - 1) ≤ y * (m - 1) * s + y * (y - 1) ^ 2 := by
      have : m * (D1 * (m - 1)) ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hmy : m * (y - 1) ^ 2 ≤ (m - 1) * y ^ 2 := by
      have hm' : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      have hy' : (y : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) := by omega
      have : (m : ℤ) * ((y : ℤ) - 1) ^ 2 ≤ ((m : ℤ) - 1) * (y : ℤ) ^ 2 := by
        have h1 : 0 ≤ (y : ℤ) * ((m : ℤ) - y) := mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (m : ℤ) * ((y : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        nlinarith
      rw [hm', hy'] at this
      exact_mod_cast this
    have hstep3 : (m - 1) * (D1 * m) ≤ (m - 1) * (y * m * s + y ^ 3) := by
      calc (m - 1) * (D1 * m) = m * (D1 * (m - 1)) := by ring
        _ ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := Nat.mul_le_mul_left _ hstep2
        _ = (m - 1) * (y * m * s) + y * (m * (y - 1) ^ 2) := by ring
        _ ≤ (m - 1) * (y * m * s) + y * ((m - 1) * y ^ 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hmy) _
        _ = (m - 1) * (y * m * s + y ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hstep3 (by omega)
  have hcombo : (z * D1 + y * D2) * m + y * z * (2 * aIP) ≤ y * z * (2 * e) := by
    have hyz_sub : y - 1 + (z - 1) ≤ m - 1 := by omega
    have hsum : (m - 1) * ((z * D1 + y * D2) * m) ≤
        (m - 1) * (y * z * (2 * aIM + 2 * aPM + DM)) := by
      calc (m - 1) * ((z * D1 + y * D2) * m)
          = z * (D1 * (m * (m - 1))) + y * (D2 * (m * (m - 1))) := by ring
        _ ≤ z * (2 * y * (m - 1) * aIM + y * (y - 1) * DM) +
            y * (2 * z * (m - 1) * aPM + z * (z - 1) * DM) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hD1) (Nat.mul_le_mul_left _ hD2)
        _ = (m - 1) * (y * z * (2 * aIM + 2 * aPM)) + y * z * (y - 1 + (z - 1)) * DM := by ring
        _ ≤ (m - 1) * (y * z * (2 * aIM + 2 * aPM)) + y * z * (m - 1) * DM :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hyz_sub)) _
        _ = (m - 1) * (y * z * (2 * aIM + 2 * aPM + DM)) := by ring
    have hcancel := Nat.le_of_mul_le_mul_left hsum (by omega : 0 < m - 1)
    have hdec : y * z * (2 * e) = y * z * (2 * aIM + 2 * aPM + DM) + y * z * (2 * aIP) := by
      rw [hdecomp]; ring
    omega
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  exact five_twelfths_int n y z s p m e aIP D1 D2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast le_of_lt he) (by exact_mod_cast haIP) (by exact_mod_cast hD1_bound)
    (by exact_mod_cast hcombo) (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma indep_ge_five_twelfths {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (he : 5 * G.edgeSet.ncard < Fintype.card V ^ 2)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hIcard : 5 * Fintype.card V ≤ 12 * I.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  set s := I.card with hs
  rcases le_or_gt k s with hks | hks
  · exact sparse_of_indep_ge_half G I hI hks
  · set X := (univ : Finset V) \ I with hX
    set Xp := X.filter (fun u => s < 2 * (I.filter (G.Adj u)).card) with hXp
    set Xm := X.filter (fun u => 2 * (I.filter (G.Adj u)).card ≤ s) with hXm
    have hXp_ind : ∀ u ∈ Xp, ∀ w ∈ Xp, ¬ G.Adj u w := by
      intro u hu w hw huw
      have hu' := (Finset.mem_filter.mp hu).2
      have hw' := (Finset.mem_filter.mp hw).2
      have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj w)) := by
        rw [Finset.disjoint_left]
        intro t htu htw
        exact hcf {u, w, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huw, (Finset.mem_filter.mp htu).2, (Finset.mem_filter.mp htw).2⟩)
      have hsub : (I.filter (G.Adj u)) ∪ (I.filter (G.Adj w)) ⊆ I :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega
    rcases le_or_gt k Xp.card with hkp | hkp
    · exact sparse_of_indep_ge_half G Xp hXp_ind hkp
    · set p := Xp.card with hp
      set m := Xm.card with hm
      have hdisj_IX : Disjoint I X := Finset.disjoint_sdiff
      have hunion_IX : I ∪ X = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj_pm : Disjoint Xp Xm := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have a := (Finset.mem_filter.mp hu1).2
        have b := (Finset.mem_filter.mp hu2).2
        omega
      have hunion_pm : Xp ∪ Xm = X := by
        ext u
        simp only [Xp, Xm, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_ge s (2 * (I.filter (G.Adj u)).card) with hlt | hge
          · left; exact ⟨h, hlt⟩
          · right; exact ⟨h, hge⟩
      have hm_sum : m + s + p = n := by
        have h1 : I.card + X.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj_IX, hunion_IX, Finset.card_univ]
        have h2 : Xp.card + Xm.card = X.card := by
          rw [← Finset.card_union_of_disjoint hdisj_pm, hunion_pm]
        omega
      by_cases hdeg : ∃ w ∈ Xm, k - s ≤ (Xm.filter (G.Adj w)).card
      · obtain ⟨w, -, hw⟩ := hdeg
        obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hw
        have hYXm : Y ⊆ Xm := hYsub.trans (Finset.filter_subset _ _)
        have hYind : ∀ u ∈ Y, ∀ t ∈ Y, ¬ G.Adj u t := by
          intro u hu t ht hut
          have huw := (Finset.mem_filter.mp (hYsub hu)).2
          have htw := (Finset.mem_filter.mp (hYsub ht)).2
          exact hcf {w, u, t} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, htw, hut⟩)
        have hdisj_IY : Disjoint I Y :=
          Finset.disjoint_of_subset_right (hYXm.trans (Finset.filter_subset _ _)) hdisj_IX
        have hcard_IY : (I ∪ Y).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_IY, hYcard]; omega
        refine sparse_of_finset G (I ∪ Y) hcard_IY ?_
        rw [D_union G I Y hdisj_IY hI, D_indep G Y hYind, zero_add]
        have hsum : 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card ≤ (k - s) * s := by
          calc 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card
              = ∑ u ∈ Y, 2 * (I.filter (G.Adj u)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _u ∈ Y, s := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp (hYXm hu)).2
            _ = (k - s) * s := by rw [Finset.sum_const, hYcard, smul_eq_mul]
        have h25 := two_fifths_prod n k s (by omega) (by omega) (by omega)
        nlinarith
      · push Not at hdeg
        set aIP := ∑ u ∈ Xp, (I.filter (G.Adj u)).card
        set aIM := ∑ u ∈ Xm, (I.filter (G.Adj u)).card
        set aPM := ∑ u ∈ Xm, (Xp.filter (G.Adj u)).card
        set DM := ∑ u ∈ Xm, (Xm.filter (G.Adj u)).card
        have haIP : p * (s + 1) ≤ 2 * aIP := by
          calc p * (s + 1) = ∑ _u ∈ Xp, (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ Xp, 2 * (I.filter (G.Adj u)).card :=
                Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
            _ = 2 * aIP := by rw [Finset.mul_sum]
        have haIM : 2 * aIM ≤ m * s := by
          calc 2 * aIM = ∑ u ∈ Xm, 2 * (I.filter (G.Adj u)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _u ∈ Xm, s := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
            _ = m * s := by rw [Finset.sum_const, smul_eq_mul]
        have hDM : DM ≤ m * (k - s - 1) := by
          calc DM ≤ ∑ _u ∈ Xm, (k - s - 1) :=
                Finset.sum_le_sum fun u hu => by have := hdeg u hu; omega
            _ = m * (k - s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hdecomp : 2 * G.edgeSet.ncard = 2 * aIP + 2 * aIM + 2 * aPM + DM := by
          have h1 := deg_sum_univ G
          have h2 := D_union G I X hdisj_IX hI
          rw [hunion_IX] at h2
          have h3 := D_union G Xp Xm hdisj_pm hXp_ind
          rw [hunion_pm] at h3
          have h4 : ∑ u ∈ X, (I.filter (G.Adj u)).card = aIP + aIM := by
            rw [← hunion_pm, Finset.sum_union hdisj_pm]
          omega
        obtain ⟨Y1, hY1sub, hY1card, hY1⟩ := avg_two G Xm I (k - s) (by omega) (by omega)
        obtain ⟨Y2, hY2sub, hY2card, hY2⟩ := avg_two G Xm Xp (k - p) (by omega) (by omega)
        have hdisj_IY1 : Disjoint I Y1 :=
          Finset.disjoint_of_subset_right (hY1sub.trans (Finset.filter_subset _ _)) hdisj_IX
        have hdisj_XpY2 : Disjoint Xp Y2 := Finset.disjoint_of_subset_right hY2sub hdisj_pm
        have hcard1 : (I ∪ Y1).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_IY1, hY1card]; omega
        have hcard2 : (Xp ∪ Y2).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_XpY2, hY2card]; omega
        set D1 := ∑ u ∈ I ∪ Y1, ((I ∪ Y1).filter (G.Adj u)).card
        set D2 := ∑ u ∈ Xp ∪ Y2, ((Xp ∪ Y2).filter (G.Adj u)).card
        have hD1_eq : D1 = 2 * ∑ u ∈ Y1, (I.filter (G.Adj u)).card +
            ∑ u ∈ Y1, (Y1.filter (G.Adj u)).card := by
          dsimp only [D1]; rw [D_union G I Y1 hdisj_IY1 hI]; ring
        have hD2_eq : D2 = 2 * ∑ u ∈ Y2, (Xp.filter (G.Adj u)).card +
            ∑ u ∈ Y2, (Y2.filter (G.Adj u)).card := by
          dsimp only [D2]; rw [D_union G Xp Y2 hdisj_XpY2 hXp_ind]; ring
        rw [← hD1_eq] at hY1
        rw [← hD2_eq] at hY2
        rcases five_twelfths_endgame n k s p m G.edgeSet.ncard aIP aIM aPM DM D1 D2
            (by omega) (by omega) hIcard (by omega) (by omega) hm_sum he hdecomp
            haIP haIM hDM hY1 hY2 with hfin | hfin
        · exact sparse_of_finset G (I ∪ Y1) hcard1 hfin
        · exact sparse_of_finset G (Xp ∪ Y2) hcard2 hfin

/- ## Section 6: Graphs homomorphic to `C_5` have a sparse half -/

lemma hom_C5_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Fin 5)
    (hc : ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  let P : Fin 5 → Finset V := fun i => (univ : Finset V).filter (fun v => c v = i)
  have hP_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hP_sum : ∑ i : Fin 5, (P i).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
      (t := (univ : Finset (Fin 5))) (f := c) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  have hP_ind : ∀ i : Fin 5, ∀ u ∈ P i ∪ P (i + 2), ∀ w ∈ P i ∪ P (i + 2), ¬ G.Adj u w := by
    intro i u hu w hw huw
    have hadj := hc u w huw
    have hu' : c u = i ∨ c u = i + 2 := by
      rcases Finset.mem_union.mp hu with h | h
      · left; exact (Finset.mem_filter.mp h).2
      · right; exact (Finset.mem_filter.mp h).2
    have hw' : c w = i ∨ c w = i + 2 := by
      rcases Finset.mem_union.mp hw with h | h
      · left; exact (Finset.mem_filter.mp h).2
      · right; exact (Finset.mem_filter.mp h).2
    rcases hu' with h1 | h1 <;> rcases hw' with h2 | h2 <;> rw [h1, h2] at hadj <;>
      (fin_cases i <;> simp at hadj)
  by_cases hbig : ∃ j : Fin 5, k ≤ (P j ∪ P (j + 2)).card
  · obtain ⟨j, hj⟩ := hbig
    exact sparse_of_indep_ge_half G (P j ∪ P (j + 2)) (hP_ind j) hj
  · push Not at hbig
    have hsum2 : ∑ i : Fin 5, ((P i).card + (P (i + 2)).card) = 2 * n := by
      rw [Finset.sum_add_distrib, hP_sum]
      have hshift : ∑ i : Fin 5, (P (i + 2)).card = ∑ i : Fin 5, (P i).card :=
        Fintype.sum_equiv (Equiv.addRight (2 : Fin 5)) _ _ fun _ => rfl
      rw [hshift, hP_sum]; ring
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin 5)))
      Finset.univ_nonempty (f := fun _ => 2 * n)
      (g := fun j => 5 * ((P j).card + (P (j + 2)).card))
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum, hsum2])
    have h5part : (P i).card + (P (i + 1)).card + (P (i + 2)).card + (P (i + 3)).card +
        (P (i + 4)).card = n := by
      have h5 : ∑ j : Fin 5, (P (i + j)).card = n := by
        have hshift : ∑ j : Fin 5, (P (i + j)).card = ∑ j : Fin 5, (P j).card :=
          Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
        rw [hshift, hP_sum]
      rw [Fin.sum_univ_five] at h5
      simpa [add_assoc] using h5
    have hcard_pair : ∀ j : Fin 5, (P j ∪ P (j + 2)).card = (P j).card + (P (j + 2)).card := by
      intro j
      exact Finset.card_union_of_disjoint (hP_disj j (j + 2) (by fin_cases j <;> decide))
    have hs_lt : (P i).card + (P (i + 2)).card < k := by rw [← hcard_pair i]; exact hbig i
    have h14_lt : (P (i + 1)).card + (P (i + 4)).card < k := by
      have h := hbig (i + 4)
      rw [hcard_pair] at h
      have e : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
      rw [e] at h; omega
    have h13_lt : (P (i + 1)).card + (P (i + 3)).card < k := by
      have h := hbig (i + 1)
      rw [hcard_pair] at h
      have e : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      rw [e] at h; omega
    set s := (P i).card + (P (i + 2)).card with hs_def
    rcases le_or_gt (P (i + 2)).card (P i).card with hle | hgt
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
        (show k - s ≤ (P (i + 3)).card by omega)
      have hdisj : Disjoint (P i ∪ P (i + 2)) S := by
        refine Finset.disjoint_of_subset_right hSsub ?_
        rw [Finset.disjoint_union_left]
        exact ⟨hP_disj i (i + 3) (by fin_cases i <;> decide),
               hP_disj (i + 2) (i + 3) (by fin_cases i <;> decide)⟩
      have hSind : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
        intro u hu w hw huw
        have hadj := hc u w huw
        rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp (hSsub hw)).2] at hadj
        fin_cases i <;> simp at hadj
      have hcardV : ((P i ∪ P (i + 2)) ∪ S).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_pair, hScard]; omega
      refine sparse_of_finset G ((P i ∪ P (i + 2)) ∪ S) hcardV ?_
      rw [D_union G (P i ∪ P (i + 2)) S hdisj (hP_ind i), D_indep G S hSind, zero_add]
      have hbound : ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card ≤
          (k - s) * (P (i + 2)).card := by
        calc ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card
            ≤ ∑ _u ∈ S, (P (i + 2)).card := by
              refine Finset.sum_le_sum fun u hu => Finset.card_le_card ?_
              intro w hw
              obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
              rcases Finset.mem_union.mp hwU with hwi | hwi2
              · exfalso
                have hadj := hc u w huw
                rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp hwi).2] at hadj
                fin_cases i <;> simp at hadj
              · exact hwi2
          _ = (k - s) * (P (i + 2)).card := by rw [Finset.sum_const, hScard, smul_eq_mul]
      have h25 := two_fifths_prod n k s (by omega) (by omega) hi
      have h2p : 2 * (P (i + 2)).card ≤ s := by omega
      have hmul : 2 * ((k - s) * (P (i + 2)).card) ≤ (k - s) * s := by
        calc 2 * ((k - s) * (P (i + 2)).card) = (k - s) * (2 * (P (i + 2)).card) := by ring
          _ ≤ (k - s) * s := Nat.mul_le_mul_left _ h2p
      exact (Nat.mul_le_mul_left 25 (by omega)).trans h25
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
        (show k - s ≤ (P (i + 4)).card by omega)
      have hdisj : Disjoint (P i ∪ P (i + 2)) S := by
        refine Finset.disjoint_of_subset_right hSsub ?_
        rw [Finset.disjoint_union_left]
        exact ⟨hP_disj i (i + 4) (by fin_cases i <;> decide),
               hP_disj (i + 2) (i + 4) (by fin_cases i <;> decide)⟩
      have hSind : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
        intro u hu w hw huw
        have hadj := hc u w huw
        rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp (hSsub hw)).2] at hadj
        fin_cases i <;> simp at hadj
      have hcardV : ((P i ∪ P (i + 2)) ∪ S).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_pair, hScard]; omega
      refine sparse_of_finset G ((P i ∪ P (i + 2)) ∪ S) hcardV ?_
      rw [D_union G (P i ∪ P (i + 2)) S hdisj (hP_ind i), D_indep G S hSind, zero_add]
      have hbound : ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card ≤
          (k - s) * (P i).card := by
        calc ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card
            ≤ ∑ _u ∈ S, (P i).card := by
              refine Finset.sum_le_sum fun u hu => Finset.card_le_card ?_
              intro w hw
              obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
              rcases Finset.mem_union.mp hwU with hwi | hwi2
              · exact hwi
              · exfalso
                have hadj := hc u w huw
                rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp hwi2).2] at hadj
                fin_cases i <;> simp at hadj
          _ = (k - s) * (P i).card := by rw [Finset.sum_const, hScard, smul_eq_mul]
      have h25 := two_fifths_prod n k s (by omega) (by omega) hi
      have h2p : 2 * (P i).card ≤ s := by omega
      have hmul : 2 * ((k - s) * (P i).card) ≤ (k - s) * s := by
        calc 2 * ((k - s) * (P i).card) = (k - s) * (2 * (P i).card) := by ring
          _ ≤ (k - s) * s := Nat.mul_le_mul_left _ h2p
      exact (Nat.mul_le_mul_left 25 (by omega)).trans h25

/- ## Section 7: Graphs homomorphic to `And(3)` have a sparse half (all `n`) -/

lemma fin8_add11 : ∀ i : Fin 8, i + 1 + 1 = i + 2 := by decide
lemma fin8_add12 : ∀ i : Fin 8, i + 1 + 2 = i + 3 := by decide
lemma fin8_ne_01 : ∀ i : Fin 8, i ≠ i + 1 := by decide
lemma fin8_ne_02 : ∀ i : Fin 8, i ≠ i + 2 := by decide
lemma fin8_ne_03 : ∀ i : Fin 8, i ≠ i + 3 := by decide
lemma fin8_ne_12 : ∀ i : Fin 8, i + 1 ≠ i + 2 := by decide
lemma fin8_ne_13 : ∀ i : Fin 8, i + 1 ≠ i + 3 := by decide
lemma fin8_ne_23 : ∀ i : Fin 8, i + 2 ≠ i + 3 := by decide

lemma fin8_not_adj_triple :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2) →
      (b = i ∨ b = i + 1 ∨ b = i + 2) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) → False := by
  decide

lemma fin8_adj_quad :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 1 ∨ b = i + 2 ∨ b = i + 3) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) →
      (a = i ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i) := by
  decide

lemma amgm_lin {m a b : ℕ} (hlt : a + b < m)
    (hgt : 4 * m ^ 2 < 50 * (a * (m - (a + b)))) :
    5 * (a + 2 * b) < 6 * m := by
  zify [le_of_lt hlt] at hgt
  have hsq : 0 ≤ ((a : ℤ) - 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))) := by omega
  have h2 : (4 * (m : ℤ)) ^ 2 <
      (5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))))) ^ 2 := by nlinarith
  have h3 : 4 * (m : ℤ) < 5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) := by nlinarith
  omega

lemma and3_lin_contradiction (m c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (hge : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
    (h0 : m ≤ c0 + c1 + c2 + c3 →
      5 * (c0 + 2 * (c1 + c2)) < 6 * m ∧ 5 * (c3 + 2 * (c1 + c2)) < 6 * m)
    (h1 : m ≤ c1 + c2 + c3 + c4 →
      5 * (c1 + 2 * (c2 + c3)) < 6 * m ∧ 5 * (c4 + 2 * (c2 + c3)) < 6 * m)
    (h2 : m ≤ c2 + c3 + c4 + c5 →
      5 * (c2 + 2 * (c3 + c4)) < 6 * m ∧ 5 * (c5 + 2 * (c3 + c4)) < 6 * m)
    (h3 : m ≤ c3 + c4 + c5 + c6 →
      5 * (c3 + 2 * (c4 + c5)) < 6 * m ∧ 5 * (c6 + 2 * (c4 + c5)) < 6 * m)
    (h4 : m ≤ c4 + c5 + c6 + c7 →
      5 * (c4 + 2 * (c5 + c6)) < 6 * m ∧ 5 * (c7 + 2 * (c5 + c6)) < 6 * m)
    (h5 : m ≤ c5 + c6 + c7 + c0 →
      5 * (c5 + 2 * (c6 + c7)) < 6 * m ∧ 5 * (c0 + 2 * (c6 + c7)) < 6 * m)
    (h6 : m ≤ c6 + c7 + c0 + c1 →
      5 * (c6 + 2 * (c7 + c0)) < 6 * m ∧ 5 * (c1 + 2 * (c7 + c0)) < 6 * m)
    (h7 : m ≤ c7 + c0 + c1 + c2 →
      5 * (c7 + 2 * (c0 + c1)) < 6 * m ∧ 5 * (c2 + 2 * (c0 + c1)) < 6 * m) :
    False := by
  by_cases w0 : m ≤ c0 + c1 + c2 + c3
  · obtain ⟨h0L, h0R⟩ := h0 w0
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
  · obtain ⟨h4L, h4R⟩ := h4 (by omega)
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega

lemma and3_quad_arith (m : ℕ) (c : Fin 8 → ℕ)
    (hge : 2 * m ≤ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7)
    (htri : ∀ i : Fin 8, c i + c (i + 1) + c (i + 2) < m) :
    ∃ i : Fin 8,
      m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) ∧
      (50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) ≤ 4 * m ^ 2 ∨
       50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) ≤ 4 * m ^ 2) := by
  by_contra h
  push Not at h
  have hlin : ∀ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) →
      5 * (c i + 2 * (c (i + 1) + c (i + 2))) < 6 * m ∧
      5 * (c (i + 3) + 2 * (c (i + 1) + c (i + 2))) < 6 * m := by
    intro i hW
    obtain ⟨hL, hR⟩ := h i hW
    have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
      have := htri (i + 1)
      rwa [fin8_add11 i, fin8_add12 i] at this
    refine ⟨amgm_lin (by have := htri i; omega) (by simpa [Nat.add_assoc] using hL),
            amgm_lin (by omega) ?_⟩
    have heq : c (i + 3) + (c (i + 1) + c (i + 2)) = c (i + 1) + c (i + 2) + c (i + 3) := by omega
    rwa [heq]
  exact and3_lin_contradiction m (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) hge
    (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4) (hlin 5) (hlin 6) (hlin 7)

lemma and3_hom_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : V → Fin 8)
    (hφ : ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  set m := Fintype.card V / 2 with hm_def
  have h2m_le : 2 * m ≤ Fintype.card V := by omega
  have h4m2_le : 4 * m ^ 2 ≤ Fintype.card V ^ 2 := by nlinarith
  let P : Fin 8 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let c : Fin 8 → ℕ := fun i => (P i).card
  have hmemP : ∀ i v, v ∈ P i ↔ φ v = i := by intro i v; simp [P]
  have hdisj : ∀ a b : Fin 8, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab (((hmemP a v).mp hva).symm.trans ((hmemP b v).mp hvb))
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = Fintype.card V := by
    have huniv : Finset.univ.biUnion P = (Finset.univ : Finset V) := by
      ext v; simp [P]
    have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 8))) (t := P)
      (fun a _ b _ hab => hdisj a b hab)
    rw [huniv, Finset.card_univ] at hcard
    rw [hcard]
    simp [c, Fin.sum_univ_eight]
  have hge : 2 * m ≤ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 := by omega
  by_cases htri : ∃ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2)
  · obtain ⟨i, hi⟩ := htri
    let U : Finset V := P i ∪ P (i + 1) ∪ P (i + 2)
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have hUcard : U.card = c i + c (i + 1) + c (i + 2) := by
      dsimp only [U, c]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01]
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (hUcard.symm ▸ hi)
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have hle := induce_edge_card_le_prod G S ∅ ∅ (by
        intro u hu v hv hadj
        have hφu : φ u = i ∨ φ u = i + 1 ∨ φ u = i + 2 := by
          have := hSU hu; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i u).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) u).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) u).mp h3'))
        have hφv : φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 := by
          have := hSU hv; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i v).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) v).mp h3'))
        exact False.elim (fin8_not_adj_triple i (φ u) (φ v) hφu hφv (hφ u v hadj)))
      simpa using hle
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard]; omega
    · omega
  · push Not at htri
    obtain ⟨i, hW, hbound⟩ := and3_quad_arith m c hge htri
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h03 : Disjoint (P i) (P (i + 3)) := hdisj i (i + 3) (fin8_ne_03 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have h13 : Disjoint (P (i + 1)) (P (i + 3)) := hdisj (i + 1) (i + 3) (fin8_ne_13 i)
    have h23 : Disjoint (P (i + 2)) (P (i + 3)) := hdisj (i + 2) (i + 3) (fin8_ne_23 i)
    rcases hbound with hL | hR
    · have hTle : m - (c i + c (i + 1) + c (i + 2)) ≤ (P (i + 3)).card := by
        change m - (c i + c (i + 1) + c (i + 2)) ≤ c (i + 3); omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := P i ∪ P (i + 1) ∪ P (i + 2) ∪ T
      have hScard : S.card = m := by
        have hdisjT : Disjoint (P i ∪ P (i + 1) ∪ P (i + 2)) T :=
          Finset.disjoint_of_subset_right hTsub
            (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩)
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
            Finset.card_union_of_disjoint h01, hTcard]
        change c i + c (i + 1) + c (i + 2) + (m - (c i + c (i + 1) + c (i + 2))) = m
        have := htri i; omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact False.elim ((fin8_ne_03 i) (((hmemP i v).mp h0').symm.trans hφv))
            · exact False.elim ((fin8_ne_13 i) (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_23 i) (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact hvT
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact Or.inl ((hmemP i v).mp h0')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT))))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤
          c i * (m - (c i + c (i + 1) + c (i + 2))) := by
        have hle := induce_edge_card_le_prod G S (P i) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP i v).mpr hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard]; omega
      · calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) := Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hL
          _ ≤ Fintype.card V ^ 2 := h4m2_le
    · have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
        have := htri (i + 1)
        rwa [fin8_add11 i, fin8_add12 i] at this
      have hTle : m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ (P i).card := by
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ c i; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := T ∪ P (i + 1) ∪ P (i + 2) ∪ P (i + 3)
      have hScard : S.card = m := by
        have hT1 : Disjoint T (P (i + 1)) := Finset.disjoint_of_subset_left hTsub h01
        have hT2 : Disjoint T (P (i + 2)) := Finset.disjoint_of_subset_left hTsub h02
        have hT3 : Disjoint T (P (i + 3)) := Finset.disjoint_of_subset_left hTsub h03
        dsimp only [S]
        rw [Finset.card_union_of_disjoint
              (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT3, h13⟩, h23⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT2, h12⟩),
            Finset.card_union_of_disjoint hT1, hTcard]
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) + c (i + 1) + c (i + 2) + c (i + 3) = m
        omega
      have hmemT : ∀ v ∈ S, φ v = i → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact hvT
            · exact False.elim ((fin8_ne_01 i).symm (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_02 i).symm (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact False.elim ((fin8_ne_03 i).symm (((hmemP (i + 3) v).mp h3').symm.trans hφv))
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact Or.inl ((hmemP i v).mp (hTsub hvT))
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp h3')))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤
          c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3))) := by
        have hle := induce_edge_card_le_prod G S (P (i + 3)) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inr ⟨hmemT u hu hu0, (hmemP (i + 3) v).mpr hv3⟩
          · exact Or.inl ⟨(hmemP (i + 3) u).mpr hu3, hmemT v hv hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard]; omega
      · calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) :=
              Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hR
          _ ≤ Fintype.card V ^ 2 := h4m2_le

/- ## Section 8: Jin / Häggkvist theorem (`δ(G) > 3 n / 8 → C_5`-homomorphic) -/

lemma cyclic_of_walk {V : Type} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (_hpos : 0 < p.length) :
    ∃ f : ℕ → V, ∀ i < p.length, G.Adj (f i) (f ((i + 1) % p.length)) := by
  refine ⟨fun i => p.getVert i, fun i hi => ?_⟩
  by_cases hlast : i + 1 = p.length
  · rw [hlast, Nat.mod_self]
    have h1 := p.adj_getVert_succ hi
    rw [hlast, SimpleGraph.Walk.getVert_length] at h1
    simpa [SimpleGraph.Walk.getVert_zero] using h1
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact p.adj_getVert_succ hi

lemma bipartite_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨fun v => if distParity v then 0 else 1, fun u v huv => ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
  have hsame : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) := by rw [hcomp]
  set p := Classical.choice (hreach u) with hp_def
  set q := Classical.choice (hreach v) with hq_def
  let q' : G.Walk (rep (G.connectedComponentMk u)) v := q.copy hsame.symm rfl
  have hqlen : q'.length = q.length := SimpleGraph.Walk.length_copy q hsame.symm rfl
  let w : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    p.append (SimpleGraph.Walk.cons huv q'.reverse)
  have hw_len : w.length = p.length + 1 + q.length := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hqlen]
    omega
  have hnotodd := hno_walk _ w
  rw [hw_len] at hnotodd
  have hdiff : distParity u ≠ distParity v := by
    intro heq
    dsimp only [distParity] at heq
    rw [decide_eq_decide, ← hp_def, ← hq_def] at heq
    apply hnotodd
    rcases Nat.even_or_odd p.length with hp | hp
    · have hq := heq.mp hp
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · have hq : Odd q.length := by
        rcases Nat.even_or_odd q.length with hqe | hqo
        · exfalso; exact (Nat.not_even_iff_odd.mpr hp) (heq.mpr hqe)
        · exact hqo
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
  cases hu : distParity u <;> cases hv : distParity v <;> simp_all

lemma arc_cycle {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L) (f : ℕ → V)
    (hf : ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) (x : V) (s d : ℕ) (hd : 0 < d)
    (hs : G.Adj x (f (s % L))) (he : G.Adj x (f ((s + d) % L))) :
    ∃ g : ℕ → V, ∀ t < d + 2, G.Adj (g t) (g ((t + 1) % (d + 2))) := by
  refine ⟨fun t => if t = 0 then x else f ((s + t - 1) % L), fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : (0 + 1) % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simpa using hs
  · by_cases htlast : t = d + 1
    · subst htlast
      have h1 : (d + 1 + 1) % (d + 2) = 0 := Nat.mod_self _
      rw [h1]
      have h2 : s + (d + 1) - 1 = s + d := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h2]
      exact he.symm
    · have h1 : (t + 1) % (d + 2) = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hmod := hf ((s + t - 1) % L) (Nat.mod_lt _ hL)
      have hstep : ((s + t - 1) % L + 1) % L = (s + (t + 1) - 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hstep] at hmod
      exact hmod

lemma bipartite_or_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card) :
    (∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) ∨
      ∃ v : Fin 5 → V, ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
  classical
  by_cases hodd : ∃ L, Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))
  · right
    set L := Nat.find hodd with hL_def
    have hL_spec : Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L)) :=
      Nat.find_spec hodd
    have hL_min : ∀ L' < L, Odd L' →
        ¬ ∃ f : ℕ → V, ∀ i < L', G.Adj (f i) (f ((i + 1) % L')) :=
      fun L' hlt ho => fun hex => Nat.find_min hodd hlt ⟨ho, hex⟩
    obtain ⟨hL_odd, f, hf⟩ := hL_spec
    have hL_ne1 : L ≠ 1 := by
      intro h1
      have h0 := hf 0 (by omega)
      rw [h1] at h0; norm_num at h0
    have hL_ne3 : L ≠ 3 := by
      intro h3
      have e0 := hf 0 (by omega)
      have e1 := hf 1 (by omega)
      have e2 := hf 2 (by omega)
      rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
      exact hcf {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
    have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
    by_cases hL5 : L = 5
    · refine ⟨fun i => f i.1, fun i => ?_⟩
      have h := hf i.1 (by omega)
      rw [hL5] at h
      have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
      rw [← hval] at h
      exact h
    · exfalso
      have hL7 : 7 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
      have hnb_le2 : ∀ x : V,
          ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card ≤ 2 := by
        intro x
        by_contra hgt
        push Not at hgt
        have h3 : 3 ≤ ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := hgt
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
        obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hcL⟩ :
            ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < L := by
          obtain ⟨u, hu, hT1⟩ : ∃ u ∈ T, (T.erase u).card = 2 := by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            exact ⟨u, hu, by rw [Finset.card_erase_of_mem hu, hTcard]⟩
          obtain ⟨v, hv, hT2⟩ : ∃ v ∈ T.erase u, ((T.erase u).erase v).card = 1 := by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase u).card)
            exact ⟨v, hv, by rw [Finset.card_erase_of_mem hv, hT1]⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hT2
          have hw' : w ∈ (T.erase u).erase v := by rw [hw]; simp
          have hvT : v ∈ T := Finset.mem_of_mem_erase hv
          have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
          have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          have hvw : v ≠ w := (Finset.mem_erase.mp hw').1.symm
          have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw')).1.symm
          have ne1 : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
          have ne2 : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
          have ne3 : u.1 ≠ w.1 := fun e => huw (Fin.ext e)
          rcases lt_or_gt_of_ne ne1 with h1 | h1 <;>
          rcases lt_or_gt_of_ne ne2 with h2 | h2 <;>
          rcases lt_or_gt_of_ne ne3 with h3' | h3'
          · exact ⟨u, hu, v, hvT, w, hwT, h1, h2, w.2⟩
          · omega
          · exact ⟨u, hu, w, hwT, v, hvT, h3', h2, v.2⟩
          · exact ⟨w, hwT, u, hu, v, hvT, h3', h1, v.2⟩
          · exact ⟨v, hvT, u, hu, w, hwT, h1, h3', w.2⟩
          · exact ⟨v, hvT, w, hwT, u, hu, h2, h3', u.2⟩
          · omega
          · exact ⟨w, hwT, v, hvT, u, hu, h2, h1, u.2⟩
        have hxa : G.Adj x (f a.1) := (Finset.mem_filter.mp (hTsub ha)).2
        have hxb : G.Adj x (f b.1) := (Finset.mem_filter.mp (hTsub hb)).2
        have hxc : G.Adj x (f c.1) := (Finset.mem_filter.mp (hTsub hc)).2
        set d1 := b.1 - a.1
        set d2 := c.1 - b.1
        set d3 := L - (c.1 - a.1)
        have hd1_ge2 : 2 ≤ d1 := by
          by_contra h1
          have : b.1 = a.1 + 1 := by omega
          have hadj := hf a.1 a.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f a.1, f b.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hadj⟩)
        have hd2_ge2 : 2 ≤ d2 := by
          by_contra h1
          have : c.1 = b.1 + 1 := by omega
          have hadj := hf b.1 b.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f b.1, f c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxb, hxc, hadj⟩)
        have hd3_ge2 : 2 ≤ d3 := by
          by_contra h1
          have hcL' : c.1 = L - 1 := by omega
          have ha0 : a.1 = 0 := by omega
          have hadj := hf c.1 c.2
          have e1 : (c.1 + 1) % L = a.1 := by
            rw [hcL', ha0, show L - 1 + 1 = L by omega, Nat.mod_self]
          rw [e1] at hadj
          exact hcf {x, f c.1, f a.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxc, hxa, hadj⟩)
        have hsumd : d1 + d2 + d3 = L := by omega
        rcases Nat.even_or_odd d1 with h1e | h1o
        · rcases Nat.even_or_odd d2 with h2e | h2o
          · have h3o : Odd d3 := by
              rcases h1e with ⟨p, hp⟩; rcases h2e with ⟨q, hq⟩; rcases hL_odd with ⟨r, hr⟩
              exact ⟨r - p - q, by omega⟩
            have h3o2 : Odd (d3 + 2) := by rcases h3o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : c.1 % L = c.1 := Nat.mod_eq_of_lt c.2
            have e2 : (c.1 + d3) % L = a.1 := by
              have : c.1 + d3 = L + a.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
            exact hL_min (d3 + 2) (by omega) h3o2
              (arc_cycle (by omega) f hf x c.1 d3 (by omega)
                (by rw [e1]; exact hxc) (by rw [e2]; exact hxa))
          · have h2o2 : Odd (d2 + 2) := by rcases h2o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : b.1 % L = b.1 := Nat.mod_eq_of_lt b.2
            have e2 : (b.1 + d2) % L = c.1 := by
              have : b.1 + d2 = c.1 := by omega
              rw [this, Nat.mod_eq_of_lt c.2]
            exact hL_min (d2 + 2) (by omega) h2o2
              (arc_cycle (by omega) f hf x b.1 d2 (by omega)
                (by rw [e1]; exact hxb) (by rw [e2]; exact hxc))
        · have h1o2 : Odd (d1 + 2) := by rcases h1o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
          have e1 : a.1 % L = a.1 := Nat.mod_eq_of_lt a.2
          have e2 : (a.1 + d1) % L = b.1 := by
            have : a.1 + d1 = b.1 := by omega
            rw [this, Nat.mod_eq_of_lt b.2]
          exact hL_min (d1 + 2) (by omega) h1o2
            (arc_cycle (by omega) f hf x a.1 d1 (by omega)
              (by rw [e1]; exact hxa) (by rw [e2]; exact hxb))
      have hdouble : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card =
          ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [G.adj_comm]
      have hupper : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card ≤
          2 * Fintype.card V := by
        rw [hdouble]
        calc ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card
            ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hnb_le2 x
          _ = 2 * Fintype.card V := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hlower : L * (3 * Fintype.card V + 1) ≤
          8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
        calc L * (3 * Fintype.card V + 1)
            = ∑ _i : Fin L, (3 * Fintype.card V + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin L, 8 * ((univ : Finset V).filter (G.Adj (f i.1))).card :=
              Finset.sum_le_sum fun i _ => hdeg (f i.1)
          _ = 8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
              rw [Finset.mul_sum]
      nlinarith
  · left
    exact bipartite_of_no_odd_cycle G (fun L hL hex => hodd ⟨L, hL, hex⟩)

lemma fin5_haggkvist_check : ∀ (S1 S2 : Finset (Fin 5)),
    (∀ j : Fin 5, j + 4 ∈ S1 ∪ S2 ∨ j + 1 ∈ S1 ∪ S2) →
    ∀ c1 c2 : Fin 5,
      (S1 = {c1 + 4, c1 + 1} ∨ S1 = {c1 + 4}) →
      (S2 = {c2 + 4, c2 + 1} ∨ S2 = {c2 + 4}) →
      c1 + 1 = c2 ∨ c2 + 1 = c1 := by
  intro S1 S2 hhit c1 c2 h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    (simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hhit;
     revert hhit c1 c2; decide)

lemma fin5_indep_classify : ∀ (S : Finset (Fin 5)), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b) →
    ∃ c : Fin 5, S = {c + 4, c + 1} ∨ S = {c + 4} := by
  intro S hne hind
  obtain ⟨x, hx⟩ := hne
  have h1 : x + 1 ∉ S := fun h => hind x hx (x + 1) h rfl
  have h4 : x + 4 ∉ S := fun h => hind (x + 4) h x hx (by fin_cases x <;> decide)
  have hmem : ∀ y : Fin 5, y = x ∨ y = x + 1 ∨ y = x + 2 ∨ y = x + 3 ∨ y = x + 4 := by
    intro y; fin_cases x <;> fin_cases y <;> decide
  by_cases h2 : x + 2 ∈ S
  · have h3 : x + 3 ∉ S := fun h => hind (x + 2) h2 (x + 3) h (by fin_cases x <;> decide)
    refine ⟨x + 1, Or.inl ?_⟩
    ext y
    have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
    have e2 : x + 1 + 1 = x + 2 := by fin_cases x <;> decide
    rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      rcases hmem y with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hy h1
      · exact Or.inr rfl
      · exact absurd hy h3
      · exact absurd hy h4
    · rintro (rfl | rfl) <;> assumption
  · by_cases h3 : x + 3 ∈ S
    · refine ⟨x + 4, Or.inl ?_⟩
      ext y
      have e1 : x + 4 + 4 = x + 3 := by fin_cases x <;> decide
      have e2 : x + 4 + 1 = x := by fin_cases x <;> decide
      rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact Or.inl rfl
        · exact absurd hy h4
      · rintro (rfl | rfl) <;> assumption
    · refine ⟨x + 1, Or.inr ?_⟩
      ext y
      have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
      rw [e1, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact absurd hy h3
        · exact absurd hy h4
      · rintro rfl; exact hx

lemma haggkvist_of_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card)
    (v : Fin 5 → V) (hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    ∃ c : V → Fin 5, ∀ u w, G.Adj u w → c u + 1 = c w ∨ c w + 1 = c u := by
  classical
  set n := Fintype.card V with hn
  let A : Fin 5 → Finset V := fun i =>
    (univ : Finset V).filter (fun x => G.Adj x (v (i + 4)) ∧ G.Adj x (v (i + 1)))
  have hv_adj_prev : ∀ i : Fin 5, G.Adj (v i) (v (i + 4)) := by
    intro i
    have h := hv (i + 4)
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    rw [e] at h; exact h.symm
  have hv_mem : ∀ i : Fin 5, v i ∈ A i := by
    intro i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv_adj_prev i, hv i⟩
  have hno_consec : ∀ (x : V) (i : Fin 5), ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
    intro x i ⟨h1, h2⟩
    exact hcf {x, v i, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, hv i⟩)
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hxj).2
    have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl
    · have e : i + 1 + 4 = i := by fin_cases i <;> decide
      have e2 : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 4) ⟨h1, by rw [e2]; exact h3⟩
    · have e2 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have e3 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e2] at h4
      exact hno_consec x (i + 3) ⟨h4, by rw [e3]; exact h1⟩
    · have e : i + 3 + 4 = i + 2 := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 1) ⟨h2, by
        have e2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        rw [e2]; exact h3⟩
    · have e : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h4
      exact hno_consec x i ⟨h4, h2⟩
  have hA_adj : ∀ (i j : Fin 5) (x : V), x ∈ A i → ∀ y ∈ A j, G.Adj x y →
      i + 1 = j ∨ j + 1 = i := by
    intro i j x hxi y hyj hxy
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hyj).2
    by_contra hnot
    have hcases : j = i ∨ j = i + 2 ∨ j = i + 3 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · exact hcf {x, y, v (j + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy2⟩)
    · have e : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
      rw [e] at hy1
      exact hcf {x, y, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy1⟩)
    · have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e] at hy2
      exact hcf {x, y, v (i + 4)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx1, hy2⟩)
  set Aall := (univ : Finset (Fin 5)).biUnion A with hAall
  set R := (univ : Finset V) \ Aall with hR
  have hdisj_AR : Disjoint Aall R := Finset.disjoint_sdiff
  have hunion_AR : Aall ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hAR_card : Aall.card + R.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_AR, hunion_AR, Finset.card_univ]
  have hR_small : 8 * R.card + 5 ≤ n := by
    have hcnt_x : ∀ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card ≤
        if x ∈ Aall then 2 else 1 := by
      intro x
      set T := (univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))
      have hTind : ∀ a ∈ T, ∀ b ∈ T, a + 1 ≠ b := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        rw [← hab] at h2
        exact hno_consec x a ⟨h1, h2⟩
      have hT_le2 : T.card ≤ 2 := by
        rcases T.eq_empty_or_nonempty with hTe | hTne
        · simp [hTe]
        · obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
          · rw [hi]; exact Finset.card_le_two
          · rw [hi, Finset.card_singleton]; omega
      split_ifs with hxA
      · exact hT_le2
      · by_contra hgt
        have hT2 : T.card = 2 := by omega
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
        · have hxAi : x ∈ A i := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            have m1 : i + 4 ∈ T := by rw [hi]; simp
            have m2 : i + 1 ∈ T := by rw [hi]; simp
            exact ⟨(Finset.mem_filter.mp m1).2, (Finset.mem_filter.mp m2).2⟩
          exact hxA (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxAi⟩)
        · rw [hi, Finset.card_singleton] at hT2; omega
    have hdouble : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card =
        ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [G.adj_comm]
    have hupper : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card ≤
        2 * Aall.card + R.card := by
      rw [hdouble]
      calc ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card
          ≤ ∑ x : V, (if x ∈ Aall then 2 else 1) := Finset.sum_le_sum fun x _ => hcnt_x x
        _ = ∑ x ∈ Aall, 2 + ∑ x ∈ R, 1 := by
            rw [← hunion_AR, Finset.sum_union hdisj_AR]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hx' : x ∉ Aall := Finset.disjoint_right.mp hdisj_AR hx
              simp [hx']
        _ = 2 * Aall.card + R.card := by
            rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
    have hlower : 5 * (3 * n + 1) ≤
        8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by
      calc 5 * (3 * n + 1) = ∑ _i : Fin 5, (3 * n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin 5, 8 * ((univ : Finset V).filter (G.Adj (v i))).card :=
            Finset.sum_le_sum fun i _ => hdeg (v i)
        _ = 8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by
            rw [Finset.mul_sum]
    omega
  have htriple : ∀ x y z : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj z)) →
      Disjoint (Aall.filter (G.Adj y)) (Aall.filter (G.Adj z)) → False := by
    intro x y z hxy hdxy hdxz hdyz
    have hdeg_split : ∀ w : V, ((univ : Finset V).filter (G.Adj w)).card =
        (Aall.filter (G.Adj w)).card + (R.filter (G.Adj w)).card := by
      intro w
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hA3 : (Aall.filter (G.Adj x)).card + (Aall.filter (G.Adj y)).card +
        (Aall.filter (G.Adj z)).card ≤ Aall.card := by
      have hd12 : Disjoint (Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y))
          (Aall.filter (G.Adj z)) :=
        Finset.disjoint_union_left.mpr ⟨hdxz, hdyz⟩
      have hsub : Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y) ∪ Aall.filter (G.Adj z) ⊆ Aall :=
        Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hdxy] at hc
      exact hc
    have hRxy : (R.filter (G.Adj x)).card + (R.filter (G.Adj y)).card ≤ R.card := by
      have hd : Disjoint (R.filter (G.Adj x)) (R.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
      have hsub : R.filter (G.Adj x) ∪ R.filter (G.Adj y) ⊆ R :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hc
      exact hc
    have hRz : (R.filter (G.Adj z)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hdx := hdeg x
    have hdy := hdeg y
    have hdz := hdeg z
    rw [hdeg_split x] at hdx
    rw [hdeg_split y] at hdy
    rw [hdeg_split z] at hdz
    omega
  have hdisj_of_adj : ∀ x y : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
  let S : V → Finset (Fin 5) := fun x =>
    (univ : Finset (Fin 5)).filter (fun i => ∃ u ∈ A i, G.Adj x u)
  have hS_ne : ∀ x : V, (S x).Nonempty := by
    intro x
    have hdeg_split : ((univ : Finset V).filter (G.Adj x)).card =
        (Aall.filter (G.Adj x)).card + (R.filter (G.Adj x)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hdx := hdeg x
    rw [hdeg_split] at hdx
    have hRx : (R.filter (G.Adj x)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hpos : 0 < (Aall.filter (G.Adj x)).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨huA, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hui, hxu⟩⟩
  have hS_ind : ∀ x : V, ∀ a ∈ S x, ∀ b ∈ S x, a + 1 ≠ b := by
    intro x a ha b hb hab
    subst hab
    obtain ⟨u, hua, hxu⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨w, hwb, hxw⟩ := (Finset.mem_filter.mp hb).2
    have hdisj_uw : Disjoint (Aall.filter (G.Adj u)) (Aall.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]
      intro t htu htw
      obtain ⟨htA, hut⟩ := Finset.mem_filter.mp htu
      obtain ⟨-, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have h1 := hA_adj a k u hua t htk hut
      have h2 := hA_adj (a + 1) k w hwb t htk hwt
      have hcontra : ∀ a k : Fin 5, (a + 1 = k ∨ k + 1 = a) →
          (a + 1 + 1 = k ∨ k + 1 = a + 1) → False := by decide
      exact hcontra a k h1 h2
    exact htriple x u w hxu (hdisj_of_adj x u hxu) (hdisj_of_adj x w hxw) hdisj_uw
  have hS_hit : ∀ x y : V, G.Adj x y → ∀ j : Fin 5, j + 4 ∈ S x ∪ S y ∨ j + 1 ∈ S x ∪ S y := by
    intro x y hxy j
    by_contra hmiss
    push Not at hmiss
    obtain ⟨hm1, hm2⟩ := hmiss
    have hdj : ∀ w : V, j + 4 ∉ S w → j + 1 ∉ S w →
        Disjoint (Aall.filter (G.Adj w)) (Aall.filter (G.Adj (v j))) := by
      intro w h1 h2
      rw [Finset.disjoint_left]
      intro t htw htv
      obtain ⟨htA, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨-, hvt⟩ := Finset.mem_filter.mp htv
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have hk := hA_adj j k (v j) (hv_mem j) t htk hvt
      rcases hk with rfl | hk2
      · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
      · have hprev : ∀ j k : Fin 5, k + 1 = j → k = j + 4 := by decide
        have ek : k = j + 4 := hprev j k hk2
        subst ek
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
    have hx1 : j + 4 ∉ S x := fun h => hm1 (Finset.mem_union_left _ h)
    have hx2 : j + 1 ∉ S x := fun h => hm2 (Finset.mem_union_left _ h)
    have hy1 : j + 4 ∉ S y := fun h => hm1 (Finset.mem_union_right _ h)
    have hy2 : j + 1 ∉ S y := fun h => hm2 (Finset.mem_union_right _ h)
    exact htriple x y (v j) hxy (hdisj_of_adj x y hxy) (hdj x hx1 hx2) (hdj y hy1 hy2)
  let c : V → Fin 5 := fun x =>
    Classical.choose (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  have hc_spec : ∀ x : V, S x = {c x + 4, c x + 1} ∨ S x = {c x + 4} :=
    fun x => Classical.choose_spec (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  refine ⟨c, fun x y hxy => ?_⟩
  exact fin5_haggkvist_check (S x) (S y) (hS_hit x y hxy) (c x) (c y) (hc_spec x) (hc_spec y)

lemma jin_min_deg_le_three_eighths {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V := by
  by_contra hdeg
  push Not at hdeg
  have hdeg' : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card := by
    intro v
    rw [← ncard_neighborSet_eq_card_filter]
    exact hdeg v
  rcases bipartite_or_C5 G hcf hdeg' with ⟨c, hc⟩ | ⟨v, hv⟩
  · exact hC5 ⟨c, hc⟩
  · exact hC5 (haggkvist_of_C5 G hcf hdeg' v hv)

/- ## Section 9: Case A asymmetric covering-cut elimination -/

lemma deg_lt_five_twelfths_of_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V) (v : V) :
    12 * (G.neighborSet v).ncard < 5 * Fintype.card V := by
  classical
  apply halpha (G.neighborSet v)
  intro x hx y hy _ hxy
  exact hcf {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

lemma caseA_cut_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn12 : 12 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hcut : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let Nu : Finset V := (univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (univ : Finset V).filter (G.Adj w)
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
    have := deg_lt_five_twelfths_of_alpha G hcf halpha u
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
    apply induce_edge_card_le_prod G S (Nu \ Nw) B'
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

lemma caseA_common_nbhd_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn12 : 12 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V)
    (u w : V)
    (hcut : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard)) :
    50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V := by
  let Nu : Finset V := (univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (univ : Finset V).filter (G.Adj w)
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
    have := deg_lt_five_twelfths_of_alpha G hcf halpha u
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

/- ## Section 10: Case B walk-counting degree-moment theorem and `δ(G) < n / 3` -/

lemma caseB_degree_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) := by
  set n := Fintype.card V with hn_def
  let N : V → Finset V := fun v => (univ : Finset V).filter (G.Adj v)
  have hd_eq : ∀ v : V, (G.neighborSet v).ncard = (N v).card :=
    fun v => ncard_neighborSet_eq_card_filter G v
  have hpair_lt : ∀ u w : V, ¬ G.Adj u w →
      2 * ((N u).card : ℤ) + 2 * ((N w).card : ℤ) - 2 * ((N u ∩ N w).card : ℤ) < (n : ℤ) := by
    intro u w hnuw
    have hunion_coe : ((N u ∪ N w : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      ext x; simp [N, SimpleGraph.mem_neighborSet]
    have hlt : 2 * (N u ∪ N w).card < n := by
      have := hB u w hnuw
      rwa [← hunion_coe, Set.ncard_coe_finset] at this
    have hinc := Finset.card_union_add_card_inter (N u) (N w)
    have hlt_z : 2 * ((N u ∪ N w).card : ℤ) < (n : ℤ) := by exact_mod_cast hlt
    have hinc_z : ((N u ∪ N w).card : ℤ) + ((N u ∩ N w).card : ℤ) =
        ((N u).card : ℤ) + ((N w).card : ℤ) := by exact_mod_cast hinc
    linarith
  let P : Finset (V × V) := (univ : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2)
  have hPne : P.Nonempty := by
    obtain ⟨v0, -⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; exact hn :
      0 < (univ : Finset V).card)
    exact ⟨(v0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩⟩
  have hsum_lt :
      ∑ p ∈ P, (2 * ((N p.1).card : ℤ) + 2 * ((N p.2).card : ℤ) -
        2 * ((N p.1 ∩ N p.2).card : ℤ)) <
      ∑ _p ∈ P, (n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty hPne fun p hp => hpair_lt p.1 p.2 (Finset.mem_filter.mp hp).2
  set S : ℤ := ∑ v : V, ((N v).card : ℤ)
  set D : ℤ := ∑ v : V, ((N v).card : ℤ) ^ 2
  have hnonadj_card : ∀ u : V,
      (((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) = (n : ℤ) - ((N u).card : ℤ) := by
    intro u
    have hdisj : Disjoint (N u) ((univ : Finset V).filter (fun w => ¬ G.Adj u w)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    have hunion : N u ∪ (univ : Finset V).filter (fun w => ¬ G.Adj u w) = univ := by
      ext w
      simp only [N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h1 : (N u).card + ((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h1z : ((N u).card : ℤ) + (((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) =
        (n : ℤ) := by exact_mod_cast h1
    linarith
  have hsum_n : (∑ _p ∈ P, (n : ℤ)) = (n : ℤ) ^ 3 - (n : ℤ) * S := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then (n : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * (n : ℤ) := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]
    dsimp only [n, S]
    ring
  have hsum_p1 : (∑ p ∈ P, ((N p.1).card : ℤ)) = (n : ℤ) * S - D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then ((N u).card : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * ((N u).card : ℤ) := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
    rfl
  have hsum_p2 : (∑ p ∈ P, ((N p.2).card : ℤ)) = (n : ℤ) * S - D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    have hsym : (∑ w : V, ∑ u : V, if ¬ G.Adj u w then ((N w).card : ℤ) else 0) =
        ∑ w : V, ∑ u : V, if ¬ G.Adj w u then ((N w).card : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [G.adj_comm]
    rw [hsym]
    have hinner : ∀ w : V, (∑ u : V, if ¬ G.Adj w u then ((N w).card : ℤ) else 0) =
        ((n : ℤ) - ((N w).card : ℤ)) * ((N w).card : ℤ) := by
      intro w
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card w]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
    rfl
  have hsum_inter : (∑ p ∈ P, ((N p.1 ∩ N p.2).card : ℤ)) = D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hdrop : ∀ u w : V, (if ¬ G.Adj u w then ((N u ∩ N w).card : ℤ) else 0) =
        ((N u ∩ N w).card : ℤ) := by
      intro u w
      by_cases hadj : G.Adj u w
      · have hempty : N u ∩ N w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvu, hvw⟩ := Finset.mem_inter.mp hv
          exact hcf {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨hadj, (Finset.mem_filter.mp hvu).2, (Finset.mem_filter.mp hvw).2⟩)
        simp [hadj, hempty]
      · simp [hadj]
    simp_rw [hdrop]
    have hcard_sum : ∀ u w : V, ((N u ∩ N w).card : ℤ) =
        ∑ v : V, if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0 := by
      intro u w
      have hset : N u ∩ N w = (univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v) := by
        ext v; simp [N]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    simp_rw [hcard_sum]
    calc ∑ u : V, ∑ w : V, ∑ v : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0)
        = ∑ u : V, ∑ v : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ v : V, ∑ u : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) :=
            Finset.sum_comm
      _ = ∑ v : V, ((N v).card : ℤ) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hprod : (∑ u : V, ∑ w : V, if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) =
                (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) *
                (∑ w : V, if G.Adj v w then (1 : ℤ) else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have h1' : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
              have h2' : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
              simp only [h1', h2']
              by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
            rw [hprod]
            have hNv : (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) = ((N v).card : ℤ) := by
              dsimp only [N]
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
            rw [hNv, sq]
  have hLHS : (∑ p ∈ P, (2 * ((N p.1).card : ℤ) + 2 * ((N p.2).card : ℤ) -
        2 * ((N p.1 ∩ N p.2).card : ℤ))) =
      4 * (n : ℤ) * S - 6 * D := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_p1, hsum_p2, hsum_inter]
    ring
  have hineq : 0 < 6 * D - 5 * (n : ℤ) * S + (n : ℤ) ^ 3 := by
    linarith [hsum_lt, hLHS, hsum_n]
  have hfact : (∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
        ((2 * (G.neighborSet v).ncard : ℤ) - (n : ℤ))) =
      6 * D - 5 * (n : ℤ) * S + (n : ℤ) ^ 3 := by
    have hterm : ∀ v : V,
        ((3 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
          ((2 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) =
        6 * ((N v).card : ℤ) ^ 2 - 5 * (n : ℤ) * ((N v).card : ℤ) + (n : ℤ) ^ 2 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [n, S, D]
    ring
  linarith

lemma caseB_min_deg_lt_third {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hmomB : 0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) :
    ∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V := by
  by_contra hge
  push Not at hge
  have hle0 : (∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v _
    have h2 : 2 * (G.neighborSet v).ncard < Fintype.card V := by
      have := hB v v (G.loopless.irrefl v)
      rwa [Set.union_self] at this
    have h3 : Fintype.card V ≤ 3 * (G.neighborSet v).ncard := hge v
    have h2z : (2 * ((G.neighborSet v).ncard : ℤ) - (Fintype.card V : ℤ)) ≤ 0 := by omega
    have h3z : 0 ≤ (3 * ((G.neighborSet v).ncard : ℤ) - (Fintype.card V : ℤ)) := by omega
    exact mul_nonpos_of_nonneg_of_nonpos h3z h2z
  linarith

end Erdos128Middle


section BridgeHelpers
open Finset SimpleGraph

lemma no_cheaper_implies_no_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hSk : S.card = Fintype.card V / 2)
    (hES : Fintype.card V ^ 2 < 25 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (hNoCheaper : ∀ U : Finset V, U.card = S.card →
      ∑ x ∈ S, (S.filter (G.Adj x)).card ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card) :
    ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
  intro V' hV'
  set Vfin := V'.toFinset
  have hVfin_card : Vfin.card = V'.ncard := (Set.ncard_eq_toFinset_card' V').symm
  have hle : S.card ≤ Vfin.card := by omega
  obtain ⟨U, hUV, hUS⟩ := Finset.exists_subset_card_eq hle
  have hEU_le : ∑ x ∈ U, (U.filter (G.Adj x)).card ≤
      ∑ x ∈ Vfin, (Vfin.filter (G.Adj x)).card :=
    (Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hUV)).trans
      (Finset.sum_le_sum_of_subset hUV)
  have h2ind : 2 * (G.induce V').edgeSet.ncard = ∑ x ∈ Vfin, (Vfin.filter (G.Adj x)).card := by
    have hcoe : (Vfin : Set V) = V' := Set.coe_toFinset V'
    rw [← hcoe]
    exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G Vfin
  have hSU := hNoCheaper U hUS
  omega

lemma cross_sum_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm]

lemma two_mul_edges_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * G.edgeSet.ncard =
      (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ (Finset.univ \ S), ((Finset.univ \ S).filter (G.Adj y)).card) +
      2 * ∑ y ∈ (Finset.univ \ S), (S.filter (G.Adj y)).card := by
  let T := Finset.univ \ S
  have hdisj : Disjoint S T := Finset.disjoint_sdiff
  have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hedge : 2 * G.edgeSet.ncard =
      ∑ v ∈ (Finset.univ : Finset V), ((Finset.univ : Finset V).filter (G.Adj v)).card := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1; ext w; simp
  have hsum_univ :
      ∑ v ∈ (Finset.univ : Finset V), ((Finset.univ : Finset V).filter (G.Adj v)).card =
      ∑ v ∈ S ∪ T, ((S ∪ T).filter (G.Adj v)).card := by
    rw [hunion]
  rw [hedge, hsum_univ, Finset.sum_union hdisj]
  have hsplit : ∀ (A : Finset V),
      ∑ v ∈ A, ((S ∪ T).filter (G.Adj v)).card =
      (∑ v ∈ A, (S.filter (G.Adj v)).card) + (∑ v ∈ A, (T.filter (G.Adj v)).card) := by
    intro A
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [hsplit S, hsplit T, cross_sum_symm G S T]
  dsimp only [T]
  ring

lemma compl_E_ge_of_min {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hSk : S.card = Fintype.card V / 2)
    (hNoCheaper : ∀ U : Finset V, U.card = S.card →
      ∑ x ∈ S, (S.filter (G.Adj x)).card ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card) :
    ∑ x ∈ S, (S.filter (G.Adj x)).card ≤
      ∑ y ∈ (Finset.univ \ S), ((Finset.univ \ S).filter (G.Adj y)).card := by
  let T := Finset.univ \ S
  have hTcard : T.card = Fintype.card V - S.card := by
    dsimp [T]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  by_cases heven : T.card = S.card
  · exact hNoCheaper T heven
  · have hT1 : T.card = S.card + 1 := by omega
    have hper : ∀ y ∈ T, ∑ x ∈ S, (S.filter (G.Adj x)).card + 2 * (T.filter (G.Adj y)).card ≤
        ∑ z ∈ T, (T.filter (G.Adj z)).card := by
      intro y hy
      have hc : (T.erase y).card = S.card := by rw [Finset.card_erase_of_mem hy, hT1]; omega
      have hmin := hNoCheaper (T.erase y) hc
      have her := OMA.R_Erdos128_erdos_128_R1.deg_sum_erase G T hy
      omega
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      ← Finset.mul_sum] at hsum
    have hpos : 0 < T.card := by omega
    have hmul_le : T.card * (∑ x ∈ S, (S.filter (G.Adj x)).card) ≤
        T.card * (∑ z ∈ T, (T.filter (G.Adj z)).card) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hpos

lemma strict_E_S_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hSne : S.Nonempty) (hSk : S.card = Fintype.card V / 2)
    (hNoCheaper : ∀ U : Finset V, U.card = S.card →
      ∑ x ∈ S, (S.filter (G.Adj x)).card ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card)
    (hstrict : ∀ x ∈ S, ∀ y ∉ S,
      (S.filter (G.Adj x)).card < ((S.erase x).filter (G.Adj y)).card) :
    Fintype.card V * (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      S.card * (Fintype.card V - S.card) ≤ S.card * G.edgeSet.ncard := by
  let d : Finset V → V → ℕ := fun A x => (A.filter (G.Adj x)).card
  let E : Finset V → ℕ := fun A => ∑ x ∈ A, d A x
  let T := Finset.univ \ S
  have hTcard : T.card = Fintype.card V - S.card := by
    dsimp [T]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨xstar, hxstar, hmax⟩ := Finset.exists_max_image S (d S) hSne
  have hES_le : E S ≤ S.card * d S xstar := by
    calc E S = ∑ x ∈ S, d S x := rfl
      _ ≤ ∑ _x ∈ S, d S xstar := Finset.sum_le_sum fun x hx => hmax x hx
      _ = S.card * d S xstar := by rw [Finset.sum_const, smul_eq_mul]
  have hcross_le : T.card * (d S xstar + 1) ≤ ∑ y ∈ T, d S y := by
    calc T.card * (d S xstar + 1) = ∑ _y ∈ T, (d S xstar + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ T, d S y := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have h1 : d S xstar + 1 ≤ d (S.erase xstar) y := hstrict xstar hxstar y hyS
        have h2 : d (S.erase xstar) y ≤ d S y :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        omega
  have hET := compl_E_ge_of_min G S hSk hNoCheaper
  have hpart := two_mul_edges_partition G S
  have hpart' : 2 * G.edgeSet.ncard = E S + E T + 2 * ∑ y ∈ T, d S y := hpart
  have hET' : E S ≤ E T := hET
  have he_ge : E S + T.card * (d S xstar + 1) ≤ G.edgeSet.ncard := by omega
  have hmul : S.card * (E S + T.card * (d S xstar + 1)) ≤ S.card * G.edgeSet.ncard :=
    Nat.mul_le_mul_left S.card he_ge
  have hS_le_n : S.card ≤ Fintype.card V := by omega
  calc Fintype.card V * E S + S.card * (Fintype.card V - S.card)
      = (S.card + T.card) * E S + S.card * T.card := by rw [hTcard, add_tsub_cancel_of_le hS_le_n]
    _ = S.card * E S + T.card * E S + S.card * T.card := by ring
    _ ≤ S.card * E S + T.card * (S.card * d S xstar) + S.card * T.card := by nlinarith
    _ = S.card * (E S + T.card * (d S xstar + 1)) := by ring
    _ ≤ S.card * G.edgeSet.ncard := hmul

lemma tie_E_S_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hSne : S.Nonempty) (hSk : S.card = Fintype.card V / 2)
    (hNoCheaper : ∀ U : Finset V, U.card = S.card →
      ∑ x ∈ S, (S.filter (G.Adj x)).card ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card)
    (hle : ∀ x ∈ S, ∀ y ∉ S,
      (S.filter (G.Adj x)).card ≤ ((S.erase x).filter (G.Adj y)).card) :
    Fintype.card V * (∑ x ∈ S, (S.filter (G.Adj x)).card) ≤ S.card * G.edgeSet.ncard := by
  let d : Finset V → V → ℕ := fun A x => (A.filter (G.Adj x)).card
  let E : Finset V → ℕ := fun A => ∑ x ∈ A, d A x
  let T := Finset.univ \ S
  have hTcard : T.card = Fintype.card V - S.card := by
    dsimp [T]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨xstar, hxstar, hmax⟩ := Finset.exists_max_image S (d S) hSne
  have hES_le : E S ≤ S.card * d S xstar := by
    calc E S = ∑ x ∈ S, d S x := rfl
      _ ≤ ∑ _x ∈ S, d S xstar := Finset.sum_le_sum fun x hx => hmax x hx
      _ = S.card * d S xstar := by rw [Finset.sum_const, smul_eq_mul]
  have hcross_le : T.card * d S xstar ≤ ∑ y ∈ T, d S y := by
    calc T.card * d S xstar = ∑ _y ∈ T, d S xstar := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ T, d S y := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have h1 : d S xstar ≤ d (S.erase xstar) y := hle xstar hxstar y hyS
        have h2 : d (S.erase xstar) y ≤ d S y :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        omega
  have hET := compl_E_ge_of_min G S hSk hNoCheaper
  have hpart := two_mul_edges_partition G S
  have hpart' : 2 * G.edgeSet.ncard = E S + E T + 2 * ∑ y ∈ T, d S y := hpart
  have hET' : E S ≤ E T := hET
  have he_ge : E S + T.card * d S xstar ≤ G.edgeSet.ncard := by omega
  have hmul : S.card * (E S + T.card * d S xstar) ≤ S.card * G.edgeSet.ncard :=
    Nat.mul_le_mul_left S.card he_ge
  have hS_le_n : S.card ≤ Fintype.card V := by omega
  calc Fintype.card V * E S
      = (S.card + T.card) * E S := by rw [hTcard, add_tsub_cancel_of_le hS_le_n]
    _ = S.card * E S + T.card * E S := by ring
    _ ≤ S.card * E S + T.card * (S.card * d S xstar) := by nlinarith
    _ = S.card * (E S + T.card * d S xstar) := by ring
    _ ≤ S.card * G.edgeSet.ncard := hmul

end BridgeHelpers


theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 V _ G hcf hcap hlow hhigh S hSk d E hES hfew hstable htie
  by_contra hNoCheaper
  push Not at hNoCheaper
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 :=
    no_cheaper_implies_no_sparse_half G S hSk hES hNoCheaper
  have hn12 : 12 ≤ Fintype.card V :=
    Erdos128R2Excerpt.twelve_le_card G hcf hH
  have hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard :=
    Erdos128DegreeMoment.counterexample_degree_moment G hcf hH
  have h934 : 934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard :=
    Erdos128Middle.density_floor_of_moment G hmom
  have hbigI : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V := by
    intro I hIind
    by_contra hge
    push Not at hge
    set Ifin := I.toFinset
    have hIfin_ind : ∀ u ∈ Ifin, ∀ w ∈ Ifin, ¬ G.Adj u w := by
      intro u hu w hw huv
      exact hIind (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hw) (G.ne_of_adj huv) huv
    have hIfin_card : 5 * Fintype.card V ≤ 12 * Ifin.card := by
      rwa [Set.ncard_eq_toFinset_card' I] at hge
    obtain ⟨V', hV'1, hV'2⟩ := Erdos128Middle.indep_ge_five_twelfths G hcf hhigh Ifin hIfin_ind hIfin_card
    exact (hH V' hV'1).not_ge hV'2
  have hC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u := by
    rintro ⟨φ, hφ⟩
    obtain ⟨V', hV'1, hV'2⟩ := Erdos128Middle.hom_C5_sparse_half G φ hφ
    exact (hH V' hV'1).not_ge hV'2
  have hAnd3 : ¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5 := by
    rintro ⟨φ, hφ⟩
    obtain ⟨V', hV'1, hV'2⟩ := Erdos128Middle.and3_hom_sparse_half G φ hφ
    exact (hH V' hV'1).not_ge hV'2
  have h14 : ∃ v : V, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V := by
    by_contra hge
    push Not at hge
    exact h1 V G hcf hn12 hge hH
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hES_bound : Fintype.card V * (∑ x ∈ S, (S.filter (G.Adj x)).card) ≤
      S.card * G.edgeSet.ncard :=
    tie_E_S_bound G S hSne hSk hNoCheaper (fun x hx y hy => (hstable x hx y hy).1)
  by_cases hCaseA : ∃ u w : V, ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard
  · obtain ⟨u, w, hnuw, hcov⟩ := hCaseA
    have huw : u ≠ w := by
      intro heq; subst heq
      rw [Set.union_self] at hcov
      have := Erdos128Middle.deg_lt_five_twelfths_of_alpha G hcf hbigI u
      omega
    have hcut1 : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
        (Fintype.card V / 2 - (G.neighborSet u).ncard) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV'1, hV'2⟩ := Erdos128Middle.caseA_cut_sparse_half G hcf hn12 hbigI u w hcov hle
      exact (hH V' hV'1).not_ge hV'2
    have hcut2 : Fintype.card V ^ 2 < 50 * (G.neighborSet w \ G.neighborSet u).ncard *
        (Fintype.card V / 2 - (G.neighborSet w).ncard) := by
      by_contra hle; push Not at hle
      have hcov' : Fintype.card V ≤ 2 * (G.neighborSet w ∪ G.neighborSet u).ncard := by
        rwa [Set.union_comm]
      obtain ⟨V', hV'1, hV'2⟩ := Erdos128Middle.caseA_cut_sparse_half G hcf hn12 hbigI w u hcov' hle
      exact (hH V' hV'1).not_ge hV'2
    have hinter : 50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V :=
      Erdos128Middle.caseA_common_nbhd_bound G hcf hn12 hbigI u w hcut1
    obtain ⟨U, hU1, hU2⟩ := h2 V G hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 h14
      ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter⟩ S hSk hES hES_bound hfew hstable htie
    exact (hNoCheaper U hU1).not_gt hU2
  · push Not at hCaseA
    have hmomB : 0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
        ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) :=
      Erdos128Middle.caseB_degree_moment G hcf (by omega) hCaseA
    have hdeg3 : ∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V :=
      Erdos128Middle.caseB_min_deg_lt_third G hCaseA hmomB
    obtain ⟨U, hU1, hU2⟩ := h3 V G hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 hCaseA hmomB hdeg3
      S hSk hES hES_bound hfew hstable htie
    exact (hNoCheaper U hU1).not_gt hU2

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1
