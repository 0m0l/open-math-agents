import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Normalize a sparse host quarter and bound the missing edges across the cut. -/

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H1

open SimpleGraph
open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1

private theorem degreeSplit {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) (v : Fin n) :
    (P.filter (H.Adj v)).card + (Pᶜ.filter (H.Adj v)).card = H.degree v := by
  have hdis : Disjoint (P.filter (H.Adj v)) (Pᶜ.filter (H.Adj v)) := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hxc).1) (Finset.mem_filter.mp hx).1
  have hEq : P.filter (H.Adj v) ∪ Pᶜ.filter (H.Adj v) = H.neighborFinset v := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdis, hEq, H.card_neighborFinset_eq_degree]

private theorem crossBound {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) (hP : P.card = (n + 3) / 4)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) :
    (Rel.interedges (fun x y => ¬ H.Adj x y) P Pᶜ).card ≤ (H.interedges P P).card := by
  change (Rel.interedges (fun x y => ¬ H.Adj x y) P Pᶜ).card ≤ (Rel.interedges H.Adj P P).card
  rw [card_interedges_eq_sum, card_interedges_eq_sum]
  apply Finset.sum_le_sum
  intro v _
  have hd := degreeSplit H P v
  have hc := Finset.card_filter_add_card_filter_not (s := Pᶜ) (H.Adj v)
  have hPc := Finset.card_add_card_compl P
  rw [Fintype.card_fin] at hPc
  have h := hH v
  omega

private theorem remainderBound {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) (hP : P.card = (n + 3) / 4)
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) (v : Fin n) :
    2 * (n - P.card) ≤ 3 * (H.neighborFinset v \ P).card + 1 := by
  have hd := degreeSplit H P v
  have hp := Finset.card_filter_le P (H.Adj v)
  have he : Pᶜ.filter (H.Adj v) = H.neighborFinset v \ P := by
    ext x
    simp [and_comm]
  rw [he] at hd
  have h := hH v
  omega

private theorem extraEdges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) :
    (H.interedges T T).card ≤ (H.interedges S S).card + 2 * (T \ S).card * n := by
  let X := T \ S
  have hs : H.interedges T T ⊆
      (H.interedges S S ∪ (X ×ˢ T)) ∪ (T ×ˢ X) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, ha⟩ := H.mk_mem_interedges_iff.mp hp
    by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (H.mk_mem_interedges_iff.mpr ⟨hxS, hyS, ha⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hy, hyS⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxS⟩, hy⟩))
  have ht : T.card ≤ n := by simpa using Finset.card_le_univ T
  calc
    (H.interedges T T).card ≤ ((H.interedges S S ∪ (X ×ˢ T)) ∪ (T ×ˢ X)).card :=
      Finset.card_le_card hs
    _ ≤ (H.interedges S S ∪ (X ×ˢ T)).card + (T ×ˢ X).card := Finset.card_union_le _ _
    _ ≤ ((H.interedges S S).card + (X ×ˢ T).card) + (T ×ˢ X).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (H.interedges S S).card + 2 * X.card * T.card := by
      simp only [Finset.card_product]
      ring
    _ ≤ (H.interedges S S).card + 2 * X.card * n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _

private theorem resize {n : ℕ} (η : ℝ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hη : 0 < η) (hscale : 8 ≤ η * (n : ℝ))
    {S : Finset (Fin n)} (hS : (1 / 4 - η / 8) * (n : ℝ) ≤ (S.card : ℝ) ∧
      ((H.interedges S S).card : ℝ) ≤ (η / 8) * (n : ℝ) ^ 2) :
    ∃ T : Finset (Fin n), T.card = (n + 3) / 4 ∧
      ((H.interedges T T).card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  let q := (n + 3) / 4
  have hqn : q ≤ n := by dsimp [q]; omega
  have hsize : ∃ T : Finset (Fin n), T.card = q ∧
      ((T \ S).card : ℝ) ≤ (η / 4) * (n : ℝ) := by
    by_cases h : q ≤ S.card
    · obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
      refine ⟨T, hT, ?_⟩
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hTS, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hcompl : q - S.card ≤ Sᶜ.card := by
        have hsum := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at hsum
        omega
      obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq hcompl
      have hd : Disjoint S A := by
        rw [Finset.disjoint_left]
        exact fun x hx hxa => (Finset.mem_compl.mp (hAS hxa)) hx
      refine ⟨S ∪ A, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, hA]
        omega
      have hsub : (S ∪ A) \ S ⊆ A := by
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp hx₁).resolve_left hx₂
      have hcards : (((S ∪ A) \ S).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      refine hcards.trans ?_
      rw [hA, Nat.cast_sub (by omega : S.card ≤ q)]
      have hround : 4 * q ≤ n + 3 := by dsimp [q]; omega
      have hroundR : 4 * (q : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast hround
      linarith [hS.1]
  obtain ⟨T, hT, hdiff⟩ := hsize
  have hE : ((H.interedges T T).card : ℝ) ≤
      ((H.interedges S S).card : ℝ) + 2 * ((T \ S).card : ℝ) * (n : ℝ) := by
    exact_mod_cast extraEdges H S T
  have hmul := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  refine ⟨T, hT, ?_⟩
  nlinarith [hS.2, mul_nonneg hη.le (sq_nonneg (n : ℝ))]

theorem normalize : H1 := by
  intro η n H _ hη hscale hH hS
  obtain ⟨S, hS⟩ := hS
  obtain ⟨T, hT, hTE⟩ := resize η H hη hscale hS
  let pool := (Finset.univ : Finset (Finset (Fin n))).filter (fun P => P.card = (n + 3) / 4)
  have hTpool : T ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image pool
    (fun Q => (H.interedges Q Q).card) ⟨T, hTpool⟩
  have hcard : P.card = (n + 3) / 4 := (Finset.mem_filter.mp hP).2
  have hpT : ((H.interedges P P).card : ℝ) ≤ ((H.interedges T T).card : ℝ) := by
    exact_mod_cast hmin T hTpool
  refine ⟨P, hcard, hpT.trans hTE, ?_, crossBound H P hcard hH, ?_⟩
  · intro Q hQ
    exact hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.trans hcard⟩)
  · exact fun v _ => remainderBound H P hcard hH v

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1.H1 := OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H1.normalize
