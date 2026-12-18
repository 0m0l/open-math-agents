import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1
import Mathlib

open Finset

/- For each feature, count the ordered pairs of distinct indices that carry it.
   The feature can be either a cell or one missing coordinate value. -/
private theorem orderedHits {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : A → I → Prop) [∀ x, DecidablePred (p x)] :
    (∑ x, (univ.filter (p x)).card * ((univ.filter (p x)).card - 1)) =
      ∑ i, ∑ j ∈ univ.erase i, (univ.filter (fun x => p x i ∧ p x j)).card := by
  simp only [card_filter (fun x => p x _ ∧ p x _)]
  conv_rhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← smul_eq_mul, ← sum_const]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p x i
  · have h : i ∈ univ.filter (p x) := mem_filter.mpr ⟨mem_univ i, hi⟩
    simp only [hi, if_true, true_and]
    rw [← card_filter, filter_erase, card_erase_of_mem h]
  · simp [hi]

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1.H2 := by
  intro B missing
  dsimp only
  rw [orderedHits (fun x i => x ∈ B i)]
  have h (d : Fin 3) := orderedHits (fun v i => missing i d = v)
  simp_rw [h]
  conv_lhs =>
    rhs
    rw [sum_comm]
    enter [2, i]
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have cells : univ.filter (fun x => x ∈ B i ∧ x ∈ B j) = B i ∩ B j := by
    ext
    simp
  rw [cells, card_filter (fun d => missing i d = missing j d)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hval : missing i d = missing j d
  · have single : univ.filter (fun v => missing i d = v ∧ missing j d = v) = {missing j d} := by
      ext v
      simp [hval, eq_comm]
    rw [single, card_singleton, if_pos hval]
  · have empty : univ.filter (fun v => missing i d = v ∧ missing j d = v) = ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun e => hval (e.1.trans e.2.symm)
    rw [empty, card_empty, if_neg hval]
