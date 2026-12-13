import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1

-- Step Erdos723.erdos_723.variants.eq_12.R3.H1.R1.H2: hypothesis H2 of reduction Erdos723.erdos_723.variants.eq_12.R3.H1.R1
-- Credit: @JosephCarmichael

open scoped BigOperators

private lemma card_mul_pred_eq_sum_pairs {α : Type*} [DecidableEq α] [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card * ((Finset.univ.filter P).card - 1) =
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, if P i ∧ P j then 1 else 0 := by
  let S := Finset.univ.filter P
  have h1 : S.card * (S.card - 1) = ∑ i ∈ S, (S.erase i).card := by
    rw [Finset.sum_congr rfl (fun i hi => Finset.card_erase_of_mem hi)]
    simp [Finset.sum_const, smul_eq_mul]
  have h2 : ∑ i ∈ S, (S.erase i).card =
      ∑ i : α, if P i then ∑ j ∈ Finset.univ.erase i, (if P j then 1 else 0) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · have heq : S.erase i = (Finset.univ.erase i).filter P := by
        ext j
        simp [S, and_comm]
      rw [heq, Finset.card_filter]
    · rfl
  have h3 : (∑ i : α, if P i then ∑ j ∈ Finset.univ.erase i, (if P j then 1 else 0) else 0) =
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, if P i ∧ P j then 1 else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : P i
    · simp [hi]
    · simp [hi]
  exact h1.trans (h2.trans h3)

private lemma sum_double_count_cells (B : Fin 103 → Finset (Fin 11 × Fin 11)) :
    (∑ x : Fin 11 × Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card *
        ((Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card - 1)) =
      ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, (B i ∩ B j).card := by
  calc
    (∑ x : Fin 11 × Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card *
        ((Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card - 1))
      = ∑ x : Fin 11 × Fin 11, ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
          if x ∈ B i ∧ x ∈ B j then 1 else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            exact card_mul_pred_eq_sum_pairs (fun i : Fin 103 => x ∈ B i)
    _ = ∑ i : Fin 103, ∑ x : Fin 11 × Fin 11, ∑ j ∈ Finset.univ.erase i,
          if x ∈ B i ∧ x ∈ B j then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, ∑ x : Fin 11 × Fin 11,
          if x ∈ B i ∧ x ∈ B j then 1 else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, (B i ∩ B j).card := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [← Finset.card_filter]
            congr 1
            ext x
            simp [Finset.mem_inter]

private lemma sum_double_count_missing_dir (missing : Fin 103 → Fin 3 → Fin 11) (d : Fin 3) :
    (∑ v : Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card *
        ((Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card - 1)) =
      ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
        if missing i d = missing j d then 1 else 0 := by
  calc
    (∑ v : Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card *
        ((Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card - 1))
      = ∑ v : Fin 11, ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
          if missing i d = v ∧ missing j d = v then 1 else 0 := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            exact card_mul_pred_eq_sum_pairs (fun i : Fin 103 => missing i d = v)
    _ = ∑ i : Fin 103, ∑ v : Fin 11, ∑ j ∈ Finset.univ.erase i,
          if missing i d = v ∧ missing j d = v then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, ∑ v : Fin 11,
          if missing i d = v ∧ missing j d = v then 1 else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
          if missing i d = missing j d then 1 else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.sum_eq_single (missing i d)]
            · simp [eq_comm]
            · intro v _ hv
              simp [Ne.symm hv]
            · intro h
              exact absurd (Finset.mem_univ _) h

private lemma sum_double_count_missing (missing : Fin 103 → Fin 3 → Fin 11) :
    (∑ d : Fin 3, ∑ v : Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card *
        ((Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card - 1)) =
      ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
        (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)).card := by
  calc
    (∑ d : Fin 3, ∑ v : Fin 11,
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card *
        ((Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card - 1))
      = ∑ d : Fin 3, ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
          if missing i d = missing j d then 1 else 0 := by
            refine Finset.sum_congr rfl (fun d _ => sum_double_count_missing_dir missing d)
    _ = ∑ i : Fin 103, ∑ d : Fin 3, ∑ j ∈ Finset.univ.erase i,
          if missing i d = missing j d then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, ∑ d : Fin 3,
          if missing i d = missing j d then 1 else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
          (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)).card := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [← Finset.card_filter]

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1.H2 := by
  intro B missing
  dsimp only
  rw [sum_double_count_cells B, sum_double_count_missing missing]
  simp_rw [← Finset.sum_add_distrib]
