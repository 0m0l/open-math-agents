import OMAStatements.S_mo_144528

open Finset Polynomial OMA.S_mo_144528

private lemma expand_count {n : ℕ} (A : Finset (Edge n)) :
    (X : ℤ[X]) ^ count A =
    ∑ F ∈ (trees n).powerset, if F.biUnion id ⊆ A then (X-1)^F.card else 0 := by
  classical
  let T := (trees n).filter (· ⊆ A)
  have h : T.powerset = (trees n).powerset.filter (fun F => F.biUnion id ⊆ A) := by
    ext F
    simp [T, mem_powerset, mem_filter, id_eq, subset_iff]
    grind
  calc
    _ = ∏ _i ∈ T, (1 + ((X : ℤ[X])-1)) := by simp [T,count]
    _ = ∑ F ∈ T.powerset, (X-1)^F.card := by rw [prod_one_add]; simp
    _ = _ := by rw [h, sum_filter]

theorem OMA.solution : type_of% @OMA.S_mo_144528.main := by
  classical
  intro n k
  have H : (∑ A : Finset (Edge n), (X : ℤ[X]) ^ count A) = enumerator n := by
    simp_rw [expand_count]
    rw [sum_comm]
    unfold enumerator
    refine sum_congr rfl fun F _ => ?_
    let U := F.biUnion id
    have h : (univ.filter fun A : Finset (Edge n) => U ⊆ A) = Icc U univ := by
      ext; simp
    rw [← sum_filter, h, sum_const, card_Icc_finset (subset_univ U)]
    simp [U, nsmul_eq_mul]
  rw [← H, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← sum_filter, sum_const]
  simp [Finset.card_pos, Finset.Nonempty, eq_comm]
