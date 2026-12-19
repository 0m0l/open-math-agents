import OMAStatements.S_mo_70610

open OMA.S_mo_70610

theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  classical
  intro n k hkn ι _ _ H
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hits (i : ι) : Finset (Fin n) := Finset.image (H i) Finset.univ
  let cnt (j : Fin n) := (Finset.univ.filter (fun i : ι => j ∈ hits i)).card
  have hc (i : ι) : (hits i).card ≤ k := by
    simpa [hits] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := H i))
  have hs : (∑ j : Fin n, cnt j) ≤ Fintype.card ι * k := calc
    (∑ j : Fin n, cnt j) = ∑ j : Fin n, ∑ i : ι, if j ∈ hits i then (1 : ℕ) else 0 := by
      simp only [cnt, Finset.card_filter]
    _ = ∑ i : ι, ∑ j : Fin n, if j ∈ hits i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : ι, (hits i).card := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.card_filter]
      congr 1
      ext j
      simp
    _ ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => hc i)
    _ = Fintype.card ι * k := by simp
  have hex : ∃ j : Fin n, cnt j * n ≤ Fintype.card ι * k := by
    by_contra! h
    have hh : (∑ _j : Fin n, Fintype.card ι * k) < ∑ j : Fin n, cnt j * n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
    have he : (∑ _j : Fin n, Fintype.card ι * k) = (Fintype.card ι * k) * n := by
      simp [mul_comm]
    rw [he, ← Finset.sum_mul] at hh
    exact (not_lt_of_ge (Nat.mul_le_mul_right n hs)) hh
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  intro C hC
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hip (i : ι) : ip (bucketVec (H i)) (coord j C) =
      if j ∈ hits i then C else -C := by
    simp [ip, coord, mul_ite, bucketVec, hits]
  have hm : -C ≤ meanIp H (coord j C) := by
    unfold meanIp
    apply (le_div_iff₀ hd).2
    calc
      -C * (Fintype.card ι : ℝ) = ∑ _i : ι, -C := by simp [mul_comm]
      _ ≤ ∑ i : ι, ip (bucketVec (H i)) (coord j C) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hip]
        split <;> linarith
  have hsub : (Finset.univ.filter (fun i : ι => aboveMean H (coord j C) i)) ⊆
      Finset.univ.filter (fun i : ι => j ∈ hits i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hh
    unfold aboveMean at hi
    rw [hip, if_neg hh] at hi
    linarith
  unfold fracAbove
  calc
    _ ≤ (cnt j : ℝ) / (Fintype.card ι : ℝ) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ (k : ℝ) / (n : ℝ) := by
      apply (div_le_div_iff₀ hd hnr).2
      exact_mod_cast (hj.trans_eq (Nat.mul_comm _ _))
