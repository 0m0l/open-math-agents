import OMAStatements.S_mo_137922

open OMA.S_mo_137922

private theorem tour_card {n : ℕ} (hn : 4 ≤ n) (t : Tour n) : t.val.card = n := by
  obtain ⟨p, hp⟩ := t.property
  rw [← hp, cycleEdges, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨hij, _⟩ | ⟨hij, hji⟩
  · exact p.injective hij
  -- Reversing an edge would make its starting index return after two rotations.
  · have htwice : finRotate n (finRotate n j) = j := by
      rw [← p.injective hij]
      exact p.injective hji
    let _ : NeZero n := ⟨by omega⟩
    simp only [finRotate_apply, add_assoc] at htwice
    have hzero : (1 : Fin n) + 1 = 0 :=
      add_left_cancel (htwice.trans (add_zero j).symm)
    have hval : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val hzero
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
    contradiction

private theorem earlier_card (m : ℕ) (hm : 1 ≤ m) :
    let earlier := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)
    0 < earlier.card ∧
      (m + 1) * earlier.card = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  -- Move the distinguished input to zero, where decomposeFin specifies its image.
  let decode : (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 (Fin.last m)))
  have hdecode (q : Fin (m + 1) × Equiv.Perm (Fin m)) :
      decode q (Fin.last m) = q.1 := by
    rcases q with ⟨j, σ⟩
    simp [decode, Equiv.Perm.mul_apply]
  have hmap :
      Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) < Fin.last m) =
        (Finset.Iio (Fin.last m) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).map
          decode.toEmbedding := by
    ext π
    obtain ⟨q, rfl⟩ := decode.surjective π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, Finset.mem_product, Finset.mem_Iio, and_true, hdecode]
  have htotal : Fintype.card (Equiv.Perm (Fin (m + 1))) =
      (m + 1) * Fintype.card (Equiv.Perm (Fin m)) := by
    rw [Fintype.card_congr decode.symm, Fintype.card_prod, Fintype.card_fin]
  dsimp only
  rw [hmap, Finset.card_map, Finset.card_product, Fin.card_Iio, Fin.val_last, Finset.card_univ,
    htotal]
  exact ⟨Nat.mul_pos (by omega) Fintype.card_pos, by ac_rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  classical
  let target := e (Fin.last m)
  let w (a : Sym2 (Fin n)) : ℕ := if a ∈ target.val then 1 else 2
  refine ⟨w, ?_, ?_, earlier_card m hm⟩
  · intro a
    by_cases ha : a ∈ target.val <;> simp [w, ha]
  · intro i hi
    have htarget : cost w target = n := by
      unfold cost
      calc
        ∑ a ∈ target.val, w a = ∑ _a ∈ target.val, (1 : ℕ) :=
          Finset.sum_congr rfl fun a ha => if_pos ha
        _ = n := by simp [tour_card hn target]
    change cost w target < cost w (e i)
    rw [htarget]
    have houtside : ∃ a ∈ (e i).val, a ∉ target.val := by
      by_contra! hsub
      have hcards : target.val.card ≤ (e i).val.card := by
        rw [tour_card hn, tour_card hn]
      have heq : (e i).val = target.val := Finset.eq_of_subset_of_card_le hsub hcards
      exact hi (e.injective (Subtype.ext heq))
    calc
      n = ∑ _a ∈ (e i).val, (1 : ℕ) := by simp [tour_card hn (e i)]
      _ < cost w (e i) := by
        apply Finset.sum_lt_sum
        · intro a _
          by_cases ha : a ∈ target.val <;> simp [w, ha]
        · obtain ⟨a, ha, hout⟩ := houtside
          exact ⟨a, ha, by simp [w, hout]⟩
