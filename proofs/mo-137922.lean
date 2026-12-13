import OMAStatements.S_mo_137922

open OMA.S_mo_137922

private theorem tour_card {n : ℕ} (hn : 4 ≤ n) (t : Tour n) : t.val.card = n := by
  have : NeZero n := ⟨by omega⟩
  have noTwo (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
    intro h
    rw [finRotate_apply, finRotate_apply, add_assoc] at h
    have htwo : (1 : Fin n) + 1 = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have hv : ((1 : Fin n) + 1).val = 0 :=
      (congrArg Fin.val htwo).trans (Fin.val_zero n)
    have hOne : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    have hTwo : ((1 : Fin n) + 1).val = 2 :=
      (Fin.val_add_eq_of_add_lt (by rw [hOne]; omega)).trans (by rw [hOne])
    exact two_ne_zero (hTwo.symm.trans hv)
  obtain ⟨p, hp⟩ := t.property
  rw [← hp]
  unfold cycleEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    rcases (Sym2.mk_eq_mk_iff (p := (p i, p (finRotate n i)))
      (q := (p j, p (finRotate n j)))).mp h with h | h
    · exact p.injective (congrArg Prod.fst h)
    · have h₁ : i = finRotate n j := p.injective (congrArg Prod.fst h)
      have h₂ : finRotate n i = j := p.injective (congrArg Prod.snd h)
      exact (noTwo j (h₁ ▸ h₂)).elim

private theorem count_earlier (m : ℕ) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card = m * Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  let swap := Equiv.swap (0 : Fin (m + 1)) (Fin.last m)
  let move : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun p => swap.trans p
      invFun := fun p => swap.symm.trans p
      left_inv := by intro p; ext i; simp
      right_inv := by intro p; ext i; simp }
  let E := Equiv.Perm.decomposeFin.symm.trans move
  have hEval (p : Fin (m + 1) × Equiv.Perm (Fin m)) : E p (Fin.last m) = p.1 := by
    change Equiv.Perm.decomposeFin.symm p (swap (Fin.last m)) = p.1
    rw [show swap (Fin.last m) = 0 by simp [swap]]
    rcases p with ⟨i, p⟩
    exact Equiv.Perm.decomposeFin_symm_apply_zero i p
  have hU : Finset.univ.image E = Finset.univ := Finset.image_univ_of_surjective E.surjective
  rw [← hU, Finset.filter_image, Finset.card_image_of_injective _ E.injective]
  simp only [hEval]
  rw [← Finset.univ_product_univ,
    Finset.filter_product_left (fun i : Fin (m + 1) => i < Fin.last m), Finset.card_product]
  have hi : (Finset.univ.filter (fun i : Fin (m + 1) => i < Fin.last m)) = Finset.Iio (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [hi, Fin.card_Iio, Fin.val_last, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  classical
  intro n m hn hm e
  let best := e (Fin.last m)
  let w : Sym2 (Fin n) → ℕ := fun a => if a ∈ best.val then 1 else 2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ best.val <;> simp [w, ha]
  · intro i hi
    let other := e i
    have hnBest : best.val.card = n := tour_card hn best
    have hnOther : other.val.card = n := tour_card hn other
    have hBest : cost w best = n := by
      unfold cost
      rw [Finset.sum_congr rfl (fun a ha => show w a = 1 by simp [w, ha])]
      simpa using hnBest
    obtain ⟨a, ha, hnot⟩ : ∃ a ∈ other.val, a ∉ best.val := by
      by_contra! hc
      have hcard : best.val.card ≤ other.val.card := by rw [hnBest, hnOther]
      have heq : other.val = best.val := Finset.eq_of_subset_of_card_le hc hcard
      exact hi (e.injective (Subtype.ext heq))
    change cost w best < cost w other
    rw [hBest]
    unfold cost
    have hsum : (∑ b ∈ other.val, (1 : ℕ)) < ∑ b ∈ other.val, w b := by
      apply Finset.sum_lt_sum
      · intro b _
        by_cases hb : b ∈ best.val <;> simp [w, hb]
      · exact ⟨a, ha, by simp [w, hnot]⟩
    simpa [hnOther] using hsum
  · dsimp only
    rw [count_earlier]
    have ht : Fintype.card (Equiv.Perm (Fin (m + 1))) =
        (m + 1) * Fintype.card (Equiv.Perm (Fin m)) := by
      rw [Fintype.card_congr Equiv.Perm.decomposeFin, Fintype.card_prod, Fintype.card_fin]
    rw [ht]
    exact ⟨Nat.mul_pos (by omega) Fintype.card_pos, by ac_rfl⟩
