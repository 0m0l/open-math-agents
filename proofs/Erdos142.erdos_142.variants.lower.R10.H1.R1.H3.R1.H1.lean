import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1.H1 := by
  intro m p hm hp E hE
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := E.image (fun z => z.val + 1)
  have hc : S.card = E.card :=
    Finset.card_image_of_injective E (fun _ _ h => ZMod.val_injective p (Nat.add_right_cancel h))
  have hs : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt z⟩
  have recover (n : ℕ) (hn : n ∈ S) : (n : ZMod p) - 1 ∈ E := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    simpa [ZMod.natCast_zmod_val] using hz
  have free : (S : Set ℕ).IsAPOfLengthFree (2*m : ℕ) := by
    rintro U hU ⟨a,d,hcard,hset⟩
    by_cases hd : d = 0
    · rw [← hcard]
      apply (ENat.card_le_one_iff_subsingleton _).mpr
      have uniq (z : U) : z.val = a := by
        rcases z with ⟨z,hz⟩
        change z = a
        rw [hset] at hz
        obtain ⟨i,_,hi⟩ := hz
        simpa [hd] using hi.symm
      exact ⟨fun x y => Subtype.ext ((uniq x).trans (uniq y).symm)⟩
    have mem (i : ℕ) (hi : i < 2*m) : a + i*d ∈ S := by
      apply hU
      rw [hset]
      exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
    have ha := (Finset.mem_Icc.mp (hs (mem 0 (by omega)))).1
    have hb := (Finset.mem_Icc.mp (hs (mem 1 (by omega)))).2
    simp only [zero_mul, one_mul, add_zero] at ha hb
    have hdz : (d : ZMod p) ≠ 0 := by
      intro h
      have h' := ZMod.val_cast_of_lt (by omega : d < p)
      rw [h, ZMod.val_zero] at h'
      exact hd h'.symm
    exfalso
    refine hE ⟨(a : ZMod p) - 1, d, hdz, ?_⟩
    intro i hi
    have hr := recover _ (mem i hi)
    rw [Nat.cast_add, Nat.cast_mul, add_sub_right_comm] at hr
    exact hr
  rw [← hc]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hs,free,rfl⟩
  refine ⟨(Finset.Icc (1:ℕ) p).card, ?_⟩
  rintro n ⟨T,ht,_,rfl⟩
  exact Finset.card_le_card ht
