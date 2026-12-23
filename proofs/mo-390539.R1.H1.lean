import OMAReductions.R_mo_390539_R1

-- Credit: @minimumnz
open Finset OMA.S_mo_390539

theorem OMA.solution : OMA.R_mo_390539_R1.H1 := by
  intro k N f v hk hn hd hv inj r
  have hkn := Nat.le_of_dvd hn hd
  have count : M k N = (N-1).choose (k-1) := by
    unfold M
    apply Nat.div_eq_of_eq_mul_right hn
    have h := Nat.add_one_mul_choose_eq (N-1) (k-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact (mul_comm _ _).trans h.symm
  have hp : (0:ℤ) < M k N := by
    rw [count]; exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ N-1)
  let S := powersetCard (k-1) ((range N).erase v)
  have size : S.card = M k N := by
    rw [count]; dsimp [S]
    rw [card_powersetCard,card_erase_of_mem (mem_range.mpr hv),card_range]
  have sub (s : ↥S) := (mem_powersetCard.mp s.property).1
  have nv (s : ↥S) : v ∉ s.val := fun h => (mem_erase.mp (sub s h)).1 rfl
  have hc (s : ↥S) : (insert v s.val).card = k := by
    rw [card_insert_of_notMem (nv s),(mem_powersetCard.mp s.property).2]
    omega
  let a : ↥S → Fin k → ℕ := fun s => (insert v s.val).orderEmbOfFin (hc s)
  have mono (s : ↥S) : StrictMono (a s) := (orderEmbOfFin _ (hc s)).strictMono
  have ran (s : ↥S) : Set.range (a s) = ↑(insert v s.val) := range_orderEmbOfFin _ (hc s)
  have through (s : ↥S) : v ∈ Set.range (a s) := by rw [ran]; simp
  have bound (s : ↥S) (i : Fin k) : a s i < N := by
    have h : a s i ∈ Set.range (a s) := ⟨i,rfl⟩
    rw [ran] at h
    rcases mem_insert.mp h with e|e
    · exact e.trans_lt hv
    · exact mem_range.mp (mem_erase.mp (sub s e)).2
  let c := fun s : ↥S => f (a s) % (M k N:ℤ)
  have ci : Function.Injective c := by
    intro s t eq
    have e := inj _ _ (mono s) (mono t) (bound s) (bound t) (through s) (through t) eq
    have ei : insert v s.val = insert v t.val := by
      apply Finset.coe_injective
      rw [← ran,← ran,e]
    apply Subtype.ext
    have h := congrArg (fun u : Finset ℕ => u.erase v) ei
    simpa only [erase_insert (nv s),erase_insert (nv t)] using h
  have full : S.attach.image c = Ico (0:ℤ) (M k N) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨s,_,rfl⟩ := mem_image.mp hz
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
    · rw [card_image_of_injective _ ci,card_attach,Int.card_Ico,size]; simp
  have h : r % (M k N:ℤ) ∈ S.attach.image c := by
    rw [full]
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  obtain ⟨s,_,e⟩ := mem_image.mp h
  exact ⟨a s,mono s,bound s,through s,e⟩
