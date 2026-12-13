import OMAReductions.R_mo_418507_R1

-- Step mo-418507.R1.H1: hypothesis H1 of reduction mo-418507.R1

open OMA.S_mo_418507

lemma OMA.M418.B_lower (k i n : ℕ) (P : Finset (Fin k)) (hP : Even P.card) (hn : Even n)
    (hsum : P.card + n = i) :
    (Finset.univ.powersetCard n : Finset (Finset (Fin k))).card ≤ (B k 2 i).card := by
  have hdisj : ∀ Q : Finset (Fin k), Disjoint (P ×ˢ ({0} : Finset (Fin 2))) (Q ×ˢ {1}) := by
    intro Q
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)
  apply Finset.card_le_card_of_injOn (fun Q => P ×ˢ ({0} : Finset (Fin 2)) ∪ Q ×ˢ {1})
  · intro Q hQ
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hQ
    simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint (hdisj Q), Finset.card_product, Finset.card_product]
      simp [hQ.2, hsum]
    · intro c
      fin_cases c
      · have : (P ×ˢ ({0} : Finset (Fin 2)) ∪ Q ×ˢ {1}).filter (fun p => p.2 = 0) =
            P ×ˢ ({0} : Finset (Fin 2)) := by
          ext ⟨a, b⟩
          fin_cases b <;> simp
        simp only [Fin.zero_eta, Fin.isValue] at this ⊢
        rw [this, Finset.card_product]
        simpa using hP
      · have : (P ×ˢ ({0} : Finset (Fin 2)) ∪ Q ×ˢ {1}).filter (fun p => p.2 = 1) =
            Q ×ˢ ({1} : Finset (Fin 2)) := by
          ext ⟨a, b⟩
          fin_cases b <;> simp
        simp only [Fin.mk_one, Fin.isValue] at this ⊢
        rw [this, Finset.card_product]
        simpa [hQ.2] using hn
  · intro Q1 _ Q2 _ h
    ext x
    have := congrArg (fun S => (x, (1 : Fin 2)) ∈ S) h
    simpa using this

lemma OMA.M418.row_full {k i : ℕ} {S : Finset (Fin k × Fin 2)} (hS : S ∈ A k 2 i)
    (r : Fin k) (c : Fin 2) (h : (r, c) ∈ S) (c' : Fin 2) : (r, c') ∈ S := by
  simp only [A, Finset.mem_filter] at hS
  have hev := hS.2 r
  have hsub : S.filter (fun p => p.1 = r) ⊆ {(r, 0), (r, 1)} := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨a, b⟩ := p
    simp only at hp
    rw [hp.2]
    fin_cases b <;> simp
  have hle := Finset.card_le_card hsub
  have hpos : 0 < (S.filter (fun p => p.1 = r)).card :=
    Finset.card_pos.mpr ⟨(r, c), by simp [h]⟩
  have h2 : ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)).card = 2 := by
    rw [Finset.card_pair]; simp
  have heq : S.filter (fun p => p.1 = r) = {(r, 0), (r, 1)} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [h2]
    obtain ⟨m, hm⟩ := hev
    omega
  have : (r, c') ∈ S.filter (fun p => p.1 = r) := by
    rw [heq]; fin_cases c' <;> simp
  exact (Finset.mem_filter.mp this).1

lemma OMA.M418.A_upper (k j : ℕ) :
    (A k 2 (j + j)).card ≤ (Finset.univ.powersetCard j : Finset (Finset (Fin k))).card := by
  have hsub : A k 2 (j + j) ⊆ (Finset.univ.powersetCard j : Finset (Finset (Fin k))).image
      (fun R => R ×ˢ (Finset.univ : Finset (Fin 2))) := by
    intro S hS
    have hrow := OMA.M418.row_full hS
    have hSeq : S = (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
      constructor
      · intro h; exact ⟨(a, b), h, rfl⟩
      · rintro ⟨⟨a', b'⟩, h, rfl⟩
        exact hrow a' b' h b
    rw [Finset.mem_image]
    refine ⟨S.image Prod.fst, ?_, hSeq.symm⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hc : S.card = j + j := by
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact hS.1.2
    have := congrArg Finset.card hSeq
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem OMA.solution : OMA.R_mo_418507_R1.H1 := by
  intro k i _ hi hik
  obtain ⟨j, rfl⟩ := hi
  refine (OMA.M418.A_upper k j).trans ?_
  rcases Nat.even_or_odd j with hj | hj
  · obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (n := j) (by simp; omega)
    exact OMA.M418.B_lower k (j + j) j P (by rw [hP]; exact hj) hj (by omega)
  · obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (n := j - 1) (by simp; omega)
    have hj1 : 1 ≤ j := by obtain ⟨m, hm⟩ := hj; omega
    refine le_trans ?_ (OMA.M418.B_lower k (j + j) (j + 1) P ?_ ?_ (by omega))
    · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rcases Nat.lt_or_ge (j + j + 1) k with hlt | hge
      · exact Nat.choose_le_succ_of_lt_half_left (by omega)
      · have hk : k = j + (j + 1) := by omega
        rw [hk, Nat.choose_symm_add]
    · rw [hP]; obtain ⟨m, hm⟩ := hj; exact ⟨m, by omega⟩
    · obtain ⟨m, hm⟩ := hj; exact ⟨m + 1, by omega⟩
