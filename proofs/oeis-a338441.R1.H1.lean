import OMAReductions.R_oeis_a338441_R1

open OMA.S_oeis_a338441

private theorem windows (u : ℕ → ℕ) (h0 : u 0 = 1) (h1 : u 1 = 1)
    (sf : ∀ i, Squarefree (u i)) (cop : ∀ i j, i < j → (u i).Coprime (u j))
    (big : ∀ i, 1 < u (i+3)) :
    Valid (fun j => u j * u (j+1) * u (j+2)) := by
  let g := fun j => u j * u (j+1) * u (j+2)
  have last : ∀ j, u (j+2) ∣ g j := fun j => dvd_mul_left _ _
  have avoid : ∀ i j, i < j → ¬ u (j+2) ∣ g i := by
    intro i j lt dv
    have co : (g i).Coprime (u (j+2)) :=
      ((cop i _ (by omega)).mul_left (cop (i+1) _ (by omega))).mul_left
        (cop (i+2) _ (by omega))
    have eq := co.symm.eq_one_of_dvd dv
    cases j with
    | zero => omega
    | succ k => exact (big k).ne' eq
  refine ⟨?_,?_,?_⟩
  · intro i j e
    change g i = g j at e
    rcases lt_trichotomy i j with l|r|l
    · exact (avoid i j l (e.symm ▸ last j)).elim
    · exact r
    · exact (avoid j i l (e ▸ last i)).elim
  · intro i
    exact Nat.squarefree_mul_iff.mpr ⟨(cop _ _ (by omega)).mul_left (cop _ _ (by omega)),
      Nat.squarefree_mul_iff.mpr ⟨cop _ _ (by omega),sf _,sf _⟩,sf _⟩
  intro p hp s hd hs
  have fresh : p ∣ u (s+2) := by
    rcases hp.dvd_mul.mp hd with d|d
    · rcases hs with rfl|hs
      · rw [h0,h1,one_mul] at d
        exact (hp.not_dvd_one d).elim
      cases s with
      | zero => exact (hs hd).elim
      | succ k =>
        apply False.elim
        apply hs
        simpa [mul_assoc] using (dvd_mul_of_dvd_right d (u k))
    · exact d
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right fresh _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left fresh _) _,?_⟩
  have co : (u (s+2)).Coprime (g (s+3)) :=
    ((cop _ _ (by omega)).mul_right (cop _ _ (by omega))).mul_right (cop _ _ (by omega))
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left fresh co)

theorem OMA.solution : OMA.R_oeis_a338441_R1.H1 := by
  intro m B hm
  let u := fun i : ℕ => if i < 2 then 1 else if i = 2 then m else Nat.nth Nat.Prime (B+m+i)
  have small : ∀ i, i < 3 → u i = 1 ∨ u i = m := by
    intro i hi
    unfold u
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
    · omega
  have prime : ∀ i, 3 ≤ i → (u i).Prime ∧ B+m+i ≤ u i := by
    intro i hi
    simp only [u, if_neg (show ¬i < 2 by omega), if_neg (show i ≠ 2 by omega)]
    exact ⟨Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime _,
      (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).id_le _⟩
  have sf : ∀ i, Squarefree (u i) := by
    intro i
    by_cases h : i < 3
    · rcases small i h with e|e
      · rw [e]; exact squarefree_one
      · rw [e]; exact hm
    exact (prime i (by omega)).1.prime.squarefree
  have co : ∀ i j, i < j → (u i).Coprime (u j) := by
    intro i j h
    by_cases hi : i < 2
    · rw [show u i = 1 from if_pos hi]
      exact Nat.coprime_one_left _
    obtain ⟨pj,lj⟩ := prime j (by omega)
    apply (Nat.coprime_of_lt_prime (sf i).ne_zero _ pj).symm
    by_cases e : i = 2
    · subst i
      simpa [u] using (show m < u j by omega)
    simp only [u, if_neg hi, if_neg e, if_neg (show ¬j < 2 by omega),
      if_neg (show j ≠ 2 by omega)]
    exact Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime (by omega)
  have big : ∀ i, 1 < u (i+3) := fun i => (prime _ (by omega)).1.one_lt
  refine ⟨_,windows u rfl rfl sf co big,by simp [u],?_⟩
  intro j
  have pos := Nat.pos_of_ne_zero (sf (j+1)).ne_zero
  have pos' := Nat.pos_of_ne_zero (sf (j+2)).ne_zero
  have l := (prime (j+3) (by omega)).2
  exact lt_of_lt_of_le (show B < u (j+3) by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos'))
