import OMAReductions.R_mo_425290_R1

theorem OMA.solution : OMA.R_mo_425290_R1.H2 := by
  intro good hdens K hk
  obtain ⟨N, hN⟩ := hdens (2*(K+1))
  refine ⟨N, ?_⟩
  intro j hj
  let t := j/K
  let stop := j+t+1
  have hstop : N ≤ stop := hj.trans ((Nat.le_add_right j t).trans (Nat.le_succ _))
  have hfew := hN stop hstop
  by_contra! hall
  have hbad : Finset.Ico j stop ⊆ (Finset.range stop).filter (fun i => good i = false) := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
    have hi' : i ≤ j+t := by dsimp [stop] at hhi; omega
    have hwidth : K*i ≤ (K+1)*j := by
      calc
        K*i ≤ K*(j+t) := Nat.mul_le_mul_left _ hi'
        _ = K*j + K*t := by ring
        _ ≤ K*j + j := Nat.add_le_add_left (Nat.mul_div_le j K) _
        _ = (K+1)*j := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, by simpa using hall i hlo hwidth⟩
  have hcard := Finset.card_le_card hbad
  rw [Nat.card_Ico] at hcard
  have hlong : t+1 ≤ ((Finset.range stop).filter (fun i => good i = false)).card := by
    simpa [stop, Nat.add_assoc] using hcard
  have hlt : j < K*(t+1) := Nat.lt_mul_div_succ j hk
  have htoo : stop ≤ (2*(K+1))*(t+1) := by
    dsimp [stop]
    nlinarith
  exact (not_lt_of_ge (htoo.trans (Nat.mul_le_mul_left _ hlong))) hfew
