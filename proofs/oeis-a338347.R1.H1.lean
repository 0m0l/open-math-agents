import OMAReductions.R_oeis_a338347_R1
-- Step oeis-a338347.R1.H1: hypothesis H1 of reduction oeis-a338347.R1
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_oeis_a338347_R1.H1 := by
  intro s hs
  obtain ⟨⟨hpos, hinj, hrun⟩, hmin⟩ := hs
  by_contra hno
  have hno' : ∀ i, s i ≠ 1 := fun i h => hno ⟨i, h⟩
  obtain ⟨t, ht0, hts⟩ : ∃ t : ℕ → ℕ, t 0 = 1 ∧ ∀ i, t (i + 1) = s i :=
    ⟨fun i => if i = 0 then 1 else s (i - 1), rfl, fun i => by simp⟩
  have hvalid : OMA.S_oeis_a338347.IsValid t := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i with
      | zero => rw [ht0]; exact Nat.one_pos
      | succ i => rw [hts]; exact hpos i
    · intro i j hij
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => rw [ht0, hts] at hij; exact absurd hij.symm (hno' j)
      | succ i =>
        cases j with
        | zero => rw [ht0, hts] at hij; exact absurd hij (hno' i)
        | succ j => rw [hts, hts] at hij; rw [hinj hij]
    · intro p hp i hpi
      cases i with
      | zero => rw [ht0] at hpi; exact absurd (Nat.dvd_one.mp hpi) hp.ne_one
      | succ i =>
        rw [hts] at hpi
        obtain ⟨a, ha1, ha2, h0, h1, h2, hprev, hnext⟩ := hrun p hp i hpi
        refine ⟨a + 1, by omega, by omega, ?_, ?_, ?_, Or.inr ?_, ?_⟩
        · rw [hts]; exact h0
        · show p ∣ t (a + 1 + 1)
          rw [hts]; exact h1
        · show p ∣ t (a + 2 + 1)
          rw [hts]; exact h2
        · show ¬ p ∣ t a
          cases a with
          | zero => rw [ht0]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
          | succ b =>
            rw [hts]
            rcases hprev with h | h
            · exact absurd h (Nat.succ_ne_zero b)
            · simpa using h
        · show ¬ p ∣ t (a + 3 + 1)
          rw [hts]; exact hnext
  have hne : t ≠ s := fun h => hno' 0 (by rw [← h]; exact ht0)
  obtain ⟨i, hpre, hlt⟩ := hmin t hvalid hne
  cases i with
  | zero =>
    rw [ht0] at hlt
    have := hpos 0
    omega
  | succ i =>
    have h := hpre 0 (Nat.succ_pos i)
    rw [ht0] at h
    exact hno' 0 h.symm
