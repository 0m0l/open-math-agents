import OMAReductions.R_oeis_a394409_R1

-- Row-start step of reduction #155742 for Scott R. Shannon's OEIS A394409.
open OMA.S_oeis_a394409

theorem OMA.solution : OMA.R_oeis_a394409_R1.H2 := by
  intro a _ greedy ends v hv
  let start (r : ℕ) := if r % 2 = 1 then r + 1 else 0
  have valid (r : ℕ) : start r ≤ r + 1 := by
    dsimp [start]
    split <;> omega
  let f (r : ℕ) := a (r + 1) (start r)
  have distinct {i j : ℕ} (h : i < j) : f i ≠ f j :=
    (greedy (j + 1) (start j) (by omega) (valid j)).1.2.1
      (i + 1) (start i) (valid i) (Or.inl (by omega))
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct h he).elim
    · exact h
    · exact (distinct h he.symm).elim
  obtain ⟨N, cutoff⟩ := Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (v + 1)
  have prime := Nat.minFac_prime (show v ≠ 1 by omega)
  obtain ⟨r, hr, hdvd⟩ := ends v.minFac prime N
  have common := Nat.dvd_gcd (Nat.minFac_dvd v) hdvd
  have big := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < v)) common
  by_contra missing
  have allowed : Eligible a (r + 1) (start r) v := by
    refine ⟨by omega, fun s d hd _ eq => missing ⟨s, d, hd, eq⟩, ?_⟩
    intro s d hd earlier neighbor
    have pos : s = r ∧ d = (if r % 2 = 1 then r else 0) := by
      unfold Earlier at earlier
      unfold UpperOrSideNeighbor at neighbor
      by_cases h : r % 2 = 1
      · have hn : (r + 1) % 2 ≠ 1 := by omega
        simp [start, h, hn] at earlier neighbor ⊢
        omega
      · have hn : (r + 1) % 2 = 1 := by omega
        simp [start, h, hn] at earlier neighbor ⊢
        omega
    rw [pos.1, pos.2]
    exact prime.one_lt.trans_le big
  have upper : f r ≤ v := (greedy _ _ (by omega) (valid r)).2 allowed
  exact (Nat.not_succ_le_self v) ((cutoff r hr).trans upper)
