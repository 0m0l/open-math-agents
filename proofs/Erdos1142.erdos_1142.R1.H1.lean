import OMAReductions.R_Erdos1142_erdos_1142_R1

/-!
Proves that arbitrarily large `m` for which `4290 * m + 2145 - 2 ^ k` is prime for all
`k ∈ Finset.Icc 1 (Nat.log 2 (4290 * m + 2144))` yield infinitely many elements of
`{ n | Erdos1142.Erdos1142Prop n }`, showing `2 ^ k < 4290 * m + 2145 → k ≤ Nat.log 2 (4290 * m + 2144)`.
-/

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1.H1 := by
  intro h2
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨m, hmM, hprime⟩ := h2 M
  set n : ℕ := 4290 * m + 2145 with hn_def
  have hprop : Erdos1142.Erdos1142Prop n := by
    refine ⟨by omega, fun k hk hlt => ?_⟩
    have hle : 2 ^ k ≤ 4290 * m + 2144 := by omega
    have hk_le : k ≤ Nat.log 2 (4290 * m + 2144) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle
    exact hprime k (Finset.mem_Icc.mpr ⟨hk, hk_le⟩)
  have hnle : n ≤ M := hM hprop
  omega
