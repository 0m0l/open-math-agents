import OMAStatements.S_oeis_a346154

-- Covering-system witness from @xor2k, PR #51352.
private def base : ℕ := 106246877453467872311021917237783697328

private def divisors : List ℕ :=
  [5, 7, 11, 13, 17, 19, 31, 37, 61, 757, 2161, 3511, 9091, 19891, 35281, 221581]

-- A divisor for the remainder class also works for every exponent in that class.
set_option maxRecDepth 4096 in
private theorem cover : ∀ i : Fin 360, ∃ d ∈ divisors,
    1 < d ∧ d < base ∧ base ^ 360 ≡ 1 [MOD d] ∧ d ∣ base ^ i.val + base + 1 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a346154.main) := by
  intro h
  obtain ⟨k, _, hp⟩ := h base (by decide) (by decide)
  obtain ⟨d, _, hlo, hhi, hperiod, hd⟩ := cover ⟨k % 360, Nat.mod_lt _ (by decide)⟩
  have he : base ^ k ≡ base ^ (k % 360) [MOD d] := by
    conv_lhs => rw [← Nat.div_add_mod k 360, pow_add, pow_mul]
    simpa using (hperiod.pow (k / 360)).mul (Nat.ModEq.refl (base ^ (k % 360)))
  have hdiv : d ∣ base ^ k + base + 1 :=
    Nat.modEq_zero_iff_dvd.mp ((he.add_right base |>.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (Nat.ne_of_gt (by omega : d < base ^ k + base + 1))
    ((hp.dvd_iff_eq (by omega : d ≠ 1)).mp hdiv)
