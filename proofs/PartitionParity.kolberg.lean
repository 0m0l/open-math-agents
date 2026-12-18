import FormalConjectures.Paper.PartitionParity

-- Problem: Parities of partition numbers — kolberg
-- Upstream: formal-conjectures FormalConjectures/Paper/PartitionParity.lean:68 (declaration PartitionParity.kolberg)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof of Kolberg's theorem on the parity of partition numbers. -/

open PowerSeries PowerSeries.WithPiTopology Finset

theorem OMA.solution : type_of% @PartitionParity.kolberg := by
  let P : (ZMod 2)⟦X⟧ := .mk fun n => (Nat.partitionNumber n : ZMod 2)
  have hP : P * pentagonalSeries (ZMod 2) = 1 := by
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    have h := (Nat.Partition.hasProd_powerSeriesMk_card_restricted (ZMod 2) fun _ => True).mul
      (hasProd_one_sub_X_pow _)
    simp [pow_mul, tsum_pow_mul_one_sub_of_constantCoeff_eq_zero] at h
    simpa [P, Nat.Partition.restricted, Nat.partitionNumber] using h.unique hasProd_one
  have hc (c : ZMod 2) (h : {n | coeff n P ≠ c}.Finite) : False := by
    obtain ⟨N, hN⟩ := h.bddAbove
    have hP' : ∀ i > N, coeff i P = c := fun _ hi => by_contra fun hne => not_le.2 hi (hN hne)
    let Q := P * (1 - X)
    let k : ℤ := N + 1
    let a := pentagonal (k + 1)
    have hk : 1 ≤ k := by omega
    have ha : 2 * (a : ℤ) = (k + 1) * (3 * (k + 1) - 1) := two_mul_natCast_pentagonal _
    have h0 : coeff a (Q * pentagonalSeries (ZMod 2)) = 0 := by
      rw [mul_right_comm, hP, one_mul, map_sub, coeff_one, coeff_X,
        if_neg (by zify; nlinarith), if_neg (by zify; nlinarith), sub_self]
    rw [coeff_mul, sum_eq_single (0, a)] at h0
    · simp [Q, P, a, mul_sub, Nat.partitionNumber_zero, Int.coe_negOnePow] at h0
    · rintro ⟨i, j⟩ hij hne
      simp at hij
      by_cases hi : N + 1 < i
      · cases i with
        | zero => omega
        | succ m => simp [Q, mul_sub, hP' (m + 1) (by omega), hP' m (by omega)]
      · rw [coeff_pentagonalSeries_eq_zero, mul_zero]
        rintro ⟨m, hm⟩
        have hm' := two_mul_natCast_pentagonal m
        have : (1 : ℤ) ≤ i ∧ (i : ℤ) ≤ k ∧ (i : ℤ) + j = a := by grind
        rcases le_or_gt m (-k - 1) with _ | _ <;>
          [nlinarith; rcases le_or_gt m k with _ | _ <;> nlinarith]
    · simp
  exact ⟨fun h => hc 1 (by convert h using 1; ext n; simp [P, ← Nat.not_odd_iff_even, ZMod.natCast_eq_one_iff_odd]),
    fun h => hc 0 (by convert h using 1; ext n; simp [P, ← Nat.not_even_iff_odd, ZMod.natCast_eq_zero_iff_even])⟩
