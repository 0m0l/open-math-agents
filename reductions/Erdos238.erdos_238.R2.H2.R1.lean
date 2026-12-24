import OMAReductions.R_Erdos238_erdos_238_R2

/-!
At scale n sample all starts below 2^n and count short gaps in windows
of length A n. H1 is a weak consequence of Chebyshev's lower bound for
the prime counting function. H2 asks for a lower bound on the probability
generating function of the count, uniform in the evaluation point 1/t
(the threshold in n may depend on t). For example, a Poisson limit of
any fixed finite mean would suffice, since its generating function is
bounded below by exp(-mean). Only one fixed t is needed after C is known.
-/

namespace OMA.R_Erdos238_erdos_238_R2_H2_R1

def H1 : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    Nat.nth Nat.Prime (2 ^ n + A * n) ≤ 2 ^ (2 * n)

def H2 : Prop :=
  ∀ A b : ℕ, ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R2.H2 := by
  intro hsize hmoment a b
  let A := a * 3
  obtain ⟨M, hM⟩ := hsize A
  obtain ⟨C, hC⟩ := hmoment A b
  obtain ⟨N, hN⟩ := hC (C + 2) (by omega)
  refine ⟨2 ^ (2 * (M + N + 1)), ?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
  let n := Nat.log 2 X / 2
  have hn : M + N + 1 ≤ n := by unfold n; omega
  have hbounds : 2 * n ≤ Nat.log 2 X ∧ Nat.log 2 X ≤ 3 * n := by
    unfold n at *
    omega
  have hex : ∃ j ∈ Finset.range (2 ^ n), ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card = 0 := by
    by_contra! hall
    have hs := hN n (by omega)
    push_cast at hs
    have ht : 0 < (C : ℝ) + 2 := by positivity
    have hu : ((C : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsum : (∑ j ∈ Finset.range (2 ^ n),
        ((C : ℝ) + 2)⁻¹ ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card) ≤
        ∑ _j ∈ Finset.range (2 ^ n), ((C : ℝ) + 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_of_le_one (by positivity) hu (hall j hj)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hsum
    have hh := hs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg C))
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ ht] at hh
    nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
  obtain ⟨m, hm, hz⟩ := hex
  refine ⟨A * n + 1, ?_, fun i => Nat.nth Nat.Prime (m + i.val), m, ?_, ?_⟩
  · unfold A
    rw [Nat.mul_assoc]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left a hbounds.2)
  · intro i
    refine ⟨?_, rfl⟩
    have hm' := Finset.mem_range.mp hm
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show m + i.val ≤ 2 ^ n + A * n by omega) |>.trans
        ((hM n (by omega)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
          hbounds.1).trans (Nat.pow_log_le_self 2 hx.ne')))
  · intro i
    by_contra! hbad
    have hp := Finset.card_pos.mpr
      (show ((Finset.range (A * n)).filter (fun j => primeGap (m + j) ≤ b)).Nonempty from
        ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩⟩)
    omega

end OMA.R_Erdos238_erdos_238_R2_H2_R1
