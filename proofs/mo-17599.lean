import OMAStatements.S_mo_17599
import Mathlib

private lemma dvd_one_add_pow_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (u : ℤ), (p : ℤ) ^ (m + 1) ∣ (1 + (p : ℤ) ^ m * u) ^ p - 1 := by
  intro m hm u
  rw [add_comm (1 : ℤ), add_pow]
  have hsplit : ∑ i ∈ Finset.range (p + 1), ((p : ℤ) ^ m * u) ^ i * 1 ^ (p - i) * ↑(p.choose i) - 1 =
      ∑ i ∈ Finset.Icc 1 p, ((p : ℤ) ^ m * u) ^ i * ↑(p.choose i) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; simp
  rw [hsplit]
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  by_cases hip : i = p
  · rw [hip]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
    have hle : m + 1 ≤ m * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle) _
  · have hlt : i < p := by omega
    have hcdvd : (p : ℤ) ∣ (p.choose i : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega : i ≠ 0) hlt
    have hpdvd : (p : ℤ) ^ m ∣ ((p : ℤ) ^ m * u) ^ i := by
      rw [mul_pow, ← pow_mul]
      have hle : m ≤ m * i := Nat.le_mul_of_pos_right m (by omega)
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle) _
    rw [pow_succ]
    exact mul_dvd_mul hpdvd hcdvd

theorem OMA.solution : type_of% @OMA.S_mo_17599.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p d n hp
    have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
    have hpn1_pos : 0 < p ^ (n + 1) := pow_pos hp.pos (n + 1)
    haveI : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
    haveI : NeZero (p ^ (n + 1)) := ⟨hpn1_pos.ne'⟩
    have hcard : Fintype.card (Fin d → ZMod (p ^ n)) = p ^ (d * n) := by
      simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm]
    have hcard1 : Fintype.card (Fin d → ZMod (p ^ (n + 1))) = p ^ (d * (n + 1)) := by
      simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm]
    have hdvd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
    let r : ZMod (p ^ (n + 1)) →+ ZMod (p ^ n) := (ZMod.castHom hdvd (ZMod (p ^ n))).toAddMonoidHom
    let π : (Fin d → ZMod (p ^ (n + 1))) →+ (Fin d → ZMod (p ^ n)) :=
      { toFun := fun f i ↦ r (f i)
        map_zero' := by funext i; simp
        map_add' := fun f g ↦ by funext i; simp }
    have hsurj : Function.Surjective π := fun g ↦ by
      refine ⟨fun i ↦ ((g i).val : ZMod (p ^ (n + 1))), ?_⟩
      funext i
      show ZMod.castHom hdvd (ZMod (p ^ n)) ((g i).val : ZMod (p ^ (n + 1))) = g i
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hker_card : Nat.card π.ker = p ^ d := by
      have hmul : Nat.card (Fin d → ZMod (p ^ (n + 1))) =
          Nat.card (Fin d → ZMod (p ^ n)) * Nat.card π.ker := by
        have heq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
        have hq : Nat.card ((Fin d → ZMod (p ^ (n + 1))) ⧸ π.ker) =
            Nat.card (Fin d → ZMod (p ^ n)) :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
        rwa [hq] at heq
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard1, hcard] at hmul
      have hsplit : p ^ (d * (n + 1)) = p ^ (d * n) * p ^ d := by
        rw [← pow_add, show d * n + d = d * (n + 1) by ring]
      rw [hsplit] at hmul
      exact (mul_left_cancel₀ (pow_ne_zero (d * n) hp.ne_zero) hmul).symm
    exact ⟨by rw [Nat.card_eq_fintype_card, hcard], π, hsurj, hker_card⟩
  · intro p hp R _ _ X n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul, ← pow_succ]
  · intro p hp y n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      have hrew : (1 + (p : ℤ) * y) ^ (p ^ k) = 1 + (p : ℤ) ^ (k + 1) * u := by linarith
      rw [pow_succ p k, pow_mul, hrew]
      exact dvd_one_add_pow_prime_pow p hp (k + 1) (by omega) u
  · intro S χ s hS hχ hs
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
    have hpow_lt : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)
    have hpow_nn : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (by linarith) (-s)
    have hnorm_lt : ‖χ p * (((p : ℝ) ^ (-s) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
      calc ‖χ p‖ * (p : ℝ) ^ (-s) ≤ 1 * (p : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (hχ p hp) hpow_nn
        _ = (p : ℝ) ^ (-s) := one_mul _
        _ < 1 := hpow_lt
    intro h0
    have heq : χ p * (((p : ℝ) ^ (-s) : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
