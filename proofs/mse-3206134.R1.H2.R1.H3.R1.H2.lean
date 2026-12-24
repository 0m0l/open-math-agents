import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H2

open Finset OMA.S_mse_3206134 OMA.R_mse_3206134_R1_H2_R1_H3_R1

private theorem prod_range_add_one_eq_factorial (m : ℕ) :
    ∏ i ∈ range m, (i + 1) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, ← ih]
    ring

private theorem wide_factorial_bracket {n a d : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    a * Nat.factorial (n - 1) * d ^ (n - 1) < ∏ i ∈ range n, (a + i * d) ∧
      ∏ i ∈ range n, (a + i * d) ≤ a * Nat.factorial (n - 1) * (d + a) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsplit : ∏ i ∈ range (m + 1), (a + i * d) = a * ∏ i ∈ range m, (a + (i + 1) * d) := by
    rw [Finset.prod_range_succ']
    simp [Nat.mul_comm]
  have hfac_d : Nat.factorial m * d ^ m = ∏ i ∈ range m, ((i + 1) * d) := by
    rw [Finset.prod_mul_distrib, prod_range_add_one_eq_factorial, Finset.prod_const,
      Finset.card_range]
  have hfac_da : Nat.factorial m * (d + a) ^ m = ∏ i ∈ range m, ((i + 1) * (d + a)) := by
    rw [Finset.prod_mul_distrib, prod_range_add_one_eq_factorial, Finset.prod_const,
      Finset.card_range]
  have hzero : 0 ∈ range m := Finset.mem_range.mpr (by omega)
  have hlt : ∏ i ∈ range m, ((i + 1) * d) < ∏ i ∈ range m, (a + (i + 1) * d) := by
    refine Finset.prod_lt_prod_of_nonempty (fun _ _ => Nat.mul_pos (Nat.succ_pos _) hd)
      (fun i _ => ?_) ⟨0, hzero⟩
    omega
  have hle : ∏ i ∈ range m, (a + (i + 1) * d) ≤ ∏ i ∈ range m, ((i + 1) * (d + a)) := by
    refine Finset.prod_le_prod' fun i _ => ?_
    have hmul : a ≤ (i + 1) * a := Nat.le_mul_of_pos_left a (by omega)
    nlinarith
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [hsplit, mul_assoc, hfac_d]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  · rw [hsplit, mul_assoc, hfac_da]
    exact Nat.mul_le_mul_left a hle

private theorem leading_one_of_palindrome {m : ℕ} (hm : 10 ≤ m) (hpal : IsPalindrome m) :
    ∃ k, (m % 10) * 10 ^ k ≤ m ∧ m < (m % 10 + 1) * 10 ^ k ∧ 1 ≤ m % 10 := by
  have hdig : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by decide) (by omega)
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast_ne : (Nat.digits 10 m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
  have hlast_eq : (Nat.digits 10 m).getLast hne = m % 10 := by
    have hget : (Nat.digits 10 m).getLast? = some (m % 10) := by
      rw [← hpal, hdig]
      simp
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hget
    exact hget
  have hd_pos : 1 ≤ m % 10 := by omega
  have hval := Nat.ofDigits_digits 10 m
  unfold IsPalindrome at hpal
  rw [← hpal, hdig] at hval
  simp only [List.reverse_cons, Nat.ofDigits_append, List.length_reverse,
    Nat.ofDigits_singleton] at hval
  have hlt : Nat.ofDigits 10 (Nat.digits 10 (m / 10)).reverse <
      10 ^ (Nat.digits 10 (m / 10)).reverse.length :=
    Nat.ofDigits_lt_base_pow_length (by decide) fun x hx =>
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
  rw [List.length_reverse] at hlt
  refine ⟨(Nat.digits 10 (m / 10)).length, ?_, ?_, hd_pos⟩
  · have heq : (m % 10) * 10 ^ (Nat.digits 10 (m / 10)).length =
        10 ^ (Nat.digits 10 (m / 10)).length * (m % 10) := by ring
    rw [heq]
    exact (Nat.le_add_left _ _).trans hval.le
  · have heq : (m % 10 + 1) * 10 ^ (Nat.digits 10 (m / 10)).length =
        10 ^ (Nat.digits 10 (m / 10)).length +
          10 ^ (Nat.digits 10 (m / 10)).length * (m % 10) := by ring
    rw [heq]
    exact hval.symm.le.trans_lt (Nat.add_lt_add_right hlt _)

private theorem leading_two_of_palindrome {m : ℕ} (hm : 10 ≤ m) (hpal : IsPalindrome m) :
    ∃ k, (10 * (m % 10) + m / 10 % 10) * 10 ^ k ≤ m ∧
      m < (10 * (m % 10) + m / 10 % 10 + 1) * 10 ^ k := by
  have hdig : Nat.digits 10 m = m % 10 :: m / 10 % 10 :: Nat.digits 10 (m / 10 / 10) := by
    rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega)]
  have hval := Nat.ofDigits_digits 10 m
  unfold IsPalindrome at hpal
  rw [← hpal, hdig] at hval
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
    Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_cons, Nat.ofDigits_nil] at hval
  have hlt : Nat.ofDigits 10 (Nat.digits 10 (m / 10 / 10)).reverse <
      10 ^ (Nat.digits 10 (m / 10 / 10)).reverse.length :=
    Nat.ofDigits_lt_base_pow_length (by decide) fun x hx =>
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
  rw [List.length_reverse] at hlt
  refine ⟨(Nat.digits 10 (m / 10 / 10)).length, ?_, ?_⟩
  · have e : (10 * (m % 10) + m / 10 % 10) * 10 ^ (Nat.digits 10 (m / 10 / 10)).length =
        10 ^ (Nat.digits 10 (m / 10 / 10)).length * (m / 10 % 10 + 10 * (m % 10 + 0)) := by ring
    rw [e]
    exact (Nat.le_add_left _ _).trans hval.le
  · have e : (10 * (m % 10) + m / 10 % 10 + 1) * 10 ^ (Nat.digits 10 (m / 10 / 10)).length =
        10 ^ (Nat.digits 10 (m / 10 / 10)).length +
          10 ^ (Nat.digits 10 (m / 10 / 10)).length * (m / 10 % 10 + 10 * (m % 10 + 0)) := by ring
    rw [e]
    exact hval.symm.le.trans_lt (Nat.add_lt_add_right hlt _)

private theorem same_one_digit_band {P u v k1 k2 : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < 10) (hv1 : 1 ≤ v) (hv2 : v < 10)
    (hPu : u * 10 ^ k1 ≤ P) (hPu' : P < (u + 1) * 10 ^ k1)
    (hPv : v * 10 ^ k2 ≤ P) (hPv' : P < (v + 1) * 10 ^ k2) : u = v := by
  have hk : k1 = k2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk_le : k1 + 1 ≤ k2 := hlt
      have hp1 : P < 10 ^ (k1 + 1) :=
        hPu'.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hu2)
      have hp2 : 10 ^ (k1 + 1) ≤ P :=
        (Nat.pow_le_pow_right (by decide) hk_le).trans
          ((Nat.le_mul_of_pos_left (10 ^ k2) hv1).trans hPv)
      omega
    · have hk_le : k2 + 1 ≤ k1 := hlt
      have hp1 : P < 10 ^ (k2 + 1) :=
        hPv'.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hv2)
      have hp2 : 10 ^ (k2 + 1) ≤ P :=
        (Nat.pow_le_pow_right (by decide) hk_le).trans
          ((Nat.le_mul_of_pos_left (10 ^ k1) hu1).trans hPu)
      omega
  subst hk
  have hpos : 0 < 10 ^ k1 := by positivity
  have h1 : u < v + 1 := Nat.lt_of_mul_lt_mul_right (hPu.trans_lt hPv')
  have h2 : v < u + 1 := Nat.lt_of_mul_lt_mul_right (hPv.trans_lt hPu')
  omega

private theorem same_two_digit_band {P u v k1 k2 : ℕ}
    (hu1 : 10 ≤ u) (hu2 : u < 100) (hv1 : 10 ≤ v) (hv2 : v < 100)
    (hPu : u * 10 ^ k1 ≤ P) (hPu' : P < (u + 1) * 10 ^ k1)
    (hPv : v * 10 ^ k2 ≤ P) (hPv' : P < (v + 1) * 10 ^ k2) : u = v := by
  have hk : k1 = k2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk_le : k1 + 1 ≤ k2 := hlt
      have hp1 : P < 10 ^ (k1 + 2) := by
        refine hPu'.trans_le ?_
        rw [show 10 ^ (k1 + 2) = 100 * 10 ^ k1 by rw [pow_add]; ring]
        exact Nat.mul_le_mul_right _ hu2
      have hp2 : 10 ^ (k1 + 2) ≤ P := by
        have h10 : 10 ^ (k2 + 1) ≤ v * 10 ^ k2 := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hv1
        have hpow : 10 ^ (k1 + 2) ≤ 10 ^ (k2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact hpow.trans (h10.trans hPv)
      omega
    · have hk_le : k2 + 1 ≤ k1 := hlt
      have hp1 : P < 10 ^ (k2 + 2) := by
        refine hPv'.trans_le ?_
        rw [show 10 ^ (k2 + 2) = 100 * 10 ^ k2 by rw [pow_add]; ring]
        exact Nat.mul_le_mul_right _ hv2
      have hp2 : 10 ^ (k2 + 2) ≤ P := by
        have h10 : 10 ^ (k1 + 1) ≤ u * 10 ^ k1 := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hu1
        have hpow : 10 ^ (k2 + 2) ≤ 10 ^ (k1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact hpow.trans (h10.trans hPu)
      omega
  subst hk
  have h1 : u < v + 1 := Nat.lt_of_mul_lt_mul_right (hPu.trans_lt hPv')
  have h2 : v < u + 1 := Nat.lt_of_mul_lt_mul_right (hPv.trans_lt hPu')
  omega

theorem result : H2 := by
  intro n a d hn ha hd _ ha5 P hge16 hleg hp2 hp5 hband hpal
  obtain ⟨k, u, hu_bad, hbracket⟩ := hband
  have hP_band : u * 10 ^ k < P ∧ P < (u + 1) * 10 ^ k := by
    rcases hbracket with ⟨hnarrow, hlo, hhi⟩ | ⟨hlo, hhi⟩
    · obtain ⟨c_lo, c_hi⟩ := center_bracket n a d (by omega) (by omega) (by omega) hnarrow
      have hlo' : 2 ^ n * (u * 10 ^ k) < 2 ^ n * P := by
        have hmul : 2 ^ n * (u * 10 ^ k) = 2 ^ n * u * 10 ^ k := by ring
        rw [hmul]
        exact hlo.trans_lt c_lo
      have hhi' : 2 ^ n * P < 2 ^ n * ((u + 1) * 10 ^ k) := by
        have hmul : 2 ^ n * ((u + 1) * 10 ^ k) = 2 ^ n * (u + 1) * 10 ^ k := by ring
        rw [hmul]
        exact c_hi.trans_le hhi
      exact ⟨Nat.lt_of_mul_lt_mul_left hlo', Nat.lt_of_mul_lt_mul_left hhi'⟩
    · obtain ⟨w_lo, w_hi⟩ := wide_factorial_bracket (n := n) (a := a) (d := d) (by omega) ha hd
      exact ⟨hlo.trans_lt w_lo, w_hi.trans_lt hhi⟩
  have hP10 : 10 ≤ P := (by decide : 10 ≤ 10 ^ 16).trans hge16
  rcases hu_bad with ⟨hu1, hu2, hmod⟩ | ⟨hu1, hu2, hmod⟩
  · obtain ⟨k', hk'1, hk'2, hv1⟩ := leading_one_of_palindrome hP10 hpal
    have hv2 : P % 10 < 10 := Nat.mod_lt _ (by decide)
    have hueq : u = P % 10 :=
      same_one_digit_band hu1 hu2 hv1 hv2 hP_band.1.le hP_band.2 hk'1 hk'2
    rw [hueq] at hmod
    have h10_2 : (P % 10) % 2 = 0 := by omega
    have h10_5 : (P % 10) % 5 = a ^ n % 5 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
      exact hp5
    rcases hmod with h | h
    · omega
    · exact h h10_5
  · obtain ⟨k', hk'1, hk'2⟩ := leading_two_of_palindrome hP10 hpal
    have h16 : 16 ∣ P := sixteen_dvd_of_legendre hn hleg
    have hp4 : P % 4 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ 16).trans h16)
    have h5ne : P % 5 ≠ 0 := by
      rw [hp5]
      intro hz
      have hd5 : 5 ∣ a ^ n := Nat.dvd_of_mod_eq_zero hz
      exact ha5 (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd5))
    have hp10_ne : P % 10 ≠ 0 := by omega
    let v := 10 * (P % 10) + P / 10 % 10
    have hv1 : 10 ≤ v := by dsimp [v]; omega
    have hv2 : v < 100 := by dsimp [v]; omega
    have hueq : u = v :=
      same_two_digit_band hu1 hu2 hv1 hv2 hP_band.1.le hP_band.2 hk'1 hk'2
    have hd0 : u / 10 = P % 10 := by dsimp [v] at hueq; omega
    have hd1 : u % 10 = P / 10 % 10 := by dsimp [v] at hueq; omega
    have hrev : 10 * (u % 10) + u / 10 = P % 100 := by omega
    rw [hrev] at hmod
    have h100_4 : (P % 100) % 4 = 0 := by omega
    have h100_5 : (P % 100) % 5 = a ^ n % 5 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 100)]
      exact hp5
    rcases hmod with h | h
    · omega
    · exact h h100_5

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H2.result
