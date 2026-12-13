import OMAReductions.R_mo_181683_R1_H2_R1
import Mathlib

/-!
# Structure theorem for two-sided Pell solutions of mo-181683.R1.H2

Proves `OMA.R_mo_181683_R1_H2_R1.H1`: for every coprime pair `1 <= s < r` with `r - s != 1` and
`4 * r^2 * s | (r - s)^4 - 1`, factoring `d = r - s = 2 * k + 1` yields `r^2 * s | w * (w + 1)`
with `w = 2 * k * (k + 1)` coprime to `w + 1`. Splitting `r = a * b` and `s = u * v` along the
coprime factors `w` and `w + 1` gives the two Pell-type equations and cross divisibilities.
-/

private lemma coprime_self_succ (w : ℕ) : Nat.Coprime w (w + 1) := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  have hd1 : w.gcd (w + 1) ∣ w := Nat.gcd_dvd_left w (w + 1)
  have hd2 : w.gcd (w + 1) ∣ w + 1 := Nat.gcd_dvd_right w (w + 1)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hd1).mp hd2)

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1.H1 := by
  intro r s hs hsr _hcop hne hdvd
  set d := r - s with hd_def
  have hd2 : 2 ≤ d := by omega
  have hr_eq : r = s + d := by omega
  have hd4_int : ((4 * r ^ 2 * s : ℕ) : ℤ) ∣ ((d ^ 4 - 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    have hz : ((4 * r ^ 2 * s : ℕ) : ℤ) = 4 * (r : ℤ) ^ 2 * s := by push_cast; ring
    have hw : ((d ^ 4 - 1 : ℕ) : ℤ) = ((r : ℤ) - s) ^ 4 - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      rw [hd_def, Nat.cast_sub (le_of_lt hsr)]
    rw [hz, hw]
    exact hdvd
  have hd4 : 4 * r ^ 2 * s ∣ d ^ 4 - 1 := Int.ofNat_dvd.mp hd4_int
  have h2dvd : 2 ∣ d ^ 4 - 1 := dvd_trans ⟨2 * r ^ 2 * s, by ring⟩ hd4
  have hd_odd : d % 2 = 1 := by
    by_contra hnot
    have hev : d % 2 = 0 := by omega
    have h4mod : d ^ 4 % 2 = 0 := by
      rw [Nat.pow_mod, hev]
    have h1d4 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    obtain ⟨m, hm⟩ := h2dvd
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  set w : ℕ := 2 * k * (k + 1) with hw_def
  have hd2_eq : d ^ 2 = 2 * w + 1 := by rw [hw_def, hk]; ring
  have hd2p1_eq : d ^ 2 + 1 = 2 * (w + 1) := by rw [hw_def, hk]; ring
  have hd4_eq : d ^ 4 - 1 = 4 * (w * (w + 1)) := by
    have hpoly : d ^ 4 = 4 * (w * (w + 1)) + 1 := by rw [hw_def, hk]; ring
    omega
  have hrs_dvd : r ^ 2 * s ∣ w * (w + 1) := by
    have h4 : 4 * (r ^ 2 * s) ∣ 4 * (w * (w + 1)) := by
      rw [← hd4_eq]
      simpa [mul_assoc] using hd4
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
  have hr_dvd : r ∣ w * (w + 1) := dvd_trans ⟨r * s, by ring⟩ hrs_dvd
  obtain ⟨a, b, ha_dvd, hb_dvd, hr_ab⟩ := Nat.dvd_mul.mp hr_dvd
  have hwcop : Nat.Coprime w (w + 1) := coprime_self_succ w
  have ha2_dvd : a ^ 2 ∣ w := by
    have hcop_aw1 : Nat.Coprime (a ^ 2) (w + 1) := (hwcop.coprime_dvd_left ha_dvd).pow_left 2
    have ha2_mul : a ^ 2 ∣ w * (w + 1) := dvd_trans ⟨b ^ 2 * s, by rw [← hr_ab]; ring⟩ hrs_dvd
    exact hcop_aw1.dvd_of_dvd_mul_right ha2_mul
  have hb2_dvd : b ^ 2 ∣ w + 1 := by
    have hcop_bw : Nat.Coprime (b ^ 2) w := (hwcop.symm.coprime_dvd_left hb_dvd).pow_left 2
    have hb2_mul : b ^ 2 ∣ (w + 1) * w := by
      rw [mul_comm]
      exact dvd_trans ⟨a ^ 2 * s, by rw [← hr_ab]; ring⟩ hrs_dvd
    exact hcop_bw.dvd_of_dvd_mul_right hb2_mul
  set W1 : ℕ := w / a ^ 2
  set W2 : ℕ := (w + 1) / b ^ 2
  have hW1 : w = a ^ 2 * W1 := (Nat.mul_div_cancel' ha2_dvd).symm
  have hW2 : w + 1 = b ^ 2 * W2 := (Nat.mul_div_cancel' hb2_dvd).symm
  have hr_pos : 0 < r := by omega
  have hs_dvd : s ∣ W1 * W2 := by
    have hmul : r ^ 2 * s ∣ r ^ 2 * (W1 * W2) := by
      have heq : w * (w + 1) = r ^ 2 * (W1 * W2) := by
        rw [hW2]
        conv_lhs => lhs; rw [hW1]
        rw [← hr_ab]
        ring
      rwa [← heq]
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hr_pos) hmul
  obtain ⟨u, v, hu_dvd, hv_dvd, hs_uv⟩ := Nat.dvd_mul.mp hs_dvd
  set A : ℕ := W1 / u
  set B : ℕ := W2 / v
  have hA : W1 = u * A := (Nat.mul_div_cancel' hu_dvd).symm
  have hB : W2 = v * B := (Nat.mul_div_cancel' hv_dvd).symm
  have hw_eq : w = a ^ 2 * (u * A) := by rw [hW1, hA]
  have hw1_eq : w + 1 = b ^ 2 * (v * B) := by rw [hW2, hB]
  have hcross1 : (u : ℤ) ∣ (a : ℤ) ^ 2 - v * B := by
    have hu_w : u ∣ w := dvd_trans hu_dvd ⟨a ^ 2, by rw [hW1, mul_comm]⟩
    have hcop_ub2 : Nat.Coprime u (b ^ 2) := (hwcop.coprime_dvd_left hu_w).coprime_dvd_right hb2_dvd
    have hcop_int : IsCoprime (u : ℤ) ((b : ℤ) ^ 2) := by
      exact_mod_cast hcop_ub2.isCoprime
    have hid : (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - v * B) =
        (u : ℤ) * ((u : ℤ) * (v : ℤ) ^ 2 + 2 * (v : ℤ) * d + (a : ℤ) ^ 2 * A) := by
      have hab_int : (a : ℤ) * b = u * v + d := by
        exact_mod_cast (by rw [hr_ab, hs_uv]; exact hr_eq : a * b = u * v + d)
      have hw_int : 2 * ((a : ℤ) ^ 2 * (u * A)) = (d : ℤ) ^ 2 - 1 := by
        have hnat : 2 * (a ^ 2 * (u * A)) + 1 = d ^ 2 := by rw [← hw_eq, hd2_eq]
        have hint : ((2 * (a ^ 2 * (u * A)) + 1 : ℕ) : ℤ) = ((d ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at hint
        linarith
      have hw1_int : 2 * ((b : ℤ) ^ 2 * (v * B)) = (d : ℤ) ^ 2 + 1 := by
        have hnat : 2 * (b ^ 2 * (v * B)) = d ^ 2 + 1 := by rw [← hw1_eq, hd2p1_eq]
        exact_mod_cast hnat
      have h2 : 2 * ((b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - v * B)) =
          2 * ((u : ℤ) * ((u : ℤ) * (v : ℤ) ^ 2 + 2 * (v : ℤ) * d + (a : ℤ) ^ 2 * A)) := by
        calc
          2 * ((b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - v * B))
              = 2 * ((a : ℤ) * b) ^ 2 - 2 * ((b : ℤ) ^ 2 * (v * B)) := by ring
          _ = 2 * ((u : ℤ) * v + d) ^ 2 - ((d : ℤ) ^ 2 + 1) := by rw [hab_int, hw1_int]
          _ = 2 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 4 * (u : ℤ) * v * d + ((d : ℤ) ^ 2 - 1) := by ring
          _ = 2 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 4 * (u : ℤ) * v * d + 2 * ((a : ℤ) ^ 2 * (u * A)) := by rw [hw_int]
          _ = 2 * ((u : ℤ) * ((u : ℤ) * (v : ℤ) ^ 2 + 2 * (v : ℤ) * d + (a : ℤ) ^ 2 * A)) := by ring
      linarith
    exact hcop_int.dvd_of_dvd_mul_left ⟨(u : ℤ) * (v : ℤ) ^ 2 + 2 * (v : ℤ) * d + (a : ℤ) ^ 2 * A, hid⟩
  have hcross2 : (v : ℤ) ∣ (b : ℤ) ^ 2 - u * A := by
    have hv_w1 : v ∣ w + 1 := dvd_trans hv_dvd ⟨b ^ 2, by rw [hW2, mul_comm]⟩
    have hcop_va2 : Nat.Coprime v (a ^ 2) := (hwcop.symm.coprime_dvd_left hv_w1).coprime_dvd_right ha2_dvd
    have hcop_int : IsCoprime (v : ℤ) ((a : ℤ) ^ 2) := by
      exact_mod_cast hcop_va2.isCoprime
    have hid : (a : ℤ) ^ 2 * ((b : ℤ) ^ 2 - u * A) =
        (v : ℤ) * ((u : ℤ) ^ 2 * v + 2 * (u : ℤ) * d + (b : ℤ) ^ 2 * B) := by
      have hab_int : (a : ℤ) * b = u * v + d := by
        exact_mod_cast (by rw [hr_ab, hs_uv]; exact hr_eq : a * b = u * v + d)
      have hw_int : 2 * ((a : ℤ) ^ 2 * (u * A)) = (d : ℤ) ^ 2 - 1 := by
        have hnat : 2 * (a ^ 2 * (u * A)) + 1 = d ^ 2 := by rw [← hw_eq, hd2_eq]
        have hint : ((2 * (a ^ 2 * (u * A)) + 1 : ℕ) : ℤ) = ((d ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at hint
        linarith
      have hw1_int : 2 * ((b : ℤ) ^ 2 * (v * B)) = (d : ℤ) ^ 2 + 1 := by
        have hnat : 2 * (b ^ 2 * (v * B)) = d ^ 2 + 1 := by rw [← hw1_eq, hd2p1_eq]
        exact_mod_cast hnat
      have h2 : 2 * ((a : ℤ) ^ 2 * ((b : ℤ) ^ 2 - u * A)) =
          2 * ((v : ℤ) * ((u : ℤ) ^ 2 * v + 2 * (u : ℤ) * d + (b : ℤ) ^ 2 * B)) := by
        calc
          2 * ((a : ℤ) ^ 2 * ((b : ℤ) ^ 2 - u * A))
              = 2 * ((a : ℤ) * b) ^ 2 - 2 * ((a : ℤ) ^ 2 * (u * A)) := by ring
          _ = 2 * ((u : ℤ) * v + d) ^ 2 - ((d : ℤ) ^ 2 - 1) := by rw [hab_int, hw_int]
          _ = 2 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 4 * (u : ℤ) * v * d + ((d : ℤ) ^ 2 + 1) := by ring
          _ = 2 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 4 * (u : ℤ) * v * d + 2 * ((b : ℤ) ^ 2 * (v * B)) := by rw [hw1_int]
          _ = 2 * ((v : ℤ) * ((u : ℤ) ^ 2 * v + 2 * (u : ℤ) * d + (b : ℤ) ^ 2 * B)) := by ring
      linarith
    exact hcop_int.dvd_of_dvd_mul_left ⟨(u : ℤ) ^ 2 * v + 2 * (u : ℤ) * d + (b : ℤ) ^ 2 * B, hid⟩
  refine ⟨a, b, u, v, A, B, hr_ab.symm, hs_uv.symm, ?_, ?_, hcross1, hcross2⟩
  · change d ^ 2 = 2 * a ^ 2 * (u * A) + 1
    rw [hd2_eq, hw_eq]
    ring
  · change d ^ 2 + 1 = 2 * b ^ 2 * (v * B)
    rw [hd2p1_eq, hw1_eq]
    ring
