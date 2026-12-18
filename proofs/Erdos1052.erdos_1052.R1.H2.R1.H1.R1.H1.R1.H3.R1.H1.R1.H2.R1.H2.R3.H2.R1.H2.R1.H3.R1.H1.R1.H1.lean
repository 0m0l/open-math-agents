import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Tactic

namespace OMA.Aux1052x

theorem p15 (n : ℕ) : 2 ^ n % 15 = 2 ^ (n % 4) % 15 := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem p7 (n : ℕ) : 2 ^ n % 7 = 2 ^ (n % 3) % 7 := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem stepA (a b n : ℕ) (ha : a % 15 = 13) (hb : b % 15 = 13)
    (h : 1 + a = 2 ^ n * b) : n % 4 = 3 := by
  have h1 : (2 ^ n * b) % 15 = 14 := by rw [← h]; omega
  rw [Nat.mul_mod, p15, hb] at h1
  have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
  generalize n % 4 = r at *
  interval_cases r <;> first | rfl | (norm_num at h1)

theorem s0 (a b n : ℕ) (hn : n % 3 = 0) (h : 1 + a = 2 ^ n * b) :
    (1 + a) % 7 = b % 7 := by
  have h2 : 2 ^ n % 7 = 1 := by rw [p7, hn]; norm_num
  rw [h, Nat.mul_mod, h2]; omega

theorem s1 (a b n : ℕ) (hn : n % 3 = 1) (h : 1 + a = 2 ^ n * b) :
    (1 + a) % 7 = (2 * b) % 7 := by
  have h2 : 2 ^ n % 7 = 2 := by rw [p7, hn]; norm_num
  rw [h, Nat.mul_mod, h2]; omega

theorem s2 (a b n : ℕ) (hn : n % 3 = 2) (h : 1 + a = 2 ^ n * b) :
    (1 + a) % 7 = (4 * b) % 7 := by
  have h2 : 2 ^ n % 7 = 4 := by rw [p7, hn]; norm_num
  rw [h, Nat.mul_mod, h2]; omega

theorem next7 (a b n : ℕ) (h : 1 + a = 2 ^ n * b) (ha : a % 7 = 6) : b % 7 = 0 := by
  have hd : 7 ∣ 2 ^ n * b := by
    rw [← h]; exact Nat.dvd_of_mod_eq_zero (by omega)
  have hc : Nat.Coprime 7 (2 ^ n) := Nat.Coprime.pow_right n (by norm_num)
  exact Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left hd)

theorem t1 (a b : ℕ) (hs : (1 + a) % 7 = (2 * b) % 7) (h : a % 7 = 4) : b % 7 = 6 := by
  omega

theorem t2 (a b : ℕ) (hs : (1 + a) % 7 = (4 * b) % 7) (h : a % 7 = 2) : b % 7 = 6 := by
  omega

end OMA.Aux1052x

open OMA.Aux1052x in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro L f e hn he j hj hnd ⟨i, hij, hei, hall⟩
  have hA : ∀ t < L, e t % 4 = 3 := fun t ht =>
    stepA (f t) (f (t + 1)) (e t) (hn t (by omega)).2 (hn (t + 1) (by omega)).2 (he t ht)
  have no7 : ∀ t ≤ L, f t % 7 ≠ 0 := by
    intro t ht h0
    obtain ⟨hp, h15⟩ := hn t ht
    have h7 : 7 ∣ f t := Nat.dvd_of_mod_eq_zero h0
    have h7' := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h7
    omega
  have hF : ∀ d, i + d ≤ j → f (i + d) % 7 = f i % 7 + d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h3 : 3 ∣ e (i + d) := hall (i + d) (by omega) (by omega)
      have hs := s0 (f (i + d)) (f (i + d + 1)) (e (i + d)) (by omega) (he (i + d) (by omega))
      have hno := no7 (i + d + 1) (by omega)
      rw [← Nat.add_assoc]
      omega
  have hFj := hF (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at hFj
  have hAj := hA j hj
  have hej := he j hj
  have hfj15 := (hn j (by omega)).2
  have hj5 : f j % 7 ≤ 5 := by
    by_contra hc
    have h6 : f j % 7 = 6 := by omega
    exact no7 (j + 1) (by omega) (next7 _ _ _ hej h6)
  have hno_i := no7 i (by omega)
  have h480 : f j % 480 = 223 := by
    have h32 : 2 ^ 5 ∣ 2 ^ (e j) := pow_dvd_pow 2 (by omega)
    have h32' : 2 ^ 5 ∣ 1 + f j := by rw [hej]; exact h32.mul_right _
    norm_num at h32'
    omega
  have h240 : f i % 240 = 103 := by
    have h := he i (by omega)
    rw [hei] at h
    norm_num at h
    obtain ⟨hp, h15⟩ := hn (i + 1) (by omega)
    have hfi := (hn i (by omega)).2
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  refine ⟨by omega, h480, ⟨i, hij, by omega, hei, h240, ?_, by omega, by omega, hj5⟩, ?_⟩
  · intro t hit htj
    have h3 := hall t hit htj
    have h4 := hA t (by omega)
    omega
  · intro hjL
    have hnext := he (j + 1) hjL
    have hno2 := no7 (j + 1 + 1) (by omega)
    constructor
    · intro h12 h4
      have hs := s1 (f j) (f (j + 1)) (e j) (by omega) hej
      exact hno2 (next7 _ _ _ hnext (t1 _ _ hs h4))
    · intro h12 h2
      have hs := s2 (f j) (f (j + 1)) (e j) (by omega) hej
      exact hno2 (next7 _ _ _ hnext (t2 _ _ hs h2))
