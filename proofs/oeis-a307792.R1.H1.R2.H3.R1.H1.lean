import OMAReductions.R_oeis_a307792_R1_H1_R2_H3_R1
import Mathlib

namespace A307792Exact

private theorem small_val {p n k : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) (lo : p^k ∣ n)
    (hi : ¬p^(k+1) ∣ n) : padicValNat p n = k := by
  rw [Nat.pow_dvd_iff_le_padicValNat hp hn] at lo hi
  omega

/-- Use 9^(2d) to apply the even-exponent form of LTE for every d. -/
private theorem val_two {d : ℕ} (hd : 0 < d) :
    padicValNat 2 (81^d - 1) = 4 + padicValNat 2 d := by
  have h := padicValNat.pow_two_sub_one (by decide : 1 < 9) (by decide)
    (show 2*d ≠ 0 by positivity) (even_two_mul d)
  rw [pow_mul, show (9:ℕ)^2 = 81 by decide,
    show padicValNat 2 (9+1) = 1 by apply small_val <;> decide,
    show padicValNat 2 (9-1) = 3 by apply small_val <;> decide,
    padicValNat.mul (by decide : 2 ≠ 0) hd.ne', padicValNat.self (by decide : 1 < 2)] at h
  omega

private theorem val_five {d : ℕ} (hd : 0 < d) :
    padicValNat 5 (81^d - 1) = 1 + padicValNat 5 d := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := padicValNat.pow_sub_pow (p := 5) (by decide) (by decide : 1 < 81)
    (by decide) (by decide) hd.ne'
  rw [one_pow, show padicValNat 5 (81-1) = 1 by apply small_val <;> decide] at h
  exact h

private theorem period (k : ℕ) {d : ℕ} (hd : 0 < d) :
    1 ≡ 81^d [MOD 2*10^(k+3)] ↔ 25*10^k ∣ d := by
  have hlt : 1 < 81^d := one_lt_pow₀ (by decide) hd.ne'
  have hn := Nat.sub_ne_zero_of_lt hlt
  have hcop (a b : ℕ) : Nat.Coprime (2^a) (5^b) :=
    ((show Nat.Coprime 2 5 by decide).pow_left a).pow_right b
  have split (a b m : ℕ) : 2^a * 5^b ∣ m ↔ 2^a ∣ m ∧ 5^b ∣ m :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => (hcop a b).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have h1 : 2*10^(k+3) = 2^(k+4)*5^(k+3) := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow, pow_succ' 2 (k+3), mul_assoc]
  have h2 : 25*10^k = 2^k*5^(k+2) := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow, pow_add]
    ring
  rw [Nat.modEq_iff_dvd' hlt.le, h1, h2, split, split,
    Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hn,
    Nat.pow_dvd_iff_le_padicValNat (by decide : 5 ≠ 1) hn,
    Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hd.ne',
    Nat.pow_dvd_iff_le_padicValNat (by decide : 5 ≠ 1) hd.ne', val_two hd, val_five hd]
  omega

private def idx (a b : ℕ) := 3^(4*a+3)*7^(4*b+3)

private theorem index_mod (a b : ℕ) : idx a b ≡ 1 [MOD 10] := by
  have h3 := (show 3^4 ≡ 1 [MOD 10] by decide).pow a
  have h7 := (show 7^4 ≡ 1 [MOD 10] by decide).pow b
  rw [one_pow] at h3 h7
  unfold idx
  rw [pow_add, pow_add, pow_mul, pow_mul]
  exact ((h3.mul_right (3^3)).mul (h7.mul_right (7^3))).trans (by decide)

private theorem increasing (k b a c : ℕ) (hlt : a < c) :
    idx a b * (idx a b + 1) ≡ idx c b * (idx c b + 1) [MOD 2*10^(k+3)] ↔
    a ≡ c [MOD 25*10^k] := by
  let n := idx a b
  let m := idx c b
  let M := 2*10^(k+3)
  have lift (x : ℕ) (h : Nat.Coprime x 10) : Nat.Coprime M x := by
    apply Nat.Coprime.of_dvd_left _ (h.symm.pow_left (k+4))
    rw [pow_succ' 10 (k+3)]
    exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 10) _
  have hn : Nat.Coprime M n := lift n (Nat.coprime_of_mul_modEq_one 1
    (by rw [mul_one]; exact index_mod a b))
  have hsum : n + m + 1 ≡ 3 [MOD 10] :=
    ((index_mod a b).add (index_mod c b)).add_right 1
  have hs : Nat.Coprime M (n + m + 1) := lift _ (Nat.coprime_of_mul_modEq_one 7
    ((hsum.mul_right 7).trans (by decide)))
  have hm : m = n * 81^(c-a) := by
    unfold m n idx
    rw [show 4*c+3 = 4*a+3+4*(c-a) by omega, pow_add, pow_mul 3 4,
      show (3:ℕ)^4 = 81 by decide]
    ring
  rw [Nat.modEq_iff_dvd' hlt.le, ← period k (Nat.sub_pos_of_lt hlt)]
  constructor
  · intro h
    have he : n ≡ m [MOD M] := by
      apply Nat.ModEq.cancel_right_of_coprime hs.gcd_eq_one
      calc n * (n + m + 1) = n * (n + 1) + n*m := by ring
           _ ≡ m * (m + 1) + n*m [MOD M] := h.add_right _
           _ = m * (n + m + 1) := by ring
    rw [hm] at he
    apply Nat.ModEq.cancel_left_of_coprime hn.gcd_eq_one
    simpa only [mul_one] using he
  · intro h
    have he : n ≡ m [MOD M] := by
      rw [hm]
      simpa only [mul_one] using h.mul_left n
    exact he.mul (he.add_right 1)

end A307792Exact

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H3_R1.H1 := by
  intro k b a c
  rcases lt_trichotomy a c with h | rfl | h
  · exact A307792Exact.increasing k b a c h
  · exact ⟨fun _ => .refl _, fun _ => .refl _⟩
  · have hr := A307792Exact.increasing k b c a h
    exact ⟨fun ha => (hr.mp ha.symm).symm, fun hc => (hr.mpr hc.symm).symm⟩
