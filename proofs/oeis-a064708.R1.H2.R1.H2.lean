import OMAReductions.R_oeis_a064708_R1_H2_R1

-- Step oeis-a064708.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a064708.R1.H2.R1
-- Credit: @kent234535
namespace OMA.SmoothOddPower

private def oddQuot (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => oddQuot p k + (p - 1) * p ^ (2 * k + 1)

private theorem oddQuot_factor {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p + 1) * oddQuot p k = p ^ (2 * k + 1) + 1 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction k with
  | zero => simp [oddQuot]
  | succ k ih =>
      rw [oddQuot, Nat.mul_add, ih, ← Nat.mul_assoc]
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring

private theorem oddQuot_parity {p : ℕ} (hp : p ≡ 1 [MOD 2]) (k : ℕ) :
    oddQuot p k ≡ 1 [MOD 2] := by
  have hsub : p - 1 ≡ 0 [MOD 2] := by
    change p % 2 = 1 % 2 at hp
    change (p - 1) % 2 = 0 % 2
    omega
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [oddQuot]
      simpa only [zero_mul, add_zero] using
        ih.add (hsub.mul (Nat.ModEq.refl (p ^ (2 * k + 1))))

private theorem oddQuot_mod_three {p : ℕ} (hp : p ≡ 2 [MOD 3]) (k : ℕ) :
    oddQuot p k ≡ 2 * k + 1 [MOD 3] := by
  have hsub : p - 1 ≡ 1 [MOD 3] := by
    change p % 3 = 2 % 3 at hp
    change (p - 1) % 3 = 1 % 3
    omega
  have hp2 : p ^ 2 ≡ 1 [MOD 3] := (hp.pow 2).trans (by decide)
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [oddQuot]
      have hpow : p ^ (2 * k + 1) ≡ 2 [MOD 3] := by
        rw [pow_add, pow_mul, pow_one]
        simpa only [one_pow, one_mul] using (hp2.pow k).mul hp
      have h := ih.add (hsub.mul hpow)
      convert h using 1; omega

private theorem three_dvd_of_odd_smooth_divisor {a b d : ℕ}
    (hd : d ∣ 2 ^ a * 3 ^ b) (hgt : 1 < d) (hodd : ¬ 2 ∣ d) : 3 ∣ d := by
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have h := hq.dvd_mul.mp (hqd.trans hd)
  rcases h with h | h
  · have h2 : q = 2 := (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    exact False.elim (hodd (h2 ▸ hqd))
  · have h3 : q = 3 := (Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    exact h3 ▸ hqd

private theorem no_odd_power_smooth {p e a b : ℕ}
    (hp : p % 24 = 23) (he : e % 2 = 1) (he3 : 3 ≤ e)
    (h : p ^ e + 1 ∣ 2 ^ a * 3 ^ b) : False := by
  have hp23 : 23 ≤ p := by omega
  have hp2 : p ≡ 1 [MOD 2] := by change p % 2 = 1 % 2; omega
  have hp3 : p ≡ 2 [MOD 3] := by change p % 3 = 2 % 3; omega
  let k := e / 2
  have hek : e = 2 * k + 1 := by dsimp [k]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hQ : oddQuot p k ∣ 2 ^ a * 3 ^ b := by
    refine Dvd.dvd.trans ?_ h
    rw [hek, ← oddQuot_factor (by omega : 0 < p) k]
    exact dvd_mul_left _ _
  have hQodd : ¬ 2 ∣ oddQuot p k := by
    have hm := oddQuot_parity hp2 k
    change oddQuot p k % 2 = 1 % 2 at hm
    omega
  have hQgt : 1 < oddQuot p k := by
    have hpow : p < p ^ (2*k+1) := by
      simpa only [pow_one] using
        Nat.pow_lt_pow_right (show 1 < p by omega) (show 1 < 2*k+1 by omega)
    by_contra! hle
    have hm := Nat.mul_le_mul_left (p+1) hle
    rw [oddQuot_factor (by omega : 0 < p) k, mul_one] at hm
    omega
  have h3Q := three_dvd_of_odd_smooth_divisor hQ hQgt hQodd
  have he3dvd : 3 ∣ e := by
    have hm := oddQuot_mod_three hp3 k
    change oddQuot p k % 3 = (2 * k + 1) % 3 at hm
    omega
  obtain ⟨f, hef⟩ := he3dvd
  have hf : 0 < f := by omega
  have hfo : f % 2 = 1 := by omega
  let x := p ^ f
  have hx : 23 ≤ x := by
    have hy := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ f by omega)
    simp only [pow_one] at hy
    exact hp23.trans hy
  have hx2 : x ≡ 1 [MOD 2] := by
    simpa only [one_pow] using hp2.pow f
  have hx3 : x ≡ 2 [MOD 3] := by
    have hp32 : p ^ 2 ≡ 1 [MOD 3] := (hp3.pow 2).trans (by decide)
    have hpow := (hp32.pow (f / 2)).mul hp3
    have heq : f = 2 * (f / 2) + 1 := by omega
    dsimp only [x]
    rw [heq,pow_add,pow_mul,pow_one]
    simpa only [one_pow,one_mul] using hpow
  let r := oddQuot x 1
  have hrval : r = 1 + (x - 1) * x := by
    change 1 + (x - 1) * x ^ (2 * 0 + 1) = _
    rw [show 2 * 0 + 1 = 1 by decide, pow_one]
  have hrgt : 3 < r := by
    rw [hrval]
    have hxmul := Nat.le_mul_of_pos_right (x-1) (show 0 < x by omega)
    omega
  have hrd : r ∣ 2 ^ a * 3 ^ b := by
    refine Dvd.dvd.trans ?_ h
    rw [hef, Nat.mul_comm 3 f, pow_mul,
      ← show (x + 1) * r = x ^ 3 + 1 from oddQuot_factor (by omega : 0 < x) 1]
    exact dvd_mul_left _ _
  have hrodd : ¬ 2 ∣ r := by
    have hm := oddQuot_parity hx2 1
    change r % 2 = 1 % 2 at hm
    omega
  have hr9 : ¬ 9 ∣ r := by
    change x % 3 = 2 % 3 at hx3
    have h3 : 3 ∣ x+1 := by omega
    have hs : 9 ∣ (x+1)^2 := by
      obtain ⟨j,hj⟩ := h3
      use j^2
      rw [hj]
      ring
    have hrx : (x+1)^2 = r+3*x := by
      have hexpand : (x-1)*x + x = x*x := by
        calc
          (x-1)*x + x = (x-1)*x + 1*x := by rw [one_mul]
          _ = (x-1+1)*x := by rw [add_mul]
          _ = x*x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)]
      calc
        (x+1)^2 = x*x+2*x+1 := by ring
        _ = ((x-1)*x+x)+2*x+1 := by rw [hexpand]
        _ = r+3*x := by
          rw [hrval]
          omega
    rw [hrx] at hs
    omega
  obtain ⟨s,hs⟩ := three_dvd_of_odd_smooth_divisor hrd (by omega) hrodd
  have hsd : s ∣ 2 ^ a * 3 ^ b := (by rw [hs]; exact dvd_mul_left _ _ : s ∣ r).trans hrd
  have hsodd : ¬ 2 ∣ s := by
    intro h2
    exact hrodd (h2.trans (by rw [hs]; exact dvd_mul_left _ _))
  obtain ⟨t,ht⟩ := three_dvd_of_odd_smooth_divisor hsd (by omega) hsodd
  apply hr9
  use t
  omega

theorem no_odd_power_smooth_mul {p e a b c : ℕ}
    (hp : p % 24 = 23) (he : e % 2 = 1) (he3 : 3 ≤ e)
    (h : 2 ^ a * 3 ^ b = c * p ^ e + c) : False := by
  apply no_odd_power_smooth hp he he3
  rw [h, show c * p ^ e + c = c * (p ^ e + 1) by rw [mul_add,mul_one]]
  exact dvd_mul_left _ _

end OMA.SmoothOddPower
theorem OMA.solution : OMA.R_oeis_a064708_R1_H2_R1.H2 := by
  intro a b p q r e f g _ _ _ _ _ hp hq hr he hf hg big ep eq er
  rcases big with he3 | hf3 | hg3
  · exact (OMA.SmoothOddPower.no_odd_power_smooth_mul hp he he3 ep).elim
  · exact (OMA.SmoothOddPower.no_odd_power_smooth_mul hq hf hf3 eq).elim
  · exact (OMA.SmoothOddPower.no_odd_power_smooth_mul hr hg hg3 er).elim
