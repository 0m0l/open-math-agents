import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2
import Mathlib

-- Step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R2.H1: hypothesis H1 of reduction Erdos373.erdos_373.variants.maximal_solution.R1.H2.R2
-- Credit: @YevhenDiachenko0
-- H1 := ∀ n k x y z : ℕ, 16 < n → 2 ≤ k → k ≤ 6 →     n.descFactorial k ≠ 2 ^ x * 6 ^ y * 120 ^ z
-- Proof: n - 1 and n are consecutive 5-smooth numbers, so n - 1 is 24 or 80 (an elementary
-- congruence proof of the {2,3,5} case of Stormer theorem); the finitely many cases are then checked.

namespace OMA.E373H1

theorem pmod {x M p : ℕ} (h : x ^ p % M = 1) (n : ℕ) : x ^ n % M = x ^ (n % p) % M := by
  have h1 : (x ^ p) ^ (n / p) % M = 1 % M := by rw [Nat.pow_mod, h, one_pow]
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul]
  rw [Nat.mul_mod, h1, ← Nat.mul_mod, one_mul]

theorem ndp {q x : ℕ} (hq : q.Prime) (hx : x.Prime) (hne : q ≠ x) (k : ℕ) : ¬ q ∣ x ^ k :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hx).1 (hq.dvd_of_dvd_pow h))

theorem ndm {q A B : ℕ} (hq : q.Prime) (hA : ¬ q ∣ A) (hB : ¬ q ∣ B) : ¬ q ∣ A * B :=
  fun h => ((Nat.Prime.dvd_mul hq).1 h).elim hA hB

/-- `2^a 3^b + 1 = 5^f`: only `24 + 1 = 25` above 16. -/
theorem c3 (a b f : ℕ) (h : 2 ^ a * 3 ^ b + 1 = 5 ^ f) (h16 : 16 ≤ 2 ^ a * 3 ^ b) :
    2 ^ a * 3 ^ b = 24 := by
  have ha : a ≤ 3 := by
    by_contra ha
    have h1 : 2 ^ 4 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    have h2 : 5 ^ f % 16 = 1 := by norm_num at h1; omega
    rw [pmod (x := 5) (M := 16) (p := 4) (by norm_num) f] at h2
    have h3 : f % 4 = 0 :=
      (by decide : ∀ r < 4, 5 ^ r % 16 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 5 ^ f % 13 = 1 := by rw [pmod (x := 5) (M := 13) (p := 4) (by norm_num) f, h3] <;> norm_num
    have h5 : 13 ∣ 2 ^ a * 3 ^ b := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) a)
      (ndp (by norm_num) (by norm_num) (by norm_num) b) h5
  have hb : b ≤ 1 := by
    by_contra hb
    have h1 : 3 ^ 2 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_left (pow_dvd_pow 3 (by omega)) _
    have h2 : 5 ^ f % 9 = 1 := by norm_num at h1; omega
    rw [pmod (x := 5) (M := 9) (p := 6) (by norm_num) f] at h2
    have h3 : f % 6 = 0 :=
      (by decide : ∀ r < 6, 5 ^ r % 9 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 5 ^ f % 7 = 1 := by rw [pmod (x := 5) (M := 7) (p := 6) (by norm_num) f, h3] <;> norm_num
    have h5 : 7 ∣ 2 ^ a * 3 ^ b := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) a)
      (ndp (by norm_num) (by norm_num) (by norm_num) b) h5
  interval_cases a <;> interval_cases b <;> revert h16 <;> norm_num

/-- `5^c + 1 = 2^d 3^e` has no solution with `5^c ≥ 16`. -/
theorem c4 (c d e : ℕ) (h : 5 ^ c + 1 = 2 ^ d * 3 ^ e) (h16 : 16 ≤ 5 ^ c) : False := by
  have h54 : 5 ^ c % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  have hd : d = 1 := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d
      · have h32 : 3 ^ e % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        rw [pow_zero, one_mul] at h; omega
      · rfl
    · have h1 : 2 ^ 2 ∣ 2 ^ d * 3 ^ e := Dvd.dvd.mul_right (pow_dvd_pow 2 hd) _
      norm_num at h1; omega
  subst hd
  have he : 2 ≤ e := by
    by_contra he
    interval_cases e <;> simp only [pow_zero, pow_one, mul_one] at h <;> omega
  have h1 : 3 ^ 2 ∣ 2 ^ 1 * 3 ^ e := Dvd.dvd.mul_left (pow_dvd_pow 3 he) _
  have h2 : 5 ^ c % 9 = 8 := by norm_num at h1; omega
  rw [pmod (x := 5) (M := 9) (p := 6) (by norm_num) c] at h2
  have h3 : c % 6 = 3 :=
    (by decide : ∀ r < 6, 5 ^ r % 9 = 8 → r = 3) _ (Nat.mod_lt _ (by norm_num)) h2
  have h4 : 5 ^ c % 7 = 6 := by rw [pmod (x := 5) (M := 7) (p := 6) (by norm_num) c, h3] <;> norm_num
  have h5 : 7 ∣ 2 ^ 1 * 3 ^ e := by omega
  exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) 1)
    (ndp (by norm_num) (by norm_num) (by norm_num) e) h5

/-- `2^a 5^c + 1 = 3^e`: only `80 + 1 = 81` above 16. -/
theorem c5 (a c e : ℕ) (h : 2 ^ a * 5 ^ c + 1 = 3 ^ e) (h16 : 16 ≤ 2 ^ a * 5 ^ c) :
    2 ^ a * 5 ^ c = 80 := by
  have hc : c ≤ 1 := by
    by_contra hc
    have h1 : 5 ^ 2 ∣ 2 ^ a * 5 ^ c := Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) _
    have h2 : 3 ^ e % 25 = 1 := by norm_num at h1; omega
    rw [pmod (x := 3) (M := 25) (p := 20) (by norm_num) e] at h2
    have h3 : e % 20 = 0 :=
      (by decide : ∀ r < 20, 3 ^ r % 25 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 3 ^ e % 11 = 1 := by rw [pmod (x := 3) (M := 11) (p := 20) (by norm_num) e, h3] <;> norm_num
    have h5 : 11 ∣ 2 ^ a * 5 ^ c := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) a)
      (ndp (by norm_num) (by norm_num) (by norm_num) c) h5
  have ha : a ≤ 4 := by
    by_contra ha
    have h1 : 2 ^ 5 ∣ 2 ^ a * 5 ^ c := Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    have h2 : 3 ^ e % 32 = 1 := by norm_num at h1; omega
    rw [pmod (x := 3) (M := 32) (p := 8) (by norm_num) e] at h2
    have h3 : e % 8 = 0 :=
      (by decide : ∀ r < 8, 3 ^ r % 32 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 3 ^ e % 41 = 1 := by rw [pmod (x := 3) (M := 41) (p := 8) (by norm_num) e, h3] <;> norm_num
    have h5 : 41 ∣ 2 ^ a * 5 ^ c := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) a)
      (ndp (by norm_num) (by norm_num) (by norm_num) c) h5
  have hm : 2 ^ a * 5 ^ c ≤ 80 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right (by norm_num) hc)
  have he : e ≤ 4 := by
    by_contra he
    have : 3 ^ 5 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  interval_cases a <;> interval_cases c <;> interval_cases e <;> revert h h16 <;> norm_num

/-- `3^b + 1 = 2^d` has no solution with `3^b ≥ 16`. -/
theorem c6a (b d : ℕ) (h : 3 ^ b + 1 = 2 ^ d) (h16 : 16 ≤ 3 ^ b) : False := by
  have hd : 3 ≤ d := by
    by_contra hd
    interval_cases d <;> omega
  obtain ⟨c, hc⟩ := pow_dvd_pow 2 hd
  have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [h8] at hc
  have h2 : 3 ^ b % 8 = 7 := by omega
  have e := pmod (x := 3) (M := 8) (p := 2) (by norm_num) b
  exact (by decide : ∀ r < 2, 3 ^ r % 8 ≠ 7) _ (Nat.mod_lt _ (by norm_num)) (e.symm.trans h2)

/-- `3^b + 1 = 5^f` is impossible by parity. -/
theorem c6b (b f : ℕ) (h : 3 ^ b + 1 = 5 ^ f) : False := by
  have h32 : 3 ^ b % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h52 : 5 ^ f % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  omega

theorem c6c1 (b : ℕ) (h25 : 3 ^ b % 25 = 24) : b % 20 = 10 := by
  have e := pmod (x := 3) (M := 25) (p := 20) (by norm_num) b
  exact (by decide : ∀ r < 20, 3 ^ r % 25 = 24 → r = 10) _ (Nat.mod_lt _ (by norm_num))
    (e.symm.trans h25)

theorem c6c2 (b : ℕ) (hb : b % 20 = 10) :
    3 ^ b % 11 = 1 ∧ (3 ^ b % 41 = 9 ∨ 3 ^ b % 41 = 32) := by
  constructor
  · rw [pmod (x := 3) (M := 11) (p := 20) (by norm_num) b, hb] <;> norm_num
  · rw [pmod (x := 3) (M := 41) (p := 40) (by norm_num) b]
    have hb' : b % 40 = 10 ∨ b % 40 = 30 := by omega
    rcases hb' with hb' | hb' <;> rw [hb'] <;> norm_num

theorem c6c3 (f : ℕ) (h5 : 5 ^ f % 11 = 1) : f % 5 = 0 := by
  have e := pmod (x := 5) (M := 11) (p := 5) (by norm_num) f
  exact (by decide : ∀ s < 5, 5 ^ s % 11 = 1 → s = 0) _ (Nat.mod_lt _ (by norm_num))
    (e.symm.trans h5)

theorem c6c4 (f : ℕ) (hf : f % 5 = 0) :
    5 ^ f % 41 = 1 ∨ 5 ^ f % 41 = 9 ∨ 5 ^ f % 41 = 40 ∨ 5 ^ f % 41 = 32 := by
  rw [pmod (x := 5) (M := 41) (p := 20) (by norm_num) f]
  have hf' : f % 20 = 0 ∨ f % 20 = 5 ∨ f % 20 = 10 ∨ f % 20 = 15 := by omega
  rcases hf' with hf' | hf' | hf' | hf' <;> rw [hf'] <;> norm_num

theorem c6c5 (b f : ℕ) (h : 3 ^ b + 1 = 2 * 5 ^ f) (h11 : 3 ^ b % 11 = 1) : 5 ^ f % 11 = 1 := by
  omega

theorem c6c6 (b f : ℕ) (h : 3 ^ b + 1 = 2 * 5 ^ f) (k3 : 3 ^ b % 41 = 9 ∨ 3 ^ b % 41 = 32)
    (k5 : 5 ^ f % 41 = 1 ∨ 5 ^ f % 41 = 9 ∨ 5 ^ f % 41 = 40 ∨ 5 ^ f % 41 = 32) : False := by
  have e1 : (3 ^ b + 1) % 41 = (2 * 5 ^ f) % 41 := by rw [h]
  rw [Nat.add_mod, Nat.mul_mod] at e1
  rcases k3 with k3 | k3 <;> rcases k5 with k5 | k5 | k5 | k5 <;> rw [k3, k5] at e1 <;>
    norm_num at e1

/-- `3^b + 1 = 2 * 5^f` has no solution with `3^b ≥ 16` (moduli 25, 11, 41). -/
theorem c6c (b f : ℕ) (h : 3 ^ b + 1 = 2 * 5 ^ f) (h16 : 16 ≤ 3 ^ b) : False := by
  have hf2 : 2 ≤ f := by
    by_contra hf2
    interval_cases f <;> omega
  have h25 : 3 ^ b % 25 = 24 := by
    obtain ⟨c, hc⟩ := pow_dvd_pow 5 hf2
    have h52 : (5 : ℕ) ^ 2 = 25 := by norm_num
    rw [h52] at hc
    rw [hc] at h
    omega
  obtain ⟨h11, k3⟩ := c6c2 b (c6c1 b h25)
  exact c6c6 b f h k3 (c6c4 f (c6c3 f (c6c5 b f h h11)))

/-- `3^b + 1 = 2^d 5^f` is impossible for `d ≥ 2`, `f ≥ 1` (moduli 4 and 5). -/
theorem c6d (b d f : ℕ) (hd : 2 ≤ d) (hf : 0 < f) (h : 3 ^ b + 1 = 2 ^ d * 5 ^ f) : False := by
  have h4 : 2 ^ 2 ∣ 2 ^ d * 5 ^ f := Dvd.dvd.mul_right (pow_dvd_pow 2 hd) _
  have h5 : 5 ∣ 2 ^ d * 5 ^ f := Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _
  obtain ⟨u, hu⟩ := h4
  obtain ⟨v, hv⟩ := h5
  have k1 : b % 2 = 1 := by
    have h34 : 3 ^ b % 4 = 3 := by omega
    have e := pmod (x := 3) (M := 4) (p := 2) (by norm_num) b
    exact (by decide : ∀ r < 2, 3 ^ r % 4 = 3 → r = 1) _ (Nat.mod_lt _ (by norm_num))
      (e.symm.trans h34)
  have k2 : b % 4 = 2 := by
    have h35 : 3 ^ b % 5 = 4 := by omega
    have e := pmod (x := 3) (M := 5) (p := 4) (by norm_num) b
    exact (by decide : ∀ r < 4, 3 ^ r % 5 = 4 → r = 2) _ (Nat.mod_lt _ (by norm_num))
      (e.symm.trans h35)
  omega

/-- `3^b + 1 = 2^d 5^f` has no solution with `3^b ≥ 16`. -/
theorem c6 (b d f : ℕ) (h : 3 ^ b + 1 = 2 ^ d * 5 ^ f) (h16 : 16 ≤ 3 ^ b) : False := by
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    exact c6a b d (by omega) h16
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exact c6b b f (by omega)
    · exact c6c b f (by omega) h16
  · exact c6d b d f hd hf h

/-- `3^b 5^c + 1 = 2^d` has no solution with `3^b 5^c ≥ 16`. -/
theorem c7 (b c d : ℕ) (h : 3 ^ b * 5 ^ c + 1 = 2 ^ d) (h16 : 16 ≤ 3 ^ b * 5 ^ c) : False := by
  have hb : b ≤ 1 := by
    by_contra hb
    have h1 : 3 ^ 2 ∣ 3 ^ b * 5 ^ c := Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _
    have h2 : 2 ^ d % 9 = 1 := by norm_num at h1; omega
    rw [pmod (x := 2) (M := 9) (p := 6) (by norm_num) d] at h2
    have h3 : d % 6 = 0 :=
      (by decide : ∀ r < 6, 2 ^ r % 9 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 2 ^ d % 7 = 1 := by rw [pmod (x := 2) (M := 7) (p := 6) (by norm_num) d, h3] <;> norm_num
    have h5 : 7 ∣ 3 ^ b * 5 ^ c := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) b)
      (ndp (by norm_num) (by norm_num) (by norm_num) c) h5
  have hc : c ≤ 1 := by
    by_contra hc
    have h1 : 5 ^ 2 ∣ 3 ^ b * 5 ^ c := Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) _
    have h2 : 2 ^ d % 25 = 1 := by norm_num at h1; omega
    rw [pmod (x := 2) (M := 25) (p := 20) (by norm_num) d] at h2
    have h3 : d % 20 = 0 :=
      (by decide : ∀ r < 20, 2 ^ r % 25 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 2 ^ d % 11 = 1 := by rw [pmod (x := 2) (M := 11) (p := 20) (by norm_num) d, h3] <;> norm_num
    have h5 : 11 ∣ 3 ^ b * 5 ^ c := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) b)
      (ndp (by norm_num) (by norm_num) (by norm_num) c) h5
  interval_cases b <;> interval_cases c <;> norm_num at h16

/-- `2^a + 1 = 3^e 5^f` has no solution with `2^a ≥ 16`. -/
theorem c8 (a e f : ℕ) (h : 2 ^ a + 1 = 3 ^ e * 5 ^ f) (h16 : 16 ≤ 2 ^ a) : False := by
  have ha : 4 ≤ a := by
    by_contra ha
    interval_cases a <;> norm_num at h16
  have h1 : 2 ^ 4 ∣ 2 ^ a := pow_dvd_pow 2 ha
  norm_num at h1
  rcases Nat.lt_or_ge f 2 with hf | hf
  · have e1 := pmod (x := 3) (M := 16) (p := 4) (by norm_num) e
    interval_cases f
    · rw [pow_zero, mul_one] at h
      have h2 : 3 ^ e % 16 = 1 := by omega
      rw [e1] at h2
      have h3 : e % 4 = 0 :=
        (by decide : ∀ r < 4, 3 ^ r % 16 = 1 → r = 0) _ (Nat.mod_lt _ (by norm_num)) h2
      have h4 : 3 ^ e % 5 = 1 := by rw [pmod (x := 3) (M := 5) (p := 4) (by norm_num) e, h3] <;> norm_num
      have h5 : 5 ∣ 2 ^ a := by omega
      exact ndp (by norm_num) (by norm_num) (by norm_num) a h5
    · rw [pow_one] at h
      have key := (by decide : ∀ r < 4, (3 ^ r * 5) % 16 ≠ 1) (e % 4) (Nat.mod_lt _ (by norm_num))
      omega
  · have h25 : 5 ^ 2 ∣ 3 ^ e * 5 ^ f := Dvd.dvd.mul_left (pow_dvd_pow 5 hf) _
    norm_num at h25
    have h2 : 2 ^ a % 25 = 24 := by omega
    rw [pmod (x := 2) (M := 25) (p := 20) (by norm_num) a] at h2
    have h3 : a % 20 = 10 :=
      (by decide : ∀ r < 20, 2 ^ r % 25 = 24 → r = 10) _ (Nat.mod_lt _ (by norm_num)) h2
    have h4 : 2 ^ a % 41 = 40 := by rw [pmod (x := 2) (M := 41) (p := 20) (by norm_num) a, h3] <;> norm_num
    have h5 : 41 ∣ 3 ^ e * 5 ^ f := by omega
    exact ndm (by norm_num) (ndp (by norm_num) (by norm_num) (by norm_num) e)
      (ndp (by norm_num) (by norm_num) (by norm_num) f) h5

end OMA.E373H1

namespace OMA.E373H1

theorem noboth {X Y q : ℕ} (h : X + 1 = Y) (hq : 2 ≤ q) (hX : q ∣ X) (hY : q ∣ Y) : False := by
  rw [← h] at hY
  have h1 : q ∣ 1 := (Nat.dvd_add_right hX).1 hY
  have := Nat.le_of_dvd one_pos h1
  omega

/-- Consecutive `5`-smooth numbers `m, m + 1` with `m ≥ 16`: only `m = 24` and `m = 80`. -/
theorem cons (a b c d e f : ℕ) (h : 2 ^ a * 3 ^ b * 5 ^ c + 1 = 2 ^ d * 3 ^ e * 5 ^ f)
    (h16 : 16 ≤ 2 ^ a * 3 ^ b * 5 ^ c) :
    2 ^ a * 3 ^ b * 5 ^ c = 24 ∨ 2 ^ a * 3 ^ b * 5 ^ c = 80 := by
  have h2 : a = 0 ∨ d = 0 := by
    by_contra hc
    push_neg at hc
    exact noboth h (le_refl 2) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 hc.1) _) _)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 hc.2) _) _)
  have h3 : b = 0 ∨ e = 0 := by
    by_contra hc
    push_neg at hc
    exact noboth h (by norm_num) (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 hc.1) _) _)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 hc.2) _) _)
  have h5 : c = 0 ∨ f = 0 := by
    by_contra hc
    push_neg at hc
    exact noboth h (by norm_num) (Dvd.dvd.mul_left (dvd_pow_self 5 hc.1) _)
      (Dvd.dvd.mul_left (dvd_pow_self 5 hc.2) _)
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;>
    simp only [pow_zero, mul_one, one_mul] at h h16 ⊢
  · omega
  · exact (c4 _ _ _ h h16).elim
  · exact (c6 _ _ _ h h16).elim
  · exact (c7 _ _ _ h h16).elim
  · exact (c8 _ _ _ h h16).elim
  · exact Or.inr (c5 _ _ _ h h16)
  · exact Or.inl (c3 _ _ _ h h16)
  · omega

theorem smooth_form {m : ℕ} (hm : m ≠ 0) (h : ∀ p, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 5) :
    ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c := by
  obtain ⟨a, m1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 2 (by norm_num)
  have hm1 : m1 ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨b, m2, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm1 3 (by norm_num)
  have hm2 : m2 ≠ 0 := by rintro rfl; simp at hm1
  obtain ⟨c, m3, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm2 5 (by norm_num)
  refine ⟨a, b, c, ?_⟩
  suffices hm3 : m3 = 1 by subst hm3; ring
  by_contra h1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have hpm : p ∣ 2 ^ a * (3 ^ b * (5 ^ c * m3)) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpd _) _) _
  rcases h p hp hpm with rfl | rfl | rfl
  · exact h2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpd _) _)
  · exact h3 (Dvd.dvd.mul_left hpd _)
  · exact h5 hpd

theorem rhs_primes {p x y z : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ x * 6 ^ y * 120 ^ z) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have h120 : p ∣ 2 ^ 3 * 3 * 5 := by
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact dvd_trans (hp.dvd_of_dvd_pow h) (by norm_num)
      · exact dvd_trans (hp.dvd_of_dvd_pow h) (by norm_num)
    · exact dvd_trans (hp.dvd_of_dvd_pow h) (by norm_num)
  rcases (Nat.Prime.dvd_mul hp).1 h120 with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h))

theorem dfdvd (n i : ℕ) : ∀ j, i ≤ j → n.descFactorial i ∣ n.descFactorial j := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => rw [Nat.descFactorial_succ]; exact Dvd.dvd.mul_left ih _

theorem pow_le_rhs (x y z : ℕ) : 2 ^ x ≤ 2 ^ x * 6 ^ y * 120 ^ z ∧
    6 ^ y ≤ 2 ^ x * 6 ^ y * 120 ^ z ∧ 120 ^ z ≤ 2 ^ x * 6 ^ y * 120 ^ z := by
  have h2 : 0 < 2 ^ x := by positivity
  have h6 : 0 < 6 ^ y := by positivity
  have h1 : 0 < 120 ^ z := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 2 ^ x ≤ 2 ^ x * 6 ^ y := Nat.le_mul_of_pos_right _ h6
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  · calc 6 ^ y ≤ 2 ^ x * 6 ^ y := Nat.le_mul_of_pos_left _ h2
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h2 h6)

theorem ne600 (x y z : ℕ) : 2 ^ x * 6 ^ y * 120 ^ z ≠ 600 := by
  intro h
  obtain ⟨b1, b2, b3⟩ := pow_le_rhs x y z
  rw [h] at b1 b2 b3
  have hx : x < 10 := by
    by_contra hx
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 10 ≤ x by omega)
    norm_num at this; omega
  have hy : y < 4 := by
    by_contra hy
    have := Nat.pow_le_pow_right (show 0 < 6 by norm_num) (show 4 ≤ y by omega)
    norm_num at this; omega
  have hz : z < 2 := by
    by_contra hz
    have := Nat.pow_le_pow_right (show 0 < 120 by norm_num) (show 2 ≤ z by omega)
    norm_num at this; omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h

theorem ne6480 (x y z : ℕ) : 2 ^ x * 6 ^ y * 120 ^ z ≠ 6480 := by
  intro h
  obtain ⟨b1, b2, b3⟩ := pow_le_rhs x y z
  rw [h] at b1 b2 b3
  have hx : x < 13 := by
    by_contra hx
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 13 ≤ x by omega)
    norm_num at this; omega
  have hy : y < 5 := by
    by_contra hy
    have := Nat.pow_le_pow_right (show 0 < 6 by norm_num) (show 5 ≤ y by omega)
    norm_num at this; omega
  have hz : z < 2 := by
    by_contra hz
    have := Nat.pow_le_pow_right (show 0 < 120 by norm_num) (show 2 ≤ z by omega)
    norm_num at this; omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h

end OMA.E373H1

open OMA.E373H1 in
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2.H1 := by
  intro n k x y z hn hk2 hk6 heq
  have hdf2 : n.descFactorial 2 = n * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  have hdvd : n * (n - 1) ∣ 2 ^ x * 6 ^ y * 120 ^ z := by
    rw [← heq, ← hdf2]; exact dfdvd n 2 k hk2
  have hs1 : ∀ p, p.Prime → p ∣ n - 1 → p = 2 ∨ p = 3 ∨ p = 5 := fun p hp hd =>
    rhs_primes hp (dvd_trans (dvd_trans hd (dvd_mul_left (n - 1) n)) hdvd)
  have hs0 : ∀ p, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 := fun p hp hd =>
    rhs_primes hp (dvd_trans (dvd_trans hd (dvd_mul_right n (n - 1))) hdvd)
  obtain ⟨a, b, c, hA⟩ := smooth_form (m := n - 1) (by omega) hs1
  obtain ⟨d, e, f, hB⟩ := smooth_form (m := n) (by omega) hs0
  have key := cons a b c d e f (by rw [← hA, ← hB]; omega) (by rw [← hA]; omega)
  rw [← hA] at key
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have hk : k = 2 := by omega
    subst hk
    rw [hdf2] at heq
    rcases key with h1 | h1
    · have hn' : n = 25 := by omega
      subst hn'
      exact ne600 x y z (by rw [← heq])
    · have hn' : n = 81 := by omega
      subst hn'
      exact ne6480 x y z (by rw [← heq])
  · have h3 : n.descFactorial 3 ∣ 2 ^ x * 6 ^ y * 120 ^ z := heq ▸ dfdvd n 3 k hk3
    rcases key with h1 | h1
    · have hn' : n = 25 := by omega
      subst hn'
      have h23 : 23 ∣ 2 ^ x * 6 ^ y * 120 ^ z := dvd_trans (by decide) h3
      rcases rhs_primes (by norm_num) h23 with h | h | h <;> norm_num at h
    · have hn' : n = 81 := by omega
      subst hn'
      have h79 : 79 ∣ 2 ^ x * 6 ^ y * 120 ^ z := dvd_trans (by decide) h3
      rcases rhs_primes (by norm_num) h79 with h | h | h <;> norm_num at h
