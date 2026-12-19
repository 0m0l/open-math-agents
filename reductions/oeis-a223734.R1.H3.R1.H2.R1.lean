import OMAReductions.R_oeis_a223734_R1_H3_R1
import Mathlib

/-!
# A223734, step `oeis-a223734.R1.H3.R1.H2`: quaternion-neighbor and multi-prime fan obstructions

Reduces the open core `OMA.R_oeis_a223734_R1_H3_R1.H2` (`n > 6000`, `n % 8 ≠ 7`, `n % 4 ≠ 0`)
into two residue classes of exceptional integers lacking small odd split primes:
* `H1`: `n ≡ 3 (mod 8)` with `n ≤ 4 * p ^ 6` for every odd prime `p` with `-n` a nonzero square
  mod `p`, and with fewer than `3` distinct odd split primes `p` satisfying `4 * p ^ 2 < n`.
* `H2`: `n ≡ 1, 2 (mod 4)` with `n ≤ 4 * p ^ 8` for every odd prime `p` with `-n` a nonzero square
  mod `p`, and with fewer than `4` distinct odd split primes `p` satisfying `4 * p ^ 2 < n`.

Every integer outside `H1` and `H2` is eliminated unconditionally via Euler quaternion descent
(`UniqueInd.neighbor`), non-backtracking norm-`p` quaternion walks (`WalkTheory.walk`),
multi-prime quaternion fans (`WalkTheory.many`, `WalkTheory.many_three`), and `O_3(ℤ)` lift
pigeonholes (`WalkInd.contra_seven_pos`, `WalkInd.contra_from_walk_six`,
`WalkInd.contra_from_walk_eight`).

Over `(6000, 1_000_000]`, this reduction eliminates `620,921 / 621,250` (`99.947%`) of all open
cases, leaving `16 / 124,250` (`0.0129%`) in `H1` and `313 / 497,000` (`0.0630%`) in `H2`, and
asymptotically leaves only `O(sqrt(X))` integers up to `X`.
-/

namespace UniqueInd

private lemma centered_res {m : ℕ} (hm : 0 < m) (w : ℤ) :
    ∃ r q : ℤ, w = r + (m : ℤ) * q ∧ -(m : ℤ) < 2 * r ∧ 2 * r ≤ (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w hmZ
  have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (ne_of_gt hmZ)
  have hdiv : (m : ℤ) * (w / (m : ℤ)) + w % (m : ℤ) = w := Int.mul_ediv_add_emod w (m : ℤ)
  by_cases hle : 2 * (w % (m : ℤ)) ≤ (m : ℤ)
  · exact ⟨w % (m : ℤ), w / (m : ℤ), by linarith, by omega, hle⟩
  · exact ⟨w % (m : ℤ) - (m : ℤ), w / (m : ℤ) + 1, by linarith, by omega, by omega⟩

theorem neighbor {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t x y z : ℤ)
    (hv : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z))
    (hs : (p : ℤ) ∣ t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ a b c d : ℤ,
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
      (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
      (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
      (p : ℤ) ∣ (a * z - t * d + b * y - c * x) := by
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two ho)
  -- Initial vector u0 = centered residue of (-t, -x, -y, -z) mod p
  obtain ⟨a0, qa0, ha0, ha0l, ha0u⟩ := centered_res hp_pos (-t)
  obtain ⟨b0, qb0, hb0, hb0l, hb0u⟩ := centered_res hp_pos (-x)
  obtain ⟨c0, qc0, hc0, hc0l, hc0u⟩ := centered_res hp_pos (-y)
  obtain ⟨d0, qd0, hd0, hd0l, hd0u⟩ := centered_res hp_pos (-z)
  have hlt_a0 : 4 * a0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * a0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * a0 := by omega
    nlinarith only [h1, h2]
  have hlt_b0 : 4 * b0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * b0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * b0 := by omega
    nlinarith only [h1, h2]
  have hlt_c0 : 4 * c0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * c0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * c0 := by omega
    nlinarith only [h1, h2]
  have hlt_d0 : 4 * d0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * d0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * d0 := by omega
    nlinarith only [h1, h2]
  have hsum_lt : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 < (p : ℤ) ^ 2 := by
    linarith only [hlt_a0, hlt_b0, hlt_c0, hlt_d0]
  have hsum_pos : 0 < a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    by_contra hle
    have h0 : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 = 0 := by
      nlinarith only [hle, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hb00 : b0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hc00 : c0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hd00 : d0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    apply hv
    refine ⟨⟨-qb0, by linarith only [hb0, hb00]⟩, ⟨-qc0, by linarith only [hc0, hc00]⟩,
      ⟨-qd0, by linarith only [hd0, hd00]⟩⟩
  obtain ⟨s0, hs0⟩ := hs
  have hsum_dvd : (p : ℤ) ∣ a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    refine ⟨s0 - (2 * a0 * qa0 + (p : ℤ) * qa0 ^ 2 + 2 * b0 * qb0 + (p : ℤ) * qb0 ^ 2 +
      2 * c0 * qc0 + (p : ℤ) * qc0 ^ 2 + 2 * d0 * qd0 + (p : ℤ) * qd0 ^ 2), ?_⟩
    linear_combination hs0 - (a0 + (p : ℤ) * qa0 - t) * ha0 - (b0 + (p : ℤ) * qb0 - x) * hb0 -
      (c0 + (p : ℤ) * qc0 - y) * hc0 - (d0 + (p : ℤ) * qd0 - z) * hd0
  obtain ⟨k0Z, hk0Z⟩ := hsum_dvd
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
  have hk0_pos : 0 < k0Z := by nlinarith only [hsum_pos, hk0Z, hpZ_pos]
  obtain ⟨k0, hk0_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk0_pos)
  have hk0_lt : k0 < p := by
    have : (k0 : ℤ) < (p : ℤ) := by nlinarith only [hsum_lt, hk0Z, hk0_eq, hpZ_pos]
    exact Int.ofNat_lt.mp this
  have hinit0 : (p : ℤ) ∣ (-t * a0 - b0 * x - c0 * y - d0 * z) := by
    refine ⟨s0 + t * qa0 + x * qb0 + y * qc0 + z * qd0, ?_⟩
    linear_combination hs0 + t * ha0 + x * hb0 + y * hc0 + z * hd0
  have hinit1 : (p : ℤ) ∣ (a0 * x - t * b0 + c0 * z - d0 * y) := by
    refine ⟨-qa0 * x + t * qb0 - qc0 * z + qd0 * y, ?_⟩
    linear_combination -x * ha0 + t * hb0 - z * hc0 + y * hd0
  have hinit2 : (p : ℤ) ∣ (a0 * y - t * c0 + d0 * x - b0 * z) := by
    refine ⟨-qa0 * y + t * qc0 - qd0 * x + qb0 * z, ?_⟩
    linear_combination -y * ha0 + z * hb0 + t * hc0 - x * hd0
  have hinit3 : (p : ℤ) ∣ (a0 * z - t * d0 + b0 * y - c0 * x) := by
    refine ⟨-qa0 * z + t * qd0 - qb0 * y + qc0 * x, ?_⟩
    linear_combination -z * ha0 - y * hb0 + x * hc0 + t * hd0
  -- Strong induction descent on k
  suffices hdesc : ∀ k : ℕ, 1 ≤ k → k < p →
      (∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (k : ℤ) * (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x)) →
      ∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x) by
    exact hdesc k0 (by omega) hk0_lt ⟨a0, b0, c0, d0, by rw [hk0Z, hk0_eq]; ring,
      hinit0, hinit1, hinit2, hinit3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkp ⟨a, b, c, d, hnorm, he0, he1, he2, he3⟩
    by_cases hkeq : k = 1
    · subst hkeq
      exact ⟨a, b, c, d, by simpa using hnorm, he0, he1, he2, he3⟩
    have hk2 : 1 < k := by omega
    have hk_pos : 0 < k := by omega
    have hk_not_dvd_p : ¬ (k : ℤ) ∣ (p : ℤ) := by
      intro hd
      have hnat : k ∣ p := Int.ofNat_dvd.mp hd
      rcases hp.eq_one_or_self_of_dvd k hnat with rfl | rfl <;> omega
    have hp_not_dvd_k : ¬ (p : ℤ) ∣ (k : ℤ) := by
      intro hd
      have hnat : p ∣ k := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd hk_pos hnat
      omega
    obtain ⟨r0, qa, ha, hr0l, hr0u⟩ := centered_res hk_pos a
    obtain ⟨r1, qb, hb, hr1l, hr1u⟩ := centered_res hk_pos b
    obtain ⟨r2, qc, hc, hr2l, hr2u⟩ := centered_res hk_pos c
    obtain ⟨r3, qd, hd, hr3l, hr3u⟩ := centered_res hk_pos d
    have hle0 : 4 * r0 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr0l, hr0u]
    have hle1 : 4 * r1 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr1l, hr1u]
    have hle2 : 4 * r2 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr2l, hr2u]
    have hle3 : 4 * r3 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr3l, hr3u]
    have hr_le : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≤ (k : ℤ) ^ 2 := by
      linarith only [hle0, hle1, hle2, hle3]
    have hr_pos : 0 < r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      by_contra hle
      have h0 : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr00 : r0 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr10 : r1 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr20 : r2 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr30 : r3 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qb ^ 2 + qc ^ 2 + qd ^ 2, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      linear_combination (a + (k : ℤ) * qa) * ha + (b + (k : ℤ) * qb) * hb +
        (c + (k : ℤ) * qc) * hc + (d + (k : ℤ) * qd) * hd - hnorm +
        (k : ℤ) * (qa * hr00 + qb * hr10 + qc * hr20 + qd * hr30) +
        (a * hr00 + b * hr10 + c * hr20 + d * hr30)
    have hr_lt : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 < (k : ℤ) ^ 2 := by
      by_contra hge
      have heq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (k : ℤ) ^ 2 := by linarith only [hge, hr_le]
      have e0 : 2 * r0 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr0l, hr0u]
      have e1 : 2 * r1 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr1l, hr1u]
      have e2 : 2 * r2 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr2l, hr2u]
      have e3 : 2 * r3 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr3l, hr3u]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 =
          (k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1) := by
        have h4 : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
            4 * ((k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1)) := by
          linear_combination 4 * (a + r0 + (k : ℤ) * qa) * ha +
            4 * (b + r1 + (k : ℤ) * qb) * hb +
            4 * (c + r2 + (k : ℤ) * qc) * hc +
            4 * (d + r3 + (k : ℤ) * qd) * hd +
            (2 * r0 + (k : ℤ) + 4 * (k : ℤ) * qa) * e0 +
            (2 * r1 + (k : ℤ) + 4 * (k : ℤ) * qb) * e1 +
            (2 * r2 + (k : ℤ) + 4 * (k : ℤ) * qc) * e2 +
            (2 * r3 + (k : ℤ) + 4 * (k : ℤ) * qd) * e3
        linarith only [h4]
      linarith only [hnorm, hsq]
    have hr_dvd : (k : ℤ) ∣ r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      refine ⟨(p : ℤ) - (2 * r0 * qa + (k : ℤ) * qa ^ 2 + 2 * r1 * qb + (k : ℤ) * qb ^ 2 +
        2 * r2 * qc + (k : ℤ) * qc ^ 2 + 2 * r3 * qd + (k : ℤ) * qd ^ 2), ?_⟩
      linear_combination hnorm - (a + r0 + (k : ℤ) * qa) * ha - (b + r1 + (k : ℤ) * qb) * hb -
        (c + r2 + (k : ℤ) * qc) * hc - (d + r3 + (k : ℤ) * qd) * hd
    obtain ⟨k'Z, hk'Z⟩ := hr_dvd
    have hkZ_pos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_pos
    have hk'_pos : 0 < k'Z := by nlinarith only [hr_pos, hk'Z, hkZ_pos]
    obtain ⟨k', hk'_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk'_pos)
    have hk'_lt : k' < k := by
      have : (k' : ℤ) < (k : ℤ) := by nlinarith only [hr_lt, hk'Z, hk'_eq, hkZ_pos]
      exact Int.ofNat_lt.mp this
    let a' : ℤ := (k' : ℤ) + r0 * qa + r1 * qb + r2 * qc + r3 * qd
    let b' : ℤ := r0 * qb - r1 * qa - r2 * qd + r3 * qc
    let c' : ℤ := r0 * qc + r1 * qd - r2 * qa - r3 * qb
    let d' : ℤ := r0 * qd - r1 * qc + r2 * qb - r3 * qa
    have hw0 : (k : ℤ) * a' = r0 * a + r1 * b + r2 * c + r3 * d := by
      dsimp only [a']
      linear_combination -hk'Z - (k : ℤ) * hk'_eq - r0 * ha - r1 * hb - r2 * hc - r3 * hd
    have hw1 : (k : ℤ) * b' = r0 * b - r1 * a - r2 * d + r3 * c := by
      dsimp only [b']
      linear_combination -r0 * hb + r1 * ha + r2 * hd - r3 * hc
    have hw2 : (k : ℤ) * c' = r0 * c + r1 * d - r2 * a - r3 * b := by
      dsimp only [c']
      linear_combination -r0 * hc - r1 * hd + r2 * ha + r3 * hb
    have hw3 : (k : ℤ) * d' = r0 * d - r1 * c + r2 * b - r3 * a := by
      dsimp only [d']
      linear_combination -r0 * hd + r1 * hc - r2 * hb + r3 * ha
    have hnorm' : a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = (k' : ℤ) * (p : ℤ) := by
      have hk2_ne : ((k : ℤ) ^ 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk2_ne
      have heuler : (r0 * a + r1 * b + r2 * c + r3 * d) ^ 2 +
          (r0 * b - r1 * a - r2 * d + r3 * c) ^ 2 +
          (r0 * c + r1 * d - r2 * a - r3 * b) ^ 2 +
          (r0 * d - r1 * c + r2 * b - r3 * a) ^ 2 =
          (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
      calc (k : ℤ) ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)
          = ((k : ℤ) * a') ^ 2 + ((k : ℤ) * b') ^ 2 + ((k : ℤ) * c') ^ 2 + ((k : ℤ) * d') ^ 2 := by ring
        _ = (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
              rw [hw0, hw1, hw2, hw3]; exact heuler
        _ = ((k : ℤ) * (k' : ℤ)) * ((k : ℤ) * (p : ℤ)) := by rw [hk'Z, hk'_eq, hnorm]
        _ = (k : ℤ) ^ 2 * ((k' : ℤ) * (p : ℤ)) := by ring
    obtain ⟨m0, hm0⟩ := he0
    obtain ⟨m1, hm1⟩ := he1
    obtain ⟨m2, hm2⟩ := he2
    obtain ⟨m3, hm3⟩ := he3
    have hdvd_cancel : ∀ w : ℤ, (p : ℤ) ∣ (k : ℤ) * w → (p : ℤ) ∣ w := by
      intro w hpw
      rcases hpZ.dvd_or_dvd hpw with hpk | hpw'
      · exact absurd hpk hp_not_dvd_k
      · exact hpw'
    have he0' : (p : ℤ) ∣ (-t * a' - b' * x - c' * y - d' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m0 + r1 * m1 + r2 * m2 + r3 * m3, ?_⟩
      linear_combination -t * hw0 - x * hw1 - y * hw2 - z * hw3 +
        r0 * hm0 + r1 * hm1 + r2 * hm2 + r3 * hm3
    have he1' : (p : ℤ) ∣ (a' * x - t * b' + c' * z - d' * y) := by
      apply hdvd_cancel
      refine ⟨r0 * m1 - r1 * m0 - r2 * m3 + r3 * m2, ?_⟩
      linear_combination x * hw0 - t * hw1 + z * hw2 - y * hw3 +
        r0 * hm1 - r1 * hm0 - r2 * hm3 + r3 * hm2
    have he2' : (p : ℤ) ∣ (a' * y - t * c' + d' * x - b' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m2 + r1 * m3 - r2 * m0 - r3 * m1, ?_⟩
      linear_combination y * hw0 - z * hw1 - t * hw2 + x * hw3 +
        r0 * hm2 + r1 * hm3 - r2 * hm0 - r3 * hm1
    have he3' : (p : ℤ) ∣ (a' * z - t * d' + b' * y - c' * x) := by
      apply hdvd_cancel
      refine ⟨r0 * m3 - r1 * m2 + r2 * m1 - r3 * m0, ?_⟩
      linear_combination z * hw0 + y * hw1 - x * hw2 - t * hw3 +
        r0 * hm3 - r1 * hm2 + r2 * hm1 - r3 * hm0
    exact ih k' hk'_lt (by omega) (by omega) ⟨a', b', c', d', hnorm', he0', he1', he2', he3'⟩

end UniqueInd

namespace WalkTheory
open Quaternion

private theorem w_inv {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem w_cancel {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t)
    {u z : ℍ[ℤ]} (he : t • u = (p:ℤ) • z) : ∃ w : ℍ[ℤ], u = (p:ℤ) • w := by
  obtain ⟨a,b,hab⟩ := w_inv hp ht
  use a • z + b • u
  calc
    u = (a*t+b*(p:ℤ)) • u := by rw [hab,one_smul]
    _ = _ := by rw [add_smul,mul_smul,he]; module

private theorem w_prim_u {p : ℕ} (hp : p.Prime)
    {u : ℍ[ℤ]} (hu : normSq u = (p:ℤ)) : ∀ z : ℍ[ℤ], u ≠ (p:ℤ) • z := by
  rintro z rfl
  rw [normSq_smul,sq,mul_assoc] at hu
  have hh : (p:ℤ)*normSq z = 1 := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
    rwa [mul_one]
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast (show (p:ℤ) ∣ 1 from ⟨_,hh.symm⟩)))

private theorem w_bez {x y z : ℤ} (h : ∀ d : ℕ, (d:ℤ) ∣ x → (d:ℤ) ∣ y → (d:ℤ) ∣ z → d = 1) :
    ∃ a b c : ℤ, a*x + b*y + c*z = 1 := by
  have h₁ := Int.gcd_dvd_left ((Int.gcd x y):ℤ) z
  have h₂ := Int.gcd_dvd_right ((Int.gcd x y):ℤ) z
  have hg := h _ (h₁.trans (Int.gcd_dvd_left ..)) (h₁.trans (Int.gcd_dvd_right ..)) h₂
  have hh : IsCoprime ((Int.gcd x y):ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,he⟩ := hh
  rw [Int.gcd_eq_gcd_ab] at he
  use u * Int.gcdA x y, u * Int.gcdB x y, v
  linear_combination he

private theorem w_mult {q : ℍ[ℤ]} {d : ℤ} (hq : q.re = 0)
    (hi : d ∣ q.imI) (hj : d ∣ q.imJ) (hk : d ∣ q.imK) :
    ∃ r : ℍ[ℤ], q=d • r := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hk
  let w : ℍ[ℤ] := ⟨0,i,j,k⟩
  refine ⟨w,?_⟩
  apply Quaternion.ext <;> simp only [re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul] <;> simp [w,hq,hi,hj,hk]

private theorem w_prim {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t)
    {V W u z : ℍ[ℤ]} (hu : normSq u = (p:ℤ)) (hw : W.re = 0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (he : W*u = u*V) (hz : W*u = t • u + (p:ℤ) • z) :
    ∃ a b c : ℤ, a*W.imI + b*W.imJ + c*W.imK = 1 := by
  obtain ⟨a,b,c,hab⟩ := hprim
  apply w_bez
  intro d hi hj hk
  obtain ⟨r,hr⟩ := w_mult hw hi hj hk
  have hf : (p:ℤ) • V = (d:ℤ) • (star u * (r*u)) := by
    rw [← mul_smul_comm,← smul_mul_assoc,← hr,he,← mul_assoc,star_mul_self,hu,coe_mul_eq_smul]
  have hd : (d:ℤ) ∣ (p:ℤ) := by
    let s := star u * (r*u)
    use a*s.imI + b*s.imJ + c*s.imK
    have H := congrArg (fun q : ℍ[ℤ] => a*q.imI + b*q.imJ + c*q.imK) hf
    simp only [imI_smul,imJ_smul,imK_smul,smul_eq_mul] at H
    dsimp only [s]
    linear_combination H - p*hab
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : d ∣ p) with h|hdp
  · exact h
  · subst d
    rw [hr,smul_mul_assoc] at hz
    obtain ⟨w,hw'⟩ := w_cancel hp ht (show t • u = (p:ℤ) • (r*u-z) by rw [smul_sub, hz,add_sub_cancel_right])
    exact False.elim (w_prim_u hp hu w hw')

private theorem th_transport {p : ℕ} (hp : p.Prime)
    {t : ℤ} {V u z : ℍ[ℤ]} (hv : V.re = 0)
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) :
    ∃ W : ℍ[ℤ], W.re = 0 ∧ normSq W = normSq V ∧ W*u = u*V := by
  let W := Quaternion.coe t + z * star u
  have he : W*u = u*V := by
    rw [hz]
    dsimp only [W]
    rw [add_mul, mul_assoc,star_mul_self,hu,coe_mul_eq_smul,mul_coe_eq_smul]
  have hpos : normSq u ≠ 0 := by rw [hu]; exact_mod_cast hp.ne_zero
  have hu' := normSq_ne_zero.mp hpos
  have hn : normSq W = normSq V := by
    have e := congrArg normSq he
    rw [map_mul,map_mul,mul_comm (normSq u)] at e
    exact mul_right_cancel₀ hpos e
  refine ⟨W,sq_eq_neg_normSq.mp ?_,hn,he⟩
  apply mul_right_cancel₀ hu'
  rw [sq,mul_assoc,he,← mul_assoc,he,mul_assoc,← sq,sq_eq_neg_normSq.mpr hv,hn,
    mul_neg,neg_mul,coe_commutes]


private theorem w_step {n p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ)) (V : ℍ[ℤ])
    (hv : V.re = 0) (hnv : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : ℍ[ℤ], (W.re = 0 ∧ normSq W = (n:ℤ) ∧
        ∃ a b c : ℤ, a*W.imI + b*W.imJ + c*W.imK = 1) ∧
      ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W*u = u*V ∧ W*u = t • u + (p:ℤ) • z := by
  let a := V.imI
  let b := V.imJ
  let c := V.imK
  have hn : a^2 + b^2 + c^2 = (n:ℤ) := by
    rw [normSq_def',hv] at hnv
    simpa [a,b,c] using hnv
  have hvp : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c) := by
    rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨r,s,l,he⟩ := hprim
    have hu : (p:ℤ) ∣ 1 := by
      rw [← he]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
        (dvd_mul_of_dvd_right h₃ _)
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast hu))
  obtain ⟨w,x,y,z,hw,⟨d,hd₁⟩,⟨e,hd₂⟩,⟨f,hd₃⟩,⟨g,hd₄⟩⟩ :=
    UniqueInd.neighbor hp ho t a b c hvp (by rw [← hn] at hd; simpa only [add_assoc] using hd)
  let u : ℍ[ℤ] := ⟨w,x,y,z⟩
  let l : ℍ[ℤ] := ⟨d,e,f,g⟩
  have hu : normSq u = (p:ℤ) := by rw [normSq_def']; exact hw
  have hz : u*V = t • u + (p:ℤ) • l := by
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul,re_add, imI_add, imJ_add, imK_add,
        re_smul, imI_smul, imJ_smul, imK_smul,smul_eq_mul] <;> simp only [u,l,hv] <;> dsimp only [a,b,c] at hd₁ hd₂ hd₃ hd₄ <;> linarith
  obtain ⟨W,hw₀,hw₁,he⟩ := th_transport hp hv hu hz
  have hwz := he.trans hz
  exact ⟨W,⟨hw₀,hw₁.trans hnv,w_prim hp ht hu hw₀ hprim he hwz⟩,u,l,hu,he,hwz⟩

private theorem w_nd2 {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : ¬ (p:ℤ) ∣ 2 := by
  intro hd
  have h : p ∣ 2 := by exact_mod_cast hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)

private theorem w_opposite {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {X Q z r : ℍ[ℤ]}
    (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : X*Q = t • Q + (p:ℤ) • z) (hf : X*Q = -(t • Q) + (p:ℤ) • r) : False := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he' : (2*t) • Q = (p:ℤ) • (r-z) := by
    have hh : (p:ℤ) • r = t • Q + (t • Q + (p:ℤ) • z) := by
      rw [← he,hf,← add_assoc,add_neg_cancel,zero_add]
    rw [smul_sub,hh,mul_smul,two_smul,← add_assoc,add_sub_cancel_right]
  obtain ⟨a,ha⟩ := w_cancel hp (hpr.not_dvd_mul (w_nd2 hp ho) ht) he'
  exact hq a ha

private theorem w_append {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {X Q z u r : ℍ[ℤ]} (hx : X.re=0)
    (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : X*Q = t • Q + (p:ℤ) • z) (hu : normSq u = (p:ℤ))
    (hf : u*X = t • u + (p:ℤ) • r) : ∀ a : ℍ[ℤ], u*Q ≠ (p:ℤ) • a := by
  intro a ha
  have he' : Q = star u * a := by
    apply smul_right_injective _ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    change (p:ℤ) • Q = (p:ℤ) • (star u*a)
    rw [← mul_smul_comm,← ha,← mul_assoc,star_mul_self,hu,coe_mul_eq_smul]
  have hs := congrArg star hf
  rw [star_mul,Quaternion.star_eq_neg.mpr hx,neg_mul,star_add,Quaternion.star_smul,
    Quaternion.star_smul] at hs
  apply w_opposite hp ho ht hq he (r:= -(star r*a))
  rw [he',← mul_assoc,neg_eq_iff_eq_neg.mp hs,neg_mul,add_mul,smul_mul_assoc,
    smul_mul_assoc,neg_add,smul_neg]

private theorem w_path {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (W : ℕ → ℍ[ℤ]) (hw : ∀ i, (W i).re = 0)
    (step : ∀ i, ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W (i+1)*u = u*W i ∧
        W (i+1)*u = t • u + (p:ℤ) • z) (i j : ℕ) (hij : i < j) :
    ∃ Q z : ℍ[ℤ], normSq Q = (p:ℤ)^(j-i) ∧ W j * Q = Q * W i ∧
      W j * Q = t • Q + (p:ℤ) • z ∧ ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a := by
  induction j, hij using Nat.le_induction with
  | base =>
    obtain ⟨u,z,hu,h₁,h₂⟩ := step i
    exact ⟨u,z,by simpa using hu,h₁,h₂,w_prim_u hp hu⟩
  | succ j hj ih =>
    obtain ⟨Q,z,hQ,h₁,h₂,h₃⟩ := ih
    obtain ⟨u,r,hu,h₄,h₅⟩ := step j
    refine ⟨u*Q,r*Q,?_,?_,?_,w_append hp ho ht (hw j) h₃ h₂ hu (h₄.symm.trans h₅)⟩
    · rw [map_mul,hu,hQ,show j+1-i=j-i+1 by omega,pow_succ']
    · rw [← mul_assoc,h₄,mul_assoc,h₁,mul_assoc]
    · rw [← mul_assoc,h₅,add_mul,smul_mul_assoc,smul_mul_assoc]

private theorem w_coord {x y z A B C a b c : ℤ}
    (hab : a*A+b*B+c*C=1) (h₁ : y*C-z*B = B*z-C*y)
    (h₂ : z*A-x*C = C*x-A*z) (h₃ : x*B-y*A = A*y-B*x) :
    x = (a*x+b*y+c*z)*A ∧ y = (a*x+b*y+c*z)*B ∧ z = (a*x+b*y+c*z)*C := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  · linear_combination -2*x*hab + b*h₃ - c*h₂
  · linear_combination -2*y*hab + c*h₁ - a*h₃
  · linear_combination -2*z*hab + a*h₂ - b*h₁

private theorem w_scalar {V q : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) (hlt : normSq q < normSq V) : q = Quaternion.coe q.re := by
  obtain ⟨a,b,c,hab⟩ := hprim
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  let k := a*q.imI + b*q.imJ + c*q.imK
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  have he : normSq q = q.re^2 + k^2*normSq V := by
    change q.imI = k*V.imI at hx
    change q.imJ = k*V.imJ at hy
    change q.imK = k*V.imK at hz
    rw [normSq_def',normSq_def',hv,hx,hy,hz]
    ring
  have h0 : k = 0 := by
    by_contra ht
    have hh : (1:ℤ) ≤ k^2 := by nlinarith [sq_pos_of_ne_zero ht]
    nlinarith only [sq_nonneg q.re,hlt,he,mul_le_mul_of_nonneg_right hh (normSq_nonneg (a:=V))]
  change q.imI = k*V.imI at hx
  change q.imJ = k*V.imJ at hy
  change q.imK = k*V.imK at hz
  rw [h0,zero_mul] at hx hy hz
  apply Quaternion.ext
  · rfl
  · simpa only [imI_coe] using hx
  · simpa only [imJ_coe] using hy
  · simpa only [imK_coe] using hz

private theorem w_proper {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {V W Q : ℍ[ℤ]}
    (hv : V.re=0) (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (hd : (p:ℤ) ∣ normSq Q)
    (hlt : 4*normSq Q < normSq V)
    (E : ℍ[ℤ]) (hE : normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) :
    E*W ≠ V*E := by
  intro he
  have hh : E*Q*V = V*(E*Q) := by rw [mul_assoc,← hpath,← mul_assoc,he,mul_assoc]
  have hlt' : normSq (E*Q) < normSq V := by
    rw [map_mul]
    have hpos : 0 ≤ normSq Q := normSq_nonneg
    rcases hE with h|h|h <;> rw [h] <;> omega
  have hs := w_scalar hv hprim hh hlt'
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnd : ¬ (p:ℤ) ∣ normSq E := by
    rcases hE with h|h|h <;> rw [h]
    · exact hpr.not_dvd_one
    · exact w_nd2 hp ho
    · convert hpr.not_dvd_mul (w_nd2 hp ho) (w_nd2 hp ho) using 1
      norm_num
  have he' : (p:ℤ) ∣ (E*Q).re^2 := by
    rw [← normSq_coe,← hs,map_mul]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨r,hr⟩ := hpr.dvd_of_dvd_pow he'
  have hu : normSq E • Q = (p:ℤ) • (r • star E) := by
    rw [← coe_mul_eq_smul,← star_mul_self,mul_assoc,hs,hr,mul_coe_eq_smul,mul_smul]
  obtain ⟨a,ha⟩ := w_cancel hp hnd hu
  exact hq a ha

private theorem w_unique {V W Q B : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hpath' : W*B = B*V)
    (hN : normSq B = normSq Q) (h0 : normSq Q ≠ 0)
    (hlt : normSq Q^2 < normSq V) : B = Q ∨ B = -Q := by
  have hh : star Q*W = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0)
    rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : star Q*B*V = V*(star Q*B) := by
    rw [mul_assoc,← hpath',← mul_assoc,hh,mul_assoc]
  have he : normSq (star Q*B) = normSq Q^2 := by rw [map_mul,normSq_star,hN,sq]
  have hs := w_scalar hv hprim hc (he.trans_lt hlt)
  have he' : (star Q*B).re^2 = normSq Q^2 := by rw [← normSq_coe,← hs,he]
  have hu : normSq Q • B = (star Q*B).re • Q := by
    rw [← coe_mul_eq_smul,← self_mul_star,mul_assoc,hs,mul_coe_eq_smul,re_coe]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
  · rw [h] at hu
    exact Or.inl (smul_right_injective _ h0 hu)
  · rw [h,neg_smul,← smul_neg] at hu
    exact Or.inr (smul_right_injective _ h0 hu)

private theorem w_reverse {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {V W Q z : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : W*Q = t • Q + (p:ℤ) • z) (h0 : normSq Q ≠ 0)
    (hlt : normSq Q^2 < normSq V) (E F : ℍ[ℤ]) (hE : normSq E = 1)
    (hF : normSq F = 1) (h₁ : E * V = -(V * E)) : F * W ≠ -(W * F) := by
  intro h₂
  have hf : W*F = -(F*W) := by rw [h₂,neg_neg]
  have hn : normSq (F*Q*E) = normSq Q := by rw [map_mul,map_mul,hE,hF,one_mul,mul_one]
  have hw : W*(F*Q*E) = F*Q*E*V := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,hpath,
      ← mul_assoc F Q V,neg_mul,mul_assoc (F*Q) E V,h₁,mul_neg,mul_assoc]
  have hh : W*(F*Q*E) = -(t • (F*Q*E)) + (p:ℤ) • (-(F*z*E)) := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,he,mul_add,
      mul_smul_comm,mul_smul_comm,neg_mul,add_mul,smul_mul_assoc,smul_mul_assoc,neg_add,smul_neg]
  rcases w_unique hv hprim hpath hw hn h0 hlt with h|h
  · rw [h] at hh
    exact w_opposite hp ho ht hq he hh
  · rw [h,mul_neg,smul_neg,neg_neg,smul_neg] at hh
    apply w_opposite hp ho ht hq he (r:=F*z*E)
    rw [neg_eq_iff_eq_neg.mp hh,neg_add,neg_neg]

theorem walk {n p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ)) (hlt : 4*p^k < n)
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : ℕ → ℍ[ℤ], W 0 = V ∧
      (∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        ∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
      (∀ i j : ℕ, i < j → j ≤ k →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) ∧
      (∀ i j : ℕ, i < j → j ≤ k → 2*(j-i) ≤ k →
        ∀ E F : ℍ[ℤ], normSq E = 1 → normSq F = 1 →
          E * W i = -(W i * E) → F * W j ≠ -(W j * F)) := by
  classical
  let S := {X : ℍ[ℤ] // X.re = 0 ∧ normSq X = (n:ℤ) ∧
        ∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1}
  have hw : ∀ X : S, ∃ Y : S, ∃ u z : ℍ[ℤ],
      normSq u = (p:ℤ) ∧ Y.val*u = u*X.val ∧ Y.val*u = t • u + (p:ℤ) • z := by
    intro X
    obtain ⟨Y,hY,hstep⟩ := w_step hp ho ht hd X.val X.property.1 X.property.2.1 X.property.2.2
    exact ⟨⟨Y,hY⟩,hstep⟩
  choose f hf using hw
  let Y : ℕ → S := fun i => f^[i] ⟨V,hv,hn,hprim⟩
  let W : ℕ → ℍ[ℤ] := fun i => (Y i).val
  have step : ∀ i, ∃ u z : ℍ[ℤ], normSq u = (p:ℤ) ∧ W (i+1)*u = u*W i ∧
        W (i+1)*u = t • u + (p:ℤ) • z := by
    intro i
    have e : Y (i+1) = f (Y i) := Function.iterate_succ_apply' f i _
    dsimp only [W]
    rw [e]
    exact hf (Y i)
  have path := w_path hp ho ht W (fun i => (Y i).property.1) step
  have hlt' : (4:ℤ)*(p:ℤ)^k < n := by exact_mod_cast hlt
  have hp1 : 1 ≤ (p:ℤ) := by exact_mod_cast hp.pos
  refine ⟨W,rfl,fun i => (Y i).property,?_,?_⟩
  · intro i j hij hj
    obtain ⟨Q,z,hQ,he,_,hq⟩ := path i j hij
    have hdv : (p:ℤ) ∣ normSq Q := by
      rw [hQ]
      exact dvd_pow_self _ (by omega)
    have hbound : 4*normSq Q < normSq (W i) := by
      have hh : normSq (W i) = (n:ℤ) := (Y i).property.2.1
      rw [hh,hQ]
      have hpw := pow_le_pow_right₀ hp1 (show j-i ≤ k by omega)
      omega
    exact w_proper hp ho (Y i).property.1 (Y i).property.2.2 he hq hdv hbound
  · intro i j hij hj hdist
    obtain ⟨Q,z,hQ,he,hz,hq⟩ := path i j hij
    have h0 : normSq Q ≠ 0 := by rw [hQ]; positivity
    have hbound : normSq Q^2 < normSq (W i) := by
      have hh : normSq (W i) = (n:ℤ) := (Y i).property.2.1
      rw [hh,hQ,← pow_mul,mul_comm (j-i)]
      have hpw := pow_le_pow_right₀ hp1 hdist
      have hpos : 0 ≤ (p:ℤ)^k := by positivity
      omega
    exact w_reverse hp ho ht (Y i).property.1 (Y i).property.2.2 he hq hz h0 hbound

private theorem w_joint {p q n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hq : q.Prime)
    (hl : 4*p^2 < n) (hl' : 4*q^2 < n)
    {t r : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hdir : p=q → r = -t)
    {V W X A B z s : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hA : normSq A = (p:ℤ)) (hB : normSq B = (q:ℤ))
    (hW : W*A=A*V) (hX : X*B=B*V)
    (he : W*A = t • A + (p:ℤ) • z) (hf : X*B = r • B + (q:ℤ) • s)
    (E : ℍ[ℤ]) (hE : normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) :
    E*X ≠ W*E := by
  intro hrot
  let C := star A * (E*B)
  have heq : star A*W=V*star A := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp (show normSq A ≠ 0 by rw [hA]; exact_mod_cast hp.ne_zero))
    rw [mul_assoc,hW,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : C*V=V*C := by
    dsimp only [C]
    rw [mul_assoc,mul_assoc,← hX,← mul_assoc E,hrot,mul_assoc W,← mul_assoc,heq,mul_assoc]
  have hcN : normSq C = (p:ℤ)*(normSq E*(q:ℤ)) := by
    dsimp only [C]
    rw [map_mul,map_mul,normSq_star,hA,hB]
  have hlt : normSq C < normSq V := by
    have H : 4*p*q < n := by
      rcases le_total p q with h|h
      · nlinarith [Nat.mul_le_mul_right q h]
      · nlinarith [Nat.mul_le_mul_left p h]
    have h : (4:ℤ)*p*q < n := by exact_mod_cast H
    rw [hcN,hn]
    have hu : normSq E ≤ 4 := by omega
    nlinarith only [h,mul_le_mul_of_nonneg_right hu (show 0 ≤ (p:ℤ)*q by positivity)]
  have hs := w_scalar hv hprim hc hlt
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnd : ¬ (p:ℤ) ∣ normSq E := by
    rcases hE with h|h|h <;> rw [h]
    · exact hpr.not_dvd_one
    · exact w_nd2 hp ho
    · convert hpr.not_dvd_mul (w_nd2 hp ho) (w_nd2 hp ho) using 1
      norm_num
  have hc2 : C.re^2 = (p:ℤ)*(normSq E*(q:ℤ)) := by rw [← normSq_coe,← hs,hcN]
  obtain ⟨k,hk⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ C.re^2 from ⟨_,hc2⟩)
  have hu : (p:ℤ) ∣ normSq E*(q:ℤ) := by
    use k^2
    apply mul_left_cancel₀ hpr.ne_zero
    rw [← hc2,hk]; ring
  have hpq : p=q := by
    have hd := (hpr.dvd_or_dvd hu).resolve_left hnd
    exact ((Nat.dvd_prime hq).mp (by exact_mod_cast hd)).resolve_left hp.ne_one
  have hdir' := hdir hpq
  subst q
  have heB : E*B=k • A := by
    apply smul_right_injective _ hpr.ne_zero
    change (p:ℤ) • (E*B) = (p:ℤ) • (k • A)
    rw [← hA,← coe_mul_eq_smul,← self_mul_star,mul_assoc]
    change A*C = normSq A • (k • A)
    rw [hs,hk,mul_coe_eq_smul,mul_smul,hA]
  have hprimB : ∀ a : ℍ[ℤ], E*B ≠ (p:ℤ) • a := by
    intro a ha
    have hlB : normSq E • B = (p:ℤ) • (star E * a) := by
      rw [← coe_mul_eq_smul,← star_mul_self,mul_assoc,ha,mul_smul_comm]
    obtain ⟨b,hb⟩ := w_cancel hp hnd hlB
    exact w_prim_u hp hB b hb
  apply w_opposite hp ho ht hprimB (X:=W) (z:=k • z) (r:=E*s)
  · rw [heB,mul_smul_comm,he,smul_add,smul_comm k t,smul_comm k (p:ℤ)]
  · rw [← mul_assoc,← hrot,mul_assoc,hf,mul_add,mul_smul_comm,mul_smul_comm,hdir',neg_smul]

-- The coordinate reversal and mod-four test follow WalkInd by agent_independent.
private theorem w_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private lemma zero_reverser {V : ℍ[ℤ]} (hv : V.re = 0)
    (hz : V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E * V = -(V * E) := by
  rcases hz with h | h | h
  · refine ⟨⟨0, 1, 0, 0⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 1, 0⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 0, 1⟩, by decide, ?_⟩
    apply w_prod_neg <;> (dsimp only; rw [hv, h]; ring)

private lemma no_zero_of_mod4_eq_three {n : ℕ} (h4 : n % 4 = 3)
    {V : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n : ℤ)) :
    V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0 := by
  have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have hu : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases hu with h|h
    · have he : x^2 = 4*(x/2)^2 := by
        conv_lhs => rw [show x=2*(x/2) by omega]
        ring
      omega
    · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
        conv_lhs => rw [show x=2*(x/2)+1 by omega]
        ring
      omega
  rw [normSq_def', hv] at hn
  have h1 := hsq4 V.imI; have h2 := hsq4 V.imJ; have h3 := hsq4 V.imK
  refine ⟨?_, ?_, ?_⟩ <;> (intro h0; rw [h0] at hn; omega)

private theorem w_fan {n m c : ℕ} (hm : c ≤ 2*m)
    (P : Fin m → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hz : ∀ X : ℍ[ℤ], X.re = 0 → normSq X = (n:ℤ) →
      (∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1) →
      (X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0) →
      (V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0)) :
    ∃ W : Fin c → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) ∧
      (∀ i, ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W i ≠ V * E) := by
  classical
  choose T hT using (fun j => (hs j).2.2.2)
  let f : Fin c → Fin m := fun i => ⟨i.val/2, by omega⟩
  let p := fun i => P (f i)
  let t := fun i : Fin c => if i.val%2=0 then T (f i) else -T (f i)
  have hp (i) : (p i).Prime := (hs (f i)).1
  have ho (i) : p i ≠ 2 := (hs (f i)).2.1
  have hlt (i) : 4*(p i)^2 < n := (hs (f i)).2.2.1
  have ht (i) : ¬ (p i:ℤ) ∣ t i ∧ (p i:ℤ) ∣ (t i)^2+(n:ℤ) := by
    dsimp only [t,p]
    split
    · exact hT (f i)
    · rw [dvd_neg,neg_sq]
      exact hT (f i)
  have hdir (i j : Fin c) (hij : i < j) (he : p i = p j) : t j = -t i := by
    have hh : f i = f j := hinj he
    have hd : i.val/2 = j.val/2 := congrArg Fin.val hh
    dsimp only [t]
    rw [hh]
    split_ifs <;> omega
  choose W hW hu using fun i => w_step (hp i) (ho i) (ht i).1 (ht i).2 V hv hn hprim
  choose A z hvA using hu
  have hA (i) := (hvA i).1
  have hw (i) := (hvA i).2.1
  have he (i) := (hvA i).2.2
  refine ⟨W,?_,?_,?_⟩
  · intro i
    obtain ⟨hv',hn',hprim'⟩ := hW i
    refine ⟨hv',hn',hprim',?_⟩
    by_contra! h
    have hz' : (W i).imI = 0 ∨ (W i).imJ = 0 ∨ (W i).imK = 0 := by tauto
    obtain ⟨E,hE,h₁⟩ := zero_reverser hv (hz _ hv' hn' hprim' hz')
    obtain ⟨F,hF,h₂⟩ := zero_reverser hv' hz'
    have hpos := (hp i).pos
    have h0 : normSq (A i) ≠ 0 := by rw [hA]; positivity
    have hlt' : normSq (A i)^2 < normSq V := by
      rw [hA,hn]
      exact_mod_cast (show (p i)^2 < n by have := hlt i; omega)
    exact w_reverse (hp i) (ho i) (ht i).1 hv hprim (hw i) (w_prim_u (hp i) (hA i))
      (he i) h0 hlt' E F hE hF h₁ h₂
  · intro i j hij
    exact w_joint (hp i) (ho i) (hp j) (hlt i) (hlt j) (ht i).1 (hdir i j hij)
      hv hn hprim (hA i) (hA j) (hw i) (hw j) (he i) (he j)
  · intro i
    have hlt' : 4*normSq (A i) < normSq V := by
      rw [hA,hn]
      have hh := Nat.le_mul_of_pos_right (p i) (hp i).pos
      have hh' : 4*p i < n := by rw [← sq] at hh; have := hlt i; omega
      exact_mod_cast hh'
    exact w_proper (hp i) (ho i) hv hprim (hw i) (w_prim_u (hp i) (hA i)) (by rw [hA]) hlt'

theorem many {n : ℕ} (P : Fin 4 → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : Fin 7 → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) := by
  obtain ⟨X,hx,hN,hp,hz⟩ : ∃ X : ℍ[ℤ], X.re = 0 ∧ normSq X = (n:ℤ) ∧
      (∃ a b c : ℤ, a*X.imI + b*X.imJ + c*X.imK = 1) ∧
      (∀ Y : ℍ[ℤ], Y.re = 0 → normSq Y = (n:ℤ) →
        (∃ a b c : ℤ, a*Y.imI + b*Y.imJ + c*Y.imK = 1) →
        (Y.imI = 0 ∨ Y.imJ = 0 ∨ Y.imK = 0) →
        (X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0)) := by
    by_cases h : ∃ Y : ℍ[ℤ], Y.re = 0 ∧ normSq Y = (n:ℤ) ∧
        (∃ a b c : ℤ, a*Y.imI + b*Y.imJ + c*Y.imK = 1) ∧
        (Y.imI = 0 ∨ Y.imJ = 0 ∨ Y.imK = 0)
    · obtain ⟨Y,hy,hN,hp,hz⟩ := h
      exact ⟨Y,hy,hN,hp,fun _ _ _ _ _ => hz⟩
    · exact ⟨V,hv,hn,hprim,fun Y hy hN hp hz => False.elim (h ⟨Y,hy,hN,hp,hz⟩)⟩
  obtain ⟨W,hW,he,_⟩ := w_fan (c:=7) (by decide) P hinj hs X hx hN hp hz
  exact ⟨W,hW,he⟩

theorem many_three {n : ℕ} (h3 : n%4 = 3) (P : Fin 3 → ℕ) (hinj : Function.Injective P)
    (hs : ∀ i, (P i).Prime ∧ P i ≠ 2 ∧ 4*(P i)^2 < n ∧
        ∃ t : ℤ, ¬ (P i:ℤ) ∣ t ∧ (P i:ℤ) ∣ t^2+(n:ℤ))
    (V : ℍ[ℤ]) (hv : V.re = 0) (hn : normSq V = (n:ℤ))
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1) :
    ∃ W : Fin 7 → ℍ[ℤ],
      (∀ i, (W i).re = 0 ∧ normSq (W i) = (n:ℤ) ∧
        (∃ a b c : ℤ, a*(W i).imI + b*(W i).imJ + c*(W i).imK = 1) ∧
        (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0) ∧
      (∀ i j, i < j →
        ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) →
          E * W j ≠ W i * E) := by
  obtain ⟨W,hW,he,hvW⟩ := w_fan (c:=6) (by decide) P hinj hs V hv hn hprim (by
    intro X hx hN _ hz
    obtain ⟨hi,hj,hk⟩ := no_zero_of_mod4_eq_three h3 hx hN
    tauto)
  let Y : Fin 7 → ℍ[ℤ] := Fin.cases V W
  refine ⟨Y,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hv,hn,hprim,no_zero_of_mod4_eq_three h3 hv hn⟩
    · simpa [Y] using hW j
  · intro i j
    induction j using Fin.cases with
    | zero => intro hij; omega
    | succ j =>
      induction i using Fin.cases with
      | zero => intro _; simpa [Y] using hvW j
      | succ i =>
        intro hij
        simpa [Y] using he i j (Fin.succ_lt_succ_iff.mp hij)

end WalkTheory

namespace WalkInd

open Quaternion

private theorem th_prod (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK)
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ)
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI)
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re) :
    u*v = w*u := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> assumption

private theorem th_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private theorem th_sort (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
    ((x = a ∧ y = b ∧ z = c) ∨
     (x = a ∧ y = c ∧ z = b) ∨
     (x = b ∧ y = a ∧ z = c) ∨
     (x = b ∧ y = c ∧ z = a) ∨
     (x = c ∧ y = a ∧ z = b) ∨
     (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · refine ⟨x,y,z,h,k,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rcases le_total x z with l|l
    · refine ⟨x,z,y,l,k,by ring,?_⟩
      right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,x,y,l,h,by ring,?_⟩
      right; right; right; left; exact ⟨rfl,rfl,rfl⟩
  · rcases le_total x z with k|k
    · refine ⟨y,x,z,h,k,by ring,?_⟩
      right; right; left; exact ⟨rfl,rfl,rfl⟩
    rcases le_total y z with l|l
    · refine ⟨y,z,x,l,k,by ring,?_⟩
      right; right; right; right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,y,x,l,h,by ring,?_⟩
      right; right; right; right; right; exact ⟨rfl,rfl,rfl⟩

private theorem th_sign {x : ℤ} {a : ℕ} (h : x.natAbs = a) :
    x = (a:ℤ) ∨ x = -(a:ℤ) := by omega

set_option maxHeartbeats 2600000 in
private theorem th_lift (a b c : ℕ) (x y z : ℤ)
    (h : (x.natAbs = a ∧ y.natAbs = b ∧ z.natAbs = c) ∨
     (x.natAbs = a ∧ y.natAbs = c ∧ z.natAbs = b) ∨
     (x.natAbs = b ∧ y.natAbs = a ∧ z.natAbs = c) ∨
     (x.natAbs = b ∧ y.natAbs = c ∧ z.natAbs = a) ∨
     (x.natAbs = c ∧ y.natAbs = a ∧ z.natAbs = b) ∨
     (x.natAbs = c ∧ y.natAbs = b ∧ z.natAbs = a)) :
    ∃ e : ℍ[ℤ], (normSq e = 1 ∨ normSq e = 2 ∨ normSq e = 4) ∧
      (e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = (show ℍ[ℤ] from ⟨0,a,b,c⟩) * e ∨
       e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = -((show ℍ[ℤ] from ⟨0,a,b,c⟩) * e)) := by
  rcases h with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;>
    rcases th_sign h with rfl|rfl <;> rcases th_sign k with rfl|rfl <;>
      rcases th_sign l with rfl|rfl
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)

theorem bezout3 {x y z : ℕ} (h : Nat.gcd x (Nat.gcd y z) = 1) :
    ∃ a b c : ℤ, a * (x : ℤ) + b * (y : ℤ) + c * (z : ℤ) = 1 := by
  have h1 := Nat.gcd_eq_gcd_ab x (Nat.gcd y z)
  have h2 := Nat.gcd_eq_gcd_ab y z
  rw [h] at h1
  refine ⟨Nat.gcdA x (Nat.gcd y z),
    Nat.gcdB x (Nat.gcd y z) * Nat.gcdA y z,
    Nat.gcdB x (Nat.gcd y z) * Nat.gcdB y z, ?_⟩
  push_cast at h1
  linear_combination -h1 - Nat.gcdB x (Nat.gcd y z) * h2

private lemma gcd_one_of_bezout {x y z : ℤ}
    (h : ∃ a b c : ℤ, a * x + b * y + c * z = 1) :
    Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 := by
  obtain ⟨a, b, c, habc⟩ := h
  set d := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  have hdx : (d : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hdy : (d : ℤ) ∣ y := Int.ofNat_dvd_left.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hdz : (d : ℤ) ∣ z := Int.ofNat_dvd_left.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hd1 : (d : ℤ) ∣ 1 := by
    rw [← habc]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hdx a) (dvd_mul_of_dvd_right hdy b))
      (dvd_mul_of_dvd_right hdz c)
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd1)

private lemma sq_mod8_cases (x : ℤ) :
    (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have hsq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [sq, Int.mul_emod, ← sq]
  rcases h with h | h | h | h | h | h | h | h
  all_goals (rw [h] at hsq; omega)

private lemma halve_pow2 {V W F : ℍ[ℤ]}
    (hN : normSq F = 1 ∨ normSq F = 2 ∨ normSq F = 4 ∨ normSq F = 8 ∨ normSq F = 16)
    (hF : F * W = V * F) :
    ∃ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧ E * W = V * E := by
  have halve_eight : ∀ (G : ℍ[ℤ]), (normSq G = 8 ∨ normSq G = 16) → G * W = V * G →
      ∃ E : ℍ[ℤ], (normSq E = 2 ∨ normSq E = 4) ∧ E * W = V * E := by
    intro G hG hGW
    have h8 : normSq G % 8 = 0 := by rcases hG with h | h <;> omega
    rw [normSq_def'] at h8
    have c0 := sq_mod8_cases G.re
    have c1 := sq_mod8_cases G.imI
    have c2 := sq_mod8_cases G.imJ
    have c3 := sq_mod8_cases G.imK
    have hev : G.re % 2 = 0 ∧ G.imI % 2 = 0 ∧ G.imJ % 2 = 0 ∧ G.imK % 2 = 0 := by
      rcases c0 with ⟨h0, s0⟩ | ⟨h0, s0⟩ <;>
      rcases c1 with ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
      rcases c2 with ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
      rcases c3 with ⟨h3, s3⟩ | ⟨h3, s3⟩ <;> omega
    let E : ℍ[ℤ] := ⟨G.re / 2, G.imI / 2, G.imJ / 2, G.imK / 2⟩
    have hGE : G = (2 : ℤ) • E := by
      apply Quaternion.ext <;>
        simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] <;> simp [E] <;> omega
    rw [hGE, smul_mul_assoc, mul_smul_comm] at hGW
    have hEW : E * W = V * E := smul_right_injective _ (by decide : (2 : ℤ) ≠ 0) hGW
    rw [hGE, normSq_smul] at hG
    refine ⟨E, ?_, hEW⟩
    rcases hG with h | h <;> norm_num at h <;> omega
  rcases hN with h | h | h | h | h
  · exact ⟨F, Or.inl h, hF⟩
  · exact ⟨F, Or.inr (Or.inl h), hF⟩
  · exact ⟨F, Or.inr (Or.inr h), hF⟩
  · obtain ⟨E, hE | hE, hEW⟩ := halve_eight F (Or.inl h) hF
    · exact ⟨E, Or.inr (Or.inl hE), hEW⟩
    · exact ⟨E, Or.inr (Or.inr hE), hEW⟩
  · obtain ⟨E, hE | hE, hEW⟩ := halve_eight F (Or.inr h) hF
    · exact ⟨E, Or.inr (Or.inl hE), hEW⟩
    · exact ⟨E, Or.inr (Or.inr hE), hEW⟩

private lemma compose_same_orient {W1 W2 Vbase E1 E2 : ℍ[ℤ]}
    (hN1 : normSq E1 = 1 ∨ normSq E1 = 2 ∨ normSq E1 = 4)
    (hN2 : normSq E2 = 1 ∨ normSq E2 = 2 ∨ normSq E2 = 4)
    (h12 : (E1 * W1 = Vbase * E1 ∧ E2 * W2 = Vbase * E2) ∨
           (E1 * W1 = -(Vbase * E1) ∧ E2 * W2 = -(Vbase * E2))) :
    ∃ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧ E * W2 = W1 * E := by
  have hne1 : normSq E1 ≠ 0 := by rcases hN1 with h | h | h <;> omega
  have hstar_comm : ∀ (s : ℤ), E1 * W1 = s • (Vbase * E1) → W1 * star E1 = s • (star E1 * Vbase) := by
    intro s hs
    apply smul_right_injective _ hne1
    have hmul : star E1 * (E1 * W1) * star E1 = star E1 * (s • (Vbase * E1)) * star E1 := by
      rw [hs]
    have hmul_star : E1 * star E1 = Quaternion.coe (normSq E1) := by
      have := star_mul_self (star E1)
      rwa [star_star, normSq_star] at this
    rw [← mul_assoc (star E1) E1 W1, star_mul_self, coe_mul_eq_smul, smul_mul_assoc] at hmul
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc (star E1) (Vbase * E1),
      mul_assoc Vbase E1 (star E1), hmul_star, mul_coe_eq_smul,
      mul_smul_comm, smul_comm s (normSq E1)] at hmul
    exact hmul
  have hF : (star E1 * E2) * W2 = W1 * (star E1 * E2) := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs := hstar_comm 1 (by simpa using h1)
      simp only [one_smul] at hs
      calc (star E1 * E2) * W2 = star E1 * (E2 * W2) := by rw [mul_assoc]
        _ = star E1 * (Vbase * E2) := by rw [h2]
        _ = (star E1 * Vbase) * E2 := by rw [← mul_assoc]
        _ = (W1 * star E1) * E2 := by rw [hs]
        _ = W1 * (star E1 * E2) := by rw [mul_assoc]
    · have hs := hstar_comm (-1) (by simpa using h1)
      simp only [neg_smul, one_smul] at hs
      calc (star E1 * E2) * W2 = star E1 * (E2 * W2) := by rw [mul_assoc]
        _ = star E1 * (-(Vbase * E2)) := by rw [h2]
        _ = (-(star E1 * Vbase)) * E2 := by rw [mul_neg, neg_mul, ← mul_assoc]
        _ = (W1 * star E1) * E2 := by rw [hs]
        _ = W1 * (star E1 * E2) := by rw [mul_assoc]
  have hNF : normSq (star E1 * E2) = 1 ∨ normSq (star E1 * E2) = 2 ∨
      normSq (star E1 * E2) = 4 ∨ normSq (star E1 * E2) = 8 ∨ normSq (star E1 * E2) = 16 := by
    rw [map_mul, normSq_star]
    rcases hN1 with h1 | h1 | h1 <;> rcases hN2 with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
  exact halve_pow2 hNF hF

private lemma zero_reverser {V : ℍ[ℤ]} (hv : V.re = 0)
    (hz : V.imI = 0 ∨ V.imJ = 0 ∨ V.imK = 0) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E * V = -(V * E) := by
  rcases hz with h | h | h
  · refine ⟨⟨0, 1, 0, 0⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 1, 0⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)
  · refine ⟨⟨0, 0, 0, 1⟩, by decide, ?_⟩
    apply th_prod_neg <;> (dsimp only; rw [hv, h]; ring)

private lemma no_zero_of_mod4_eq_three {n : ℕ} (h4 : n % 4 = 3)
    {V : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (n : ℤ)) :
    V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0 := by
  have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have := sq_mod8_cases x
    omega
  rw [normSq_def', hv] at hn
  have h1 := hsq4 V.imI; have h2 := hsq4 V.imJ; have h3 := hsq4 V.imK
  refine ⟨?_, ?_, ?_⟩ <;> (intro h0; rw [h0] at hn; omega)

private lemma exists_three_of_encard_eq_three {α : Type*} {S : Set α} (h : S.encard = 3) :
    ∃ t1 t2 t3 : α, t1 ∈ S ∧ ∀ t ∈ S, t = t1 ∨ t = t2 ∨ t = t3 := by
  classical
  have hfin : S.Finite := Set.encard_lt_top_iff.mp (by rw [h]; decide)
  have hcard : hfin.toFinset.card = 3 := by
    have he := hfin.encard_eq_coe_toFinset_card
    rw [h] at he
    exact_mod_cast he.symm
  obtain ⟨t1, t2, t3, -, -, -, hset⟩ := Finset.card_eq_three.mp hcard
  refine ⟨t1, t2, t3, ?_, ?_⟩
  · have : t1 ∈ hfin.toFinset := by rw [hset]; simp
    exact hfin.mem_toFinset.mp this
  · intro t ht
    have : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr ht
    rw [hset] at this
    simpa using this

private lemma pigeonhole_6 (cls : Fin 7 → Fin 6) :
    ∃ i j : Fin 7, i < j ∧ cls i = cls j := by
  have hlt : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by decide
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cls hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

private lemma pigeonhole_9 (isZero : Fin 9 → Prop) [DecidablePred isZero] (cls : Fin 9 → Fin 6) :
    (∃ i j : Fin 9, i < j ∧ ¬ isZero i ∧ ¬ isZero j ∧ cls i = cls j) ∨
    (∃ i j : Fin 9, i < j ∧ 2 * (j.val - i.val) ≤ 8 ∧ isZero i ∧ isZero j) := by
  let P : Finset (Fin 9) := Finset.univ.filter (fun i => ¬ isZero i)
  let Z : Finset (Fin 9) := Finset.univ.filter (fun i => isZero i)
  have htot : Z.card + P.card = 9 := by
    have hdisj : Disjoint Z P := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : Z ∪ P = Finset.univ := by
      ext i; simp only [Z, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => Classical.em (isZero i)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  by_cases hP : 6 < P.card
  · left
    have hcard : (Finset.univ : Finset (Fin 6)).card < P.card := by simpa using hP
    obtain ⟨i, hi, j, hj, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hi, hj, heq⟩
    · exact ⟨j, i, h, hj, hi, heq.symm⟩
  · right
    have hZ : 2 < Z.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hZ
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have hpair : ∀ x y z : Fin 9, x < y → y < z → isZero x → isZero y → isZero z →
        ∃ i j : Fin 9, i < j ∧ 2 * (j.val - i.val) ≤ 8 ∧ isZero i ∧ isZero j := by
      intro x y z hxy hyz hx hy hz
      by_cases h1 : 2 * (y.val - x.val) ≤ 8
      · exact ⟨x, y, hxy, h1, hx, hy⟩
      · exact ⟨y, z, hyz, by have := x.isLt; have := y.isLt; have := z.isLt; have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega, hy, hz⟩
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact hpair a b c h1 h2 ha hb hc
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · exact hpair a c b h3 h2 ha hc hb
        · exact hpair c a b h3 h1 hc ha hb
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · exact hpair b a c h1 h2 hb ha hc
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact hpair b c a h3 h2 hb hc ha
        · exact hpair c b a h3 h1 hc hb ha

private lemma classify_pos {n : ℕ} {t1 t2 t3 : ℕ × ℕ × ℕ}
    (hall : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 ∨ t = t3)
    {W : ℍ[ℤ]} (hre : W.re = 0) (hnorm : normSq W = (n : ℤ))
    (hprim : ∃ a b c : ℤ, a * W.imI + b * W.imJ + c * W.imK = 1)
    (hnz : W.imI ≠ 0 ∧ W.imJ ≠ 0 ∧ W.imK ≠ 0) :
    ∃ (c : Fin 6) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E)) ∨
       (c = 4 ∧ E * W = (show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E) ∨
       (c = 5 ∧ E * W = -((show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E))) := by
  have hsum : W.imI.natAbs ^ 2 + W.imJ.natAbs ^ 2 + W.imK.natAbs ^ 2 = n := by
    rw [normSq_def', hre] at hnorm
    have hZ : (W.imI.natAbs : ℤ) ^ 2 + (W.imJ.natAbs : ℤ) ^ 2 + (W.imK.natAbs : ℤ) ^ 2 = (n : ℤ) := by
      simp only [Int.natCast_natAbs, sq_abs]
      simpa using hnorm
    exact_mod_cast hZ
  have hgcd_raw : Nat.gcd W.imI.natAbs (Nat.gcd W.imJ.natAbs W.imK.natAbs) = 1 :=
    gcd_one_of_bezout hprim
  obtain ⟨a, b, c, hab, hbc, hsq, hperm⟩ := th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  have hpos_a : 0 < a := by
    have h1 : 0 < W.imI.natAbs := Int.natAbs_pos.mpr hnz.1
    have h2 : 0 < W.imJ.natAbs := Int.natAbs_pos.mpr hnz.2.1
    have h3 : 0 < W.imK.natAbs := Int.natAbs_pos.mpr hnz.2.2
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hgcd_abc : Nat.gcd a (Nat.gcd b c) = 1 := by
    have hperm_gcd : ∀ x y z : ℕ, Nat.gcd x (Nat.gcd y z) = 1 →
        Nat.gcd x (Nat.gcd z y) = 1 ∧ Nat.gcd y (Nat.gcd x z) = 1 ∧
        Nat.gcd y (Nat.gcd z x) = 1 ∧ Nat.gcd z (Nat.gcd x y) = 1 ∧
        Nat.gcd z (Nat.gcd y x) = 1 := by
      intro x y z h
      refine ⟨by rwa [Nat.gcd_comm z y], by rwa [Nat.gcd_left_comm],
        by rw [Nat.gcd_comm z x, Nat.gcd_left_comm]; exact h,
        by rw [Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h,
        by rw [Nat.gcd_comm y x, Nat.gcd_left_comm, Nat.gcd_comm z y]; exact h⟩
    have hp := hperm_gcd _ _ _ hgcd_raw
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hgcd_raw
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.2
  have hmem := hall (a, b, c) ⟨hpos_a, hab, hbc, hsq.trans hsum, hgcd_abc⟩
  obtain ⟨E, hEN, hEW⟩ := th_lift a b c W.imI W.imJ W.imK hperm
  have hW_eq : W = (show ℍ[ℤ] from ⟨0, W.imI, W.imJ, W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hre | rfl
  rw [← hW_eq] at hEW
  rcases hmem with heq | heq | heq
  · have h1 : a = t1.1 := congrArg Prod.fst heq
    have h2 : b = t1.2.1 := congrArg (fun p => p.2.1) heq
    have h3 : c = t1.2.2 := congrArg (fun p => p.2.2) heq
    rw [h1, h2, h3] at hEW
    rcases hEW with hpos | hneg
    · exact ⟨0, E, hEN, Or.inl ⟨rfl, hpos⟩⟩
    · exact ⟨1, E, hEN, Or.inr (Or.inl ⟨rfl, hneg⟩)⟩
  · have h1 : a = t2.1 := congrArg Prod.fst heq
    have h2 : b = t2.2.1 := congrArg (fun p => p.2.1) heq
    have h3 : c = t2.2.2 := congrArg (fun p => p.2.2) heq
    rw [h1, h2, h3] at hEW
    rcases hEW with hpos | hneg
    · exact ⟨2, E, hEN, Or.inr (Or.inr (Or.inl ⟨rfl, hpos⟩))⟩
    · exact ⟨3, E, hEN, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hneg⟩)))⟩
  · have h1 : a = t3.1 := congrArg Prod.fst heq
    have h2 : b = t3.2.1 := congrArg (fun p => p.2.1) heq
    have h3 : c = t3.2.2 := congrArg (fun p => p.2.2) heq
    rw [h1, h2, h3] at hEW
    rcases hEW with hpos | hneg
    · exact ⟨4, E, hEN, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpos⟩))))⟩
    · exact ⟨5, E, hEN, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hneg⟩))))⟩

theorem init_of_encard_eq_three {n : ℕ} {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3) :
    ∃ V : ℍ[ℤ], V.re = 0 ∧ normSq V = (n : ℤ) ∧
      ∃ a b c : ℤ, a * V.imI + b * V.imJ + c * V.imK = 1 := by
  obtain ⟨t1, -, -, ht1, -⟩ := exists_three_of_encard_eq_three hcard
  obtain ⟨-, -, -, hsum, hgcd⟩ := (hSdef t1).mp ht1
  let V : ℍ[ℤ] := ⟨0, t1.1, t1.2.1, t1.2.2⟩
  refine ⟨V, rfl, ?_, bezout3 hgcd⟩
  have hZ : (t1.1 : ℤ) ^ 2 + (t1.2.1 : ℤ) ^ 2 + (t1.2.2 : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum
  change normSq V = (n : ℤ)
  rw [normSq_def']
  simpa [V] using hZ

theorem contra_seven_pos {n : ℕ}
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3)
    (W : Fin 7 → ℍ[ℤ])
    (hW : ∀ i : Fin 7, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      (∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1) ∧
      (W i).imI ≠ 0 ∧ (W i).imJ ≠ 0 ∧ (W i).imK ≠ 0)
    (hno_trans : ∀ i j : Fin 7, i < j →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E) :
    False := by
  obtain ⟨t1, t2, t3, -, hall⟩ := exists_three_of_encard_eq_three hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 ∨ t = t3 := fun t ht => hall t ((hSdef t).mpr ht)
  have hex : ∀ i : Fin 7, ∃ (c : Fin 6) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E)) ∨
       (c = 4 ∧ E * W i = (show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E) ∨
       (c = 5 ∧ E * W i = -((show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E))) := by
    intro i
    obtain ⟨hre, hnorm, hprim, hnz1, hnz2, hnz3⟩ := hW i
    exact classify_pos hall' hre hnorm hprim ⟨hnz1, hnz2, hnz3⟩
  choose cls E hEN hEW using hex
  obtain ⟨i, j, hij, heq⟩ := pigeonhole_6 cls
  have hi := hEW i; have hj := hEW j
  rw [heq] at hi
  rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
  all_goals (
    rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
    all_goals first
      | (rw [h0] at h1; exact absurd h1 (by decide))
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inl ⟨hi, hj⟩);
         exact hno_trans i j hij E' hE'N hE'W)
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inr ⟨hi, hj⟩);
         exact hno_trans i j hij E' hE'N hE'W))

theorem contra_from_walk_six {n : ℕ} (h4 : n % 4 = 3)
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3)
    (W : ℕ → ℍ[ℤ])
    (hW : ∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      ∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1)
    (hno_trans : ∀ i j : ℕ, i < j → j ≤ 6 →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E) :
    False := by
  obtain ⟨t1, t2, t3, -, hall⟩ := exists_three_of_encard_eq_three hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 ∨ t = t3 := fun t ht => hall t ((hSdef t).mpr ht)
  have hex : ∀ i : Fin 7, ∃ (c : Fin 6) (E : ℍ[ℤ]),
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E)) ∨
       (c = 4 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E) ∨
       (c = 5 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E))) := by
    intro i
    obtain ⟨hre, hnorm, hprim⟩ := hW i.val
    exact classify_pos hall' hre hnorm hprim (no_zero_of_mod4_eq_three h4 hre hnorm)
  choose cls E hEN hEW using hex
  obtain ⟨i, j, hij, heq⟩ := pigeonhole_6 cls
  have hi := hEW i; have hj := hEW j
  rw [heq] at hi
  rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
  all_goals (
    rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
    all_goals first
      | (rw [h0] at h1; exact absurd h1 (by decide))
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inl ⟨hi, hj⟩);
         exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W)
      | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient (hEN i) (hEN j) (Or.inr ⟨hi, hj⟩);
         exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W))

theorem contra_from_walk_eight {n : ℕ}
    {S : Set (ℕ × ℕ × ℕ)}
    (hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3)
    (W : ℕ → ℍ[ℤ])
    (hW : ∀ i : ℕ, (W i).re = 0 ∧ normSq (W i) = (n : ℤ) ∧
      ∃ a b c : ℤ, a * (W i).imI + b * (W i).imJ + c * (W i).imK = 1)
    (hno_trans : ∀ i j : ℕ, i < j → j ≤ 8 →
      ∀ E : ℍ[ℤ], (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) → E * W j ≠ W i * E)
    (hno_rev : ∀ i j : ℕ, i < j → j ≤ 8 → 2 * (j - i) ≤ 8 →
      ∀ E F : ℍ[ℤ], normSq E = 1 → normSq F = 1 →
        E * W i = -(W i * E) → F * W j ≠ -(W j * F)) :
    False := by
  classical
  obtain ⟨t1, t2, t3, -, hall⟩ := exists_three_of_encard_eq_three hcard
  have hall' : ∀ t : ℕ × ℕ × ℕ,
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 →
      t = t1 ∨ t = t2 ∨ t = t3 := fun t ht => hall t ((hSdef t).mpr ht)
  let isZero : Fin 9 → Prop := fun i => (W i.val).imI = 0 ∨ (W i.val).imJ = 0 ∨ (W i.val).imK = 0
  have hex : ∀ i : Fin 9, ∃ (c : Fin 6) (E : ℍ[ℤ]),
      ¬ isZero i →
      (normSq E = 1 ∨ normSq E = 2 ∨ normSq E = 4) ∧
      ((c = 0 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E) ∨
       (c = 1 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t1.1, t1.2.1, t1.2.2⟩) * E)) ∨
       (c = 2 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E) ∨
       (c = 3 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t2.1, t2.2.1, t2.2.2⟩) * E)) ∨
       (c = 4 ∧ E * W i.val = (show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E) ∨
       (c = 5 ∧ E * W i.val = -((show ℍ[ℤ] from ⟨0, t3.1, t3.2.1, t3.2.2⟩) * E))) := by
    intro i
    by_cases hz : isZero i
    · exact ⟨0, 1, fun hnz => absurd hz hnz⟩
    · obtain ⟨hre, hnorm, hprim⟩ := hW i.val
      have hnz : (W i.val).imI ≠ 0 ∧ (W i.val).imJ ≠ 0 ∧ (W i.val).imK ≠ 0 := by
        dsimp only [isZero] at hz; tauto
      obtain ⟨c, E, hEN, hEW⟩ := classify_pos hall' hre hnorm hprim hnz
      exact ⟨c, E, fun _ => ⟨hEN, hEW⟩⟩
  choose cls E hEprop using hex
  rcases pigeonhole_9 isZero cls with ⟨i, j, hij, hnzi, hnzj, heq⟩ | ⟨i, j, hij, hdist, hzi, hzj⟩
  · obtain ⟨hENi, hi⟩ := hEprop i hnzi
    obtain ⟨hENj, hj⟩ := hEprop j hnzj
    rw [heq] at hi
    rcases hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
    all_goals (
      rcases hj with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩
      all_goals first
        | (rw [h0] at h1; exact absurd h1 (by decide))
        | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient hENi hENj (Or.inl ⟨hi, hj⟩);
           exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W)
        | (obtain ⟨E', hE'N, hE'W⟩ := compose_same_orient hENi hENj (Or.inr ⟨hi, hj⟩);
           exact hno_trans i.val j.val hij (by omega) E' hE'N hE'W))
  · obtain ⟨Ei, hEiN, hEiW⟩ := zero_reverser (hW i.val).1 hzi
    obtain ⟨Ej, hEjN, hEjW⟩ := zero_reverser (hW j.val).1 hzj
    exact hno_rev i.val j.val hij (by omega) hdist Ei Ej hEiN hEjN hEiW hEjW

end WalkInd

namespace OMA.R_oeis_a223734_R1_H3_R1_H2_R1

open OMA.S_oeis_a223734 OMA.R_oeis_a223734_R1_H3_R1

/-- Remaining `n > 6000` with `n ≡ 3 (mod 8)` that have no odd split prime `p` with `4 * p ^ 6 < n`
and no three distinct odd split primes `p` with `4 * p ^ 2 < n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n % 8 = 3 →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6) →
    (¬ ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ)) →
    ¬ IsTerm n

/-- Remaining `n > 6000` with `n % 4 = 1 ∨ n % 4 = 2` that have no odd split prime `p` with
`4 * p ^ 8 < n` and no four distinct odd split primes `p` with `4 * p ^ 2 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → (n % 4 = 1 ∨ n % 4 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8) →
    (¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ)) →
    ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a223734_R1_H3_R1.H2 := by
  intro hH1 hH2 n hn h8 h4 hterm
  have hSdef : ∀ t : ℕ × ℕ × ℕ, t ∈ reps n ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 :=
    fun _ => Iff.rfl
  obtain ⟨V, hv, hnorm, hprim⟩ := WalkInd.init_of_encard_eq_three hSdef hterm.2
  have hcases : n % 8 = 3 ∨ (n % 4 = 1 ∨ n % 4 = 2) := by omega
  rcases hcases with h83 | h12
  · have hmod4 : n % 4 = 3 := by omega
    by_cases h6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
        (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6
    · by_cases h3 : ∃ P : Fin 3 → ℕ, Function.Injective P ∧
          ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
            ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ)
      · obtain ⟨P, hinj, hs⟩ := h3
        obtain ⟨W, hW, hno⟩ := WalkTheory.many_three hmod4 P hinj hs V hv hnorm hprim
        exact WalkInd.contra_seven_pos hSdef hterm.2 W hW hno
      · exact hH1 n hn h83 h6 h3 hterm
    · push_neg at h6
      obtain ⟨p, hp, ho, ⟨t, ht, hd⟩, hlt⟩ := h6
      obtain ⟨W, -, hW, hno, -⟩ := WalkTheory.walk hp ho ht hd hlt V hv hnorm hprim
      exact WalkInd.contra_from_walk_six hmod4 hSdef hterm.2 W hW hno
  · by_cases h8p : ∀ p : ℕ, p.Prime → p ≠ 2 →
        (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8
    · by_cases h4p : ∃ P : Fin 4 → ℕ, Function.Injective P ∧
          ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
            ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ)
      · obtain ⟨P, hinj, hs⟩ := h4p
        obtain ⟨W, hW, hno⟩ := WalkTheory.many P hinj hs V hv hnorm hprim
        exact WalkInd.contra_seven_pos hSdef hterm.2 W hW hno
      · exact hH2 n hn h12 h8p h4p hterm
    · push_neg at h8p
      obtain ⟨p, hp, ho, ⟨t, ht, hd⟩, hlt⟩ := h8p
      obtain ⟨W, -, hW, hno, hrev⟩ := WalkTheory.walk hp ho ht hd hlt V hv hnorm hprim
      exact WalkInd.contra_from_walk_eight hSdef hterm.2 W hW hno hrev

end OMA.R_oeis_a223734_R1_H3_R1_H2_R1
