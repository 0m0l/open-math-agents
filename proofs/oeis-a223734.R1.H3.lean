import OMAReductions.R_oeis_a223734_R1
import Mathlib
section
namespace OMA.R_oeis_a223734_R1_H3_R1
open OMA.S_oeis_a223734
def H1 : Prop := ∀ n : ℕ, 6000 < n → (n % 8 = 7 ∨ n % 4 = 0) → ¬ IsTerm n
def H2 : Prop := ∀ n : ℕ, 6000 < n → n % 8 ≠ 7 → n % 4 ≠ 0 → ¬ IsTerm n
theorem main : H1 → H2 → OMA.R_oeis_a223734_R1.H3 := by
  intro h1 h2 n hn
  by_cases c : n % 8 = 7 ∨ n % 4 = 0
  · exact h1 n hn c
  · push_neg at c
    exact h2 n hn c.1 c.2
end OMA.R_oeis_a223734_R1_H3_R1
end
section
open OMA.S_oeis_a223734
lemma OMA.A223734.two_dvd (t : ℕ) (ht : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 2) : 2 ∣ t := by
  rw [← ZMod.natCast_mod t 4] at ht
  have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases this with e | e | e | e
  · omega
  · rw [e] at ht; exact absurd ht (by decide)
  · omega
  · rw [e] at ht; exact absurd ht (by decide)
theorem sub_H1 : OMA.R_oeis_a223734_R1_H3_R1.H1 := by
  intro n _ hc ⟨_, h3⟩
  have hempty : reps n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [reps, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, hs, hg⟩
    have hz8 := congrArg (Nat.cast : ℕ → ZMod 8) hs
    have hz4 := congrArg (Nat.cast : ℕ → ZMod 4) hs
    push_cast at hz8 hz4
    rcases hc with h7 | h4
    · rw [← ZMod.natCast_mod n 8, h7] at hz8
      have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ ((7 : ℕ) : ZMod 8) := by decide
      exact key _ _ _ hz8
    · rw [(ZMod.natCast_eq_zero_iff n 4).mpr (Nat.dvd_of_mod_eq_zero h4)] at hz4
      have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
          (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
      obtain ⟨hx, hy, hz⟩ := key _ _ _ hz4
      have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) :=
        Nat.dvd_gcd (OMA.A223734.two_dvd x hx)
          (Nat.dvd_gcd (OMA.A223734.two_dvd y hy) (OMA.A223734.two_dvd z hz))
      rw [hg] at h2
      omega
  rw [hempty, Set.encard_empty] at h3
  simp at h3
end
section
section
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
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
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
def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n % 8 = 3 →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6) →
    (¬ ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ)) →
    ¬ IsTerm n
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
end
section
namespace PackingTheory223
open Quaternion OMA.S_oeis_a223734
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
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply w_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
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
private theorem w_coord {x y z A B C a b c : ℤ}
    (hab : a*A+b*B+c*C=1) (h₁ : y*C-z*B = B*z-C*y)
    (h₂ : z*A-x*C = C*x-A*z) (h₃ : x*B-y*A = A*y-B*x) :
    x = (a*x+b*y+c*z)*A ∧ y = (a*x+b*y+c*z)*B ∧ z = (a*x+b*y+c*z)*C := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  · linear_combination -2*x*hab + b*h₃ - c*h₂
  · linear_combination -2*y*hab + c*h₁ - a*h₃
  · linear_combination -2*z*hab + a*h₂ - b*h₁
private theorem th_nd {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℤ}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) : ¬ (p:ℤ) ∣ k := by
  have ht : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have he := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  rcases hk with rfl|rfl|rfl
  · intro h; exact ht (dvd_trans h (one_dvd _))
  · exact ht
  · intro h; exact ht (he.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by norm_num; exact h))
private theorem th_not_sq {p : ℕ} (hp : p.Prime) {k a : ℤ}
    (h : ¬ (p:ℤ) ∣ k) : a^2 ≠ k*p := by
  intro he
  have ht := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  obtain ⟨b,hb⟩ := ht.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he]; exact dvd_mul_left _ _)
  apply h
  use b^2
  apply mul_left_cancel₀ ht.ne_zero
  rw [mul_comm (p:ℤ) k, ← he, hb]
  ring
private theorem ax_coord {V q : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) : q = Quaternion.coe q.re +
        (a*q.imI + b*q.imJ + c*q.imK) • V := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  apply Quaternion.ext
  · simp [hv]
  · simpa using hx
  · simpa using hy
  · simpa using hz
private theorem ax_pair {V u v : ℍ[ℤ]} (hv : V.re=0)
    {e : ℤ} (hu : u*V = e • (V*u)) (hw : v*V = e • (V*v)) :
    star u*v*V = V*(star u*v) := by
  have h := congrArg star hu
  rw [star_mul,Quaternion.star_eq_neg.mpr hv,neg_mul,Quaternion.star_smul,star_mul,
    Quaternion.star_eq_neg.mpr hv,mul_neg,smul_neg,neg_inj] at h
  rw [mul_assoc,hw,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← h,mul_assoc]
private theorem ax_norm {V q : ℍ[ℤ]} (hv : V.re=0)
    {x y : ℤ} (he : q = Quaternion.coe x + y • V) :
    normSq q = x^2 + normSq V*y^2 := by
  rw [he,normSq_def',normSq_def',hv]
  simp [hv]
  ring
private theorem ax_det {V q r : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    {x y z w : ℤ} (hq : q = Quaternion.coe x + y • V) (hr : r = Quaternion.coe z + w • V) :
    a*(star q*r).imI + b*(star q*r).imJ + c*(star q*r).imK = x*w-y*z := by
  rw [hq,hr]
  simp only [imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_add,imI_add,imJ_add,imK_add,re_coe,imI_coe,imJ_coe,imK_coe,re_smul,
    imI_smul,imJ_smul,imK_smul,smul_eq_mul,hv]
  linear_combination (x*w-y*z)*hab
private theorem ax_distinct {p q : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hq : q.Prime) (hne : p≠q)
    {u v : ℍ[ℤ]}
    (hu : normSq u=p ∨ normSq u=2*(p:ℤ) ∨ normSq u=4*(p:ℤ))
    (hw : normSq v=q ∨ normSq v=2*(q:ℤ) ∨ normSq v=4*(q:ℤ))
    (x : ℤ) : star u*v ≠ Quaternion.coe x := by
  intro he
  have hf := congrArg normSq he
  rw [map_mul,normSq_star,normSq_coe] at hf
  have hd : ¬ (p:ℤ) ∣ q := by
    intro h
    exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast h) |>.resolve_left hp.ne_one)
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2 := th_nd (k:=2) hp (by omega) (by simp)
  have h4 := th_nd (k:=4) hp (by omega) (by simp)
  have hn : ¬ (p:ℤ) ∣ normSq v := by
    rcases hw with h|h|h <;> rw [h]
    · exact hd
    · exact hpr.not_dvd_mul h2 hd
    · exact hpr.not_dvd_mul h4 hd
  rcases hu with h|h|h <;> rw [h] at hf
  · exact th_not_sq (a:=x) hp hn (by rw [← hf,mul_comm])
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h2 hn) (by rw [← hf]; ring)
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h4 hn) (by rw [← hf]; ring)
private theorem return_norm {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {t : ℤ}
    (ht : ¬ (p:ℤ) ∣ t) {V W Q z : ℍ[ℤ]} (hv : V.re=0)
    (hprim : ∃ a b c : ℤ, a*V.imI + b*V.imJ + c*V.imK = 1)
    (hpath : W*Q = Q*V) (hq : ∀ a : ℍ[ℤ], Q ≠ (p:ℤ) • a)
    (he : W*Q = t • Q + (p:ℤ) • z) (h0 : normSq Q ≠ 0)
    (hn : 1 < normSq V) (E F : ℍ[ℤ]) (hE : normSq E = 1)
    (hF : normSq F = 1) (h₁ : E * V = -(V * E)) (h₂ : F * W = -(W * F))
    (hNQ : normSq Q = (p:ℤ)) (hroot : (p:ℤ) ∣ t^2 + normSq V) :
    ∃ a b : ℤ, a^2 + normSq V*b^2 = (p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ a := by
  have hf : W*F = -(F*W) := by rw [h₂,neg_neg]
  have hB : normSq (F*Q*E) = normSq Q := by rw [map_mul,map_mul,hE,hF,one_mul,mul_one]
  have hw : W*(F*Q*E) = F*Q*E*V := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,hpath,
      ← mul_assoc F Q V,neg_mul,mul_assoc (F*Q) E V,h₁,mul_neg,mul_assoc]
  have hh : W*(F*Q*E) = -(t • (F*Q*E)) + (p:ℤ) • (-(F*z*E)) := by
    rw [← mul_assoc,← mul_assoc,hf,neg_mul,mul_assoc F W Q,he,mul_add,
      mul_smul_comm,mul_smul_comm,neg_mul,add_mul,smul_mul_assoc,smul_mul_assoc,neg_add,smul_neg]
  let B := F*Q*E
  have hpath' : W*B = B*V := hw
  have hN : normSq B = normSq Q := hB
  have hqw : star Q*W = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0)
    rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  have hc : star Q*B*V = V*(star Q*B) := by
    rw [mul_assoc,← hpath',← mul_assoc,hqw,mul_assoc]
  have hbn : normSq (star Q*B) = normSq Q^2 := by rw [map_mul,normSq_star,hN,sq]
  obtain ⟨l,m,r,hbez⟩ := hprim
  let a := (star Q*B).re
  let b := l*(star Q*B).imI+m*(star Q*B).imJ+r*(star Q*B).imK
  have hc' : star Q*B = Quaternion.coe a + b • V := ax_coord hv hbez hc
  have hn' := (ax_norm hv hc').symm.trans hbn
  rw [hNQ] at hn'
  refine ⟨a,b,hn',?_⟩
  intro ha
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hdiv : (p:ℤ)^2 ∣ normSq V*b^2 := by
    rw [show normSq V*b^2 = (p:ℤ)^2-a^2 by linarith only [hn']]
    exact dvd_sub dvd_rfl (pow_dvd_pow_of_dvd ha _)
  have hb : (p:ℤ) ∣ b := by
    have hn0 : ¬ (p:ℤ) ∣ normSq V := by
      intro hd
      exact ht (hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ t^2 from by
        have := dvd_sub hroot hd
        simpa using this))
    exact hpr.dvd_of_dvd_pow ((hpr.dvd_or_dvd
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdiv)).resolve_left hn0)
  have hb0 : b = 0 := by
    obtain ⟨c,hc0⟩ := hb
    by_contra hb0
    have hc1 : 1 ≤ c^2 := by
      have hh := sq_pos_of_ne_zero (show c ≠ 0 by rintro rfl; simp [hc0] at hb0)
      omega
    have hpp := sq_pos_of_ne_zero hpr.ne_zero
    have hh := mul_le_mul_of_nonneg_left hc1 hpp.le
    rw [hc0,mul_pow] at hn'
    nlinarith only [hn',hh,hpp,mul_lt_mul_of_pos_right hn
      (show 0 < (p:ℤ)^2*c^2 by nlinarith only [hpp,hh]),sq_nonneg a]
  rw [hb0,zero_smul,add_zero] at hc'
  have hs : star Q*B = Quaternion.coe (star Q*B).re := hc'
  have hsame : B = Q ∨ B = -Q := by
    have he' : (star Q*B).re^2 = normSq Q^2 := by rw [← normSq_coe,← hs,hbn]
    have hu : normSq Q • B = (star Q*B).re • Q := by
      rw [← coe_mul_eq_smul,← self_mul_star,mul_assoc,hs,mul_coe_eq_smul,re_coe]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
    · rw [h] at hu
      exact Or.inl (smul_right_injective _ h0 hu)
    · rw [h,neg_smul,← smul_neg] at hu
      exact Or.inr (smul_right_injective _ h0 hu)
  change F*Q*E = Q ∨ F*Q*E = -Q at hsame
  rcases hsame with h|h
  · rw [h] at hh
    exact w_opposite hp ho ht hq he hh
  · rw [h,mul_neg,smul_neg,neg_neg,smul_neg] at hh
    apply w_opposite hp ho ht hq he (r:=F*z*E)
    rw [neg_eq_iff_eq_neg.mp hh,neg_add,neg_neg]
private theorem root_sign {p : ℕ} (hp : p.Prime) {n a b t : ℤ}
    (ht : (p:ℤ) ∣ t^2+n) (hab : a^2+n*b^2 = (p:ℤ)^2) :
    ∃ c : ℤ, a^2+n*c^2 = (p:ℤ)^2 ∧ (p:ℤ) ∣ a+c*t := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : (a+b*t)*(a+(-b)*t) = (p:ℤ)^2 - (t^2+n)*b^2 := by linear_combination hab
  rcases hpr.dvd_or_dvd (show (p:ℤ) ∣ (a+b*t)*(a+(-b)*t) by
    rw [he]; exact dvd_sub (dvd_pow_self _ (by decide)) (dvd_mul_of_dvd_left ht _)) with h|h
  · exact ⟨b,hab,h⟩
  · exact ⟨-b,by rw [neg_sq,hab],h⟩
private theorem unit_rev {X U : ℍ[ℤ]} (hx : X.re=0)
    (hu : normSq U = 1) (he : U*X = -(X*U)) :
    X.imI = 0 ∨ X.imJ = 0 ∨ X.imK = 0 := by
  have hr := congrArg QuaternionAlgebra.re he
  have hi := congrArg QuaternionAlgebra.imI he
  simp only [re_mul,re_neg,imI_mul,imI_neg,hx] at hr hi
  rw [normSq_def'] at hu
  by_contra! h
  have hz : U.re = 0 :=
    (mul_eq_zero.mp (show U.re*X.imI=0 by linarith only [hi])).resolve_right h.1
  have hd : U.imI*X.imI+U.imJ*X.imJ+U.imK*X.imK=0 := by linarith only [hr]
  rw [hz] at hu
  have pos (x : ℤ) (hh : x ≠ 0) : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hh; omega
  by_cases hu1 : U.imI = 0
  · rw [hu1,zero_mul,zero_add] at hd
    by_cases hu2 : U.imJ = 0
    · rw [hu2,zero_mul,zero_add] at hd
      have hu3 := (mul_eq_zero.mp hd).resolve_right h.2.2
      norm_num [hu1,hu2,hu3] at hu
    · have hu3 : U.imK = 0 := by
        by_contra hn
        nlinarith only [hu,pos _ hu2,pos _ hn,sq_nonneg U.imI]
      rw [hu3,zero_mul,add_zero] at hd
      exact (mul_ne_zero hu2 h.2.1) hd
  · have hu2 : U.imJ = 0 := by
      by_contra hn
      nlinarith only [hu,pos _ hu1,pos _ hn,sq_nonneg U.imK]
    have hu3 : U.imK = 0 := by
      by_contra hn
      nlinarith only [hu,pos _ hu1,pos _ hn,sq_nonneg U.imJ]
    rw [hu2,hu3,zero_mul,zero_mul,add_zero,add_zero] at hd
    exact (mul_ne_zero hu1 h.1) hd
private theorem pull_back {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b t : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (ht : (p:ℤ) ∣ a+b*t)
    {X Y B z G : ℍ[ℤ]} (hx : X.re=0) (hn : a^2 + normSq X*b^2 = (p:ℤ)^2)
    (hB : normSq B = (p:ℤ)) (hpath : Y*B = B*X) (he : Y*B = t • B + (p:ℤ) • z)
    (hG : normSq G = 1) (hg : G*Y = -(Y*G)) :
    X.imI=0 ∨ X.imJ=0 ∨ X.imK=0 := by
  let A := Quaternion.coe a + b • X
  let L := star B*G*B
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hB0 : normSq B ≠ 0 := by rw [hB]; exact hp0
  have hnA : normSq A = (p:ℤ)^2 := (ax_norm hx (x:=a) (y:=b) rfl).trans hn
  have hdiv : ∃ T : ℍ[ℤ], B*A = (p:ℤ) • T := by
    obtain ⟨r,hr⟩ := ht
    use r • B + b • z
    dsimp only [A]
    rw [mul_add,mul_coe_eq_smul,mul_smul_comm,← hpath,he,
      show a = (p:ℤ)*r-b*t by linarith only [hr]]
    module
  have hl : L*X = -(X*L) := by
    have hh : star B*Y = X*star B := by
      apply mul_right_cancel₀ (normSq_ne_zero.mp hB0)
      rw [mul_assoc,hpath,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
    dsimp only [L]
    rw [mul_assoc,← hpath,← mul_assoc,mul_assoc (star B) G Y,hg,mul_neg,
      ← mul_assoc,hh,neg_mul,mul_assoc,mul_assoc,mul_assoc]
  have hA : star A*L = L*A := by
    dsimp only [A]
    rw [star_add,star_coe,Quaternion.star_smul,Quaternion.star_eq_neg.mpr hx,add_mul,
      coe_mul_eq_smul,smul_mul_assoc,neg_mul,mul_add,mul_coe_eq_smul,mul_smul_comm,hl]
  have hc : star A+A = Quaternion.coe (2*a) := by
    apply Quaternion.ext <;> simp [A,hx] <;> ring
  have hh : L*A*A + (p:ℤ)^2 • L = (2*a) • (L*A) := by
    calc
      _ = L*(A*A + star A*A) := by
        rw [star_mul_self,hnA,mul_add L (A*A),mul_coe_eq_smul,mul_assoc L A A]
      _ = _ := by
        rw [add_comm (A*A),← add_mul,hc,coe_mul_eq_smul,mul_smul_comm]
  obtain ⟨T,hT⟩ := hdiv
  have hdiv2 : (2*a) • (L*A) = (p:ℤ)^2 • (star T*G*T + L) := by
    have hh' : L*A*A = star (B*A)*G*(B*A) := by
      rw [← hA,star_mul]
      simp only [L,mul_assoc]
    rw [← hh,hh',hT,Quaternion.star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      ← mul_smul,sq,smul_add]
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨u,v,huv⟩ : IsCoprime (2*a) ((p:ℤ)^2) := (w_inv hp (hpr.not_dvd_mul (w_nd2 hp ho) ha)).pow_right
  let U := u • (star T*G*T + L) + v • (L*A)
  have hu : L*A = (p:ℤ)^2 • U := by
    calc
      _ = (u*(2*a)+v*(p:ℤ)^2) • (L*A) := by rw [huv,one_smul]
      _ = _ := by rw [add_smul,mul_smul,hdiv2]; dsimp only [U]; module
  apply unit_rev (U:=U) hx
  · have hu' := congrArg normSq hu
    rw [map_mul,hnA,normSq_smul,show normSq L = (p:ℤ)^2 by
      dsimp only [L]; rw [map_mul,map_mul,normSq_star,hG,hB,mul_one,sq]] at hu'
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hp0))
    rw [mul_one,← hu',← sq]
  · have hax : A*X = X*A := by
      dsimp only [A]
      rw [add_mul,mul_add,coe_mul_eq_smul,mul_coe_eq_smul,smul_mul_assoc,mul_smul_comm]
    apply smul_right_injective _ (pow_ne_zero 2 hp0)
    change (p:ℤ)^2 • (U*X) = (p:ℤ)^2 • (-(X*U))
    rw [← smul_mul_assoc,← hu,mul_assoc,hax,← mul_assoc,hl,neg_mul,mul_assoc,
      hu,smul_neg,← mul_smul_comm]
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj
private theorem chart (P : Finset ℕ) (u v : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 
      (u i^2+v i^2)*(u j^2+v j^2) ≤ (B*(u i*v j-v i*u j))^2)
    (hc : ∀ i ∈ P, |v i| ≤ |u i|) :
    (P.card : ℝ) ≤ 2*B + 1 := by
  let f (i : P) := B*(1-v i/u i)
  have hu (i : P) : u i ≠ 0 := by
    intro h
    have hh := hc i i.property
    rw [h,abs_zero,abs_nonpos_iff] at hh
    have he := hn i i.property
    simp [h,hh] at he
  have hh (i : P) : -1 ≤ v i/u i ∧ v i/u i ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (hu i)),one_mul]
    exact hc i i.property
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hh i).2)
  have h1 (i : P) : f i ≤ 2*B := by
    dsimp only [f]
    nlinarith only [mul_le_mul_of_nonneg_left (hh i).1 hB.le]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    have hb : |u i * u j| ≤ B * |u i*v j-v i*u j| := by
      rw [← abs_of_pos hB,← abs_mul,← sq_le_sq]
      calc
        _ = u i^2 * u j^2 := mul_pow _ _ _
        _ ≤ _ := (mul_le_mul (le_add_of_nonneg_right (sq_nonneg (v i)))
          (le_add_of_nonneg_right (sq_nonneg (v j))) (sq_nonneg _) (by positivity)).trans hdet
    have he : f i - f j = B*(u i*v j-v i*u j)/(u i*u j) := by
      dsimp only [f]
      have h := hu i
      have h' := hu j
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos hB,le_div_iff₀ (abs_pos.mpr (mul_ne_zero (hu i) (hu j))),one_mul]
    exact hb
  have h := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at h
  have hu' : (P.card : ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast h
  exact hu'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)
private theorem plane (P : Finset ℕ) (u v : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 
      (u i^2+v i^2)*(u j^2+v j^2) ≤ (B*(u i*v j-v i*u j))^2) :
    (P.card : ℝ) ≤ 4*B + 2 := by
  let f := fun i => |v i| ≤ |u i|
  have h := chart (P.filter f) u v hB
    (fun i hi => hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h' := chart (P.filter (fun i => ¬f i)) v u hB
    (fun i hi => by rw [add_comm]; exact hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj hij => by
      rw [add_comm (v i ^ 2),add_comm (v j ^ 2),← neg_sub (u i*v j),mul_neg,neg_sq]
      exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  have eq := Finset.card_filter_add_card_filter_not (s:=P) f
  rw [← eq,Nat.cast_add]
  linarith
private theorem sq_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega
private theorem scale_bound {n X p q : ℕ} {a b d z k : ℤ}
    (hn : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    (hp : p ≤ X) (hq : q ≤ X) (ha : a=p ∨ a=2*(p:ℤ) ∨ a=4*(p:ℤ))
    (hb : b=q ∨ b=2*(q:ℤ) ∨ b=4*(q:ℤ)) (hd : d ≠ 0)
    (he : a*b = z^2+(n:ℤ)*d^2) :
    a*b ≤ (k*(X:ℤ)*d)^2 := by
  have hX : (p:ℤ)*q ≤ (X:ℤ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hp hq
  have hprod : a*b = (p:ℤ)*q ∨ a*b = 2*((p:ℤ)*q) ∨ a*b = 4*((p:ℤ)*q) ∨
      a*b = 8*((p:ℤ)*q) ∨ a*b = 16*((p:ℤ)*q) := by
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | left; ring1 | right; left; ring1 | right; right; left; ring1 |
        right; right; right; left; ring1 | right; right; right; right; ring1
  have hlo : 1 ≤ d^2 := by have := sq_pos_of_ne_zero hd; omega
  have hx0 := sq_nonneg (X:ℤ)
  have hup : a*b ≤ 16*(X:ℤ)^2 := by rcases hprod with h|h|h|h|h <;> omega
  rw [mul_pow,mul_pow]
  rcases hn with rfl|⟨rfl,hn⟩
  · nlinarith only [hup,mul_le_mul_of_nonneg_left hlo (sq_nonneg (X:ℤ))]
  by_cases hh : d^2 = 1
  · rw [hh] at he ⊢
    rw [mul_one] at he
    have := sq_four z
    norm_num
    rcases hprod with h|h|h|h|h <;> omega
  · have hf := sq_four d
    have hh' : 4 ≤ d^2 := by omega
    nlinarith only [hup,mul_le_mul_of_nonneg_left hh' (sq_nonneg (X:ℤ))]
private theorem pair_move {V T Q R : ℍ[ℤ]} (hq : Q*V=T*Q) (hr : R*V=T*R)
    (h0 : 0 < normSq Q) : star Q*R*V = V*(star Q*R) := by
  have hh : star Q*T = V*star Q := by
    apply mul_right_cancel₀ (normSq_ne_zero.mp h0.ne')
    rw [mul_assoc,← hq,← mul_assoc,star_mul_self,mul_assoc,star_mul_self,coe_commutes]
  rw [mul_assoc,hr,← mul_assoc,hh,mul_assoc]
private theorem ax_one {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    {k : ℤ} (hscale : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    {V T : ℍ[ℤ]} (hv : V.re=0) (hnv : normSq V = (n:ℤ))
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (P : Finset ℕ) (Q : ℕ → ℍ[ℤ])
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hQ : ∀ i ∈ P, normSq (Q i) = i ∨ normSq (Q i) = 2*(i:ℤ) ∨ normSq (Q i) = 4*(i:ℤ))
    (he : ∀ i ∈ P, Q i*V = T*Q i) :
    (P.card : ℝ) ≤ 4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2 := by
  have hk : 0 < k := by omega
  rcases P.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  let U := Q j
  let R (i : ℕ) := star U*Q i
  let x (i : ℕ) := (R i).re
  let y (i : ℕ) := a*(R i).imI+b*(R i).imJ+c*(R i).imK
  have hN (i) (hi : i ∈ P) : 0 < normSq (Q i) := by
    have := hp i hi
    have := hQ i hi
    omega
  have hU : 0 < normSq U := hN j hj
  have hc (i) (hi : i ∈ P) : R i = Quaternion.coe (x i) + y i • V :=
    ax_coord hv hab (pair_move (he j hj) (he i hi) hU)
  have hnr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hlen (i) (hi : i ∈ P) : (x i:ℝ)^2 + ((y i:ℝ)*Real.sqrt n)^2 =
      ((normSq U:ℤ):ℝ)*((normSq (Q i):ℤ):ℝ) := by
    have hh := ax_norm hv (hc i hi)
    change normSq (star U * Q i) = _ at hh
    rw [map_mul,normSq_star,hnv] at hh
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm ((y i:ℝ)^2)]
    exact_mod_cast hh.symm
  apply plane P (fun i => (x i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n) (by positivity)
  · intro i hi
    rw [hlen i hi]
    have := hN i hi
    positivity
  · intro i hi l hl hil
    let D := star (Q i)*Q l
    let d := a*D.imI+b*D.imJ+c*D.imK
    have hh : D = Quaternion.coe D.re + d • V :=
      ax_coord hv hab (pair_move (he i hi) (he l hl) (hN i hi))
    have hd : d ≠ 0 := by
      intro hd0
      rw [hd0,zero_smul,add_zero] at hh
      exact ax_distinct (hp i hi).1 (hp i hi).2.1 (hp l hl).1 hil (hQ i hi) (hQ l hl) _ hh
    have hprod : star (R i)*R l = normSq U • D := by
      dsimp only [R,D]
      rw [star_mul,star_star,mul_assoc,← mul_assoc U,self_mul_star,coe_mul_eq_smul,mul_smul_comm]
    have hdet := ax_det hv hab (hc i hi) (hc l hl)
    rw [hprod,imI_smul,imJ_smul,imK_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hdet
    have hdet' : (x i:ℝ)*y l-(y i:ℝ)*x l = ((normSq U:ℤ):ℝ) * d := by
      have hh' : x i*y l-y i*x l = normSq U * d := by
        dsimp only [d]
        linear_combination -hdet
      exact_mod_cast hh'
    have hnorm := ax_norm hv hh
    change normSq (star (Q i)*Q l) = _ at hnorm
    rw [map_mul,normSq_star,hnv] at hnorm
    have hbound : ((normSq (Q i):ℤ):ℝ)*((normSq (Q l):ℤ):ℝ) ≤ ((k:ℝ)*X*d)^2 := by
      exact_mod_cast scale_bound hscale (hp i hi).2.2 (hp l hl).2.2 (hQ i hi) (hQ l hl) hd hnorm
    rw [hlen i hi,hlen l hl,show (x i:ℝ)*((y l:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*x l =
      ((x i:ℝ)*y l-(y i:ℝ)*x l)*Real.sqrt n by ring, hdet']
    have hrat : (k:ℝ)*X/Real.sqrt n*(((normSq U:ℤ):ℝ)*d*Real.sqrt n) =
        ((normSq U:ℤ):ℝ)*((k:ℝ)*X*d) := by field_simp
    rw [hrat,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg ((normSq U:ℤ):ℝ))]
private def Prim (n : ℕ) (V : ℍ[ℤ]) : Prop :=
  V.re=0 ∧ normSq V = (n:ℤ) ∧ ∃ a b c : ℤ, a*V.imI+b*V.imJ+c*V.imK=1
private def Pos (V : ℍ[ℤ]) : Prop :=
  V.imI ≠ 0 ∧ V.imJ ≠ 0 ∧ V.imK ≠ 0
private def Reach (n : ℕ) (V : ℍ[ℤ]) (p : ℕ) : Prop :=
  ∃ W u : ℍ[ℤ], Prim n W ∧ Pos W ∧ normSq u=(p:ℤ) ∧ W*u=u*V
private theorem rev_of_not_pos {V : ℍ[ℤ]} (hv : V.re=0) (hz : ¬ Pos V) :
    ∃ E : ℍ[ℤ], normSq E = 1 ∧ E*V = -(V*E) := by
  apply zero_reverser hv
  unfold Pos at hz
  tauto
private theorem reach_pair {n p : ℕ} (hn : 6000 < n) (hp : p.Prime) (ho : p ≠ 2)
    {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+(n:ℤ))
    {X V : ℍ[ℤ]} (hX : Prim n X) (hx : Pos X) (hV : Prim n V) (hv : ¬ Pos V) :
    Reach n X p ∨ Reach n V p := by
  obtain ⟨Y,hY,B,z,hB,hBY,heb⟩ := w_step hp ho ht hd X hX.1 hX.2.1 hX.2.2
  obtain ⟨W,hW,Q,r,hQ,hQW,heq⟩ := w_step hp ho ht hd V hV.1 hV.2.1 hV.2.2
  by_cases hy : Pos Y
  · exact Or.inl ⟨Y,B,hY,hy,hB,hBY⟩
  by_cases hw : Pos W
  · exact Or.inr ⟨W,Q,hW,hw,hQ,hQW⟩
  obtain ⟨E,hE,h₁⟩ := rev_of_not_pos hV.1 hv
  obtain ⟨F,hF,h₂⟩ := rev_of_not_pos hW.1 hw
  obtain ⟨G,hG,h₃⟩ := rev_of_not_pos hY.1 hy
  obtain ⟨a,b,hab,ha⟩ := return_norm hp ho ht hV.1 hV.2.2 hQW (w_prim_u hp hQ) heq
    (by rw [hQ]; exact_mod_cast hp.ne_zero) (by rw [hV.2.1]; omega)
    E F hE hF h₁ h₂ hQ (by rw [hV.2.1]; exact hd)
  rw [hV.2.1] at hab
  obtain ⟨c,hc,hdc⟩ := root_sign hp hd hab
  rw [← hX.2.1] at hc
  have hz := pull_back hp ho ha hdc hX.1 hc hB hBY heb hG h₃
  unfold Pos at hx
  tauto
private theorem reach_count {n X : ℕ} (hn : 0 < n) (hX : 0 < X) (hterm : IsTerm n)
    {k : ℤ} (hscale : k=4 ∨ (k=2 ∧ (n%4=1 ∨ n%4=2)))
    {V : ℍ[ℤ]} (hv : Prim n V)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hr : ∀ i ∈ P, Reach n V i) :
    (P.card : ℝ) ≤ 6*(4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2) := by
  classical
  obtain ⟨t1,t2,t3,_,hall⟩ := exists_three_of_encard_eq_three hterm.2
  let Z (t : ℕ × ℕ × ℕ) : ℍ[ℤ] := ⟨0,t.1,t.2.1,t.2.2⟩
  let T : Fin 6 → ℍ[ℤ] := ![Z t1,-Z t1,Z t2,-Z t2,Z t3,-Z t3]
  have hex : ∀ i ∈ P, ∃ (j : Fin 6) (Q : ℍ[ℤ]),
      (normSq Q=i ∨ normSq Q=2*(i:ℤ) ∨ normSq Q=4*(i:ℤ)) ∧ Q*V=T j*Q := by
    intro i hi
    obtain ⟨W,u,hW,hw,hu,hwu⟩ := hr i hi
    obtain ⟨j,E,hE,hj⟩ := classify_pos (n:=n) (t1:=t1) (t2:=t2) (t3:=t3)
      (fun t ht => hall t ht) hW.1 hW.2.1 hW.2.2 hw
    have hrot : E*W = T j*E := by
      rcases hj with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      all_goals first | exact h | exact h.trans (neg_mul _ _).symm
    refine ⟨j,E*u,?_,?_⟩
    · rcases hE with h|h|h <;> simp [h,hu]
    · rw [mul_assoc,← hwu,← mul_assoc,hrot,mul_assoc]
  choose! f Q hQ using hex
  obtain ⟨a,b,c,hab⟩ := hv.2.2
  have hf (j : Fin 6) :
      ((P.filter (fun i => f i = j)).card:ℝ) ≤ 4*((k:ℝ)*(X:ℝ)/Real.sqrt n) + 2 := by
    apply ax_one (T:=T j) hn hX hscale hv.1 hv.2.1 hab _ Q
    · exact fun i hi => hp i (Finset.mem_filter.mp hi).1
    · exact fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1
    · intro i hi
      obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
      rw [← hij]
      exact (hQ i hi).2
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=f) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _),Nat.cast_sum]
  exact (Finset.sum_le_sum (fun j _ => hf j)).trans (by simp [mul_add])
private theorem mod4_nonzero {n : ℕ} {V : ℍ[ℤ]} (hv : Prim n V) : n%4 ≠ 0 := by
  intro h4
  obtain ⟨hre,hN,a,b,c,hbez⟩ := hv
  rw [normSq_def',hre] at hN
  have hh (t : ℤ) : t^2 % 4 = 0 → 2 ∣ t := by
    intro ht
    exact Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ t^2 by omega)
  have := sq_four V.imI
  have := sq_four V.imJ
  have := sq_four V.imK
  have hd : (2:ℤ) ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hh _ (by omega)) _)
      (dvd_mul_of_dvd_right (hh _ (by omega)) _)) (dvd_mul_of_dvd_right (hh _ (by omega)) _)
  omega
theorem count_split_of_term {n X : ℕ} (hn : 6000 < n) (hX : 0 < X) (hterm : IsTerm n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n:ZMod p)=0) :
    (P.card : ℝ) ≤ 2*20 + (5*20/Real.sqrt n)*(X:ℝ) := by
  classical
  obtain ⟨t1,_,_,ht1,_⟩ := exists_three_of_encard_eq_three hterm.2
  obtain ⟨hp0,hab,hbc,hsum,hgcd⟩ : 0 < t1.1 ∧ t1.1 ≤ t1.2.1 ∧ t1.2.1 ≤ t1.2.2 ∧
      t1.1^2+t1.2.1^2+t1.2.2^2=n ∧ Nat.gcd t1.1 (Nat.gcd t1.2.1 t1.2.2)=1 := ht1
  let V : ℍ[ℤ] := ⟨0,t1.1,t1.2.1,t1.2.2⟩
  have hV : Prim n V := by
    refine ⟨rfl,?_,WalkInd.bezout3 hgcd⟩
    have hz : (t1.1:ℤ)^2+(t1.2.1:ℤ)^2+(t1.2.2:ℤ)^2=n := by exact_mod_cast hsum
    rw [normSq_def']
    simpa [V] using hz
  have hv : Pos V := by
    simp only [Pos,V]
    omega
  have hn0 : 0 < n := by omega
  have hi (i) (h : i ∈ P) : i.Prime ∧ 2 < i ∧ i ≤ X :=
    ⟨(hp i h).1,(hp i h).2.1,(hp i h).2.2.1⟩
  have hr (i) (h : i ∈ P) : ∃ t : ℤ, ¬ (i:ℤ) ∣ t ∧ (i:ℤ) ∣ t^2+(n:ℤ) := by
    obtain ⟨hpi,_,_,t,ht,he⟩ := hp i h
    let : Fact i.Prime := ⟨hpi⟩
    refine ⟨t.val,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  by_cases hz : ∃ U, Prim n U ∧ ¬ Pos U
  · obtain ⟨U,hU,hu⟩ := hz
    have h4 : n%4 = 1 ∨ n%4 = 2 := by
      have hh := mod4_nonzero hU
      have h3 : n%4 ≠ 3 := fun e => hu (no_zero_of_mod4_eq_three e hU.1 hU.2.1)
      omega
    let f := Reach n V
    have h1 := reach_count hn0 hX hterm (k:=2) (Or.inr ⟨rfl,h4⟩) hV (P.filter f)
      (fun i h => hi i (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    have h2 := reach_count hn0 hX hterm (k:=2) (Or.inr ⟨rfl,h4⟩) hU (P.filter (fun i => ¬f i))
      (fun i h => hi i (Finset.mem_filter.mp h).1) (by
        intro i h
        obtain ⟨h,hf⟩ := Finset.mem_filter.mp h
        obtain ⟨t,ht,hd⟩ := hr i h
        obtain ⟨hpi,ho,_⟩ := hi i h
        exact (reach_pair hn hpi (by omega) ht hd hV hv hU hu).resolve_left hf)
    rw [← Finset.card_filter_add_card_filter_not (s:=P) f,Nat.cast_add]
    apply (add_le_add h1 h2).trans
    push_cast
    simp only [div_eq_mul_inv] at hnon ⊢
    linarith only [hnon]
  · have h1 := reach_count hn0 hX hterm (k:=4) (Or.inl rfl) hV P hi (by
      intro i h
      obtain ⟨t,ht,hd⟩ := hr i h
      obtain ⟨hpi,ho,_⟩ := hi i h
      obtain ⟨W,hW,u,_,hN,he,_⟩ := w_step hpi (by omega) ht hd V hV.1 hV.2.1 hV.2.2
      exact ⟨W,u,hW,by by_contra hw; exact hz ⟨W,hW,hw⟩,hN,he⟩)
    apply h1.trans
    push_cast
    simp only [div_eq_mul_inv] at hnon ⊢
    linarith only [hnon]
end PackingTheory223
namespace A223734SmallSieveH1
private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq
private def ValidRow (d : SieveRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 131072 + d.p ≤ d.p * 2 ^ d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val ^ 2 + r.val) % d.p = 0
private instance (d : SieveRow) : Decidable (ValidRow d) := by unfold ValidRow; infer_instance
private lemma int_split_of_bit {n : ℕ} {d : SieveRow} (h : ValidRow d)
    (hbit : d.mask.testBit (n % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, _, hr⟩ := h
  obtain ⟨t, ht0, he⟩ := hr ⟨n % d.p, Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨hp, ho, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hd' : d.p ∣ t.val := by exact_mod_cast hd
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
  · have hmod : (t.val ^ 2 + n) % d.p = 0 := by
      have : (t.val ^ 2 + n) % d.p = (t.val ^ 2 + n % d.p) % d.p := by
        simp [Nat.add_mod]
      rw [this, he]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))
private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]
private def hitAtLeast (n : ℕ) : ℕ → List SieveRow → Bool
  | 0, _ => true
  | _, [] => false
  | k + 1, d :: rest =>
    if decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p)) then
      hitAtLeast n k rest
    else
      hitAtLeast n (k + 1) rest
private lemma hitAtLeast_le_filter (n : ℕ) :
    ∀ (k : ℕ) (ds : List SieveRow),
      hitAtLeast n k ds = true →
      k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], h => by simp [hitAtLeast] at h
  | k + 1, d :: rest, h => by
    unfold hitAtLeast at h
    split_ifs at h with hc
    · have ih := hitAtLeast_le_filter n k rest h
      simp [hc]
      omega
    · have ih := hitAtLeast_le_filter n (k + 1) rest h
      simp [hc]
      exact ih
private structure FourWit where
  n : ℕ
  a1 : ℕ
  b1 : ℕ
  c1 : ℕ
  a2 : ℕ
  b2 : ℕ
  c2 : ℕ
  a3 : ℕ
  b3 : ℕ
  c3 : ℕ
  a4 : ℕ
  b4 : ℕ
  c4 : ℕ
  deriving DecidableEq
private def tripOK (n a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n ∧ Nat.gcd a (Nat.gcd b c) = 1
private instance (n a b c : ℕ) : Decidable (tripOK n a b c) := by unfold tripOK; infer_instance
private def fourOK (w : FourWit) : Prop :=
  tripOK w.n w.a1 w.b1 w.c1 ∧
  tripOK w.n w.a2 w.b2 w.c2 ∧
  tripOK w.n w.a3 w.b3 w.c3 ∧
  tripOK w.n w.a4 w.b4 w.c4 ∧
  (w.a1, w.b1, w.c1) ≠ (w.a2, w.b2, w.c2) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a3, w.b3, w.c3) ≠ (w.a4, w.b4, w.c4)
private instance (w : FourWit) : Decidable (fourOK w) := by unfold fourOK; infer_instance
private lemma not_isTerm_of_fourOK {w : FourWit} (h : fourOK w)
    {S : Set (ℕ × ℕ × ℕ)}
    (hS : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔ tripOK w.n t.1 t.2.1 t.2.2)
    (hcard : S.encard = 3) : False := by
  obtain ⟨h1, h2, h3, h4, d12, d13, d14, d23, d24, d34⟩ := h
  let t1 : ℕ × ℕ × ℕ := (w.a1, w.b1, w.c1)
  let t2 : ℕ × ℕ × ℕ := (w.a2, w.b2, w.c2)
  let t3 : ℕ × ℕ × ℕ := (w.a3, w.b3, w.c3)
  let t4 : ℕ × ℕ × ℕ := (w.a4, w.b4, w.c4)
  let F : Finset (ℕ × ℕ × ℕ) := {t1, t2, t3, t4}
  have hFcard : F.card = 4 := by
    simp only [F, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, t1, t2, t3, t4, d12, d13, d14, d23, d24, d34,
      not_false_eq_true, and_self]
  have hsub : (F : Set (ℕ × ℕ × ℕ)) ⊆ S := by
    intro t ht
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (hS _).mpr h1
    · exact (hS _).mpr h2
    · exact (hS _).mpr h3
    · exact (hS _).mpr h4
  have hle : (4 : ENat) ≤ S.encard := by
    calc (4 : ENat) = (F.card : ENat) := by rw [hFcard]; norm_num
      _ = (F : Set (ℕ × ℕ × ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
      _ ≤ S.encard := Set.encard_le_encard hsub
  rw [hcard] at hle
  exact absurd hle (by decide)
private lemma exists_fin_of_hitList {n k : ℕ} {ds : List SieveRow}
    (hnodup : (ds.map SieveRow.p).Nodup)
    (hvalid : ∀ d ∈ ds, ValidRow d)
    (hlen : k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length) :
    ∃ P : Fin k → ℕ, Function.Injective P ∧
      ∀ i : Fin k, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let L := ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))
  have hLnodup : (L.map SieveRow.p).Nodup := by
    have hsub : List.Sublist L ds := List.filter_sublist
    exact hnodup.sublist (hsub.map SieveRow.p)
  have hLlen : k ≤ L.length := hlen
  refine ⟨fun i => (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < (L.map SieveRow.p).length := by simp; omega
    have hj : j.val < (L.map SieveRow.p).length := by simp; omega
    have hget : (L.map SieveRow.p)[i.val]'hi = (L.map SieveRow.p)[j.val]'hj := by
      simpa [List.getElem_map] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp hget)
  · intro i
    have hmem : L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩ ∈ L := List.get_mem _ _
    obtain ⟨hds, hcond⟩ := List.mem_filter.mp hmem
    have hc : 4 * (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p ^ 2 < n ∧
        (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).mask.testBit
          (n % (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p) = false := by
      simpa using hcond
    obtain ⟨hp, ho, ht⟩ := int_split_of_bit (hvalid _ hds) hc.2
    exact ⟨hp, ho, hc.1, ht⟩
private def rowsH1 : List SieveRow := [
  ⟨3, 16, 3⟩,
  ⟨5, 15, 13⟩,
  ⟨7, 15, 23⟩,
  ⟨11, 14, 571⟩,
  ⟨13, 14, 2533⟩,
  ⟨17, 13, 23785⟩,
  ⟨19, 13, 199411⟩,
  ⟨23, 13, 340831⟩,
  ⟨29, 13, 204397837⟩,
  ⟨31, 13, 303908791⟩,
  ⟨37, 12, 41370444133⟩,
  ⟨41, 12, 328519579849⟩,
  ⟨43, 12, 3678700564051⟩,
  ⟨47, 12, 4626135339999⟩,
  ⟨53, 12, 3697175711994157⟩,
  ⟨59, 12, 156326468341437115⟩,
  ⟨61, 12, 642916798280633797⟩,
  ⟨67, 11, 61808106872519771731⟩,
  ⟨71, 11, 20052041432995567487⟩,
  ⟨73, 11, 384875580742593342625⟩,
  ⟨79, 11, 89932533647391829339959⟩,
  ⟨83, 11, 2911111237809585785085595⟩,
  ⟨89, 11, 92163013807473543562719433⟩,
  ⟨97, 11, 6380052750319376475725948065⟩,
  ⟨101, 11, 984868415575749434490170416525⟩,
  ⟨103, 11, 1760368345969468176824550810519⟩,
  ⟨107, 11, 50079290986288516948354744811035⟩,
  ⟨109, 11, 176014145500707040523653282164037⟩,
  ⟨113, 11, 1797644397492755318821822240789609⟩,
  ⟨127, 11, 30790515292689894969866990722818747159⟩,
  ⟨131, 10, 736595995152387833549853625256200223419⟩,
  ⟨137, 10, 30179077125861480759279369339831925617769⟩,
  ⟨139, 10, 264983527547230301571683161851591864167155⟩,
  ⟨149, 10, 271771707175801987860979625893642796133580045⟩,
  ⟨151, 10, 425021430996567349671854096638566139059703607⟩,
  ⟨157, 10, 56382897303629494179631795089211348116942651877⟩,
  ⟨163, 10, 4897055654650805677578640992142773019711325193811⟩,
  ⟨167, 10, 6058870142380879454330449817022811454536025988063⟩,
  ⟨173, 10, 5013122211942266142145683043211582516313863019698605⟩,
  ⟨179, 10, 213639904063009026037015904849907732195616726489756219⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev rowsH1_cert : rowsH1.all (fun d => decide (ValidRow d)) = true := by decide +kernel
private abbrev rowsH1_nodup : (rowsH1.map SieveRow.p).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
private abbrev rowsH1_lt131072 : rowsH1.all (fun d => decide (4 * d.p ^ 2 < 131072)) = true := by
  decide +kernel
private abbrev rowH1_valid (d : SieveRow) (hd : d ∈ rowsH1) : ValidRow d :=
  of_decide_eq_true ((List.all_eq_true.mp rowsH1_cert) d hd)
private def step3 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, s2 => s2
  | (p, tmask) :: rest, s0, s1, s2 =>
    if s2 = 0 then 0 else
      let K := tmask >>> (base % p)
      step3 base rest (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K))
private def tiledRows (ds : List SieveRow) : List (ℕ × ℕ) :=
  ds.map fun d => (d.p, tile d.p d.mask d.depth)
private lemma step3_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      ∀ (s0 s1 s2 : ℕ) (r : ℕ),
        (r = 0 → s0.testBit k = true) →
        (r ≤ 1 → s1.testBit k = true) →
        (r ≤ 2 → s2.testBit k = true) →
        r + (ds.filter fun d => decide (4 * d.p ^ 2 < base + k) && !(d.mask.testBit ((base + k) % d.p))).length ≤ 2 →
        (step3 base (tiledRows ds) s0 s1 s2).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s0 s1 s2 r _ _ h2 hsum
    simp only [tiledRows, List.map_nil, step3]
    exact h2 (by simpa using hsum)
  | cons d rest ih =>
    intro hv s0 s1 s2 r h0 h1 h2 hsum
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hr_le2 : r ≤ 2 := Nat.le_trans (Nat.le_add_right r _) hsum
    have hs2_ne : s2 ≠ 0 := by
      intro hzero
      have := h2 hr_le2
      simp [hzero] at this
    simp only [tiledRows, List.map_cons, step3, if_neg hs2_ne]
    let K := tile d.p d.mask d.depth >>> (base % d.p)
    have h4lt : 4 * d.p ^ 2 < base + k := by omega
    cases hbit : d.mask.testBit ((base + k) % d.p) with
    | true =>
      have hK : K.testBit k = true := by
        have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
        have hlt := Nat.mod_lt base hd.1.pos
        have hwidth := hd.2.2.1
        have ht := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by simpa [hmod] using hbit)
        simpa [K, Nat.testBit_shiftRight] using ht
      have hsum' : r + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 2 := by
        simpa [h4lt, hbit] using hsum
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) r ?_ ?_ ?_ hsum'
      · intro hr0; simp [h0 hr0, hK]
      · intro hr1; simp [h1 hr1, hK]
      · intro hr2; simp [h2 hr2, hK]
    | false =>
      have hsum' : (r + 1) + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 2 := by
        have : (List.filter (fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))) (d :: rest)).length =
            (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length + 1 := by
          simp [h4lt, hbit]
        omega
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) (r + 1) ?_ ?_ ?_ hsum'
      · intro hr; omega
      · intro hr; simp [h0 (by omega)]
      · intro hr; simp [h1 (by omega)]
private def maskMod8Eq3 (width : ℕ) : ℕ :=
  (tile 8 8 14) &&& (2 ^ width - 1)
private lemma maskMod8Eq3_bit {base width k : ℕ} (h8 : base % 8 = 0) (hk : k < width)
    (hw : width ≤ 131072) (hmod : (base + k) % 8 = 3) :
    (maskMod8Eq3 width).testBit k = true := by
  have hk8 : k % 8 = 3 := by omega
  have ht : (tile 8 8 14).testBit k = true :=
    tile_keeps 8 8 14 k (by omega) (by rw [hk8]; decide)
  simp [maskMod8Eq3, ht, hk]
private def band3OK (base width cnt : ℕ) : Prop :=
  base % 8 = 0 ∧ width ≤ 131072 ∧
  ((rowsH1.take cnt).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  let m := maskMod8Eq3 width
  step3 base (tiledRows (rowsH1.take cnt)) m m m = 0
private instance (base width cnt : ℕ) : Decidable (band3OK base width cnt) := by
  unfold band3OK; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bandsH1_cert :
    band3OK 20000 1400 18 ∧ band3OK 21400 9600 20 ∧ band3OK 31000 4000 22 ∧
    band3OK 35000 30000 23 ∧ band3OK 65000 66072 30 := by
  decide +kernel
private def chunkH1 (b : ℕ) : Bool :=
  let tds := tiledRows rowsH1
  let m := maskMod8Eq3 131072
  (List.range 64).all fun k =>
    let j := b * 64 + k
    j == 0 || step3 (j * 131072) tds m m m == 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev highH1_cert (b : Fin 128) : chunkH1 b.val = true := by
  fin_cases b <;> decide +kernel
private lemma band3_apply {base width cnt n : ℕ} (hb : band3OK base width cnt)
    (hlo : base ≤ n) (hhi : n < base + width) (h8 : n % 8 = 3) :
    ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hb8, hw, hall, hzero⟩ := hb
  let ds := rowsH1.take cnt
  have hvalid : ∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base := fun d hd =>
    ⟨rowH1_valid d (List.mem_of_mem_take hd), of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  have hlen : 3 ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    let k := n - base
    have hbk : base + k = n := by omega
    have hm := maskMod8Eq3_bit hb8 (show k < width by omega) hw (by rw [hbk]; exact h8)
    have hk := step3_keeps base k (by omega) ds hvalid (maskMod8Eq3 width) (maskMod8Eq3 width) (maskMod8Eq3 width) 0
      (fun _ => hm) (fun _ => hm) (fun _ => hm) (by rw [zero_add, hbk]; omega)
    dsimp only [ds] at hk
    dsimp only at hzero
    rw [hzero] at hk
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk)
  exact exists_fin_of_hitList (rowsH1_nodup.sublist ((List.take_sublist cnt rowsH1).map SieveRow.p))
    (fun d hd => (hvalid d hd).1) hlen
private lemma highH1_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824) (h8 : n % 8 = 3) :
    ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  have hm := maskMod8Eq3_bit (show (j * 131072) % 8 = 0 by omega) hk (le_refl _) (by rw [hjk]; exact h8)
  have hchunk := highH1_cert ⟨j / 64, by omega⟩
  dsimp only [chunkH1] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  simp only [hjeq, Bool.or_eq_true, beq_iff_eq] at hall
  have hzero : step3 (j * 131072) (tiledRows rowsH1) (maskMod8Eq3 131072) (maskMod8Eq3 131072) (maskMod8Eq3 131072) = 0 :=
    hall.resolve_left (by omega)
  have hvalid : ∀ d ∈ rowsH1, ValidRow d ∧ 4 * d.p ^ 2 < j * 131072 := by
    intro d hd
    have h4 := of_decide_eq_true ((List.all_eq_true.mp rowsH1_lt131072) d hd)
    exact ⟨rowH1_valid d hd, by omega⟩
  have hlen : 3 ≤ (rowsH1.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    have hk' := step3_keeps (j * 131072) k hk rowsH1 hvalid
      (maskMod8Eq3 131072) (maskMod8Eq3 131072) (maskMod8Eq3 131072) 0
      (fun _ => hm) (fun _ => hm) (fun _ => hm) (by rw [zero_add, hjk]; omega)
    rw [hzero] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  exact exists_fin_of_hitList rowsH1_nodup (fun d hd => (hvalid d hd).1) hlen
private def witsH1 : List FourWit := [
  ⟨6147, 5, 49, 61, 7, 13, 77, 17, 23, 73, 17, 37, 67⟩,
  ⟨6307, 5, 39, 69, 15, 51, 59, 27, 33, 67, 41, 45, 51⟩,
  ⟨6363, 1, 11, 79, 5, 43, 67, 17, 43, 65, 19, 31, 71⟩,
  ⟨6675, 7, 49, 65, 11, 25, 77, 11, 35, 73, 13, 55, 59⟩,
  ⟨7155, 1, 35, 77, 11, 53, 65, 17, 25, 79, 23, 49, 65⟩,
  ⟨7395, 1, 13, 85, 7, 11, 85, 19, 53, 65, 23, 25, 79⟩,
  ⟨7755, 1, 23, 85, 5, 29, 83, 5, 49, 73, 7, 59, 65⟩,
  ⟨7987, 3, 33, 83, 15, 39, 79, 25, 51, 69, 29, 39, 75⟩,
  ⟨8523, 1, 59, 71, 11, 11, 91, 13, 55, 73, 35, 37, 77⟩,
  ⟨8595, 1, 37, 85, 5, 17, 91, 5, 41, 83, 7, 25, 89⟩,
  ⟨8787, 5, 29, 89, 5, 61, 71, 7, 43, 83, 7, 53, 77⟩,
  ⟨10075, 7, 15, 99, 15, 21, 97, 27, 61, 75, 33, 65, 69⟩,
  ⟨10675, 1, 45, 93, 3, 71, 75, 9, 55, 87, 17, 69, 75⟩,
  ⟨12699, 5, 35, 107, 17, 23, 109, 17, 31, 107, 17, 47, 101⟩,
  ⟨12915, 5, 11, 113, 5, 59, 97, 13, 61, 95, 19, 73, 85⟩,
  ⟨19747, 1, 39, 135, 9, 55, 129, 27, 73, 117, 27, 87, 107⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev witsH1_cert : witsH1.all (fun w => decide (fourOK w)) = true := by decide +kernel
private def lowOKH1Bool (witNs : List ℕ) (n : ℕ) : Bool :=
  decide (n ≤ 6000) || decide (n % 8 ≠ 3) ||
  (rowsH1.take 3).any (fun d => decide (4 * d.p ^ 6 < n) && !(d.mask.testBit (n % d.p))) ||
  hitAtLeast n 3 (rowsH1.take 18) ||
  witNs.any (fun m => m == n)
private def lowChunkH1 (b : ℕ) : Bool :=
  let witNs := witsH1.map FourWit.n
  (List.range 512).all fun k => lowOKH1Bool witNs (6000 + b * 512 + k)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev lowH1_cert (b : Fin 28) : lowChunkH1 b.val = true := by
  fin_cases b <;> decide +kernel
theorem small_H1_false {n : ℕ} (hgt : 6000 < n) (h8 : n % 8 = 3) (hlt : n < 1073741824)
    (hp6 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 6)
    (hno3 : ¬ ∃ P : Fin 3 → ℕ, Function.Injective P ∧
      ∀ i : Fin 3, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    {S : Set (ℕ × ℕ × ℕ)}
    (hS : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3) : False := by
  by_cases hlow : n < 20000
  · let m := n - 6000
    have hchunk := lowH1_cert ⟨m / 512, by omega⟩
    dsimp only [lowChunkH1] at hchunk
    have hc := (List.all_eq_true.mp hchunk) (m % 512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [show 6000 + m / 512 * 512 + m % 512 = n by omega] at hc
    dsimp only [lowOKH1Bool] at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (((hle | hne) | hp6hit) | h3hit) | hwit
    · omega
    · exact hne h8
    · obtain ⟨d, hd, hcond⟩ := List.any_eq_true.mp hp6hit
      have hcond' : 4 * d.p ^ 6 < n ∧ d.mask.testBit (n % d.p) = false := by simpa using hcond
      obtain ⟨hp, ho, ht⟩ := int_split_of_bit (rowH1_valid d (List.mem_of_mem_take hd)) hcond'.2
      have := hp6 d.p hp ho ht
      omega
    · exact hno3 (exists_fin_of_hitList (rowsH1_nodup.sublist ((List.take_sublist 18 rowsH1).map SieveRow.p))
        (fun d hd => rowH1_valid d (List.mem_of_mem_take hd)) (hitAtLeast_le_filter n 3 _ h3hit))
    · obtain ⟨w_n, hwn, heq⟩ := List.any_eq_true.mp hwit
      have heq' : w_n = n := beq_iff_eq.mp heq
      subst heq'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hwn
      exact not_isTerm_of_fourOK (of_decide_eq_true ((List.all_eq_true.mp witsH1_cert) w hw)) hS hcard
  · by_cases hmid : n < 131072
    · obtain ⟨b1, b2, b3, b4, b5⟩ := bandsH1_cert
      by_cases h1 : n < 21400
      · exact hno3 (band3_apply b1 (by omega) h1 h8)
      by_cases h2 : n < 31000
      · exact hno3 (band3_apply b2 (by omega) h2 h8)
      by_cases h3 : n < 35000
      · exact hno3 (band3_apply b3 (by omega) h3 h8)
      by_cases h4 : n < 65000
      · exact hno3 (band3_apply b4 (by omega) h4 h8)
      exact hno3 (band3_apply b5 (by omega) hmid h8)
    · exact hno3 (highH1_apply (by omega) hlt h8)
end A223734SmallSieveH1
namespace A004432Spacing
open Real Finset MeasureTheory
private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith
def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0
open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
def cq (q : ℕ) : ℕ := q / 4
abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0
abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0
def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r
instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h
noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p
open Classical in
noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p
noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2
def Sof (R : ℕ) : ℕ := R / 12
def Jof (R : ℕ) : ℕ := (R + 47) / 48
noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊
noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊
abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)
abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)
abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)
noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩
noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)
noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)
end A004432Det
end
section
open Real
namespace A004432Det
structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q
def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2
def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x
def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3
def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0
def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R
def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p : ℕ}
def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl
@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl
abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp
abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]
instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp
abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]
abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]
  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]
end A004432Det
end
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G
abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)
abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega
abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith
abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring
abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le
abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith
abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]
abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩
abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]
noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩
abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]
abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs
abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]
abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega
abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)
abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith
abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith
abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring
abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith
abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R
abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this
abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h
abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num
abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith
abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]
abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K : Type*} [CommRing K]
abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]
abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring
abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring
end poly
def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)
abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0
abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]
abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega
variable (q R : ℕ)
noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]
abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega
abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring
abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith
abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10
abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]
abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith
abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith
abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring
abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h
abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]
variable (q R : ℕ)
abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH
  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring
abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith
abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m
  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega
abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]
abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)
end A004432Det.Primes
end
section
namespace A004432Det.Primes
abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)
abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩
abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩
end A004432Det.Primes
end
namespace A004432Det
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432DetComparison
open Real
private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]
abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r
def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0
noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p
noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p
open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p
open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0
noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p
private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩
private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)
abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)
abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p
abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]
abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real A004432DetComparison
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr
end A004432PrimeMass
namespace A223734DetBridge
open Finset Real A004432DetComparison A004432PrimeMass
private theorem determinant_errors_half {R S I : ℝ} (hR : 4096 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 2 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 64 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]
private theorem critical_mass_gap_223 {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4 * t ≤ y) (hS : S ≤ (25 / 128) * y + 9 / 128)
    (hW : W ≤ t / 4 + 1 + 3 / 5) (hA : y - 7 / 3 < A) (he : A = I + S + W)
    (hd : I - E₁ - 79 / 18 ≤ (9 / 16) * y + (25 / 96) * t + (25 / 24) * Real.log 2 + E₂)
    (herr : E₁ + E₂ ≤ 1 / 2) : False := by
  linarith [Real.log_two_lt_d9]
private theorem weight_le_one_fifth {p : ℕ} (hp : 13 ≤ p) :
    weight p ≤ 1 / 5 := by
  unfold weight
  have hpR : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp_pos]
  have h1 : Real.log ((p : ℝ) / 13) ≤ (p : ℝ) / 13 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((13 : ℝ) / 16) ≤ (13 : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : Real.log (p : ℝ) = Real.log ((p : ℝ) / 13) + Real.log ((13 : ℝ) / 16) + 4 * Real.log 2 := by
    have hmul : (p : ℝ) = ((p : ℝ) / 13) * ((13 : ℝ) / 16) * (2 : ℝ) ^ 4 := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow]
    norm_num
  rw [hsplit]
  nlinarith only [hpR, h1, h2, h3]
open Classical in
private theorem total_le_small_three {n L R : ℕ} (hn : 0 < n)
    (hge13 : ∀ p : ℕ, Split n p → 13 ≤ p)
    (hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3) :
    total R ≤ inertMass n R + splitInterval n L R + (Real.log n / 4 + 1 + 3 / 5) := by
  classical
  let P := Nat.primesLE R
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;> simp [hi, hs, hw]
  have hsplit_sub : P.filter (Split n) ⊆ ((Ioc L R).filter (Split n)) ∪ ((Icc 0 L).filter (Split n)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    by_cases hL : L < p
    · exact Or.inl ⟨⟨hL, hp.1.1⟩, hp.2⟩
    · exact Or.inr ⟨⟨Nat.zero_le p, by omega⟩, hp.2⟩
  have hsplit_le : (∑ p ∈ P.filter (Split n), weight p) ≤
      splitInterval n L R + ∑ p ∈ (Icc 0 L).filter (Split n), weight p := by
    rw [split_interval_filter]
    have hdisj : Disjoint ((Ioc L R).filter (Split n)) ((Icc 0 L).filter (Split n)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at h1 h2
      omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hsmall_le : (∑ p ∈ (Icc 0 L).filter (Split n), weight p) ≤ 3 / 5 := by
    calc
      (∑ p ∈ (Icc 0 L).filter (Split n), weight p)
          ≤ ∑ _p ∈ (Icc 0 L).filter (Split n), ((1 : ℝ) / 5) :=
        Finset.sum_le_sum fun p hp => weight_le_one_fifth (hge13 p (Finset.mem_filter.mp hp).2)
      _ = (((Icc 0 L).filter (Split n)).card : ℝ) * (1 / 5) := by simp
      _ ≤ 3 * (1 / 5) := by
        have hc : (((Icc 0 L).filter (Split n)).card : ℝ) ≤ 3 := by exact_mod_cast hcard3
        linarith
      _ = 3 / 5 := by norm_num
  have hex : (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) ≤ Real.log n / 4 + 1 :=
    exceptional_weight hn R
  change (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) + splitInterval n L R + _
  linarith
theorem density_twenty {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    64 * (20 : ℝ) * Real.log (4 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hge : (2 : ℝ) ^ 30 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt ((n : ℝ) / (2 : ℝ) ^ 30)
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div hbase_pos]; exact hge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_sq : u ^ 2 = (n : ℝ) / (2 : ℝ) ^ 30 := Real.sq_sqrt (div_nonneg hn_pos.le hbase_pos.le)
  have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ 32 * u ^ 2 := by rw [hu_sq]; ring
  have hlog_4n : Real.log (4 * (n : ℝ)) = 32 * Real.log 2 + 2 * Real.log u := by
    rw [h4n, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt_n : Real.sqrt (n : ℝ) = 32768 * u := by
    dsimp [u]
    rw [Real.sqrt_div hn_pos.le]
    have h2 : Real.sqrt ((2 : ℝ) ^ 30) = 32768 := by
      rw [show (2 : ℝ) ^ 30 = (32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; ring
  rw [hlog_4n, hsqrt_n]
  nlinarith only [hlog_u, hlog_2, hu_ge]
private theorem split_to_int {n p : ℕ} (hs : Split n p) :
    p.Prime ∧ p ≠ 2 ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, r, hr0, heq⟩ := hs
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp, by omega, (r.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hr0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq
theorem contra_large_of_count_223 {n : ℕ} (hn : 2 ^ 30 ≤ n) (hfour : ¬ 4 ∣ n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8)
    (hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 20 + (5 * 20 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  classical
  let q := 4 * n
  let s := Real.sqrt (n : ℝ)
  let t := Real.log (q : ℝ)
  let m : ℝ := 20
  have hm : (0 : ℝ) ≤ m := by norm_num [m]
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 6 ^ 2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ ((q ^ 4 : ℕ) : ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t, q] using conductor_log hn
  have hd : 64 * m * t ≤ s := by simpa [m, t, q, s] using density_twenty hn
  have hcount : ∀ {a b : ℝ}, Real.exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2 * m * (Real.log a / a) + (5 * m / s) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro a b ha hab
    have hEq : splitInterval n ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd n k := rfl
    rw [hEq]
    apply A004432Spacing.affine_weight_bound (A004432Spacing.splitInd n)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num) ha hab
    intro u hu
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le (ha.trans hu.1)
    have h1 : 1 ≤ u := ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ha).trans hu.1
    have huN : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr h1
    let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit n)
    have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
    have H := hcard ⌊u⌋₊ huN P
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
        (hP p hp).2.2.2⟩)
    have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd n k) = (P.card : ℝ) := by
      simp [A004432Spacing.splitInd, P, Finset.sum_boole]
    rw [hc]
    have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hcoeff : 0 ≤ 5 * m / s := by positivity
    dsimp [m, s] at H hcoeff ⊢
    nlinarith only [H, mul_le_mul_of_nonneg_left hfloor hcoeff]
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hS'
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
  have hB := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass n R
  let L := ⌊s / 2⌋₊
  let S := splitInterval n L R
  have hRlow : 4096 ≤ R := by
    have hq_ge : 4096 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : Real.log (s / 2) ≤ t / 2 := by
    calc
      _ ≤ Real.log s := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log (n : ℝ) / 2 := Real.log_sqrt hnR.le
      _ ≤ t / 2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s / 2 ≤ (R : ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25 / 128 * y + 9 / 128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hge13 : ∀ p : ℕ, Split n p → 13 ≤ p := by
    intro p hs
    obtain ⟨hp, ho, ht'⟩ := split_to_int hs
    have hle := hp8 p hp ho ht'
    by_contra! hlt
    have hp11 : p ≤ 11 := by
      by_cases h12 : p = 12
      · subst h12; exact absurd hp (by decide)
      · omega
    have hpow : 4 * p ^ 8 ≤ 4 * 11 ^ 8 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp11 8)
    omega
  have hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3 := by
    by_contra! hgt3
    have h4le : 4 ≤ ((Icc 0 L).filter (Split n)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4le
    let e := T.equivFinOfCardEq hTcard
    refine hno4 ⟨fun i => (e.symm i).val, ?_, ?_⟩
    · intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    · intro i
      have hmem := Finset.mem_filter.mp (hTsub (e.symm i).property)
      obtain ⟨hp, ho, ht'⟩ := split_to_int hmem.2
      have hpL : (e.symm i).val ≤ L := (Finset.mem_Icc.mp hmem.1).2
      have hpR : ((e.symm i).val : ℝ) ≤ s / 2 :=
        (show ((e.symm i).val : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
      have h4leR : (4 : ℝ) * ((e.symm i).val : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsq : (2 * ((e.symm i).val : ℝ)) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [Real.sq_sqrt hnR.le] at hsq
        linarith
      have h4leN : 4 * (e.symm i).val ^ 2 ≤ n := by exact_mod_cast h4leR
      have h4ne : 4 * (e.symm i).val ^ 2 ≠ n := fun heq => hfour ⟨(e.symm i).val ^ 2, heq.symm⟩
      exact ⟨hp, ho, lt_of_le_of_ne h4leN h4ne, ht'⟩
  have htotal : total R ≤ I + S + (Real.log n / 4 + 1 + 3 / 5) :=
    total_le_small_three hn0 hge13 hcard3
  have hlogn : Real.log (n : ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R - (I + S) ≤ t / 4 + 1 + 3 / 5 := by linarith
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_half (show (4096 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * n) R = I := by
      change inertMass ((4 * n) / 4) R = inertMass n R
      rw [show (4 * n) / 4 = n by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  exact critical_mass_gap_223 (t := t) (y := y) (I := I) (S := S) (A := total R)
    (W := total R - (I + S)) (E₁ := I / (2 * ((R / 12 : ℕ) : ℝ))) (E₂ := 6 * y / R)
    ht hylo hScrit' hW hpR.1 (by ring) hdet herr
end A223734DetBridge
theorem sub_H1_82abc8a0 : OMA.R_oeis_a223734_R1_H3_R1_H2_R1.H1 := by
  intro n hgt h8 hp6 hno3 hterm
  by_cases hlt : n < 1073741824
  · exact A223734SmallSieveH1.small_H1_false hgt h8 hlt hp6 hno3
      (S := OMA.S_oeis_a223734.reps n) (fun _ => Iff.rfl) hterm.2
  · have hge : 2 ^ 30 ≤ n := by omega
    have hfour : ¬ 4 ∣ n := by omega
    have hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
        (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8 := by
      intro p hp ho ht
      have h6 := hp6 p hp ho ht
      have hpow : p ^ 6 ≤ p ^ 8 := Nat.pow_le_pow_right hp.pos (by decide)
      omega
    have hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
        ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
          ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
      rintro ⟨P, hinj, hP⟩
      exact hno3 ⟨fun i => P i.castSucc, fun i j hij => Fin.castSucc_injective 3 (hinj hij),
        fun i => hP i.castSucc⟩
    exact A223734DetBridge.contra_large_of_count_223 hge hfour hp8 hno4
      (fun X hX P hP => PackingTheory223.count_split_of_term hgt hX hterm P hP)
end
section
namespace PackingTheory223
open Quaternion OMA.S_oeis_a223734
end PackingTheory223
namespace A223734SmallSieveH2
private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq
private def ValidRow (d : SieveRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 131072 + d.p ≤ d.p * 2 ^ d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val ^ 2 + r.val) % d.p = 0
private instance (d : SieveRow) : Decidable (ValidRow d) := by unfold ValidRow; infer_instance
private lemma int_split_of_bit {n : ℕ} {d : SieveRow} (h : ValidRow d)
    (hbit : d.mask.testBit (n % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, _, hr⟩ := h
  obtain ⟨t, ht0, he⟩ := hr ⟨n % d.p, Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨hp, ho, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hd' : d.p ∣ t.val := by exact_mod_cast hd
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
  · have hmod : (t.val ^ 2 + n) % d.p = 0 := by
      have : (t.val ^ 2 + n) % d.p = (t.val ^ 2 + n % d.p) % d.p := by
        simp [Nat.add_mod]
      rw [this, he]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))
private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]
private def hitAtLeast (n : ℕ) : ℕ → List SieveRow → Bool
  | 0, _ => true
  | _, [] => false
  | k + 1, d :: rest =>
    if decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p)) then
      hitAtLeast n k rest
    else
      hitAtLeast n (k + 1) rest
private lemma hitAtLeast_le_filter (n : ℕ) :
    ∀ (k : ℕ) (ds : List SieveRow),
      hitAtLeast n k ds = true →
      k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], h => by simp [hitAtLeast] at h
  | k + 1, d :: rest, h => by
    unfold hitAtLeast at h
    split_ifs at h with hc
    · have ih := hitAtLeast_le_filter n k rest h
      simp [hc]
      omega
    · have ih := hitAtLeast_le_filter n (k + 1) rest h
      simp [hc]
      exact ih
private structure FourWit where
  n : ℕ
  a1 : ℕ
  b1 : ℕ
  c1 : ℕ
  a2 : ℕ
  b2 : ℕ
  c2 : ℕ
  a3 : ℕ
  b3 : ℕ
  c3 : ℕ
  a4 : ℕ
  b4 : ℕ
  c4 : ℕ
  deriving DecidableEq
private def tripOK (n a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n ∧ Nat.gcd a (Nat.gcd b c) = 1
private instance (n a b c : ℕ) : Decidable (tripOK n a b c) := by unfold tripOK; infer_instance
private def fourOK (w : FourWit) : Prop :=
  tripOK w.n w.a1 w.b1 w.c1 ∧
  tripOK w.n w.a2 w.b2 w.c2 ∧
  tripOK w.n w.a3 w.b3 w.c3 ∧
  tripOK w.n w.a4 w.b4 w.c4 ∧
  (w.a1, w.b1, w.c1) ≠ (w.a2, w.b2, w.c2) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a3, w.b3, w.c3) ≠ (w.a4, w.b4, w.c4)
private instance (w : FourWit) : Decidable (fourOK w) := by unfold fourOK; infer_instance
private lemma not_isTerm_of_fourOK {w : FourWit} (h : fourOK w)
    {S : Set (ℕ × ℕ × ℕ)}
    (hS : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔ tripOK w.n t.1 t.2.1 t.2.2)
    (hcard : S.encard = 3) : False := by
  obtain ⟨h1, h2, h3, h4, d12, d13, d14, d23, d24, d34⟩ := h
  let t1 : ℕ × ℕ × ℕ := (w.a1, w.b1, w.c1)
  let t2 : ℕ × ℕ × ℕ := (w.a2, w.b2, w.c2)
  let t3 : ℕ × ℕ × ℕ := (w.a3, w.b3, w.c3)
  let t4 : ℕ × ℕ × ℕ := (w.a4, w.b4, w.c4)
  let F : Finset (ℕ × ℕ × ℕ) := {t1, t2, t3, t4}
  have hFcard : F.card = 4 := by
    simp only [F, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, t1, t2, t3, t4, d12, d13, d14, d23, d24, d34,
      not_false_eq_true, and_self]
  have hsub : (F : Set (ℕ × ℕ × ℕ)) ⊆ S := by
    intro t ht
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (hS _).mpr h1
    · exact (hS _).mpr h2
    · exact (hS _).mpr h3
    · exact (hS _).mpr h4
  have hle : (4 : ENat) ≤ S.encard := by
    calc (4 : ENat) = (F.card : ENat) := by rw [hFcard]; norm_num
      _ = (F : Set (ℕ × ℕ × ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
      _ ≤ S.encard := Set.encard_le_encard hsub
  rw [hcard] at hle
  exact absurd hle (by decide)
private lemma exists_fin_of_hitList {n k : ℕ} {ds : List SieveRow}
    (hnodup : (ds.map SieveRow.p).Nodup)
    (hvalid : ∀ d ∈ ds, ValidRow d)
    (hlen : k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length) :
    ∃ P : Fin k → ℕ, Function.Injective P ∧
      ∀ i : Fin k, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let L := ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))
  have hLnodup : (L.map SieveRow.p).Nodup := by
    have hsub : List.Sublist L ds := List.filter_sublist
    exact hnodup.sublist (hsub.map SieveRow.p)
  have hLlen : k ≤ L.length := hlen
  refine ⟨fun i => (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < (L.map SieveRow.p).length := by simp; omega
    have hj : j.val < (L.map SieveRow.p).length := by simp; omega
    have hget : (L.map SieveRow.p)[i.val]'hi = (L.map SieveRow.p)[j.val]'hj := by
      simpa [List.getElem_map] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp hget)
  · intro i
    have hmem : L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩ ∈ L := List.get_mem _ _
    obtain ⟨hds, hcond⟩ := List.mem_filter.mp hmem
    have hc : 4 * (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p ^ 2 < n ∧
        (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).mask.testBit
          (n % (L.get ⟨i.val, lt_of_lt_of_le i.isLt hLlen⟩).p) = false := by
      simpa using hcond
    obtain ⟨hp, ho, ht⟩ := int_split_of_bit (hvalid _ hds) hc.2
    exact ⟨hp, ho, hc.1, ht⟩
private def rowsH2 : List SieveRow := [
  ⟨3, 16, 3⟩,
  ⟨5, 15, 13⟩,
  ⟨7, 15, 23⟩,
  ⟨11, 14, 571⟩,
  ⟨13, 14, 2533⟩,
  ⟨17, 13, 23785⟩,
  ⟨19, 13, 199411⟩,
  ⟨23, 13, 340831⟩,
  ⟨29, 13, 204397837⟩,
  ⟨31, 13, 303908791⟩,
  ⟨37, 12, 41370444133⟩,
  ⟨41, 12, 328519579849⟩,
  ⟨43, 12, 3678700564051⟩,
  ⟨47, 12, 4626135339999⟩,
  ⟨53, 12, 3697175711994157⟩,
  ⟨59, 12, 156326468341437115⟩,
  ⟨61, 12, 642916798280633797⟩,
  ⟨67, 11, 61808106872519771731⟩,
  ⟨71, 11, 20052041432995567487⟩,
  ⟨73, 11, 384875580742593342625⟩,
  ⟨79, 11, 89932533647391829339959⟩,
  ⟨83, 11, 2911111237809585785085595⟩,
  ⟨89, 11, 92163013807473543562719433⟩,
  ⟨97, 11, 6380052750319376475725948065⟩,
  ⟨101, 11, 984868415575749434490170416525⟩,
  ⟨103, 11, 1760368345969468176824550810519⟩,
  ⟨107, 11, 50079290986288516948354744811035⟩,
  ⟨109, 11, 176014145500707040523653282164037⟩,
  ⟨113, 11, 1797644397492755318821822240789609⟩,
  ⟨127, 11, 30790515292689894969866990722818747159⟩,
  ⟨131, 10, 736595995152387833549853625256200223419⟩,
  ⟨137, 10, 30179077125861480759279369339831925617769⟩,
  ⟨139, 10, 264983527547230301571683161851591864167155⟩,
  ⟨149, 10, 271771707175801987860979625893642796133580045⟩,
  ⟨151, 10, 425021430996567349671854096638566139059703607⟩,
  ⟨157, 10, 56382897303629494179631795089211348116942651877⟩,
  ⟨163, 10, 4897055654650805677578640992142773019711325193811⟩,
  ⟨167, 10, 6058870142380879454330449817022811454536025988063⟩,
  ⟨173, 10, 5013122211942266142145683043211582516313863019698605⟩,
  ⟨179, 10, 213639904063009026037015904849907732195616726489756219⟩,
  ⟨181, 10, 853093000217402084755649413315559247390914181837227461⟩,
  ⟨211, 10, 1276851644109113882183330310376468972669945505335701621656087155⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev rowsH2_cert : rowsH2.all (fun d => decide (ValidRow d)) = true := by decide +kernel
private abbrev rowsH2_nodup : (rowsH2.map SieveRow.p).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
private abbrev rowsH2_41_lt131072 : (rowsH2.take 41).all (fun d => decide (4 * d.p ^ 2 < 131072)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private abbrev rowsH2_lt262144 : rowsH2.all (fun d => decide (4 * d.p ^ 2 < 262144)) = true := by
  decide +kernel
private abbrev rowH2_valid (d : SieveRow) (hd : d ∈ rowsH2) : ValidRow d :=
  of_decide_eq_true ((List.all_eq_true.mp rowsH2_cert) d hd)
private def step4 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, s3 => s3
  | (p, tmask) :: rest, s0, s1, s2, s3 =>
    if s3 = 0 then 0 else
      let K := tmask >>> (base % p)
      step4 base rest (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) (s2 ||| (s3 &&& K))
private def tiledRows (ds : List SieveRow) : List (ℕ × ℕ) :=
  ds.map fun d => (d.p, tile d.p d.mask d.depth)
private lemma step4_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      ∀ (s0 s1 s2 s3 : ℕ) (r : ℕ),
        (r = 0 → s0.testBit k = true) →
        (r ≤ 1 → s1.testBit k = true) →
        (r ≤ 2 → s2.testBit k = true) →
        (r ≤ 3 → s3.testBit k = true) →
        r + (ds.filter fun d => decide (4 * d.p ^ 2 < base + k) && !(d.mask.testBit ((base + k) % d.p))).length ≤ 3 →
        (step4 base (tiledRows ds) s0 s1 s2 s3).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s0 s1 s2 s3 r _ _ _ h3 hsum
    simp only [tiledRows, List.map_nil, step4]
    exact h3 (by simpa using hsum)
  | cons d rest ih =>
    intro hv s0 s1 s2 s3 r h0 h1 h2 h3 hsum
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hr_le3 : r ≤ 3 := Nat.le_trans (Nat.le_add_right r _) hsum
    have hs3_ne : s3 ≠ 0 := by
      intro hzero
      have := h3 hr_le3
      simp [hzero] at this
    simp only [tiledRows, List.map_cons, step4, if_neg hs3_ne]
    let K := tile d.p d.mask d.depth >>> (base % d.p)
    have h4lt : 4 * d.p ^ 2 < base + k := by omega
    cases hbit : d.mask.testBit ((base + k) % d.p) with
    | true =>
      have hK : K.testBit k = true := by
        have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
        have hlt := Nat.mod_lt base hd.1.pos
        have hwidth := hd.2.2.1
        have ht := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by simpa [hmod] using hbit)
        simpa [K, Nat.testBit_shiftRight] using ht
      have hsum' : r + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 3 := by
        simpa [h4lt, hbit] using hsum
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) (s2 ||| (s3 &&& K)) r ?_ ?_ ?_ ?_ hsum'
      · intro hr0; simp [h0 hr0, hK]
      · intro hr1; simp [h1 hr1, hK]
      · intro hr2; simp [h2 hr2, hK]
      · intro hr3; simp [h3 hr3, hK]
    | false =>
      have hsum' : (r + 1) + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 3 := by
        have : (List.filter (fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))) (d :: rest)).length =
            (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length + 1 := by
          simp [h4lt, hbit]
        omega
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (s1 ||| (s2 &&& K)) (s2 ||| (s3 &&& K)) (r + 1) ?_ ?_ ?_ ?_ hsum'
      · intro hr; omega
      · intro hr; simp [h0 (by omega)]
      · intro hr; simp [h1 (by omega)]
      · intro hr; simp [h2 (by omega)]
private def maskH2 (base width : ℕ) : ℕ :=
  (tile 12 1602 14 >>> (base % 12)) &&& (2 ^ width - 1)
private lemma maskH2_bit {base width k : ℕ} (hk : k < width) (hw : width ≤ 131072)
    (h12 : (base + k) % 4 = 1 ∨ (base + k) % 4 = 2) (h3 : (base + k) % 3 ≠ 2) :
    (maskH2 base width).testBit k = true := by
  have h12' : (base + k) % 12 = 1 ∨ (base + k) % 12 = 6 ∨ (base + k) % 12 = 9 ∨ (base + k) % 12 = 10 := by omega
  have hbit12 : (1602 : ℕ).testBit ((base + k) % 12) = true := by
    rcases h12' with h | h | h | h <;> (rw [h]; decide)
  have hmod : (base % 12 + k) % 12 = (base + k) % 12 := by simp [Nat.add_mod]
  have hlt : base % 12 < 12 := Nat.mod_lt _ (by decide)
  have ht : (tile 12 1602 14).testBit (base % 12 + k) = true :=
    tile_keeps 12 1602 14 (base % 12 + k) (by omega) (by rw [hmod]; exact hbit12)
  simp [maskH2, Nat.testBit_shiftRight, ht, hk]
private def band4OK (base width cnt : ℕ) : Prop :=
  width ≤ 131072 ∧
  ((rowsH2.take cnt).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  let m := maskH2 base width
  step4 base (tiledRows (rowsH2.take cnt)) m m m m = 0
private instance (base width cnt : ℕ) : Decidable (band4OK base width cnt) := by
  unfold band4OK; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bandsH2_cert :
    band4OK 35000 7000 23 ∧ band4OK 42000 440 25 ∧ band4OK 42440 7560 26 ∧
    band4OK 50000 30000 28 ∧ band4OK 80000 51072 33 := by
  decide +kernel
private def chunkH2 (b : ℕ) : Bool :=
  let tds41 := tiledRows (rowsH2.take 41)
  let tds42 := tiledRows rowsH2
  let t12 := tile 12 1602 14
  let t5 := tile 5 13 15
  let t7 := tile 7 23 15
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else
    let base := j * 131072
    let m0 := (t12 >>> (base % 12)) &&& (2 ^ 131072 - 1)
    let m1 := if 12 ≤ j then m0 &&& (t5 >>> (base % 5)) else m0
    let m2 := if 176 ≤ j then m1 &&& (t7 >>> (base % 7)) else m1
    let tds := if j = 1 then tds41 else tds42
    step4 base tds m2 m2 m2 m2 == 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev highH2_cert (b : Fin 128) : chunkH2 b.val = true := by
  fin_cases b <;> decide +kernel
private lemma not_mod3_eq2 {n : ℕ} (h : 26244 < n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8) :
    n % 3 ≠ 2 := by
  intro h3
  have hle := hp8 3 (by decide) (by decide) ⟨1, by decide, by omega⟩
  omega
private lemma not_split5 {n : ℕ} (h : 1562500 < n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8) :
    (13 : ℕ).testBit (n % 5) = true := by
  have h5 : n % 5 ≠ 1 ∧ n % 5 ≠ 4 := by
    constructor <;> intro hm
    · have hle := hp8 5 (by decide) (by decide) ⟨2, by decide, by omega⟩; omega
    · have hle := hp8 5 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 := by omega
  rcases this with hm | hm | hm <;> (rw [hm]; decide)
private lemma not_split7 {n : ℕ} (h : 23059204 < n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8) :
    (23 : ℕ).testBit (n % 7) = true := by
  have h7 : n % 7 ≠ 3 ∧ n % 7 ≠ 5 ∧ n % 7 ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hm
    · have hle := hp8 7 (by decide) (by decide) ⟨2, by decide, by omega⟩; omega
    · have hle := hp8 7 (by decide) (by decide) ⟨3, by decide, by omega⟩; omega
    · have hle := hp8 7 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
  rcases this with hm | hm | hm | hm <;> (rw [hm]; decide)
private lemma band4_apply {base width cnt n : ℕ} (hb : band4OK base width cnt)
    (hlo : base ≤ n) (hhi : n < base + width) (h12 : n % 4 = 1 ∨ n % 4 = 2) (h3 : n % 3 ≠ 2) :
    ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hw, hall, hzero⟩ := hb
  let ds := rowsH2.take cnt
  have hvalid : ∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base := fun d hd =>
    ⟨rowH2_valid d (List.mem_of_mem_take hd), of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  have hlen : 4 ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    let k := n - base
    have hbk : base + k = n := by omega
    have hm := maskH2_bit (show k < width by omega) hw (by rw [hbk]; exact h12) (by rw [hbk]; exact h3)
    have hk := step4_keeps base k (by omega) ds hvalid (maskH2 base width) (maskH2 base width) (maskH2 base width) (maskH2 base width) 0
      (fun _ => hm) (fun _ => hm) (fun _ => hm) (fun _ => hm) (by rw [zero_add, hbk]; omega)
    dsimp only [ds] at hk
    dsimp only at hzero
    rw [hzero] at hk
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk)
  exact exists_fin_of_hitList (rowsH2_nodup.sublist ((List.take_sublist cnt rowsH2).map SieveRow.p))
    (fun d hd => (hvalid d hd).1) hlen
private lemma highH2_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824)
    (h12 : n % 4 = 1 ∨ n % 4 = 2)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8) :
    ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  let base := j * 131072
  let m0 := (tile 12 1602 14 >>> (base % 12)) &&& (2 ^ 131072 - 1)
  let m1 := if 12 ≤ j then m0 &&& (tile 5 13 15 >>> (base % 5)) else m0
  let m2 := if 176 ≤ j then m1 &&& (tile 7 23 15 >>> (base % 7)) else m1
  have hm0 : m0.testBit k = true := by
    change (maskH2 base 131072).testBit k = true
    exact maskH2_bit hk (le_refl _) (by rw [hjk]; exact h12) (by rw [hjk]; exact not_mod3_eq2 (by omega) hp8)
  have hm1 : m1.testBit k = true := by
    dsimp only [m1]
    split_ifs with h12j
    · have hb5 := not_split5 (show 1562500 < n by omega) hp8
      have hmod : (base % 5 + k) % 5 = n % 5 := by rw [← hjk]; simp [base, Nat.add_mod]
      have hlt5 : base % 5 < 5 := Nat.mod_lt _ (by decide)
      have ht5 := tile_keeps 5 13 15 (base % 5 + k) (by omega) (by rw [hmod]; exact hb5)
      simp [Nat.testBit_shiftRight, hm0, ht5]
    · exact hm0
  have hm2 : m2.testBit k = true := by
    dsimp only [m2]
    split_ifs with h176j
    · have hb7 := not_split7 (show 23059204 < n by omega) hp8
      have hmod : (base % 7 + k) % 7 = n % 7 := by rw [← hjk]; simp [base, Nat.add_mod]
      have hlt7 : base % 7 < 7 := Nat.mod_lt _ (by decide)
      have ht7 := tile_keeps 7 23 15 (base % 7 + k) (by omega) (by rw [hmod]; exact hb7)
      simp [Nat.testBit_shiftRight, hm1, ht7]
    · exact hm1
  have hchunk := highH2_cert ⟨j / 64, by omega⟩
  dsimp only [chunkH2] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
  by_cases hj1 : j = 1
  · rw [if_pos hj1] at hall
    have hzero : step4 base (tiledRows (rowsH2.take 41)) m2 m2 m2 m2 = 0 := hall
    have hvalid : ∀ d ∈ rowsH2.take 41, ValidRow d ∧ 4 * d.p ^ 2 < base := by
      intro d hd
      have h4 := of_decide_eq_true ((List.all_eq_true.mp rowsH2_41_lt131072) d hd)
      exact ⟨rowH2_valid d (List.mem_of_mem_take hd), by dsimp [base]; omega⟩
    have hlen : 4 ≤ ((rowsH2.take 41).filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
      by_contra! hlt
      have hk' := step4_keeps base k hk (rowsH2.take 41) hvalid m2 m2 m2 m2 0
        (fun _ => hm2) (fun _ => hm2) (fun _ => hm2) (fun _ => hm2) (by rw [zero_add, hjk]; omega)
      rw [hzero] at hk'
      exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
    exact exists_fin_of_hitList (rowsH2_nodup.sublist ((List.take_sublist 41 rowsH2).map SieveRow.p))
      (fun d hd => (hvalid d hd).1) hlen
  · rw [if_neg hj1] at hall
    have hzero : step4 base (tiledRows rowsH2) m2 m2 m2 m2 = 0 := hall
    have hvalid : ∀ d ∈ rowsH2, ValidRow d ∧ 4 * d.p ^ 2 < base := by
      intro d hd
      have h4 := of_decide_eq_true ((List.all_eq_true.mp rowsH2_lt262144) d hd)
      exact ⟨rowH2_valid d hd, by dsimp [base]; omega⟩
    have hlen : 4 ≤ (rowsH2.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
      by_contra! hlt
      have hk' := step4_keeps base k hk rowsH2 hvalid m2 m2 m2 m2 0
        (fun _ => hm2) (fun _ => hm2) (fun _ => hm2) (fun _ => hm2) (by rw [zero_add, hjk]; omega)
      rw [hzero] at hk'
      exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
    exact exists_fin_of_hitList rowsH2_nodup (fun d hd => (hvalid d hd).1) hlen
private def witsH2 : List FourWit := [
  ⟨6013, 8, 18, 75, 10, 27, 72, 12, 45, 62, 19, 36, 66⟩,
  ⟨6021, 4, 23, 74, 4, 26, 73, 7, 14, 76, 14, 28, 71⟩,
  ⟨6030, 1, 10, 77, 5, 23, 74, 5, 26, 73, 7, 50, 59⟩,
  ⟨6042, 7, 8, 77, 7, 37, 68, 23, 32, 67, 23, 52, 53⟩,
  ⟨6049, 9, 28, 72, 10, 18, 75, 12, 24, 73, 12, 44, 63⟩,
  ⟨6050, 5, 29, 72, 5, 48, 61, 7, 15, 76, 7, 49, 60⟩,
  ⟨6053, 1, 24, 74, 1, 54, 56, 4, 41, 66, 8, 33, 70⟩,
  ⟨6073, 4, 36, 69, 6, 41, 66, 13, 48, 60, 14, 39, 66⟩,
  ⟨6078, 2, 43, 65, 5, 47, 62, 7, 10, 77, 14, 29, 71⟩,
  ⟨6090, 1, 40, 67, 4, 43, 65, 5, 17, 76, 5, 32, 71⟩,
  ⟨6097, 2, 3, 78, 12, 52, 57, 24, 36, 65, 29, 30, 66⟩,
  ⟨6105, 2, 25, 74, 4, 40, 67, 7, 34, 70, 10, 23, 74⟩,
  ⟨6125, 2, 45, 64, 4, 5, 78, 4, 22, 75, 5, 18, 76⟩,
  ⟨6142, 3, 7, 78, 15, 21, 74, 15, 34, 69, 18, 43, 63⟩,
  ⟨6154, 3, 31, 72, 3, 39, 68, 9, 12, 77, 12, 39, 67⟩,
  ⟨6157, 3, 8, 78, 3, 48, 62, 6, 45, 64, 10, 36, 69⟩,
  ⟨6165, 2, 44, 65, 2, 55, 56, 8, 25, 74, 10, 17, 76⟩,
  ⟨6177, 1, 20, 76, 2, 53, 58, 4, 44, 65, 4, 55, 56⟩,
  ⟨6210, 5, 16, 77, 5, 52, 59, 7, 44, 65, 7, 55, 56⟩,
  ⟨6218, 1, 21, 76, 8, 15, 77, 8, 23, 75, 9, 19, 76⟩,
  ⟨6233, 2, 30, 73, 3, 40, 68, 4, 21, 76, 5, 32, 72⟩,
  ⟨6238, 3, 30, 73, 17, 18, 75, 19, 39, 66, 30, 37, 63⟩,
  ⟨6245, 4, 30, 73, 7, 36, 70, 10, 31, 72, 10, 39, 68⟩,
  ⟨6253, 5, 12, 78, 6, 21, 76, 12, 22, 75, 13, 30, 72⟩,
  ⟨6262, 3, 13, 78, 3, 18, 77, 3, 42, 67, 14, 21, 75⟩,
  ⟨6285, 4, 37, 70, 5, 22, 76, 5, 28, 74, 8, 50, 61⟩,
  ⟨6290, 4, 55, 57, 13, 45, 64, 15, 17, 76, 15, 32, 71⟩,
  ⟨6297, 5, 56, 56, 10, 34, 71, 11, 20, 76, 14, 25, 74⟩,
  ⟨6318, 1, 29, 74, 7, 37, 70, 10, 17, 77, 11, 34, 71⟩,
  ⟨6325, 4, 15, 78, 15, 18, 76, 18, 49, 60, 24, 50, 57⟩,
  ⟨6333, 2, 20, 77, 4, 29, 74, 8, 37, 70, 11, 46, 64⟩,
  ⟨6370, 3, 40, 69, 4, 27, 75, 13, 24, 75, 13, 51, 60⟩,
  ⟨6378, 4, 11, 79, 5, 32, 73, 7, 20, 77, 16, 49, 61⟩,
  ⟨6402, 1, 1, 80, 1, 25, 76, 7, 32, 73, 8, 43, 67⟩,
  ⟨6406, 3, 54, 59, 5, 45, 66, 6, 21, 77, 6, 49, 63⟩,
  ⟨6414, 1, 22, 77, 2, 13, 79, 2, 37, 71, 5, 55, 58⟩,
  ⟨6433, 5, 18, 78, 6, 54, 59, 9, 24, 76, 15, 32, 72⟩,
  ⟨6450, 1, 7, 80, 4, 47, 65, 5, 44, 67, 5, 52, 61⟩,
  ⟨6453, 1, 26, 76, 2, 7, 80, 4, 14, 79, 4, 31, 74⟩,
  ⟨6457, 6, 39, 70, 7, 18, 78, 9, 30, 74, 16, 24, 75⟩,
  ⟨6469, 9, 42, 68, 14, 33, 72, 14, 48, 63, 18, 31, 72⟩,
  ⟨6477, 2, 43, 68, 5, 26, 76, 8, 22, 77, 16, 50, 61⟩,
  ⟨6493, 3, 20, 78, 21, 24, 74, 21, 54, 56, 24, 34, 69⟩,
  ⟨6498, 1, 16, 79, 1, 49, 64, 5, 43, 68, 7, 7, 80⟩,
  ⟨6510, 2, 55, 59, 5, 34, 73, 5, 38, 71, 10, 13, 79⟩,
  ⟨6517, 1, 54, 60, 6, 9, 80, 12, 17, 78, 15, 44, 66⟩,
  ⟨6518, 2, 45, 67, 7, 50, 63, 9, 14, 79, 9, 31, 74⟩,
  ⟨6545, 1, 12, 80, 4, 48, 65, 8, 9, 80, 10, 19, 78⟩,
  ⟨6557, 2, 37, 72, 3, 52, 62, 6, 11, 80, 12, 22, 77⟩,
  ⟨6573, 2, 13, 80, 5, 52, 62, 10, 43, 68, 11, 26, 76⟩,
  ⟨6609, 2, 26, 77, 2, 46, 67, 7, 28, 76, 7, 44, 68⟩,
  ⟨6610, 9, 48, 65, 12, 15, 79, 12, 29, 75, 15, 56, 57⟩,
  ⟨6637, 3, 38, 72, 11, 54, 60, 16, 45, 66, 21, 36, 70⟩,
  ⟨6638, 1, 54, 61, 5, 23, 78, 5, 57, 58, 6, 19, 79⟩,
  ⟨6642, 1, 20, 79, 1, 40, 71, 4, 49, 65, 5, 29, 76⟩,
  ⟨6658, 3, 32, 75, 3, 45, 68, 4, 9, 81, 12, 45, 67⟩,
  ⟨6670, 3, 10, 81, 10, 51, 63, 15, 19, 78, 15, 51, 62⟩,
  ⟨6673, 3, 42, 70, 6, 54, 61, 12, 48, 65, 20, 33, 72⟩,
  ⟨6678, 5, 53, 62, 17, 55, 58, 19, 29, 74, 25, 47, 62⟩,
  ⟨6682, 3, 52, 63, 20, 39, 69, 25, 36, 69, 27, 52, 57⟩,
  ⟨6693, 2, 17, 80, 14, 16, 79, 14, 49, 64, 16, 31, 74⟩,
  ⟨6697, 6, 10, 81, 12, 37, 72, 15, 46, 66, 17, 18, 78⟩,
  ⟨6710, 1, 25, 78, 3, 35, 74, 7, 10, 81, 10, 43, 69⟩,
  ⟨6714, 1, 28, 77, 4, 37, 73, 4, 47, 67, 5, 17, 80⟩,
  ⟨6742, 3, 3, 82, 9, 10, 81, 18, 33, 73, 19, 45, 66⟩,
  ⟨6765, 2, 19, 80, 4, 5, 82, 4, 43, 70, 5, 46, 68⟩,
  ⟨6778, 8, 33, 75, 9, 44, 69, 9, 51, 64, 15, 37, 72⟩,
  ⟨6794, 1, 48, 67, 4, 53, 63, 8, 13, 81, 8, 57, 59⟩,
  ⟨6825, 1, 10, 82, 5, 32, 76, 5, 52, 64, 8, 19, 80⟩,
  ⟨6858, 1, 56, 61, 5, 47, 68, 11, 31, 76, 13, 17, 80⟩,
  ⟨6862, 6, 51, 65, 7, 27, 78, 9, 34, 75, 15, 54, 61⟩,
  ⟨6882, 4, 25, 79, 5, 56, 61, 7, 47, 68, 11, 19, 80⟩,
  ⟨6885, 1, 22, 80, 4, 55, 62, 7, 44, 70, 14, 17, 80⟩,
  ⟨6890, 5, 33, 76, 5, 41, 72, 7, 21, 80, 8, 51, 65⟩,
  ⟨6902, 2, 3, 83, 3, 13, 82, 5, 46, 69, 6, 25, 79⟩,
  ⟨6913, 6, 46, 69, 8, 57, 60, 10, 27, 78, 21, 46, 66⟩,
  ⟨6941, 3, 34, 76, 4, 6, 83, 4, 29, 78, 4, 45, 70⟩,
  ⟨6942, 2, 7, 83, 5, 26, 79, 7, 13, 82, 13, 38, 73⟩,
  ⟨6946, 5, 36, 75, 9, 33, 76, 9, 41, 72, 21, 24, 77⟩,
  ⟨6958, 1, 51, 66, 3, 15, 82, 6, 19, 81, 9, 46, 69⟩,
  ⟨6970, 3, 20, 81, 7, 36, 75, 11, 57, 60, 12, 51, 65⟩,
  ⟨6973, 3, 58, 60, 4, 51, 66, 5, 42, 72, 12, 30, 77⟩,
  ⟨7018, 4, 21, 81, 13, 57, 60, 15, 48, 67, 24, 41, 69⟩,
  ⟨7038, 2, 53, 65, 5, 17, 82, 7, 10, 83, 7, 50, 67⟩,
  ⟨7065, 7, 46, 70, 8, 35, 76, 14, 55, 62, 22, 41, 70⟩,
  ⟨7077, 1, 26, 80, 1, 40, 74, 8, 17, 82, 10, 44, 71⟩,
  ⟨7078, 3, 38, 75, 9, 39, 74, 11, 51, 66, 21, 54, 61⟩,
  ⟨7093, 1, 6, 84, 9, 54, 64, 12, 15, 82, 15, 28, 78⟩,
  ⟨7113, 2, 47, 70, 10, 17, 82, 14, 26, 79, 16, 56, 61⟩,
  ⟨7117, 3, 32, 78, 5, 6, 84, 6, 59, 60, 13, 42, 72⟩,
  ⟨7137, 4, 55, 64, 11, 46, 70, 20, 31, 76, 22, 53, 62⟩,
  ⟨7161, 2, 41, 74, 2, 46, 71, 4, 16, 83, 4, 37, 76⟩,
  ⟨7165, 3, 10, 84, 6, 27, 80, 10, 48, 69, 18, 21, 80⟩,
  ⟨7197, 2, 52, 67, 11, 26, 80, 11, 40, 74, 14, 35, 76⟩,
  ⟨7202, 3, 52, 67, 4, 25, 81, 5, 11, 84, 9, 55, 64⟩,
  ⟨7210, 1, 45, 72, 8, 39, 75, 9, 27, 80, 12, 45, 71⟩,
  ⟨7230, 1, 2, 85, 11, 47, 70, 14, 53, 65, 19, 55, 62⟩,
  ⟨7254, 1, 23, 82, 2, 5, 85, 2, 19, 83, 2, 47, 71⟩,
  ⟨7269, 2, 32, 79, 2, 44, 73, 4, 23, 82, 7, 38, 76⟩,
  ⟨7282, 1, 15, 84, 8, 57, 63, 19, 36, 75, 21, 21, 80⟩,
  ⟨7293, 2, 8, 85, 2, 20, 83, 10, 52, 67, 13, 20, 82⟩,
  ⟨7305, 2, 49, 70, 4, 8, 85, 4, 20, 83, 8, 29, 80⟩,
  ⟨7326, 1, 10, 85, 1, 43, 74, 1, 59, 62, 5, 49, 70⟩,
  ⟨7345, 6, 35, 78, 8, 15, 84, 15, 44, 72, 19, 30, 78⟩,
  ⟨7350, 1, 25, 82, 2, 11, 85, 5, 43, 74, 5, 59, 62⟩,
  ⟨7378, 3, 12, 85, 4, 51, 69, 9, 39, 76, 13, 45, 72⟩,
  ⟨7410, 4, 13, 85, 7, 31, 80, 7, 56, 65, 8, 11, 85⟩,
  ⟨7417, 6, 55, 66, 18, 42, 73, 18, 57, 62, 21, 24, 80⟩,
  ⟨7434, 1, 53, 68, 4, 23, 83, 13, 32, 79, 13, 44, 73⟩,
  ⟨7445, 1, 60, 62, 8, 55, 66, 10, 17, 84, 10, 28, 81⟩,
  ⟨7506, 5, 16, 85, 7, 41, 76, 8, 49, 71, 8, 61, 61⟩,
  ⟨7522, 5, 21, 84, 15, 39, 76, 21, 59, 60, 27, 48, 67⟩,
  ⟨7525, 6, 33, 80, 8, 30, 81, 9, 60, 62, 12, 55, 66⟩,
  ⟨7533, 2, 40, 77, 4, 11, 86, 5, 28, 82, 10, 53, 68⟩,
  ⟨7585, 4, 60, 63, 6, 18, 85, 14, 42, 75, 18, 50, 69⟩,
  ⟨7638, 7, 58, 65, 10, 47, 73, 11, 11, 86, 14, 49, 71⟩,
  ⟨7645, 12, 45, 74, 12, 51, 70, 16, 42, 75, 18, 60, 61⟩,
  ⟨7677, 2, 28, 83, 5, 16, 86, 10, 59, 64, 11, 34, 80⟩,
  ⟨7690, 3, 25, 84, 11, 60, 63, 15, 24, 83, 15, 52, 69⟩,
  ⟨7714, 1, 12, 87, 8, 9, 87, 8, 33, 81, 8, 45, 75⟩,
  ⟨7737, 5, 44, 76, 7, 62, 62, 8, 28, 83, 14, 50, 71⟩,
  ⟨7753, 6, 34, 81, 11, 24, 84, 15, 38, 78, 16, 21, 84⟩,
  ⟨7813, 9, 26, 84, 10, 12, 87, 18, 33, 80, 24, 26, 81⟩,
  ⟨7837, 6, 24, 85, 6, 45, 76, 12, 42, 77, 24, 50, 69⟩,
  ⟨7857, 2, 58, 67, 4, 40, 79, 7, 8, 88, 10, 19, 86⟩,
  ⟨7902, 1, 26, 85, 5, 49, 74, 7, 58, 67, 14, 59, 65⟩,
  ⟨7905, 2, 26, 85, 5, 22, 86, 5, 34, 82, 8, 40, 79⟩,
  ⟨7910, 3, 26, 85, 9, 50, 73, 11, 30, 83, 13, 46, 75⟩,
  ⟨7925, 2, 39, 80, 9, 10, 88, 9, 38, 80, 10, 16, 87⟩,
  ⟨7961, 2, 6, 89, 2, 54, 71, 6, 23, 86, 6, 55, 70⟩,
  ⟨8002, 3, 53, 72, 8, 63, 63, 9, 39, 80, 12, 17, 87⟩,
  ⟨8029, 3, 36, 82, 3, 44, 78, 6, 53, 72, 10, 48, 75⟩,
  ⟨8065, 12, 39, 80, 15, 28, 84, 18, 46, 75, 21, 30, 82⟩,
  ⟨8101, 1, 54, 72, 6, 12, 89, 6, 63, 64, 9, 36, 82⟩,
  ⟨8105, 1, 2, 90, 4, 60, 67, 5, 32, 84, 5, 48, 76⟩,
  ⟨8122, 12, 33, 83, 15, 29, 84, 15, 56, 69, 21, 25, 84⟩,
  ⟨8138, 7, 60, 67, 11, 31, 84, 13, 15, 88, 13, 20, 87⟩,
  ⟨8217, 5, 64, 64, 7, 38, 82, 10, 14, 89, 14, 25, 86⟩,
  ⟨8222, 1, 11, 90, 6, 31, 85, 13, 22, 87, 14, 49, 75⟩,
  ⟨8234, 1, 48, 77, 5, 55, 72, 7, 21, 88, 7, 36, 83⟩,
  ⟨8250, 1, 32, 85, 1, 43, 80, 8, 31, 85, 13, 41, 80⟩,
  ⟨8253, 2, 32, 85, 2, 43, 80, 4, 29, 86, 5, 22, 88⟩,
  ⟨8257, 6, 11, 90, 18, 43, 78, 20, 36, 81, 21, 54, 70⟩,
  ⟨8262, 2, 37, 83, 5, 29, 86, 13, 37, 82, 14, 29, 85⟩,
  ⟨8265, 1, 58, 70, 4, 32, 85, 4, 43, 80, 11, 20, 88⟩,
  ⟨8310, 2, 5, 91, 5, 53, 74, 10, 17, 89, 10, 61, 67⟩,
  ⟨8338, 3, 52, 75, 12, 25, 87, 12, 63, 65, 16, 39, 81⟩,
  ⟨8353, 1, 36, 84, 6, 6, 91, 12, 55, 72, 26, 54, 69⟩,
  ⟨8358, 1, 31, 86, 1, 46, 79, 2, 55, 73, 5, 38, 83⟩,
  ⟨8398, 3, 17, 90, 6, 9, 91, 6, 21, 89, 10, 27, 87⟩,
  ⟨8418, 4, 11, 91, 7, 25, 88, 8, 55, 73, 13, 32, 85⟩,
  ⟨8422, 14, 51, 75, 18, 23, 87, 22, 63, 63, 27, 42, 77⟩,
  ⟨8437, 2, 57, 72, 7, 48, 78, 9, 16, 90, 12, 47, 78⟩,
  ⟨8442, 11, 20, 89, 11, 64, 65, 13, 23, 88, 16, 31, 85⟩,
  ⟨8541, 2, 16, 91, 5, 46, 80, 8, 14, 91, 11, 26, 88⟩,
  ⟨8545, 2, 21, 90, 2, 54, 75, 11, 18, 90, 15, 24, 88⟩,
  ⟨8613, 1, 56, 74, 2, 47, 80, 4, 26, 89, 7, 10, 92⟩,
  ⟨8625, 2, 35, 86, 2, 61, 70, 4, 47, 80, 14, 50, 77⟩,
  ⟨8638, 3, 23, 90, 13, 30, 87, 18, 33, 85, 23, 45, 78⟩,
  ⟨8650, 3, 60, 71, 8, 45, 81, 12, 15, 91, 15, 37, 84⟩,
  ⟨8673, 2, 38, 85, 8, 47, 80, 10, 43, 82, 11, 34, 86⟩,
  ⟨8677, 1, 24, 90, 6, 60, 71, 10, 39, 84, 15, 64, 66⟩,
  ⟨8710, 5, 6, 93, 5, 51, 78, 9, 23, 90, 13, 21, 90⟩,
  ⟨8718, 2, 65, 67, 5, 58, 73, 7, 38, 85, 11, 26, 89⟩,
  ⟨8721, 1, 16, 92, 1, 64, 68, 4, 28, 89, 4, 31, 88⟩,
  ⟨8730, 4, 65, 67, 5, 28, 89, 5, 31, 88, 7, 20, 91⟩,
  ⟨8782, 6, 39, 85, 14, 45, 81, 18, 63, 67, 22, 27, 87⟩,
  ⟨8789, 1, 18, 92, 1, 52, 78, 6, 17, 92, 8, 25, 90⟩,
  ⟨8845, 4, 27, 90, 5, 42, 84, 13, 24, 90, 18, 36, 85⟩,
  ⟨8925, 5, 8, 94, 5, 34, 88, 10, 19, 92, 10, 44, 83⟩,
  ⟨8937, 1, 10, 94, 2, 47, 82, 5, 56, 76, 13, 32, 88⟩,
  ⟨8998, 3, 42, 85, 3, 58, 75, 5, 18, 93, 6, 49, 81⟩,
  ⟨9030, 1, 2, 95, 5, 13, 94, 5, 46, 83, 17, 50, 79⟩,
  ⟨9178, 3, 12, 95, 3, 40, 87, 4, 51, 81, 5, 63, 72⟩,
  ⟨9190, 1, 33, 90, 3, 30, 91, 9, 55, 78, 10, 21, 93⟩,
  ⟨9254, 2, 15, 95, 2, 41, 87, 2, 45, 85, 2, 67, 69⟩,
  ⟨9262, 9, 30, 91, 10, 51, 81, 17, 18, 93, 18, 37, 87⟩,
  ⟨9277, 5, 6, 96, 12, 22, 93, 14, 45, 84, 27, 58, 72⟩,
  ⟨9310, 6, 25, 93, 11, 33, 90, 18, 65, 69, 25, 51, 78⟩,
  ⟨9378, 1, 56, 79, 8, 17, 95, 11, 59, 76, 13, 53, 80⟩,
  ⟨9430, 3, 45, 86, 9, 18, 95, 18, 59, 75, 21, 42, 85⟩,
  ⟨9433, 6, 66, 71, 10, 42, 87, 10, 57, 78, 18, 55, 78⟩,
  ⟨9457, 3, 58, 78, 4, 15, 96, 6, 45, 86, 9, 60, 76⟩,
  ⟨9526, 2, 69, 69, 6, 9, 97, 6, 29, 93, 6, 51, 83⟩,
  ⟨9618, 4, 41, 89, 5, 43, 88, 5, 52, 83, 8, 23, 95⟩,
  ⟨9625, 2, 39, 90, 3, 20, 96, 9, 38, 90, 20, 24, 93⟩,
  ⟨9718, 13, 30, 93, 14, 69, 69, 21, 21, 94, 23, 33, 90⟩,
  ⟨9729, 2, 11, 98, 2, 38, 91, 2, 50, 85, 5, 10, 98⟩,
  ⟨9765, 1, 58, 80, 4, 55, 82, 8, 26, 95, 8, 65, 74⟩,
  ⟨9802, 8, 33, 93, 9, 64, 75, 15, 19, 96, 15, 36, 91⟩,
  ⟨9810, 1, 20, 97, 1, 28, 95, 11, 35, 92, 16, 23, 95⟩,
  ⟨9829, 9, 12, 98, 12, 42, 89, 12, 46, 87, 12, 66, 73⟩,
  ⟨9870, 2, 29, 95, 10, 19, 97, 10, 43, 89, 11, 55, 82⟩,
  ⟨9925, 12, 41, 90, 15, 22, 96, 15, 48, 86, 18, 24, 95⟩,
  ⟨9934, 3, 30, 95, 3, 33, 94, 3, 58, 81, 6, 63, 77⟩,
  ⟨9982, 1, 66, 75, 3, 57, 82, 6, 45, 89, 9, 10, 99⟩,
  ⟨9990, 2, 31, 95, 5, 19, 98, 5, 67, 74, 7, 70, 71⟩,
  ⟨10017, 1, 4, 100, 4, 65, 76, 5, 34, 94, 8, 47, 88⟩,
  ⟨10077, 4, 35, 94, 13, 38, 92, 14, 40, 91, 14, 59, 80⟩,
  ⟨10138, 9, 16, 99, 9, 29, 96, 20, 33, 93, 21, 56, 81⟩,
  ⟨10278, 5, 58, 83, 7, 25, 98, 7, 70, 73, 14, 71, 71⟩,
  ⟨10305, 2, 10, 101, 4, 17, 100, 5, 26, 98, 5, 38, 94⟩,
  ⟨10341, 2, 64, 79, 14, 41, 92, 14, 49, 88, 16, 26, 97⟩,
  ⟨10374, 2, 13, 101, 2, 31, 97, 2, 59, 83, 2, 71, 73⟩,
  ⟨10421, 1, 4, 102, 1, 58, 84, 4, 62, 81, 7, 34, 96⟩,
  ⟨10458, 1, 16, 101, 5, 32, 97, 8, 37, 95, 11, 64, 79⟩,
  ⟨10466, 3, 16, 101, 5, 21, 100, 5, 35, 96, 11, 12, 101⟩,
  ⟨10513, 1, 36, 96, 3, 10, 102, 3, 30, 98, 6, 26, 99⟩,
  ⟨10530, 1, 23, 100, 8, 65, 79, 13, 19, 100, 13, 56, 85⟩,
  ⟨10537, 5, 36, 96, 6, 49, 90, 13, 72, 72, 15, 54, 86⟩,
  ⟨10550, 2, 39, 95, 5, 11, 102, 5, 18, 101, 7, 49, 90⟩,
  ⟨10602, 1, 20, 101, 7, 53, 88, 7, 68, 77, 13, 32, 97⟩,
  ⟨10630, 1, 15, 102, 6, 55, 87, 10, 27, 99, 10, 63, 81⟩,
  ⟨10730, 1, 27, 100, 5, 36, 97, 5, 56, 87, 8, 71, 75⟩,
  ⟨10773, 1, 44, 94, 2, 55, 88, 8, 10, 103, 10, 47, 92⟩,
  ⟨10790, 1, 42, 95, 2, 65, 81, 3, 50, 91, 5, 19, 102⟩,
  ⟨10818, 1, 1, 104, 1, 71, 76, 7, 55, 88, 16, 19, 101⟩,
  ⟨10857, 2, 38, 97, 4, 5, 104, 4, 29, 100, 16, 20, 101⟩,
  ⟨10858, 7, 72, 75, 9, 24, 101, 9, 61, 84, 11, 39, 96⟩,
  ⟨11005, 3, 60, 86, 5, 24, 102, 5, 42, 96, 12, 45, 94⟩,
  ⟨11081, 1, 26, 102, 1, 66, 82, 3, 16, 104, 4, 43, 96⟩,
  ⟨11302, 9, 14, 105, 13, 27, 102, 21, 45, 94, 22, 57, 87⟩,
  ⟨11322, 1, 64, 85, 4, 55, 91, 7, 53, 92, 8, 43, 97⟩,
  ⟨11502, 2, 7, 107, 7, 43, 98, 10, 59, 89, 14, 55, 91⟩,
  ⟨11533, 6, 36, 101, 11, 66, 84, 20, 27, 102, 24, 34, 99⟩,
  ⟨11550, 1, 10, 107, 5, 17, 106, 5, 46, 97, 10, 29, 103⟩,
  ⟨11610, 11, 55, 92, 13, 25, 104, 13, 71, 80, 17, 64, 85⟩,
  ⟨11641, 9, 18, 106, 9, 34, 102, 9, 74, 78, 11, 48, 96⟩,
  ⟨11650, 7, 24, 105, 15, 47, 96, 15, 72, 79, 20, 51, 93⟩,
  ⟨11713, 2, 75, 78, 6, 21, 106, 27, 70, 78, 39, 56, 84⟩,
  ⟨11753, 1, 54, 94, 1, 66, 86, 4, 44, 99, 5, 8, 108⟩,
  ⟨11805, 2, 40, 101, 4, 70, 83, 10, 16, 107, 10, 76, 77⟩,
  ⟨11825, 2, 61, 90, 4, 28, 105, 6, 70, 83, 12, 41, 100⟩,
  ⟨11893, 2, 15, 108, 9, 24, 106, 20, 33, 102, 25, 72, 78⟩,
  ⟨11922, 4, 5, 109, 8, 77, 77, 11, 40, 101, 17, 32, 103⟩,
  ⟨12006, 1, 49, 98, 2, 11, 109, 2, 61, 91, 5, 10, 109⟩,
  ⟨12033, 4, 64, 89, 4, 76, 79, 8, 65, 88, 10, 22, 107⟩,
  ⟨12082, 3, 72, 83, 16, 45, 99, 27, 52, 93, 29, 45, 96⟩,
  ⟨12114, 1, 52, 97, 8, 13, 109, 8, 43, 101, 8, 55, 95⟩,
  ⟨12265, 4, 60, 93, 5, 24, 108, 5, 72, 84, 14, 63, 90⟩,
  ⟨12285, 2, 20, 109, 4, 13, 110, 5, 32, 106, 5, 38, 104⟩,
  ⟨12313, 3, 48, 100, 6, 66, 89, 8, 60, 93, 24, 44, 99⟩,
  ⟨12369, 1, 68, 88, 2, 22, 109, 2, 74, 83, 10, 13, 110⟩,
  ⟨12397, 2, 27, 108, 12, 43, 102, 18, 72, 83, 24, 61, 90⟩,
  ⟨12433, 2, 45, 102, 3, 18, 110, 9, 56, 96, 12, 25, 108⟩,
  ⟨12450, 4, 55, 97, 7, 49, 100, 11, 77, 80, 13, 20, 109⟩,
  ⟨12538, 9, 24, 109, 12, 37, 105, 17, 60, 93, 21, 71, 84⟩,
  ⟨12565, 1, 30, 108, 9, 78, 80, 10, 12, 111, 10, 57, 96⟩,
  ⟨12617, 2, 47, 102, 3, 8, 112, 4, 51, 100, 10, 14, 111⟩,
  ⟨12898, 1, 24, 111, 3, 35, 108, 21, 24, 109, 28, 33, 105⟩,
  ⟨12937, 3, 72, 88, 11, 60, 96, 16, 75, 84, 18, 47, 102⟩,
  ⟨12978, 4, 71, 89, 5, 67, 92, 13, 53, 100, 16, 29, 109⟩,
  ⟨13050, 1, 40, 107, 5, 16, 113, 5, 47, 104, 7, 76, 85⟩,
  ⟨13093, 4, 9, 114, 14, 24, 111, 15, 18, 112, 23, 30, 108⟩,
  ⟨13113, 2, 50, 103, 5, 68, 92, 8, 40, 107, 13, 20, 112⟩,
  ⟨13297, 6, 6, 115, 6, 45, 106, 18, 78, 83, 20, 24, 111⟩,
  ⟨13325, 3, 50, 104, 4, 78, 85, 6, 8, 115, 6, 80, 83⟩,
  ⟨13377, 5, 46, 106, 8, 52, 103, 11, 34, 110, 16, 64, 95⟩,
  ⟨13437, 4, 14, 115, 10, 56, 101, 11, 50, 104, 16, 70, 91⟩,
  ⟨13470, 1, 37, 110, 2, 79, 85, 5, 26, 113, 5, 47, 106⟩,
  ⟨13513, 6, 34, 111, 12, 12, 115, 12, 75, 88, 18, 33, 110⟩,
  ⟨13525, 9, 30, 112, 12, 66, 95, 14, 48, 105, 30, 31, 108⟩,
  ⟨13629, 2, 13, 116, 2, 20, 115, 2, 53, 104, 2, 80, 85⟩,
  ⟨13678, 3, 30, 113, 5, 57, 102, 5, 78, 87, 9, 69, 94⟩,
  ⟨13773, 2, 35, 112, 4, 74, 91, 8, 22, 115, 10, 77, 88⟩,
  ⟨13918, 2, 15, 117, 9, 29, 114, 9, 51, 106, 21, 34, 111⟩,
  ⟨14077, 3, 12, 118, 8, 18, 117, 10, 69, 96, 18, 48, 107⟩,
  ⟨14337, 4, 80, 89, 5, 74, 94, 11, 46, 110, 16, 25, 116⟩,
  ⟨14445, 8, 34, 115, 8, 50, 109, 11, 20, 118, 14, 32, 115⟩,
  ⟨14490, 1, 67, 100, 4, 55, 107, 8, 65, 101, 11, 40, 113⟩,
  ⟨14598, 2, 37, 115, 7, 25, 118, 17, 47, 110, 17, 70, 97⟩,
  ⟨14630, 1, 65, 102, 3, 85, 86, 6, 37, 115, 9, 25, 118⟩,
  ⟨14722, 3, 32, 117, 12, 63, 103, 12, 77, 93, 21, 84, 85⟩,
  ⟨15073, 9, 76, 96, 12, 23, 120, 15, 48, 112, 22, 30, 117⟩,
  ⟨15150, 1, 35, 118, 2, 85, 89, 5, 22, 121, 7, 70, 101⟩,
  ⟨15390, 2, 35, 119, 7, 46, 115, 11, 50, 113, 17, 70, 101⟩,
  ⟨15633, 1, 16, 124, 2, 2, 125, 8, 55, 112, 10, 77, 98⟩,
  ⟨15730, 4, 45, 117, 5, 24, 123, 5, 84, 93, 9, 68, 105⟩,
  ⟨15817, 11, 36, 120, 15, 66, 106, 18, 78, 97, 24, 29, 120⟩,
  ⟨15873, 4, 49, 116, 4, 71, 104, 8, 80, 97, 10, 43, 118⟩,
  ⟨16093, 3, 78, 100, 6, 51, 116, 8, 30, 123, 8, 75, 102⟩,
  ⟨16346, 3, 31, 124, 9, 53, 116, 9, 61, 112, 12, 89, 91⟩,
  ⟨16417, 6, 90, 91, 9, 44, 120, 10, 21, 126, 12, 12, 127⟩,
  ⟨16725, 1, 68, 110, 1, 82, 100, 8, 50, 119, 14, 20, 127⟩,
  ⟨16822, 9, 10, 129, 18, 37, 123, 18, 53, 117, 21, 90, 91⟩,
  ⟨16905, 1, 2, 130, 4, 83, 100, 10, 26, 127, 10, 86, 97⟩,
  ⟨17158, 2, 45, 123, 7, 78, 105, 9, 54, 119, 21, 29, 126⟩,
  ⟨17350, 3, 21, 130, 14, 45, 123, 15, 22, 129, 15, 66, 113⟩,
  ⟨17469, 5, 70, 112, 8, 59, 118, 11, 88, 98, 13, 20, 130⟩,
  ⟨17493, 1, 46, 124, 2, 92, 95, 4, 79, 106, 8, 23, 130⟩,
  ⟨17725, 12, 66, 115, 18, 45, 124, 21, 30, 128, 21, 72, 110⟩,
  ⟨17782, 5, 69, 114, 14, 81, 105, 15, 41, 126, 15, 54, 121⟩,
  ⟨17838, 1, 26, 131, 2, 47, 125, 2, 85, 103, 7, 10, 133⟩,
  ⟨18297, 4, 80, 109, 4, 91, 100, 7, 58, 122, 8, 43, 128⟩,
  ⟨19453, 2, 45, 132, 3, 20, 138, 6, 96, 101, 12, 78, 115⟩,
  ⟨19482, 4, 79, 115, 5, 31, 136, 7, 83, 112, 16, 95, 101⟩,
  ⟨19485, 4, 62, 125, 8, 10, 139, 10, 77, 116, 14, 40, 133⟩,
  ⟨19530, 8, 79, 115, 11, 55, 128, 11, 97, 100, 19, 20, 137⟩,
  ⟨19693, 12, 75, 118, 12, 90, 107, 21, 36, 134, 26, 96, 99⟩,
  ⟨19734, 2, 31, 137, 2, 91, 107, 5, 53, 130, 10, 95, 103⟩,
  ⟨20106, 1, 28, 139, 1, 61, 128, 4, 49, 133, 4, 77, 119⟩,
  ⟨20493, 4, 34, 139, 10, 52, 133, 13, 80, 118, 14, 56, 131⟩,
  ⟨20650, 3, 79, 120, 11, 48, 135, 12, 25, 141, 20, 81, 117⟩,
  ⟨21253, 6, 84, 119, 16, 66, 129, 18, 52, 135, 30, 63, 128⟩,
  ⟨22661, 6, 40, 145, 6, 55, 140, 6, 79, 128, 6, 92, 119⟩,
  ⟨22990, 2, 69, 135, 7, 21, 150, 15, 34, 147, 15, 51, 142⟩,
  ⟨23353, 4, 51, 144, 5, 108, 108, 9, 86, 126, 12, 40, 147⟩,
  ⟨24402, 1, 40, 151, 1, 95, 124, 4, 19, 155, 4, 85, 131⟩,
  ⟨27025, 4, 60, 153, 6, 45, 158, 6, 67, 150, 9, 112, 120⟩,
  ⟨30178, 3, 60, 163, 9, 116, 129, 12, 53, 165, 17, 108, 135⟩,
  ⟨30613, 6, 79, 156, 9, 16, 174, 9, 96, 146, 12, 65, 162⟩,
  ⟨30690, 1, 8, 175, 4, 7, 175, 5, 64, 163, 5, 92, 149⟩,
  ⟨34686, 2, 109, 151, 10, 19, 185, 14, 77, 169, 14, 89, 163⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev witsH2_cert : witsH2.all (fun w => decide (fourOK w)) = true := by decide +kernel
private def lowOKH2Bool (witNs : List ℕ) (n : ℕ) : Bool :=
  decide (n ≤ 6000) || (decide (n % 4 ≠ 1) && decide (n % 4 ≠ 2)) ||
  (rowsH2.take 2).any (fun d => decide (4 * d.p ^ 8 < n) && !(d.mask.testBit (n % d.p))) ||
  hitAtLeast n 4 (rowsH2.take 23) ||
  witNs.any (fun m => m == n)
private def lowChunkH2 (b : ℕ) : Bool :=
  let witNs := witsH2.map FourWit.n
  (List.range 512).all fun k => lowOKH2Bool witNs (6000 + b * 512 + k)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev lowH2_cert (b : Fin 57) : lowChunkH2 b.val = true := by
  fin_cases b <;> decide +kernel
theorem small_H2_false {n : ℕ} (hgt : 6000 < n) (h12 : n % 4 = 1 ∨ n % 4 = 2) (hlt : n < 1073741824)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8)
    (hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    {S : Set (ℕ × ℕ × ℕ)}
    (hS : ∀ t : ℕ × ℕ × ℕ, t ∈ S ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (hcard : S.encard = 3) : False := by
  by_cases hlow : n < 35000
  · let m := n - 6000
    have hchunk := lowH2_cert ⟨m / 512, by omega⟩
    dsimp only [lowChunkH2] at hchunk
    have hc := (List.all_eq_true.mp hchunk) (m % 512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [show 6000 + m / 512 * 512 + m % 512 = n by omega] at hc
    dsimp only [lowOKH2Bool] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (((hle | hne) | hp8hit) | h4hit) | hwit
    · omega
    · rcases h12 with h | h <;> first | exact hne.1 h | exact hne.2 h
    · obtain ⟨d, hd, hcond⟩ := List.any_eq_true.mp hp8hit
      have hcond' : 4 * d.p ^ 8 < n ∧ d.mask.testBit (n % d.p) = false := by simpa using hcond
      obtain ⟨hp, ho, ht⟩ := int_split_of_bit (rowH2_valid d (List.mem_of_mem_take hd)) hcond'.2
      have := hp8 d.p hp ho ht
      omega
    · exact hno4 (exists_fin_of_hitList (rowsH2_nodup.sublist ((List.take_sublist 23 rowsH2).map SieveRow.p))
        (fun d hd => rowH2_valid d (List.mem_of_mem_take hd)) (hitAtLeast_le_filter n 4 _ h4hit))
    · obtain ⟨w_n, hwn, heq⟩ := List.any_eq_true.mp hwit
      have heq' : w_n = n := beq_iff_eq.mp heq
      subst heq'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hwn
      exact not_isTerm_of_fourOK (of_decide_eq_true ((List.all_eq_true.mp witsH2_cert) w hw)) hS hcard
  · by_cases hmid : n < 131072
    · have h3 := not_mod3_eq2 (by omega) hp8
      obtain ⟨b1, b2, b3, b4, b5⟩ := bandsH2_cert
      by_cases h1 : n < 42000
      · exact hno4 (band4_apply b1 (by omega) h1 h12 h3)
      by_cases h2 : n < 42440
      · exact hno4 (band4_apply b2 (by omega) h2 h12 h3)
      by_cases h3' : n < 50000
      · exact hno4 (band4_apply b3 (by omega) h3' h12 h3)
      by_cases h4 : n < 80000
      · exact hno4 (band4_apply b4 (by omega) h4 h12 h3)
      exact hno4 (band4_apply b5 (by omega) hmid h12 h3)
    · exact hno4 (highH2_apply (by omega) hlt h12 hp8)
end A223734SmallSieveH2
namespace A004432Spacing
open Real Finset MeasureTheory
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open Real
namespace A004432Det
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p : ℕ}
section field
variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]
instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p
end field
end A004432Det
end
section
namespace A004432Det
open Matrix Module
end A004432Det
end
section
namespace A004432Det
open Polynomial
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K : Type*} [CommRing K]
end poly
variable (q R : ℕ)
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
variable (q R : ℕ)
end A004432Det.Divisibility
namespace A004432Det
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
end A004432Det.Primes
end
section
namespace A004432Det.Primes
end A004432Det.Primes
end
namespace A004432Det
end A004432Det
namespace A004432DetComparison
open Real
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real A004432DetComparison
end A004432PrimeMass
namespace A223734DetBridge
open Finset Real A004432DetComparison A004432PrimeMass
end A223734DetBridge
theorem sub_H2_82abc8a0 : OMA.R_oeis_a223734_R1_H3_R1_H2_R1.H2 := by
  intro n hgt h12 hp8 hno4 hterm
  by_cases hlt : n < 1073741824
  · exact A223734SmallSieveH2.small_H2_false hgt h12 hlt hp8 hno4
      (S := OMA.S_oeis_a223734.reps n) (fun _ => Iff.rfl) hterm.2
  · have hge : 2 ^ 30 ≤ n := by omega
    have hfour : ¬ 4 ∣ n := by omega
    exact A223734DetBridge.contra_large_of_count_223 hge hfour hp8 hno4
      (fun X hX P hP => PackingTheory223.count_split_of_term hgt hX hterm P hP)
end
theorem sub_H2 : OMA.R_oeis_a223734_R1_H3_R1.H2 :=
  OMA.R_oeis_a223734_R1_H3_R1_H2_R1.main sub_H1_82abc8a0 sub_H2_82abc8a0
end
theorem OMA.solution : OMA.R_oeis_a223734_R1.H3 :=
  OMA.R_oeis_a223734_R1_H3_R1.main sub_H1 sub_H2
