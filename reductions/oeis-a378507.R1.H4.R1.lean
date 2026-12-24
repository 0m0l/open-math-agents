import OMAReductions.R_oeis_a378507_R1

/-!
# Reduction of oeis-a378507.R1.H4

Carmichael's prime-square forcing (following @wchen-ai's `force_square` and
`odd_part_alternatives` in `oeis-a389860.R1.H3.R2.H1.R1`): any `x ≥ 1`
with `36 ∣ x`, `49 ∣ x`, `1849 ∣ x` that lacks a `φ`-partner (hence in
particular any counterexample to `H4`) satisfies `59455 ^ 2 ∣ x` when `8 ∣ x`,
and `(27 ∣ x ∧ 361 ∣ x) ∨ (¬ 27 ∣ x ∧ 13 ∣ x)` when `¬ 8 ∣ x`.
-/

-- Credit: @kili1 (adapting Carmichael forcing from @wchen-ai)

namespace OMA.R_oeis_a378507_R1_H4_R1

private lemma scale {d t : ℕ} (hd : 0 < d) (ht : d ∣ t) :
    (d * t).totient = d * t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul d t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

private lemma force_square {a d r : ℕ} (ha : 0 < a) (hp : (d + 1).Prime)
    (hc : r.Coprime (d + 1)) (hdr : d * r ∣ a)
    (mult : ∀ t : ℕ, r ∣ t → (d * t).totient = d * t.totient)
    (unique : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a) : (d + 1) ^ 2 ∣ a := by
  have hd : 0 < d := by have := hp.two_le; omega
  have eqphi (t : ℕ) (hrt : r ∣ t) (hpt : ¬ (d + 1) ∣ t) :
      (d * t).totient = ((d + 1) * t).totient := by
    rw [mult t hrt, Nat.totient_mul_of_prime_of_not_dvd hp hpt, Nat.add_one_sub_one]
  by_contra hsq
  by_cases hpa : d + 1 ∣ a
  · obtain ⟨t, he⟩ := hpa
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hrt := hc.dvd_of_dvd_mul_left (he ▸ ((dvd_mul_left r d).trans hdr))
    have hpt : ¬ (d + 1) ∣ t := fun h => hsq (he ▸ (by
      simpa only [pow_two] using Nat.mul_dvd_mul_left (d + 1) h))
    have h := unique (d * t) (Nat.mul_pos hd ht) (he ▸ eqphi t hrt hpt)
    rw [he, Nat.add_mul, Nat.one_mul] at h
    omega
  · obtain ⟨v, hv⟩ := hdr
    have he : a = d * (r * v) := by simpa only [Nat.mul_assoc] using hv
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hpt : ¬ (d + 1) ∣ r * v := fun h => hpa (he ▸ dvd_mul_of_dvd_right h d)
    have h := unique ((d + 1) * (r * v)) (Nat.mul_pos hp.pos ht)
      (he ▸ (eqphi (r * v) (dvd_mul_right r v) hpt).symm)
    rw [he, Nat.add_mul, Nat.one_mul] at h
    omega

private lemma force_full {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hp : (d + 1).Prime) (hdd : d ^ 2 ∣ a)
    (unique : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a) : (d + 1) ^ 2 ∣ a :=
  force_square ha hp (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d))
    (by simpa only [pow_two] using hdd) (fun _ => scale hd) unique

private lemma additional_squares {a : ℕ} (ha : 0 < a) (h8 : 8 ∣ a)
    (unique : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a) : 59455 ^ 2 ∣ a := by
  have h4 := (by decide : 4 ∣ 8).trans h8
  have h25 : 25 ∣ a := by
    apply force_square (d := 4) (r := 2) ha (by decide) (by decide) h8 _ unique
    intro z hz
    rw [show 4 * z = 2 * (2 * z) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 z),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hz]
    omega
  have h121 : 121 ∣ a := force_full (d := 10) ha (by decide) (by decide)
    ((by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25) unique
  have h529 : 529 ∣ a := force_full (d := 22) ha (by decide) (by decide)
    ((by decide : Nat.Coprime 4 121).mul_dvd_of_dvd_of_dvd h4 h121) unique
  have h2209 : 2209 ∣ a := force_full (d := 46) ha (by decide) (by decide)
    ((by decide : Nat.Coprime 4 529).mul_dvd_of_dvd_of_dvd h4 h529) unique
  have h1 := (by decide : Nat.Coprime 25 121).mul_dvd_of_dvd_of_dvd h25 h121
  have h2 := (by decide : Nat.Coprime (25 * 121) 529).mul_dvd_of_dvd_of_dvd h1 h529
  exact (by decide : Nat.Coprime (25 * 121 * 529) 2209).mul_dvd_of_dvd_of_dvd h2 h2209

private lemma odd_part_alternatives {a : ℕ} (ha : 0 < a) (h36 : 36 ∣ a) (h8 : ¬ 8 ∣ a)
    (unique : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a) :
    (27 ∣ a ∧ 361 ∣ a) ∨ (¬ 27 ∣ a ∧ 13 ∣ a) := by
  by_cases h27 : 27 ∣ a
  · left
    refine ⟨h27, ?_⟩
    have h108 := (by decide : Nat.Coprime 4 27).mul_dvd_of_dvd_of_dvd
      ((by decide : 4 ∣ 36).trans h36) h27
    apply force_square (d := 18) (r := 6) ha (by decide) (by decide) h108 _ unique
    intro z hz
    have h2 := (by decide : 2 ∣ 6).trans hz
    have h3 := (by decide : 3 ∣ 6).trans hz
    rw [show 18 * z = 2 * (3 * (3 * z)) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2 3) 3),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_right 3 z),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
    ring
  · right
    refine ⟨h27, ?_⟩
    obtain ⟨t, he⟩ := h36
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have h2 : ¬ 2 ∣ t := by omega
    have h3 : ¬ 3 ∣ t := by omega
    have c36 : Nat.Coprime 36 t := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2)
    by_contra h13
    have hpt : ¬ 13 ∣ t := fun h => h13 (he ▸ dvd_mul_of_dvd_right h 36)
    have e : (13 * t).totient = a.totient := by
      rw [he, Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) hpt,
        Nat.totient_mul c36, show Nat.totient 36 = 12 by decide]
    have h := unique (13 * t) (Nat.mul_pos (by decide) ht) e
    omega

/-- Multiples of `8` also divisible by `(1806 * 59455) ^ 2`. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → 8 ∣ x → (1806 * 59455) ^ 2 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient (Nat.totient y) = Nat.totient (Nat.totient x)

/-- Multiples of `1806 ^ 2` with `4 ∥ x`, satisfying the forced 3-adic / 13 / 19^2 alternatives. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x → ¬ 8 ∣ x → 1806 ^ 2 ∣ x →
  ((27 ∣ x ∧ 361 ∣ x) ∨ (¬ 27 ∣ x ∧ 13 ∣ x)) →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient (Nat.totient y) = Nat.totient (Nat.totient x)

theorem main : H1 → H2 → OMA.R_oeis_a378507_R1.H4 := by
  intro high low x hx h36 h49 h1849
  by_contra hno
  have only (z : ℕ) (hz : 0 < z) (he : z.totient = x.totient) : z = x := by
    by_contra hzx
    exact hno ⟨z, hz, hzx, congrArg Nat.totient he⟩
  have h1764 := (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h49
  have hb : 1806 ^ 2 ∣ x := by
    simpa only [show (1806 : ℕ) ^ 2 = (36 * 49) * 1849 by decide] using
      (by decide : Nat.Coprime (36 * 49) 1849).mul_dvd_of_dvd_of_dvd h1764 h1849
  by_cases h8 : 8 ∣ x
  · have hd := additional_squares hx h8 only
    have both := (by decide : Nat.Coprime (1806 ^ 2) (59455 ^ 2)).mul_dvd_of_dvd_of_dvd hb hd
    exact hno (high x hx h8 (by simpa only [mul_pow] using both))
  · exact hno (low x hx h8 hb (odd_part_alternatives hx h36 h8 only))

end OMA.R_oeis_a378507_R1_H4_R1
