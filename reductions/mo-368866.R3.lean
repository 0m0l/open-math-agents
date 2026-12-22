import OMAStatements.S_mo_368866

/-!
# A factorial obstruction and prime-power descent for MathOverflow 368866

Source: https://mathoverflow.net/questions/368866
Credit: @TheBeems
The large-prime valuation argument follows @anywheredoor's LTS desk notes
859434 and 859437 on mo-368866.

For m = floor(z/4), no solution with z ≥ 4 has y dividing m!.
In particular z < 4y, with no search cutoff.
Indeed 4(m!)⁴ divides z!, whereas 4y⁴ cannot divide a positive x² + y³.
Thus some prime occurs in y with higher multiplicity than in m!.
If it is at most z, we can divide both coordinates by a specific power
of this prime and decrease the factorial on the right by its square.
-/

namespace OMA.R_mo_368866_R3

/-- The obstruction does not depend on the right side being a factorial. -/
theorem fourth_obstruction {x y : ℕ} (hpos : 0 < x ^ 2 + y ^ 3) :
    ¬ 4 * y ^ 4 ∣ x ^ 2 + y ^ 3 := by
  rintro ⟨k, hk⟩
  have hy : y ≠ 0 := by
    intro he
    rw [hk, he] at hpos
    simp at hpos
  have hk' : k ≠ 0 := by
    intro he
    rw [hk, he] at hpos
    simp at hpos
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero
    (show 4 * y * k ≠ 0 by positivity)
  rw [Nat.succ_eq_add_one] at ht
  have he : t * y ^ 3 = x ^ 2 := by
    apply Nat.add_right_cancel (m := y ^ 3)
    calc
      t * y ^ 3 + y ^ 3 = (t + 1) * y ^ 3 := by ring
      _ = x ^ 2 + y ^ 3 := by rw [← ht, hk]; ring
  have hc : t.Coprime (y ^ 3) := by
    have h1 : t.Coprime (t + 1) := by simp
    have hd : y ∣ t + 1 := ht ▸ dvd_mul_of_dvd_left (dvd_mul_left y 4) k
    exact (h1.of_dvd_right hd).pow_right 3
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd t (y ^ 3)) from Nat.isUnit_iff.mpr hc) he
  have hm : a ^ 2 % 4 ≠ 3 := by
    rw [Nat.pow_mod]
    have : a % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases a % 4 <;> decide
  rw [mul_assoc] at ht
  omega

private theorem double_block (m : ℕ) :
    (2 * m).factorial = m.centralBinom * m.factorial ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, sq, ← mul_assoc,
    Nat.add_choose_mul_factorial_mul_factorial]

theorem four_blocks {z : ℕ} (hz : 4 ≤ z) :
    4 * (z / 4).factorial ^ 4 ∣ z.factorial := by
  let m := z / 4
  obtain ⟨a, ha⟩ := Nat.two_dvd_centralBinom_of_one_le (show 0 < m by omega)
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial (show 2 * (2 * m) ≤ z by omega))
  refine ⟨(2 * m).centralBinom * a ^ 2, ?_⟩
  rw [double_block, double_block, ha]
  change _ = 4 * m.factorial ^ 4 * _
  ring

theorem factorial_exclusion {x y z : ℕ} (hz : 4 ≤ z)
    (h : x ^ 2 + y ^ 3 = z.factorial) : ¬ y ∣ (z / 4).factorial := by
  intro hy
  apply fourth_obstruction (x := x) (y := y) (by rw [h]; exact Nat.factorial_pos z)
  rw [h]
  exact (mul_dvd_mul_left 4 (pow_dvd_pow_of_dvd hy 4)).trans (four_blocks hz)

/-- A prime dividing both y and the factorial must occur there at least twice.
The valuation computation is adapted from LTS note 859434. -/
private theorem small_prime {x y z p : ℕ} (h : x ^ 2 + y ^ 3 = z.factorial)
    (hp : p.Prime) (hle : p ≤ z) (hy : p ∣ y) : 2 * p ≤ z ∧ p ∣ x := by
  have hd : p ∣ x ^ 2 + y ^ 3 := h.symm ▸ hp.dvd_factorial.mpr hle
  have hx := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow hy (by decide : 3 ≠ 0))).mpr hd)
  refine ⟨?_, hx⟩
  by_contra! hlt
  have hd2 : p ^ 2 ∣ z.factorial := by
    rw [← h]
    exact dvd_add (pow_dvd_pow_of_dvd hx 2)
      ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hy 3))
  let : Fact p.Prime := ⟨hp⟩
  have hv := (padicValNat_dvd_iff_le (n := 2) z.factorial_ne_zero).mp hd2
  have hl : 1 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hle)
  have hu : z / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hlt
  rw [← padicValNat_mul_div_factorial z, show z / p = 1 by omega,
    padicValNat_factorial_mul] at hv
  simp at hv

/-- This strict lower bound also excludes the zero cube base. -/
theorem cube_base_bound {x y z : ℕ} (hz : 4 ≤ z)
    (h : x ^ 2 + y ^ 3 = z.factorial) : z < 4 * y := by
  have hy : 0 < y := by
    obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (z / 2) (by omega)
    by_contra! he
    have := (small_prime h hq (by omega) (by rw [show y = 0 by omega]; exact dvd_zero _)).1
    omega
  by_contra! hle
  exact factorial_exclusion hz h (Nat.dvd_factorial hy (by omega))

/-- A solution must contain a prime power exceeding the multiplicity in m!.
For primes ≤ z the same power necessarily divides x. -/
theorem excess_prime {x y z : ℕ} (hz : 4 ≤ z) (h : x ^ 2 + y ^ 3 = z.factorial) :
    ∃ p : ℕ, p.Prime ∧
      let d := p ^ ((z / 4).factorial.factorization p + 1)
      d ∣ y ∧ (p ≤ z → 2 * p ≤ z ∧ d ∣ x) := by
  have hn := factorial_exclusion hz h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hn
  push Not at hn
  obtain ⟨p, k, hp, hpy, hpm⟩ := hn
  let v := (z / 4).factorial.factorization p
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne'] at hpm
  have hd : p ^ (v + 1) ∣ y := (pow_dvd_pow p (show v + 1 ≤ k by omega)).trans hpy
  refine ⟨p, hp, hd, ?_⟩
  intro hle
  obtain ⟨hs, hx⟩ := small_prime h hp hle ((dvd_pow_self p (Nat.succ_ne_zero v)).trans hd)
  refine ⟨hs, ?_⟩
  change p ^ (v + 1) ∣ x
  by_cases hv : v = 0
  · simpa [hv] using hx
  have hf : (p ^ (v + 1)) ^ 2 ∣ z.factorial := by
    have hm : p ^ v ∣ (z / 4).factorial := Nat.ordProj_dvd _ _
    have ht := (pow_dvd_pow_of_dvd hm 4).trans
      ((dvd_mul_left _ 4).trans (four_blocks hz))
    rw [← pow_mul] at ht ⊢
    exact (pow_dvd_pow _ (by omega)).trans ht
  rw [← h] at hf
  exact (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ((Nat.dvd_add_iff_left ((pow_dvd_pow_of_dvd hd 2).trans
      (pow_dvd_pow y (by decide : 2 ≤ 3)))).mpr hf)

/-- The cube base has a prime factor beyond z. -/
def H1 : Prop :=
  ∀ z p x b : ℕ, 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

/-- The smooth case after cancelling a forced square. -/
def H2 : Prop :=
  ∀ z p a b : ℕ, 21 < z → p.Prime → 2 * p ≤ z → 0 < b →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≤ z) →
    let d := p ^ ((z / 4).factorial.factorization p + 1)
    a ^ 2 + d * b ^ 3 ≠ z.factorial / d ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_368866.main := by
  intro h1 h2 x y z h
  by_contra! hz
  have hbound := cube_base_bound (by omega) h
  have hy : 0 < y := by omega
  by_cases smooth : ∀ q : ℕ, q.Prime → q ∣ y → q ≤ z
  · obtain ⟨p, hp, hd, hx⟩ := excess_prime (by omega) h
    let d := p ^ ((z / 4).factorial.factorization p + 1)
    have hpz := smooth p hp ((dvd_pow_self p (Nat.succ_ne_zero _)).trans hd)
    obtain ⟨hs, a, ha⟩ := hx hpz
    obtain ⟨b, hb⟩ := hd
    change x = d * a at ha
    change y = d * b at hb
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun e => by simp [hb, e] at hy
    apply h2 z p a b hz hp hs hb0 (fun q hq hqb =>
      smooth q hq (by rw [hb]; exact dvd_mul_of_dvd_right hqb _))
    have hd0 : 0 < d := pow_pos hp.pos _
    have hfac : z.factorial = (a ^ 2 + d * b ^ 3) * d ^ 2 := by rw [← h, ha, hb]; ring
    change a ^ 2 + d * b ^ 3 = z.factorial / d ^ 2
    rw [hfac, Nat.mul_div_cancel _ (pow_pos hd0 2)]
  · push Not at smooth
    obtain ⟨p, hp, ⟨b, hb⟩, hgt⟩ := smooth
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun e => by simp [hb, e] at hy
    exact h1 z p x b hz hp hgt hb0 (hb ▸ h)

end OMA.R_mo_368866_R3
