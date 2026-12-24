import OMAReductions.R_oeis_a081978_R1_H2_R1

-- Credit: @kimihiro64
/-!
For a prime j > 22, j-1 is even. The prime-neighbor equation
p^(j-1) = 2q+1 is impossible modulo eight, and q = 2p^(j-1)+1
forces p = 3 modulo three. The halved-plus equation demands an odd
base and a power-of-two exponent, by factoring off the odd part.
The first neighbor equation remains unchanged.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H1_R1

private theorem square_mod_eight (x : ℕ) :
    x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  rw [Nat.mul_mod]
  have hb : x % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x % 8 = r at hb ⊢
  interval_cases r <;> decide

private theorem square_mod_three {p : ℕ} (h : p % 3 ≠ 0) : p ^ 2 ≡ 1 [MOD 3] := by
  change p ^ 2 % 3 = 1
  rw [pow_two, Nat.mul_mod]
  have hb : p % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize p % 3 = r at hb h ⊢
  interval_cases r <;> first | contradiction | decide

private theorem exclude_odd_neighbor {p q e a : ℕ} (hq : q.Prime) (he : e = 2 * a)
    (h : p ^ e = 2 * q + 1) : False := by
  have hs := square_mod_eight (p ^ a)
  rw [← pow_two, ← pow_mul, mul_comm a 2, ← he, h] at hs
  have hm : q % 4 = 0 := by omega
  have hd : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hq2 := (Nat.dvd_prime hq).mp hd |>.resolve_left (by decide : (2 : ℕ) ≠ 1)
  omega

private theorem plus_requires_three {p q e a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : e = 2 * a) (he1 : 0 < e) (h : q = 2 * p ^ e + 1) : p = 3 := by
  by_contra hne
  have hn : p % 3 ≠ 0 := by
    intro hz
    have h3 := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hz) |>.resolve_left
      (by decide : (3 : ℕ) ≠ 1)
    exact hne h3.symm
  have hr := (square_mod_three hn).pow a
  rw [← pow_mul, ← he, one_pow] at hr
  have heq := (hr.mul_left 2).add_right 1
  have hd : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [h]
    exact heq)
  have hq3 := (Nat.dvd_prime hq).mp hd |>.resolve_left (by decide : (3 : ℕ) ≠ 1)
  have hp0 : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ e)
  have hp1 := hp.one_lt.trans_le hp0
  omega

private theorem halved_plus_requires_power {p q e a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : e = 2 * a) (he1 : 0 < e) (h : 2 * q = p ^ e + 1) :
    q % 4 = 1 ∧ ∃ k : ℕ, e = 2 ^ k := by
  have hs := square_mod_eight (p ^ a)
  rw [← pow_two, ← pow_mul, mul_comm a 2, ← he] at hs
  refine ⟨by omega, ?_⟩
  have hp2 : p ≠ 2 := by
    intro h2
    subst p
    have hd : 2 ∣ 2 ^ e := dvd_pow_self _ (by omega)
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have hpo := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨k, m, hm, hek⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : e ≠ 0)
  let b := p ^ 2 ^ k
  have hbp : p ≤ b := by
    simpa only [b, pow_one] using Nat.pow_le_pow_right hp.pos (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
  have hb : 1 < b := hp.one_lt.trans_le hbp
  have hqb : 2 * q = b ^ m + 1 := by simpa only [b, hek, pow_mul] using h
  have hd : b + 1 ∣ 2 * q := by
    rw [hqb]
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow b 1
  obtain ⟨u, hu⟩ := (hpo.pow : Odd b)
  change b = 2 * u + 1 at hu
  obtain ⟨s, hd⟩ := hd
  have hprod : q = (u + 1) * s := by
    rw [show b + 1 = 2 * (u + 1) by omega, mul_assoc] at hd
    exact Nat.eq_of_mul_eq_mul_left (by decide) hd
  have heq := (Nat.dvd_prime hq).mp ⟨s, hprod⟩ |>.resolve_left (by omega : u + 1 ≠ 1)
  have hbm : b ^ m = b := by omega
  have hm1 : m = 1 := by
    obtain ⟨w, hw⟩ := hm
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have hl := Nat.pow_le_pow_right (by omega : 0 < b) hm2
    rw [hbm, pow_two] at hl
    have hh := Nat.mul_le_mul_right b (show 2 ≤ b by omega)
    omega
  exact ⟨k, by simpa only [hm1, mul_one] using hek⟩

private theorem necessary {p q j : ℕ} (hj : 22 < j) (hjp : j.Prime) (hp : p.Prime)
    (hq : q.Prime) (h : 2 * p ^ (j - 1) = q + 1 ∨ q = 2 * p ^ (j - 1) + 1 ∨
      2 * q = p ^ (j - 1) + 1 ∨ p ^ (j - 1) = 2 * q + 1) :
    2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
      (q % 4 = 1 ∧ (∃ k : ℕ, j - 1 = 2 ^ k) ∧ 2 * q = p ^ (j - 1) + 1) := by
  obtain ⟨a, ha⟩ := hjp.eq_two_or_odd'.resolve_left (by omega)
  have he : j - 1 = 2 * a := by omega
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨plus_requires_three hp hq he (by omega) h, h⟩)
  · obtain ⟨hmod, hpow⟩ := halved_plus_requires_power hp hq he (by omega) h
    exact Or.inr (Or.inr ⟨hmod, hpow, h⟩)
  · exact (exclude_odd_neighbor hq he h).elim

/-- At an exponent that is not a power of two, only the first two arms remain. -/
def H1 : Prop :=
  ∀ j : ℕ, 22 < j → j.Prime → (¬ ∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1))

/-- At a power-of-two exponent the third arm also remains, with q = 1 mod 4. -/
def H2 : Prop :=
  ∀ j : ℕ, 22 < j → j.Prime → (∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
        (q % 4 = 1 ∧ 2 * q = p ^ (j - 1) + 1))

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1.H1 := by
  intro h1 h2 j hj hjp
  by_cases he : ∃ k : ℕ, j - 1 = 2 ^ k
  · obtain ⟨p, q, hp, hq, hh⟩ := h2 j hj hjp he
    exact ⟨p, q, hp, hq, by tauto⟩
  · obtain ⟨p, q, hp, hq, hh⟩ := h1 j hj hjp he
    exact ⟨p, q, hp, hq, by tauto⟩

theorem exact_characterization : OMA.R_oeis_a081978_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro j hj hjp he
      obtain ⟨p, q, hp, hq, hh⟩ := h j hj hjp
      have hn := necessary hj hjp hp hq hh
      exact ⟨p, q, hp, hq, by tauto⟩
    · intro j hj hjp _
      obtain ⟨p, q, hp, hq, hh⟩ := h j hj hjp
      have hn := necessary hj hjp hp hq hh
      exact ⟨p, q, hp, hq, by tauto⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a081978_R1_H2_R1_H1_R1