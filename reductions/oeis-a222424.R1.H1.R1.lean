import OMAReductions.R_oeis_a222424_R1

-- Reduction oeis-a222424.R1.H1.R1 of step oeis-a222424.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a222424_R1_H1_R1

def H1 : Prop :=
  {j : ℕ | j % 7 ≠ 0 ∧ j % 11 ≠ 3 ∧ j % 11 ≠ 5 ∧
    (32 * 4096 ^ j - 3).Prime ∧ (32 * 4096 ^ j + 11).Prime}.Finite

def H2 : Prop :=
  {j : ℕ | j % 3 ≠ 1 ∧ j % 5 ≠ 3 ∧ j % 7 ≠ 2 ∧ j % 11 ≠ 1 ∧ j % 11 ≠ 10 ∧
    (512 * 4096 ^ j - 3).Prime ∧ (512 * 4096 ^ j + 11).Prime}.Finite

private theorem periodic_pow (j : ℕ) {p d : ℕ} (hp : 4096 ^ d ≡ 1 [MOD p]) :
    4096 ^ j ≡ 4096 ^ (j % d) [MOD p] := by
  have h := (hp.pow (j / d)).mul_right (4096 ^ (j % d))
  rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h

private theorem upper_sieve {a j p d r : ℕ} (hprime : (a * 4096 ^ j + 11).Prime)
    (hp : p.Prime) (hlt : p < a * 4096 ^ j + 11)
    (hperiod : 4096 ^ d ≡ 1 [MOD p]) (hzero : a * 4096 ^ r + 11 ≡ 0 [MOD p]) :
    j % d ≠ r := by
  intro hr
  have h := ((periodic_pow j hperiod).mul_left a).add_right 11
  rw [hr] at h
  exact R_oeis_a222424_R1.not_dvd_prime hprime hp hlt
    (Nat.modEq_zero_iff_dvd.mp (h.trans hzero))

private theorem lower_sieve {a j p d r : ℕ} (hprime : (a * 4096 ^ j - 3).Prime)
    (hp : p.Prime) (hlt : p < a * 4096 ^ j - 3)
    (hperiod : 4096 ^ d ≡ 1 [MOD p]) (hthree : a * 4096 ^ r ≡ 3 [MOD p]) :
    j % d ≠ r := by
  intro hr
  have h := (periodic_pow j hperiod).mul_left a
  rw [hr] at h
  have hlarge : 3 ≤ a * 4096 ^ j := by
    have := hprime.two_le
    omega
  have hz : a * 4096 ^ j - 3 ≡ 0 [MOD p] :=
    (h.trans hthree).sub hlarge le_rfl (Nat.ModEq.refl 3)
  exact R_oeis_a222424_R1.not_dvd_prime hprime hp hlt (Nat.modEq_zero_iff_dvd.mp hz)

private theorem pow_eq (k r : ℕ) (hr : k % 12 = r) :
    2 ^ k = 2 ^ r * 4096 ^ (k / 12) := by
  calc
    2 ^ k = 2 ^ (12 * (k / 12) + r) := by rw [← hr, Nat.div_add_mod]
    _ = 2 ^ r * 4096 ^ (k / 12) := by
      rw [pow_add, pow_mul, mul_comm]
      rfl

theorem main : H1 → H2 → OMA.R_oeis_a222424_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a222424_R1.H1
  refine ((Set.finite_le_nat 5).union
    ((h1.image fun j => 12 * j + 5).union (h2.image fun j => 12 * j + 9))).subset ?_
  rintro k ⟨hr, hlower, hupper⟩
  by_cases hk : k ≤ 5
  · exact Or.inl hk
  have hlarge : 64 ≤ (2 : ℕ) ^ k :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 6 ≤ k by omega)
  have hdiv := Nat.div_add_mod k 12
  rcases hr with hr | hr
  · have heq : 2 ^ k = 32 * 4096 ^ (k / 12) := pow_eq k 5 hr
    rw [heq] at hlower hupper hlarge
    refine Or.inr (Or.inl ⟨k / 12, ?_, by simpa only [hr] using hdiv⟩)
    exact ⟨upper_sieve (p := 43) hupper (by decide) (by omega) (by decide) (by decide),
      lower_sieve (p := 23) hlower (by decide) (by omega) (by decide) (by decide),
      upper_sieve (p := 23) hupper (by decide) (by omega) (by decide) (by decide),
      hlower, hupper⟩
  · have heq : 2 ^ k = 512 * 4096 ^ (k / 12) := pow_eq k 9 hr
    rw [heq] at hlower hupper hlarge
    refine Or.inr (Or.inr ⟨k / 12, ?_, by simpa only [hr] using hdiv⟩)
    exact ⟨upper_sieve (p := 19) hupper (by decide) (by omega) (by decide) (by decide),
      upper_sieve (p := 61) hupper (by decide) (by omega) (by decide) (by decide),
      upper_sieve (p := 43) hupper (by decide) (by omega) (by decide) (by decide),
      upper_sieve (p := 23) hupper (by decide) (by omega) (by decide) (by decide),
      lower_sieve (p := 23) hlower (by decide) (by omega) (by decide) (by decide),
      hlower, hupper⟩

end OMA.R_oeis_a222424_R1_H1_R1
