import FormalConjectures.OEIS.«41»

-- Credit: @perturbedmuffin
namespace OMA.R_OeisA41_noPowerPartitionNumber_R3

open Real

/-- Rademacher's approximation with four terms. The phase factors for
denominators 3 and 4 come from the Dedekind sums s(1,3)=1/18 and s(1,4)=1/8.
The remainder is Johansson (2012), equations (1.4)–(1.8), with N=4. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let z : ℝ := 24 * (n : ℝ) - 1
  let C := π * Real.sqrt z / 6
  let U := fun x : ℝ => Real.cosh x - Real.sinh x / x
  let T := 4 / z * (Real.sqrt 3 * U C + (-1 : ℝ) ^ n * Real.sqrt (3 / 2) * U (C / 2) +
    2 * Real.cos (π / 18 - 2 * π * n / 3) * U (C / 3) +
    Real.sqrt 3 * Real.cos (π / 8 - π * n / 2) * U (C / 4))
  let R := 44 * π ^ 2 / (225 * Real.sqrt 12) +
    π * Real.sqrt 2 / 75 * Real.sqrt (4 / ((n : ℝ) - 1)) *
      Real.sinh (π / 4 * Real.sqrt (2 * (n : ℝ) / 3))
  |(Nat.partitionNumber n : ℝ) - T| ≤ R

/-- For each relevant prime exponent, the explicit real interval lies between
successive powers. Its lower end may extend below 1 when the first candidate
base is 2. This estimate contains no partition numbers. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ q : ℕ, q.Prime →
  let z : ℝ := 24 * (n : ℝ) - 1
  let C := π * Real.sqrt z / 6
  let U := fun x : ℝ => Real.cosh x - Real.sinh x / x
  let T := 4 / z * (Real.sqrt 3 * U C + (-1 : ℝ) ^ n * Real.sqrt (3 / 2) * U (C / 2) +
    2 * Real.cos (π / 18 - 2 * π * n / 3) * U (C / 3) +
    Real.sqrt 3 * Real.cos (π / 8 - π * n / 2) * U (C / 4))
  let R := 44 * π ^ 2 / (225 * Real.sqrt 12) +
    π * Real.sqrt 2 / 75 * Real.sqrt (4 / ((n : ℝ) - 1)) *
      Real.sinh (π / 4 * Real.sqrt (2 * (n : ℝ) / 3))
  (2 : ℝ) ^ q ≤ T + R → ∃ t : ℕ,
    (t ≤ 1 ∨ (t : ℝ) ^ q < T - R) ∧ T + R < ((t + 1 : ℕ) : ℝ) ^ q

lemma interval_excludes_power {T R : ℝ} {b q : ℕ} (hb : 1 < b)
    (hnear : |(b : ℝ) ^ q - T| ≤ R)
    (hgap : (2 : ℝ) ^ q ≤ T + R → ∃ t : ℕ,
      (t ≤ 1 ∨ (t : ℝ) ^ q < T - R) ∧ T + R < ((t + 1 : ℕ) : ℝ) ^ q) : False := by
  obtain ⟨hle, hge⟩ := abs_le.mp hnear
  have hbnd : (2 : ℝ) ^ q ≤ (b : ℝ) ^ q := by exact_mod_cast Nat.pow_le_pow_left hb q
  obtain ⟨t, hlo, hhi⟩ := hgap (by linarith)
  rcases le_or_gt b t with h | h
  · have hpow : (b : ℝ) ^ q ≤ (t : ℝ) ^ q := by exact_mod_cast Nat.pow_le_pow_left h q
    rcases hlo with ht | ht
    · omega
    · linarith
  · have hpow : ((t + 1 : ℕ) : ℝ) ^ q ≤ (b : ℝ) ^ q := by
      exact_mod_cast Nat.pow_le_pow_left h q
    linarith

theorem main : H1 → H2 → type_of% @OeisA41.noPowerPartitionNumber := by
  rintro approx separation n ⟨b, e, hb, he, hpow⟩
  have hpn : 1 < Nat.partitionNumber n := hpow ▸ Nat.one_lt_pow (by omega) hb
  have hn : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> simp [Nat.partitionNumber_zero, Nat.partitionNumber_one] at hpn
  obtain ⟨q, hq, d, hd⟩ := Nat.exists_prime_and_dvd (n := e) (by omega)
  have hdpos : d ≠ 0 := by rintro rfl; simp_all
  have hx : 1 < b ^ d := Nat.one_lt_pow hdpos hb
  have hid : (b ^ d) ^ q = Nat.partitionNumber n := by
    rw [← pow_mul, Nat.mul_comm d q, ← hd, hpow]
  have hnear := approx n hn
  dsimp only at hnear
  rw [← hid, Nat.cast_pow] at hnear
  exact interval_excludes_power hx hnear (separation n hn q hq)

end OMA.R_OeisA41_noPowerPartitionNumber_R3
