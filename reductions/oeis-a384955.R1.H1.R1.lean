import OMAReductions.R_oeis_a384955_R1

-- Reduction oeis-a384955.R1.H1.R1 of step oeis-a384955.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a384955_R1_H1_R1

open OMA.S_oeis_a384955

/-- The remaining case, strengthened by the necessary relation between the
binary and quinary digit sums coming from a putative equality. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 11685817 ∣ m → ¬5 ∣ m →
    25 ≤ (Nat.digits 10 m).sum → 0 < (a m).factorization 5 →
    2 * ((Nat.digits 10 m).map (fun d =>
      if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1)).sum +
        (Nat.digits 5 (Nat.digits 10 m).sum).sum ≤
      4 * m.factorization 2 +
        4 * (Nat.digits 2 (Nat.digits 10 m).sum).sum →
    a m ≠ 10 ^ ((a m).factorization 5) * m

/-- Kummer's digit-sum formula at the prime two for the decimal multinomial. -/
def H2 : Prop :=
  ∀ m : ℕ, (a m).factorization 2 +
      (Nat.digits 2 (Nat.digits 10 m).sum).sum =
    ((Nat.digits 10 m).map (fun d => (Nat.digits 2 d).sum)).sum

/-- Kummer's digit-sum formula at the prime five for the decimal multinomial. -/
def H3 : Prop :=
  ∀ m : ℕ, 4 * (a m).factorization 5 +
      (Nat.digits 5 (Nat.digits 10 m).sum).sum =
    ((Nat.digits 10 m).map (fun d => (Nat.digits 5 d).sum)).sum

/-- The finite digitwise comparison underlying the strengthened condition.
Only digits outside 0, 4, and 8 contribute to the exceptional count. -/
def H4 : Prop :=
  ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) →
    2 * (ds.map (fun d => if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1)).sum +
        (ds.map (fun d => (Nat.digits 5 d).sum)).sum ≤
      4 * (ds.map (fun d => (Nat.digits 2 d).sum)).sum

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a384955_R1.H1 := by
  intro h1 h2 h3 h4 m hm hd h5 hs hp heq
  apply h1 m hm hd h5 hs hp
  · have e2 := h2 m
    have e5 := h3 m
    have hdigits := h4 (Nat.digits 10 m)
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    have ten : (10 : ℕ).factorization 2 = 1 := by
      have low := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 10) (k := 1)
        (by decide)).mp (by decide)
      have high : ¬2 ≤ (10 : ℕ).factorization 2 := fun le =>
        (by decide : ¬2 ^ 2 ∣ 10)
          ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mpr le)
      omega
    have h := congrArg (fun x : ℕ => x.factorization 2) heq
    change (a m).factorization 2 = _ at h
    rw [Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 10)).ne' hm.ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, ten] at h
    simp only [nsmul_eq_mul, mul_one, Nat.cast_id] at h
    change (a m).factorization 2 = (a m).factorization 5 + m.factorization 2 at h
    omega
  · exact heq

end OMA.R_oeis_a384955_R1_H1_R1
