import OMAReductions.R_oeis_a073411_R1

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A073411
-- The two totient formulas are also explained by @prbuckley in the statement
-- and proved by @hafidh561 in reductions/oeis-a073411.R2.lean.
-- Here we use a single additive identity before any natural subtraction.

open OMA.S_oeis_a073411

private theorem product_value {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p * q - Nat.totient (p * q) - 1 + 2 = if p = q then p + 1 else p + q := by
  have h₁ := hp.two_le
  have h₂ := hq.two_le
  have e : Nat.totient (p * q) + (if p = q then p + 1 else p + q) = p * q + 1 := by
    by_cases h : p = q
    · subst q
      rw [if_pos rfl, Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p),
        Nat.totient_prime hp, Nat.mul_sub_left_distrib, mul_one]
      have : p ≤ p * p := Nat.le_mul_of_pos_left p hp.pos
      omega
    · rw [if_neg h, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h),
        Nat.totient_prime hp, Nat.totient_prime hq]
      have hprod : (p - 1 + 1) * (q - 1 + 1) = p * q := by
        rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hq.pos]
      nlinarith [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hq.pos]
  have hmin : 2 ≤ (if p = q then p + 1 else p + q) := by split <;> omega
  omega

theorem OMA.solution : OMA.R_oeis_a073411_R1.H1 := by
  intro k _ hk
  constructor
  · rintro ⟨_, ⟨_, p, q, hp, hq, rfl⟩, he⟩
    have h := product_value hp hq
    rw [he] at h
    split at h
    · exact Or.inl (by rwa [show k + 1 = p by omega])
    · exact Or.inr ⟨p, q, hp, hq, by assumption, h.symm⟩
  · rintro (h | ⟨p, q, hp, hq, hne, hs⟩)
    · refine ⟨_, ⟨hk.add_one.mul hk.add_one, k+1, k+1, h, h, rfl⟩, ?_⟩
      have hh := product_value h h
      rw [if_pos rfl] at hh
      omega
    · have hev := Nat.even_iff.mp hk
      have hp' := hp.eq_two_or_odd
      have hq' := hq.eq_two_or_odd
      have op : Odd p := Nat.odd_iff.mpr (by omega)
      have oq : Odd q := Nat.odd_iff.mpr (by omega)
      refine ⟨_, ⟨op.mul oq, p, q, hp, hq, rfl⟩, ?_⟩
      exact Nat.add_right_cancel ((product_value hp hq).trans ((if_neg hne).trans hs))
