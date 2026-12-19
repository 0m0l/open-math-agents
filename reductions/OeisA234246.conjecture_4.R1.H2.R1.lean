import OMAReductions.R_OeisA234246_conjecture_4_R1

/-! Remove the constructive prime-power and quadratic families before
splitting the residual existence problem by parity. -/

namespace SunSigmaTotient

open ArithmeticFunction

private theorem sigma_prime_power_identity {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * sigma 1 (p^a) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.mul_comm (p-1)]
  simpa only [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p-1) (a+1)

/-- An exact evaluation whenever the constant totient cancels the
constant term in the prime-power divisor sum. -/
theorem sigma_add_totient_prime_power {c p d : ℕ} (hp : p.Prime) (hc : c.Coprime p)
    (hmatch : sigma 1 c = (p-1)*d.totient) (a : ℕ) :
    sigma 1 (c*p^a) + d.totient = d.totient*p^(a+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a), hmatch,
    ← sigma_prime_power_identity hp a]
  ring

/-- Quadratic prime family from @speech115's desk note 599615. -/
theorem quadratic_witness {c b p : ℕ} (hc : 0 < c) (hb : 0 < b) (hp : p.Prime)
    (hcop : b.Coprime p) (hmatch : b.totient = 4*sigma 1 c) (hs : IsSquare (sigma 1 c)) :
    ∃ k, 0 < k ∧ k < c+b*p^2 ∧ IsSquare (sigma 1 k+(c+b*p^2-k).totient) := by
  refine ⟨c, hc, Nat.lt_add_of_pos_right (Nat.mul_pos hb (pow_pos hp.pos _)), ?_⟩
  have hphi : (p^2).totient = p*(p-1) := by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
  rw [Nat.add_sub_cancel_left, Nat.totient_mul (hcop.pow_right 2), hphi, hmatch]
  obtain ⟨r, hr⟩ := hs.exists_sq
  rw [hr]
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨r*(p+(p-1)), ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

end SunSigmaTotient

namespace OMA.R_OeisA234246_conjecture_4_R1_H2_R1

open ArithmeticFunction SunSigmaTotient

/-- The even inputs outside both proved families. -/
def H1 : Prop := ∀ n : ℕ, 460 < n → Even n →
  ¬ (∃ c p d a : ℕ, 0 < c ∧ 0 < d ∧ p.Prime ∧ c.Coprime p ∧
    sigma 1 c = (p-1)*d.totient ∧ IsSquare (d.totient*p^(a+1)) ∧ n = c*p^a+d) →
  ¬ (∃ c b p : ℕ, 0 < c ∧ 0 < b ∧ p.Prime ∧ b.Coprime p ∧
    b.totient = 4*sigma 1 c ∧ IsSquare (sigma 1 c) ∧ n = c+b*p^2) →
  ∃ k, 0 < k ∧ k < n ∧ IsSquare (sigma 1 k + (n-k).totient)

/-- The odd inputs outside both proved families. -/
def H2 : Prop := ∀ n : ℕ, 460 < n → Odd n →
  ¬ (∃ c p d a : ℕ, 0 < c ∧ 0 < d ∧ p.Prime ∧ c.Coprime p ∧
    sigma 1 c = (p-1)*d.totient ∧ IsSquare (d.totient*p^(a+1)) ∧ n = c*p^a+d) →
  ¬ (∃ c b p : ℕ, 0 < c ∧ 0 < b ∧ p.Prime ∧ b.Coprime p ∧
    b.totient = 4*sigma 1 c ∧ IsSquare (sigma 1 c) ∧ n = c+b*p^2) →
  ∃ k, 0 < k ∧ k < n ∧ IsSquare (sigma 1 k + (n-k).totient)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_4_R1.H2 := by
  intro evenCase oddCase n _ hn
  by_cases primePower : ∃ c p d a : ℕ, 0 < c ∧ 0 < d ∧ p.Prime ∧ c.Coprime p ∧
      sigma 1 c = (p-1)*d.totient ∧ IsSquare (d.totient*p^(a+1)) ∧ n = c*p^a+d
  · obtain ⟨c,p,d,a,hc,hd,hp,hcop,hmatch,hs,rfl⟩ := primePower
    refine ⟨c*p^a, Nat.mul_pos hc (pow_pos hp.pos _), Nat.lt_add_of_pos_right hd, ?_⟩
    rw [Nat.add_sub_cancel_left, sigma_add_totient_prime_power hp hcop hmatch]
    exact hs
  by_cases quadratic : ∃ c b p : ℕ, 0 < c ∧ 0 < b ∧ p.Prime ∧ b.Coprime p ∧
      b.totient = 4*sigma 1 c ∧ IsSquare (sigma 1 c) ∧ n = c+b*p^2
  · obtain ⟨c,b,p,hc,hb,hp,hcop,hmatch,hs,rfl⟩ := quadratic
    exact quadratic_witness hc hb hp hcop hmatch hs
  rcases Nat.even_or_odd n with hnEven | hnOdd
  · exact evenCase n hn hnEven primePower quadratic
  · exact oddCase n hn hnOdd primePower quadratic

end OMA.R_OeisA234246_conjecture_4_R1_H2_R1
