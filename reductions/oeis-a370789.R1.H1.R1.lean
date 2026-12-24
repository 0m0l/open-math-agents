import OMAReductions.R_oeis_a370789_R1

-- A370789.R1.H1: exclude divisors with exactly two prime-square factors.
-- Pomerance's two-prime-support theorem is stronger; the proof here is direct.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a370789_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

private theorem square_pair_not_ore {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hop : Odd p) (hoq : Odd q) :
    ¬ OMA.S_oeis_a370789.IsOre (p^2 * q^2) := by
  intro hore
  have hcop := ((hp.coprime_iff_not_dvd.mpr
    (fun hd => (ne_of_lt hpq) ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))).pow_left 2).pow_right 2
  rw [OMA.R_oeis_a370789_R1.ore_iff] at hore
  obtain ⟨_, hdiv⟩ := hore
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq] at hdiv
  have sigma_sq (r : ℕ) (hr : r.Prime) : σ 1 (r^2) = r^2 + r + 1 := by
    rw [sigma_one_apply, Nat.sum_divisors_prime_pow hr]
    norm_num [Finset.sum_range_succ]
    ring
  rw [sigma_sq p hp, sigma_sq q hq] at hdiv
  let P := p^2+p+1
  let Q := q^2+q+1
  obtain ⟨k, hk⟩ := hdiv
  change p^2*q^2*9 = P*Q*k at hk
  have hkodd : Odd k := by
    have hh : Odd (p^2*q^2*9) := ((hop.pow).mul (hoq.pow)).mul (by decide)
    rw [hk, Nat.odd_mul] at hh
    exact hh.2
  have hq5 : 5 ≤ q := by
    have a := Nat.odd_iff.mp hop
    have b := Nat.odd_iff.mp hoq
    omega
  have hP : p^2 < P := by dsimp [P]; omega
  have hQ : q^2 < Q := by dsimp [Q]; omega
  have hpos : 0 < p^2*q^2 := by positivity
  have hstrict : p^2*q^2 < P*Q := by
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hP (by positivity))
      (Nat.mul_le_mul_left P hQ.le)
  have hk9 : k < 9 := by
    by_contra h
    have h1 := Nat.mul_le_mul_left (P*Q) (show 9 ≤ k by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right hstrict (show 0 < 9 by decide)
    omega
  have hPbound : 9*P ≤ 13*p^2 := by
    have h1 := Nat.mul_le_mul_right p hp3
    have h2 : 9 ≤ p*p := le_trans (by omega : 9 ≤ 3*p) h1
    dsimp [P]
    nlinarith only [h1,h2]
  have hQbound : 25*Q ≤ 31*q^2 := by
    have h1 := Nat.mul_le_mul_right q hq5
    have h2 : 25 ≤ q*q := le_trans (by omega : 25 ≤ 5*q) h1
    dsimp [Q]
    nlinarith only [h1,h2]
  have hPQbound : 225*(P*Q) ≤ 403*(p^2*q^2) := by
    calc
      _ = (9*P)*(25*Q) := by ring
      _ ≤ (13*p^2)*(31*q^2) := Nat.mul_le_mul hPbound hQbound
      _ = _ := by ring
  have hk5 : 5 < k := by
    by_contra h
    have h1 := Nat.mul_le_mul_left (P*Q) (show k ≤ 5 by omega)
    omega
  have hk7 : k = 7 := by
    have := Nat.odd_iff.mp hkodd
    omega
  rw [hk7] at hk
  by_cases h3 : p = 3
  · subst p
    have h1 := Nat.mul_lt_mul_of_pos_left hQ (show 0 < 91 by decide)
    dsimp [P] at hk
    nlinarith only [hk,h1]
  by_cases h5 : p = 5
  · subst p
    have h31 : 31 ∣ 225*q^2 := by
      refine ⟨7*Q, ?_⟩
      dsimp [P] at hk
      nlinarith only [hk]
    have h31p : Nat.Prime 31 := by decide
    have h31q : 31 ∣ q := by
      have h2 := (h31p.dvd_mul.mp h31).resolve_left (by decide : ¬31 ∣ 225)
      rw [pow_two] at h2
      simpa using h31p.dvd_mul.mp h2
    have heq : q = 31 :=
      ((Nat.dvd_prime hq).mp h31q |>.resolve_left (by decide : (31:ℕ) ≠ 1)).symm
    subst q
    norm_num [P,Q] at hk
  have hp7 : 7 ≤ p := by
    have := Nat.odd_iff.mp hop
    omega
  have hq11 : 11 ≤ q := by
    have hs : q ≠ 9 := fun he => (by decide : ¬ (9:ℕ).Prime) (he ▸ hq)
    have a := Nat.odd_iff.mp hop
    have b := Nat.odd_iff.mp hoq
    omega
  have hP' : 49*P ≤ 57*p^2 := by
    have h1 := Nat.mul_le_mul_right p hp7
    have h2 : 49 ≤ p*p := le_trans (by omega : 49 ≤ 7*p) h1
    dsimp [P]
    nlinarith only [h1,h2]
  have hQ' : 121*Q ≤ 133*q^2 := by
    have h1 := Nat.mul_le_mul_right q hq11
    have h2 : 121 ≤ q*q := le_trans (by omega : 121 ≤ 11*q) h1
    dsimp [Q]
    nlinarith only [h1,h2]
  have hj : 5929*(P*Q) ≤ 7581*(p^2*q^2) := by
    calc
      _ = (49*P)*(121*Q) := by ring
      _ ≤ (57*p^2)*(133*q^2) := Nat.mul_le_mul hP' hQ'
      _ = _ := by ring
  omega

def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n → 3 ∣ d →
    ¬ IsPrimePow d → IsSquare d →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p^2 * q^2) →
    ¬ OMA.S_oeis_a370789.IsOre d

def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n → ¬ 3 ∣ d →
    ¬ IsPrimePow d → IsSquare d →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p^2 * q^2) →
    ¬ OMA.S_oeis_a370789.IsOre d

theorem main : H1 → H2 → OMA.R_oeis_a370789_R1.H1 := by
  intro h₁ h₂ n hn hp d hd hd1 hdn hpp hsq
  by_cases hh : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p^2 * q^2
  · obtain ⟨p,q,hp',hq',hpq,rfl⟩ := hh
    have hdodd := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have hop : Odd p := hdodd.of_dvd_nat
      (dvd_trans (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (dvd_mul_right _ _))
    have hoq : Odd q := hdodd.of_dvd_nat
      (dvd_trans (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) (dvd_mul_left _ _))
    have hp3 : 3 ≤ p := by
      have h := hp'.two_le
      have h' := Nat.odd_iff.mp hop
      omega
    exact square_pair_not_ore hp' hq' hp3 hpq hop hoq
  · by_cases h3 : 3 ∣ d
    · exact h₁ n hn hp d hd hd1 hdn h3 hpp hsq hh
    · exact h₂ n hn hp d hd hd1 hdn h3 hpp hsq hh

end OMA.R_oeis_a370789_R1_H1_R1
