import OMAStatements.S_oeis_a160595

-- Reduction oeis-a160595.R2 of A160595: Numerator of resilience R(n) = phi(n)/(n-1), with a(1) = 1 by convention.
-- Credit: @Qwert-ly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a160595_R2

/- For every factorization n = p*m with p prime, the cofactor m must itself
be composite. Thus 4 divides φ(m). Cancelling p-1 in the totient condition
then gives m = 1 + (p-1)*d with d odd. Squarefreeness rules out d = 1.
In particular n ≥ p*(3*p-2), and the congruence tests require no totients. -/

/-- Exclude numerator one on the restricted set of candidates. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → Odd n → Squarefree n → ¬ n.Prime →
    (∀ p m : ℕ, p.Prime → n = p * m →
      ∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ m = 1 + (p - 1) * d) →
    ¬ n.totient ∣ n - 1

/-- Exclude numerator two on the same restricted set. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → Odd n → Squarefree n → ¬ n.Prime →
    (∀ p m : ℕ, p.Prime → n = p * m →
      ∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ m = 1 + (p - 1) * d) →
    ¬ n.totient ∣ n - 1 → ¬ n.totient ∣ 2 * (n - 1)

-- Source for num_eq, sq_case and even_case, and the final numerator argument:
-- https://github.com/lefttosolve2/open-math-agents/blob/a8723665fb356d029dd6d697d77f11204caf5a46/reductions/oeis-a160595.R1.lean
theorem num_eq (x y : ℕ) (hy : 0 < y) :
    ((x : ℚ) / (y : ℚ)).num = ((x / Nat.gcd x y : ℕ) : ℤ) := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hyq : 0 < y / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hq : (x : ℚ) / (y : ℚ) =
      (((x / Nat.gcd x y : ℕ) : ℤ) : ℚ) / (((y / Nat.gcd x y : ℕ) : ℤ) : ℚ) := by
    have hg' : ((Nat.gcd x y : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left x y) hg',
      Nat.cast_div (Nat.gcd_dvd_right x y) hg', div_div_div_cancel_right₀ hg']
  rw [hq]
  refine Rat.num_div_eq_of_coprime (by exact_mod_cast hyq) ?_
  rw [Int.natAbs_natCast, Int.natAbs_natCast]
  exact hcop

/-- A square factor `p^2` of `n` with `phi(n) ∣ 2(n-1)` forces `p = 2`. -/
theorem sq_case (n p : ℕ) (hn : 1 < n) (hp : p.Prime) (hpp : p * p ∣ n)
    (hd : Nat.totient n ∣ 2 * (n - 1)) : p = 2 := by
  have h1 : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd (by rwa [sq])
  rw [Nat.totient_prime_pow hp (by norm_num), show 2 - 1 = 1 from rfl, pow_one] at h1
  have hpd : p ∣ 2 * (n - 1) := (Dvd.intro _ rfl).trans (h1.trans hd)
  have hpn : p ∣ n := (Dvd.intro _ rfl).trans hpp
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
  · exfalso
    have : p ∣ n - (n - 1) := Nat.dvd_sub hpn h
    rw [show n - (n - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem even_case (n : ℕ) (hn : 6 < n) (he : Even n)
    (hd : Nat.totient n ∣ 2 * (n - 1)) : False := by
  have h4 : ¬ 4 ∣ Nat.totient n := by
    intro h
    obtain ⟨k, hk⟩ := h.trans hd
    obtain ⟨j, hj⟩ := he
    omega
  obtain ⟨j, hj⟩ := he
  by_cases h4n : 4 ∣ n
  · by_cases h8 : 8 ∣ n
    · apply h4
      have := Nat.totient_dvd_of_dvd h8
      rwa [show Nat.totient 8 = 4 by decide] at this
    · obtain ⟨m, hm⟩ := h4n
      have hmo : Odd m := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | h
        · exact absurd ⟨t, by omega⟩ h8
        · exact h
      have hm1 : m ≠ 1 := by omega
      have hp := Nat.minFac_prime hm1
      have hpm : m.minFac ∣ m := Nat.minFac_dvd m
      have hpodd : Odd m.minFac := Odd.of_dvd_nat hmo hpm
      have hcop : Nat.Coprime 4 m.minFac := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2
          ((Nat.coprime_primes Nat.prime_two hp).mpr (by rintro h; rw [← h] at hpodd; exact absurd hpodd (by decide)))
      have hdiv : 4 * m.minFac ∣ n := hm ▸ Nat.mul_dvd_mul_left 4 hpm
      have ht := Nat.totient_dvd_of_dvd hdiv
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, show Nat.totient 4 = 2 by decide] at ht
      apply h4
      obtain ⟨s, hs⟩ := hpodd
      refine dvd_trans ⟨s, ?_⟩ ht
      rw [hs]; omega
  · have hm : n = 2 * j := by omega
    have hjo : Odd j := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | h
      · exact absurd ⟨t, by omega⟩ h4n
      · exact h
    have hj1 : j ≠ 1 := by omega
    have hp := Nat.minFac_prime hj1
    have hpm : j.minFac ∣ j := Nat.minFac_dvd j
    generalize j.minFac = p at hp hpm
    have hpodd : Odd p := Odd.of_dvd_nat hjo hpm
    have hp2 : p ≠ 2 := by rintro rfl; exact absurd hpodd (by decide)
    obtain ⟨r, hr⟩ := hpm
    by_cases hr1 : r = 1
    · rw [hr1, mul_one] at hr
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
      rw [hm, hr, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_two, one_mul] at hd
      have hp3 : 3 < p := by omega
      have h2 : p - 1 ∣ 2 := by
        have e : 2 * (2 * p - 1) = 4 * (p - 1) + 2 := by omega
        rw [e] at hd
        exact (Nat.dvd_add_right (Dvd.intro_left 4 rfl)).mp hd
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hro : Odd r := Odd.of_dvd_nat hjo (Dvd.intro_left _ hr.symm)
      have hq := Nat.minFac_prime hr1
      have hqr : r.minFac ∣ r := Nat.minFac_dvd r
      generalize r.minFac = q at hq hqr
      have hqodd : Odd q := Odd.of_dvd_nat hro hqr
      have hdiv : p * q ∣ n := by
        rw [hm, hr]
        exact Dvd.dvd.mul_left (Nat.mul_dvd_mul_left p hqr) 2
      by_cases hpq : q = p
      · subst hpq
        exact hp2 (sq_case n _ (by omega) hp hdiv hd)
      · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hpq)
        have ht := Nat.totient_dvd_of_dvd hdiv
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at ht
        apply h4
        obtain ⟨s, hs⟩ := hpodd
        obtain ⟨u, hu⟩ := hqodd
        refine dvd_trans ⟨s * u, ?_⟩ ht
        rw [hs, hu]
        simp only [Nat.add_sub_cancel]
        ring

/-- Remove a prime factor. Evenness of φ(m) lets us cancel the factor 2. -/
theorem remove_prime {p m : ℕ} (hp : p.Prime) (ho : Odd (p * m))
    (hs : Squarefree (p * m)) (hc : ¬ (p * m).Prime)
    (hd : (p * m).totient ∣ 2 * (p * m - 1)) :
    2 < m ∧ p < m ∧ ∃ d : ℕ, m = 1 + (p - 1) * d ∧ m.totient ∣ 2 * (m + d) := by
  have hpm : ¬ p ∣ m := fun h =>
    Nat.squarefree_iff_prime_squarefree.mp hs p hp (Nat.mul_dvd_mul_left p h)
  have hm : 2 < m := by
    obtain ⟨j, hj⟩ := Odd.of_dvd_nat ho (dvd_mul_left m p)
    have hne : m ≠ 1 := by rintro rfl; simp [hp] at hc
    omega
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpm), Nat.totient_prime hp] at hd
  obtain ⟨k, hk⟩ := hd
  have hh : p - 1 ∣ p * m - 1 := by
    obtain ⟨u, hu⟩ := Nat.totient_even hm
    refine ⟨u * k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [hk, hu]; ring
  have he : p * m - 1 = (p - 1) * m + (m - 1) := by
    have : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
    rw [Nat.sub_mul, one_mul]; omega
  rw [he] at hh
  have hdiv := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
  have hle := Nat.le_of_dvd (by omega : 0 < m - 1) hdiv
  have hne : p ≠ m := by rintro rfl; exact hpm dvd_rfl
  obtain ⟨d, hd⟩ := hdiv
  refine ⟨hm, by omega, d, by omega, k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  rw [he, hd] at hk
  calc
    _ = 2 * ((p - 1) * m + (p - 1) * d) := by ring
    _ = _ := hk.trans (by ring)

theorem four_dvd {m : ℕ} (hm : 2 < m) (ho : Odd m) (hs : Squarefree m)
    (hc : ¬ m.Prime) : 4 ∣ m.totient := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hp' := Nat.minFac_dvd m
  generalize m.minFac = p at hp hp'
  obtain ⟨r, rfl⟩ := hp'
  have hpr : ¬ p ∣ r := fun h =>
    Nat.squarefree_iff_prime_squarefree.mp hs p hp (Nat.mul_dvd_mul_left p h)
  have hp2 : 2 < p := by
    obtain ⟨j, hj⟩ := Odd.of_dvd_nat ho (dvd_mul_right p r)
    have := hp.one_lt
    omega
  have hr : 2 < r := by
    obtain ⟨j, hj⟩ := Odd.of_dvd_nat ho (dvd_mul_left r p)
    have hne : r ≠ 1 := by rintro rfl; simp [hp] at hc
    omega
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpr)]
  exact Nat.mul_dvd_mul (even_iff_two_dvd.mp (Nat.totient_even hp2))
    (even_iff_two_dvd.mp (Nat.totient_even hr))

theorem cofactor {n : ℕ} (ho : Odd n) (hs : Squarefree n) (hc : ¬ n.Prime)
    (hd : n.totient ∣ 2 * (n - 1)) : ∀ p m : ℕ, p.Prime → n = p * m →
    ∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ m = 1 + (p - 1) * d := by
  intro p m hp he
  subst n
  obtain ⟨hm, hlt, d, heq, hdvd⟩ := remove_prime hp ho hs hc hd
  have hmc : ¬ m.Prime := by
    intro hmp
    rw [mul_comm p m] at ho hs hc hd
    exact (not_lt_of_ge hlt.le) (remove_prime hmp ho hs hc hd).2.1
  have hmo := Odd.of_dvd_nat ho (dvd_mul_left m p)
  obtain ⟨u, hu⟩ := (four_dvd hm hmo hs.of_mul_right hmc).trans hdvd
  have hodd : Odd d := by
    obtain ⟨j, hj⟩ := hmo
    rw [Nat.odd_iff]
    omega
  refine ⟨d, hodd, ?_, heq⟩
  have hne : d ≠ 1 := by rintro rfl; rw [mul_one] at heq; omega
  obtain ⟨j, hj⟩ := hodd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160595.main := by
  intro h1 h2 n hn hnp
  have key : ¬ Nat.totient n ∣ 2 * (n - 1) := by
    intro hd
    rcases Nat.even_or_odd n with he | ho
    · exact even_case n hn he hd
    · by_cases hsq : Squarefree n
      · have h := cofactor ho hsq hnp hd
        exact h2 n hn ho hsq hnp h (h1 n hn ho hsq hnp h) hd
      · rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        obtain ⟨p, hp, hpp⟩ := hsq
        have := sq_case n p (by omega) hp hpp hd
        subst this
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Dvd.intro _ rfl).trans hpp))
  unfold OMA.S_oeis_a160595.a
  have hcast : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast, num_eq _ _ (by omega)]
  have hg : 0 < Nat.gcd (Nat.totient n) (n - 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have htp : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  by_contra hle
  push Not at hle
  have hle' : Nat.totient n / Nat.gcd (Nat.totient n) (n - 1) ≤ 2 := by exact_mod_cast hle
  apply key
  have hfac : Nat.totient n = Nat.totient n / Nat.gcd (Nat.totient n) (n - 1) *
      Nat.gcd (Nat.totient n) (n - 1) :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hgd : Nat.gcd (Nat.totient n) (n - 1) ∣ n - 1 := Nat.gcd_dvd_right _ _
  set g := Nat.gcd (Nat.totient n) (n - 1)
  set x := Nat.totient n / g
  rw [hfac]
  interval_cases x
  · omega
  · simpa using Dvd.dvd.mul_left hgd 2
  · exact Nat.mul_dvd_mul_left 2 hgd

end OMA.R_oeis_a160595_R2
