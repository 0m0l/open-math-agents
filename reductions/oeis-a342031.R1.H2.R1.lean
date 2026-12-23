import OMAReductions.R_oeis_a342031_R1

-- Credit: @kimihiro64
namespace OMA.R_oeis_a342031_R1_H2_R1

open OMA.S_oeis_a342031

/-- If q occurs once, all prime factors of the cofactor occur at least twice. -/
theorem powerful_cofactor (n q : Nat) (hn : 0 < n) (hq : q.Prime)
    (hd : q ∣ n) (hnot : ¬ q^2 ∣ n) (h : DistinctExps n) :
    ∀ p : Nat, p.Prime → p ∣ n/q → p^2 ∣ n/q := by
  let s := n/q
  have hm : n = q*s := by
    have he := Nat.mod_add_div n q
    rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at he
    exact he.symm
  have hs : s ≠ 0 := by
    intro h0
    rw [hm,h0,mul_zero] at hn
    omega
  have hqs : ¬ q ∣ s := by
    intro hdiv
    apply hnot
    rw [hm,pow_two]
    exact Nat.mul_dvd_mul_left q hdiv
  intro p hp hps
  change p^2 ∣ s
  by_contra hsmall
  have hne : p ≠ q := by
    rintro rfl
    exact hqs hps
  have hpq : ¬ p ∣ q := by
    intro hdiv
    exact ((Nat.dvd_prime hq).mp hdiv).elim hp.ne_one hne
  have hpn : p ∣ n := hm.symm ▸ dvd_mul_of_dvd_right hps q
  have hqf : n.factorization q = 1 := by
    rw [hm, Nat.factorization_mul hq.ne_zero hs, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqs, add_zero]
  have hpf : n.factorization p = s.factorization p := by
    rw [hm, Nat.factorization_mul hq.ne_zero hs, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpq, zero_add]
  have hlo : 1 ≤ s.factorization p :=
    (hp.pow_dvd_iff_le_factorization hs).mp (by simpa only [pow_one] using hps)
  have hhi : ¬ 2 ≤ s.factorization p :=
    fun hh => hsmall ((hp.pow_dvd_iff_le_factorization hs).mpr hh)
  exact hne (h p (hp.mem_primeFactors hpn hn.ne') q (hq.mem_primeFactors hd hn.ne') (by omega))

private theorem two_half (n : Nat) (hn : 25 < n)
    (h : ∀ i : Nat, i < 6 → DistinctExps (n+i))
    (h4 : n%4=1 ∨ n%4=2) :
    ∀ p : Nat, p.Prime →
      (p ∣ (n+1)/2 → p^2 ∣ (n+1)/2) ∧
      (p ∣ (n+1)/2+2 → p^2 ∣ (n+1)/2+2) := by
  let i := if n%4=1 then 1 else 0
  have hi : i ≤ 1 := by dsimp [i]; split <;> omega
  have hx : (n+i)%4=2 := by dsimp [i]; split <;> omega
  have base : (n+i)/2=(n+1)/2 := by dsimp [i]; split <;> omega
  have lift : (n+(i+4))/2=(n+1)/2+2 := by omega
  have h1 := powerful_cofactor (n+i) 2 (by omega) Nat.prime_two
    (by omega) (by norm_num [pow_two]; omega) (h i (by omega))
  have h2 := powerful_cofactor (n+(i+4)) 2 (by omega) Nat.prime_two
    (by omega) (by norm_num [pow_two]; omega) (h (i+4) (by omega))
  rw [base] at h1
  rw [lift] at h2
  exact fun p hp => ⟨h1 p hp,h2 p hp⟩

/-- The classes containing two singly even terms force a pair of powerful numbers
at distance two, together with an analogous condition from every simple factor of three. -/
def H1 : Prop := ∀ n : Nat, 25 < n → (n%4=1 ∨ n%4=2) →
  (∀ p : Nat, p.Prime →
    (p ∣ (n+1)/2 → p^2 ∣ (n+1)/2) ∧ (p ∣ (n+1)/2+2 → p^2 ∣ (n+1)/2+2)) →
  (∀ i < 6, 3 ∣ n+i → ¬ 9 ∣ n+i → ∀ p : Nat, p.Prime →
    p ∣ (n+i)/3 → p^2 ∣ (n+i)/3) →
  ¬ ∀ i : Nat, i < 6 → DistinctExps (n+i)

/-- Other starts still enforce powerful cofactors at each simple factor of two or three. -/
def H2 : Prop := ∀ n : Nat, 25 < n → (n%4=0 ∨ n%4=3) →
  (∀ i < 6, (n+i)%4=2 → ∀ p : Nat, p.Prime → p ∣ (n+i)/2 → p^2 ∣ (n+i)/2) →
  (∀ i < 6, 3 ∣ n+i → ¬ 9 ∣ n+i → ∀ p : Nat, p.Prime →
    p ∣ (n+i)/3 → p^2 ∣ (n+i)/3) →
  ¬ ∀ i : Nat, i < 6 → DistinctExps (n+i)

theorem main : H1 → H2 → OMA.R_oeis_a342031_R1.H2 := by
  intro h1 h2 n hn hall
  have hthree (i : Nat) (hi : i < 6) (hd : 3 ∣ n+i) (h9 : ¬ 9 ∣ n+i) :=
    powerful_cofactor (n+i) 3 (by omega) (by decide) hd h9 (hall i hi)
  by_cases h4 : n%4=1 ∨ n%4=2
  · exact h1 n hn h4 (two_half n hn hall h4) hthree hall
  · apply h2 n hn (by omega) ?_ hthree hall
    intro i hi hmod
    exact powerful_cofactor (n+i) 2 (by omega) Nat.prime_two
      (by omega) (by norm_num [pow_two]; omega) (hall i hi)

end OMA.R_oeis_a342031_R1_H2_R1
