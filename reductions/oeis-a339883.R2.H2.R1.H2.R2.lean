import OMAReductions.R_oeis_a339883_R2_H2_R1

/-! For a prime p congruent to 2 modulo 3, p-1 is congruent to 7p² modulo 9.
Multiplication over the distinct prime factors gives a necessary condition on
the number of prime factors of a squarefree pair with equal totients. -/
namespace OMA.R_oeis_a339883_R2_H2_R1_H2_R2

private lemma local_factor (p : ℕ) (hp : p % 3 = 2) :
    ((p-1 : ℕ) : ZMod 9) = 7*(p : ZMod 9)^2 := by
  obtain ⟨k,rfl⟩ : ∃ k, p = 3*k+2 := ⟨p/3, by omega⟩
  rw [show 3*k+2-1 = 3*k+1 by omega]
  push_cast
  exact (show ∀ x : ZMod 9, 3*x+1 = 7*(3*x+2)^2 by decide +kernel) _

private lemma factor_product (s : Finset ℕ) (hs : ∀ p ∈ s, p % 3 = 2) :
    (∏ p ∈ s, ((p-1 : ℕ) : ZMod 9)) =
      7^s.card*(∏ p ∈ s, (p : ZMod 9))^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
        local_factor p (hs p (Finset.mem_insert_self _ _)),
        ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)), pow_succ]
    ring

private lemma totient_congruence (n : ℕ) (hr : (∏ p ∈ n.primeFactors, p) = n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p%3 = 2) :
    (n.totient : ZMod 9)*n = n*(7^n.primeFactors.card*(n : ZMod 9)^2) := by
  have he := congrArg (fun v : ℕ => (v : ZMod 9)) (Nat.totient_mul_prod_primeFactors n)
  have hr' := congrArg (fun v : ℕ => (v : ZMod 9)) hr
  simp only [Nat.cast_mul, Nat.cast_prod] at he hr'
  rw [factor_product _ (fun p hp => h p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)), hr'] at he
  exact he

private lemma period_three (k : ℕ) : (7 : ZMod 9)^k = 7^(k%3) := by
  calc
    _ = (7 : ZMod 9)^(3*(k/3)+k%3) := by congr 1 <;> omega
    _ = _ := by rw [pow_add, pow_mul, show (7 : ZMod 9)^3 = 1 by decide, one_pow, one_mul]

theorem different_counts {m : ℕ} (hm : ¬ 3 ∣ m)
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ m → p%3 = 2)
    (h₂ : ∀ p : ℕ, p.Prime → p ∣ m+6 → p%3 = 2)
    (r₁ : (∏ p ∈ m.primeFactors, p) = m)
    (r₂ : (∏ p ∈ (m+6).primeFactors, p) = m+6)
    (he : m.totient = (m+6).totient) :
    m.primeFactors.card%3 ≠ (m+6).primeFactors.card%3 := by
  intro hc
  have A := totient_congruence m r₁ h₁
  have B := totient_congruence (m+6) r₂ h₂
  rw [← he] at B
  rw [period_three m.primeFactors.card, hc] at A
  rw [period_three (m+6).primeFactors.card] at B
  push_cast at B
  let x := (m : ZMod 9)
  have unit_x : x^6 = 1 := by
    have hcases : m = 3*(m/3)+1 ∨ m = 3*(m/3)+2 := by omega
    rcases hcases with h | h
    · dsimp [x]; conv_lhs => rw [h]
      push_cast
      exact (show ∀ k : ZMod 9, (3*k+1)^6=1 by decide +kernel) _
    · dsimp [x]; conv_lhs => rw [h]
      push_cast
      exact (show ∀ k : ZMod 9, (3*k+2)^6=1 by decide +kernel) _
  let b := (7 : ZMod 9)^((m+6).primeFactors.card%3)
  have unit_b : b^3=1 := by
    dsimp [b]
    rw [← pow_mul, Nat.mul_comm _ 3, pow_mul, show (7 : ZMod 9)^3=1 by decide, one_pow]
  exact (show ∀ x b t : ZMod 9, x^6=1 → b^3=1 →
    t*x=x*(b*x^2) → t*(x+6)=(x+6)*(b*(x+6)^2) → False by decide +kernel)
    x b _ unit_x unit_b A B


private theorem smaller_of_divides_phi {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p ∣ (q^(a+1)).totient) : p < q := by
  rw [Nat.totient_prime_pow_succ hq] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h) with h | h
    · exact (hp.ne_one h).elim
    · exact (hne h).elim
  · have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) h
    omega

theorem prime_power_gap {p q a b h : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hh : 0 < h) (hs : p^(a+1)+h=q^(b+1))
    (he : (p^(a+1)).totient=(q^(b+1)).totient) : a = 0 ∧ q^b=h+1 := by
  have hpow : 1 < p^(a+1) := Nat.one_lt_pow (by omega) hp.one_lt
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [Nat.zero_add, pow_one] at hs he
    rw [Nat.totient_prime hq] at he
    have := Nat.totient_lt _ hpow
    omega
  have supplies {r k : ℕ} (hr : r.Prime) (hk : k ≠ 0) : r ∣ (r^(k+1)).totient := by
    rw [Nat.totient_prime_pow_succ hr]
    exact dvd_mul_of_dvd_left (dvd_pow_self r hk) _
  have hqp := smaller_of_divides_phi (a := a) hq hp hne.symm (by rw [he]; exact supplies hq hb)
  have ha : a = 0 := by
    by_contra h
    have hpq := smaller_of_divides_phi (a := b) hp hq hne (by rw [← he]; exact supplies hp h)
    omega
  subst a
  simp only [Nat.zero_add, pow_one] at hs he
  rw [Nat.totient_prime hp,Nat.totient_prime_pow_succ hq] at he
  rw [pow_succ] at hs
  have hsum : q^b*(q-1)+q^b=q^b*q := by
    have hq' : q-1+1=q := by have := hq.two_le; omega
    simpa [Nat.mul_add] using congrArg (fun k => q^b*k) hq'
  exact ⟨rfl, by have := hp.two_le; omega⟩


/-- At gap six the only possible larger prime power, for distinct bases, is 49.
Equal bases cannot have equal totients at two different positive powers. -/
theorem no_prime_power_pair {m : ℕ} (hm : 1000 < m) (he : m.totient = (m+6).totient) :
    ¬ ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ m = p^(a+1) ∧ m+6 = q^(b+1) := by
  rintro ⟨p,q,a,b,hp,hq,hm₁,hm₂⟩
  have hs : p^(a+1)+6 = q^(b+1) := by simpa only [← hm₁] using hm₂
  have eqφ : (p^(a+1)).totient = (q^(b+1)).totient := by
    calc
      _ = m.totient := congrArg Nat.totient hm₁.symm
      _ = (m+6).totient := he
      _ = _ := congrArg Nat.totient hm₂
  by_cases hpq : p = q
  · subst q
    simp only [Nat.totient_prime_pow_succ hp] at eqφ
    have hpos : 0 < p-1 := by have := hp.two_le; omega
    have heq : p^a = p^b := Nat.eq_of_mul_eq_mul_right hpos eqφ
    rw [pow_succ p a, pow_succ p b, heq] at hs
    omega
  have hseven := (prime_power_gap hp hq hpq (by decide : 0 < 6) hs eqφ).2
  have hb : b ≠ 0 := by rintro rfl; norm_num at hseven
  have hd : q ∣ 7 := by simpa only [hseven] using dvd_pow_self q hb
  have hq7 : q = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd).resolve_left hq.ne_one
  rw [pow_succ, hseven, hq7] at hm₂
  omega

/-- A repeated factor occurs and the inputs are not both prime powers. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 1000 < m → ¬ 3 ∣ m →
  (∀ p : ℕ, p.Prime → p ∣ m → p%3=2) → (∀ p : ℕ, p.Prime → p ∣ m+6 → p%3=2) →
  ((∏ p ∈ m.primeFactors, p) ≠ m ∨ (∏ p ∈ (m+6).primeFactors, p) ≠ m+6) →
  (¬ ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ m = p^(a+1) ∧ m+6 = q^(b+1)) →
  m.totient ≠ (m+6).totient

/-- Both inputs are squarefree and their distinct prime counts differ modulo three. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 1000 < m → ¬ 3 ∣ m →
  (∀ p : ℕ, p.Prime → p ∣ m → p%3=2) → (∀ p : ℕ, p.Prime → p ∣ m+6 → p%3=2) →
  (∏ p ∈ m.primeFactors, p) = m → (∏ p ∈ (m+6).primeFactors, p) = m+6 →
  m.primeFactors.card%3 ≠ (m+6).primeFactors.card%3 → m.totient ≠ (m+6).totient

theorem main : H1 → H2 → OMA.R_oeis_a339883_R2_H2_R1.H2 := by
  intro repeated distinct m ho hbig hm h₁ h₂ he
  by_cases r₁ : (∏ p ∈ m.primeFactors, p) = m
  · by_cases r₂ : (∏ p ∈ (m+6).primeFactors, p) = m+6
    · exact distinct m ho hbig hm h₁ h₂ r₁ r₂ (different_counts hm h₁ h₂ r₁ r₂ he) he
    · exact repeated m ho hbig hm h₁ h₂ (Or.inr r₂) (no_prime_power_pair hbig he) he
  · exact repeated m ho hbig hm h₁ h₂ (Or.inl r₁) (no_prime_power_pair hbig he) he

end OMA.R_oeis_a339883_R2_H2_R1_H2_R2
