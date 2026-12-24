import OMAStatements.S_oeis_a104772

/-!
# A104772 via almost-prime values of a difference of squares

Source: https://oeis.org/A104772 and https://oeis.org/A104774.
The decoder criterion was also observed in team notes 145044, 1656836 and 2349757.
The remaining search is over displacements from a composite center k.
Both factors k-d and k+d exceed one, so a bound of two on their total
prime multiplicity forces both to be prime.
-/

namespace OMA.R_oeis_a104772_R2

open OMA.S_oeis_a104772 ArithmeticFunction

private lemma factor_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).minFac + (p*q) / (p*q).minFac = p + q := by
  have hr := Nat.minFac_prime (show p*q ≠ 1 by nlinarith [hp.two_le, hq.two_le])
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · rw [((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one, Nat.mul_div_cancel_left _ hp.pos]
  · rw [((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one, Nat.mul_div_cancel _ hq.pos,
      Nat.add_comm q p]

private lemma decode_product {p q fuel : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : (p+q) % 2 = 0) (hf : 0 < fuel) :
    a104774Aux fuel (p*q) = p+q := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rcases hp.eq_two_or_odd with h | h
  · have h' : q = 2 := by have := hq.eq_two_or_odd; omega
    subst p q
    rw [a104774Aux]
    norm_num
  have h' : q % 2 = 1 := by omega
  have hodd : p*q % 2 = 1 := by rw [Nat.mul_mod, h, h']
  have hgt : ¬ p*q ≤ 4 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    nlinarith
  have hcount : (p*q).factorization.sum (fun _ e => e) = 2 := by
    rw [← cardFactors_eq_sum_factorization, cardFactors_mul hp.ne_zero hq.ne_zero,
      cardFactors_apply_prime hp, cardFactors_apply_prime hq]
  rw [a104774Aux, if_neg hgt, if_neg (by omega), oddSemiprimeSum,
    if_pos ⟨hodd, hcount⟩, factor_sum hp hq]

private lemma selected {k : ℕ} (g : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*k) :
    (a020481 k).Prime ∧ (a020482 k).Prime ∧ a020481 k + a020482 k = 2*k := by
  obtain ⟨p,q,hp,hq,hs⟩ := g
  have h : (a020482 k).Prime ∧ (2*k - a020482 k).Prime := by
    unfold a020482
    exact Nat.findGreatest_spec (P := fun r => r.Prime ∧ (2*k-r).Prime)
      (show p ≤ 2*k by omega) ⟨hp, by rwa [show 2*k-p = q by omega]⟩
  have hb : a020482 k ≤ 2*k := Nat.findGreatest_le _
  exact ⟨h.2, h.1, Nat.sub_add_cancel hb⟩

private lemma decode_double {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : (p+q) % 2 = 0) : a104774 (2*(p*q)) = p+q-1 := by
  have hx : 4 ≤ p*q := Nat.mul_le_mul hp.two_le hq.two_le
  have hs := hp.two_le
  unfold a104774
  rw [show 2*(p*q) = (2*(p*q)-1)+1 by omega, a104774Aux, if_neg (by omega),
    if_pos (by omega), show ((2*(p*q)-1)+1)/2 = p*q by omega,
    decode_product hp hq he (by omega), evenDecodeStep, if_neg (by omega)]

theorem decode_of_pair (n : ℕ) (hn : 2 < n)
    (g : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*((n+1)/2)) :
    a104774 (a104772 n) = n := by
  obtain ⟨hp,hq,hs⟩ := selected g
  rw [a104772, if_neg (by omega)]
  split
  · rw [decode_double hp hq (by omega)]
    omega
  · dsimp only
    rw [show n / 2 = (n+1)/2 by omega, a104774,
      decode_product hp hq (by omega) (Nat.mul_pos hp.pos hq.pos)]
    omega

/-- Composite centers divisible by three. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ k.Prime → 3 ∣ k →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

/-- Other composite centers, after checking the pair starting with three. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ k.Prime → ¬ 3 ∣ k → ¬ (2*k - 3).Prime →
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2

theorem displacement_iff (k d : ℕ) (hd : d + 2 ≤ k) :
    cardFactors (k^2 - d^2) ≤ 2 ↔ (k-d).Prime ∧ (k+d).Prime := by
  have h₁ : 1 < k-d := by omega
  have h₂ : 1 < k+d := by omega
  have e : k^2 - d^2 = (k-d)*(k+d) := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d k, sq, sq]
    omega
  rw [e, cardFactors_mul (by omega) (by omega),
    ← cardFactors_eq_one_iff_prime, ← cardFactors_eq_one_iff_prime]
  have := cardFactors_pos_iff_one_lt.mpr h₁
  have := cardFactors_pos_iff_one_lt.mpr h₂
  omega

private lemma pairs (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*k := by
  by_cases prime : k.Prime
  · exact ⟨k, k, prime, prime, by omega⟩
  have hk4 : 4 ≤ k := by
    have := Nat.prime_two
    have := Nat.prime_three
    by_contra! h
    interval_cases k <;> contradiction
  by_cases three : (2*k-3).Prime
  · exact ⟨3, 2*k-3, Nat.prime_three, three, by omega⟩
  obtain ⟨d,hd,hc⟩ : ∃ d : ℕ, d+2 ≤ k ∧ cardFactors (k^2 - d^2) ≤ 2 := by
    by_cases h : 3 ∣ k
    · obtain ⟨d, -, hd, -, hc⟩ := h₁ k hk4 prime h
      exact ⟨d, hd, hc⟩
    · obtain ⟨t, -, ht, hc⟩ := h₂ k hk4 prime h three
      exact ⟨3*t, ht, by rwa [mul_pow]⟩
  obtain ⟨hp,hq⟩ := (displacement_iff k d hd).mp hc
  exact ⟨k-d, k+d, hp, hq, by omega⟩

/-- An even input that decodes correctly must have yielded a nonzero search result. -/
private lemma pair_of_decode {k : ℕ} (hk : 2 ≤ k)
    (h : a104774 (a104772 (2*k)) = 2*k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*k := by
  have hn : a020482 k ≠ 0 := by
    intro hz
    have he : a104772 (2*k) = 0 := by
      simp [a104772, show ¬ 2*k ≤ 2 by omega, hz]
    rw [he, show a104774 0 = 0 by rfl] at h
    omega
  have hp : (a020482 k).Prime ∧ (2*k - a020482 k).Prime :=
    Nat.findGreatest_of_ne_zero (P := fun r => r.Prime ∧ (2*k-r).Prime)
      (n := 2*k) rfl hn
  have hb : a020482 k ≤ 2*k := Nat.findGreatest_le _
  exact ⟨_, _, hp.1, hp.2, by omega⟩

/-- Neither displacement restriction loses any successful encoding. -/
theorem necessary (h : ∀ n : ℕ, 1 ≤ n → a104774 (a104772 n) = n) : H1 ∧ H2 := by
  have witness (k : ℕ) (hk : 4 ≤ k) (hk' : ¬ k.Prime) (h3 : ¬ (2*k-3).Prime) :
      ∃ d : ℕ, 0 < d ∧ d+2 ≤ k ∧ (3 ∣ d ↔ ¬ 3 ∣ k) ∧ cardFactors (k^2-d^2) ≤ 2 := by
    obtain ⟨p,q,hp,hq,hs⟩ := pair_of_decode (k := k) (by omega) (h (2*k) (by omega))
    have ordered : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 2*k ∧ a ≤ b := by
      rcases le_total p q with le | le
      · exact ⟨p,q,hp,hq,hs,le⟩
      · exact ⟨q,p,hq,hp,by omega,le⟩
    obtain ⟨a,b,ha,hb,hs',hab⟩ := ordered
    have hne : a ≠ k := by rintro rfl; contradiction
    have ha3 : ¬ 3 ∣ a := by
      intro hd
      rcases (Nat.dvd_prime ha).mp hd with hf | hf
      · omega
      · exact h3 (by rwa [show 2*k-3 = b by omega])
    have hb3 : ¬ 3 ∣ b := by
      intro hd
      rcases (Nat.dvd_prime hb).mp hd with hf | hf <;> omega
    have := ha.two_le
    have residues : 3 ∣ k-a ↔ ¬ 3 ∣ k := by
      have ra : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have rk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases ra with ra | ra <;> rcases rk with rk | rk | rk <;> omega
    refine ⟨k-a, by omega, by omega, residues, (displacement_iff _ _ (by omega)).mpr ?_⟩
    rw [show k-(k-a) = a by omega, show k+(k-a) = b by omega]
    exact ⟨ha,hb⟩
  constructor
  · intro k hk hk' hdiv
    have h3 : ¬ (2*k-3).Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp (show 3 ∣ 2*k-3 by omega) with h | h <;> omega
    obtain ⟨d,hd,hl,hr,hc⟩ := witness k hk hk' h3
    exact ⟨d,hd,hl,by omega,hc⟩
  · intro k hk hk' hdiv h3
    obtain ⟨d,hd,hl,hr,hc⟩ := witness k hk hk' h3
    obtain ⟨t,rfl⟩ := hr.mpr hdiv
    rw [mul_pow] at hc
    exact ⟨t,by omega,hl,hc⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104772.main := by
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 2
  · interval_cases n <;> decide
  exact decode_of_pair n (by omega) (pairs h₁ h₂ _ (by omega))

end OMA.R_oeis_a104772_R2
