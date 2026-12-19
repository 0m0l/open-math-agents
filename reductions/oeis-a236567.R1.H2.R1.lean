import OMAReductions.R_oeis_a236567_R1

/-!
Explicit odd-prime and dyadic shifts give square witnesses for the first
condition. The other two conditions have explicit prime-pair subcases.
The remaining hypotheses exclude these families.

Source: OEIS A236567.
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a236567_R1_H2_R1

theorem prime_shift {n p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p < n)
    (hs : n = s^2 + (p+1)/2) :
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (k + Nat.totient (n-k)/2) := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨n-p, by omega, by omega, s, ?_⟩
  rw [show n-(n-p)=p by omega, Nat.totient_prime hp]
  simpa only [pow_two] using
    (show n-p+(p-1)/2=s^2 by omega)

theorem dyadic_shift {n j s : ℕ} (hj : 2^j < s^2)
    (hs : n = s^2 + 3*2^j) :
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (k + Nat.totient (n-k)/2) := by
  let m : ℕ := 2^(j+2)
  have hm : m = 4*2^j := by
    dsimp [m]
    rw [pow_add]
    ring
  have hbase : 0 < (2:ℕ)^j := by positivity
  have hm3 : 3 ≤ m := by omega
  have hmn : m < n := by omega
  have hφ : Nat.totient m / 2 = 2^j := by
    dsimp [m]
    rw [show j+2=(j+1)+1 by omega, Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num [pow_succ]
  refine ⟨n-m, by omega, by omega, s, ?_⟩
  rw [show n-(n-m)=m by omega,hφ]
  simpa only [pow_two] using
    (show n-m+2^j=s^2 by omega)

theorem prime_pair_half {n p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p < n)
    (hk : (n-p).Prime) (hs : n = s^2 + (p+3)/2) :
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (Nat.totient k + Nat.totient (n-k)/2) := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨n-p, by omega, by omega, s, ?_⟩
  rw [show n-(n-p)=p by omega, Nat.totient_prime hp, Nat.totient_prime hk]
  simpa only [pow_two] using
    (show n-p-1+(p-1)/2=s^2 by omega)

theorem prime_pair_full {n p s : ℕ} (hp : p.Prime) (hpn : p < n)
    (hk : (n-p).Prime) (hs : n = s^2 + 2) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k)) := by
  have hp2 := hp.two_le
  refine ⟨n-p, by omega, by omega, s, ?_⟩
  rw [show n-(n-p)=p by omega, Nat.totient_prime hp, Nat.totient_prime hk]
  simpa only [pow_two] using
    (show n-p-1+(p-1)=s^2 by omega)

/-- The first square condition outside its two explicit witness families. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s^2 + (p+1)/2) →
    (¬ ∃ j s : ℕ, 2^j < s^2 ∧ n = s^2 + 3*2^j) →
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (k + Nat.totient (n-k)/2)

/-- The second square condition outside the explicit prime-pair family. -/
def H2 : Prop :=
  ∀ n : ℕ, 31 < n → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + (p+3)/2) →
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (Nat.totient k + Nat.totient (n-k)/2)

/-- The symmetric square condition outside the explicit prime-pair family. -/
def H3 : Prop :=
  ∀ n : ℕ, 70 < n → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236567_R1.H2 := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hsmall
    by_cases hp : ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s^2 + (p+1)/2
    · obtain ⟨p,s,hpp,hp3,hpn,hs⟩ := hp
      exact prime_shift hpp hp3 hpn hs
    by_cases hd : ∃ j s : ℕ, 2^j < s^2 ∧ n = s^2 + 3*2^j
    · obtain ⟨j,s,hjs,hs⟩ := hd
      exact dyadic_shift hjs hs
    exact h1 n hn hsmall hp hd
  · intro n hn hsmall
    by_cases hp : ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + (p+3)/2
    · obtain ⟨p,s,hpp,hp3,hpn,hk,hs⟩ := hp
      exact prime_pair_half hpp hp3 hpn hk hs
    exact h2 n hn hsmall hp
  · intro n hn hne hsmall
    by_cases hp : ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2
    · obtain ⟨p,s,hpp,hpn,hk,hs⟩ := hp
      exact prime_pair_full hpp hpn hk hs
    exact h3 n hn hne hsmall hp

end OMA.R_oeis_a236567_R1_H2_R1

