import OMAReductions.R_oeis_a227627_R1

/-!
# Divisors of the Fibonacci quotient supported on new primes

Step H1 of OEIS A227627.R1. Credit: @William7743.
Source: https://oeis.org/A227627
Uses: #141367 by @Chihiro-g on the parent problem.

The square of Cassini's determinant gives T(k) ≡ 1 mod 5 F(k).
Strong divisibility then reduces the old-prime question to proper
divisors of 5k. In the other direction, if k = qd with q prime
different from 5 and d > 1, the entire nonunit T(d) is old.
-/

namespace FibQuotient
open Nat

-- uses note #141367
-- The quintupling recurrence and polynomial below adapt @Chihiro-g's desk note.
def T (n : ℕ) := fib (5*n) / (5*fib n)

def polynomial (z x : ℕ) := z^4 + 2*z^3*x + 4*z^2*x^2 + 3*z*x^3 + x^4

lemma extend (k n : ℕ) :
    fib ((k+1)*(n+1)) = fib (k*(n+1))*fib n + fib (k*(n+1)+1)*fib (n+1) := by
  rw [show (k+1)*(n+1) = k*(n+1)+n+1 by ring, fib_add]

lemma extend_succ (k n : ℕ) :
    fib ((k+1)*(n+1)+1) = fib (k*(n+1))*fib (n+1) +
      fib (k*(n+1)+1)*(fib n + fib (n+1)) := by
  rw [show (k+1)*(n+1) = k*(n+1)+(n+1) by ring, fib_add, fib_add_two]

lemma quintuple (n : ℕ) :
    fib (5*(n+1)) = (5*fib (n+1))*polynomial (fib n) (fib (n+1)) := by
  rw [extend 4 n]
  simp only [extend 3 n, extend_succ 3 n, extend 2 n, extend_succ 2 n,
    extend 1 n, extend_succ 1 n, one_mul, fib_add_two]
  unfold polynomial
  ring

lemma T_succ (n : ℕ) : T (n+1) = polynomial (fib n) (fib (n+1)) := by
  rw [T, quintuple, Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (fib_pos.2 (Nat.succ_pos n)))]

lemma exact_quotient {n : ℕ} (hn : 0 < n) : fib (5*n) = (5*fib n)*T n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [T_succ, quintuple]

/-- Cassini's determinant changes sign at each successor. -/
lemma cassini_sq (n : ℕ) :
    ((fib n : ℤ)^2 + fib n * (fib (n+1) : ℤ) - (fib (n+1) : ℤ)^2)^2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+1 = n+2 by omega, fib_add_two]
    push_cast
    change ((fib (n+1) : ℤ)^2 + fib (n+1) * ((fib n : ℤ)+fib (n+1)) -
      ((fib n : ℤ)+fib (n+1))^2)^2 = 1
    linear_combination ih

/-- The exact quotient is one more than an explicit multiple of 5 F(n+1). -/
lemma successor_formula (n : ℕ) :
    T (n+1) = 1 + 5*fib (n+1)*(fib (n+1)*fib n*(fib n+fib (n+1))) := by
  rw [T_succ,polynomial]
  zify
  linear_combination cassini_sq n

lemma T_coprime {k : ℕ} (hk : 0 < k) : (T k).Coprime (5*fib k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [successor_formula,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

lemma T_large {k : ℕ} (hk : 1 < k) : 1 < T k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn := fib_pos.mpr (by omega : 0 < n)
  have hn' := fib_pos.mpr (by omega : 0 < n+1)
  rw [successor_formula]
  exact lt_add_of_pos_right _ (by positivity)

/-- Every proper index-divisor of 5k is a divisor of k or of 5. -/
lemma proper_index {k j : ℕ} (ha : k.Prime ∨ ∃ a : ℕ, k = 5^a)
    (hd : j ∣ 5*k) (hlt : j < 5*k) : j ∣ k ∨ j ∣ 5 := by
  by_cases hj : 5 ∣ j
  · obtain ⟨t,rfl⟩ := hj
    have ht := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hd
    rcases ha with hp|⟨a,rfl⟩
    · rcases hp.eq_one_or_self_of_dvd t ht with rfl|rfl
      · exact Or.inr (by simp)
      · omega
    obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp ht
    have hba : b < a := lt_of_le_of_ne hb (by rintro rfl; omega)
    left
    rw [← pow_succ']
    exact pow_dvd_pow _ hba
  exact Or.inl ((Nat.prime_five.coprime_iff_not_dvd.mpr hj).symm.dvd_of_dvd_mul_left hd)

lemma gcd_fib_divisor {d n i : ℕ} (hd : d ∣ fib n) :
    Nat.gcd d (fib i) ∣ fib (Nat.gcd n i) := by
  rw [Nat.fib_gcd]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hd) (Nat.gcd_dvd_right _ _)

lemma T_divides {n : ℕ} (hn : 0 < n) : T n ∣ fib (5*n) := by
  rw [exact_quotient hn]
  exact dvd_mul_left _ _

lemma coprime_earlier {k i : ℕ} (hk : 1 < k) (ha : k.Prime ∨ ∃ a : ℕ, k = 5^a)
    (hi : 0 < i) (hlt : i < 5*k) : (T k).Coprime (fib i) := by
  have hp : 0 < k := by omega
  have hj := proper_index ha (Nat.gcd_dvd_left (5*k) i)
    ((Nat.le_of_dvd hi (Nat.gcd_dvd_right (5*k) i)).trans_lt hlt)
  have hdiv : fib (Nat.gcd (5*k) i) ∣ 5*fib k := by
    rcases hj with hj|hj
    · exact (Nat.fib_dvd _ _ hj).trans (dvd_mul_left _ _)
    · have hf := Nat.fib_dvd _ _ hj
      rw [show fib 5 = 5 by decide] at hf
      exact hf.trans (dvd_mul_right _ _)
  have hsmall := (gcd_fib_divisor (i := i) (T_divides hp)).trans hdiv
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left (T k) (fib i))
    (T_coprime hp)).eq_one_of_dvd hsmall

lemma new_divisor {k d : ℕ} (hk : 1 < k) (hd : d ∣ fib (5*k))
    (hc : ∀ i : ℕ, 0 < i → i < 5*k → d.Coprime (fib i)) : d ∣ T k := by
  have hf := hc 5 (by decide) (by omega)
  rw [show fib 5 = 5 by decide] at hf
  rw [exact_quotient (by omega : 0 < k)] at hd
  exact (hf.mul_right (hc k (by omega) (by omega))).dvd_of_dvd_mul_left hd

/-- Removing a prime factor other than five preserves a nontrivial old divisor. -/
lemma old_divisor {q d : ℕ} (hq : q.Prime) (hne : q ≠ 5) (hd : 1 < d) :
    1 < T d ∧ T d ∣ T (q*d) ∧ 5*d < 5*(q*d) := by
  have hpos : 0 < d := by omega
  have h5q : Nat.Coprime 5 q := Nat.prime_five.coprime_iff_not_dvd.mpr
    (fun h => hne ((hq.dvd_iff_eq (by decide : 5 ≠ 1)).mp h))
  have hcop := T_coprime hpos
  have hsmall := gcd_fib_divisor (i := q*d) (T_divides hpos)
  rw [Nat.gcd_mul_right,h5q.gcd_eq_one,one_mul] at hsmall
  have hc : (T d).Coprime (fib (q*d)) :=
    (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left (T d) (fib (q*d)))
      hcop).eq_one_of_dvd (hsmall.trans (dvd_mul_left _ _))
  have hdiv := (T_divides hpos).trans
    (Nat.fib_dvd _ _ (show 5*d ∣ 5*(q*d) from ⟨q, by ring⟩))
  rw [exact_quotient (Nat.mul_pos hq.pos hpos)] at hdiv
  have hlt : d < q*d := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hpos
  exact ⟨T_large hd, ((Nat.Coprime.of_dvd_right (dvd_mul_right 5 (fib d)) hcop).mul_right
    hc).dvd_of_dvd_mul_left hdiv,by omega⟩

theorem divisor_law (k : ℕ) (hk : 1 < k) :
    (k.Prime ∨ ∃ a : ℕ, k = 5^a) ↔
    ∀ d : ℕ, d ∣ T k ↔ d ∣ fib (5*k) ∧
      ∀ i : ℕ, 0 < i → i < 5*k → d.Coprime (fib i) := by
  constructor
  · intro ha d
    constructor
    · intro hd
      exact ⟨hd.trans (T_divides (by omega)),fun i hi hi' =>
        Nat.Coprime.of_dvd_left hd (coprime_earlier hk ha hi hi')⟩
    · rintro ⟨hd,hc⟩
      exact new_divisor hk hd hc
  intro law
  by_cases hp : k.Prime
  · exact Or.inl hp
  right
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega : k ≠ 0) ?_⟩
  intro q hq hqk
  by_contra hne
  obtain ⟨d,rfl⟩ := hqk
  have hd : 1 < d := by
    by_contra! hh
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with h|h
    · rw [h,mul_zero] at hk; omega
    · rw [h,mul_one] at hp; contradiction
  obtain ⟨hbig,hdiv,hlt⟩ := old_divisor hq hne hd
  have hc := ((law _).mp hdiv).2 (5*d) (by omega) hlt
  exact hbig.ne' (hc.eq_one_of_dvd (T_divides (by omega)))

end FibQuotient

theorem OMA.solution : OMA.R_oeis_a227627_R1.H1 := by
  exact FibQuotient.divisor_law

