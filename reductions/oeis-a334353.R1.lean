import OMAStatements.S_oeis_a334353

/-!
The four possible exponents in the shifted prime hypothesis have
least common multiple twelve. One of them occurs above arbitrarily
large thresholds. Reusing that exponent on disjoint sets of primes
allows passage from the single exponent twelve to arbitrary powers.
-/

namespace OMA.R_oeis_a334353_R1

def H1 : Prop :=
  ∀ k r : ℕ, 0 < k → 0 < r →
    (∀ B : ℕ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ B < p) ∧ ∃ u : ℕ, r^d * ∏ p ∈ S, (p+1) = u^k) →
    ∀ M : ℕ, 0 < M → ∃ n : ℕ, 0 < n ∧ n.Coprime M ∧
      ∃ t : ℕ, r^12 * (∑ a ∈ n.divisors, a) = t^k

def H2 : Prop :=
  ∀ k r : ℕ, 0 < k → 0 < r → ∀ B : ℕ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ B < p) ∧ ∃ u : ℕ, r^d * ∏ p ∈ S, (p+1) = u^k

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧
    ∃ r : ℕ, ∑ a ∈ (m*b).divisors, a = r^12

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a334353.main := by
  intro combine shifted base k m hk hm
  obtain ⟨b,hb,hbm,r,hr⟩ := base m hm
  have pos := Nat.mul_pos hm hb
  have hr0 : 0 < r := by
    have h : 0 < ∑ a ∈ (m*b).divisors, a :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_divisors.mpr pos.ne', by decide⟩
    by_contra! h0
    rw [hr, show r = 0 by omega] at h
    simp at h
  obtain ⟨n,hn,hc,t,he⟩ := combine k r hk hr0 (shifted k r hk hr0) (m*b) pos
  refine ⟨b*n, Nat.mul_pos hb hn, hbm.mul_left (Nat.Coprime.of_dvd_right (dvd_mul_right m b) hc), t, ?_⟩
  rw [← mul_assoc, hc.symm.sum_divisors_mul, hr, he]

end OMA.R_oeis_a334353_R1
