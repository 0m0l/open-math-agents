import OMAReductions.R_oeis_a058887_R1

-- Reduction oeis-a058887.R1.H2.R2 of step oeis-a058887.R1.H2
-- Credit: @theopavlove

namespace OMA.R_oeis_a058887_R1_H2_R2

/- For exponents at least 19 the multiplier is smaller than the power of two.
   A prime candidate for k > 3 prime is then 5 modulo 12, so base 3 is a
   quadratic nonresidue. Only sufficiency of the certificate is used below.
   The exceptional list follows the search partition in
   reductions/SierpinskiNumber.prime_sierpinski_problem.R1.lean. -/

/-- The previously searched range outside the nine difficult coefficients.
For small exponents use direct primality; otherwise give a modular certificate. -/
def H1 : Prop := ∀ k : ℕ, k.Prime → k < 271129 →
    k ∉ ([22699, 67607, 79309, 79817, 152267, 156511, 222113, 225931, 237019] : List ℕ) →
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ 18 ∧ (k * 2 ^ n + 1).Prime) ∨
    ∃ m : ℕ, 18 ≤ m ∧
      let N := k * 2 ^ (m + 1) + 1
      (fun x : ℕ => x * x % N)^[m] (3 ^ k % N) + 1 = N

/-- The remaining search is for nine modular squaring chains. -/
def H2 : Prop := ∀ k ∈ ([22699, 67607, 79309, 79817, 152267, 156511, 222113,
    225931, 237019] : List ℕ), ∃ m : ℕ, 18 ≤ m ∧
      let N := k * 2 ^ (m + 1) + 1
      (fun x : ℕ => x * x % N)^[m] (3 ^ k % N) + 1 = N

lemma squares (a N m : ℕ) :
    (fun x : ℕ => x * x % N)^[m] (a % N) = a ^ (2 ^ m) % N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/ProthPrime.proth_primality_criterion.lean#L6-L34 (via LTS Wiki)
-- Adapted to a natural-number squaring chain with a fixed base.
lemma certified {k m : ℕ} (hp : k.Prime) (hk : k < 271129) (hm : 18 ≤ m)
    (cert : let N := k * 2 ^ (m + 1) + 1
            (fun x : ℕ => x * x % N)^[m] (3 ^ k % N) + 1 = N) :
    (k * 2 ^ (m + 1) + 1).Prime := by
  have hkn : k < 2 ^ (m + 1) := lt_of_lt_of_le
    (show k < 2 ^ 19 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
  have hpos : 0 < k * 2 ^ m := Nat.mul_pos hp.pos (by positivity)
  dsimp only at cert
  rw [squares] at cert
  generalize hN : k * 2 ^ (m + 1) + 1 = N at cert ⊢
  have oddN : Odd N := ⟨k * 2^m, by omega⟩
  have hd : N ∣ (3 ^ k) ^ (2 ^ m) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod ((3 ^ k) ^ (2 ^ m)) N 1, cert, Nat.mod_self]
  by_contra hnp
  have hq := Nat.minFac_prime (by omega : N ≠ 1)
  have hqd := Nat.minFac_dvd N
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨c | c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq
    (oddN.ne_two_of_dvd_nat hqd) (hqd.trans hd)
  · exact hq.ne_one (by simpa using hc)
  · rw [Nat.succ_mul] at hc
    have bound : 2 ^ (m+1) + 1 ≤ N.minFac := by omega
    nlinarith [Nat.mul_self_le_mul_self bound, Nat.mul_le_mul_right (2 ^ (m+1)) hkn.le]

theorem main : H1 → H2 → OMA.R_oeis_a058887_R1.H2 := by
  intro h₁ h₂ k hp hs
  by_contra! hk
  by_cases h : k ∈ ([22699, 67607, 79309, 79817, 152267, 156511, 222113,
      225931, 237019] : List ℕ)
  · obtain ⟨m, hm, c⟩ := h₂ k h
    exact hs.2 (m+1) (by omega) (certified hp hk hm c)
  rcases h₁ k hp hk h with ⟨n, hn, _, hprime⟩ | ⟨m, hm, c⟩
  · exact hs.2 n hn hprime
  · exact hs.2 (m+1) (by omega) (certified hp hk hm c)

end OMA.R_oeis_a058887_R1_H2_R2
