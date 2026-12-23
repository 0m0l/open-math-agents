import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1

/-!
For odd `p`, the weighted sum from degree zero through degree `2m` has
exactly the same 2-adic valuation as `m+1`. Multiply the sum by `p`
and group consecutive odd and even terms. Doubling the number of groups
then gives a congruence at the next power of two. At a fixed point this
turns the lower bound on the valuation of the divisor count plus one into
an equality depending only on the exponent multiset.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1

open OMA.R_OeisA245211_conjecture_R2_H4_R4
  (W_pos master_prod v2_prod_finset val_add_one_eq_one_of_mod4_one)
open scoped BigOperators

private def pairedSum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (p^2)^i * (p + 2*i*(p+1))

private theorem paired_sum_weighted (p m : ℕ) :
    pairedSum p (m+1) = p * ∑ j ∈ Finset.range (2*m+1), p^j * (j+1) := by
  induction m with
  | zero => simp [pairedSum]
  | succ m ih =>
    have hfirst : p * p^(2*m+1) = (p^2)^(m+1) := by
      rw [mul_comm, ← pow_succ, ← pow_mul]
      congr 1
    have hsecond : p * p^(2*m+2) = (p^2)^(m+1)*p := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ, ← mul_assoc, hfirst]
    have hPair : (p^2)^(m+1)*(p + 2*(m+1)*(p+1)) =
        p * (p^(2*m+1)*(2*m+2) + p^(2*m+2)*(2*m+3)) := by
      conv_rhs => rw [mul_add]
      rw [← mul_assoc p (p^(2*m+1)), ← mul_assoc p (p^(2*m+2)), hfirst, hsecond]
      ring
    calc
      pairedSum p (m+1+1) = pairedSum p (m+1) + (p^2)^(m+1) * (p + 2*(m+1)*(p+1)) := by
        exact Finset.sum_range_succ _ _
      _ = p * ∑ j ∈ Finset.range (2*(m+1)+1), p^j * (j+1) := by
        rw [ih, hPair]
        conv_rhs =>
          rw [show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show (2*m+1)+1+1 = 2*m+3 by omega, show (2*m+1)+1 = 2*m+2 by omega]
        ring

private theorem paired_sum_double (p n : ℕ) :
    pairedSum p (2*n) = (1 + (p^2)^n) * pairedSum p n +
      2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
  rw [show 2*n = n+n by omega, pairedSum, Finset.sum_range_add]
  have hpart :
      (∑ j ∈ Finset.range n, (p^2)^(n+j) * (p + 2*(n+j)*(p+1))) =
        (p^2)^n * pairedSum p n + 2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
    calc
      _ = ∑ j ∈ Finset.range n, ((p^2)^n * ((p^2)^j * (p + 2*j*(p+1))) +
          (2*n*(p+1)*(p^2)^n) * (p^2)^j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, pairedSum]
  rw [hpart]
  change pairedSum p n + ((p^2)^n * pairedSum p n + _) = _
  ring

private theorem odd_square_congr {p : ℕ} (hp : Odd p) : p^2 ≡ 1 [MOD 4] := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp
    omega
  rw [Nat.ModEq, pow_two, Nat.mul_mod p p 4]
  rcases hpmod with h | h <;> norm_num [h]

private theorem paired_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    pairedSum p n ≡ p * n [MOD 2] := by
  have hp1 : p ≡ 1 [MOD 2] := by
    simpa [Nat.ModEq] using Nat.odd_iff.mp hp
  induction n with
  | zero => simp [pairedSum, Nat.ModEq]
  | succ n ih =>
    rw [pairedSum, Finset.sum_range_succ, ← pairedSum]
    conv_rhs => rw [Nat.mul_succ]
    apply ih.add
    have hpow : (p^2)^n ≡ 1 [MOD 2] := by simpa using (hp1.pow 2).pow n
    have ht : p + 2*n*(p+1) ≡ p [MOD 2] := by
      rw [show 2*n*(p+1) = 2*(n*(p+1)) by ring, Nat.ModEq]
      omega
    simpa only [one_mul] using hpow.mul ht

private theorem paired_sum_mod_pow {p : ℕ} (hp : Odd p) (k n : ℕ) :
    pairedSum p (2^k*n) ≡ p*(2^k*n) [MOD 2^(k+1)] := by
  induction k with
  | zero => simpa using paired_sum_mod_two hp n
  | succ k ih =>
    let N := 2^k*n
    have hN : 2^k ∣ p*N := by
      refine ⟨p*n, ?_⟩
      dsimp [N]
      ring
    have hdiv : 2^k ∣ pairedSum p N :=
      (ih.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr hN
    have hm : (2 : ℕ)^(k+2) = 4*2^k := by
      rw [pow_add]
      ring
    have hq : 1 + (p^2)^N ≡ 2 [MOD 4] := by
      simpa using (show (1 : ℕ) ≡ 1 [MOD 4] from .rfl).add
        (by simpa using (odd_square_congr hp).pow N : (p^2)^N ≡ 1 [MOD 4])
    have hmove : (1 + (p^2)^N)*pairedSum p N ≡ 2*pairedSum p N [MOD 2^(k+2)] := by
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, hm]
      simpa only [mul_assoc] using (hq.mul_right' (2^k)).mul_right a
    have herr : 2*N*(p+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j) ≡
        0 [MOD 2^(k+2)] := by
      obtain ⟨u, hu⟩ := hp
      apply Nat.modEq_zero_iff_dvd.mpr
      refine ⟨n*(u+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j), ?_⟩
      rw [hm, show p+1 = 2*(u+1) by omega]
      change 2*(2^k*n)*(2*(u+1))*(p^2)^N * _ = _
      ring
    have hLift : 2*pairedSum p N ≡ 2*(p*N) [MOD 2^(k+2)] := by
      rw [show (2 : ℕ)^(k+2) = 2*2^(k+1) by rw [show k+2=k+1+1 by omega, pow_succ']]
      exact ih.mul_left' 2
    have hinput : 2^(k+1)*n = 2*N := by dsimp [N]; rw [pow_succ']; ring
    change pairedSum p (2^(k+1)*n) ≡ p*(2^(k+1)*n) [MOD 2^(k+2)]
    rw [hinput, paired_sum_double]
    simpa only [add_zero, mul_left_comm p 2 N] using (hmove.add herr).trans hLift

/-- The valuation of the even-degree weighted sum depends only on the degree. -/
theorem weighted_even_v2 {p : ℕ} (hp : Odd p) (m : ℕ) :
    padicValNat 2 (∑ j ∈ Finset.range (2*m+1), p^j*(j+1)) =
      padicValNat 2 (m+1) := by
  let k := padicValNat 2 (m+1)
  have hk : 2^k ∣ m+1 :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl
  obtain ⟨u, hu⟩ := hk
  let W := ∑ j ∈ Finset.range (2*m+1), p^j*(j+1)
  have hW : W ≠ 0 := (W_pos p (2*m)).ne'
  have he := paired_sum_mod_pow hp k u
  rw [← hu, paired_sum_weighted] at he
  have hcop : ((2 : ℕ)^(k+1)).Coprime p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hp.not_two_dvd_nat).pow_left _
  have hmod : W ≡ m+1 [MOD 2^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he
  have hlow : k ≤ padicValNat 2 W :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mp
      ((hmod.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr
        ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl))
  have hupper : ¬ k+1 ≤ padicValNat 2 W := by
    intro ht
    have hd := (hmod.dvd_iff dvd_rfl).mp
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mpr ht)
    exact Nat.not_succ_le_self k
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mp hd)
  have hle : padicValNat 2 W ≤ k :=
    Nat.le_of_not_gt (fun h => hupper (Nat.succ_le_of_lt h))
  exact le_antisymm hle hlow

/-- If every exponent that is 2 modulo 4 is also 2 modulo 8, the valuation
of the divisor count plus one is exactly the number of those exponents. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  let r := (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card
  Odd r → 3 ≤ r →
  (∀ p ∈ n.primeFactors, n.factorization p % 4 = 2 → n.factorization p % 8 = 2) →
  padicValNat 2 (n.divisors.card + 1) = r → OeisA245211.a n ≠ n

/-- If one exponent is 6 modulo 8, impose the full valuation identity. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  let r := (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card
  Odd r → 3 ≤ r →
  (∃ p ∈ n.primeFactors, n.factorization p % 8 = 6) →
  padicValNat 2 (n.divisors.card + 1) =
    ∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1) →
  OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1.H2 := by
  classical
  intro small large n hn hodd hnsq hEven r hoddR hr _ hfix
  let w (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p+1), p^j*(j+1)
  have hw (p : ℕ) : 0 < w p := W_pos p (n.factorization p)
  have hprod : ∏ p ∈ n.primeFactors, w p = n*(n.divisors.card+1) :=
    master_prod n hn hfix
  have hsum : padicValNat 2 (n.divisors.card+1) =
      ∑ p ∈ n.primeFactors, padicValNat 2 (w p) := by
    rw [← v2_prod_finset _ w (fun p _ => (hw p).ne'), hprod,
      padicValNat.mul hn.ne' (Nat.succ_ne_zero _),
      padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat, zero_add]
  have hval : padicValNat 2 (n.divisors.card+1) =
      ∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1) := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpOdd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m, hm⟩ := hEven p hp
    dsimp [w]
    rw [hm, show (2*m)/2 = m by omega]
    exact weighted_even_v2 hpOdd m
  by_cases he : ∀ p ∈ n.primeFactors, n.factorization p % 4 = 2 → n.factorization p % 8 = 2
  · have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
        padicValNat 2 (n.factorization p / 2 + 1) =
          if n.factorization p % 4 = 2 then 1 else 0 := by
      obtain ⟨m, hm⟩ := hEven p hp
      have hhalf : n.factorization p / 2 = m := by omega
      rw [hhalf]
      by_cases h4 : n.factorization p % 4 = 2
      · rw [if_pos h4]
        exact val_add_one_eq_one_of_mod4_one m (by have := he p hp h4; omega)
      · rw [if_neg h4]
        exact padicValNat.eq_zero_of_not_dvd (by omega)
    have hcard : padicValNat 2 (n.divisors.card+1) = r := by
      rw [hval]
      calc
        _ = ∑ p ∈ n.primeFactors, (if n.factorization p % 4 = 2 then 1 else 0) :=
          Finset.sum_congr rfl hterm
        _ = r := by rw [← Finset.sum_filter]; simp [r]
    exact small n hn hodd hnsq hEven hoddR hr he hcard hfix
  · push Not at he
    obtain ⟨p, hp, h4, h8⟩ := he
    exact large n hn hodd hnsq hEven hoddR hr ⟨p, hp, by omega⟩ hval hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1
