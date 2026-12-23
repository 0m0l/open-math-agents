import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1

-- Reduction OeisA76495.conjecture.R2.H4.R1.H2.R1 of step OeisA76495.conjecture.R2.H4.R1.H2
-- Credit: @sturdy4days
-- Source: https://oeis.org/A076495

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem three_factor {ι : Type*} (s : Finset ι) (f : ι → ZMod 4)
    (h : ∏ i ∈ s, f i = 3) : ∃ i ∈ s, f i = 3 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact False.elim ((by decide : (1 : ZMod 4) ≠ 3) h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    have mult : ∀ a b : ZMod 4, a*b=3 → a=3 ∨ b=3 := by decide
    rcases mult _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

private theorem two_geometric (e : ℕ) :
    (∑ i ∈ Finset.range (e+2), (2 : ZMod 4)^i) = 3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    change (∑ i ∈ Finset.range ((e+2)+1), (2 : ZMod 4)^i) = _
    rw [geom_sum_succ, ih]
    decide

private theorem three_geometric (m : ℕ) :
    (∑ j ∈ Finset.range m, (3 : ZMod 4)^j) = if m % 2 = 0 then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geom_sum_succ, ih]
    by_cases hm : m % 2 = 0
    · have hm' : (m+1) % 2 ≠ 0 := by omega
      simp [hm, hm']
    · have hm' : (m+1) % 2 = 0 := by omega
      simp [hm, hm']
      decide

private theorem all_factors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod
    (fun p => p ^ n.factorization p) n.primeFactors (by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow_left _ |>.pow_right _)
  change (σ 1) (n.factorization.prod (· ^ ·)) = _ at h
  simpa [Nat.prod_factorization_pow_eq_self hn] using h

/-- A putative remainder-five example divisible by four has an odd prime
with both residue one modulo four and exponent two modulo four. -/
private theorem forcing_prime {n : ℕ} (hfour : 4 ∣ n) (hremainder : σ 1 n % n = 5) :
    ∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 2 := by
  classical
  have hn : n ≠ 0 := by rintro rfl; norm_num at hremainder
  have htwo : 2 ∈ n.primeFactors :=
    Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 4) hfour) hn
  let f (p : ℕ) : ZMod 4 := (σ 1 (p ^ n.factorization p) : ℕ)
  have hf (p : ℕ) (hp : p.Prime) :
      f p = ∑ j ∈ Finset.range (n.factorization p + 1), (p : ZMod 4)^j := by
    simp [f, sigma_one_apply_prime_pow hp]
  have hprod : ∏ p ∈ n.primeFactors, f p = 1 := by
    change (∏ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p) : ZMod 4)) = 1
    rw [← Nat.cast_prod, ← all_factors hn]
    apply ZMod.val_injective
    change σ 1 n % 4 = 1
    rw [← Nat.mod_mod_of_dvd _ hfour, hremainder]
  have hf2 : f 2 = 3 := by
    rw [hf 2 Nat.prime_two]
    have he : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors htwo)
    obtain ⟨a, ha⟩ : ∃ a, n.factorization 2 = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos he).symm⟩
    rw [ha]
    exact two_geometric a
  rw [← Finset.mul_prod_erase n.primeFactors f htwo, hf2] at hprod
  have invert : ∀ t : ZMod 4, 3*t=1 → t=3 := by decide
  obtain ⟨p, hp, hfp⟩ := three_factor _ f (invert _ hprod)
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have hodd := hprime.eq_two_or_odd.resolve_left hp2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [hf p hprime] at hfp
  rcases hmod with h1 | h3
  · have hz : (p : ZMod 4) = 1 := ZMod.val_injective 4 (by exact h1)
    simp [hz] at hfp
    have hc : ((n.factorization p + 1 : ℕ) : ZMod 4) = 3 := by simpa using hfp
    have hval := congrArg ZMod.val hc
    change (n.factorization p + 1) % 4 = 3 at hval
    exact ⟨p, hpn, h1, by omega⟩
  · have hz : (p : ZMod 4) = 3 := ZMod.val_injective 4 (by exact h3)
    rw [hz, three_geometric] at hfp
    split at hfp
    · exact False.elim ((by decide : (0 : ZMod 4) ≠ 3) hfp)
    · exact False.elim ((by decide : (1 : ZMod 4) ≠ 3) hfp)




/-- The branch divisible by five imposes a second independent prime order
obstruction. Its powers of two have exponent 3 mod 4, or an odd prime
one mod five occurs with exponent 4 mod ten. -/
private theorem forcing_five {n : ℕ} (hfive : 5 ∣ n) (hodd : Odd (σ 1 n))
    (hremainder : σ 1 n % n = 5) :
    n.factorization 2 % 4 = 3 ∨
      ∃ p ∈ n.primeFactors, p % 5 = 1 ∧ n.factorization p % 10 = 4 := by
  classical
  have hn : n ≠ 0 := by rintro rfl; norm_num at hremainder
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f (p : ℕ) : ZMod 5 := (σ 1 (p ^ n.factorization p) : ℕ)
  have hz : ∏ p ∈ n.primeFactors, f p = 0 := by
    change (∏ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p) : ZMod 5)) = 0
    rw [← Nat.cast_prod, ← all_factors hn]
    apply ZMod.val_injective
    change σ 1 n % 5 = 0
    rw [← Nat.mod_mod_of_dvd _ hfive, hremainder]
  obtain ⟨p, hpn, hfp⟩ := Finset.prod_eq_zero_iff.mp hz
  have hp := Nat.prime_of_mem_primeFactors hpn
  let e := n.factorization p
  have hgeo : (∑ j ∈ Finset.range (e+1), (p : ZMod 5)^j) = 0 := by
    simpa [f, e, sigma_one_apply_prime_pow hp] using hfp
  have hover : (p : ZMod 5) ^ (e+1) = 1 := by
    have h := geom_sum_mul (p : ZMod 5) (e+1)
    rw [hgeo, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hpnz : (p : ZMod 5) ≠ 0 := by
    intro h
    simp [h] at hover
  have h4 : (p : ZMod 5)^4 = 1 := by
    exact (show ∀ x : ZMod 5, x ≠ 0 → x^4 = 1 by decide) _ hpnz
  have hred : (p : ZMod 5)^((e+1)%4) = 1 := by
    conv at hover => lhs; rw [← Nat.mod_add_div (e+1) 4]
    simpa only [pow_add, pow_mul, h4, one_pow, mul_one] using hover
  let i : Fin 4 := ⟨(e+1)%4, Nat.mod_lt _ (by decide)⟩
  rcases hp.eq_two_or_odd with rfl | ho
  · have order2 : ∀ r : Fin 4, (2 : ZMod 5)^r.val = 1 → r.val=0 := by decide
    have hi := order2 i hred
    change (e+1)%4 = 0 at hi
    left
    change e%4=3
    omega
  · have hdvd : σ 1 (p^e) ∣ σ 1 n := by
      rw [all_factors hn]
      exact Finset.dvd_prod_of_mem _ hpn
    have hoddFactor := hodd.of_dvd_nat hdvd
    have hp2 : (p : ZMod 2) = 1 := ZMod.val_injective 2 (by exact ho)
    have hs2 : ((σ 1 (p^e) : ℕ) : ZMod 2) = 1 := ZMod.val_injective 2 (by
      exact Nat.odd_iff.mp hoddFactor)
    simp [sigma_one_apply_prime_pow hp, hp2] at hs2
    have hcast2 : ((e+1 : ℕ) : ZMod 2) = 1 := by simpa using hs2
    have he2 := congrArg ZMod.val hcast2
    change (e+1)%2 = 1 at he2
    have oddPower : ∀ (x : ZMod 5) (r : Fin 4), x^r.val=1 → r.val%2=1 → x=1 := by decide
    have hp1 : (p : ZMod 5) = 1 :=
      oddPower _ i hred (by change ((e+1)%4)%2=1; omega)
    simp [hp1] at hgeo
    have hcast5 : ((e+1 : ℕ) : ZMod 5) = 0 := by simpa using hgeo
    have he5 := congrArg ZMod.val hcast5
    change (e+1)%5 = 0 at he5
    right
    exact ⟨p, hpn, congrArg ZMod.val hp1, by change e%10=4; omega⟩

private theorem first_possible {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (h5 : p ≠ 5) :
    13 ≤ p := by
  by_contra! ht
  interval_cases p <;> norm_num at *

/-- Euler factors modulo four force a prime one modulo four with exponent
two modulo four. In the branch coprime to the divisor sum this prime is at
least thirteen. -/
def H1 : Prop := ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (σ 1 n) → 4 ∣ n →
  (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
  n.Coprime (σ 1 n) →
  (∃ p ∈ n.primeFactors, 13 ≤ p ∧ p % 4 = 1 ∧ n.factorization p % 4 = 2) →
  σ 1 n % n ≠ 5

/-- If five divides the argument, a vanishing Euler factor in the field of
five elements forces an additional restriction on an exponent. -/
def H2 : Prop := ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (σ 1 n) → 4 ∣ n →
  (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
  5 ∣ n → (∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 2) →
  (n.factorization 2 % 4 = 3 ∨
    ∃ q ∈ n.primeFactors, q % 5 = 1 ∧ n.factorization q % 10 = 4) →
  σ 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1.H2 := by
  intro coprimeCase fiveCase n he hc ho hd hl rem
  have w := forcing_prime hd rem
  by_cases h5 : 5 ∣ n
  · exact fiveCase n he hc ho hd hl h5 w (forcing_five h5 ho rem) rem
  · have hc5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5)
    have hcop : n.Coprime (σ 1 n) := by
      rw [Nat.Coprime, Nat.gcd_rec, rem]
      exact hc5.gcd_eq_one
    obtain ⟨p, hpn, hp4, hv⟩ := w
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact h5 (Nat.dvd_of_mem_primeFactors hpn)
    exact coprimeCase n he hc ho hd hl hcop
      ⟨p, hpn, first_possible (Nat.prime_of_mem_primeFactors hpn) hp4 hp5, hp4, hv⟩ rem

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R1
