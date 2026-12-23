import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1

/-!
The congruence sieve and the bound on the number of prime factors force the
exponent to be eight times a prime or eight times a product of two primes.
Every prime in these two cases is at least 53.
-/

-- Credit: @mrcoven94

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1_H1_R1

/-- Bound the odd cofactor when it is prime. -/
def H1 : Prop := ∃ B : ℕ, ∀ (r : ℕ) (R : Finset ℕ), r.Prime → 53 ≤ r →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p + 1) →
    (2^(8*r)+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(8*r+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 23 ∈ R → 31 ∈ R → r ≤ B

/-- Bound the odd cofactor when it has two prime factors, counted with multiplicity. -/
def H2 : Prop := ∃ B : ℕ, ∀ (r s : ℕ) (R : Finset ℕ), r.Prime → s.Prime →
    53 ≤ r → 53 ≤ s →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p + 1) →
    (2^(8*(r*s))+1)*2^18*(∏ p ∈ R, (p+1)) =
      2^(8*(r*s)+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 23 ∈ R → 31 ∈ R → r * s ≤ B

private theorem prime_factor_lower_bound {a p : ℕ} (h8 : a % 16 = 8)
    (hsieve : ∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d)
    (hp : p.Prime) (hdvd : p ∣ a / 8) : 53 ≤ p := by
  by_contra! hsmall
  have hodd : Odd (a / 8) := ⟨a / 16, by omega⟩
  obtain ⟨k, hk⟩ := hdvd
  have hodd_mul : Odd (p * k) := hk ▸ hodd
  obtain ⟨hodd_p, hodd_k⟩ := Nat.odd_mul.mp hodd_mul
  have htable : ∀ j : Fin 53, j.val.Prime → Odd j.val →
      8 * j.val ≤ 400 ∧
        8 * j.val ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    decide +kernel
  obtain ⟨hle, hexcl⟩ := htable ⟨p, hsmall⟩ hp hodd_p
  obtain ⟨u, hu⟩ := hodd_k
  have ha8 : a = 8 * (a / 8) := by omega
  have ha_split : a = (2 * (8 * p)) * u + 8 * p := by
    calc
      a = 8 * (a / 8) := ha8
      _ = (2 * (8 * p)) * u + 8 * p := by rw [hk, hu]; ring
  have hp_pos := hp.pos
  apply hsieve (8 * p) (by omega) hle hexcl
  calc
    a % (2 * (8 * p)) = ((2 * (8 * p)) * u + 8 * p) % (2 * (8 * p)) :=
      congrArg (fun n => n % (2 * (8 * p))) ha_split
    _ = 8 * p := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1.H1 := by
  rintro ⟨B₁, hprime⟩ ⟨B₂, hsemiprime⟩
  refine ⟨8 * max B₁ B₂, ?_⟩
  intro a R h8 ha hsieve hR h257 hbalance hbudget h5 h23 h31 hlen
  have ha8 : a = 8 * (a / 8) := by omega
  have hprod := Nat.prod_primeFactorsList (show a / 8 ≠ 0 by omega)
  have hfactors (p : ℕ) (hp : p ∈ (a / 8).primeFactorsList) : p.Prime ∧ 53 ≤ p :=
    ⟨Nat.prime_of_mem_primeFactorsList hp,
      prime_factor_lower_bound h8 hsieve (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp)⟩
  generalize (a / 8).primeFactorsList = factors at hlen hprod hfactors
  rcases factors with _ | ⟨r, _ | ⟨s, _ | ⟨t, rest⟩⟩⟩
  · simp at hprod
    omega
  · have hr := hfactors r (by simp)
    have har : a = 8 * r := by simpa using ha8.trans (congrArg (8 * ·) hprod.symm)
    have hrB := hprime r R hr.1 hr.2 hR h257 (har ▸ hbalance) hbudget h5 h23 h31
    rw [har]
    exact Nat.mul_le_mul_left 8 (hrB.trans (le_max_left B₁ B₂))
  · have hr := hfactors r (by simp)
    have hs := hfactors s (by simp)
    have hars : a = 8 * (r * s) := by simpa using ha8.trans (congrArg (8 * ·) hprod.symm)
    have hrsB := hsemiprime r s R hr.1 hs.1 hr.2 hs.2 hR h257 (hars ▸ hbalance)
      hbudget h5 h23 h31
    rw [hars]
    exact Nat.mul_le_mul_left 8 (hrsB.trans (le_max_right B₁ B₂))
  · simp at hlen

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1_H1_R1
