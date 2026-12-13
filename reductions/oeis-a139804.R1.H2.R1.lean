import OMAReductions.R_oeis_a139804_R1
import Mathlib.Data.Nat.Prime.Factorial

/-! For the remaining prime-gap bound, a bounded search can ignore
every offset other than one and primes above the factorial argument.
The first three indices are certified directly. -/
namespace OMA.R_oeis_a139804_R1_H2_R1

open OMA.S_oeis_a139804

private def Candidate (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3^n<p ∧ p<(3^n+1)^2 ∧ ((3^n).factorial+p).Prime

private theorem below_limit {n j : ℕ} (valid : IsValid n j)
    (limit : j<(3^n+1)^2) (ne : j≠1) :
    j.Prime ∧ 3^n<j := by
  obtain ⟨pos, primeSum⟩ := valid
  have factorialPos : 0 < (3^n : ℕ).factorial := Nat.factorial_pos _
  have above {q : ℕ} (hq : q.Prime) (div : q∣j) : 3^n<q := by
    by_contra! h
    have divides : q∣(3^n : ℕ).factorial :=
      Nat.dvd_factorial hq.pos h
    have bad := (Nat.dvd_prime primeSum).mp (dvd_add divides div)
    have le := Nat.le_of_dvd (by omega : 0 < j) div
    have two := hq.two_le
    rcases bad with hq' | hq' <;> omega
  have prime : j.Prime := by
    by_contra h
    have facPrime : j.minFac.Prime := Nat.minFac_prime ne
    have facLarge := above facPrime (Nat.minFac_dvd j)
    have sq := Nat.minFac_sq_le_self (by omega : 0 < j) h
    have mul := Nat.mul_le_mul (by omega : 3^n+1≤j.minFac) (by omega : 3^n+1≤j.minFac)
    rw [pow_two] at sq limit
    omega
  exact ⟨prime,above prime (dvd_refl _)⟩

theorem bounded_search_iff (n : ℕ) :
    (∃ j : ℕ, IsValid n j ∧ j<(3^n+1)^2) ↔ ((3^n).factorial+1).Prime ∨ Candidate n := by
  constructor
  · rintro ⟨j,valid,bound⟩
    by_cases h : j=1
    · exact Or.inl (h ▸ valid.2)
    · obtain ⟨prime,large⟩ := below_limit valid bound h
      exact Or.inr ⟨j,prime,large,bound,valid.2⟩
  · rintro (one | ⟨p,prime,_,bound,works⟩)
    · have positive : 0 < (3:ℕ)^n := by positivity
      have lower : 2≤3^n+1 := by omega
      exact ⟨1,⟨by decide,one⟩,by nlinarith⟩
    · exact ⟨p,⟨prime.pos,works⟩,bound⟩

private theorem small {n : ℕ} (hn : n≤2) :
    ∃ j : ℕ, IsValid n j ∧ j<(3^n+1)^2 := by
  interval_cases n
  · exact ⟨1,⟨by decide,by decide⟩,by decide⟩
  · exact ⟨1,⟨by decide,by decide⟩,by decide⟩
  · refine ⟨17,⟨by decide,?_⟩,by decide⟩
    change Nat.Prime 362897
    norm_num

def H1 : Prop := ∀ n : ℕ, 3≤n → Even n → ¬ ((3^n).factorial+1).Prime → Candidate n

def H2 : Prop := ∀ n : ℕ, 3≤n → Odd n → ¬ ((3^n).factorial+1).Prime → Candidate n

theorem main : H1 → H2 → OMA.R_oeis_a139804_R1.H2 := by
  intro even odd n m h
  have existsSmall : ∃ j : ℕ, IsValid n j ∧ j<(3^n+1)^2 := by
    by_cases hn : n≤2
    · exact small hn
    apply (bounded_search_iff n).2
    by_cases one : ((3^n).factorial+1).Prime
    · exact Or.inl one
    apply Or.inr
    rcases Nat.even_or_odd n with e | o
    · exact even n (by omega) e one
    · exact odd n (by omega) o one
  obtain ⟨j,valid,bound⟩ := existsSmall
  exact (h.2 j valid).trans_lt bound

end OMA.R_oeis_a139804_R1_H2_R1
