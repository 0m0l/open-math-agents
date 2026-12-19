import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H3_R1

-- Credit: @PetrouilFan
namespace OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H3_R1

open Classical
open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H2_R1

-- Separable open core: the equal-quotient hypotheses imply the totient obstruction.
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → 1000<q → 96<pisano q → q%15=8 →
    q+1=6*(2*m+1) → pisano q=4*(2*m+1) → (2*q+1).Prime →
    (¬ ∃ x : ZMod (2*q+1), x^3+3*x=1) →
    ((Nat.fib m)^(q-1)-1)/q ≡ ((Nat.fib (m+1))^(q-1)-1)/q [MOD q] →
    (q ∣ (ordCompl[q] (Nat.fib (pisano q/2))).totient ∨
     q ∣ (ordCompl[q] (ordCompl[2*q+1]
       (2*Nat.fib (pisano q/2+1)-Nat.fib (pisano q/2)))).totient)

-- Proved bridge: the totient obstruction is equivalent to a surviving witness.
def H2 : Prop :=
  ∀ q m : ℕ, q.Prime → 53<q → q%15=8 →
    q+1=6*(2*m+1) → pisano q=4*(2*m+1) →
    ((q ∣ (ordCompl[q] (Nat.fib (pisano q/2))).totient ∨
      q ∣ (ordCompl[q] (ordCompl[2*q+1]
        (2*Nat.fib (pisano q/2+1)-Nat.fib (pisano q/2)))).totient) ↔
     ∃ k : ℕ, 100<k ∧ Even k ∧ k%40≠14 ∧ k%40≠22 ∧ (k*q+1).Prime ∧
       k*q+1 ∣ Nat.fib (4*(2*m+1)))

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1.H3 := by
  intro hcore hbridge q m hq hlarge hperiod hres hsize hper hp hnoroot hquotient
  exact (hbridge q m hq (by omega) hres hsize hper).mp
    (hcore q m hq hlarge hperiod hres hsize hper hp hnoroot hquotient)

end OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H3_R1
