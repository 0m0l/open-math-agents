import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H3_R1

namespace OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H2_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 1000 < q → 96 < pisano q →
    let h := pisano q / 2
    (¬ (q ∣ (ordCompl[q] (Nat.fib h)).totient ∨
        q ∣ (ordCompl[q] (ordCompl[2*q+1] (2*Nat.fib (h+1) - Nat.fib h))).totient)) → q % 15 = 8 →
    let t := pisano q/4
    q ^ 2 ∣ (if Even t then 2*Nat.fib (t+1)-Nat.fib t else Nat.fib t) → (2*q+1).Prime →
    let c := 2*(q+1)/pisano q
    ¬ (rankOfApparition (2*q+1)).Coprime c →
    ¬ (3 ∣ c ∧ (rankOfApparition (2*q+1)).Coprime (c/3) ∧
      ∃ x : ZMod (2*q+1), x^3 + 3*x = 1) →
    2*q+1 ∣ Nat.fib (pisano q)

def H2 : Prop :=
  ∀ {q : ℕ}, q.Prime → 5 < q → q % 15 = 8 → (2*q+1).Prime →
    let c := 2*(q+1)/pisano q
    2*q+1 ∣ Nat.fib (pisano q) ↔
      (∃ x : ZMod (2*q+1), (fun y : ZMod (2*q+1) => y^3+3*y)^[c.factorization 3] x = 1) ∧
      ∀ l : ℕ, l.Prime → 7 ≤ l → l ∣ c → l ∣ rankOfApparition (2*q+1) →
        (rankOfApparition (2*q+1)).factorization l ≤ (pisano q).factorization l

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1.H2 := by
  intro hcore hbridge q hq hq1000 hP hlet htot hq15 tlet hsq hp clet hnotcop hnotcube
  have hdiv : 2*q+1 ∣ Nat.fib (pisano q) := by
    exact hcore q hq hq1000 hP htot hq15 hsq hp hnotcop hnotcube
  exact ((hbridge hq (by omega) hq15 hp).mp hdiv).2

end OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H2_R1
