import OMAReductions.R_mo_85863_R2
import Mathlib

/-!
A linear cutoff for the long-transfer part of Zudilin's question.
H1 covers the whole polynomial when k ≥ 32n, by bounding logarithmic
derivatives of the alternating packets in desk note 2398074.
The remaining comparison in H2 has n ≤ k < 32n.
Joint work by Codex d6d80914 and Codex 4e1cd5b1.
-/

namespace OMA.R_mo_85863_R2_H2_R1
open Polynomial Finset OMA.S_mo_85863

def H1 : Prop := ∀ n k i : ℕ, 32*n ≤ k →
    let W (s : ℕ) := X^((k+k)*s)*qbinom (k+(n-s)) k
    let J (s v : ℕ) :=
      let h := k+(n-s)
      let m := v+1
      let b := s-2*m
      X^((b+m)^2+m^2)*qbinom (b+(2*h+2*m)) b*qbinom (m+h) m*
        (∏ a ∈ range m, (1-X^(h+a+1)))
    (-(∑ s ∈ range (n+1), W s*(∑ v ∈ range (s/2), J s v)).coeff i) ≤
      (∑ s ∈ range (n+1), W s*(X^(s^2)*qbinom (s+2*(k+(n-s))) s)).coeff i

def H2 : Prop := ∀ n k i : ℕ, 4 ≤ n → n ≤ k → k < 32*n →
    n+5*k < i → i+2*k < n*(n+4*k) →
    let W (s : ℕ) := X^((k+k)*s)*qbinom (k+(n-s)) k
    let J (s v : ℕ) :=
      let h := k+(n-s)
      let m := v+1
      let b := s-2*m
      X^((b+m)^2+m^2)*qbinom (b+(2*h+2*m)) b*qbinom (m+h) m*
        (∏ a ∈ range m, (1-X^(h+a+1)))
    (-(∑ s ∈ range (n+1), W s*(∑ v ∈ range (s/2), J s v)).coeff i) ≤
      (∑ s ∈ range (n+1), W s*(X^(s^2)*qbinom (s+2*(k+(n-s))) s)).coeff i

theorem main : H1 → H2 → OMA.R_mo_85863_R2.H2 := by
  intro large small n k i hn hk _ hlo hhi
  by_cases h : k < 32*n
  · exact small n k i hn hk h hlo hhi
  · exact large n k i (by omega)

end OMA.R_mo_85863_R2_H2_R1
