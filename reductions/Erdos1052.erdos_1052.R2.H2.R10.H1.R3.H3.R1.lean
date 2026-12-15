import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1

/- The order of two modulo p divides 8r but does not divide 4r.
The order-eight exception divides 2^4+1. -/
def H1 : Prop :=
  ∀ r : ℕ, Odd r → r.Prime → 37 ≤ r →
    ∀ p : ℕ, p.Prime → p ∣ 2^(4*r)+1 → p = 17 ∨ 8*r ∣ p-1

/- After removal of the forced primes, the residual balance only needs
to be studied at exponents whose nonexceptional seed primes are 1 modulo 2a. -/
def H2 : Prop :=
  {a : ℕ | (∃ r : ℕ, Odd r ∧ r.Prime ∧ 37 ≤ r ∧ a = 4*r) ∧
    (∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p = 17 ∨ 2*a ∣ p-1) ∧
    ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
        q ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3.H3 := by
  intro orders fin
  apply fin.subset
  intro a hw
  obtain ⟨shape,lower,S,_,_,hs,E⟩ := hw
  obtain ⟨r,odd,pr,large,eq⟩ := shape
  have pos : 0<a := by omega
  obtain ⟨ps,out,bal⟩ := Core42255027.balance_of_test pos hs E
  have hp (q : ℕ) (hq : q∈S) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 := by
    have ne := out q hq
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    exact ⟨(ps q hq).1,(ps q hq).2,ne⟩
  obtain ⟨_,_,rest,natbal,_,_⟩ := Core3139Seed.residual pos hp bal
  refine ⟨⟨r,odd,pr,large,eq⟩, ?_, _,rest,natbal⟩
  subst a
  simpa only [← Nat.mul_assoc] using orders r odd pr large

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1
