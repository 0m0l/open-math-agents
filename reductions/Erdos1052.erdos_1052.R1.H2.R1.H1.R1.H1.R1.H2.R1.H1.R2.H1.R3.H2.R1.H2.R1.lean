import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R1.H2.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R1.H2.
Case split of the final disjunction of the 3^11 finite-support bound into the
23 in V branch (H1) and the 31, 37 branch with 23 not in V (H2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H2_R1

/-- Branch where 23 belongs to V. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 512 ≤ a → a%2=1 →
    (∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p) →
    padicValNat 3 a + (∑ p∈V,(p+1).factorization 3) = 5 →
    (23 ∈ V → ∃ r ∈ V, 23 ∣ r+1 ∧ (r=137 ∨ 367 ≤ r) ∧ ∀ s ∈ V, 23 ∣ s+1 → s=r) →
    (31 ∈ V → ∃ r ∈ V, 31 ∣ r+1 ∧ (r=61 ∨ 557 ≤ r) ∧ ∀ s ∈ V, 31 ∣ s+1 → s=r) →
    (a.Prime → a%4=3 → ∃ q ∈ V, q.Prime ∧ 2*a ∣ q-1 ∧ q ∣ 2^a+1 ∧ (q%5=2 ∨ q%5=3) ∧
      (∀ z ∈ V, ¬q ∣ z+1) ∧ ¬∃ p∈V, ∃ r∈V, q+1=2*p ∧ p+1=2*r) →
    23 ∈ V → a ≤ A

/-- Branch where 23 is not in V and 31, 37 (plus one of the forced triples) belong to V. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 512 ≤ a → a%2=1 →
    (∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p) →
    padicValNat 3 a + (∑ p∈V,(p+1).factorization 3) = 5 →
    (23 ∈ V → ∃ r ∈ V, 23 ∣ r+1 ∧ (r=137 ∨ 367 ≤ r) ∧ ∀ s ∈ V, 23 ∣ s+1 → s=r) →
    (31 ∈ V → ∃ r ∈ V, 31 ∣ r+1 ∧ (r=61 ∨ 557 ≤ r) ∧ ∀ s ∈ V, 31 ∣ s+1 → s=r) →
    (a.Prime → a%4=3 → ∃ q ∈ V, q.Prime ∧ 2*a ∣ q-1 ∧ q ∣ 2^a+1 ∧ (q%5=2 ∨ q%5=3) ∧
      (∀ z ∈ V, ¬q ∣ z+1) ∧ ¬∃ p∈V, ∃ r∈V, q+1=2*p ∧ p+1=2*r) →
    (31 ∈ V ∧ 23 ∉ V ∧ (37 ∈ V ∧ ((43 ∈ V ∧ 61 ∈ V) ∨ (43 ∈ V ∧ 47 ∈ V ∧ 73 ∈ V) ∨ (47 ∈ V ∧ 61 ∈ V ∧ 73 ∈ V)))) → a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro a V ha hodd hV hE hv3 h23 h31 hpr hdisj
  rcases hdisj with hd | hd
  · exact le_trans (hA1 a V ha hodd hV hE hv3 h23 h31 hpr hd) (le_max_left _ _)
  · exact le_trans (hA2 a V ha hodd hV hE hv3 h23 h31 hpr hd) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H2_R1
