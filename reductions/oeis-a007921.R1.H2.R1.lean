import OMAReductions.R_oeis_a007921_R1

/-! Treat the first candidate in each residue class modulo six separately.
The remaining search can be run on an explicit progression with a mod-five sieve. -/
namespace OMA.R_oeis_a007921_R1_H2_R1

private def Good (k q : ℕ) : Prop :=
  7 ≤ q ∧ q % 3 = k % 3 ∧ q.Prime ∧ (q+k).Prime

private def PassesFive (k q : ℕ) : Prop := q%5 ≠ 0 ∧ (q+k)%5 ≠ 0

theorem sieve {k q : ℕ} (h : Good k q) : PassesFive k q := by
  obtain ⟨lo,_,p,r⟩ := h
  constructor
  · intro hd
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd)
      (by decide) (by omega) p
  · intro hd
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd)
      (by decide) (by omega) r

set_option maxRecDepth 10000 in
private theorem finite {k : ℕ} (pos : 0<k) (bound : k≤52) (even : Even k)
    (not3 : ¬ 3∣k) (notp : ¬ (k+3).Prime) (notq : ¬ (k+5).Prime) : ∃ q, Good k q := by
  have list : ∀ k : Fin 53, 0<k.val → k.val%2=0 → ¬ 3∣k.val →
      ¬ (k.val+3).Prime → ¬ (k.val+5).Prime → k.val=22 ∨ k.val=46 ∨ k.val=52 := by
    decide +kernel
  have parity : k%2=0 := by obtain ⟨j,hj⟩ := even; omega
  have possible : k=22 ∨ k=46 ∨ k=52 := list ⟨k,by omega⟩ pos parity not3 notp notq
  rcases possible with h | h | h
  · subst k
    exact ⟨7,by unfold Good; decide +kernel⟩
  · subst k
    exact ⟨7,by unfold Good; decide +kernel⟩
  · subst k
    exact ⟨7,by unfold Good; decide +kernel⟩

def H1 : Prop := ∀ k : ℕ, 52<k → Even k → k%3=1 →
  ¬ (k+3).Prime → ¬ (k+5).Prime → ¬ (k+7).Prime →
  ∃ j : ℕ, 2≤j ∧ PassesFive k (6*j+1) ∧ (6*j+1).Prime ∧ (6*j+1+k).Prime

def H2 : Prop := ∀ k : ℕ, 52<k → Even k → k%3=2 →
  ¬ (k+3).Prime → ¬ (k+5).Prime → ¬ (k+11).Prime →
  ∃ j : ℕ, 2≤j ∧ PassesFive k (6*j+5) ∧ (6*j+5).Prime ∧ (6*j+5+k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007921_R1.H2 := by
  intro one two k pos even not3 notp notq
  by_cases small : k≤52
  · exact finite pos small even not3 notp notq
  have nz : k%3≠0 := fun h => not3 (Nat.dvd_of_mod_eq_zero h)
  rcases (show k%3=1 ∨ k%3=2 by omega) with rem | rem
  · by_cases h : (k+7).Prime
    · exact ⟨7,by decide,by omega,by decide,by simpa [Nat.add_comm] using h⟩
    · obtain ⟨j,jlo,_,hp,hq⟩ := one k (by omega) even rem notp notq h
      exact ⟨6*j+1,by omega,by omega,hp,hq⟩
  · by_cases h : (k+11).Prime
    · exact ⟨11,by decide,by omega,by decide,by simpa [Nat.add_comm] using h⟩
    · obtain ⟨j,jlo,_,hp,hq⟩ := two k (by omega) even rem notp notq h
      exact ⟨6*j+5,by omega,by omega,hp,hq⟩

end OMA.R_oeis_a007921_R1_H2_R1
