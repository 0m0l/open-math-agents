import OMAReductions.R_oeis_a077038_R1

/-! A mod-30 sieve for the two cubic values at offsets minus and plus two.
The progression 30j+9 survives this sieve. It gives a smaller prime-pair problem. -/
namespace OMA.R_oeis_a077038_R1_H1_R1

theorem residues {n : ℕ} (lo : 5≤n) (odd : Odd n)
    (p : (n^3-2).Prime) (q : (n^3+2).Prime) :
    n%30=9 ∨ n%30=15 ∨ n%30=21 := by
  have lower : 5<n^3-2 := by
    have mult : n≤n^3 := le_self_pow₀ (by omega) (by decide)
    have h10 : 5^3≤n^3 := Nat.pow_le_pow_left lo 3
    omega
  have upper : 5<n^3+2 := by omega
  have excluded (n p d : ℕ) (prime : p.Prime) (lo : 2≤d) (hi : d<p)
      (h : p%d=0) : False :=
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) lo hi prime
  have low3 : (n^3-2)%3≠0 := fun h => excluded n _ 3 p (by decide) (by omega) h
  have up3 : (n^3+2)%3≠0 := fun h => excluded n _ 3 q (by decide) (by omega) h
  have low5 : (n^3-2)%5≠0 := fun h => excluded n _ 5 p (by decide) lower h
  have up5 : (n^3+2)%5≠0 := fun h => excluded n _ 5 q (by decide) upper h
  have same3 : n^3%3 = (n%3)^3%3 := Nat.pow_mod _ _ _
  have same5 : n^3%5 = (n%5)^3%5 := Nat.pow_mod _ _ _
  have r3 : n%3=0 := by
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h | h | h
    · exact h
    · rw [h] at same3
      norm_num at same3
      omega
    · rw [h] at same3
      norm_num at same3
      omega
  have r5 : n%5≠2 ∧ n%5≠3 := by
    constructor <;> intro h <;> rw [h] at same5 <;> norm_num at same5 <;> omega
  have r2 : n%2=1 := by obtain ⟨j,hj⟩ := odd; omega
  have m2 : (n%30)%2=n%2 := Nat.mod_mod_of_dvd n (by decide)
  have m3 : (n%30)%3=n%3 := Nat.mod_mod_of_dvd n (by decide)
  have m5 : (n%30)%5=n%5 := Nat.mod_mod_of_dvd n (by decide)
  omega

def H1 : Prop := ∀ B : ℕ, ∃ j : ℕ, B<j ∧ ((30*j+9)^3-2).Prime

def H2 : Prop := ∀ B : ℕ, (∃ j : ℕ, B<j ∧ ((30*j+9)^3-2).Prime) →
  ∃ j : ℕ, B<j ∧ ((30*j+9)^3-2).Prime ∧ ((30*j+9)^3+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a077038_R1.H1 := by
  intro lower paired
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j,hj,p,q⟩ := paired B (lower B)
  refine ⟨30*j+9, ⟨?_,p,q⟩, by omega⟩
  exact ⟨15*j+4,by omega⟩

end OMA.R_oeis_a077038_R1_H1_R1
