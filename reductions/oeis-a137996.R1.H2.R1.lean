import OMAReductions.R_oeis_a137996_R1

/-! A prime addend above three must be odd and avoid zero modulo three.
The triangular-index conditions follow from a twelve-entry table.
Addends zero, two and three are handled separately. -/
namespace OMA.R_oeis_a137996_R1_H2_R1

open OMA.S_oeis_a137996

private def tri (k : ℕ) : ℕ := k*(k+1)/2

private theorem period (k : ℕ) : tri k%6 = tri (k%12)%6 := by
  have h : k*(k+1)%12 = ((k%12)*(k%12+1))%12 := by
    calc
      _ = (k%12*((k+1)%12))%12 := Nat.mul_mod _ _ _
      _ = (k%12*((k%12+1)%12))%12 := by
        rw [show (k+1)%12=(k%12+1)%12 by omega]
      _ = _ := by rw [Nat.mul_mod (k%12) (k%12+1), Nat.mod_mod]
  unfold tri
  omega

private theorem residues (k : ℕ) :
    (tri k%2=0 ↔ k%4=0 ∨ k%4=3) ∧ (tri k%3=1 ↔ k%3=1) ∧ tri k%3≠2 := by
  have table : ∀ i : Fin 12,
      (tri i.val%2=0 ↔ i.val%4=0 ∨ i.val%4=3) ∧
      (tri i.val%3=1 ↔ i.val%3=1) ∧ tri i.val%3≠2 := by decide +kernel
  have e := period k
  have data := table ⟨k%12,Nat.mod_lt _ (by decide)⟩
  change (tri (k%12)%2=0 ↔ (k%12)%4=0 ∨ (k%12)%4=3) ∧
    (tri (k%12)%3=1 ↔ (k%12)%3=1) ∧ tri (k%12)%3≠2 at data
  omega

private def Direct (n : ℕ) : Prop := ∃ k, n=tri k ∨ n=tri k+2 ∨ n=tri k+3

private theorem direct {n : ℕ} (h : Direct n) : IsPrimeOrZeroPlusTriangular n := by
  obtain ⟨k,h | h | h⟩ := h
  · exact ⟨0,k,Or.inl rfl,by simpa [tri] using h.symm⟩
  · exact ⟨2,k,Or.inr Nat.prime_two,by simpa [tri,Nat.add_comm] using h.symm⟩
  · exact ⟨3,k,Or.inr Nat.prime_three,by simpa [tri,Nat.add_comm] using h.symm⟩

private def Admissible (n k : ℕ) : Prop :=
  (k%4=0 ∨ k%4=3) ∧ (n%3=0 → k%3=1) ∧ (n%3=1 → k%3≠1)

theorem filter_of_large_prime {n p k : ℕ} (odd : Odd n) (prime : p.Prime)
    (large : 3<p) (eq : p+tri k=n) : Admissible n k := by
  have evenT : tri k%2=0 := by
    rcases prime.eq_two_or_odd with h | h <;> obtain ⟨j,hj⟩ := odd <;> omega
  have noThree : p%3≠0 := by
    intro h
    have dvd : 3∣p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime prime).mp dvd with h | h <;> omega
  obtain ⟨parity,mod3,not2⟩ := residues k
  refine ⟨parity.mp evenT,?_,?_⟩
  · intro hn
    apply mod3.mp
    omega
  · intro hn hk
    have := mod3.mpr hk
    omega

private theorem finite {n : ℕ} (lo : 217≤n) (hi : n≤282) (od : Odd n) :
    IsPrimeOrZeroPlusTriangular n := by
  have range : ∃ i : Fin 33, n=217+2*i.val := by
    obtain ⟨k,h⟩ := od
    refine ⟨⟨(n-217)/2,by omega⟩,?_⟩
    change n=217+2*((n-217)/2)
    omega
  obtain ⟨i,rfl⟩ := range
  have table : ∀ i : Fin 33, ∃ k : Fin 25,
      tri k.val≤217+2*i.val ∧
      ((217+2*i.val-tri k.val)=0 ∨ (217+2*i.val-tri k.val).Prime) := by
    decide +kernel
  obtain ⟨k,lower,good⟩ := table i
  exact ⟨217+2*i.val-tri k.val,k.val,good,by dsimp [tri] at *; omega⟩

def H1 : Prop := ∀ n : ℕ, 282<n → Odd n → ¬ Direct n → n%3=0 →
  ∃ k : ℕ, tri k<n ∧ Admissible n k ∧ (n-tri k).Prime

def H2 : Prop := ∀ n : ℕ, 282<n → Odd n → ¬ Direct n → n%3≠0 →
  ∃ k : ℕ, tri k<n ∧ Admissible n k ∧ (n-tri k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1.H2 := by
  intro divisible other n large odd
  by_cases small : n≤282
  · exact finite (by omega) small odd
  by_cases easy : Direct n
  · exact direct easy
  have search : ∃ k : ℕ, tri k<n ∧ Admissible n k ∧ (n-tri k).Prime := by
    by_cases h : n%3=0
    · exact divisible n (by omega) odd easy h
    · exact other n (by omega) odd easy h
  obtain ⟨k,bound,_,prime⟩ := search
  exact ⟨n-tri k,k,Or.inr prime,by dsimp [tri] at *; omega⟩

end OMA.R_oeis_a137996_R1_H2_R1
