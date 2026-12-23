import OMAReductions.R_oeis_a087201_R2

namespace SecondPrimorialShift
open OMA.S_oeis_a087201 (firstM a)
private noncomputable abbrev P := OMA.S_oeis_a087201.primorial

private theorem prim_succ (n : ℕ) : P (n+1)=P n * Nat.nth Nat.Prime n :=
  Finset.prod_range_succ _ _

private theorem prim_mono : Monotone P := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prim_succ]
  exact Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime n).pos

private theorem prim_bound {n : ℕ} (hn : 3≤n) : 6*Nat.nth Nat.Prime (n-1) ≤ P n := by
  have base : P 2=6 := by
    calc P 2 = P 1 * Nat.nth Nat.Prime 1 := prim_succ 1
         _ = (P 0 * Nat.nth Nat.Prime 0)*3 := by rw [prim_succ 0,Nat.nth_prime_one_eq_three]
         _ = 6 := by simp [P,OMA.S_oeis_a087201.primorial,Nat.nth_prime_zero_eq_two]
  have ge := prim_mono (show 2≤n-1 by omega)
  rw [base] at ge
  have eq := prim_succ (n-1)
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at eq
  rw [eq]
  exact Nat.mul_le_mul_right _ ge

end SecondPrimorialShift
open SecondPrimorialShift
open OMA.S_oeis_a087201 (firstM a)

/-- Two successive applications of Bertrand produce two admissible primes above the
largest prime factor of the primorial, making the second least shift well-defined. -/
theorem OMA.solution : OMA.R_oeis_a087201_R2.H2 := by
  intro n hn
  let L := Nat.nth Nat.Prime (n-1)
  have Lpos : 0<L := (Nat.prime_nth_prime _).pos
  have bound : 6*L ≤ P n := prim_bound hn
  obtain ⟨q,hq,lq,uq⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  obtain ⟨p,hp,lp,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*L) (by omega)
  have first : (P n - p) ∈ ({m : ℕ | 1 < m ∧ m < P n ∧ (P n - m).Prime} : Set ℕ) := by
    refine ⟨by omega,by omega,?_⟩
    rwa [show P n-(P n-p)=p by omega]
  have fsmall : firstM n ≤ P n-p := Nat.sInf_le first
  have fpos : 1 < firstM n := (Nat.sInf_mem ⟨_,first⟩).1
  have second : (P n - q) ∈ ({m : ℕ | firstM n < m ∧ m < P n ∧ (P n - m).Prime} : Set ℕ) := by
    refine ⟨by omega,by omega,?_⟩
    rwa [show P n-(P n-q)=q by omega]
  have asmall : a n ≤ P n-q := Nat.sInf_le second
  have amem := Nat.sInf_mem (show {m : ℕ | firstM n < m ∧ m < P n ∧ (P n-m).Prime}.Nonempty from ⟨_,second⟩)
  change firstM n < a n ∧ a n < P n ∧ (P n-a n).Prime at amem
  exact ⟨fpos.trans amem.1,amem.1,amem.2.1,amem.2.2,show L < P n-a n by omega⟩
