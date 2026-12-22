import OMAReductions.R_oeis_a065406_R1

/-! Filter the Sophie Germain multiplier and its companion
modulo five and seven before testing a Mersenne number.
Explicit divisors eliminate the remaining initial candidates. -/
namespace OMA.R_oeis_a065406_R1_H1_R1

open OMA.S_oeis_a065406

private def Wheel (p : ℕ) : Prop :=
  p%5≠0 ∧ p%5≠2 ∧ p%7≠0 ∧ p%7≠3

theorem wheel_of_term {p : ℕ} (large : 100<p) (h : IsTerm p) : Wheel p := by
  obtain ⟨pPrime,_,qPrime⟩ := h
  have noSmall {q d : ℕ} (prime : q.Prime) (lo : 2≤d) (hi : d<q) : q%d≠0 :=
    fun mod => Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero mod) lo hi prime
  have h5 := noSmall pPrime (by decide : 2≤5) (by omega)
  have h7 := noSmall pPrime (by decide : 2≤7) (by omega)
  have q5 := noSmall qPrime (by decide : 2≤5) (by omega)
  have q7 := noSmall qPrime (by decide : 2≤7) (by omega)
  exact ⟨h5,by omega,h7,by omega⟩

private theorem small {p : ℕ} (bound : p≤100) (mod : p%24=5) (h : IsTerm p) : p=5 := by
  have possibilities : p=5 ∨ p=29 ∨ p=53 ∨ p=77 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl
  · rfl
  · have composite : ¬Nat.Prime (2^29-1) :=
      Nat.not_prime_of_dvd_of_lt (m:=233) (by decide +kernel) (by decide) (by decide)
    exact (composite h.2.1).elim
  · have composite : ¬Nat.Prime (2^53-1) :=
      Nat.not_prime_of_dvd_of_lt (m:=6361) (by decide +kernel) (by decide) (by decide)
    exact (composite h.2.1).elim
  · have impossible := h.1
    norm_num at impossible

private def Tail (p : ℕ) : Prop := IsTerm p ∧ p%24=5 ∧ 100<p ∧ Wheel p

def H1 : Prop := {p : ℕ | Tail p ∧ p%5=1}.Finite
def H2 : Prop := {p : ℕ | Tail p ∧ (p%5=3 ∨ p%5=4)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a065406_R1.H1 := by
  intro first other
  change {p : ℕ | IsTerm p ∧ p%24=5}.Finite
  refine ((Set.finite_singleton 5).union (first.union other)).subset ?_
  intro p hp
  obtain ⟨term,h24⟩ := hp
  by_cases bound : p≤100
  · exact Or.inl (Set.mem_singleton_iff.mpr (small bound h24 term))
  · have wheel := wheel_of_term (by omega) term
    have tail : Tail p := ⟨term,h24,by omega,wheel⟩
    by_cases h : p%5=1
    · exact Or.inr (Or.inl ⟨tail,h⟩)
    · exact Or.inr (Or.inr ⟨tail,by obtain ⟨a,b,_,_⟩ := wheel; omega⟩)

end OMA.R_oeis_a065406_R1_H1_R1
