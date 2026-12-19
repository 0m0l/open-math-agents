import OMAReductions.R_oeis_a008848_R1

/-! For a prime p the divisor sum of p squared lies strictly
between adjacent squares. Thus a nontrivial two-step chain
must have increasing composite square roots at its first two stages. -/
namespace OMA.R_oeis_a008848_R1_H3_R1

open ArithmeticFunction
open OMA.S_oeis_a008848

theorem prime_square_excluded {p : ℕ} (prime : p.Prime) : ¬IsTerm (p^2) := by
  intro term
  obtain ⟨y,eq⟩ := term.2.2
  have sigma : sigma 1 (p^2)=p^2+p+1 := by
    rw [sigma_one_apply_prime_pow prime]
    simp [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc]
  rw [sigma] at eq
  have pp := prime.pos
  by_cases le : y≤p
  · have yy := Nat.pow_le_pow_left le 2
    rw [pow_two] at yy
    omega
  · have yy := Nat.pow_le_pow_left (by omega : p+1≤y) 2
    rw [pow_two, pow_two] at yy
    nlinarith

private theorem sigma_increases {x : ℕ} (large : 1<x) : x<sigma 1 x := by
  have set : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · rw [Finset.mem_singleton.mp h]
      exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  have subset := Finset.sum_le_sum_of_subset_of_nonneg set
    (fun i _ _ => Nat.zero_le i)
  have notMem : 1 ∉ ({x} : Finset ℕ) := by simp [show 1≠x by omega]
  rw [Finset.sum_insert notMem,Finset.sum_singleton,← sigma_one_apply] at subset
  omega

private def ChainRoots (a b : ℕ) : Prop :=
  2≤a ∧ a<b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ sigma 1 (a^2)=b^2

theorem composite_roots {x : ℕ} (hx : IsTerm x) (hy : IsTerm (sigma 1 x)) (large : 1<x) :
    ∃ a b : ℕ, ChainRoots a b ∧ x=a^2 ∧ sigma 1 x=b^2 := by
  obtain ⟨a,sa⟩ := hx.2.1
  obtain ⟨b,sb⟩ := hy.2.1
  have eqA : x=a^2 := by simpa [pow_two] using sa
  have eqB : sigma 1 x=b^2 := by simpa [pow_two] using sb
  have aLarge : 2≤a := by
    by_contra! h
    interval_cases a <;> simp_all
  have gt := sigma_increases large
  have ordered : a<b := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    rw [←eqA,←eqB] at le
    omega
  have noA : ¬a.Prime := fun prime => prime_square_excluded prime (eqA ▸ hx)
  have noB : ¬b.Prime := fun prime => prime_square_excluded prime (eqB ▸ hy)
  exact ⟨a,b,⟨aLarge,ordered,noA,noB,eqA ▸ eqB⟩,eqA,eqB⟩

def H1 : Prop := ∀ a b : ℕ, ChainRoots a b → Even a → ¬ IsSquare (sigma 1 (b^2))
def H2 : Prop := ∀ a b : ℕ, ChainRoots a b → Odd a → ¬ IsSquare (sigma 1 (b^2))

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1.H3 := by
  intro even odd x h
  obtain ⟨hx,hy⟩ := h
  by_cases eq : x=1
  · exact Set.mem_singleton_iff.mpr eq
  have large : 1<x := by have h := hx.1; omega
  obtain ⟨a,b,chain,_,hb⟩ := composite_roots hx hy large
  have square : IsSquare (sigma 1 (b^2)) := by rw [←hb]; exact hy.2.2
  rcases Nat.even_or_odd a with h | h
  · exact (even a b chain h square).elim
  · exact (odd a b chain h square).elim

end OMA.R_oeis_a008848_R1_H3_R1
