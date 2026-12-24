import OMAStatements.S_mo_207604

namespace OMA.S_mo_207604.Sol5

def c0 : Equiv.Perm (Fin 5) := ⟨![1,2,3,4,0], ![4,0,1,2,3], by decide, by decide⟩
def c1 : Equiv.Perm (Fin 5) := ⟨![3,2,4,1,0], ![4,3,1,0,2], by decide, by decide⟩

def cc (n : ℤ) : Equiv.Perm (Fin 5) := if n % 2 = 0 then c0 else c1
def aa (n : ℤ) : Equiv.Perm (Fin 5) := if n % 2 = 0 then c0⁻¹ * c1 * c0 else c1⁻¹ * c0 * c1
def bb (n : ℤ) : Equiv.Perm (Fin 5) := if n % 2 = 0 then c1 * c0 else c0 * c1

theorem rel : FoxArtinRelations aa bb cc := by
  intro n
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    simp only [aa, bb, cc, h, h']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · have h' : (n + 1) % 2 = 0 := by omega
    simp only [aa, bb, cc, h, h']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem part2 : ∃ a b c : ℤ → Equiv.Perm (Fin 5), FoxArtinRelations a b c ∧
      c 0 * c 1 ≠ c 1 * c 0 ∧ ∀ n, orderOf (c n) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨aa, bb, cc, rel, ?_, ?_⟩
  · simp only [cc]
    decide
  · intro n
    unfold cc
    split_ifs
    · exact orderOf_eq_prime (by decide) (by decide)
    · exact orderOf_eq_prime (by decide) (by decide)

end OMA.S_mo_207604.Sol5

open OMA.S_mo_207604.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_207604.main := by
  refine ⟨?_, part2⟩
  intro h
  obtain ⟨a, b, c, hr, hne, _⟩ := part2
  exact hne (h _ a b c hr)
