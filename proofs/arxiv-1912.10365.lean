import OMAStatements.S_arxiv_1912_10365

open OMA.S_arxiv_1912_10365
open Polynomial

namespace OMA.P_arxiv_1912_10365

def z : AdicExponent 2 (2 ^ 1) (X : Polynomial (ZMod 2)).natDegree where
  rep := fun _ => 0
  reduced := by
    intro n
    simp [modulus]
  compatible := by
    intro n
    simp

lemma notNeg (m : ℕ) : ¬ isNegativeInteger z m := by
  rintro ⟨hm, he⟩
  have hn : m < 2 ^ m := m.lt_two_pow_self
  have hh := he m
  change 0 = m % modulus 2 (2 ^ 1) (X : Polynomial (ZMod 2)).natDegree m at hh
  simp [modulus, Nat.mod_eq_of_lt hn] at hh
  omega

end OMA.P_arxiv_1912_10365

open OMA.P_arxiv_1912_10365

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365.main) := by
  intro h
  let s : Fin 3 → AdicExponent 2 (2 ^ 1) (X : Polynomial (ZMod 2)).natDegree :=
    fun _ => z
  have hv : vanishes (X : Polynomial (ZMod 2)) s := by
    intro k
    refine ⟨0, ?_⟩
    intro n hn
    have he : integerValue (X : Polynomial (ZMod 2)) (List.ofFn fun i => (s i).rep n) = 0 := by
      change integerValue (X : Polynomial (ZMod 2)) (List.ofFn fun _ : Fin 3 => 0) = 0
      simp [integerValue, nestedSum, Finset.sum_range_succ]
    rw [he]
    exact dvd_zero _
  have hh := (h (ZMod 2) 2 1 (by decide) (by decide) (by simp [ZMod.card])
    X monic_X irreducible_X 3 (by decide) s).mp hv
  rcases hh with ⟨_, ht⟩ | ⟨hr, _⟩
  · rcases ht with ⟨i, m, hm, _⟩ | ⟨i, j, mi, mj, _, hm, _⟩
    · exact notNeg m hm
    · exact notNeg mi hm
  · omega
