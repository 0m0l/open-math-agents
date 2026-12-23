import OMAReductions.R_oeis_a386850_R1
open Polynomial

theorem a386850_two_ne : (algebraMap ℤ (ZMod 3)) 2 ≠ 0 := by decide

theorem OMA.solution : OMA.R_oeis_a386850_R1.H1 := by
  intro n h1 h2
  obtain rfl : n = 2 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨3, Nat.prime_three, by norm_num, by norm_num, ?_⟩
  have hP : OMA.S_oeis_a386850.P 2 = C 2 * X + C 1 := by
    unfold OMA.S_oeis_a386850.P
    rw [show Finset.Icc 1 2 = {1, 2} from rfl]
    simp [Nat.factorial]
  rw [hP]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_C]
  exact Polynomial.degree_linear a386850_two_ne
