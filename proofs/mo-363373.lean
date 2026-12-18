import OMAStatements.S_mo_363373
import Mathlib

namespace MO363373

open Polynomial

theorem rat_five (A : Matrix (Fin 3) (Fin 3) ℚ) (h : A ^ 5 = 1) : A = 1 := by
  have hint : IsIntegral ℚ A := IsIntegral.of_finite ℚ A
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdegΦ : (cyclotomic 5 ℚ).natDegree = 4 := by
    rw [natDegree_cyclotomic]
    decide
  have hμ0 : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have hdegμ : (minpoly ℚ A).natDegree ≤ 3 := by
    have h1 := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) (Matrix.charpoly_monic A).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim] at h1
    simpa using h1
  have hdvd : minpoly ℚ A ∣ cyclotomic 5 ℚ * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, map_one, h, sub_self]
  have hcop : IsCoprime (minpoly ℚ A) (cyclotomic 5 ℚ) := by
    rw [isCoprime_comm, hirr.coprime_iff_not_dvd]
    intro hd
    have h1 := natDegree_le_of_dvd hd hμ0
    omega
  have h1 : minpoly ℚ A ∣ X - 1 := hcop.dvd_of_dvd_mul_left hdvd
  have h2 : aeval A (X - 1 : ℚ[X]) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero h1 (minpoly.aeval ℚ A)
  rw [map_sub, aeval_X, map_one] at h2
  exact sub_eq_zero.mp h2

end MO363373

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  have hmem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  obtain ⟨g, hgdef⟩ : ∃ g : alternatingGroup (Fin 5), g = ⟨finRotate 5, hmem⟩ := ⟨_, rfl⟩
  have hg5 : g ^ 5 = 1 := by
    rw [hgdef]
    apply Subtype.ext
    show (finRotate 5 : Equiv.Perm (Fin 5)) ^ 5 = 1
    decide
  have hg1 : g ≠ 1 := by
    rw [hgdef]
    intro h
    have h2 := congrArg Subtype.val h
    have hne : (finRotate 5 : Equiv.Perm (Fin 5)) ≠ 1 := by decide
    exact hne h2
  have hM5 : ((f g : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) ^ 5 = 1 := by
    have h1 : (f g) ^ 5 = 1 := by rw [← map_pow, hg5, map_one]
    have h2 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 3) ℤ =>
      (u : Matrix (Fin 3) (Fin 3) ℤ)) h1
    simpa using h2
  have hq : ((Int.castRingHom ℚ).mapMatrix
      ((f g : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) = 1 := by
    apply MO363373.rat_five
    rw [← map_pow, hM5, map_one]
  have hM1 : ((f g : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
    ext i j
    have h3 := congrFun (congrFun hq i) j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, eq_intCast] at h3
    rw [Matrix.one_apply]
    split_ifs at h3 ⊢ with hij
    · exact_mod_cast h3
    · exact_mod_cast h3
  have hfg : f g = 1 := Units.ext hM1
  exact hg1 (hf (hfg.trans (map_one f).symm))
