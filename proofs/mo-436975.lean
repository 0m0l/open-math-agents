import OMAStatements.S_mo_436975

section
open Polynomial
theorem OMA.coeff_vanish_iff_rootMultiplicity_ge {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) (k : ℕ) :
    (∀ j < k, p.coeff j = 0) ↔ k ≤ p.rootMultiplicity 0 := by
  rw [← Polynomial.X_pow_dvd_iff]
  rw [Polynomial.le_rootMultiplicity_iff hp]
  simp
end

open Polynomial

theorem mult_prod_complex {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    rootMultiplicity 0 (∏ i ∈ s, (X - C (v i : ℂ))) = (s.filter fun i => v i = 0).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)), ih, rootMultiplicity_X_sub_C]
    by_cases h : v a = 0 <;> simp [h, Finset.filter_insert, ha, eq_comm, Nat.add_comm]

theorem core_bridge (n : ℕ) (v : Fin n → ℝ) :
    rootMultiplicity 0 (∏ i, (X - C (v i : ℂ))) = Fintype.card {i // v i = 0} := by
  rw [mult_prod_complex, Fintype.card_subtype]

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  rw [OMA.coeff_vanish_iff_rootMultiplicity_ge A.charpoly_monic.ne_zero, hA.rank_eq_card_non_zero_eigs, hA.charpoly_eq]
  change _ ↔ n - r ≤ rootMultiplicity 0 (∏ i, (X - C (hA.eigenvalues i : ℂ)))
  rw [core_bridge n hA.eigenvalues, Fintype.card_subtype_compl (fun i => hA.eigenvalues i = 0), Fintype.card_fin]
  omega
