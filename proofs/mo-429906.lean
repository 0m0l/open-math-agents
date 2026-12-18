import OMAStatements.S_mo_429906

open OMA.S_mo_429906
open PowerSeries

namespace OMA.P_mo_429906

noncomputable def B : ℚ⟦X⟧ := PowerSeries.mk fun m : ℕ => (-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)
noncomputable def E : ℚ⟦X⟧ := exp ℚ
noncomputable def T : ℚ⟦X⟧ := toddSeries

lemma B0 : constantCoeff B = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [B, coeff_mk]

lemma TB : T * B = 1 := by
  exact PowerSeries.inv_mul_cancel B (by rw [B0]; norm_num)

lemma T0 : constantCoeff T = 1 := by
  change constantCoeff B⁻¹ = 1
  rw [constantCoeff_inv, B0, inv_one]

lemma XB : X * B = 1 - rescale (-1 : ℚ) E := by
  ext m
  cases m with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_zero_one, coeff_rescale, E, coeff_exp]
    norm_num
  | succ m =>
    rw [coeff_succ_X_mul, map_sub, coeff_rescale, E, coeff_exp]
    simp [B, coeff_mk, pow_succ, coeff_one]
    ring

lemma rel : T * (E - 1) = X * E := by
  have h : E * rescale (-1 : ℚ) E = 1 := by
    simpa [E] using (exp_mul_exp_eq_exp_add (1 : ℚ) (-1 : ℚ))
  calc
    T * (E - 1) = T * (E * (1 - rescale (-1 : ℚ) E)) := by
      rw [show E * (1 - rescale (-1 : ℚ) E) = E - 1 by rw [mul_sub, mul_one, h]]
    _ = T * (E * (X * B)) := by rw [XB]
    _ = (T * B) * (X * E) := by ring
    _ = X * E := by rw [TB, one_mul]

lemma dE : derivative ℚ E = E := derivative_exp ℚ

lemma drel : X * E * derivative ℚ T = E * T - T ^ 2 := by
  have h := congrArg (derivative ℚ) rel
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, dE,
    sub_zero, derivative_X, smul_eq_mul, mul_one] at h
  calc
    X * E * derivative ℚ T = T * (E - 1) * derivative ℚ T := by rw [rel]
    _ = T * (X * E + E - T * E) := by
      rw [mul_assoc]
      congr 1
      linear_combination h
    _ = E * T - T ^ 2 := by
      rw [← rel]
      ring

lemma coeff_nat_mul (m j : ℕ) (f : ℚ⟦X⟧) :
    coeff m ((j : ℚ⟦X⟧) * f) = (j : ℚ) * coeff m f := by
  rw [← map_natCast (C (R := ℚ)), coeff_C_mul]

lemma rec (k n : ℕ) :
    (k + 1 : ℚ) * coeff (k + 1) (T ^ (k + 2) * E ^ n) =
      (n + 1 : ℚ) * coeff k (T ^ (k + 1) * E ^ (n + 1)) := by
  let F := T ^ (k + 1) * E ^ (n + 1)
  let G := T ^ (k + 2) * E ^ n
  have h : X * derivative ℚ F =
      ((k + 1 : ℕ) : ℚ⟦X⟧) * F - ((k + 1 : ℕ) : ℚ⟦X⟧) * G +
      ((n + 1 : ℕ) : ℚ⟦X⟧) * (X * F) := by
    dsimp [F, G]
    rw [Derivation.leibniz, derivative_pow, derivative_pow, dE]
    simp only [smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    linear_combination ((k + 1 : ℕ) : ℚ⟦X⟧) * T ^ k * E ^ n * drel
  have hc := congrArg (coeff (k + 1)) h
  rw [coeff_succ_X_mul, coeff_derivative, map_add, map_sub, coeff_nat_mul,
    coeff_nat_mul, coeff_nat_mul, coeff_succ_X_mul] at hc
  push_cast at hc
  dsimp [F, G] at hc
  linear_combination hc

lemma idx (k n : ℕ) :
    coeff k (T ^ (k + 1) * E ^ n) = (Nat.choose (n + k) k : ℚ) := by
  induction k generalizing n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, T0, E, constantCoeff_exp]
  | succ k ih =>
    have h := rec k n
    rw [ih] at h
    have hn := Nat.choose_succ_right_eq (n + k + 1) k
    have hs : n + k + 1 - k = n + 1 := by omega
    rw [hs] at hn
    have hn' : ((Nat.choose (n + k + 1) (k + 1) : ℕ) : ℚ) * (k + 1) =
        (Nat.choose (n + k + 1) k : ℚ) * (n + 1) := by exact_mod_cast hn
    have hnk : n + 1 + k = n + k + 1 := by omega
    rw [hnk] at h
    apply mul_left_cancel₀ (by positivity : (k + 1 : ℚ) ≠ 0)
    linear_combination h - hn'

lemma dim (k n : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℚ n) =
      Nat.choose (n + k) k := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let e : Sym (Fin (k + 1)) n ≃ {d : Fin (k + 1) →₀ ℕ // d.degree = n} :=
    Sym.equivNatSum _ _
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ)
    {d : Fin (k + 1) →₀ ℕ | d.degree = n}).finrank_eq,
    Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne]
  change Nat.card {d : Fin (k + 1) →₀ ℕ // d.degree = n} = _
  rw [← Nat.card_congr e, Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h : k + 1 + n - 1 = n + k := by omega
  rw [h, Nat.choose_symm_of_eq_add (a := n) (b := k) rfl]

end OMA.P_mo_429906

open OMA.P_mo_429906

theorem OMA.solution : type_of% @OMA.S_mo_429906.main := by
  intro k n
  constructor
  · rw [← exp_pow_eq_rescale_exp]
    exact idx k n
  · exact dim k n
