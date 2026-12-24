import OMAStatements.S_oeis_a389476
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Problem: A389476: G.f. A(x) satisfies: A( x - A(x)^2/(1 - A(x))^2 ) = x.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Work modulo 2: a = A mod 2 and w = u mod 2 (u the inner series) satisfy a(w) = x and
(1 - a)^2 w = (1 - a)^2 x - a^2. Mathlib's compositional inverse (`substInvOfIsUnit`) gives w(a) = x
too. With S = x^2 w^2 - x - w - w^2 and G = a^2 x^2 - a - x - x^2 we have S(a) = G and, in
characteristic 2, (1 - a)^4 S = G^2. F0 (coefficient 1 exactly at the terms of A027383) satisfies
x^2 F0^2 + F0 = x + x^2, so G = x^2 D^2 - D for D = a - F0. If x^m divides D then x^(2m) divides
G^2, hence S, hence S(a) = G, hence D; as x divides D, D = 0. Squares in characteristic 2 are read
off coefficientwise through truncation and the polynomial Frobenius (`ZMod.expand_card`). -/

namespace OMA.P_oeis_a389476

open OMA.S_oeis_a389476 PowerSeries

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  rw [sq, coeff_mul_eq_coeff_trunc_mul_trunc _ _ n.lt_succ_self, ← Polynomial.coe_mul,
    Polynomial.coeff_coe, ← sq, ← ZMod.expand_card, Polynomial.coeff_expand two_pos, coeff_trunc]
  simp [even_iff_two_dvd, Nat.div_le_self]

private def isA027383 (n : ℕ) : Prop :=
  ∃ m : ℕ, n = 3 * 2 ^ m - 2 ∨ n = 4 * 2 ^ m - 2

open Classical in
private noncomputable def F0 : PowerSeries (ZMod 2) :=
  mk fun n => if isA027383 n then 1 else 0

open Classical in
private lemma coeff_F0 (n : ℕ) : coeff n F0 = if isA027383 n then 1 else 0 := by
  simp [F0]

private lemma nt0 : ¬ isA027383 0 := by
  rintro ⟨m, h⟩; have := Nat.two_pow_pos m; omega

private lemma nt_even (k : ℕ) : isA027383 (2 * (k + 1) + 1 + 1) ↔ isA027383 (k + 1) :=
  ⟨fun ⟨m, h⟩ => ⟨m - 1, by cases m <;> simp [pow_succ] at h ⊢; omega⟩,
    fun ⟨m, h⟩ => ⟨m + 1, by rw [pow_succ]; omega⟩⟩

private lemma F0_const : constantCoeff F0 = 0 := by simp [F0, nt0]

private lemma F0_quad :
    (X : PowerSeries (ZMod 2)) ^ 2 * F0 ^ 2 + F0 = X + X ^ 2 := by
  classical
  ext (_ | _ | n) <;> simp [coeff_X_pow_mul', coeff_sq_zmod2, coeff_F0, coeff_X, coeff_X_pow, F0_const]
  · exact ⟨0, Or.inl rfl⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [nt0]; exact ⟨0, Or.inr rfl⟩
    · simp [nt_even]; split_ifs <;> rfl
  · simp; rintro ⟨_ | m, h⟩ <;> simp [pow_succ] at h; omega

private lemma mod2_unique {a w : PowerSeries (ZMod 2)} (ha0 : constantCoeff a = 0)
    (hI : IsUnit (coeff 1 a)) (R : (1 - a) ^ 2 * w = (1 - a) ^ 2 * X - a ^ 2)
    (hsub : subst w a = X) : a = F0 := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := (map_ofNat C 2).symm.trans (map_zero C)
  have ha := HasSubst.of_constantCoeff_zero ha0
  have hw := HasSubst.of_constantCoeff_zero
    (show constantCoeff w = 0 by simpa [ha0] using congrArg constantCoeff R)
  have hQ := subst_substInvOfIsUnit_left a ha0 hI
  have e := subst_comp_subst_apply ha hw (a.substInvOfIsUnit hI)
  rw [hQ, hsub, subst_X hw, X_subst] at e
  have hSa : subst a (X ^ 2 * w ^ 2 - X - w - w ^ 2) = a ^ 2 * X ^ 2 - a - X - X ^ 2 := by
    simp only [subst_sub ha, subst_mul ha, subst_pow ha, subst_X ha, e, hQ]
  have := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have key : (1 - a) ^ 4 * (X ^ 2 * w ^ 2 - X - w - w ^ 2) = (a ^ 2 * X ^ 2 - a - X - X ^ 2) ^ 2 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      ((X ^ 2 - 1) * ((1 - a) ^ 2 * (w + X) - a ^ 2) - (1 - a) ^ 2) * R
  have hGD : a ^ 2 * X ^ 2 - a - X - X ^ 2 = X ^ 2 * (a - F0) ^ 2 - (a - F0) := by
    linear_combination (a * X ^ 2 * F0 - X ^ 2 - X) * h2 - F0_quad
  rw [hGD] at key hSa
  have hU : IsUnit ((1 - a) ^ 4) := isUnit_iff_constantCoeff.2 (by simp [ha0])
  rw [← sub_eq_zero]
  have : ∀ k, X ^ 2 ^ k ∣ a - F0 := by
    intro k
    induction k with
    | zero => simp [X_dvd_iff, ha0, F0_const]
    | succ k ih =>
      have h3 := pow_dvd_pow_of_dvd (dvd_sub ((dvd_pow ih two_ne_zero).mul_left (X ^ 2)) ih) 2
      rw [← key, hU.dvd_mul_left] at h3
      obtain ⟨K, hK⟩ := h3
      have h4 : (X ^ 2 ^ k) ^ 2 ∣ X ^ 2 * (a - F0) ^ 2 - (a - F0) := by
        rw [← hSa, hK]
        simp only [subst_mul ha, subst_pow ha, subst_X ha]
        exact (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (X_dvd_iff.2 ha0) _) 2).mul_right _
      rw [pow_succ, pow_mul]
      exact (dvd_sub_right ((pow_dvd_pow_of_dvd ih 2).mul_left _)).1 h4
  ext n
  simpa using X_pow_dvd_iff.1 (this n) n Nat.lt_two_pow_self

private theorem prove_main : type_of% @OMA.S_oeis_a389476.main := by
  intro A hA0 hA1 hEq n _
  let φ := map (Int.castRingHom (ZMod 2))
  let u := X - A ^ 2 * Ring.inverse ((1 - A) ^ 2)
  have hu0 : constantCoeff u = 0 := by simp [u, hA0]
  have h := map_subst (h := Int.castRingHom (ZMod 2)) (HasSubst.of_constantCoeff_zero hu0) A
  rw [hEq] at h
  have hc := congrArg (coeff n) (mod2_unique (a := φ A) (w := φ u)
    (by simp [φ, ← coeff_zero_eq_constantCoeff_apply, hA0]) (by simp [φ, hA1])
    (by simpa [φ] using congrArg φ (show (1 - A) ^ 2 * u = (1 - A) ^ 2 * X - A ^ 2 by
      simp only [u]; linear_combination -A ^ 2 * Ring.mul_inverse_cancel ((1 - A) ^ 2)
        (isUnit_iff_constantCoeff.2 (by simp [hA0])))) (h.symm.trans (map_X _)))
  simp [φ, coeff_F0] at hc
  rw [← ZMod.intCast_eq_one_iff_odd, hc]
  split_ifs with h <;> simp_all [isA027383]

end OMA.P_oeis_a389476

theorem OMA.solution : type_of% @OMA.S_oeis_a389476.main :=
  OMA.P_oeis_a389476.prove_main
