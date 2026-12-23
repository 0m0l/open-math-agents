import OMAStatements.S_mo_417010
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MvPowerSeries OMA.S_mo_417010

private def V (n : ℕ) (f : Series) : Prop := ∀ d : Fin 2 →₀ ℕ, d 1 < n → coeff d f = 0

private lemma vm {n : ℕ} {f : Series} (hf : V n f) (g : Series) : V n (g * f) := fun d hd => by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
  have := congrArg (fun a : Fin 2 →₀ ℕ => a 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
  rw [Finsupp.add_apply] at this; rw [hf p.2 (by omega), mul_zero]

private lemma vs {n : ℕ} {f : Series} (hf : V n f) : V (n + 1) (Z * f) := fun d hd => by
  change coeff d (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) * f) = 0
  rw [coeff_monomial_mul]; split
  next hle =>
    have := by simpa using hle (1 : Fin 2)
    rw [hf, mul_zero]; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega
  next => rfl

private lemma vd {n : ℕ} {f : Series} (hf : V n f) : V n (pderiv ℚ 0 f) := fun d hd => by
  rw [coeff_pderiv, hf, zero_mul]; simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hd

private noncomputable def T (f : Series) : Series := 2 * Z ^ 3 * pderiv ℚ 1 f

private lemma vT {n : ℕ} {f : Series} (hf : V n f) : V n (T f) := by
  cases n with
  | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
  | succ n =>
    have hd : V n (pderiv ℚ 1 f) := fun d h => by
      rw [coeff_pderiv, hf, zero_mul]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hh := vm (vs (vs (vs hd))) (2 : Series)
    rw [show T f = 2 * (Z * (Z * (Z * pderiv ℚ 1 f))) by unfold T; ring]; exact fun d h => hh d (by omega)

private lemma zf (A f : Series) (F : Series → Series) (hF : ∀ n, V n f → V n (F f)) (h : f = Z * (A * f + F f)) : f = 0 := by
  have hv (n : ℕ) : V n f := by
    induction n with
    | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      have hh := vs (show V n (A * f + F f) from fun d hd => by rw [map_add, vm ih A d hd, hF n ih d hd, add_zero])
      exact fun d hd => (congrArg (coeff d) h).trans (hh d hd)
  ext d; rw [map_zero]; exact hv (d 1 + 1) d (Nat.lt_succ_self _)

private lemma dU : pderiv ℚ 0 U = 1 := pderiv_X_self
private lemma dZ : pderiv ℚ 0 Z = 0 := pderiv_X_of_ne (by decide)
private lemma TU : T U = 0 := by unfold T U; rw [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
private lemma TZ : T Z = 2 * Z ^ 3 := by unfold T; rw [show pderiv ℚ 1 Z = 1 from pderiv_X_self, mul_one]
private lemma Tm (f g : Series) : T (f * g) = f * T g + g * T f := by simp only [T, Derivation.leibniz, smul_eq_mul]; ring
private lemma Ta (f g : Series) : T (f + g) = T f + T g := by simp [T, mul_add]
private lemma Ts (f g : Series) : T (f - g) = T f - T g := by simp [T, mul_sub]

private lemma dT (f : Series) : pderiv ℚ 0 (T f) = T (pderiv ℚ 0 f) := by
  have pc (g : Series) : pderiv ℚ 0 (pderiv ℚ 1 g) = pderiv ℚ 1 (pderiv ℚ 0 g) := by
    ext d; simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
    rw [add_right_comm d (Finsupp.single (0 : Fin 2) 1) (Finsupp.single 1 1)]; ring
  have h2 : pderiv ℚ 0 (2 : Series) = 0 := by simpa using (pderiv ℚ (0 : Fin 2)).map_natCast 2
  simp [T, smul_eq_mul, h2, dZ, pc]

theorem OMA.solution : type_of% @OMA.S_mo_417010.main := fun L₁ L₂ h₁ h₂ => by
  let D := pderiv ℚ (0 : Fin 2)
  have h₂' : L₂ = U * Z + Z ^ 2 + Z * L₂ ^ 2 + Z * T L₂ := by unfold T; linear_combination h₂
  have hD : D L₂ = Z + 2 * Z * L₂ * D L₂ + Z * T (D L₂) := by
    have h := congrArg D h₂'; dsimp only [D] at h ⊢
    simp only [map_add, pow_two, Derivation.leibniz, smul_eq_mul, dU, dZ, dT, mul_zero, mul_one, add_zero, zero_add] at h
    linear_combination h
  have hT : Z + T L₂ = Z + 2 * Z * L₂ * (Z + T L₂) + Z * T (Z + T L₂) := by
    have h := congrArg T h₂'; simp only [Ta, pow_two, Tm, TU, TZ, mul_zero, add_zero] at h
    rw [Ta, TZ]; linear_combination h - 2 * Z ^ 2 * h₂'
  have hrel : D L₂ = Z + T L₂ := sub_eq_zero.mp (zf (2 * L₂) _ T (fun _ => vT) (by rw [Ts]; linear_combination hD - hT))
  have h₂'' : L₂ = U * Z + Z * L₂ ^ 2 + Z * D L₂ := by rw [hrel]; linear_combination h₂'
  exact sub_eq_zero.mp (zf (L₁ + L₂) _ D (fun _ => vd) (by rw [map_sub]; change L₁ = _ + _ + _ * D L₁ at h₁; linear_combination h₁ - h₂''))
