import OMAStatements.S_mo_20814
import Mathlib

namespace MO20814L

open Matrix

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma det2 (X : SL2) : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by
  have h := X.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma mem_center_of (X : SL2) (h01 : X 0 1 = 0) (h10 : X 1 0 = 0) (h : X 0 0 = X 1 1)
    (hs : X 0 0 ^ 2 = 1) : X ∈ Subgroup.center SL2 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨X 0 0, by simpa using hs, ?_⟩
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h]

lemma center_scalar (Y : SL2) (h : Y ∈ Subgroup.center SL2) :
    ∃ r : ℤ, Y 0 0 = r ∧ Y 1 1 = r ∧ Y 0 1 = 0 ∧ Y 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, _, hr⟩ := h
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply]; simp
  · rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply]; simp
  · rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply]; simp
  · rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply]; simp

lemma trace_zero (X : SL2) (h1 : X ∉ Subgroup.center SL2) (h2 : X ^ 2 ∈ Subgroup.center SL2) :
    X 0 0 + X 1 1 = 0 := by
  obtain ⟨r, e00, e11, e01, e10⟩ := center_scalar _ h2
  have hd := det2 X
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, pow_two, Matrix.mul_apply, Fin.sum_univ_two] at e00 e11 e01 e10
  by_contra ht
  have b0 : X 0 1 = 0 := by
    have : X 0 1 * (X 0 0 + X 1 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht
  have c0 : X 1 0 = 0 := by
    have : X 1 0 * (X 0 0 + X 1 1) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht
  rw [b0, c0] at hd
  have hu : X 0 0 * X 1 1 = 1 := by linarith
  have hu' := Int.eq_one_or_neg_one_of_mul_eq_one hu
  have hv := Int.eq_one_or_neg_one_of_mul_eq_one' hu
  apply h1
  apply mem_center_of X b0 c0
  · rcases hv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · rcases hu' with h | h <;> rw [h] <;> norm_num

lemma trace_sq (X : SL2) (h1 : X ∉ Subgroup.center SL2) (h3 : X ^ 3 ∈ Subgroup.center SL2) :
    (X 0 0 + X 1 1) ^ 2 = 1 := by
  obtain ⟨r, e00, e11, e01, e10⟩ := center_scalar _ h3
  have hd := det2 X
  simp only [pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at e00 e11 e01 e10
  by_contra ht
  have ht' : (X 0 0 + X 1 1) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have b0 : X 0 1 = 0 := by
    have : X 0 1 * ((X 0 0 + X 1 1) ^ 2 - 1) = 0 := by linear_combination e01 + (X 0 1) * hd
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht'
  have c0 : X 1 0 = 0 := by
    have : X 1 0 * ((X 0 0 + X 1 1) ^ 2 - 1) = 0 := by linear_combination e10 + (X 1 0) * hd
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht'
  rw [b0, c0] at hd e00 e11
  have hu : X 0 0 * X 1 1 = 1 := by linarith
  have hv := Int.eq_one_or_neg_one_of_mul_eq_one' hu
  apply h1
  apply mem_center_of X b0 c0
  · rcases hv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · rcases hv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> norm_num

lemma final (A C : SL2) (hA : A 0 0 + A 1 1 = 0) (hAC : (A * C) 0 0 + (A * C) 1 1 = 0)
    (hC : (C 0 0 + C 1 1) ^ 2 = 1) : False := by
  have dA := det2 A
  have dC := det2 C
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hAC
  have hd : A 1 1 = - A 0 0 := by linarith
  rw [hd] at dA hAC
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set p := C 0 0
  set q := C 0 1
  set r := C 1 0
  set s := C 1 1
  have key : (b * r - c * q) ^ 2 + 3 + (p - s) ^ 2 + 3 * a ^ 2 = 0 := by
    linear_combination (a*p + b*r + c*q - a*s - 2*a*(p-s)) * hAC + 4*q*r * dA - 4*(a^2+1) * dC + (a^2+1) * hC
  nlinarith [sq_nonneg (b * r - c * q), sq_nonneg (p - s), sq_nonneg a]

end MO20814L

open MO20814L in
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  have lift : ∀ x : Equiv.Perm (Fin 3), ∃ X : SL2, f x = (QuotientGroup.mk X) :=
    fun x => (QuotientGroup.mk_surjective (f x)).imp fun _ h => h.symm
  have notc : ∀ x X, f x = (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) →
      x ≠ 1 → X ∉ Subgroup.center SL2 := by
    intro x X hx hne hX
    apply hne
    apply hf
    rw [hx, map_one]
    exact (QuotientGroup.eq_one_iff X).mpr hX
  have powc : ∀ x X (n : ℕ),
      f x = (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) →
      x ^ n = 1 → X ^ n ∈ Subgroup.center SL2 := by
    intro x X n hx hn
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx, ← map_pow, hn, map_one]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  obtain ⟨A, hA⟩ := lift σ
  obtain ⟨C, hC⟩ := lift τ
  have hAC : f (σ * τ) = (QuotientGroup.mk (A * C) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) := by
    rw [map_mul, hA, hC, QuotientGroup.mk_mul]
  have t1 := trace_zero A (notc σ A hA (by decide)) (powc σ A 2 hA (by decide))
  have t2 := trace_zero (A * C) (notc _ _ hAC (by decide)) (powc _ _ 2 hAC (by decide))
  have t3 := trace_sq C (notc τ C hC (by decide)) (powc τ C 3 hC (by decide))
  exact final A C t1 t2 t3
