import OMAStatements.S_mo_362613
import Mathlib

namespace OMA.P_mo_362613
open OMA.S_mo_362613

theorem ext' {M N : Mat2} (h1 : M.a = N.a) (h2 : M.b = N.b) (h3 : M.c = N.c) (h4 : M.d = N.d) :
    M = N := by
  cases M; cases N; simp_all

def toM (M : Mat2) : Matrix (Fin 2) (Fin 2) ℚ := !![M.a, M.b; M.c, M.d]

theorem toM_mul (M N : Mat2) : toM (Mat2.mul M N) = toM M * toM N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, Mat2.mul, Matrix.mul_apply]

theorem toM_inj {M N : Mat2} (h : toM M = toM N) : M = N := by
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  have h3 := congrFun (congrFun h 1) 0
  have h4 := congrFun (congrFun h 1) 1
  simp [toM] at h1 h2 h3 h4
  exact ext' h1 h2 h3 h4

theorem toM_id : toM Mat2.id = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, Mat2.id]

theorem toM_zero : toM Mat2.zero = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, Mat2.zero]

theorem part3 (Θ : Mat2) (hw : HasHodgeTateSenWeights Θ 1) : IsHodgeTate Θ ↔ Θ = Mat2.zero := by
  constructor
  · rintro ⟨P, Q, w₁, w₂, hPQ, hQP, hD⟩
    have hPQ' := congrArg toM hPQ
    have hD' := congrArg toM hD
    rw [toM_mul, toM_id] at hPQ'
    rw [toM_mul, toM_mul] at hD'
    have htr : Matrix.trace (toM Q * toM Θ * toM P) = Θ.trace := by
      rw [Matrix.trace_mul_cycle, hPQ', one_mul]
      simp [toM, Matrix.trace, Mat2.trace]
    have hdet : Matrix.det (toM Q * toM Θ * toM P) = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      have : Matrix.det (toM Θ) = Θ.det := by simp [toM, Matrix.det_fin_two, Mat2.det]
      rw [this, hw.2]; ring
    rw [hD'] at htr hdet
    simp only [toM, Mat2.diag, Matrix.trace_fin_two_of, Matrix.det_fin_two_of, hw.1] at htr hdet
    have e1 : (w₁ : ℚ) + w₂ = 0 := by push_cast at htr; linarith
    have e2 : (w₁ : ℚ) * w₂ = 0 := by linarith
    have hw2 : (w₂ : ℚ) = 0 := by nlinarith
    have hw1 : (w₁ : ℚ) = 0 := by linarith
    have hz : toM Q * toM Θ * toM P = 0 := by
      rw [hD']; ext i j; fin_cases i <;> fin_cases j <;> simp [toM, Mat2.diag, hw1, hw2]
    apply toM_inj
    rw [toM_zero]
    calc toM Θ = (toM P * toM Q) * toM Θ * (toM P * toM Q) := by rw [hPQ']; simp
      _ = toM P * (toM Q * toM Θ * toM P) * toM Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  · rintro rfl
    refine ⟨Mat2.id, Mat2.id, 0, 0, ?_, ?_, ?_⟩ <;>
      apply ext' <;> simp [Mat2.mul, Mat2.id, Mat2.zero, Mat2.diag]

theorem powI (Θ : Mat2) (h1 : Θ.a + Θ.d = 0) (h2 : Θ.a * Θ.d - Θ.b * Θ.c = 0) (m : Nat) :
    Mat2.pow (Mat2.add Mat2.id Θ) m = ⟨1 + m * Θ.a, m * Θ.b, m * Θ.c, 1 + m * Θ.d⟩ := by
  induction m with
  | zero => apply ext' <;> simp [Mat2.pow, Mat2.id]
  | succ m ih =>
    rw [Mat2.pow, ih]
    apply ext' <;> simp only [Mat2.mul, Mat2.add, Mat2.id] <;> push_cast
    · linear_combination (-(m : ℚ)) * h2 + (m : ℚ) * Θ.a * h1
    · linear_combination (m : ℚ) * Θ.b * h1
    · linear_combination (m : ℚ) * Θ.c * h1
    · linear_combination (-(m : ℚ)) * h2 + (m : ℚ) * Θ.d * h1

end OMA.P_mo_362613

open OMA.S_mo_362613 OMA.P_mo_362613 in
/-- Distinct weights 0, k-1: explicit eigenvector change of basis diagonalises; in weight 1 the
operator is nilpotent, trace/determinant invariance shows Hodge-Tate forces zero, finite
monodromy (I+Θ)^m = I+mΘ forces zero, and the nilpotent Jordan block is a counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  refine ⟨?_, ?_, part3, ?_⟩
  · intro k Θ hk ⟨htr, hdet⟩
    obtain ⟨a, b, c, d⟩ := Θ
    simp only [Mat2.trace, Mat2.det] at htr hdet
    have ht : (k : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) < k := by exact_mod_cast hk
      linarith
    have hkd : ((((k : ℤ) - 1 : ℤ)) : ℚ) = a + d := by push_cast; linarith
    have ht' : a + d ≠ 0 := by rw [htr]; exact ht
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc
        have : a * d = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · subst h
          refine ⟨Mat2.id, Mat2.id, 0, (k : ℤ) - 1, ?_, ?_, ?_⟩ <;> apply ext' <;>
            simp [Mat2.mul, Mat2.id, Mat2.diag] <;> linarith
        · subst h
          refine ⟨Mat2.id, Mat2.id, (k : ℤ) - 1, 0, ?_, ?_, ?_⟩ <;> apply ext' <;>
            simp [Mat2.mul, Mat2.id, Mat2.diag] <;> linarith
      · have : a * d = 0 := by linarith
        refine ⟨⟨-d, a, c, c⟩, ⟨c / (-(c * (a + d))), -a / (-(c * (a + d))),
          -c / (-(c * (a + d))), -d / (-(c * (a + d)))⟩, 0, (k : ℤ) - 1, ?_, ?_, ?_⟩ <;>
          apply ext' <;> simp only [Mat2.mul, Mat2.id, Mat2.diag, hkd] <;> push_cast <;>
          field_simp <;>
          rcases mul_eq_zero.mp this with h | h <;> subst h <;> ring
    · have hc : c = a * d / b := by field_simp; linarith
      subst hc
      refine ⟨⟨b, b, -a, d⟩, ⟨d / (b * (a + d)), -b / (b * (a + d)),
        a / (b * (a + d)), b / (b * (a + d))⟩, 0, (k : ℤ) - 1, ?_, ?_, ?_⟩ <;>
        apply ext' <;> simp only [Mat2.mul, Mat2.id, Mat2.diag, hkd] <;> push_cast <;>
        field_simp <;> ring
  · intro Θ hw ⟨m, hm, hp⟩
    rw [part3 Θ hw]
    obtain ⟨htr, hdet⟩ := hw
    simp only [Mat2.trace, Mat2.det] at htr hdet
    have h1 : Θ.a + Θ.d = 0 := by simpa using htr
    rw [powI Θ h1 hdet] at hp
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Mat2.id, Mat2.mk.injEq] at hp
    obtain ⟨e1, e2, e3, e4⟩ := hp
    apply ext' <;> simp only [Mat2.zero]
    · have : (m : ℚ) * Θ.a = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hm'
    · exact (mul_eq_zero.mp e2).resolve_left hm'
    · exact (mul_eq_zero.mp e3).resolve_left hm'
    · have : (m : ℚ) * Θ.d = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hm'
  · intro h
    have hw : HasHodgeTateSenWeights ⟨0, 1, 0, 0⟩ 1 := by
      constructor <;> simp [Mat2.trace, Mat2.det]
    have := (part3 _ hw).mp (h _ hw ⟨rfl, rfl, rfl⟩)
    simp [Mat2.zero] at this
