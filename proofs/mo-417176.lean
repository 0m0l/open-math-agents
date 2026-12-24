import OMAStatements.S_mo_417176
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

open OMA.S_mo_417176 Matrix
open scoped Kronecker

namespace OMA.P_mo_417176

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem su : IsRealLieSubalgebraSu (IsSu (ι := ι)) := by
  refine ⟨fun _ h => h, by simp [IsSu], ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ⟨by simp [hA.1, hB.1, add_comm], by simp [trace_add, hA.2, hB.2]⟩
  · intro r A hA
    exact ⟨by simp [conjTranspose_smul, Complex.star_def, hA.1],
      by simp [trace_smul, hA.2]⟩
  · intro A B hA hB
    exact ⟨by simp [matComm, conjTranspose_mul, hA.1, hB.1, neg_sub],
      by simp [matComm, trace_sub, trace_mul_comm A B]⟩

theorem diag_eq {A : Matrix ι ι ℂ} (h : IsCartanSu A) : A = diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · simp [diagonal_apply_ne _ hij, h.2 i j hij]

theorem cart_comm (A B : Matrix ι ι ℂ) (hA : IsCartanSu A) (hB : IsCartanSu B) :
    matComm A B = 0 := by
  rw [diag_eq hA, diag_eq hB]
  ext i j
  simp [matComm, diagonal_mul, mul_comm]

theorem partOne :
    IsRealLieSubalgebraSu (IsSu (ι := ι)) ∧ IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) ∧
    (∀ A B : Matrix ι ι ℂ, IsCartanSu A → IsCartanSu B → matComm A B = 0) ∧
    (∀ B : Matrix ι ι ℂ, IsSu B → (∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) →
      IsCartanSu B) ∧ IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  have cartZero : IsCartanSu (0 : Matrix ι ι ℂ) := ⟨su.2.1, by simp⟩
  refine ⟨su, ⟨fun _ h => h.1, cartZero, ?_, ?_, ?_⟩, cart_comm, ?_, ?_⟩
  · exact fun A B hA hB => ⟨su.2.2.1 A B hA.1 hB.1, fun i j h => by simp [hA.2 i j h, hB.2 i j h]⟩
  · exact fun r A hA => ⟨su.2.2.2.1 r A hA.1, fun i j h => by simp [hA.2 i j h]⟩
  · intro A B hA hB
    rw [cart_comm A B hA hB]; exact cartZero
  · intro B hB hc
    refine ⟨hB, fun i j hij => ?_⟩
    let d : ι → ℂ := fun k => (if k = i then Complex.I else 0) - (if k = j then Complex.I else 0)
    have hd : IsCartanSu (diagonal d) := by
      refine ⟨⟨?_, by simp [d, Finset.sum_sub_distrib]⟩, fun a b h => diagonal_apply_ne _ h⟩
      ext a b
      by_cases h : a = b
      · subst b
        by_cases hi : a = i <;> by_cases hj : a = j <;> simp [d, hi, hj, hij, Ne.symm hij]
      · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) (hc _ hd)
    simp [matComm, diagonal_mul, mul_diagonal, d, hij, Ne.symm hij, sub_eq_zero] at h
    have hh : 2 * Complex.I * B i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · refine ⟨?_, by simp [IsSo], ?_, ?_, ?_⟩
    · intro A h
      refine ⟨?_, ?_⟩
      · ext i j
        have hh := congrArg (fun M : Matrix ι ι ℂ => M i j) h.1
        change A j i = -A i j at hh
        simpa [Complex.star_def, Complex.conj_eq_iff_im.2 (h.2 j i)] using hh
      · apply Finset.sum_eq_zero
        intro i _
        have hh := congrArg (fun M : Matrix ι ι ℂ => M i i) h.1
        change A i i = -A i i at hh
        change A i i = 0
        linear_combination hh / 2
    · intro A B hA hB
      exact ⟨by simp [hA.1, hB.1, add_comm], fun i j => by simp [Complex.add_im, hA.2 i j, hB.2 i j]⟩
    · intro r A hA
      exact ⟨by simp [transpose_smul, hA.1],
        fun i j => by simp [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, hA.2 i j]⟩
    · intro A B hA hB
      exact ⟨by simp [matComm, transpose_mul, hA.1, hB.1, neg_sub],
        fun i j => by simp [matComm, mul_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im, hA.2, hB.2]⟩

def shape (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨0, x⟩, ⟨y, z⟩; ⟨-y, z⟩, ⟨0, -x⟩]

theorem shape_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsSu A) :
    A = shape (A 0 0).im (A 0 1).re (A 0 1).im := by
  have h i j := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hA.1
  have ht : A 1 1 = - A 0 0 := by
    have h := hA.2
    rw [trace_fin_two, add_comm, add_eq_zero_iff_eq_neg] at h
    exact h
  have h00 := congrArg Complex.re (h 0 0)
  have h01 := congrArg Complex.re (h 1 0)
  have h02 := congrArg Complex.im (h 1 0)
  simp [Complex.star_def] at h00 h01 h02
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [shape, ht] <;> linarith

set_option maxHeartbeats 1500000 in
theorem partTwo (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsSu A) (hB : IsSu B)
    (hi : ∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0)
    (r s : ℝ) : matComm A B ≠ (r : ℂ) • A + (s : ℂ) • B := by
  have ea := shape_eq A hA
  have eb := shape_eq B hB
  generalize (A 0 0).im = x at ea
  generalize (A 0 1).re = y at ea
  generalize (A 0 1).im = z at ea
  generalize (B 0 0).im = p at eb
  generalize (B 0 1).re = q at eb
  generalize (B 0 1).im = t at eb
  rw [ea, eb] at hi ⊢
  intro h
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
  have hy := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  simp [matComm, shape, mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] at hx hy hz
  have hs : (r*x+s*p)^2 + (r*y+s*q)^2 + (r*z+s*t)^2 = 0 := by
    linear_combination -(r*x+s*p)*hx - (r*y+s*q)*hy - (r*z+s*t)*hz
  have ex : r*x+s*p = 0 := by nlinarith only [hs, sq_nonneg (r*y+s*q), sq_nonneg (r*z+s*t)]
  have ey : r*y+s*q = 0 := by nlinarith only [hs, sq_nonneg (r*x+s*p), sq_nonneg (r*z+s*t)]
  have ez : r*z+s*t = 0 := by nlinarith only [hs, sq_nonneg (r*x+s*p), sq_nonneg (r*y+s*q)]
  have dep (a b : ℝ) (e₁ : a*x+b*p = 0) (e₂ : a*y+b*q = 0) (e₃ : a*z+b*t = 0) :=
    hi a b (by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [shape, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
        linarith only [e₁, e₂, e₃])
  have hp := dep (-p) x (by ring) (by linear_combination (hz + ez) / 2)
    (by linear_combination -(hy + ey) / 2)
  have hq := dep (-q) y (by linear_combination -(hz + ez) / 2) (by ring)
    (by linear_combination (hx + ex) / 2)
  have ht := dep (-t) z (by linear_combination (hy + ey) / 2)
    (by linear_combination -(hx + ex) / 2) (by ring)
  exact one_ne_zero (dep 1 0 (by simp [hp.2]) (by simp [hq.2]) (by simp [ht.2])).1

theorem kron_sub (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C ∧ A ⊗ₖ (C - D) = A ⊗ₖ C - A ⊗ₖ D := by
  constructor <;> ext ⟨i,k⟩ ⟨j,l⟩ <;> simp [sub_mul, mul_sub]

theorem partThree [Nonempty ι] [Nonempty κ] :
    (∀ A : Matrix ι ι ℂ, IsSu A → IsSu (kronLeft (κ := κ) A)) ∧
    (∀ B : Matrix κ κ ℂ, IsSu B → IsSu (kronRight (ι := ι) B)) ∧
    (∀ A B : Matrix ι ι ℂ, kronLeft (κ := κ) (matComm A B) = matComm (kronLeft A) (kronLeft B)) ∧
    (∀ A B : Matrix κ κ ℂ, kronRight (ι := ι) (matComm A B) = matComm (kronRight A) (kronRight B)) ∧
    Function.Injective (kronLeft (ι := ι) (κ := κ)) ∧
    Function.Injective (kronRight (ι := ι) (κ := κ)) ∧
    (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), matComm (kronLeft A) (kronRight B) = 0) ∧
    (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A → IsSu B → kronLeft A = kronRight B → A = 0 ∧ B = 0) ∧
    IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
      ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  let i₀ : ι := Classical.choice inferInstance
  let k₀ : κ := Classical.choice inferInstance
  have lSu (A : Matrix ι ι ℂ) (h : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
    refine ⟨?_, by simp [kronLeft, trace_kronecker, h.2]⟩
    unfold kronLeft
    rw [conjTranspose_kronecker, h.1, conjTranspose_one]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp
  have rSu (B : Matrix κ κ ℂ) (h : IsSu B) : IsSu (kronRight (ι := ι) B) := by
    refine ⟨?_, by simp [kronRight, trace_kronecker, h.2]⟩
    unfold kronRight
    rw [conjTranspose_kronecker, h.1, conjTranspose_one]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp
  have lComm (A B : Matrix ι ι ℂ) :
      kronLeft (κ := κ) (matComm A B) = matComm (kronLeft A) (kronLeft B) := by
    simp [kronLeft, matComm, ← mul_kronecker_mul, (kron_sub (A*B) (B*A) (1 : Matrix κ κ ℂ) 1).1]
  have rComm (A B : Matrix κ κ ℂ) :
      kronRight (ι := ι) (matComm A B) = matComm (kronRight A) (kronRight B) := by
    simp [kronRight, matComm, ← mul_kronecker_mul, (kron_sub (1 : Matrix ι ι ℂ) 1 (A*B) (B*A)).2]
  have cross (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
      matComm (kronLeft A) (kronRight B) = 0 := by
    simp [matComm, kronLeft, kronRight, ← mul_kronecker_mul]
  refine ⟨lSu, rSu, lComm, rComm, ?_, ?_, cross, ?_, ?_⟩
  · intro A B h
    ext i j
    simpa [kronLeft] using congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => M (i,k₀) (j,k₀)) h
  · intro A B h
    ext k l
    simpa [kronRight] using congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => M (i₀,k) (i₀,l)) h
  · intro A B hA hB h
    have e (i j : ι) (k l : κ) := congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => M (i,k) (j,l)) h
    have d (i : ι) : A i i = B k₀ k₀ := by simpa [kronLeft, kronRight] using e i i k₀ k₀
    have ht : (Fintype.card ι : ℂ) * B k₀ k₀ = 0 := by
      simpa [Matrix.trace, d, nsmul_eq_mul] using hA.2
    have hz := (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    constructor
    · ext i j
      by_cases h : i = j
      · subst j; simp [d, hz]
      · simpa [kronLeft, kronRight, one_apply_ne h] using e i j k₀ k₀
    · ext k l
      by_cases h : k = l
      · subst l; simpa [kronLeft, kronRight, d, hz] using (e i₀ i₀ k k).symm
      · simpa [kronLeft, kronRight, one_apply_ne h] using (e i₀ i₀ k l).symm
  · refine ⟨?_, ⟨0, 0, su.2.1, su.2.1, by simp [kronLeft, kronRight, zero_kronecker, kronecker_zero]⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact su.2.2.1 _ _ (lSu _ hA) (rSu _ hB)
    · rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨C, D, hC, hD, rfl⟩
      exact ⟨A+C, B+D, su.2.2.1 _ _ hA hC, su.2.2.1 _ _ hB hD,
        by simp [kronLeft, kronRight, add_kronecker, kronecker_add, add_add_add_comm]⟩
    · rintro r _ ⟨A, B, hA, hB, rfl⟩
      exact ⟨_, _, su.2.2.2.1 r _ hA, su.2.2.2.1 r _ hB,
        by simp [kronLeft, kronRight, smul_add, smul_kronecker, kronecker_smul]⟩
    · rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨C, D, hC, hD, rfl⟩
      refine ⟨_, _, su.2.2.2.2 _ _ hA hC, su.2.2.2.2 _ _ hB hD, ?_⟩
      rw [lComm, rComm]
      have hAD := sub_eq_zero.mp (cross A D)
      have hCB := sub_eq_zero.mp (cross C B)
      unfold matComm at *
      simp only [add_mul, mul_add, hAD, hCB]
      abel

end OMA.P_mo_417176

open OMA.P_mo_417176

theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  exact ⟨fun _ _ _ => partOne, partTwo, fun _ _ _ _ _ _ _ _ => partThree⟩
