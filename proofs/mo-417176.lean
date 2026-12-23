import OMAStatements.S_mo_417176
import Mathlib

open OMA.S_mo_417176 Matrix
open scoped Matrix ComplexConjugate Kronecker

namespace OMA.Mo417176Aux

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem suZero : IsSu (0 : Matrix ι ι ℂ) := by
  simp [IsSu]

private theorem suAdd {A B : Matrix ι ι ℂ} (ha : IsSu A) (hb : IsSu B) :
    IsSu (A + B) := by
  simp [IsSu, conjTranspose_add, ha.1, hb.1, trace_add, ha.2, hb.2, add_comm]

private theorem suSmul (r : ℝ) {A : Matrix ι ι ℂ} (ha : IsSu A) :
    IsSu ((r : ℂ) • A) := by
  simp [IsSu, conjTranspose_smul, ha.1, trace_smul, ha.2]

private theorem suComm {A B : Matrix ι ι ℂ} (ha : IsSu A) (hb : IsSu B) :
    IsSu (matComm A B) := by
  constructor
  · simp [matComm, conjTranspose_sub, conjTranspose_mul, ha.1, hb.1, neg_sub]
  · simp [matComm, trace_sub, trace_mul_comm A B]

private theorem suClosed : IsRealLieSubalgebraSu (IsSu (ι := ι)) :=
  ⟨fun _ h => h, suZero, fun _ _ => suAdd, fun r _ => suSmul r, fun _ _ => suComm⟩

private theorem eqDiag [DecidableEq ι] {A : Matrix ι ι ℂ} (h : IsCartanSu A) :
    diagonal (fun i => A i i) = A := by
  ext i j
  by_cases e : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ e, h.2 _ _ e]

private theorem cartComm [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ha : IsCartanSu A) (hb : IsCartanSu B) : matComm A B = 0 := by
  rw [← eqDiag ha, ← eqDiag hb]
  simp [matComm, diagonal_mul_diagonal, mul_comm]

private theorem cartClosed [DecidableEq ι] : IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) := by
  have hz : IsCartanSu (0 : Matrix ι ι ℂ) := ⟨suZero, by simp⟩
  refine ⟨fun _ h => h.1, hz, ?_, ?_, ?_⟩
  · intro A B ha hb
    exact ⟨suAdd ha.1 hb.1, fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  · intro r A ha
    exact ⟨suSmul r ha.1, fun i j h => by simp [ha.2 i j h]⟩
  · intro A B ha hb
    simpa [cartComm A B ha hb] using hz

private theorem cartMax [DecidableEq ι] (B : Matrix ι ι ℂ) (hb : IsSu B)
    (hc : ∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) : IsCartanSu B := by
  refine ⟨hb, fun i j hij => ?_⟩
  let d : ι → ℂ := fun k => (if k = i then Complex.I else 0) - (if k = j then Complex.I else 0)
  have hd : IsCartanSu (diagonal d) := by
    refine ⟨⟨?_, ?_⟩, fun k l h => diagonal_apply_ne _ h⟩
    · ext k l
      by_cases e : k = l
      · subst l
        simp only [conjTranspose_apply, diagonal_apply_eq, Complex.star_def]
        by_cases hi : k = i <;> by_cases hj : k = j <;> simp [d, hi, hj, hij, Ne.symm hij]
      · simp [conjTranspose_apply, diagonal_apply_ne _ (Ne.symm e), diagonal_apply_ne _ e]
    · simp [trace_diagonal, d, Finset.sum_sub_distrib]
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) (hc (diagonal d) hd)
  simp only [matComm, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at h
  have he : (2 * Complex.I) * B i j = 0 := by
    simp [d, hij, Ne.symm hij] at h
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

private theorem soSu {A : Matrix ι ι ℂ} (h : IsSo A) : IsSu A := by
  constructor
  · ext i j
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr (h.2 j i)]
    exact congrArg (fun M : Matrix ι ι ℂ => M i j) h.1
  · have e := congrArg Matrix.trace h.1
    rw [trace_transpose, trace_neg] at e
    linear_combination (1 / 2 : ℂ) * e

private theorem soClosed : IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  refine ⟨fun _ => soSu, by simp [IsSo], ?_, ?_, ?_⟩
  · intro A B ha hb
    exact ⟨by simp [transpose_add, ha.1, hb.1, add_comm],
      fun i j => by simp [Complex.add_im, ha.2, hb.2]⟩
  · intro r A ha
    exact ⟨by simp [transpose_smul, ha.1],
      fun i j => by simp [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, ha.2]⟩
  · intro A B ha hb
    refine ⟨by simp [matComm, transpose_sub, transpose_mul, ha.1, hb.1, neg_sub], ?_⟩
    intro i j
    simp [matComm, mul_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im, ha.2, hb.2]

private theorem suEntries {A : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsSu A) :
    (A 0 0).re = 0 ∧ A 1 1 = -A 0 0 ∧ A 1 0 = -conj (A 0 1) := by
  have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) ha.1
  have ho := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) ha.1
  have ht := ha.2
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_re, Matrix.neg_apply,
    Complex.neg_re] at hd
  simp only [conjTranspose_apply, Complex.star_def, Matrix.neg_apply] at ho
  simp only [trace, Fin.sum_univ_two, diag_apply] at ht
  exact ⟨by linarith, by linear_combination ht, by linear_combination ho⟩

private theorem suTwoZero {A : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsSu A)
    (hx : (A 0 0).im = 0) (hy : (A 0 1).re = 0) (hz : (A 0 1).im = 0) : A = 0 := by
  obtain ⟨hr, hd, ho⟩ := suEntries ha
  have h₀ : A 0 0 = 0 := Complex.ext (by simpa using hr) (by simpa using hx)
  have h₁ : A 0 1 = 0 := Complex.ext (by simpa using hy) (by simpa using hz)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, ho, h₀, h₁]

private theorem suTwo (A B : Matrix (Fin 2) (Fin 2) ℂ) (ha : IsSu A) (hb : IsSu B)
    (hind : ∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0)
    (r s : ℝ) (h : matComm A B = (r : ℂ) • A + (s : ℂ) • B) : False := by
  obtain ⟨haR, haD, haO⟩ := suEntries ha
  obtain ⟨hbR, hbD, hbO⟩ := suEntries hb
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
  have hy := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  simp only [matComm, Matrix.sub_apply, mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, haD, hbD, haO, hbO, Complex.sub_im, Complex.sub_re,
    Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.neg_im,
    Complex.neg_re, Complex.conj_im, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    haR, hbR, zero_mul, mul_zero, sub_zero, zero_add, add_zero] at hx hy hz
  set a := (A 0 0).im
  set b := (A 0 1).re
  set c := (A 0 1).im
  set x := (B 0 0).im
  set y := (B 0 1).re
  set z := (B 0 1).im
  have ea : a * (r * a + s * x) + b * (r * b + s * y) + c * (r * c + s * z) = 0 := by
    linear_combination -a * hx - b * hy - c * hz
  have eb : x * (r * a + s * x) + y * (r * b + s * y) + z * (r * c + s * z) = 0 := by
    linear_combination -x * hx - y * hy - z * hz
  have en : (r * a + s * x) ^ 2 + (r * b + s * y) ^ 2 + (r * c + s * z) ^ 2 = 0 := by
    linear_combination r * ea + s * eb
  have ex : r * a + s * x = 0 := by
    nlinarith only [en, sq_nonneg (r * b + s * y), sq_nonneg (r * c + s * z)]
  have ey : r * b + s * y = 0 := by
    nlinarith only [en, sq_nonneg (r * a + s * x), sq_nonneg (r * c + s * z)]
  have ez : r * c + s * z = 0 := by
    nlinarith only [en, sq_nonneg (r * a + s * x), sq_nonneg (r * b + s * y)]
  have hxy : a*y - b*x = 0 := by linear_combination (hz + ez) / 2
  have hxz : a*z - c*x = 0 := by linear_combination -(hy + ey) / 2
  have hyz : b*z - c*y = 0 := by linear_combination (hx + ex) / 2
  have dep (u v : ℝ) (e₁ : u * a + v * x = 0) (e₂ : u * b + v * y = 0)
      (e₃ : u * c + v * z = 0) : u = 0 ∧ v = 0 := by
    apply hind
    apply suTwoZero (suAdd (suSmul u ha) (suSmul v hb))
    · simpa [Matrix.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, a, x] using e₁
    · simpa [Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, b, y] using e₂
    · simpa [Matrix.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, c, z] using e₃
  have ha₀ : a = 0 := neg_eq_zero.mp
    (dep x (-a) (by ring) (by linear_combination -hxy) (by linear_combination -hxz)).2
  have hb₀ : b = 0 := neg_eq_zero.mp
    (dep y (-b) (by linear_combination hxy) (by ring) (by linear_combination -hyz)).2
  have hc₀ : c = 0 := neg_eq_zero.mp
    (dep z (-c) (by linear_combination hxz) (by linear_combination hyz) (by ring)).2
  have hA := suTwoZero ha ha₀ hb₀ hc₀
  have bad := (hind 1 0 (by simp [hA])).1
  norm_num at bad

section Kronecker

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem leftSu {A : Matrix ι ι ℂ} (ha : IsSu A) :
    IsSu (kronLeft (κ := κ) A) := by
  change IsSu (A ⊗ₖ (1 : Matrix κ κ ℂ))
  constructor
  · rw [conjTranspose_kronecker', ha.1, conjTranspose_one]
    ext i j
    rcases i with ⟨i, k⟩
    rcases j with ⟨j, l⟩
    simp [kroneckerMap_apply, Prod.swap, mul_comm]
  · rw [trace_kronecker, ha.2, zero_mul]

omit [DecidableEq κ] in
private theorem rightSu {B : Matrix κ κ ℂ} (hb : IsSu B) :
    IsSu (kronRight (ι := ι) B) := by
  change IsSu ((1 : Matrix ι ι ℂ) ⊗ₖ B)
  constructor
  · rw [conjTranspose_kronecker', hb.1, conjTranspose_one]
    ext i j
    rcases i with ⟨i, k⟩
    rcases j with ⟨j, l⟩
    simp [kroneckerMap_apply, Prod.swap, mul_comm]
  · rw [trace_kronecker, hb.2, mul_zero]

omit [DecidableEq ι] in
private theorem leftComm (A B : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (matComm A B) = matComm (kronLeft A) (kronLeft B) := by
  change (A * B - B * A) ⊗ₖ (1 : Matrix κ κ ℂ) =
    (A ⊗ₖ 1) * (B ⊗ₖ 1) - (B ⊗ₖ 1) * (A ⊗ₖ 1)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]
  ext i j
  simp [kroneckerMap_apply, sub_mul]

omit [DecidableEq κ] in
private theorem rightComm (A B : Matrix κ κ ℂ) :
    kronRight (ι := ι) (matComm A B) = matComm (kronRight A) (kronRight B) := by
  change (1 : Matrix ι ι ℂ) ⊗ₖ (A * B - B * A) =
    (1 ⊗ₖ A) * (1 ⊗ₖ B) - (1 ⊗ₖ B) * (1 ⊗ₖ A)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]
  ext i j
  simp [kroneckerMap_apply, mul_sub]

private theorem mixedMul (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    kronLeft A * kronRight B = kronRight B * kronLeft A := by
  change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
  simp [← mul_kronecker_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
private theorem leftInj [Nonempty κ] : Function.Injective (kronLeft (ι := ι) (κ := κ)) := by
  intro A B h
  obtain ⟨k⟩ := ‹Nonempty κ›
  ext i j
  simpa [kronLeft, kroneckerMap_apply] using
    congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => M (i, k) (j, k)) h

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem rightInj [Nonempty ι] : Function.Injective (kronRight (ι := ι) (κ := κ)) := by
  intro A B h
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext k l
  simpa [kronRight, kroneckerMap_apply] using
    congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => M (i, k) (i, l)) h

private theorem kronInter [Nonempty ι] [Nonempty κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hb : IsSu B) (h : kronLeft A = kronRight B) : A = 0 ∧ B = 0 := by
  have ha : A = 0 := by
    ext i j
    have e := congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ => ∑ k : κ, M (i, k) (j, k)) h
    change (∑ k : κ, kronLeft A (i, k) (j, k)) = ∑ k : κ, kronRight B (i, k) (j, k) at e
    simp only [kronLeft, kronRight, kroneckerMap_apply, one_apply_eq,
      mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at e
    change (Fintype.card κ : ℂ) * A i j = ∑ k : κ, (1 : Matrix ι ι ℂ) i j * B k k at e
    rw [← Finset.mul_sum, show (∑ k : κ, B k k) = 0 from hb.2, mul_zero] at e
    have hc : (Fintype.card κ : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0)
    exact (mul_eq_zero.mp e).resolve_left hc
  refine ⟨ha, rightInj (ι := ι) ?_⟩
  rw [ha] at h
  simpa [kronLeft, kronRight, kroneckerMap_apply] using h.symm

private theorem kronClosed :
    IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
      ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨A, B, ha, hb, rfl⟩
    exact suAdd (leftSu ha) (rightSu hb)
  · refine ⟨0, 0, suZero, suZero, ?_⟩
    ext i j
    simp [kronLeft, kronRight]
  · rintro _ _ ⟨A, B, ha, hb, rfl⟩ ⟨C, D, hc, hd, rfl⟩
    refine ⟨A + C, B + D, suAdd ha hc, suAdd hb hd, ?_⟩
    ext i j
    simp [kronLeft, kronRight, kroneckerMap_apply, add_mul, mul_add, add_add_add_comm]
  · rintro r _ ⟨A, B, ha, hb, rfl⟩
    refine ⟨(r : ℂ) • A, (r : ℂ) • B, suSmul r ha, suSmul r hb, ?_⟩
    ext i j
    simp only [kronLeft, kronRight, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply,
      smul_eq_mul]
    ring
  · rintro _ _ ⟨A, B, ha, hb, rfl⟩ ⟨C, D, hc, hd, rfl⟩
    refine ⟨matComm A C, matComm B D, suComm ha hc, suComm hb hd, ?_⟩
    rw [leftComm, rightComm]
    simp only [matComm, add_mul, mul_add, mixedMul A D, mixedMul C B]
    abel

end Kronecker

end OMA.Mo417176Aux

open OMA.Mo417176Aux in
theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  refine ⟨?_, suTwo, ?_⟩
  · intro ι _ _
    exact ⟨suClosed, cartClosed, cartComm, cartMax, soClosed⟩
  · intro ι κ _ _ _ _ _ _
    refine ⟨fun _ => leftSu, fun _ => rightSu, leftComm, rightComm, leftInj, rightInj,
      ?_, fun A B _ hb => kronInter A B hb, kronClosed⟩
    intro A B
    exact sub_eq_zero.mpr (mixedMul A B)
