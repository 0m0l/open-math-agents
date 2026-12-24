import OMAStatements.S_mo_328246
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

open OMA.S_mo_328246

namespace OMA.P_mo_328246

lemma diag_sum {n : ℕ} (a b c : Fin n → ℂ) (A B : Tensor12 n) :
    (∑ i, ∑ j, ∑ p, ∑ q, ∑ k, ∑ l,
      Matrix.diagonal a j i * Matrix.diagonal b q p * Matrix.diagonal c k l *
        A i p k * starRingEnd ℂ (B j q l)) =
    ∑ i, ∑ p, ∑ k, a i * b p * c k * A i p k * starRingEnd ℂ (B i p k) := by
  simp [Matrix.diagonal_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma inner_one {n : ℕ} (A B : Tensor12 n) :
    (tensorInner 1 1 A B).re = ∑ i, ∑ p, ∑ k, (A i p k * starRingEnd ℂ (B i p k)).re := by
  simp only [tensorInner, ← Matrix.diagonal_one, diag_sum, one_mul, Complex.re_sum]

lemma tensor_norm_one {n : ℕ} (A : Tensor12 n) :
    calabiS 1 1 A = ∑ i, ∑ p, ∑ k, Complex.normSq (A i p k) := by
  simp [calabiS, inner_one, Complex.mul_conj]

lemma ricci_one {n : ℕ} (μ : Fin n → ℝ) (A : Tensor12 n) :
    ricciTerms 1 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A =
    ∑ i, ∑ p, ∑ k, (μ i + μ p - μ k - 1) * Complex.normSq (A i p k) := by
  have hd : (-1 + Matrix.diagonal (fun i => (μ i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ)) := by
    rw [← sub_eq_neg_add, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext i
    simp
  simp only [ricciTerms, raiseRicci, Matrix.one_mul, Matrix.mul_one, hd]
  simp only [← Matrix.diagonal_one, diag_sum]
  simp only [one_mul, mul_one, mul_assoc, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma inner_bound {n : ℕ} (A B : Tensor12 n) :
    0 ≤ 2 * (tensorInner 1 1 A B).re + calabiS 1 1 B + calabiS 1 1 A := by
  simp only [inner_one, tensor_norm_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro k _
  simp only [Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  nlinarith [sq_nonneg ((A i p k).re + (B i p k).re),
    sq_nonneg ((A i p k).im + (B i p k).im)]

lemma cutoff_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ^ 2 ≤ 8 * x * y) :
    0 ≤ x + 8 * y + 2 * z := by
  by_contra! h
  have hp : 0 < (-2 * z - (x + 8 * y)) * (-2 * z + (x + 8 * y)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (x - 8 * y)]

end OMA.P_mo_328246

open OMA.P_mo_328246

theorem OMA.solution : type_of% @OMA.S_mo_328246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n g gi r rh A u v hs
    have eql i p k : lapPsiFromCurv gi r rh i p k = -nablaRicEndo gi r i p k +
        ∑ α, ∑ β, gi β α * rh α i β p k := by
      simp only [lapPsiFromCurv, nablaRicEndo, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      congr 2
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      rw [hs α i β p k]
    refine ⟨eql, ?_⟩
    intro hr hh
    have hz i p k : lapPsiFromCurv gi r rh i p k = 0 := by simp [eql, hr, hh]
    refine ⟨hz, ?_⟩
    simp [calabiLaplacianS, tensorInner, hz, ricciTerms, raiseRicci]
  · intro ρ S lapS lapRhoSq gradRhoSq u v z C R hS hu hv hC _ hLap hGrad hRho hz
    have hX : 0 ≤ ρ ^ 2 * (u + v) := mul_nonneg (sq_nonneg _) (add_nonneg hu hv)
    have hY : 0 ≤ C * R⁻¹ ^ 2 * S := mul_nonneg (mul_nonneg hC (sq_nonneg _)) hS
    have hh := mul_le_mul_of_nonneg_right hGrad
      (show 0 ≤ 8 * ρ ^ 2 * S * (u + v) by positivity)
    have hb := cutoff_bound hX hY (show z ^ 2 ≤ 8 * (ρ ^ 2 * (u + v)) * (C * R⁻¹ ^ 2 * S)
      from hz.trans (by convert hh using 1 <;> ring))
    nlinarith [mul_le_mul_of_nonneg_left hLap (sq_nonneg ρ), mul_le_mul_of_nonneg_left hRho hS]
  · intro n g gi h A hgi _
    have he : raiseRicci gi (-g + h) = -gi + gi * h * gi := by
      simp [raiseRicci, mul_add, add_mul, hgi]
    refine ⟨he, ?_⟩
    unfold ricciTerms
    rw [he]
    simp only [← sub_eq_neg_add, Matrix.sub_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Complex.sub_re, Complex.add_re, calabiS, tensorInner]
    ring
  · intro n μ Λ A B u v hμ hΛ
    have hn (T : Tensor12 n) : 0 ≤ calabiS 1 1 T := by
      rw [tensor_norm_one]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    dsimp only
    have hr : -(1 + Λ) * calabiS 1 1 A ≤
        ricciTerms 1 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A := by
      rw [tensor_norm_one, ricci_one]
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
          (by linarith [hμ i, hμ p, hΛ k]) (Complex.normSq_nonneg _)
    refine ⟨hn A, hn B, hr, ?_⟩
    unfold calabiLaplacianS
    linarith [inner_bound B A]
  · intro n hn C
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i, j] at this
    let μ : Fin n → ℝ := fun x => if x = j then |C| + 2 else 1
    let A : Tensor12 n := fun a b c => if a = i ∧ b = i ∧ c = j then 1 else 0
    refine ⟨μ, A, fun x => ?_, ?_⟩
    · dsimp [μ]
      split <;> positivity
    · dsimp only
      have ha : calabiS 1 1 A = 1 := by
        simp [tensor_norm_one, A, apply_ite Complex.normSq, ite_and, Finset.sum_ite_eq']
      refine ⟨by rw [ha]; norm_num, ?_⟩
      rw [ha, ricci_one]
      simp [A, apply_ite Complex.normSq, ite_and, mul_ite, Finset.sum_ite_eq', μ, hij]
      linarith [le_abs_self C]
