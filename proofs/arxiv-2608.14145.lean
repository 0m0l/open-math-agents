import OMAStatements.S_arxiv_2608_14145
import Mathlib

/-!
Proof for arxiv-2608.14145: entrywise formulas for S and the inverses of the diagonal matrices,
then the spectral theorem for the symmetric matrix S, conjugated back by D^{1/2}.
-/

namespace OMA.P_arxiv_2608_14145

open Matrix

theorem dhalf_inv {h : ℕ} (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    (OMA.S_arxiv_2608_14145.Dhalf e)⁻¹ = diagonal fun i => (Real.sqrt (e i))⁻¹ := by
  apply inv_eq_left_inv
  rw [OMA.S_arxiv_2608_14145.Dhalf, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (he i)).ne'

theorem diag_inv {h : ℕ} (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    (diagonal e)⁻¹ = diagonal fun i => (e i)⁻¹ := by
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (he i).ne'

theorem S_apply {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i)
    (i j : Fin h) :
    OMA.S_arxiv_2608_14145.S M e i j = M i j * Real.sqrt (e j) / Real.sqrt (e i) := by
  rw [OMA.S_arxiv_2608_14145.S, dhalf_inv e he, OMA.S_arxiv_2608_14145.Dhalf, mul_diagonal,
    diagonal_mul]
  ring

theorem symm_iff {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    (OMA.S_arxiv_2608_14145.S M e)ᵀ = OMA.S_arxiv_2608_14145.S M e ↔
      OMA.S_arxiv_2608_14145.Mestre M e := by
  have key : ∀ i j, (OMA.S_arxiv_2608_14145.S M e j i = OMA.S_arxiv_2608_14145.S M e i j ↔
      e j * M i j = e i * M j i) := by
    intro i j
    rw [S_apply M e he, S_apply M e he]
    have ha := Real.sqrt_pos.2 (he i)
    have hb := Real.sqrt_pos.2 (he j)
    have ha2 := Real.mul_self_sqrt (he i).le
    have hb2 := Real.mul_self_sqrt (he j).le
    rw [div_eq_div_iff hb.ne' ha.ne']
    constructor
    · intro hh
      rw [← ha2, ← hb2]
      linear_combination -hh
    · intro hh
      rw [← ha2, ← hb2] at hh
      linear_combination -hh
  constructor
  · intro hT i j
    have := congrFun (congrFun hT i) j
    rw [transpose_apply] at this
    exact (key i j).1 this
  · intro hm
    ext i j
    rw [transpose_apply]
    exact (key i j).2 (hm i j)

theorem selfAdj_iff {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    OMA.S_arxiv_2608_14145.SelfAdj M e ↔ OMA.S_arxiv_2608_14145.Mestre M e := by
  constructor
  · intro hs i j
    have := hs (Pi.single j 1) (Pi.single i 1)
    simp [OMA.S_arxiv_2608_14145.ip, Pi.single_apply, ite_div, Finset.sum_ite_eq'] at this
    have hi := (he i).ne'
    have hj := (he j).ne'
    rw [div_eq_div_iff hi hj] at this
    linear_combination this
  · intro hm u v
    simp only [OMA.S_arxiv_2608_14145.ip, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hk := (he k).ne'
    have hl := (he l).ne'
    field_simp
    linear_combination (u k * v l) * hm l k

end OMA.P_arxiv_2608_14145

open Matrix OMA.S_arxiv_2608_14145 OMA.P_arxiv_2608_14145 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14145.main := by
  intro h M e he
  have hDinv := dhalf_inv e he
  -- M = Dh * S * Dh⁻¹
  have hMS : M = Dhalf e * S M e * diagonal (fun i => (Real.sqrt (e i))⁻¹) := by
    ext i j
    rw [Dhalf, mul_diagonal, diagonal_mul, S_apply M e he]
    have := (Real.sqrt_pos.2 (he i)).ne'
    have := (Real.sqrt_pos.2 (he j)).ne'
    field_simp
  have hDD : Dhalf e * diagonal (fun i => (Real.sqrt (e i))⁻¹) = 1 := by
    rw [Dhalf, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (he i)).ne'
  have hDD' : diagonal (fun i => (Real.sqrt (e i))⁻¹) * Dhalf e = 1 := by
    rw [Dhalf, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (he i)).ne'
  refine ⟨fun hm => ?_, symm_iff M e he, selfAdj_iff M e he⟩
  have hT : (S M e)ᵀ = S M e := (symm_iff M e he).2 hm
  refine ⟨hT, ?_, ⟨?_, ?_⟩, (selfAdj_iff M e he).2 hm, fun i j => ⟨?_, ?_⟩⟩
  · rw [diag_inv e he]
    ext i j
    rw [transpose_apply, mul_diagonal, diagonal_mul]
    have := (he i).ne'
    field_simp
    linear_combination -(hm i j)
  · let u : (Matrix (Fin h) (Fin h) ℝ)ˣ := ⟨Dhalf e, _, hDD, hDD'⟩
    have hu : (u : Matrix (Fin h) (Fin h) ℝ)⁻¹ = diagonal (fun i => (Real.sqrt (e i))⁻¹) := hDinv
    have := charpoly_units_conj u (S M e)
    rw [hu] at this
    conv_lhs => rw [hMS]
    exact this
  · have hH : (S M e).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hT
    have hsp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    set U : Matrix (Fin h) (Fin h) ℝ := (hH.eigenvectorUnitary : Matrix (Fin h) (Fin h) ℝ)
    have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self _
    have hUU' : U * star U = 1 := mul_eq_one_comm.1 hUU
    set Q := star U * diagonal (fun i => (Real.sqrt (e i))⁻¹)
    have hQP : Q * (Dhalf e * U) = 1 := by
      calc Q * (Dhalf e * U)
          = star U * (diagonal (fun i => (Real.sqrt (e i))⁻¹) * Dhalf e) * U := by
            simp only [Q, Matrix.mul_assoc]
        _ = 1 := by rw [hDD', Matrix.mul_one, hUU]
    have hPQ : (Dhalf e * U) * Q = 1 := mul_eq_one_comm.1 hQP
    refine ⟨Dhalf e * U, ⟨⟨Dhalf e * U, Q, hPQ, hQP⟩, rfl⟩, RCLike.ofReal ∘ hH.eigenvalues, ?_⟩
    rw [inv_eq_left_inv hQP]
    conv_lhs => rw [hMS, hsp]
    simp only [Q, Matrix.mul_assoc]
  · rw [S_apply M e he]
    have ha := Real.sqrt_pos.2 (he i)
    have hb := Real.sqrt_pos.2 (he j)
    constructor
    · intro hp
      by_contra hn
      push Not at hn
      have : M i j * Real.sqrt (e j) / Real.sqrt (e i) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hb.le) ha.le
      linarith
    · intro hp
      positivity
  · have h1 := hm i j
    have hi := he i
    have hj := he j
    constructor
    · intro hp
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hj hp, mul_nonpos_of_nonneg_of_nonpos hi.le hn]
    · intro hp
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hi hp, mul_nonpos_of_nonneg_of_nonpos hj.le hn]
