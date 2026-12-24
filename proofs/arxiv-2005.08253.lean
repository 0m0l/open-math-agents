import OMAStatements.S_arxiv_2005_08253
import Mathlib

open OMA.S_arxiv_2005_08253 in
theorem OMA.steiner_dot_zero {K : Type} [Field K] (u1 u2 v1 v2 w1 w2 : K)
    (hd : v1 * w2 - v2 * w1 ≠ 0) (hv : u1 * v1 + u2 * v2 = 0) (hw : u1 * w1 + u2 * w2 = 0) :
    u1 = 0 ∧ u2 = 0 := by
  constructor
  · have h : u1 * (v1 * w2 - v2 * w1) = 0 := by linear_combination w2 * hv - v2 * hw
    exact (mul_eq_zero.mp h).resolve_right hd
  · have h : u2 * (v1 * w2 - v2 * w1) = 0 := by linear_combination -w1 * hv + v1 * hw
    exact (mul_eq_zero.mp h).resolve_right hd

theorem OMA.steiner_rows {K : Type} [Field K] (x1 y1 t1 x2 y2 t2 a1 b1 c1 a2 b2 c2 : K)
    (hm : x1 * y2 - x2 * y1 ≠ 0 ∨ x1 * t2 - x2 * t1 ≠ 0 ∨ y1 * t2 - y2 * t1 ≠ 0)
    (e1 : a1 * x1 + a2 * x2 + (c1 * t1 + c2 * t2) = 0)
    (e2 : a1 * y1 + a2 * y2 = 0) (e3 : a1 * t1 + a2 * t2 = 0)
    (e4 : b1 * x1 + b2 * x2 = 0) (e5 : b1 * y1 + b2 * y2 + (c1 * t1 + c2 * t2) = 0)
    (e6 : b1 * t1 + b2 * t2 = 0) (e7 : c1 * x1 + c2 * x2 = 0) (e8 : c1 * y1 + c2 * y2 = 0) :
    a1 = 0 ∧ a2 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hc : c1 = 0 ∧ c2 = 0 := by
    by_cases hxy : x1 * y2 - x2 * y1 = 0
    · rcases hm with h | h | h
      · exact absurd hxy h
      · obtain ⟨hb1, hb2⟩ := OMA.steiner_dot_zero b1 b2 x1 x2 t1 t2 h e4 e6
        subst hb1 hb2
        exact OMA.steiner_dot_zero c1 c2 x1 x2 t1 t2 h e7 (by linear_combination e5)
      · obtain ⟨ha1, ha2⟩ := OMA.steiner_dot_zero a1 a2 y1 y2 t1 t2 h e2 e3
        subst ha1 ha2
        exact OMA.steiner_dot_zero c1 c2 y1 y2 t1 t2 h e8 (by linear_combination e1)
    · exact OMA.steiner_dot_zero c1 c2 x1 x2 y1 y2 hxy e7 e8
  obtain ⟨hc1, hc2⟩ := hc
  subst hc1 hc2
  have e1' : a1 * x1 + a2 * x2 = 0 := by linear_combination e1
  have e5' : b1 * y1 + b2 * y2 = 0 := by linear_combination e5
  rcases hm with h | h | h
  · obtain ⟨h1, h2⟩ := OMA.steiner_dot_zero a1 a2 x1 x2 y1 y2 h e1' e2
    obtain ⟨h3, h4⟩ := OMA.steiner_dot_zero b1 b2 x1 x2 y1 y2 h e4 e5'
    exact ⟨h1, h2, h3, h4, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := OMA.steiner_dot_zero a1 a2 x1 x2 t1 t2 h e1' e3
    obtain ⟨h3, h4⟩ := OMA.steiner_dot_zero b1 b2 x1 x2 t1 t2 h e4 e6
    exact ⟨h1, h2, h3, h4, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := OMA.steiner_dot_zero a1 a2 y1 y2 t1 t2 h e2 e3
    obtain ⟨h3, h4⟩ := OMA.steiner_dot_zero b1 b2 y1 y2 t1 t2 h e5' e6
    exact ⟨h1, h2, h3, h4, rfl, rfl⟩

open OMA.S_arxiv_2005_08253 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K _ P Q hPQ
  have hcross := crossProduct_ne_zero_iff_linearIndependent.mpr hPQ
  have hm : P 0 * Q 1 - Q 0 * P 1 ≠ 0 ∨ P 0 * Q 2 - Q 0 * P 2 ≠ 0 ∨
      P 1 * Q 2 - Q 1 * P 2 ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    apply hcross
    ext i
    fin_cases i <;> simp [crossProduct] <;>
      first | linear_combination h1 | linear_combination h3 | linear_combination -h2
  set M : Matrix (Fin 3 ⊕ Fin 3) (Fin 8) K := Matrix.fromRows (A P) (A Q) with hM
  have hinj : ∀ v : Fin 3 ⊕ Fin 3 → K, Matrix.vecMul v M = 0 → v = 0 := by
    intro v hv
    have e : ∀ j : Fin 8, (Matrix.vecMul v M) j = 0 := fun j => by rw [hv]; rfl
    have e1 := e 0
    have e2 := e 1
    have e3 := e 2
    have e4 := e 3
    have e5 := e 4
    have e6 := e 5
    have e7 := e 6
    have e8 := e 7
    simp [hM, A, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] at e1 e2 e3 e4 e5 e6 e7 e8
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OMA.steiner_rows (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2)
      (v (Sum.inl 0)) (v (Sum.inl 1)) (v (Sum.inl 2)) (v (Sum.inr 0)) (v (Sum.inr 1))
      (v (Sum.inr 2)) hm (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3) (by linear_combination e4) (by linear_combination e5)
      (by linear_combination e6) (by linear_combination e7) (by linear_combination e8)
    funext i
    rcases i with i | i <;> fin_cases i <;> simp_all
  have hrange : Module.finrank K (LinearMap.range M.transpose.mulVecLin) = 6 := by
    rw [LinearMap.finrank_range_of_inj]
    · simp
    · intro v w hvw
      have h0 : Matrix.vecMul (v - w) M = 0 := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hvw
        rw [Matrix.sub_vecMul, hvw, sub_self]
      exact sub_eq_zero.mp (hinj _ h0)
  have hrk : M.rank = 6 := by rw [← Matrix.rank_transpose]; exact hrange
  have hker : LinearMap.ker M.mulVecLin =
      LinearMap.ker (A P).mulVecLin ⊓ LinearMap.ker (A Q).mulVecLin := by
    ext v
    simp only [hM, LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply,
      Matrix.fromRows_mulVec]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact Sum.elim_zero_zero
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hker]
  have h6 : Module.finrank K (LinearMap.range M.mulVecLin) = 6 := hrk
  simp only [h6, Module.finrank_fin_fun] at hrn
  omega
