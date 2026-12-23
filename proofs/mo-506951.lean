import OMAStatements.S_mo_506951
import Mathlib

-- Problem: mo-506951
-- Upstream: https://mathoverflow.net/questions/506951
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_506951 Matrix
namespace OMA.Aux_mo_506951

lemma regular (b : LaurentC) :
    Continuous b.val ∧ b.val (2 * Real.pi) = b.val 0 ∧
    (fun t => star (b.val t)) ∈ laurentSubring := by
  obtain ⟨f,h⟩ := b
  change Continuous f ∧ f (2 * Real.pi) = f 0 ∧ (fun t => star (f t)) ∈ laurentSubring
  unfold laurentSubring at h
  induction h using Subring.closure_induction with
  | mem f h =>
    rcases h with ⟨c,rfl⟩ | rfl | h
    · exact ⟨continuous_const, rfl, Subring.subset_closure (.inl ⟨star c,rfl⟩)⟩
    · refine ⟨?_, by simp [tFunc], ?_⟩
      · unfold tFunc
        simp_rw [Complex.mk_eq_add_mul_I]
        fun_prop
      · have e : (fun t => star (tFunc t)) = tInvFunc := by
          funext t
          apply Complex.ext <;> simp [tFunc,tInvFunc]
        rw [e]
        exact Subring.subset_closure (.inr (.inr rfl))
    · obtain rfl : f = tInvFunc := h
      refine ⟨?_, by simp [tInvFunc], ?_⟩
      · unfold tInvFunc
        simp_rw [Complex.mk_eq_add_mul_I]
        fun_prop
      · exact Subring.subset_closure (.inr (.inl rfl))
  | zero => exact ⟨continuous_const, rfl, by simp only [Pi.zero_apply, star_zero]; exact laurentSubring.zero_mem⟩
  | one => exact ⟨continuous_const, rfl, by simp only [Pi.one_apply, star_one]; exact laurentSubring.one_mem⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.add hg.1, by simp [hf.2.1,hg.2.1],
      by simp only [Pi.add_apply, star_add]; exact laurentSubring.add_mem hf.2.2 hg.2.2⟩
  | neg f _ hf =>
    exact ⟨hf.1.neg, by simp [hf.2.1],
      by simp only [Pi.neg_apply, star_neg]; exact laurentSubring.neg_mem hf.2.2⟩
  | mul f g _ _ hf hg =>
    exact ⟨hf.1.mul hg.1, by simp [hf.2.1,hg.2.1],
      by simp only [Pi.mul_apply, star_mul]; exact laurentSubring.mul_mem hg.2.2 hf.2.2⟩

lemma splitB (b : LaurentC) : ∃! p : RealCircleRing × RealCircleRing,
    b = (p.1 : LaurentC) + iConst * (p.2 : LaurentC) := by
  let c : LaurentC := ⟨_, (regular b).2.2⟩
  let a := halfA.val * (b + c)
  let d := -iConst * halfA.val * (b - c)
  have ha (t : ℝ) : a.val t = ((b.val t).re : ℂ) := by
    change 1 / 2 * (b.val t + star (b.val t)) = _
    apply Complex.ext <;> simp; ring
  have hd (t : ℝ) : d.val t = ((b.val t).im : ℂ) := by
    change -Complex.I * (1 / 2) * (b.val t - star (b.val t)) = _
    apply Complex.ext <;> simp; ring
  refine ⟨(⟨a, fun t => by rw [ha]; rfl⟩, ⟨d, fun t => by rw [hd]; rfl⟩), ?_, ?_⟩
  · apply Subtype.ext
    funext t
    change b.val t = a.val t + Complex.I * d.val t
    rw [ha,hd,mul_comm,Complex.re_add_im]
  · rintro ⟨u,v⟩ h
    have H (t : ℝ) : b.val t = u.val.val t + Complex.I * v.val.val t :=
      congrArg (fun z : LaurentC => z.val t) h
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext <;> funext t
    · change u.val.val t = a.val t
      rw [ha,H]
      apply Complex.ext <;> simp [u.property t,v.property t]
    · change v.val.val t = d.val t
      rw [hd,H]
      apply Complex.ext <;> simp [u.property t,v.property t]

lemma factor {R : Type} [CommRing R] (a b c i : R)
    (ht : a + c = 1) (hm : a*c = b^2) (hi : i^2 = -1) :
    IdemIso !![a,b;b,c] (1 : Matrix (Fin 1) (Fin 1) R) := by
  refine ⟨!![a+i*b; b+i*c], !![a-i*b, b-i*c], ?_, ?_⟩
  · ext j k
    fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]
    · linear_combination a*ht - hm - b^2*hi
    · linear_combination b*ht - i*hm - b*c*hi
    · linear_combination b*ht + i*hm - b*c*hi
    · linear_combination c*ht - hm - c^2*hi
  · ext j k
    fin_cases j; fin_cases k; simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (a+c+1)*ht - 2*hm - (b^2+c^2)*hi

lemma isoB : IdemIso (mobiusIdem.map Subtype.val) (trivialRank1Idem.map Subtype.val) := by
  let a := (halfA * (1+xGen)).val
  let b := (halfA * yGen).val
  let c := (halfA * (1-xGen)).val
  have ht : a+c = 1 := by
    apply Subtype.ext
    funext t
    change (1/2 : ℂ)*(1+↑(Real.cos t)) + 1/2*(1-↑(Real.cos t)) = 1
    ring
  have hm : a*c = b^2 := by
    apply Subtype.ext
    funext t
    change (1/2 : ℂ)*(1+↑(Real.cos t)) * (1/2*(1-↑(Real.cos t))) =
      (1/2*↑(Real.sin t))^2
    have e := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq t)
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at e
    linear_combination -e/4
  have hi : iConst^2 = -1 := by
    apply Subtype.ext
    funext t
    exact Complex.I_sq
  convert factor a b c iConst ht hm hi using 1
  · ext j k
    fin_cases j <;> fin_cases k <;> rfl
  · ext j k
    fin_cases j; fin_cases k; rfl

lemma blocks {m k : ℕ} (E : Matrix (Fin m) (Fin m) RealCircleRing) :
    (blockDiagIdem E (1 : Matrix (Fin k) (Fin k) RealCircleRing)).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks E 0 0 1 := by
  apply Matrix.ext; intro i j
  cases i <;> cases j <;> simp [blockDiagIdem, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
  rename_i i j
  have he (x : Fin k) (hx : ↑(finSumFinEquiv (m := m) (Sum.inr x)) - m < k) :
      (⟨↑(finSumFinEquiv (m := m) (Sum.inr x)) - m, hx⟩ : Fin k) = x := by
    apply Fin.ext
    change m + x.val - m = x.val
    omega
  rw [he,he]

noncomputable def ev (t : ℝ) : RealCircleRing →+* ℝ where
  toFun a := (a.val.val (2*t)).re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    change (a.val.val (2*t) * b.val.val (2*t)).re = _
    rw [Complex.mul_re, a.property, zero_mul, sub_zero]

noncomputable def row (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t]

lemma gram (t : ℝ) : (row t)ᵀ * row t = mobiusIdem.map (ev t) := by
  have hx : ev t xGen = Real.cos (2*t) := rfl
  have hy : ev t yGen = Real.sin (2*t) := rfl
  have hh : ev t halfA = 1/2 := by change (1/2 : ℂ).re = _; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row, Matrix.mul_apply, mobiusIdem, hx, hy, hh, Real.cos_two_mul, Real.sin_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma unitRow (t : ℝ) : row t * (row t)ᵀ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [row, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

noncomputable def P (k : ℕ) (t : ℝ) :=
  fromBlocks (row t) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)

lemma obstruction {k : ℕ}
    (U : Matrix (Fin 2 ⊕ Fin k) (Fin 1 ⊕ Fin k) RealCircleRing)
    (W : Matrix (Fin 1 ⊕ Fin k) (Fin 2 ⊕ Fin k) RealCircleRing)
    (h : U * W = fromBlocks mobiusIdem 0 0 1) : False := by
  let F := fun t => P k t * U.map (ev t)
  have hn (t : ℝ) : (F t).det ≠ 0 := by
    let Q := fromBlocks (row t)ᵀ 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)
    have hq : P k t * Q = 1 := by
      simp [P,Q,fromBlocks_multiply,unitRow,fromBlocks_one]
    have hu : U.map (ev t) * W.map (ev t) = Q * P k t := by
      rw [← Matrix.map_mul,h]
      simp only [P,Q,fromBlocks_multiply,gram,Matrix.mul_zero,Matrix.zero_mul,
        add_zero,zero_add,Matrix.one_mul]
      ext i j
      cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite]
    have e : F t * (W.map (ev t) * Q) = 1 := by
      unfold F
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U.map _), hu,
        Matrix.mul_assoc Q, hq, Matrix.mul_one, hq]
    apply_fun Matrix.det at e
    rw [det_mul,det_one] at e
    exact left_ne_zero_of_mul_eq_one e
  have hc : Continuous F := by
    apply Continuous.matrix_mul
    · apply continuous_matrix
      intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          fin_cases i
          fin_cases j <;> simp [P,row] <;> fun_prop
        | inr j => exact continuous_const
      | inr i => cases j <;> exact continuous_const
    · apply continuous_matrix
      intro i j
      exact Complex.continuous_re.comp ((regular (U i j).val).1.comp
        (continuous_const.mul continuous_id))
  have ep : ev Real.pi = ev 0 := by
    ext a
    change (a.val.val (2*Real.pi)).re = (a.val.val (2*0)).re
    rw [(regular a.val).2.1,mul_zero]
  let D := fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)
  have dp : D * P k 0 = P k Real.pi := by
    simp [D,P,fromBlocks_multiply]
    ext i j
    fin_cases i
    fin_cases j <;> simp [row]
  have ed : D.det = -1 := by
    simp [D]
  have ef : (F Real.pi).det = -(F 0).det := by
    unfold F
    rw [ep, ← dp, Matrix.mul_assoc, det_mul, ed, neg_one_mul]
  have hz : (0 : ℝ) ∈ Set.uIcc (F 0).det (F Real.pi).det := by
    rw [ef,Set.mem_uIcc]
    rcases le_total (F 0).det 0 with h'|h'
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc hc.matrix_det.continuousOn hz
  exact hn t ht

lemma emptyBlock {m : ℕ} (E : Matrix (Fin m) (Fin m) LaurentC) :
    blockDiagIdem E (1 : Matrix (Fin 0) (Fin 0) LaurentC) = E := by
  apply Matrix.ext
  intro i j
  simp [blockDiagIdem]

end OMA.Aux_mo_506951

open OMA.Aux_mo_506951

theorem OMA.solution : type_of% @OMA.S_mo_506951.main := by
  refine ⟨splitB, ?_, ?_, ?_⟩
  · obtain ⟨U,W,h,g⟩ := isoB
    have e : W * U = 1 := by
      rw [g]
      ext i j
      fin_cases i; fin_cases j; rfl
    have hh : (mobiusIdem * mobiusIdem).map realCircleSubring.subtype =
        mobiusIdem.map realCircleSubring.subtype := by
      rw [Matrix.map_mul]
      change mobiusIdem.map Subtype.val * mobiusIdem.map Subtype.val =
        mobiusIdem.map Subtype.val
      rw [← h, Matrix.mul_assoc, ← Matrix.mul_assoc W, e, Matrix.one_mul]
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M => M i j) hh)
  · refine ⟨0, ?_⟩
    rw [emptyBlock,emptyBlock]
    exact isoB
  · rintro ⟨k,U,W,h,_⟩
    apply obstruction (k := k) (U.submatrix finSumFinEquiv finSumFinEquiv)
      (W.submatrix finSumFinEquiv finSumFinEquiv)
    rw [submatrix_mul_equiv,h,blocks]
