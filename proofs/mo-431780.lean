import OMAStatements.S_mo_431780
import Mathlib

/-! LLL potential. Size reductions multiply each prefix block by a transvection (determinant 1),
an adjacent exchange permutes the columns of every prefix block except the j-th, so only the
j-th Gram determinant changes and the swap test bounds it. For the lower bound, A = B U with U an
integer matrix of nonzero determinant; the j-th Gram determinant of B U_j is at least
lam^j det(U_jᵀ U_j) and the latter is a positive integer. -/

namespace OMA.X431780

open Matrix OMA.S_mo_431780

noncomputable def pf {n : ℕ} (A : Mat n) (j : Fin n) : Matrix (Fin n) (Fin j.val) ℝ :=
  A.submatrix id (fun k : Fin j.val => (⟨k.val, lt_trans k.isLt j.isLt⟩ : Fin n))

theorem pd_eq {n : ℕ} (A : Mat n) (j : Fin n) : prefixDet A j = ((pf A j)ᵀ * pf A j).det := rfl

theorem gram_mul {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    ((X * T)ᵀ * (X * T)).det = T.det ^ 2 * (Xᵀ * X).det := by
  have : (X * T)ᵀ * (X * T) = Tᵀ * (Xᵀ * X) * T := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [this, det_mul, det_mul, det_transpose]; ring

theorem gram_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ (Xᵀ * X).det := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

theorem pd_nonneg {n : ℕ} (A : Mat n) (j : Fin n) : 0 ≤ prefixDet A j := gram_nonneg _

theorem reduce_pd {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i < j) (k : ℤ) (m : Fin n) :
    prefixDet (reduce A i j k) m = prefixDet A m := by
  rw [pd_eq, pd_eq]
  by_cases hm : m.val ≤ j.val
  · have : pf (reduce A i j k) m = pf A m := by
      ext r c
      have hc : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [pf, reduce, hc]
    rw [this]
  · have hi : i.val < m.val := by
      have := Fin.lt_def.mp hij; omega
    have hj : j.val < m.val := by omega
    have : pf (reduce A i j k) m =
        pf A m * transvection (⟨i.val, hi⟩ : Fin m.val) ⟨j.val, hj⟩ (-(k : ℝ)) := by
      ext r c
      simp only [pf, reduce, transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
        Matrix.submatrix_apply, id]
      rw [Matrix.mul_apply]
      by_cases hc : c.val = j.val
      · have hc' : c = ⟨j.val, hj⟩ := Fin.ext hc
        have hc2 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) = j := Fin.ext hc
        subst hc'
        simp [Matrix.single_apply, hc2, Finset.sum_ite_eq', sub_eq_add_neg, mul_comm]
      · have hc2 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := by
          intro h; exact hc (congrArg Fin.val h)
        have hc3 : (⟨j.val, hj⟩ : Fin m.val) ≠ c := by
          intro h; exact hc (congrArg Fin.val h).symm
        simp [Matrix.single_apply, hc2, hc3]
    rw [this, gram_mul, det_transvection_of_ne]
    · ring
    · intro h; have := congrArg Fin.val h; simp at this; have := Fin.lt_def.mp hij; omega

theorem gram_perm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) :
    ((X.submatrix id σ)ᵀ * X.submatrix id σ).det = (Xᵀ * X).det := by
  have : (X.submatrix id σ)ᵀ * X.submatrix id σ = (Xᵀ * X).submatrix σ σ := by
    ext r c; simp [Matrix.mul_apply]
  rw [this, det_submatrix_equiv_self]

theorem exch_pd {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i.val + 1 = j.val) (m : Fin n)
    (hm : m ≠ j) : prefixDet (exchange A i j) m = prefixDet A m := by
  rw [pd_eq, pd_eq]
  by_cases hmi : m.val ≤ i.val
  · have : pf (exchange A i j) m = pf A m := by
      ext r c
      have h1 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [pf, exchange, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [this]
  · have hmj : j.val < m.val := by
      have : m.val ≠ j.val := fun h => hm (Fin.ext h)
      omega
    have hi : i.val < m.val := by omega
    have : pf (exchange A i j) m =
        (pf A m).submatrix id (Equiv.swap (⟨i.val, hi⟩ : Fin m.val) ⟨j.val, hmj⟩) := by
      ext r c
      simp only [pf, exchange, Matrix.submatrix_apply, id]
      congr 1
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      by_cases h1 : c.val = i.val
      · have e1 : c = ⟨i.val, hi⟩ := Fin.ext h1
        subst e1; simp
      · by_cases h2 : c.val = j.val
        · have e2 : c = ⟨j.val, hmj⟩ := Fin.ext h2
          subst e2
          have : (⟨j.val, hmj⟩ : Fin m.val) ≠ ⟨i.val, hi⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [this]
        · have e1 : c ≠ ⟨i.val, hi⟩ := fun h => h1 (congrArg Fin.val h)
          have e2 : c ≠ ⟨j.val, hmj⟩ := fun h => h2 (congrArg Fin.val h)
          have f1 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ i := fun h => h1 (congrArg Fin.val h)
          have f2 : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := fun h => h2 (congrArg Fin.val h)
          simp [e1, e2, f1, f2]
    rw [this, gram_perm]

theorem pot_exch {n : ℕ} (δ : ℝ) (A : Mat n) (i j : Fin n) (hij : i.val + 1 = j.val)
    (test : prefixDet (exchange A i j) j < δ * prefixDet A j) :
    potential (exchange A i j) ≤ δ * potential A := by
  unfold potential
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun m => prefixDet A m) (Finset.mem_univ j)]
  have hP : ∏ m ∈ Finset.univ.erase j, prefixDet (exchange A i j) m =
      ∏ m ∈ Finset.univ.erase j, prefixDet A m := by
    apply Finset.prod_congr rfl
    intro m hm
    exact exch_pd A i j hij m (Finset.ne_of_mem_erase hm)
  rw [hP]
  have h0 : 0 ≤ ∏ m ∈ Finset.univ.erase j, prefixDet A m :=
    Finset.prod_nonneg (fun m _ => pd_nonneg A m)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right test.le h0

theorem pot_reduce {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i < j) (k : ℤ) :
    potential (reduce A i j k) = potential A := by
  unfold potential
  exact Finset.prod_congr rfl (fun m _ => reduce_pd A i j hij k m)

theorem upper {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (B A : Mat n) (s : ℕ) (h : Run δ B A s) :
    potential A ≤ δ ^ s * potential B := by
  induction h with
  | initial => simp
  | size h i j hij k ih => rw [pot_reduce _ i j hij k]; exact ih
  | swap h i j hij test ih =>
    calc _ ≤ δ * potential _ := pot_exch δ _ i j hij test
      _ ≤ δ * (δ ^ _ * potential B) := mul_le_mul_of_nonneg_left ih hδ
      _ = _ := by ring

theorem core0 {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : Fin m → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ K *ᵥ x) : c ^ m ≤ K.det := by
  rw [hK.det_eq_prod_eigenvalues]
  have he : ∀ i, c ≤ hK.eigenvalues i := by
    intro i
    have h1 := hK.eigenvalues_eq i
    have hn := hK.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    have hv : (⇑(hK.eigenvectorBasis i)) ⬝ᵥ (⇑(hK.eigenvectorBasis i)) = 1 := by
      rw [← hn]; simp [dotProduct, sq]
    have := h (⇑(hK.eigenvectorBasis i))
    rw [hv, mul_one] at this
    simp at h1
    rw [h1]; exact this
  calc c ^ m = ∏ _i : Fin m, c := by simp
    _ ≤ ∏ i, (hK.eigenvalues i : ℝ) := Finset.prod_le_prod (fun _ _ => hc) (fun i _ => he i)
    _ = _ := by simp

theorem symm_dot {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (hT : Tᵀ = T) (x w : Fin m → ℝ) :
    x ⬝ᵥ T *ᵥ w = (T *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec]; conv_rhs => rw [← hT, mulVec_transpose]

theorem gramq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (Xᵀ * X) *ᵥ x = (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

open scoped MatrixOrder in
theorem core {m : ℕ} (H N : Matrix (Fin m) (Fin m) ℝ) (hN : N.PosDef) (hH : H.IsHermitian)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ x : Fin m → ℝ, c * (x ⬝ᵥ N *ᵥ x) ≤ x ⬝ᵥ H *ᵥ x) :
    c ^ m * N.det ≤ H.det := by
  have hN0 : 0 ≤ N := Matrix.nonneg_iff_posSemidef.mpr hN.posSemidef
  have hSS : CFC.sqrt N * CFC.sqrt N = N := CFC.sqrt_mul_sqrt_self N hN0
  have hS0 : (CFC.sqrt N).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg N)
  set S := CFC.sqrt N with hSdef
  have hST : Sᵀ = S := by
    have := hS0.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hdetN : 0 < N.det := hN.det_pos
  have hdS : S.det * S.det = N.det := by rw [← det_mul, hSS]
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, zero_mul] at hdS; linarith)
  set T := S⁻¹ with hTdef
  have hTS : T * S = 1 := nonsing_inv_mul S hSu
  have hST1 : S * T = 1 := mul_nonsing_inv S hSu
  have hTT : Tᵀ = T := by rw [hTdef, transpose_nonsing_inv, hST]
  have hHT : Hᵀ = H := by
    have := hH; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set K := T * H * T with hKdef
  have hK : K.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hKdef, transpose_mul, transpose_mul,
      hTT, hHT, Matrix.mul_assoc]
  have hq : ∀ x : Fin m → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ K *ᵥ x := by
    intro x
    have e1 : x ⬝ᵥ K *ᵥ x = (T *ᵥ x) ⬝ᵥ H *ᵥ (T *ᵥ x) := by
      rw [hKdef, ← mulVec_mulVec, ← mulVec_mulVec, symm_dot T hTT]
    have e2 : (T *ᵥ x) ⬝ᵥ N *ᵥ (T *ᵥ x) = x ⬝ᵥ x := by
      rw [← hSS, ← mulVec_mulVec, symm_dot S hST, mulVec_mulVec, hST1, one_mulVec]
    rw [e1, ← e2]; exact h _
  have h0 := core0 K hK c hc hq
  have hdK : K.det = T.det * H.det * T.det := by rw [hKdef, det_mul, det_mul]
  have hTSd : T.det * S.det = 1 := by rw [← det_mul, hTS, det_one]
  have hSS0 : 0 ≤ S.det * S.det := mul_self_nonneg _
  calc c ^ m * N.det = c ^ m * (S.det * S.det) := by rw [hdS]
    _ ≤ K.det * (S.det * S.det) := mul_le_mul_of_nonneg_right h0 hSS0
    _ = H.det * (T.det * S.det) ^ 2 := by rw [hdK]; ring
    _ = H.det := by rw [hTSd]; ring

theorem lower_pd {n : ℕ} (B : Mat n) (lam : ℝ) (hlam : 0 < lam) (hc : Coercive B lam)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : U.det ≠ 0) (m : Fin n) :
    lam ^ m.val ≤ prefixDet (B * U.map (Int.castRingHom ℝ)) m := by
  set f : Fin m.val → Fin n := fun k => ⟨k.val, lt_trans k.isLt m.isLt⟩ with hf
  set Mz : Matrix (Fin n) (Fin m.val) ℤ := U.submatrix id f with hMz
  set Y : Matrix (Fin n) (Fin m.val) ℝ := Mz.map (Int.castRingHom ℝ) with hY
  have hpf : pf (B * U.map (Int.castRingHom ℝ)) m = B * Y := by
    ext r c; simp [pf, Y, Mz, f, Matrix.mul_apply]
  rw [pd_eq, hpf]
  have hUinj : Function.Injective (U.map (Int.castRingHom ℝ)).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    have : (U.map (Int.castRingHom ℝ)).det = ((U.det : ℤ) : ℝ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [this]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hU)
  set E : Matrix (Fin n) (Fin m.val) ℝ := fun r c => if r = f c then 1 else 0 with hE
  have hYE : Y = U.map (Int.castRingHom ℝ) * E := by
    ext r c
    rw [Matrix.mul_apply]
    simp [hY, hMz, hE]
  have hEinj : Function.Injective E.mulVec := by
    intro x y hxy
    funext c
    have := congrFun hxy (f c)
    simpa [E, mulVec, dotProduct, f, Fin.val_inj] using this
  have hYinj : Function.Injective Y.mulVec := by
    rw [hYE]; intro x y hxy
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
    exact hEinj (hUinj hxy)
  have hNpd : (Yᵀ * Y).PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self Y hYinj
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hN1 : 1 ≤ (Yᵀ * Y).det := by
    have hYY : Yᵀ * Y = (Mzᵀ * Mz).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul, transpose_map]
    have e : (Yᵀ * Y).det = (((Mzᵀ * Mz).det : ℤ) : ℝ) := by
      rw [hYY, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    have hpos := hNpd.det_pos
    rw [e] at hpos ⊢
    have h1 : (0:ℤ) < (Mzᵀ * Mz).det := by exact_mod_cast hpos
    have h2 : (1:ℤ) ≤ (Mzᵀ * Mz).det := by omega
    exact_mod_cast h2
  have hH : ((B * Y)ᵀ * (B * Y)).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self (B * Y)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hq : ∀ x : Fin m.val → ℝ, lam * (x ⬝ᵥ (Yᵀ * Y) *ᵥ x) ≤ x ⬝ᵥ ((B * Y)ᵀ * (B * Y)) *ᵥ x := by
    intro x
    rw [gramq, gramq, ← mulVec_mulVec]
    have := hc (Y *ᵥ x)
    simpa [dotProduct, sq] using this
  have hcore := core _ _ hNpd hH lam hlam.le hq
  have hlm : 0 < lam ^ m.val := pow_pos hlam _
  calc lam ^ m.val = lam ^ m.val * 1 := by ring
    _ ≤ lam ^ m.val * (Yᵀ * Y).det := mul_le_mul_of_nonneg_left hN1 hlm.le
    _ ≤ _ := hcore

theorem lower {n : ℕ} (B : Mat n) (lam : ℝ) (hlam : 0 < lam) (hc : Coercive B lam)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : U.det ≠ 0) :
    lam ^ (n * (n - 1) / 2) ≤ potential (B * U.map (Int.castRingHom ℝ)) := by
  unfold potential
  have hs : ∑ j : Fin n, j.val = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j), Finset.sum_range_id]
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun m _ => lower_pd B lam hlam hc U hU m)

theorem reduce_eq {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i ≠ j) (k : ℤ) :
    reduce A i j k = A * (transvection i j (-k)).map (Int.castRingHom ℝ) := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hc : c = j
  · subst hc
    simp [reduce, transvection, Matrix.one_apply, Matrix.single_apply, Finset.sum_add_distrib,
      mul_add, Finset.sum_ite_eq', Finset.sum_ite_eq, hij, sub_eq_add_neg, mul_comm]
  · simp [reduce, transvection, Matrix.one_apply, Matrix.single_apply, Finset.sum_add_distrib,
      mul_add, Finset.sum_ite_eq', Finset.sum_ite_eq, hc, Ne.symm hc]

theorem inv {n : ℕ} (δ : ℝ) (B A : Mat n) (s : ℕ) (h : Run δ B A s) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, U.det ≠ 0 ∧ A = B * U.map (Int.castRingHom ℝ) := by
  induction h with
  | initial => exact ⟨1, by simp, by simp⟩
  | size h i j hij k ih =>
    obtain ⟨U, hU, hA⟩ := ih
    refine ⟨U * transvection i j (-k), ?_, ?_⟩
    · rw [det_mul, det_transvection_of_ne _ _ (ne_of_lt hij)]; simpa using hU
    · rw [hA, reduce_eq _ i j (ne_of_lt hij), Matrix.map_mul, Matrix.mul_assoc]
  | swap h i j hij test ih =>
    obtain ⟨U, hU, hA⟩ := ih
    refine ⟨U.submatrix id (Equiv.swap i j), ?_, ?_⟩
    · rw [det_permute']; exact mul_ne_zero (Units.ne_zero _) hU
    · rw [hA]; ext r c; simp [exchange, Matrix.mul_apply]

theorem coercive {n : ℕ} (B : Mat n) (hB : B.det ≠ 0) : ∃ lam : ℝ, 0 < lam ∧ Coercive B lam := by
  have hWB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hF : 0 ≤ ∑ i, ∑ k, B⁻¹ i k ^ 2 := by positivity
  refine ⟨1 / ((∑ i, ∑ k, B⁻¹ i k ^ 2) + 1), by positivity, ?_⟩
  intro x
  have hx : x = B⁻¹ *ᵥ (B *ᵥ x) := by rw [mulVec_mulVec, hWB, one_mulVec]
  have hy : 0 ≤ ∑ i, (B *ᵥ x) i ^ 2 := by positivity
  have key : ∑ i, (x i) ^ 2 ≤ (∑ i, ∑ k, B⁻¹ i k ^ 2) * ∑ i, (B *ᵥ x) i ^ 2 := by
    conv_lhs => rw [hx]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp only [mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

end OMA.X431780

open OMA.X431780 in
theorem OMA.solution : type_of% @OMA.S_mo_431780.main := by
  intro n B hB
  refine ⟨coercive B hB, ?_⟩
  intro lam δ hlam hc hδ1 hδ2 A s h
  refine ⟨?_, upper δ (by linarith) B A s h⟩
  obtain ⟨U, hU, rfl⟩ := inv δ B A s h
  exact lower B lam hlam hc U hU
