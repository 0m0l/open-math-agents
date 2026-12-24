import OMAStatements.S_mo_424831

-- Problem: Smallest eigenvalue separation in the Gaussian ensemble of random matrices
-- Upstream: formal-conjectures statements/mo-424831.lean:0 (declaration OMA.S_mo_424831.main)
-- Credit: @SirMacke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
abbrev Off (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}

def skew {N : ℕ} (o : Off N → ℝ) : Mat N := fun i j =>
  if h : i < j then o ⟨(i, j), h⟩ else if h : j < i then - o ⟨(j, i), h⟩ else 0

def unsk {N : ℕ} (M : Mat N) : Off N → ℝ := fun p => M p.1.1 p.1.2

noncomputable def cay {N : ℕ} (M : Mat N) : Mat N := (1 + M)⁻¹ * (1 - M)

def sg {N : ℕ} (e : Fin N → Bool) : Fin N → ℝ := fun i => if e i then 1 else -1

lemma sg_mul {N : ℕ} (e : Fin N → Bool) (i : Fin N) : sg e i * sg e i = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma skew_transpose {N : ℕ} (o : Off N → ℝ) : (skew o)ᵀ = - skew o := by
  ext i j
  simp only [skew, Matrix.transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_gt h]
  · subst h; simp
  · simp [h, not_lt_of_gt h]

lemma unsk_skew {N : ℕ} (o : Off N → ℝ) : unsk (skew o) = o := by
  ext p
  simp [unsk, skew, p.2]

lemma skew_unsk {N : ℕ} (M : Mat N) (h : Mᵀ = -M) : skew (unsk M) = M := by
  have h' : ∀ i j, M j i = - M i j := fun i j => by
    have := congrFun (congrFun h i) j; simpa using this
  ext i j
  simp only [skew, unsk]
  split_ifs with h1 h2
  · rfl
  · rw [h' i j]; simp
  · have : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    subst this
    have := h' i i; linarith

lemma isUnit_one_add {N : ℕ} (M : Mat N) (h : Mᵀ = -M) : IsUnit (1 + M).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : v ⬝ᵥ (M *ᵥ v) = 0 := by
    have : v ⬝ᵥ (M *ᵥ v) = - (v ⬝ᵥ (M *ᵥ v)) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    linarith
  have h2 : v ⬝ᵥ ((1 + M) *ᵥ v) = 0 := by rw [hz]; simp
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, h1, add_zero] at h2
  exact hv (dotProduct_self_eq_zero.1 h2)

lemma cay_orth {N : ℕ} (M : Mat N) (h : Mᵀ = -M) : (cay M)ᵀ * cay M = 1 := by
  have u1 := isUnit_one_add M h
  have u2 : IsUnit (1 - M).det := by
    have := isUnit_one_add (-M) (by rw [Matrix.transpose_neg, h])
    rwa [← sub_eq_add_neg] at this
  have e : (cay M)ᵀ = (1 + M) * (1 - M)⁻¹ := by
    unfold cay
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    simp [h, sub_eq_add_neg]
  have c : (1 - M)⁻¹ * (1 + M)⁻¹ = (1 + M)⁻¹ * (1 - M)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]
    congr 1; noncomm_ring
  rw [e]
  unfold cay
  calc (1 + M) * (1 - M)⁻¹ * ((1 + M)⁻¹ * (1 - M))
      = (1 + M) * ((1 - M)⁻¹ * (1 + M)⁻¹) * (1 - M) := by simp only [Matrix.mul_assoc]
    _ = ((1 + M) * (1 + M)⁻¹) * ((1 - M)⁻¹ * (1 - M)) := by rw [c]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ u1, Matrix.nonsing_inv_mul _ u2, one_mul]

lemma cay_cay {N : ℕ} (M : Mat N) (u : IsUnit (1 + M).det) : cay (cay M) = M := by
  have i1 := Matrix.nonsing_inv_mul _ u
  have i2 := Matrix.mul_nonsing_inv _ u
  have e1 : 1 + cay M = (2 : ℝ) • (1 + M)⁻¹ := by
    unfold cay
    calc 1 + (1 + M)⁻¹ * (1 - M) = (1 + M)⁻¹ * (1 + M) + (1 + M)⁻¹ * (1 - M) := by rw [i1]
      _ = (1 + M)⁻¹ * ((2 : ℝ) • 1) := by rw [← Matrix.mul_add]; congr 1; rw [two_smul]; abel
      _ = _ := by simp
  have e2 : 1 - cay M = (2 : ℝ) • ((1 + M)⁻¹ * M) := by
    unfold cay
    calc 1 - (1 + M)⁻¹ * (1 - M) = (1 + M)⁻¹ * (1 + M) - (1 + M)⁻¹ * (1 - M) := by rw [i1]
      _ = (1 + M)⁻¹ * ((2 : ℝ) • M) := by rw [← Matrix.mul_sub]; congr 1; rw [two_smul]; abel
      _ = _ := by simp
  have e3 : (1 + cay M)⁻¹ = (1 / 2 : ℝ) • (1 + M) := by
    apply Matrix.inv_eq_left_inv
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, i2, smul_smul]; norm_num
  rw [cay, e3, e2, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, i2, smul_smul]; norm_num

lemma cay_skew {N : ℕ} (Q : Mat N) (hQ : Qᵀ * Q = 1) (u : IsUnit (1 + Q).det) :
    (cay Q)ᵀ = - cay Q := by
  have u' : IsUnit (1 + Qᵀ).det := by
    have : (1 + Qᵀ) = (1 + Q)ᵀ := by simp
    rw [this, Matrix.det_transpose]; exact u
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have e : (cay Q)ᵀ = (1 - Qᵀ) * (1 + Qᵀ)⁻¹ := by
    unfold cay
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]; simp
  have k : (1 + Q) * (1 - Qᵀ) = -((1 - Q) * (1 + Qᵀ)) := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub Q, Matrix.mul_add Q, hQ']
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  rw [e, cay]
  calc (1 - Qᵀ) * (1 + Qᵀ)⁻¹
      = ((1 + Q)⁻¹ * (1 + Q)) * (1 - Qᵀ) * (1 + Qᵀ)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ u, Matrix.one_mul]
    _ = (1 + Q)⁻¹ * ((1 + Q) * (1 - Qᵀ)) * (1 + Qᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = -((1 + Q)⁻¹ * (1 - Q) * ((1 + Qᵀ) * (1 + Qᵀ)⁻¹)) := by
        rw [k]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ u', Matrix.mul_one]

lemma exists_sign : ∀ {N : ℕ} (M : Mat N), ∃ e : Fin N → Bool,
    (Matrix.diagonal (sg e) + M).det ≠ 0
  | 0, M => ⟨fun _ => true, by simp⟩
  | N + 1, M => by
    obtain ⟨e, he⟩ := exists_sign (M.submatrix Fin.succ Fin.succ)
    by_contra hcon
    push Not at hcon
    have h1 := hcon (Fin.cons true e)
    have h2 := hcon (Fin.cons false e)
    rw [Matrix.det_succ_row_zero] at h1 h2
    have hs : ∀ (b : Bool) (j : Fin (N + 1)),
        (Matrix.diagonal (sg (Fin.cons b e : Fin (N + 1) → Bool)) + M).submatrix Fin.succ j.succAbove
        = (Matrix.diagonal (sg (Fin.cons true e : Fin (N + 1) → Bool)) + M).submatrix Fin.succ
          j.succAbove := by
      intro b j
      ext a c
      simp [Matrix.diagonal_apply, sg]
    have h3 := sub_eq_zero.2 (h1.trans h2.symm)
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at h3
    · rw [hs false 0] at h3
      have hz : (Matrix.diagonal (sg (Fin.cons true e : Fin (N + 1) → Bool)) + M).submatrix
          Fin.succ (0 : Fin (N + 1)).succAbove
          = Matrix.diagonal (sg e) + M.submatrix Fin.succ Fin.succ := by
        ext a c
        simp [Matrix.diagonal_apply, sg]
      rw [hz] at h3
      simp [sg] at h3
      apply he
      linarith
    · intro j _
      rw [hs false j.succ]
      simp [(Fin.succ_ne_zero j).symm]

lemma exists_sign_orth {N : ℕ} (Q : Mat N) :
    ∃ e : Fin N → Bool, IsUnit (1 + Q * Matrix.diagonal (sg e)).det := by
  obtain ⟨e, he⟩ := exists_sign Q
  refine ⟨e, ?_⟩
  have h1 : Matrix.diagonal (sg e) * Matrix.diagonal (sg e) = (1 : Mat N) := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [sg_mul]
  have : 1 + Q * Matrix.diagonal (sg e) = (Matrix.diagonal (sg e) + Q) * Matrix.diagonal (sg e) := by
    rw [Matrix.add_mul, h1]
  rw [this, Matrix.det_mul, isUnit_iff_ne_zero]
  refine mul_ne_zero he ?_
  intro h0
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0] at this
  simp at this

end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

lemma antitone_ext {N : ℕ} {f g : Fin N → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hp : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    simpa [Fin.univ_val_map] using h
  have := hp.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1)
    (List.pairwise_ofFn.2 fun i j hij => hf hij.le) (List.pairwise_ofFn.2 fun i j hij => hg hij.le)
  exact List.ofFn_injective this

lemma symm_isHermitian {N : ℕ} (a : MatrixEntries N) : (symmetricMatrix a).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (symmetricMatrix a).transpose = symmetricMatrix a
  ext row col
  simp [symmetricMatrix, min_comm, max_comm]

lemma eigenvalue_antitone {N : ℕ} (a : MatrixEntries N) : Antitone (eigenvalue a) := by
  intro i j hij
  exact (symm_isHermitian a).eigenvalues₀_antitone (Fin.le_def.2 (Fin.le_def.1 hij))

lemma eigenvalue_perm {N : ℕ} (a : MatrixEntries N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, (symm_isHermitian a).eigenvalues i = eigenvalue a (σ i) := by
  refine ⟨((Fintype.equivOfCardEq (Fintype.card_fin _)).symm : Fin N ≃ Fin (Fintype.card (Fin N))).trans
    (finCongr (Fintype.card_fin N)), fun i => ?_⟩
  rfl

lemma exists_decomp {N : ℕ} (a : MatrixEntries N) : ∃ Q : Mat N, Qᵀ * Q = 1 ∧
    symmetricMatrix a = Q * Matrix.diagonal (eigenvalue a) * Qᵀ := by
  obtain ⟨σ, hσ⟩ := eigenvalue_perm a
  set hA := symm_isHermitian a
  set U : Mat N := (hA.eigenvectorUnitary : Mat N) with hU
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hs : symmetricMatrix a = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  refine ⟨U.submatrix id σ.symm, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hUU]
    simp
  · have : Matrix.diagonal (eigenvalue a) = (Matrix.diagonal hA.eigenvalues).submatrix σ.symm σ.symm := by
      rw [Matrix.submatrix_diagonal_equiv]
      congr 1; ext i; simp [hσ]
    rw [this, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← hs]
    simp

lemma eigenvalue_of_decomp {N : ℕ} (a : MatrixEntries N) (Q : Mat N) (l : Fin N → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : Antitone l)
    (h : symmetricMatrix a = Q * Matrix.diagonal l * Qᵀ) : eigenvalue a = l := by
  obtain ⟨P, hP, hd⟩ := exists_decomp a
  have key : ∀ (Q : Mat N) (l : Fin N → ℝ), Qᵀ * Q = 1 →
      symmetricMatrix a = Q * Matrix.diagonal l * Qᵀ →
      (symmetricMatrix a).charpoly.roots = Multiset.map l Finset.univ.val := by
    intro Q l hQ h
    have : (symmetricMatrix a).charpoly = (Matrix.diagonal l).charpoly := by
      rw [h, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]
    rw [this, Matrix.charpoly_diagonal]
    exact Polynomial.roots_multiset_prod_X_sub_C (Multiset.map l Finset.univ.val) |> fun h => by
      simpa [Finset.prod, Function.comp_def] using h
  exact antitone_ext (eigenvalue_antitone a) hl ((key P _ hP hd).symm.trans (key Q l hQ h))

lemma trace_sq {N : ℕ} (a : MatrixEntries N) :
    ((symmetricMatrix a) ^ 2).trace = ∑ i, eigenvalue a i ^ 2 := by
  obtain ⟨Q, hQ, hd⟩ := exists_decomp a
  have : (symmetricMatrix a) ^ 2 = Q * (Matrix.diagonal (eigenvalue a) *
      Matrix.diagonal (eigenvalue a) * Qᵀ) := by
    rw [hd, pow_two]
    calc _ = Q * Matrix.diagonal (eigenvalue a) * (Qᵀ * Q) * Matrix.diagonal (eigenvalue a) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [pow_two]

/-- two orthogonal diagonalisations with the same simple spectrum differ by signs -/
lemma decomp_unique {N : ℕ} (P Q : Mat N) (l : Fin N → ℝ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (hl : Function.Injective l)
    (h : P * Matrix.diagonal l * Pᵀ = Q * Matrix.diagonal l * Qᵀ) :
    ∃ e : Fin N → Bool, Q = P * Matrix.diagonal (sg e) := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.1 hP
  set R := Pᵀ * Q with hR
  have hc : Matrix.diagonal l * R = R * Matrix.diagonal l := by
    calc Matrix.diagonal l * R = (Pᵀ * P) * Matrix.diagonal l * Pᵀ * Q := by
          rw [hP]; simp only [Matrix.mul_assoc, Matrix.one_mul, hR]
      _ = Pᵀ * (P * Matrix.diagonal l * Pᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * Q * Matrix.diagonal l * (Qᵀ * Q) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  have hoff : ∀ i j, i ≠ j → R i j = 0 := by
    intro i j hij
    have := congrFun (congrFun hc i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    have h2 : (l i - l j) * R i j = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (hl (sub_eq_zero.1 h3)) hij
    · exact h3
  have hRd : R = Matrix.diagonal (fun i => R i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
  have hRR : Rᵀ * R = 1 := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Qᵀ * P * (Pᵀ * Q) = Qᵀ * (P * Pᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP', Matrix.mul_one, hQ]
  have hsq : ∀ i, R i i = 1 ∨ R i i = -1 := by
    intro i
    have := congrFun (congrFun hRR i) i
    rw [hRd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at this
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
    exact mul_self_eq_one_iff.1 this
  refine ⟨fun i => decide (R i i = 1), ?_⟩
  have : Matrix.diagonal (sg fun i => decide (R i i = 1)) = R := by
    rw [hRd]
    congr 1; ext i
    rcases hsq i with h1 | h1 <;> simp [sg, h1]
    norm_num
  rw [this, hR, ← Matrix.mul_assoc, hP', Matrix.one_mul]

end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

section deriv
open scoped Matrix.Norms.Operator

noncomputable def lam {N : ℕ} : MatrixEntries N →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj ⟨(i, i), le_rfl⟩

noncomputable def off {N : ℕ} : MatrixEntries N →L[ℝ] (Off N → ℝ) :=
  ContinuousLinearMap.pi fun p => EuclideanSpace.proj ⟨p.1, p.2.le⟩

lemma lam_apply {N : ℕ} (x : MatrixEntries N) (i : Fin N) : lam x i = x ⟨(i, i), le_rfl⟩ := rfl
lemma off_apply {N : ℕ} (x : MatrixEntries N) (p : Off N) : off x p = x ⟨p.1, p.2.le⟩ := rfl

noncomputable def toE {N : ℕ} : Mat N →ₗ[ℝ] MatrixEntries N where
  toFun M := WithLp.toLp 2 (fun p => M p.1.1 p.1.2)
  map_add' a b := by ext p; simp
  map_smul' c a := by ext p; simp

lemma toE_apply {N : ℕ} (M : Mat N) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    toE M p = M p.1.1 p.1.2 := rfl

lemma symm_toE {N : ℕ} (M : Mat N) (h : Mᵀ = M) : symmetricMatrix (toE M) = M := by
  have h' : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun h i) j
  ext i j
  simp only [symmetricMatrix, toE_apply]
  rcases le_total i j with hij | hij
  · simp [hij]
  · simp [hij, h' i j]

lemma toE_symm {N : ℕ} (a : MatrixEntries N) : toE (symmetricMatrix a) = a := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [toE_apply, symmetricMatrix]
  have h : (⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩ :
      {ij : Fin N × Fin N // ij.1 ≤ ij.2}) = ⟨(i, j), hij⟩ :=
    Subtype.ext (Prod.ext (min_eq_left hij) (max_eq_right hij))
  exact congrArg (fun p => a p) h

noncomputable def symL {N : ℕ} : MatrixEntries N →ₗ[ℝ] Mat N where
  toFun := symmetricMatrix
  map_add' a b := by ext i j; simp [symmetricMatrix]
  map_smul' c a := by ext i j; simp [symmetricMatrix]

noncomputable def skewL {N : ℕ} : (Off N → ℝ) →L[ℝ] Mat N := LinearMap.toContinuousLinearMap
  { toFun := skew
    map_add' := fun a b => by
      ext i j; simp only [skew, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun c a => by
      ext i j
      simp only [skew, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring }

lemma skewL_apply {N : ℕ} (o : Off N → ℝ) : skewL o = skew o := rfl

noncomputable def trL {N : ℕ} : Mat N →L[ℝ] Mat N := LinearMap.toContinuousLinearMap
  { toFun := Matrix.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma trL_apply {N : ℕ} (o : Mat N) : trL o = oᵀ := rfl

noncomputable def diagL {N : ℕ} : (Fin N → ℝ) →L[ℝ] Mat N := LinearMap.toContinuousLinearMap
  { toFun := Matrix.diagonal
    map_add' := fun a b => (Matrix.diagonal_add a b).symm
    map_smul' := fun c a => by ext i j; simp [Matrix.diagonal_apply] }

lemma diagL_apply {N : ℕ} (o : Fin N → ℝ) : diagL o = Matrix.diagonal o := rfl

noncomputable def Qo {N : ℕ} (o : Off N → ℝ) : Mat N := cay (skew o)

lemma Qo_orth {N : ℕ} (o : Off N → ℝ) : (Qo o)ᵀ * Qo o = 1 := cay_orth _ (skew_transpose o)
lemma Qo_orth' {N : ℕ} (o : Off N → ℝ) : Qo o * (Qo o)ᵀ = 1 := mul_eq_one_comm.1 (Qo_orth o)

lemma Qo_diff {N : ℕ} : Differentiable ℝ (Qo : (Off N → ℝ) → Mat N) := by
  have : CompleteSpace (Mat N) := FiniteDimensional.complete ℝ (Mat N)
  intro o
  have u : IsUnit (1 + skewL o) := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_one_add _ (skew_transpose o))
  have h1 : DifferentiableAt ℝ (fun o : Off N → ℝ => 1 + skewL o) o :=
    (differentiableAt_const _).add skewL.differentiableAt
  have h2 : DifferentiableAt ℝ (fun o : Off N → ℝ => 1 - skewL o) o :=
    (differentiableAt_const _).sub skewL.differentiableAt
  have h3 : DifferentiableAt ℝ (Ring.inverse : Mat N → Mat N) (1 + skewL o) :=
    differentiableAt_inverse u
  have h4 := (h3.comp o h1).mul h2
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Qo, cay, Matrix.nonsing_inv_eq_ringInverse]
  rfl

noncomputable def om {N : ℕ} (o v : Off N → ℝ) : Mat N := (Qo o)ᵀ * fderiv ℝ Qo o v

lemma dQ_eq {N : ℕ} (o v : Off N → ℝ) : fderiv ℝ Qo o v = Qo o * om o v := by
  rw [om, ← Matrix.mul_assoc, Qo_orth', Matrix.one_mul]

lemma om_skew {N : ℕ} (o v : Off N → ℝ) : (om o v)ᵀ = - om o v := by
  have h1 := (Qo_diff o).hasFDerivAt
  have h2 : HasFDerivAt (fun o : Off N → ℝ => trL (Qo o)) (trL.comp (fderiv ℝ Qo o)) o :=
    trL.hasFDerivAt.comp o h1
  have h3 := h2.mul' h1
  have h4 : (fun y : Off N → ℝ => trL (Qo y) * Qo y) = fun _ => 1 := by
    ext1 y; exact Qo_orth y
  have h5 := h3.unique (h4 ▸ hasFDerivAt_const (1 : Mat N) o)
  have h6 := DFunLike.congr_fun h5 v
  simp [trL_apply] at h6
  rw [om, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right h6

noncomputable def Psi {N : ℕ} (x : MatrixEntries N) : MatrixEntries N :=
  toE (Qo (off x) * Matrix.diagonal (lam x) * (Qo (off x))ᵀ)

noncomputable def Rm {N : ℕ} (o : Off N → ℝ) : MatrixEntries N →ₗ[ℝ] MatrixEntries N :=
  toE ∘ₗ (LinearMap.mulRight ℝ (Qo o)ᵀ) ∘ₗ (LinearMap.mulLeft ℝ (Qo o)) ∘ₗ symL

noncomputable def dg {N : ℕ} (l : Fin N → ℝ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ℝ :=
  if p.1.1 = p.1.2 then 1 else l p.1.2 - l p.1.1

noncomputable def Dm {N : ℕ} (l : Fin N → ℝ) : MatrixEntries N →ₗ[ℝ] MatrixEntries N where
  toFun y := WithLp.toLp 2 (fun p => dg l p * y p)
  map_add' a b := by ext p; simp [mul_add]
  map_smul' c a := by ext p; simp; ring

noncomputable def Tm {N : ℕ} (o : Off N → ℝ) : MatrixEntries N →ₗ[ℝ] MatrixEntries N where
  toFun y := WithLp.toLp 2 (fun p => if p.1.1 = p.1.2 then y p else om o (off y) p.1.1 p.1.2)
  map_add' a b := by ext p; by_cases h : p.1.1 = p.1.2 <;> simp [h, om, Matrix.mul_add]
  map_smul' c a := by ext p; by_cases h : p.1.1 = p.1.2 <;> simp [h, om]

lemma key_symm {N : ℕ} (o : Off N → ℝ) (l : Fin N → ℝ) (y : MatrixEntries N) :
    symmetricMatrix (Dm l (Tm o y)) = om o (off y) * Matrix.diagonal l
      - Matrix.diagonal l * om o (off y) + Matrix.diagonal (lam y) := by
  have hs : ∀ i j, om o (off y) j i = - om o (off y) i j := fun i j => by
    have := congrFun (congrFun (om_skew o (off y)) i) j; simpa using this
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy i j with h | h | h
  · simp [symmetricMatrix, Dm, Tm, dg, min_eq_left h.le, max_eq_right h.le, h.ne]; ring
  · subst h
    simp [symmetricMatrix, Dm, Tm, dg, lam_apply]; ring
  · simp [symmetricMatrix, Dm, Tm, dg, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne']
    rw [hs i j]; ring

lemma Psi_deriv {N : ℕ} (x : MatrixEntries N) :
    HasFDerivAt Psi (LinearMap.toContinuousLinearMap
      (Rm (off x) ∘ₗ Dm (lam x) ∘ₗ Tm (off x)) : MatrixEntries N →L[ℝ] MatrixEntries N) x := by
  have h1 : HasFDerivAt (fun x : MatrixEntries N => Qo (off x)) _ x :=
    (Qo_diff (off x)).hasFDerivAt.comp x off.hasFDerivAt
  have h2 : HasFDerivAt (fun x : MatrixEntries N => diagL (lam x)) _ x :=
    diagL.hasFDerivAt.comp x lam.hasFDerivAt
  have h3 : HasFDerivAt (fun x : MatrixEntries N => trL (Qo (off x))) _ x :=
    trL.hasFDerivAt.comp x h1
  have h4 := (LinearMap.toContinuousLinearMap (toE (N := N))).hasFDerivAt.comp x ((h1.mul' h2).mul' h3)
  refine HasFDerivAt.congr_fderiv h4 ?_
  ext1 y
  have r : (Rm (off x) ∘ₗ Dm (lam x) ∘ₗ Tm (off x)) y = toE (Qo (off x) *
      (om (off x) (off y) * Matrix.diagonal (lam x) - Matrix.diagonal (lam x) * om (off x) (off y)
        + Matrix.diagonal (lam y)) * (Qo (off x))ᵀ) := by
    rw [← key_symm]; rfl
  rw [LinearMap.coe_toContinuousLinearMap', r]
  change toE _ = toE _
  refine congrArg _ ?_
  have r1 : (trL ∘SL fderiv ℝ Qo (off x) ∘SL off) y = -(om (off x) (off y) * (Qo (off x))ᵀ) := by
    change (fderiv ℝ Qo (off x) (off y))ᵀ = _
    rw [dQ_eq, Matrix.transpose_mul, om_skew, Matrix.neg_mul]
  have r2 : (fderiv ℝ Qo (off x) ∘SL off) y = Qo (off x) * om (off x) (off y) := dQ_eq _ _
  have r3 : (diagL ∘SL lam) y = Matrix.diagonal (lam y) := rfl
  change (Qo (off x) * Matrix.diagonal (lam x)) * (trL ∘SL fderiv ℝ Qo (off x) ∘SL off) y +
    (Qo (off x) * (diagL ∘SL lam) y + (fderiv ℝ Qo (off x) ∘SL off) y * Matrix.diagonal (lam x))
      * (Qo (off x))ᵀ = _
  rw [r1, r2, r3]
  noncomm_ring

end deriv
end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

def idx (N : ℕ) : Off N ⊕ Fin N ≃ {ij : Fin N × Fin N // ij.1 ≤ ij.2} where
  toFun := Sum.elim (fun p => ⟨p.1, p.2.le⟩) (fun i => ⟨(i, i), le_rfl⟩)
  invFun p := if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩ else Sum.inr p.1.1
  left_inv := by
    rintro (p | i)
    · simp [p.2]
    · simp
  right_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    by_cases h' : i < j
    · simp [h']
    · have : i = j := le_antisymm h (not_lt.1 h')
      subst this; simp

noncomputable def mk {N : ℕ} (z : (Off N → ℝ) × (Fin N → ℝ)) : MatrixEntries N :=
  WithLp.toLp 2 (fun p => Sum.elim z.1 z.2 ((idx N).symm p))

lemma off_mk {N : ℕ} (z : (Off N → ℝ) × (Fin N → ℝ)) : off (mk z) = z.1 := by
  ext p
  have : (⟨p.1, p.2.le⟩ : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) = idx N (Sum.inl p) := rfl
  rw [off_apply, this]; simp [mk]

lemma lam_mk {N : ℕ} (z : (Off N → ℝ) × (Fin N → ℝ)) : lam (mk z) = z.2 := by
  ext p
  have : (⟨(p, p), le_rfl⟩ : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) = idx N (Sum.inr p) := rfl
  rw [lam_apply, this]; simp [mk]

lemma mk_off_lam {N : ℕ} (x : MatrixEntries N) : mk (off x, lam x) = x := by
  ext p
  obtain ⟨q, rfl⟩ := (idx N).surjective p
  simp only [mk, Equiv.symm_apply_apply]
  rcases q with q | q <;> rfl

lemma mk_mp {N : ℕ} : MeasurePreserving (mk : (Off N → ℝ) × (Fin N → ℝ) → MatrixEntries N) := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Off N ⊕ Fin N => ℝ)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (idx N)
  have h3 := PiLp.volume_preserving_toLp {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  have h := h3.comp (h2.comp h1)
  have e : (mk : (Off N → ℝ) × (Fin N → ℝ) → MatrixEntries N) =
      (WithLp.toLp 2) ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (idx N)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Off N ⊕ Fin N => ℝ)).symm := by
    ext z p
    obtain ⟨q, rfl⟩ := (idx N).surjective p
    simp only [mk, Function.comp_apply, Equiv.symm_apply_apply]
    erw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases q with q | q <;> rfl
  rw [e]; exact h

lemma det_Dm {N : ℕ} (l : Fin N → ℝ) :
    |LinearMap.det (Dm l)| = ∏ p : Off N, |l p.1.1 - l p.1.2| := by
  have h : LinearMap.det (Dm l) = ∏ p, dg l p := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis, ← Matrix.det_diagonal]
    congr 1
    ext p q
    rw [LinearMap.toMatrix_apply]
    by_cases hpq : p = q
    · subst hpq; simp [Dm]
    · simp [Dm, hpq]
  rw [h, ← (idx N).prod_comp, Fintype.prod_sum_type, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have : ∀ i : Fin N, |dg l (idx N (Sum.inr i))| = 1 := fun i => by simp [dg, idx]
  simp only [this, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun p _ => ?_
  have : dg l (idx N (Sum.inl p)) = l p.1.2 - l p.1.1 := by simp [dg, idx, p.2.ne]
  rw [this, abs_sub_comm]

noncomputable def Jo {N : ℕ} (o : Off N → ℝ) : ℝ := |LinearMap.det (Rm o)| * |LinearMap.det (Tm o)|

lemma det_abs {N : ℕ} (x : MatrixEntries N) : |(fderiv ℝ Psi x).det| =
    Jo (off x) * ∏ p : Off N, |lam x p.1.1 - lam x p.1.2| := by
  rw [(Psi_deriv x).fderiv, ← det_Dm]
  change |LinearMap.det (Rm (off x) ∘ₗ Dm (lam x) ∘ₗ Tm (off x))| = _
  rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, Jo]; ring

lemma Jo_measurable {N : ℕ} : Measurable (Jo : (Off N → ℝ) → ℝ) := by
  set l0 : Fin N → ℝ := fun i => -(i : ℝ)
  have hp : (∏ p : Off N, |l0 p.1.1 - l0 p.1.2|) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p _ => abs_ne_zero.2 ?_
    have h1 : ((p.1.1 : ℕ) : ℝ) < ((p.1.2 : ℕ) : ℝ) := by exact_mod_cast p.2
    simp only [l0]; intro h; linarith
  have h : (Jo : (Off N → ℝ) → ℝ) = fun o => |(fderiv ℝ Psi (mk (o, l0))).det| /
      (∏ p : Off N, |l0 p.1.1 - l0 p.1.2|) := by
    ext o
    rw [det_abs, off_mk, lam_mk, mul_div_cancel_right₀ _ hp]
  rw [h]
  refine Measurable.div_const ?_ _
  refine (continuous_abs.measurable.comp ?_)
  exact (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Psi)).comp
    (mk_mp.measurable.comp (measurable_id.prodMk measurable_const))

noncomputable def flp {N : ℕ} (e : Fin N → Bool) (o : Off N → ℝ) : Off N → ℝ :=
  unsk (cay (Qo o * Matrix.diagonal (sg e)))

noncomputable def emb {N : ℕ} : (Off N → ℝ) → ℝ := embeddingReal (Off N → ℝ)

def S0 (N : ℕ) : Set (Off N → ℝ) :=
  {o | ∀ e, IsUnit (1 + Qo o * Matrix.diagonal (sg e)).det → emb o ≤ emb (flp e o)}

lemma sg_orth {N : ℕ} (Q : Mat N) (hQ : Qᵀ * Q = 1) (e : Fin N → Bool) :
    (Q * Matrix.diagonal (sg e))ᵀ * (Q * Matrix.diagonal (sg e)) = 1 := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc _ = Matrix.diagonal (sg e) * (Qᵀ * Q) * Matrix.diagonal (sg e) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp [sg_mul]

lemma sg_conj {N : ℕ} (Q : Mat N) (e : Fin N → Bool) (l : Fin N → ℝ) :
    (Q * Matrix.diagonal (sg e)) * Matrix.diagonal l * (Q * Matrix.diagonal (sg e))ᵀ
      = Q * Matrix.diagonal l * Qᵀ := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc _ = Q * (Matrix.diagonal (sg e) * Matrix.diagonal l * Matrix.diagonal (sg e)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 3; ext i
      have := sg_mul e i
      calc sg e i * l i * sg e i = (sg e i * sg e i) * l i := by ring
        _ = l i := by rw [this, one_mul]

/-- the coordinates of an orthogonal matrix without eigenvalue `-1` -/
lemma Qo_unsk_cay {N : ℕ} (Q : Mat N) (hQ : Qᵀ * Q = 1) (u : IsUnit (1 + Q).det) :
    Qo (unsk (cay Q)) = Q := by
  rw [Qo, skew_unsk _ (cay_skew Q hQ u), cay_cay Q u]

lemma isUnit_Qo {N : ℕ} (o : Off N → ℝ) : IsUnit (1 + Qo o).det := by
  have u := isUnit_one_add _ (skew_transpose o)
  have i1 := Matrix.nonsing_inv_mul _ u
  have e1 : (1 + Qo o) = (2 : ℝ) • (1 + skew o)⁻¹ := by
    unfold Qo cay
    calc 1 + (1 + skew o)⁻¹ * (1 - skew o)
        = (1 + skew o)⁻¹ * (1 + skew o) + (1 + skew o)⁻¹ * (1 - skew o) := by rw [i1]
      _ = (1 + skew o)⁻¹ * ((2 : ℝ) • 1) := by
        rw [← Matrix.mul_add]; congr 1; rw [two_smul]; abel
      _ = _ := by simp
  rw [e1, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (by positivity) (Matrix.isUnit_nonsing_inv_det _ u).ne_zero

lemma unsk_cay_Qo {N : ℕ} (o : Off N → ℝ) : unsk (cay (Qo o)) = o := by
  rw [Qo, cay_cay _ (isUnit_one_add _ (skew_transpose o)), unsk_skew]

lemma symm_Psi {N : ℕ} (x : MatrixEntries N) : symmetricMatrix (Psi x) =
    Qo (off x) * Matrix.diagonal (lam x) * (Qo (off x))ᵀ := by
  apply symm_toE
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

lemma eig_Psi {N : ℕ} (x : MatrixEntries N) (h : Antitone (lam x)) : eigenvalue (Psi x) = lam x :=
  eigenvalue_of_decomp _ _ _ (Qo_orth _) h (symm_Psi x)

def Ws (N : ℕ) : Set (MatrixEntries N) := {x | off x ∈ S0 N ∧ StrictAnti (lam x)}

lemma Psi_injOn {N : ℕ} : Set.InjOn (Psi (N := N)) (Ws N) := by
  have key : ∀ x ∈ Ws N, ∀ y ∈ Ws N, Psi x = Psi y → emb (off x) ≤ emb (off y) := by
    intro x hx y hy h
    have hl : lam x = lam y := by
      rw [← eig_Psi x hx.2.antitone, ← eig_Psi y hy.2.antitone, h]
    have h1 := symm_Psi x
    rw [h, symm_Psi y, ← hl] at h1
    obtain ⟨e, he⟩ := decomp_unique _ _ _ (Qo_orth (off x)) (Qo_orth (off y)) hx.2.injective h1.symm
    have h2 := hx.1 e (by rw [← he]; exact isUnit_Qo _)
    rwa [flp, ← he, unsk_cay_Qo] at h2
  intro x hx y hy h
  have ho : off x = off y := (measurableEmbedding_embeddingReal (Off N → ℝ)).injective
    (le_antisymm (key x hx y hy h) (key y hy x hx h.symm))
  have hl : lam x = lam y := by
    rw [← eig_Psi x hx.2.antitone, ← eig_Psi y hy.2.antitone, h]
  rw [← mk_off_lam x, ← mk_off_lam y, ho, hl]

lemma symm_inj {N : ℕ} {a b : MatrixEntries N} (h : symmetricMatrix a = symmetricMatrix b) :
    a = b := by
  have := congrArg toE h
  rwa [toE_symm, toE_symm] at this

lemma exists_param {N : ℕ} (a : MatrixEntries N) :
    ∃ o, Psi (mk (o, eigenvalue a)) = a := by
  obtain ⟨Q, hQ, hd⟩ := exists_decomp a
  obtain ⟨e, he⟩ := exists_sign_orth Q
  refine ⟨unsk (cay (Q * Matrix.diagonal (sg e))), ?_⟩
  have : symmetricMatrix (Psi (mk (unsk (cay (Q * Matrix.diagonal (sg e))), eigenvalue a)))
      = symmetricMatrix a := by
    rw [symm_Psi, off_mk, lam_mk, Qo_unsk_cay _ (sg_orth Q hQ e) he, sg_conj, ← hd]
  exact symm_inj this

lemma sg_sg {N : ℕ} (e e' : Fin N → Bool) : Matrix.diagonal (sg e) * Matrix.diagonal (sg e') =
    Matrix.diagonal (sg (fun i => e i == e' i)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have h : ∀ x y : Bool, (if x = true then (1 : ℝ) else -1) * (if y = true then 1 else -1) =
      if (x == y) = true then 1 else -1 := by
    intro x y; cases x <;> cases y <;> simp
  exact h _ _

lemma exists_param_S0 {N : ℕ} (a : MatrixEntries N) :
    ∃ o ∈ S0 N, Psi (mk (o, eigenvalue a)) = a := by
  classical
  obtain ⟨o, ho⟩ := exists_param a
  set s : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun e => IsUnit (1 + Qo o * Matrix.diagonal (sg e)).det)
  have hs : s.Nonempty := ⟨fun _ => true, by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have : Matrix.diagonal (sg fun _ : Fin N => true) = (1 : Mat N) := by
      ext i j; simp [sg, Matrix.diagonal_apply, Matrix.one_apply]
    rw [this, Matrix.mul_one]; exact isUnit_Qo o⟩
  obtain ⟨e1, h1, hmin⟩ := s.exists_min_image (fun e => emb (flp e o)) hs
  have u1 := (Finset.mem_filter.1 h1).2
  have hq : Qo (flp e1 o) = Qo o * Matrix.diagonal (sg e1) :=
    Qo_unsk_cay _ (sg_orth _ (Qo_orth o) e1) u1
  refine ⟨flp e1 o, ?_, ?_⟩
  · intro e he
    rw [hq, Matrix.mul_assoc, sg_sg] at he
    have := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    have h3 : flp e (flp e1 o) = flp (fun i => e1 i == e i) o := by
      conv_lhs => rw [flp, hq, Matrix.mul_assoc, sg_sg]
      rfl
    rw [h3]; exact this
  · have : symmetricMatrix (Psi (mk (flp e1 o, eigenvalue a))) = symmetricMatrix a := by
      rw [symm_Psi, off_mk, lam_mk, hq, sg_conj]
      conv_rhs => rw [← ho, symm_Psi, off_mk, lam_mk]
    exact symm_inj this

end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

section
open scoped Matrix.Norms.Operator
lemma Qo_cont {N : ℕ} (i j : Fin N) : Continuous (fun o : Off N → ℝ => Qo o i j) :=
  (Continuous.matrix_elem (Qo_diff (N := N)).continuous i j)
end

lemma flp_measurable {N : ℕ} (e : Fin N → Bool) : Measurable (flp e : (Off N → ℝ) → _) := by
  have hM : Continuous (fun o : Off N → ℝ => Qo o * Matrix.diagonal (sg e)) := by
    refine Continuous.matrix_mul ?_ continuous_const
    exact continuous_pi fun i => continuous_pi fun j => Qo_cont i j
  refine measurable_pi_iff.2 fun p => ?_
  have h : ∀ o : Off N → ℝ, flp e o p = ((1 + Qo o * Matrix.diagonal (sg e)).det)⁻¹ *
      ((1 + Qo o * Matrix.diagonal (sg e)).adjugate * (1 - Qo o * Matrix.diagonal (sg e)))
        p.1.1 p.1.2 := by
    intro o
    simp [flp, unsk, cay, Matrix.inv_def, Matrix.smul_mul]
  simp_rw [h]
  refine Measurable.mul (Measurable.inv ?_) ?_
  · exact (Continuous.matrix_det (continuous_const.add hM)).measurable
  · exact (Continuous.matrix_elem (Continuous.matrix_mul
      (Continuous.matrix_adjugate (continuous_const.add hM)) (continuous_const.sub hM)) _ _).measurable

lemma S0_measurable (N : ℕ) : MeasurableSet (S0 N) := by
  have hE : Measurable (emb : (Off N → ℝ) → ℝ) := (measurableEmbedding_embeddingReal _).measurable
  have : S0 N = ⋂ e : Fin N → Bool, ({o | (1 + Qo o * Matrix.diagonal (sg e)).det = 0} ∪
      {o | emb o ≤ emb (flp e o)}) := by
    ext o
    simp only [S0, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, isUnit_iff_ne_zero]
    refine forall_congr' fun e => ?_
    tauto
  rw [this]
  refine MeasurableSet.iInter fun e => MeasurableSet.union ?_ ?_
  · have hM : Continuous (fun o : Off N → ℝ => Qo o * Matrix.diagonal (sg e)) := by
      refine Continuous.matrix_mul ?_ continuous_const
      exact continuous_pi fun i => continuous_pi fun j => Qo_cont i j
    exact (Continuous.matrix_det (continuous_const.add hM)).measurable (measurableSet_singleton 0)
  · exact measurableSet_le hE (hE.comp (flp_measurable e))

lemma Ch_measurable (N : ℕ) : MeasurableSet {l : Fin N → ℝ | StrictAnti l} := by
  have : {l : Fin N → ℝ | StrictAnti l} = ⋂ p : Off N, {l | l p.1.2 < l p.1.1} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h p => h p.2, fun h i j hij => h ⟨(i, j), hij⟩⟩
  rw [this]
  exact MeasurableSet.iInter fun p => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

lemma Ws_measurable (N : ℕ) : MeasurableSet (Ws N) :=
  (off.continuous.measurable (S0_measurable N)).inter (lam.continuous.measurable (Ch_measurable N))

lemma Psi_differentiable {N : ℕ} : Differentiable ℝ (Psi (N := N)) :=
  fun x => (Psi_deriv x).differentiableAt

lemma ae_image {N : ℕ} : ∀ᵐ a : MatrixEntries N, a ∈ Psi '' (Ws N) := by
  have h0 : volume (⋃ p : Off N, {x : MatrixEntries N | lam x p.1.1 = lam x p.1.2}) = 0 := by
    refine measure_iUnion_null fun p => ?_
    set L : MatrixEntries N →ₗ[ℝ] ℝ :=
      ((LinearMap.proj p.1.1 : (Fin N → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.1.2) ∘ₗ lam.toLinearMap
    have : {x : MatrixEntries N | lam x p.1.1 = lam x p.1.2} = (LinearMap.ker L : Set _) := by
      ext x; simp [L, sub_eq_zero]
    rw [this]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h1 : mk ((0 : Off N → ℝ), Pi.single p.1.1 (1 : ℝ)) ∈ LinearMap.ker L := by
      rw [htop]; trivial
    have h2 : lam (mk ((0 : Off N → ℝ), Pi.single p.1.1 (1 : ℝ))) p.1.1 -
        lam (mk ((0 : Off N → ℝ), Pi.single p.1.1 (1 : ℝ))) p.1.2 = 0 := h1
    rw [lam_mk] at h2
    simp [p.2.ne'] at h2
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (Psi_differentiable (N := N)).differentiableOn h0
  rw [ae_iff]
  refine measure_mono_null ?_ h1
  intro a ha
  obtain ⟨o, ho, hP⟩ := exists_param_S0 a
  refine ⟨_, ?_, hP⟩
  by_contra hcon
  apply ha
  refine ⟨_, ⟨by rw [off_mk]; exact ho, ?_⟩, hP⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, lam_mk] at hcon ⊢
  intro i j hij
  exact lt_of_le_of_ne (eigenvalue_antitone a hij.le) (Ne.symm (hcon ⟨(i, j), hij⟩))

lemma eigenvalue_aemeasurable {N : ℕ} : AEMeasurable (fun a : MatrixEntries N => eigenvalue a) := by
  have he : MeasurableEmbedding ((Ws N).restrict Psi) :=
    measurableEmbedding_of_fderivWithin (Ws_measurable N)
      (fun x _ => (Psi_deriv x).hasFDerivWithinAt) Psi_injOn
  obtain ⟨g, hg, hgf⟩ := he.exists_measurable_extend
    (g := fun x : Ws N => lam x.1) (lam.continuous.measurable.comp measurable_subtype_coe)
    (fun _ => ⟨0⟩)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_image (N := N)] with a ha
  obtain ⟨x, hx, rfl⟩ := ha
  rw [eig_Psi x hx.2.antitone]
  exact (congrFun hgf ⟨x, hx⟩).symm

theorem law (N : ℕ) : ∃ c : ℝ≥0∞, ∀ F : (Fin N → ℝ) → ℝ≥0∞, Measurable F →
    ∫⁻ a : MatrixEntries N, F (eigenvalue a) = c * ∫⁻ l in {l : Fin N → ℝ | StrictAnti l},
      F l * ENNReal.ofReal (∏ p : Off N, |l p.1.1 - l p.1.2|) := by
  refine ⟨∫⁻ o in S0 N, ENNReal.ofReal (Jo o), fun F hF => ?_⟩
  have hv : Measurable fun l : Fin N → ℝ => ENNReal.ofReal (∏ p : Off N, |l p.1.1 - l p.1.2|) := by
    fun_prop
  have hJ : Measurable fun o : Off N → ℝ => ENNReal.ofReal (Jo o) :=
    Jo_measurable.ennreal_ofReal
  set A : (Off N → ℝ) → ℝ≥0∞ := (S0 N).indicator fun o => ENNReal.ofReal (Jo o)
  set B : (Fin N → ℝ) → ℝ≥0∞ := {l : Fin N → ℝ | StrictAnti l}.indicator fun l =>
    F l * ENNReal.ofReal (∏ p : Off N, |l p.1.1 - l p.1.2|)
  have hA : Measurable A := hJ.indicator (S0_measurable N)
  have hB : Measurable B := (hF.mul hv).indicator (Ch_measurable N)
  calc ∫⁻ a : MatrixEntries N, F (eigenvalue a)
      = ∫⁻ a in Psi '' (Ws N), F (eigenvalue a) := by
        rw [Measure.restrict_eq_self_of_ae_mem ae_image]
    _ = ∫⁻ x in Ws N, ENNReal.ofReal |(fderiv ℝ Psi x).det| * F (eigenvalue (Psi x)) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (Ws_measurable N)
          (fun x _ => (Psi_differentiable x).hasFDerivAt.hasFDerivWithinAt) Psi_injOn _
    _ = ∫⁻ x in Ws N, A (off x) * B (lam x) := by
        refine setLIntegral_congr_fun (Ws_measurable N) fun x hx => ?_
        simp only [A, B]
        rw [Set.indicator_of_mem hx.1, Set.indicator_of_mem (show lam x ∈ {l | StrictAnti l} from hx.2),
          det_abs, eig_Psi x hx.2.antitone, ENNReal.ofReal_mul (by unfold Jo; positivity)]
        ring
    _ = ∫⁻ x, A (off x) * B (lam x) := by
        rw [← lintegral_indicator (Ws_measurable N)]
        congr 1; ext x
        by_cases hx : x ∈ Ws N
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          by_cases h1 : off x ∈ S0 N
          · have h2 : lam x ∉ {l : Fin N → ℝ | StrictAnti l} := fun h => hx ⟨h1, h⟩
            simp [B, Set.indicator_of_notMem h2]
          · simp [A, Set.indicator_of_notMem h1]
    _ = ∫⁻ z : (Off N → ℝ) × (Fin N → ℝ), A z.1 * B z.2 := by
        rw [← mk_mp.lintegral_comp]
        · simp only [off_mk, lam_mk]
        · exact (hA.comp off.continuous.measurable).mul (hB.comp lam.continuous.measurable)
    _ = (∫⁻ o, A o) * ∫⁻ l, B l := lintegral_prod_mul hA.aemeasurable hB.aemeasurable
    _ = _ := by
        rw [lintegral_indicator (S0_measurable N), lintegral_indicator (Ch_measurable N)]

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831

noncomputable def hh (s t : ℝ) : ℝ := t / (t ^ 2 + s)
noncomputable def rr (s t : ℝ) : ℝ := hh s t / t
noncomputable def dh (s t : ℝ) : ℝ := (s - t ^ 2) / (t ^ 2 + s) ^ 2

lemma hh_neg (s t : ℝ) : hh s (-t) = - hh s t := by simp [hh, neg_div]

lemma cyc_pos (s x y z : ℝ) (hs : 0 < s) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) :
    0 ≤ (hh s (x - z) - hh s (y - z)) / (x - y) + (hh s (y - x) - hh s (z - x)) / (y - z)
      + (hh s (z - y) - hh s (x - y)) / (z - x) := by
  have a1 : x - y ≠ 0 := sub_ne_zero.2 h1
  have a2 : y - z ≠ 0 := sub_ne_zero.2 h2
  have a3 : z - x ≠ 0 := sub_ne_zero.2 h3
  have b1 : (x - y) ^ 2 + s ≠ 0 := by positivity
  have b2 : (y - z) ^ 2 + s ≠ 0 := by positivity
  have b3 : (z - x) ^ 2 + s ≠ 0 := by positivity
  have e : (hh s (x - z) - hh s (y - z)) / (x - y) + (hh s (y - x) - hh s (z - x)) / (y - z)
      + (hh s (z - y) - hh s (x - y)) / (z - x) =
      s * (((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 + 3 * s) /
        (((x - y) ^ 2 + s) * ((y - z) ^ 2 + s) * ((z - x) ^ 2 + s)) := by
    rw [show x - z = -(z - x) by ring, show y - x = -(x - y) by ring,
      show z - y = -(y - z) by ring, hh_neg, hh_neg, hh_neg]
    unfold hh
    field_simp
    ring
  rw [e]; positivity

lemma cyc_ge (s x y z : ℝ) (hs : 0 < s) :
    (if x = y then 2 * rr s (x - z) else 0) + (if y = z then 2 * rr s (y - x) else 0)
      + (if z = x then 2 * rr s (z - y) else 0) ≤
    (hh s (x - z) - hh s (y - z)) / (x - y) + (hh s (y - x) - hh s (z - x)) / (y - z)
      + (hh s (z - y) - hh s (x - y)) / (z - x) := by
  have h0 : hh s 0 = 0 := by simp [hh]
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : x = z
    · subst h2; simp [rr]
    · have h2' : z ≠ x := fun h => h2 h.symm
      simp only [h2, h2', if_true, if_false, sub_self, h0, div_zero, rr]
      simp only [show z - x = -(x - z) by ring, hh_neg, div_neg, neg_div]
      apply le_of_eq; ring
  · by_cases h2 : y = z
    · subst h2
      have h1' : y ≠ x := fun h => h1 h.symm
      simp only [h1, h1', if_true, if_false, sub_self, h0, div_zero, rr]
      simp only [show y - x = -(x - y) by ring, hh_neg, div_neg, neg_div]
      apply le_of_eq; ring
    · by_cases h3 : z = x
      · subst h3
        simp only [h1, h2, if_true, if_false, sub_self, h0, div_zero, rr]
        simp only [show z - y = -(y - z) by ring, hh_neg, div_neg, neg_div]
        apply le_of_eq; ring
      · simp only [h1, h2, h3, if_false, add_zero]
        exact cyc_pos s x y z hs h1 h2 h3

/-- the three-body term of the loop equation dominates the two-body diagonal part -/
lemma triple {N : ℕ} (s : ℝ) (hs : 0 < s) (l : Fin N → ℝ) (hl : Function.Injective l) :
    2 * ∑ a, ∑ c, rr s (l a - l c) ≤
      ∑ a, ∑ b, ((∑ c, hh s (l a - l c)) - ∑ c, hh s (l b - l c)) / (l a - l b) := by
  set G : Fin N → Fin N → Fin N → ℝ := fun a b c =>
    (hh s (l a - l c) - hh s (l b - l c)) / (l a - l b)
  have e0 : ∑ a, ∑ b, ((∑ c, hh s (l a - l c)) - ∑ c, hh s (l b - l c)) / (l a - l b)
      = ∑ a, ∑ b, ∑ c, G a b c := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
  have rot : ∀ H : Fin N → Fin N → Fin N → ℝ, ∑ a, ∑ b, ∑ c, H b c a = ∑ a, ∑ b, ∑ c, H a b c := by
    intro H
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  have e1 : ∑ a, ∑ b, ∑ c, (G a b c + G b c a + G c a b) = 3 * ∑ a, ∑ b, ∑ c, G a b c := by
    simp only [Finset.sum_add_distrib]
    rw [rot G, ← rot (fun a b c => G c a b)]
    ring
  set D : Fin N → Fin N → Fin N → ℝ := fun a b c => if a = b then 2 * rr s (l a - l c) else 0
  have e2 : ∑ a, ∑ b, ∑ c, D a b c = 2 * ∑ a, ∑ c, rr s (l a - l c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [D]
  have e3 : ∑ a, ∑ b, ∑ c, (D a b c + D b c a + D c a b) = 3 * ∑ a, ∑ b, ∑ c, D a b c := by
    simp only [Finset.sum_add_distrib]
    rw [rot D, ← rot (fun a b c => D c a b)]
    ring
  have e4 : ∑ a, ∑ b, ∑ c, (D a b c + D b c a + D c a b) ≤
      ∑ a, ∑ b, ∑ c, (G a b c + G b c a + G c a b) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    have := cyc_ge s (l a) (l b) (l c) hs
    simp only [hl.eq_iff] at this
    exact this
  rw [e0]
  rw [e1, e3, e2] at e4
  linarith

lemma pairsum {N : ℕ} (g : Fin N → Fin N → ℝ) (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) :
    ∑ a, ∑ b, g a b = 2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, g p.1.1 p.1.2 := by
  have e : ∀ a b, g a b = (if a < b then g a b else 0) + (if b < a then g b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h; simp [h0]
    · simp [h, not_lt_of_gt h, hs a b]
  have e1 : ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, g p.1.1 p.1.2
      = ∑ a, ∑ b, if a < b then g a b else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun a b => if a < b then g a b else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2)
      (by simp) (fun p : Fin N × Fin N => g p.1 p.2)).symm
  rw [e1]
  calc ∑ a, ∑ b, g a b = ∑ a, ∑ b, ((if a < b then g a b else 0) + (if b < a then g b a else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun a b => if b < a then g b a else 0)]
        ring

/-- pointwise form of the loop equation -/
lemma pointwise {N : ℕ} (s : ℝ) (hs : 0 < s) (l : Fin N → ℝ) (hl : Function.Injective l) :
    (∑ a, ∑ c, if a = c then 0 else 2 * s / ((l a - l c) ^ 2 + s) ^ 2) - (N : ℝ) ^ 3 ≤
    ∑ a, ((∑ c, if a = c then 0 else dh s (l a - l c)) + (∑ c, hh s (l a - l c)) *
      ((∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2))
        - 2 * N * l a)) := by
  set V : Fin N → ℝ := fun a => ∑ c, hh s (l a - l c)
  have t1 : ∑ a, V a * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2)
      = ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (V p.1.1 - V p.1.2) / (l p.1.1 - l p.1.2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
    simp
  have t2 := pairsum (fun a b => (V a - V b) / (l a - l b))
    (fun a b => by rw [← neg_sub (V b), ← neg_sub (l b), neg_div_neg_eq]) (fun a => by simp)
  have t3 := triple s hs l hl
  have t4 : ∑ a, l a * V a ≤ (N : ℝ) ^ 2 / 2 := by
    have e1 : ∑ a, l a * V a = ∑ a, ∑ c, l a * hh s (l a - l c) := by simp only [V, Finset.mul_sum]
    have e2 : ∑ a, ∑ c, l a * hh s (l a - l c) = ∑ a, ∑ c, -(l c * hh s (l a - l c)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [show l c - l a = -(l a - l c) by ring, hh_neg]; ring
    have e3 : ∑ a, ∑ c, (l a * hh s (l a - l c) + -(l c * hh s (l a - l c))) ≤
        ∑ _a : Fin N, ∑ _c : Fin N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
      have : l a * hh s (l a - l c) + -(l c * hh s (l a - l c)) =
          (l a - l c) ^ 2 / ((l a - l c) ^ 2 + s) := by unfold hh; ring
      rw [this]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    simp only [Finset.sum_add_distrib] at e3
    rw [← e2, ← e1] at e3
    simp at e3
    rw [pow_two]; linarith
  have t5 : ∑ a, ∑ c, (if a = c then 0 else 2 * s / ((l a - l c) ^ 2 + s) ^ 2) =
      (∑ a, ∑ c, if a = c then 0 else dh s (l a - l c)) + ∑ a, ∑ c, rr s (l a - l c) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h : a = c
    · subst h; simp [rr]
    · have h1 : l a - l c ≠ 0 := sub_ne_zero.2 (hl.ne h)
      have h2 : (l a - l c) ^ 2 + s ≠ 0 := by positivity
      simp only [h, if_false, dh, rr, hh]
      field_simp
      ring
  have t6 : ∑ a, ((∑ c, if a = c then 0 else dh s (l a - l c)) + V a *
      ((∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2))
        - 2 * N * l a)) =
      (∑ a, ∑ c, if a = c then 0 else dh s (l a - l c)) +
      (∑ a, V a * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2))
      - 2 * N * ∑ a, l a * V a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [t6, t1, t5]
  have t7 : (N : ℝ) * ∑ a, l a * V a ≤ N * ((N : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left t4 (Nat.cast_nonneg N)
  simp only [V] at t2 t7 ⊢
  nlinarith [t2, t3, t7]

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831

abbrev Of (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}

noncomputable def vd {N : ℕ} (l : Fin N → ℝ) : ℝ := ∏ p : Of N, max (l p.1.1 - l p.1.2) 0
noncomputable def ga {N : ℕ} (l : Fin N → ℝ) : ℝ := Real.exp (-(N : ℝ) * ∑ i, l i ^ 2)
noncomputable def gf {N : ℕ} (l : Fin N → ℝ) : ℝ := vd l * ga l

lemma one_le_prod_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have := Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) h
  simpa using this

noncomputable def bb {N : ℕ} (l : Fin N → ℝ) : ℝ := ∏ j, (1 + |l j|)

lemma one_le_bb {N : ℕ} (l : Fin N → ℝ) : 1 ≤ bb l :=
  one_le_prod_aux _ _ (fun i _ => by linarith [abs_nonneg (l i)])

lemma abs_le_bb {N : ℕ} (l : Fin N → ℝ) (a : Fin N) : 1 + |l a| ≤ bb l := by
  unfold bb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have : 1 ≤ ∏ j ∈ Finset.univ.erase a, (1 + |l j|) :=
    one_le_prod_aux _ _ (fun i _ => by linarith [abs_nonneg (l i)])
  nlinarith [abs_nonneg (l a)]

lemma sub_le_bb {N : ℕ} (l : Fin N → ℝ) (a b : Fin N) (h : a ≠ b) : |l a - l b| ≤ bb l := by
  unfold bb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ b⟩), ← mul_assoc]
  have h1 : 1 ≤ ∏ j ∈ (Finset.univ.erase a).erase b, (1 + |l j|) :=
    one_le_prod_aux _ _ (fun i _ => by linarith [abs_nonneg (l i)])
  have h2 : |l a - l b| ≤ (1 + |l a|) * (1 + |l b|) := by
    have := abs_sub (l a) (l b)
    nlinarith [abs_nonneg (l a), abs_nonneg (l b)]
  calc _ ≤ (1 + |l a|) * (1 + |l b|) * 1 := by linarith
    _ ≤ _ := by gcongr

lemma ga_pos {N : ℕ} (l : Fin N → ℝ) : 0 < ga l := Real.exp_pos _
lemma vd_nonneg {N : ℕ} (l : Fin N → ℝ) : 0 ≤ vd l := Finset.prod_nonneg fun _ _ => le_max_right _ _
lemma gf_nonneg {N : ℕ} (l : Fin N → ℝ) : 0 ≤ gf l := mul_nonneg (vd_nonneg l) (ga_pos l).le

lemma vd_eq {N : ℕ} (l : Fin N → ℝ) (h : StrictAnti l) : vd l = ∏ p : Of N, |l p.1.1 - l p.1.2| := by
  refine Finset.prod_congr rfl fun p _ => ?_
  have := h p.2
  rw [abs_of_pos (by linarith), max_eq_left (by linarith)]

lemma strictAnti_of_gf {N : ℕ} (l : Fin N → ℝ) (h : gf l ≠ 0) : StrictAnti l := by
  intro i j hij
  by_contra hc
  apply h
  have : vd l = 0 := Finset.prod_eq_zero (Finset.mem_univ (⟨(i, j), hij⟩ : Of N))
    (max_eq_right (by simp only; linarith [not_lt.1 hc]))
  rw [gf, this, zero_mul]

lemma gf_pos {N : ℕ} (l : Fin N → ℝ) (h : StrictAnti l) : 0 < gf l := by
  refine mul_pos (Finset.prod_pos fun p _ => ?_) (ga_pos l)
  exact lt_max_of_lt_left (sub_pos.2 (h p.2))

lemma vd_le {N : ℕ} (l : Fin N → ℝ) : vd l ≤ bb l ^ Fintype.card (Of N) := by
  unfold vd
  refine (Finset.prod_le_prod (fun _ _ => le_max_right _ _) (g := fun _ => bb l) fun p _ => ?_).trans
    (by simp)
  exact max_le ((le_abs_self _).trans (sub_le_bb l _ _ p.2.ne)) (by linarith [one_le_bb l])

lemma vd_div_le {N : ℕ} (l : Fin N → ℝ) (p : Of N) :
    |vd l * (l p.1.1 - l p.1.2)⁻¹| ≤ bb l ^ Fintype.card (Of N) := by
  classical
  have h1 : vd l = max (l p.1.1 - l p.1.2) 0 *
      ∏ q ∈ Finset.univ.erase p, max (l q.1.1 - l q.1.2) 0 :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm
  have h2 : |max (l p.1.1 - l p.1.2) 0 * (l p.1.1 - l p.1.2)⁻¹| ≤ 1 := by
    rcases le_or_gt (l p.1.1 - l p.1.2) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h.le, mul_inv_cancel₀ h.ne']; simp
  have h3 : ∏ q ∈ Finset.univ.erase p, max (l q.1.1 - l q.1.2) 0 ≤
      bb l ^ (Finset.univ.erase p).card := by
    refine (Finset.prod_le_prod (fun _ _ => le_max_right _ _) (g := fun _ => bb l) fun p _ => ?_).trans
      (by simp)
    exact max_le ((le_abs_self _).trans (sub_le_bb l _ _ p.2.ne)) (by linarith [one_le_bb l])
  have h4 : 0 ≤ ∏ q ∈ Finset.univ.erase p, max (l q.1.1 - l q.1.2) 0 :=
    Finset.prod_nonneg fun _ _ => le_max_right _ _
  rw [h1, mul_right_comm, abs_mul, abs_of_nonneg h4]
  calc _ ≤ 1 * bb l ^ (Finset.univ.erase p).card := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact pow_le_pow_right₀ (one_le_bb l) (Finset.card_le_univ _)

lemma int1 (b : ℝ) (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ m * Real.exp (-b * x ^ 2)) := by
  have h1 : Integrable (fun x : ℝ => |x| ^ m * Real.exp (-b * x ^ 2)) := by
    have := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).norm
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [abs_mul]
  have h2 := ((integrable_exp_neg_mul_sq hb).add h1).const_mul ((2 : ℝ) ^ (m - 1))
  refine h2.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have h3 := add_pow_le (zero_le_one) (abs_nonneg x) m
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  calc _ ≤ (2 ^ (m - 1) * (1 ^ m + |x| ^ m)) * Real.exp (-b * x ^ 2) := by gcongr
    _ = _ := by rw [one_pow]; ring

lemma int_bb {N : ℕ} (hN : 0 < N) (m : ℕ) : Integrable (fun l : Fin N → ℝ => bb l ^ m * ga l) := by
  have := Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure ℝ))
    (f := fun (_ : Fin N) (x : ℝ) => (1 + |x|) ^ m * Real.exp (-(N : ℝ) * x ^ 2))
    (fun _ => int1 N (by exact_mod_cast hN) m)
  refine this.congr (Eventually.of_forall fun l => ?_)
  simp only [bb, ga]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, Finset.mul_sum]

lemma cont_vd {N : ℕ} : Continuous (vd : (Fin N → ℝ) → ℝ) := by unfold vd; fun_prop
lemma cont_ga {N : ℕ} : Continuous (ga : (Fin N → ℝ) → ℝ) := by unfold ga; fun_prop
lemma cont_gf {N : ℕ} : Continuous (gf : (Fin N → ℝ) → ℝ) := cont_vd.mul cont_ga

/-- everything of polynomial growth is integrable against the gas weight -/
lemma int_poly {N : ℕ} (hN : 0 < N) (m : ℕ) (K : ℝ) (F : (Fin N → ℝ) → ℝ) (hF : Measurable F)
    (h : ∀ l, |F l| ≤ K * bb l ^ m) : Integrable (fun l => F l * ga l) := by
  refine ((int_bb hN m).const_mul K).mono' (hF.mul cont_ga.measurable).aestronglyMeasurable
    (Eventually.of_forall fun l => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ga_pos l)]
  calc _ ≤ K * bb l ^ m * ga l := by gcongr; exacts [(ga_pos l).le, h l]
    _ = _ := by ring

/-- one-dimensional integration by parts off a finite set -/
lemma int_deriv_zero (G G' : ℝ → ℝ) (S : Finset ℝ) (hc : Continuous G)
    (hd : ∀ x ∉ S, HasDerivAt G (G' x) x) (hG : Integrable G) (hG' : Integrable G') :
    ∫ x, G' x = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ S, |x| < M := by
    refine ⟨∑ x ∈ S, |x| + 1, fun x hx => ?_⟩
    have := Finset.single_le_sum (f := fun x : ℝ => |x|) (fun _ _ => abs_nonneg _) hx
    linarith
  have t1 : Tendsto G atTop (nhds 0) := by
    refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := M) (f' := G') (fun x hx => ?_)
      hG'.integrableOn hG.integrableOn
    exact hd x fun h => absurd (hM x h) (not_lt.2 ((le_of_lt hx).trans (le_abs_self x)))
  have t2 : Tendsto G atBot (nhds 0) := by
    refine tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -M) (f' := G') (fun x hx => ?_)
      hG'.integrableOn hG.integrableOn
    refine hd x fun h => absurd (hM x h) (not_lt.2 ?_)
    have : x ≤ -M := hx
    linarith [neg_abs_le x]
  have t3 := intervalIntegral_tendsto_integral hG' tendsto_neg_atTop_atBot tendsto_id
  have t4 : Tendsto (fun x : ℝ => ∫ y in (-x)..x, G' y) atTop (nhds (0 - 0)) := by
    refine ((t1.sub (t2.comp tendsto_neg_atTop_atBot))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine (MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le G G'
      (by linarith) S.countable_toSet hc.continuousOn (fun y hy => ?_) hG'.intervalIntegrable).symm
    exact hd y hy.2
  rw [sub_zero] at t4
  exact tendsto_nhds_unique t3 t4

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831

noncomputable def Va {N : ℕ} (s : ℝ) (a : Fin N) (l : Fin N → ℝ) : ℝ := ∑ c, hh s (l a - l c)

noncomputable def Pa {N : ℕ} (a : Fin N) (l : Fin N → ℝ) : ℝ := ∑ p : Of N,
  ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2)

noncomputable def Ha {N : ℕ} (s : ℝ) (a : Fin N) (l : Fin N → ℝ) : ℝ :=
  ∑ c, if a = c then 0 else dh s (l a - l c)

noncomputable def Da {N : ℕ} (s : ℝ) (a : Fin N) (l : Fin N → ℝ) : ℝ :=
  Ha s a l + Va s a l * (Pa a l - 2 * N * l a)

lemma hasDerivAt_hh (s t : ℝ) (hs : 0 < s) : HasDerivAt (hh s) (dh s t) t := by
  have h : t ^ 2 + s ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + s) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const s
  refine ((hasDerivAt_id t).div h1 h).congr_deriv ?_
  unfold dh
  congr 1
  simp only [id]; ring

lemma hasDerivAt_prod_log {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ S, HasDerivAt (f i) (f i x * g i) x) :
    HasDerivAt (fun y => ∏ i ∈ S, f i y) ((∏ i ∈ S, f i x) * ∑ i ∈ S, g i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ((h i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr_deriv ?_
    ring

lemma hasDerivAt_pos (f : ℝ → ℝ) (d x : ℝ) (hf : HasDerivAt f d x) (h : f x ≠ 0) :
    HasDerivAt (fun y => max (f y) 0) (max (f x) 0 * (d / f x)) x := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have e : (fun y => max (f y) 0) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h1)] with y hy
      exact max_eq_right (le_of_lt hy)
    rw [max_eq_right h1.le, zero_mul]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · have e : (fun y => max (f y) 0) =ᶠ[nhds x] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      exact max_eq_left (le_of_lt hy)
    rw [max_eq_left h1.le, mul_div_cancel₀ _ h]
    exact hf.congr_of_eventuallyEq e

lemma upd_deriv {N : ℕ} (l : Fin N → ℝ) (a c : Fin N) :
    HasDerivAt (fun x => Function.update l a x c) (if a = c then 1 else 0) (l a) := by
  by_cases h : a = c
  · subst h; simpa using hasDerivAt_id' (l a)
  · have h' : c ≠ a := fun h1 => h h1.symm
    simpa [h, h'] using hasDerivAt_const (l a) (l c)

lemma deriv_Va {N : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin N) (l : Fin N → ℝ) :
    HasDerivAt (fun x => Va s a (Function.update l a x)) (Ha s a l) (l a) := by
  unfold Va Ha
  refine HasDerivAt.fun_sum fun c _ => ?_
  have h1 := (upd_deriv l a a).sub (upd_deriv l a c)
  have h2 := hasDerivAt_hh s (Function.update l a (l a) a - Function.update l a (l a) c) hs
  have h3 := HasDerivAt.comp (l a) h2 h1
  rw [Function.update_eq_self] at h3
  refine h3.congr_deriv ?_
  by_cases h : a = c <;> simp [h]

lemma deriv_vd {N : ℕ} (a : Fin N) (l : Fin N → ℝ) (h : ∀ c, c ≠ a → l c ≠ l a) :
    HasDerivAt (fun x => vd (Function.update l a x)) (vd l * Pa a l) (l a) := by
  have key := hasDerivAt_prod_log (Finset.univ : Finset (Of N))
    (fun p x => max (Function.update l a x p.1.1 - Function.update l a x p.1.2) 0)
    (fun p => ((if a = p.1.1 then 1 else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2))
    (l a) (fun p _ => ?_)
  · simpa [vd, Pa, Function.update_eq_self] using key
  · by_cases h1 : a = p.1.1 ∨ a = p.1.2
    · have := hasDerivAt_pos (fun x => Function.update l a x p.1.1 - Function.update l a x p.1.2) _ _
        ((upd_deriv l a p.1.1).sub (upd_deriv l a p.1.2)) (by
          simp only [Function.update_eq_self]
          rcases h1 with h1 | h1
          · have := h p.1.2 (by rw [h1]; exact p.2.ne'); rw [← h1]
            exact sub_ne_zero.2 this.symm
          · have := h p.1.1 (by rw [h1]; exact p.2.ne); rw [← h1]
            exact sub_ne_zero.2 this)
      simpa only [Function.update_eq_self] using this
    · push Not at h1
      have e : (fun x => max (Function.update l a x p.1.1 - Function.update l a x p.1.2) 0) =
          fun _ => max (l p.1.1 - l p.1.2) 0 := by
        ext x; rw [Function.update_of_ne h1.1.symm, Function.update_of_ne h1.2.symm]
      rw [e]
      simpa [h1.1, h1.2] using hasDerivAt_const (l a) (max (l p.1.1 - l p.1.2) 0)

lemma deriv_ga {N : ℕ} (a : Fin N) (l : Fin N → ℝ) :
    HasDerivAt (fun x => ga (Function.update l a x)) (ga l * (-2 * N * l a)) (l a) := by
  have h1 : HasDerivAt (fun x => ∑ i, Function.update l a x i ^ 2)
      (∑ i, 2 * l i * (if a = i then 1 else 0)) (l a) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := (upd_deriv l a i).fun_pow 2
    simpa [Function.update_eq_self] using this
  have h2 := (h1.const_mul (-(N : ℝ))).exp
  simp only [Function.update_eq_self] at h2
  refine h2.congr_deriv ?_
  simp [ga]; ring

lemma deriv_all {N : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin N) (l : Fin N → ℝ)
    (h : ∀ c, c ≠ a → l c ≠ l a) :
    HasDerivAt (fun x => Va s a (Function.update l a x) * gf (Function.update l a x))
      (Da s a l * gf l) (l a) := by
  have := (deriv_Va s hs a l).mul ((deriv_vd a l h).mul (deriv_ga a l))
  simp only [Function.update_eq_self, Pi.mul_apply] at this
  refine this.congr_deriv ?_
  unfold Da gf; ring

lemma hh_bd (s t : ℝ) (hs : 0 < s) : |hh s t| ≤ 1 + 1 / s := by
  unfold hh
  rw [abs_div, abs_of_pos (show 0 < t ^ 2 + s by positivity), div_le_iff₀ (by positivity)]
  have : (1 + 1 / s) * (t ^ 2 + s) = t ^ 2 + 1 + s + t ^ 2 / s := by field_simp; ring
  rw [this]
  have : 0 ≤ t ^ 2 / s := by positivity
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

lemma dh_bd (s t : ℝ) (hs : 0 < s) : |dh s t| ≤ 1 / s := by
  unfold dh
  rw [abs_div, abs_of_pos (show 0 < (t ^ 2 + s) ^ 2 by positivity), div_le_div_iff₀ (by positivity) hs]
  have : |s - t ^ 2| ≤ s + t ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  nlinarith [sq_nonneg t, abs_nonneg (s - t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg t),
    mul_nonneg hs.le (sq_nonneg t)]

lemma Va_bd {N : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin N) (l : Fin N → ℝ) :
    |Va s a l| ≤ N * (1 + 1 / s) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => hh_bd s _ hs).trans (by simp [mul_add])

lemma Ha_bd {N : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin N) (l : Fin N → ℝ) :
    |Ha s a l| ≤ N * (1 / s) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1 / s) fun c _ => ?_).trans (by simp)
  split_ifs
  · simp; positivity
  · exact dh_bd s _ hs

lemma Pa_bd {N : ℕ} (a : Fin N) (l : Fin N → ℝ) :
    |Pa a l * vd l| ≤ Fintype.card (Of N) * bb l ^ Fintype.card (Of N) := by
  unfold Pa
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => bb l ^ Fintype.card (Of N)) fun p _ => ?_).trans (by simp)
  have e : ((if a = p.1.1 then (1 : ℝ) else 0) - (if a = p.1.2 then 1 else 0)) / (l p.1.1 - l p.1.2)
      * vd l = ((if a = p.1.1 then (1 : ℝ) else 0) - (if a = p.1.2 then 1 else 0)) *
        (vd l * (l p.1.1 - l p.1.2)⁻¹) := by rw [div_eq_mul_inv]; ring
  rw [e, abs_mul]
  have h1 : |(if a = p.1.1 then (1 : ℝ) else 0) - (if a = p.1.2 then 1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  calc _ ≤ 1 * bb l ^ Fintype.card (Of N) := by gcongr; exact vd_div_le l p
    _ = _ := one_mul _

lemma meas_hh (s : ℝ) : Measurable (hh s) := by unfold hh; fun_prop
lemma meas_dh (s : ℝ) : Measurable (dh s) := by unfold dh; fun_prop
lemma meas_Va {N : ℕ} (s : ℝ) (a : Fin N) : Measurable (Va s a) := by
  unfold Va
  exact Finset.measurable_sum _ fun c _ => (meas_hh s).comp (by fun_prop)
lemma meas_Ha {N : ℕ} (s : ℝ) (a : Fin N) : Measurable (Ha s a) := by
  unfold Ha
  refine Finset.measurable_sum _ fun c _ => ?_
  split_ifs
  · exact measurable_const
  · exact (meas_dh s).comp (by fun_prop)
lemma meas_Pa {N : ℕ} (a : Fin N) : Measurable (Pa a) := by unfold Pa; fun_prop

lemma int_gf {N : ℕ} (hN : 0 < N) : Integrable (gf : (Fin N → ℝ) → ℝ) :=
  int_poly hN _ 1 vd cont_vd.measurable fun l => by
    rw [abs_of_nonneg (vd_nonneg l), one_mul]; exact vd_le l

lemma int_Va {N : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (a : Fin N) :
    Integrable (fun l => Va s a l * gf l) :=
  (int_gf hN).bdd_mul (c := N * (1 + 1 / s)) (meas_Va s a).aestronglyMeasurable
    (Eventually.of_forall fun l => Va_bd s hs a l)

lemma int_Da {N : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (a : Fin N) :
    Integrable (fun l => Da s a l * gf l) := by
  have h1 : Integrable (fun l => Ha s a l * gf l) :=
    (int_gf hN).bdd_mul (c := N * (1 / s)) (meas_Ha s a).aestronglyMeasurable
      (Eventually.of_forall fun l => Ha_bd s hs a l)
  have h2 : Integrable (fun l => (Pa a l * vd l) * ga l) :=
    int_poly hN _ _ _ ((meas_Pa a).mul cont_vd.measurable) (Pa_bd a)
  have h3 : Integrable (fun l => (l a * vd l) * ga l) := by
    refine int_poly hN (Fintype.card (Of N) + 1) 1 _ (by
      exact (measurable_pi_apply a).mul cont_vd.measurable) fun l => ?_
    rw [abs_mul, abs_of_nonneg (vd_nonneg l), one_mul, pow_succ, mul_comm]
    have := abs_le_bb l a
    have h0 := one_le_bb l
    exact mul_le_mul (vd_le l) (by linarith) (abs_nonneg _) (by positivity)
  have h4 := (h2.sub (h3.const_mul (2 * N))).bdd_mul (c := N * (1 + 1 / s))
    (meas_Va s a).aestronglyMeasurable (Eventually.of_forall fun l => Va_bd s hs a l)
  refine (h1.add h4).congr (Eventually.of_forall fun l => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Da, gf]; ring

lemma ibp {m : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin (m + 1)) :
    ∫ l : Fin (m + 1) → ℝ, Da s a l * gf l = 0 := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) a).symm
  have i1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    (int_Va (Nat.succ_pos m) s hs a)
  have i2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    (int_Da (Nat.succ_pos m) s hs a)
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have e : ∀ z : ℝ × (Fin m → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) a).symm z
      = Fin.insertNth (α := fun _ => ℝ) a z.1 z.2 := fun z => rfl
  simp only [Function.comp_def, e] at i1 i2 ⊢
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [i1.prod_left_ae, i2.prod_left_ae] with r j1 j2
  refine int_deriv_zero _ _ (Finset.univ.image r) ?_ (fun x hx => ?_) j1 j2
  · have hc : Continuous fun x : ℝ => (Fin.insertNth (α := fun _ => ℝ) a x r : Fin (m + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      refine Fin.succAboveCases a ?_ (fun j => ?_) i
      · simpa using continuous_id'
      · simpa using continuous_const
    have h1 : Continuous (Va s a : (Fin (m + 1) → ℝ) → ℝ) := by
      unfold Va hh
      refine continuous_finsetSum _ fun c _ => Continuous.div (by fun_prop) (by fun_prop) fun l => ?_
      positivity
    exact (h1.comp hc).mul (cont_gf.comp hc)
  · have := deriv_all s hs a (Fin.insertNth (α := fun _ => ℝ) a x r) (fun c hc => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      intro h
      exact hx (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩))
    simpa only [Fin.update_insertNth, Fin.insertNth_apply_same] using this

noncomputable def Ww {N : ℕ} (s : ℝ) (l : Fin N → ℝ) : ℝ :=
  ∑ a, ∑ c, if a = c then 0 else 2 * s / ((l a - l c) ^ 2 + s) ^ 2

lemma Ww_nonneg {N : ℕ} (s : ℝ) (hs : 0 < s) (l : Fin N → ℝ) : 0 ≤ Ww s l :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by split_ifs <;> positivity

lemma int_Ww {N : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) :
    Integrable (fun l : Fin N → ℝ => Ww s l * gf l) := by
  refine (int_gf hN).bdd_mul (c := N * (N * (2 / s))) ?_ (Eventually.of_forall fun l => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold Ww
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ => ?_
    split_ifs <;> fun_prop
  · rw [Real.norm_of_nonneg (Ww_nonneg s hs l)]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum (g := fun _ => 2 / s) fun c _ => ?_).trans
      (by simp)
    split_ifs
    · positivity
    · rw [div_le_div_iff₀ (by positivity) hs]
      nlinarith [sq_nonneg (l a - l c), mul_nonneg hs.le (sq_nonneg (l a - l c)),
        sq_nonneg ((l a - l c) ^ 2)]

theorem loop {m : ℕ} (s : ℝ) (hs : 0 < s) :
    ∫ l : Fin (m + 1) → ℝ, Ww s l * gf l ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * ∫ l : Fin (m + 1) → ℝ, gf l := by
  have h0 : ∫ l : Fin (m + 1) → ℝ, ∑ a, Da s a l * gf l = 0 := by
    rw [integral_finsetSum _ fun a _ => int_Da (Nat.succ_pos m) s hs a]
    exact Finset.sum_eq_zero fun a _ => ibp s hs a
  have i1 := int_Ww (Nat.succ_pos m) s hs
  have i2 := (int_gf (Nat.succ_pos m)).const_mul (((m + 1 : ℕ) : ℝ) ^ 3)
  have h1 : ∫ l : Fin (m + 1) → ℝ, (Ww s l * gf l - ((m + 1 : ℕ) : ℝ) ^ 3 * gf l) ≤
      ∫ l : Fin (m + 1) → ℝ, ∑ a, Da s a l * gf l := by
    refine integral_mono (i1.sub i2)
      (integrable_finsetSum _ fun a _ => int_Da (Nat.succ_pos m) s hs a) fun l => ?_
    by_cases hg : gf l = 0
    · simp [hg]
    · have hl := (strictAnti_of_gf l hg).injective
      have := mul_le_mul_of_nonneg_right (pointwise s hs l hl) (gf_nonneg l)
      simp only [← Finset.sum_mul]
      simp only [Da, Ha, Va, Pa, Ww]
      rw [← sub_mul]
      exact this
  rw [integral_sub i1 i2, h0, integral_const_mul] at h1
  linarith

end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

noncomputable def qf {N : ℕ} (a : MatrixEntries N) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  v.ofLp ⬝ᵥ (symmetricMatrix a *ᵥ v.ofLp)

lemma sum_sq_ball {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, pow_two]

/-- a vector near the top eigenvector gives a large quadratic form -/
lemma qf_large {N : ℕ} (a : MatrixEntries N) (Q : Mat N) (l : Fin N → ℝ) (hQ : Qᵀ * Q = 1)
    (hd : symmetricMatrix a = Q * Matrix.diagonal l * Qᵀ) (k : Fin N) (σ M : ℝ)
    (hσ : |σ| = 1) (hk : σ * l k = M) (hM : ∀ j, |l j| ≤ M)
    (v : EuclideanSpace ℝ (Fin N))
    (hv : ‖v - WithLp.toLp 2 (Q *ᵥ Pi.single k (3 / 4 : ℝ))‖ ≤ 1 / 8) :
    3 / 8 * M ≤ σ * qf a v := by
  set w : Fin N → ℝ := Qᵀ *ᵥ v.ofLp with hw
  have hq : qf a v = ∑ j, l j * w j ^ 2 := by
    unfold qf
    rw [hd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hw]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs : ∑ j, (w j - (Pi.single k (3 / 4 : ℝ) : Fin N → ℝ) j) ^ 2 ≤ 1 / 64 := by
    set u := v - WithLp.toLp 2 (Q *ᵥ Pi.single k (3 / 4 : ℝ))
    have hu : Qᵀ *ᵥ u.ofLp = w - Pi.single k (3 / 4 : ℝ) := by
      simp only [u, WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, hw]
    have h1 : (Qᵀ *ᵥ u.ofLp) ⬝ᵥ (Qᵀ *ᵥ u.ofLp) = u.ofLp ⬝ᵥ u.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, mul_eq_one_comm.1 hQ, Matrix.one_mulVec]
    rw [hu, sum_sq_ball u] at h1
    have h2 : ∑ j, (w j - (Pi.single k (3 / 4 : ℝ) : Fin N → ℝ) j) ^ 2 = ‖u‖ ^ 2 := by
      rw [← h1]; simp [dotProduct, pow_two]
    rw [h2]
    nlinarith [norm_nonneg u]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
  have hr : ∑ j ∈ Finset.univ.erase k, (w j - (Pi.single k (3 / 4 : ℝ) : Fin N → ℝ) j) ^ 2 =
      ∑ j ∈ Finset.univ.erase k, w j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [hr] at hs
  simp only [Pi.single_eq_same] at hs
  have hr0 : 0 ≤ ∑ j ∈ Finset.univ.erase k, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hwk : 5 / 8 ≤ w k := by nlinarith [sq_nonneg (w k - 3 / 4)]
  have hb : -(M * ∑ j ∈ Finset.univ.erase k, w j ^ 2) ≤
      ∑ j ∈ Finset.univ.erase k, σ * l j * w j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |σ * l j| ≤ M := by rw [abs_mul, hσ, one_mul]; exact hM j
    have := neg_le_of_abs_le h1
    nlinarith [sq_nonneg (w j)]
  have e : σ * qf a v = M * w k ^ 2 + ∑ j ∈ Finset.univ.erase k, σ * l j * w j ^ 2 := by
    rw [hq, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← hk]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have h5 : ∑ j ∈ Finset.univ.erase k, w j ^ 2 ≤ 1 / 64 := by nlinarith [sq_nonneg (w k - 3 / 4)]
  have h6 : 25 / 64 ≤ w k ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hM0, mul_le_mul_of_nonneg_left h6 hM0]

lemma center_norm {N : ℕ} (Q : Mat N) (hQ : Qᵀ * Q = 1) (k : Fin N) :
    ‖WithLp.toLp 2 (Q *ᵥ Pi.single k (3 / 4 : ℝ))‖ = 3 / 4 := by
  have h : ‖WithLp.toLp 2 (Q *ᵥ Pi.single k (3 / 4 : ℝ))‖ ^ 2 = (3 / 4) ^ 2 := by
    rw [← sum_sq_ball]
    change (Q *ᵥ Pi.single k (3 / 4 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single k (3 / 4 : ℝ)) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
    simp [pow_two]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

/-- some half of the ball average sees the spectral range -/
lemma range_center {n : ℕ} (a : MatrixEntries (n + 2)) :
    ∃ y : EuclideanSpace ℝ (Fin (n + 2)), ‖y‖ = 3 / 4 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ v, ‖v - y‖ ≤ 1 / 8 →
        3 / 16 * (eigenvalue a 0 - eigenvalue a (Fin.last (n + 1))) ≤ σ * qf a v := by
  obtain ⟨Q, hQ, hd⟩ := exists_decomp a
  have hanti := eigenvalue_antitone a
  have h1 : ∀ j, eigenvalue a j ≤ eigenvalue a 0 := fun j => hanti (Fin.zero_le j)
  have h2 : ∀ j, eigenvalue a (Fin.last (n + 1)) ≤ eigenvalue a j := fun j => hanti (Fin.le_last j)
  have h3 := h1 (Fin.last (n + 1))
  rcases le_total (-eigenvalue a (Fin.last (n + 1))) (eigenvalue a 0) with h | h
  · refine ⟨_, center_norm Q hQ 0, 1, Or.inl rfl, fun v hv => ?_⟩
    have := qf_large a Q _ hQ hd 0 1 _ (by simp) rfl (fun j => by
      rw [one_mul]; exact abs_le.2 ⟨by linarith [h2 j], h1 j⟩) v hv
    linarith
  · refine ⟨_, center_norm Q hQ (Fin.last (n + 1)), -1, Or.inr rfl, fun v hv => ?_⟩
    have := qf_large a Q _ hQ hd (Fin.last (n + 1)) (-1) _ (by simp) rfl (fun j => by
      rw [neg_one_mul]; exact abs_le.2 ⟨by linarith [h2 j], by linarith [h1 j]⟩) v hv
    linarith

end OMA.P424831
end

section
open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

lemma symm_sub {N : ℕ} (a b : MatrixEntries N) :
    symmetricMatrix (a - b) = symmetricMatrix a - symmetricMatrix b := map_sub symL a b

lemma gw_pos {N : ℕ} (a : MatrixEntries N) : 0 < gaussianWeight a := Real.exp_pos _

lemma cont_symm {N : ℕ} : Continuous (symmetricMatrix : MatrixEntries N → Mat N) := by
  unfold symmetricMatrix
  fun_prop

lemma cont_gw {N : ℕ} : Continuous (gaussianWeight : MatrixEntries N → ℝ) := by
  unfold gaussianWeight
  exact Real.continuous_exp.comp (continuous_const.mul
    (Continuous.matrix_trace (cont_symm.pow 2)))

lemma trace_shift {N : ℕ} (H : Mat N) (v : Fin N → ℝ) (c : ℝ) :
    ((H - c • Matrix.vecMulVec v v) ^ 2).trace =
      (H ^ 2).trace - 2 * c * (v ⬝ᵥ (H *ᵥ v)) + c ^ 2 * (v ⬝ᵥ v) ^ 2 := by
  have h1 : (H * Matrix.vecMulVec v v).trace = v ⬝ᵥ (H *ᵥ v) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have h2 : (Matrix.vecMulVec v v * H).trace = v ⬝ᵥ (H *ᵥ v) := by
    rw [Matrix.trace_mul_comm, h1]
  have h3 : (Matrix.vecMulVec v v * Matrix.vecMulVec v v).trace = (v ⬝ᵥ v) ^ 2 := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.vecMulVec_mulVec]
    simp [pow_two]
  rw [pow_two, pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    h1, h2, h3]
  simp only [smul_eq_mul]; ring

lemma mgf {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hv : ‖v‖ ≤ 1) :
    ∫⁻ a : MatrixEntries N, ENNReal.ofReal (gaussianWeight a) *
        ENNReal.ofReal (Real.exp (N * (σ * qf a v)))
      ≤ ENNReal.ofReal (Real.exp (N / 4)) * ∫⁻ a : MatrixEntries N, ENNReal.ofReal (gaussianWeight a) := by
  set b : MatrixEntries N := toE ((σ / 2) • Matrix.vecMulVec v.ofLp v.ofLp)
  have hb : symmetricMatrix b = (σ / 2) • Matrix.vecMulVec v.ofLp v.ofLp := by
    apply symm_toE
    rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hs : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ a : MatrixEntries N, ENNReal.ofReal (gaussianWeight a) *
        ENNReal.ofReal (Real.exp (N * (σ * qf a v))) ≤
        ENNReal.ofReal (Real.exp (N / 4)) * ENNReal.ofReal (gaussianWeight (a - b)) := by
    intro a
    rw [← ENNReal.ofReal_mul (gw_pos a).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianWeight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, symm_sub, hb, trace_shift, sum_sq_ball]
    change _ + _ ≤ _ / 4 + -_ * (_ - 2 * (σ / 2) * qf a v + _)
    have h4 : (‖v‖ ^ 2) ^ 2 ≤ 1 := by
      have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
      exact pow_le_one₀ (by positivity) this
    have h5 : (N : ℝ) * (‖v‖ ^ 2) ^ 2 ≤ N * 1 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N)
    have h6 : (N : ℝ) * ((σ / 2) ^ 2 * (‖v‖ ^ 2) ^ 2) = (N * (‖v‖ ^ 2) ^ 2) / 4 := by
      rw [div_pow, hs]; ring
    nlinarith
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  exact (lintegral_sub_right_eq_self (μ := (volume : Measure (MatrixEntries N)))
    (fun a => ENNReal.ofReal (gaussianWeight a)) b).le

noncomputable def rg {n : ℕ} (a : MatrixEntries (n + 2)) : ℝ :=
  eigenvalue a 0 - eigenvalue a (Fin.last (n + 1))

lemma cont_qf {N : ℕ} : Continuous (fun p : MatrixEntries N × EuclideanSpace ℝ (Fin N) =>
    qf p.1 p.2) := by
  unfold qf
  have h1 : Continuous fun p : MatrixEntries N × EuclideanSpace ℝ (Fin N) => p.2.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  exact Continuous.dotProduct h1 (Continuous.matrix_mulVec (cont_symm.comp continuous_fst) h1)

lemma exp_moment (n : ℕ) :
    ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) *
      ENNReal.ofReal (Real.exp (3 / 16 * ((n + 2 : ℕ) : ℝ) * rg a)) ≤
    ENNReal.ofReal (8 ^ (n + 2) * (2 * Real.exp (((n + 2 : ℕ) : ℝ) / 4))) *
      ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) := by
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Z := ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a)
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
  set f : MatrixEntries (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) → ℝ≥0∞ := fun a v =>
    ENNReal.ofReal (Real.exp (N * (1 * qf a v))) + ENNReal.ofReal (Real.exp (N * (-1 * qf a v)))
  have hf : Measurable (Function.uncurry f) := by
    have h := cont_qf (N := n + 2)
    have h1 : Continuous (fun p : MatrixEntries (n + 2) × EuclideanSpace ℝ (Fin (n + 2)) =>
      Real.exp (N * (1 * qf p.1 p.2))) := by fun_prop
    have h2 : Continuous (fun p : MatrixEntries (n + 2) × EuclideanSpace ℝ (Fin (n + 2)) =>
      Real.exp (N * (-1 * qf p.1 p.2))) := by fun_prop
    exact h1.measurable.ennreal_ofReal.add h2.measurable.ennreal_ofReal
  have hw : Measurable fun a : MatrixEntries (n + 2) => ENNReal.ofReal (gaussianWeight a) :=
    cont_gw.measurable.ennreal_ofReal
  have hA : ∀ a : MatrixEntries (n + 2), ENNReal.ofReal (Real.exp (3 / 16 * N * rg a)) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 8)) ≤ ∫⁻ v in B, f a v := by
    intro a
    obtain ⟨y, hy, σ, hσ, h⟩ := range_center a
    have hsub : Metric.closedBall y (1 / 8) ⊆ B := by
      intro v hv
      rw [mem_closedBall_iff_norm] at hv
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (v - y) y
      rw [sub_add_cancel] at this; linarith
    calc _ = ∫⁻ _ in Metric.closedBall y (1 / 8), ENNReal.ofReal (Real.exp (3 / 16 * N * rg a)) := by
          rw [setLIntegral_const, Measure.addHaar_closedBall_center volume y]
      _ ≤ ∫⁻ v in Metric.closedBall y (1 / 8), f a v := by
          refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
          rw [mem_closedBall_iff_norm] at hv
          have h1 := h v hv
          have h2 : 3 / 16 * N * rg a ≤ N * (σ * qf a v) := by
            calc _ = N * (3 / 16 * rg a) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 hN0
          have h3 := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)
          rcases hσ with rfl | rfl
          · exact h3.trans le_self_add
          · exact h3.trans le_add_self
      _ ≤ _ := lintegral_mono_set hsub
  have hV : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 8)) =
      ENNReal.ofReal ((1 / 8) ^ (n + 2)) * volume B := by
    have := Measure.addHaar_closedBall_mul (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))) 0
      (show (0 : ℝ) ≤ 1 / 8 by norm_num) (zero_le_one' ℝ)
    rw [mul_one] at this
    rw [this]; simp [B]
  have hB0 : volume B ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hB1 : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set T := ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) *
      ENNReal.ofReal (Real.exp (3 / 16 * N * rg a))
  have hmain : T * (ENNReal.ofReal ((1 / 8) ^ (n + 2)) * volume B) ≤
      (2 * (ENNReal.ofReal (Real.exp (N / 4)) * Z)) * volume B := by
    rw [← hV]
    calc _ = ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) *
      ENNReal.ofReal (Real.exp (3 / 16 * N * rg a)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 8)) :=
          (lintegral_mul_const' _ _ measure_closedBall_lt_top.ne).symm
      _ ≤ ∫⁻ a : MatrixEntries (n + 2), ∫⁻ v in B, ENNReal.ofReal (gaussianWeight a) * f a v := by
          refine lintegral_mono fun a => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
          gcongr
          exact hA a
      _ = ∫⁻ v in B, ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) * f a v :=
          lintegral_lintegral_swap ((hw.comp measurable_fst).mul hf).aemeasurable
      _ ≤ ∫⁻ _ in B, 2 * (ENNReal.ofReal (Real.exp (N / 4)) * Z) := by
          refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
          have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
          simp only [f, mul_add]
          rw [lintegral_add_left' , two_mul]
          · exact add_le_add (mgf v 1 (Or.inl rfl) hv') (mgf v (-1) (Or.inr rfl) hv')
          · have h1 : Continuous (fun a : MatrixEntries (n + 2) =>
              Real.exp (N * (1 * qf a v))) := by
              have := (cont_qf (N := n + 2)).comp (Continuous.prodMk_left v)
              simp only [Function.comp_def] at this
              fun_prop
            exact (hw.mul h1.measurable.ennreal_ofReal).aemeasurable
      _ = _ := by rw [setLIntegral_const]
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB0 hB1] at hmain
  have h8 : ENNReal.ofReal ((1 / 8) ^ (n + 2)) * ENNReal.ofReal (8 ^ (n + 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
  calc T = T * ENNReal.ofReal ((1 / 8) ^ (n + 2)) * ENNReal.ofReal (8 ^ (n + 2)) := by
        rw [mul_assoc, h8, mul_one]
    _ ≤ 2 * (ENNReal.ofReal (Real.exp (N / 4)) * Z) * ENNReal.ofReal (8 ^ (n + 2)) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]; ring

theorem range_bd (n : ℕ) :
    ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) * ENNReal.ofReal (rg a) ≤
      ENNReal.ofReal 32 * ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) := by
  have hE := exp_moment n
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hN2 : 2 ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set Z := ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a)
  set k : ℝ := 16 / (3 * N) * Real.exp (-(5 * N))
  have hw : Measurable fun a : MatrixEntries (n + 2) => ENNReal.ofReal (gaussianWeight a) :=
    cont_gw.measurable.ennreal_ofReal
  have h1 : ∀ a : MatrixEntries (n + 2), ENNReal.ofReal (rg a) ≤ ENNReal.ofReal (80 / 3) +
      ENNReal.ofReal k * ENNReal.ofReal (Real.exp (3 / 16 * N * rg a)) := by
    intro a
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := Real.add_one_le_exp (3 / 16 * N * rg a - 5 * N)
    have h3 : k * Real.exp (3 / 16 * N * rg a) = 16 / (3 * N) *
        Real.exp (3 / 16 * N * rg a - 5 * N) := by
      simp only [k]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h3]
    have h4 : 16 / (3 * N) * (3 / 16 * N * rg a - 5 * N + 1) ≤ 16 / (3 * N) *
        Real.exp (3 / 16 * N * rg a - 5 * N) := by gcongr
    have h5 : 16 / (3 * N) * (3 / 16 * N * rg a - 5 * N + 1) = rg a - 80 / 3 + 16 / (3 * N) := by
      field_simp; ring
    have h6 : 0 ≤ 16 / (3 * N) := by positivity
    linarith
  have hk : k * (8 ^ (n + 2) * (2 * Real.exp (N / 4))) ≤ 16 / 3 := by
    have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have e8 : (8 : ℝ) ^ (n + 2) ≤ Real.exp (3 * N) := by
      have : (8 : ℝ) ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      calc (8 : ℝ) ^ (n + 2) ≤ Real.exp 3 ^ (n + 2) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, ← hN]; congr 1; ring
    have e3 : (16 : ℝ) / (3 * N) ≤ 16 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc k * (8 ^ (n + 2) * (2 * Real.exp (N / 4)))
        ≤ 16 / 3 * Real.exp (-(5 * N)) * (Real.exp (3 * N) * (Real.exp 1 * Real.exp (N / 4))) := by
          simp only [k]; gcongr
      _ = 16 / 3 * Real.exp (-(5 * N) + (3 * N + (1 + N / 4))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ 16 / 3 * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := by norm_num
  have hm2 : AEMeasurable fun a : MatrixEntries (n + 2) => ENNReal.ofReal (gaussianWeight a) *
      ENNReal.ofReal (80 / 3) := hw.aemeasurable.mul_const _
  calc _ ≤ ∫⁻ a : MatrixEntries (n + 2), (ENNReal.ofReal (gaussianWeight a) * ENNReal.ofReal (80 / 3)
        + ENNReal.ofReal k * (ENNReal.ofReal (gaussianWeight a) *
          ENNReal.ofReal (Real.exp (3 / 16 * N * rg a)))) := by
        refine lintegral_mono fun a => ?_
        calc _ ≤ ENNReal.ofReal (gaussianWeight a) * (ENNReal.ofReal (80 / 3) +
            ENNReal.ofReal k * ENNReal.ofReal (Real.exp (3 / 16 * N * rg a))) := by
              gcongr; exact h1 a
          _ = _ := by ring
    _ ≤ Z * ENNReal.ofReal (80 / 3) + ENNReal.ofReal k *
        (ENNReal.ofReal (8 ^ (n + 2) * (2 * Real.exp (N / 4))) * Z) := by
        rw [lintegral_add_left' hm2, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ ≤ Z * ENNReal.ofReal (80 / 3) + ENNReal.ofReal (16 / 3) * Z := by
        rw [← mul_assoc (ENNReal.ofReal k), ← ENNReal.ofReal_mul (by positivity)]
        gcongr
    _ = _ := by
        rw [mul_comm Z, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831

noncomputable def DD {N : ℕ} (l : Fin N → ℝ) : ℝ := ∏ p : Of N, |l p.1.1 - l p.1.2|

noncomputable def Er {N : ℕ} (j : Fin N) (l : Fin N → ℝ) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Of N => ¬ (p.1.1 = j ∨ p.1.2 = j)), |l p.1.1 - l p.1.2|

lemma DD_split {N : ℕ} (j : Fin N) (l : Fin N → ℝ) :
    DD l = (∏ b ∈ Finset.univ.erase j, |l j - l b|) * Er j l := by
  unfold DD Er
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Of N => p.1.1 = j ∨ p.1.2 = j)]
  congr 1
  symm
  refine Finset.prod_bij (fun b hb => if h : j < b then (⟨(j, b), h⟩ : Of N) else
    ⟨(b, j), lt_of_le_of_ne (not_lt.1 h) (Finset.ne_of_mem_erase hb)⟩) ?_ ?_ ?_ ?_
  · intro b hb
    split_ifs <;> simp
  · intro b hb c hc h
    by_cases h1 : j < b <;> by_cases h2 : j < c <;> simp [h1, h2] at h
    · exact h
    all_goals first
      | exact h
      | exact absurd h.2 h1.ne'
      | exact absurd h.1 h1.ne
      | exact absurd h.1.symm h2.ne
      | exact absurd h.2 h2.ne
  · intro p hp
    obtain ⟨⟨a, b⟩, hab⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with h | h
    · subst h
      exact ⟨b, Finset.mem_erase.2 ⟨hab.ne', Finset.mem_univ _⟩, by simp [show a < b from hab]⟩
    · subst h
      exact ⟨a, Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩, by
        simp [not_lt_of_gt (show a < b from hab)]⟩
  · intro b hb
    split_ifs
    · rfl
    · exact abs_sub_comm _ _

lemma Er_update {N : ℕ} (j : Fin N) (l : Fin N → ℝ) (y : ℝ) :
    Er j (Function.update l j y) = Er j l := by
  unfold Er
  refine Finset.prod_congr rfl fun p hp => ?_
  have := (Finset.mem_filter.1 hp).2
  push Not at this
  rw [Function.update_of_ne this.1, Function.update_of_ne this.2]

lemma DD_update {N : ℕ} (j : Fin N) (l : Fin N → ℝ) (y : ℝ) :
    DD (Function.update l j y) = (∏ b ∈ Finset.univ.erase j, |y - l b|) * Er j l := by
  rw [DD_split j, Er_update, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma sq_update {N : ℕ} (j : Fin N) (l : Fin N → ℝ) (y : ℝ) :
    ∑ i, Function.update l j y i ^ 2 = ∑ i, l i ^ 2 - l j ^ 2 + y ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => l i ^ 2) (Finset.mem_univ j), Function.update_self]
  have : ∑ i ∈ Finset.univ.erase j, Function.update l j y i ^ 2 =
      ∑ i ∈ Finset.univ.erase j, l i ^ 2 :=
    Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [this]; ring

lemma gf_eq {N : ℕ} (l : Fin N → ℝ) (h : StrictAnti l) : gf l = DD l * ga l := by
  rw [gf, vd_eq l h, DD]

lemma upd_anti {N : ℕ} (l : Fin N → ℝ) (h : StrictAnti l) (j : Fin N) (y : ℝ)
    (h1 : ∀ a, a < j → y < l a) (h2 : ∀ a, j < a → l a < y) : StrictAnti (Function.update l j y) := by
  intro p q hpq
  by_cases hp : p = j
  · subst hp
    rw [Function.update_self, Function.update_of_ne hpq.ne']; exact h2 q hpq
  · by_cases hq : q = j
    · subst hq
      rw [Function.update_self, Function.update_of_ne hp]; exact h1 p hpq
    · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact h hpq

/-- moving either end of a gap inwards: one of the two moves costs at most a factor `u / g` -/
lemma two_moves {n : ℕ} (l : Fin (n + 2) → ℝ) (h : StrictAnti l) (i : Fin (n + 1)) (u : ℝ)
    (hu : 0 < u) (hg : u < l i.castSucc - l i.succ) :
    u * gf l ≤ (l i.castSucc - l i.succ) * (gf (Function.update l i.succ (l i.castSucc - u)) +
      gf (Function.update l i.castSucc (l i.succ + u))) := by
  set p := i.castSucc with hp
  set q := i.succ with hq
  have hpq : p < q := Fin.castSucc_lt_succ
  have hle : ∀ a, a < q → a ≤ p := fun a ha => Fin.le_castSucc_iff.2 ha
  have hge : ∀ a, p < a → q ≤ a := fun a ha => Fin.castSucc_lt_iff_succ_le.1 ha
  have hA : StrictAnti (Function.update l q (l p - u)) := upd_anti l h q _
    (fun a ha => by linarith [h.antitone (hle a ha)]) (fun a ha => by linarith [h ha])
  have hB : StrictAnti (Function.update l p (l q + u)) := upd_anti l h p _
    (fun a ha => by linarith [h ha]) (fun a ha => by linarith [h.antitone (hge a ha)])
  set X := gf (Function.update l q (l p - u)) with hX
  set Y := gf (Function.update l p (l q + u)) with hY
  set g := l p - l q with hgdef
  have hX0 : 0 ≤ X := gf_nonneg _
  have hY0 : 0 ≤ Y := gf_nonneg _
  have hf0 : 0 ≤ gf l := gf_nonneg _
  have hg0 : 0 < g := hu.trans hg
  set S := (Finset.univ.erase q).erase p with hS
  have hS' : (Finset.univ.erase p).erase q = S := Finset.erase_right_comm
  have hpm : p ∈ Finset.univ.erase q := Finset.mem_erase.2 ⟨hpq.ne, Finset.mem_univ _⟩
  have hqm : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.ne', Finset.mem_univ _⟩
  have eA : DD (Function.update l q (l p - u)) = u * (∏ b ∈ S, |l p - u - l b|) * Er q l := by
    rw [DD_update, ← Finset.mul_prod_erase _ _ hpm]
    congr 2; rw [show l p - u - l p = -u by ring, abs_neg, abs_of_pos hu]
  have eB : DD (Function.update l p (l q + u)) = u * (∏ b ∈ S, |l q + u - l b|) * Er p l := by
    rw [DD_update, ← Finset.mul_prod_erase _ _ hqm, hS']
    congr 2; rw [show l q + u - l q = u by ring, abs_of_pos hu]
  have e1 : DD l = g * (∏ b ∈ S, |l q - l b|) * Er q l := by
    rw [DD_split q, ← Finset.mul_prod_erase _ _ hpm]
    congr 2; rw [abs_sub_comm, abs_of_pos hg0]
  have e2 : DD l = g * (∏ b ∈ S, |l p - l b|) * Er p l := by
    rw [DD_split p, ← Finset.mul_prod_erase _ _ hqm, hS']
    congr 2; rw [abs_of_pos hg0]
  have hprod : (∏ b ∈ S, |l q - l b|) * (∏ b ∈ S, |l p - l b|) ≤
      (∏ b ∈ S, |l p - u - l b|) * (∏ b ∈ S, |l q + u - l b|) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun b hb => ?_
    rw [← abs_mul, ← abs_mul]
    have hb1 : b ≠ p := Finset.ne_of_mem_erase hb
    have hb2 : b ≠ q := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hk : 0 ≤ (l q - l b) * (l p - l b) := by
      rcases lt_or_gt_of_ne hb1 with h1 | h1
      · have := h h1; have h3 := h (h1.trans hpq)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have := h (lt_of_le_of_ne (hge b h1) (Ne.symm hb2)); have h3 := h h1
        exact mul_nonneg (by linarith) (by linarith)
    have e : (l p - u - l b) * (l q + u - l b) = (l q - l b) * (l p - l b) + u * (g - u) := by
      rw [hgdef]; ring
    have hk2 : 0 ≤ u * (g - u) := mul_nonneg hu.le (by linarith)
    rw [e, abs_of_nonneg hk, abs_of_nonneg (add_nonneg hk hk2)]
    linarith
  have hga : ga l * ga l ≤ ga (Function.update l q (l p - u)) * ga (Function.update l p (l q + u)) := by
    unfold ga
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sq_update, sq_update]
    have e : (∑ i, l i ^ 2 - l q ^ 2 + (l p - u) ^ 2) + (∑ i, l i ^ 2 - l p ^ 2 + (l q + u) ^ 2)
        = 2 * ∑ i, l i ^ 2 - 2 * (u * (g - u)) := by rw [hgdef]; ring
    have hk2 : 0 ≤ u * (g - u) := mul_nonneg hu.le (by linarith)
    have := mul_nonneg (Nat.cast_nonneg (n + 2) : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) hk2
    nlinarith
  have hE1 : 0 ≤ Er q l := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hE2 : 0 ≤ Er p l := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hkey : (u * gf l) ^ 2 ≤ (g * X) * (g * Y) := by
    have a1 : gf l * gf l = g ^ 2 * (((∏ b ∈ S, |l q - l b|) * (∏ b ∈ S, |l p - l b|)) *
        (Er q l * Er p l) * (ga l * ga l)) := by
      rw [gf_eq l h]
      calc DD l * ga l * (DD l * ga l) = DD l * DD l * (ga l * ga l) := by ring
        _ = (g * (∏ b ∈ S, |l q - l b|) * Er q l) * (g * (∏ b ∈ S, |l p - l b|) * Er p l)
            * (ga l * ga l) := by rw [← e1, ← e2]
        _ = _ := by ring
    have a2 : X * Y = u ^ 2 * (((∏ b ∈ S, |l p - u - l b|) * (∏ b ∈ S, |l q + u - l b|)) *
        (Er q l * Er p l) * (ga (Function.update l q (l p - u)) *
          ga (Function.update l p (l q + u)))) := by
      rw [hX, hY, gf_eq _ hA, gf_eq _ hB, eA, eB]; ring
    have a3 := mul_le_mul (mul_le_mul_of_nonneg_right hprod (mul_nonneg hE1 hE2)) hga
      (mul_nonneg (ga_pos _).le (ga_pos _).le) (by
        refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg hE1 hE2) <;>
        exact Finset.prod_nonneg fun _ _ => abs_nonneg _)
    calc (u * gf l) ^ 2 = u ^ 2 * (gf l * gf l) := by ring
      _ ≤ g ^ 2 * (X * Y) := by
        rw [a1, a2]
        have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ u ^ 2 * g ^ 2 by positivity)
        linarith
      _ = _ := by ring
  have h7 : u * gf l ≤ g * X + g * Y := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (g * X - g * Y), mul_nonneg (mul_nonneg hg0.le hX0) (mul_nonneg hg0.le hY0)]
  linarith

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831

noncomputable def gap {n : ℕ} (l : Fin (n + 2) → ℝ) (i : Fin (n + 1)) : ℝ :=
  l i.castSucc - l i.succ
noncomputable def mu {n : ℕ} (l : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (gap l)
noncomputable def RR {n : ℕ} (l : Fin (n + 2) → ℝ) : ℝ := l 0 - l (Fin.last (n + 1))
noncomputable def el {n : ℕ} (l : Fin (n + 2) → ℝ) : ℝ := 4 * RR l / (n + 1)

lemma sum_gap {n : ℕ} (l : Fin (n + 2) → ℝ) : ∑ i, gap l i = RR l := by
  unfold gap RR
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_castSucc l
  have h2 := Fin.sum_univ_succ l
  linarith

lemma mu_le {n : ℕ} (l : Fin (n + 2) → ℝ) (i : Fin (n + 1)) : mu l ≤ gap l i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma lt_mu {n : ℕ} (l : Fin (n + 2) → ℝ) (u : ℝ) : u < mu l ↔ ∀ k, u < gap l k := by
  simp [mu, Finset.lt_inf'_iff]

lemma gap_pos {n : ℕ} (l : Fin (n + 2) → ℝ) (h : StrictAnti l) (i : Fin (n + 1)) : 0 < gap l i :=
  sub_pos.2 (h Fin.castSucc_lt_succ)

lemma mu_pos {n : ℕ} (l : Fin (n + 2) → ℝ) (h : StrictAnti l) : 0 < mu l :=
  (lt_mu l 0).2 (gap_pos l h)

lemma RR_pos {n : ℕ} (l : Fin (n + 2) → ℝ) (h : StrictAnti l) : 0 < RR l :=
  sub_pos.2 (h (Fin.last_pos))

lemma cont_gap {n : ℕ} (i : Fin (n + 1)) : Continuous (fun l : Fin (n + 2) → ℝ => gap l i) := by
  unfold gap; fun_prop
lemma cont_mu {n : ℕ} : Continuous (mu : (Fin (n + 2) → ℝ) → ℝ) := by
  unfold mu
  exact Continuous.finset_inf'_apply _ fun i _ => cont_gap i
lemma cont_RR {n : ℕ} : Continuous (RR : (Fin (n + 2) → ℝ) → ℝ) := by unfold RR; fun_prop
lemma cont_el {n : ℕ} : Continuous (el : (Fin (n + 2) → ℝ) → ℝ) := by
  unfold el; exact (continuous_const.mul cont_RR).div_const _

/-- exchanging a coordinate with an extra variable preserves the integral -/
lemma swap {m : ℕ} (j : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ l, ∫⁻ y, F l y = ∫⁻ l, ∫⁻ y, F (Function.update l j y) (l j) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have hu : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => (Function.update p.1 j p.2, p.1 j)) := by
    refine Measurable.prodMk ?_ ((measurable_pi_apply j).comp measurable_fst)
    exact measurable_pi_iff.2 fun i => by
      by_cases h : i = j
      · subst h; simpa using measurable_snd
      · simpa [Function.update_of_ne h, Function.comp_def] using
          (measurable_pi_apply (X := fun _ => ℝ) i).comp measurable_fst
  have hF2 := hF.comp hu
  have m1 : Measurable fun l => ∫⁻ y, F l y := hF.lintegral_prod_right'
  have m2 : Measurable fun l : Fin (m + 1) → ℝ => ∫⁻ y, F (Function.update l j y) (l j) :=
    hF2.lintegral_prod_right'
  rw [← hmp.lintegral_comp m1, ← hmp.lintegral_comp m2]
  have e : ∀ z : ℝ × (Fin m → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm z
      = Fin.insertNth (α := fun _ => ℝ) j z.1 z.2 := fun z => rfl
  simp only [e, Fin.update_insertNth, Fin.insertNth_apply_same]
  have hi : Measurable fun p : (ℝ × (Fin m → ℝ)) =>
      (Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 : Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm.measurable
  have n1 : Measurable fun z : ℝ × (Fin m → ℝ) => ∫⁻ y, F (Fin.insertNth (α := fun _ => ℝ) j z.1 z.2) y :=
    m1.comp hi
  have n2 : Measurable fun z : ℝ × (Fin m → ℝ) =>
      ∫⁻ y, F (Fin.insertNth (α := fun _ => ℝ) j y z.2) z.1 := by
    have := m2.comp hi
    simpa only [Function.comp_def, Fin.update_insertNth, Fin.insertNth_apply_same] using this
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ n1.aemeasurable,
    lintegral_prod_symm _ n2.aemeasurable]
  refine lintegral_congr fun r => ?_
  refine lintegral_lintegral_swap ?_
  exact (hF.comp ((hi.comp (measurable_fst.prodMk measurable_const)).prodMk
    measurable_snd)).aemeasurable

/-- the interior gaps -/
def II (n : ℕ) : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ Fin.last n

lemma II_ne {n : ℕ} {i : Fin (n + 1)} (hi : i ∈ II n) :
    (0 : Fin (n + 2)) ≠ i.castSucc ∧ (0 : Fin (n + 2)) ≠ i.succ ∧
      Fin.last (n + 1) ≠ i.castSucc ∧ Fin.last (n + 1) ≠ i.succ := by
  obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hi
  refine ⟨fun h => h0 ?_, (Fin.succ_ne_zero i).symm, (Fin.castSucc_lt_last i).ne', fun h => h1 ?_⟩
  · exact Fin.castSucc_injective _ h.symm
  · exact Fin.succ_injective _ h.symm

lemma II_card {n : ℕ} (hn : 1 ≤ n) : ((II n).card : ℝ) = n - 1 := by
  have : II n = (Finset.univ.erase 0).erase (Fin.last n) := by
    ext i; simp [II, and_comm]
  have hne : Fin.last n ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [this, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Nat.add_sub_cancel, Nat.cast_sub hn, Nat.cast_one]

/-- weight carried by a configuration with small gap `i` -/
noncomputable def ka {n : ℕ} (i : Fin (n + 1)) (l l' : Fin (n + 2) → ℝ) : ℝ :=
  (if gap l i ≤ el l then gap l i else 0) * gf l' / RR l

lemma ptwise {n : ℕ} (hn : 5 ≤ n) (l : Fin (n + 2) → ℝ) (h : StrictAnti l) (u : ℝ) (hu : 0 < u)
    (hum : u < mu l) :
    n / 2 * u * gf l / RR l ≤ ∑ i ∈ II n,
      (ka i l (Function.update l i.succ (l i.castSucc - u)) +
        ka i l (Function.update l i.castSucc (l i.succ + u))) := by
  have hR := RR_pos l h
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hel : 0 < el l := by unfold el; positivity
  have hf := (gf_pos l h).le
  have h1 : ∀ i ∈ II n, (1 - gap l i / el l) * (u * gf l / RR l) ≤
      ka i l (Function.update l i.succ (l i.castSucc - u)) +
        ka i l (Function.update l i.castSucc (l i.succ + u)) := by
    intro i _
    have h2 := two_moves l h i u hu ((lt_mu l u).1 hum i)
    have hpos : 0 ≤ u * gf l / RR l := by positivity
    unfold ka
    split_ifs with hc
    · have h3 : (1 - gap l i / el l) * (u * gf l / RR l) ≤ 1 * (u * gf l / RR l) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos
        have : 0 ≤ gap l i / el l := div_nonneg (gap_pos l h i).le hel.le
        linarith
      refine h3.trans ?_
      rw [one_mul, ← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right h2 hR.le
    · have : 1 < gap l i / el l := (one_lt_div hel).2 (not_le.1 hc)
      simp only [zero_mul, zero_div, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  have h4 : ∑ i ∈ II n, gap l i ≤ RR l := by
    rw [← sum_gap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (gap_pos l h i).le
  have h5 : (∑ i ∈ II n, gap l i) / el l ≤ (n + 1) / 4 := by
    rw [div_le_iff₀ hel]
    refine h4.trans (le_of_eq ?_)
    unfold el; field_simp
  have h6 : (n : ℝ) / 2 ≤ ∑ i ∈ II n, (1 : ℝ) - (∑ i ∈ II n, gap l i) / el l := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, II_card (by omega)]; linarith
  have hpos : 0 ≤ u * gf l / RR l := by positivity
  calc _ = n / 2 * (u * gf l / RR l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 hpos

def Sm {n : ℕ} (i : Fin (n + 1)) : Set (Fin (n + 2) → ℝ) := {l | ∀ k, k ≠ i → gap l i < gap l k}

lemma Sm_meas {n : ℕ} (i : Fin (n + 1)) : MeasurableSet (Sm i : Set (Fin (n + 2) → ℝ)) := by
  have : (Sm i : Set (Fin (n + 2) → ℝ)) = ⋂ k, ⋂ (_ : k ≠ i), {l | gap l i < gap l k} := by
    ext l; simp [Sm]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt (cont_gap i).measurable (cont_gap k).measurable

lemma Sm_sum {n : ℕ} (S : Finset (Fin (n + 1))) (l : Fin (n + 2) → ℝ) (x : ℝ≥0∞) :
    ∑ i ∈ S, (Sm i).indicator (fun _ => x) l ≤ x := by
  classical
  by_cases h : ∃ i ∈ S, l ∈ Sm i
  · obtain ⟨i, hi, hl⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact Set.indicator_le_self _ _ _
    · intro k _ hk
      refine Set.indicator_of_notMem (fun hk' => ?_) _
      exact lt_asymm (hl k hk) (hk' i hk.symm)
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i hi) _]
    exact bot_le

noncomputable def KA {n : ℕ} (i : Fin (n + 1)) (l : Fin (n + 2) → ℝ) (y : ℝ) : ℝ≥0∞ :=
  if 0 < l i.castSucc - y ∧ l i.castSucc - y < mu l then
    ENNReal.ofReal (ka i l (Function.update l i.succ y)) else 0

noncomputable def KB {n : ℕ} (i : Fin (n + 1)) (l : Fin (n + 2) → ℝ) (y : ℝ) : ℝ≥0∞ :=
  if 0 < y - l i.succ ∧ y - l i.succ < mu l then
    ENNReal.ofReal (ka i l (Function.update l i.castSucc y)) else 0

lemma meas_upd {N : ℕ} (j : Fin N) :
    Measurable (fun p : (Fin N → ℝ) × ℝ => Function.update p.1 j p.2) :=
  measurable_pi_iff.2 fun i => by
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simpa [Function.update_of_ne h, Function.comp_def] using
          (measurable_pi_apply (X := fun _ => ℝ) i).comp measurable_fst

lemma meas_ka {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    Measurable (fun p : (Fin (n + 2) → ℝ) × ℝ => ENNReal.ofReal (ka i p.1 (Function.update p.1 j p.2))) := by
  unfold ka
  refine Measurable.ennreal_ofReal (Measurable.div (Measurable.mul (Measurable.ite ?_ ?_ ?_) ?_) ?_)
  · exact measurableSet_le ((cont_gap i).measurable.comp measurable_fst)
      (cont_el.measurable.comp measurable_fst)
  · exact (cont_gap i).measurable.comp measurable_fst
  · exact measurable_const
  · exact cont_gf.measurable.comp (meas_upd j)
  · exact cont_RR.measurable.comp measurable_fst

lemma meas_KA {n : ℕ} (i : Fin (n + 1)) : Measurable (Function.uncurry (KA i)) := by
  unfold KA Function.uncurry
  refine Measurable.ite (MeasurableSet.inter ?_ ?_) (meas_ka i _) measurable_const
  · exact measurableSet_lt (g := fun p : (Fin (n + 2) → ℝ) × ℝ => p.1 i.castSucc - p.2) measurable_const (by fun_prop)
  · exact measurableSet_lt (f := fun p : (Fin (n + 2) → ℝ) × ℝ => p.1 i.castSucc - p.2) (by fun_prop)
      (cont_mu.measurable.comp measurable_fst)

lemma meas_KB {n : ℕ} (i : Fin (n + 1)) : Measurable (Function.uncurry (KB i)) := by
  unfold KB Function.uncurry
  refine Measurable.ite (MeasurableSet.inter ?_ ?_) (meas_ka i _) measurable_const
  · exact measurableSet_lt (g := fun p : (Fin (n + 2) → ℝ) × ℝ => p.2 - p.1 i.succ) measurable_const (by fun_prop)
  · exact measurableSet_lt (f := fun p : (Fin (n + 2) → ℝ) × ℝ => p.2 - p.1 i.succ) (by fun_prop)
      (cont_mu.measurable.comp measurable_fst)

/-- target weight -/
noncomputable def tw {n : ℕ} (l : Fin (n + 2) → ℝ) : ℝ := el l * (el l * gf l / RR l)

lemma box_bound {n : ℕ} (i : Fin (n + 1)) (l : Fin (n + 2) → ℝ) (G : ℝ → ℝ≥0∞) (I : Set ℝ)
    (hI : volume I = ENNReal.ofReal (el l)) (hIm : MeasurableSet I)
    (hG : ∀ y, G y ≠ 0 → l ∈ Sm i ∧ y ∈ I ∧ G y ≤ ENNReal.ofReal (el l * gf l / RR l)) :
    ∫⁻ y, G y ≤ (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
  by_cases hl : StrictAnti l ∧ l ∈ Sm i
  · have hel : 0 ≤ el l := by have := RR_pos l hl.1; unfold el; positivity
    rw [Set.indicator_of_mem hl.2]
    calc ∫⁻ y, G y ≤ ∫⁻ y, I.indicator (fun _ => ENNReal.ofReal (el l * gf l / RR l)) y := by
          refine lintegral_mono fun y => ?_
          by_cases h : G y = 0
          · rw [h]; exact bot_le
          · obtain ⟨_, h2, h3⟩ := hG y h
            rw [Set.indicator_of_mem h2]; exact h3
      _ = _ := by
          rw [lintegral_indicator hIm, setLIntegral_const, hI, tw, ENNReal.ofReal_mul hel, mul_comm]
  · have : ∀ y, G y = 0 := by
      intro y
      by_contra h
      obtain ⟨h1, _, h3⟩ := hG y h
      have h4 : gf l = 0 := by
        by_contra h5; exact hl ⟨strictAnti_of_gf l h5, h1⟩
      rw [h4] at h3; simp at h3; exact h h3
    simp [this]

lemma boundA {n : ℕ} (i : Fin (n + 1)) (hi : i ∈ II n) :
    ∫⁻ l, ∫⁻ y, KA i l y ≤ ∫⁻ l : Fin (n + 2) → ℝ, (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
  rw [swap i.succ _ (meas_KA i)]
  refine lintegral_mono fun l => ?_
  obtain ⟨z1, z2, z3, z4⟩ := II_ne hi
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  refine box_bound i l _ (Set.Ico (l i.castSucc - el l) (l i.castSucc)) (by simp)
    measurableSet_Ico fun y hy => ?_
  have hc1 : Function.update l i.succ y i.castSucc = l i.castSucc := Function.update_of_ne hne _ _
  have hR : RR (Function.update l i.succ y) = RR l := by
    unfold RR; rw [Function.update_of_ne z2, Function.update_of_ne z4]
  have hel : el (Function.update l i.succ y) = el l := by unfold el; rw [hR]
  have hg : gap (Function.update l i.succ y) i = l i.castSucc - y := by
    unfold gap; rw [hc1, Function.update_self]
  unfold KA at hy ⊢
  split_ifs at hy ⊢ with hc
  · rw [hc1, lt_mu] at hc
    obtain ⟨c1, c2⟩ := hc
    have c3 := c2 i
    rw [hg] at c3
    have hk : gap (Function.update l i.succ y) i ≤ el (Function.update l i.succ y) := by
      by_contra hk
      apply hy; unfold ka; rw [if_neg hk]; simp
    rw [hg, hel] at hk
    refine ⟨fun k hki => ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · have c4 := c2 k
      have hs : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
      change l i.castSucc - l i.succ < l k.castSucc - l k.succ
      unfold gap at c4
      rw [Function.update_of_ne hs] at c4
      by_cases hk2 : k.castSucc = i.succ
      · rw [hk2, Function.update_self] at c4
        rw [hk2]; linarith
      · rwa [Function.update_of_ne hk2] at c4
    · apply ENNReal.ofReal_le_ofReal
      unfold ka
      rw [Function.update_idem, Function.update_eq_self, hR, hg, hel, if_pos hk]
      by_cases hgf : gf l = 0
      · simp [hgf]
      · have := RR_pos l (strictAnti_of_gf l hgf)
        have := gf_nonneg l
        gcongr
  · exact absurd rfl hy

lemma boundB {n : ℕ} (i : Fin (n + 1)) (hi : i ∈ II n) :
    ∫⁻ l, ∫⁻ y, KB i l y ≤ ∫⁻ l : Fin (n + 2) → ℝ, (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
  rw [swap i.castSucc _ (meas_KB i)]
  refine lintegral_mono fun l => ?_
  obtain ⟨z1, z2, z3, z4⟩ := II_ne hi
  have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  refine box_bound i l _ (Set.Ioc (l i.succ) (l i.succ + el l)) (by simp)
    measurableSet_Ioc fun y hy => ?_
  have hc1 : Function.update l i.castSucc y i.succ = l i.succ := Function.update_of_ne hne _ _
  have hR : RR (Function.update l i.castSucc y) = RR l := by
    unfold RR; rw [Function.update_of_ne z1, Function.update_of_ne z3]
  have hel : el (Function.update l i.castSucc y) = el l := by unfold el; rw [hR]
  have hg : gap (Function.update l i.castSucc y) i = y - l i.succ := by
    unfold gap; rw [hc1, Function.update_self]
  unfold KB at hy ⊢
  split_ifs at hy ⊢ with hc
  · rw [hc1, lt_mu] at hc
    obtain ⟨c1, c2⟩ := hc
    have c3 := c2 i
    rw [hg] at c3
    have hk : gap (Function.update l i.castSucc y) i ≤ el (Function.update l i.castSucc y) := by
      by_contra hk
      apply hy; unfold ka; rw [if_neg hk]; simp
    rw [hg, hel] at hk
    refine ⟨fun k hki => ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · have c4 := c2 k
      have hs : k.castSucc ≠ i.castSucc := fun h => hki (Fin.castSucc_injective _ h)
      change l i.castSucc - l i.succ < l k.castSucc - l k.succ
      unfold gap at c4
      rw [Function.update_of_ne hs] at c4
      by_cases hk2 : k.succ = i.castSucc
      · rw [hk2, Function.update_self] at c4
        rw [hk2]; linarith
      · rwa [Function.update_of_ne hk2] at c4
    · apply ENNReal.ofReal_le_ofReal
      unfold ka
      rw [Function.update_idem, Function.update_eq_self, hR, hg, hel, if_pos hk]
      by_cases hgf : gf l = 0
      · simp [hgf]
      · have := RR_pos l (strictAnti_of_gf l hgf)
        have := gf_nonneg l
        gcongr
  · exact absurd rfl hy

lemma ka_nonneg {n : ℕ} (i : Fin (n + 1)) (l l' : Fin (n + 2) → ℝ) (h : StrictAnti l) :
    0 ≤ ka i l l' := by
  have h1 := RR_pos l h
  have h2 := gap_pos l h i
  have h3 := gf_nonneg l'
  unfold ka; split_ifs <;> positivity

lemma lower_slice {n : ℕ} (hn : 5 ≤ n) (l : Fin (n + 2) → ℝ) :
    ENNReal.ofReal (n / 8 * (mu l ^ 2 / RR l * gf l)) ≤
      ∑ i ∈ II n, ((∫⁻ y, KA i l y) + ∫⁻ y, KB i l y) := by
  by_cases hgf : gf l = 0
  · simp [hgf]
  have h := strictAnti_of_gf l hgf
  have hm := mu_pos l h
  have hR := RR_pos l h
  have hf := gf_nonneg l
  have eA : ∀ i, ∫⁻ y, KA i l y = ∫⁻ u, KA i l (l i.castSucc - u) :=
    fun i => (lintegral_sub_left_eq_self (fun y => KA i l y) _).symm
  have eB : ∀ i, ∫⁻ y, KB i l y = ∫⁻ u, KB i l (l i.succ + u) :=
    fun i => (lintegral_add_left_eq_self (fun y => KB i l y) _).symm
  have mA : ∀ i, Measurable fun u => KA i l (l i.castSucc - u) := fun i =>
    (meas_KA i).comp (measurable_const.prodMk (by fun_prop))
  have mB : ∀ i, Measurable fun u => KB i l (l i.succ + u) := fun i =>
    (meas_KB i).comp (measurable_const.prodMk (by fun_prop))
  simp only [eA, eB]
  have e1 : ∑ i ∈ II n, ((∫⁻ u, KA i l (l i.castSucc - u)) + ∫⁻ u, KB i l (l i.succ + u)) =
      ∫⁻ u, ∑ i ∈ II n, (KA i l (l i.castSucc - u) + KB i l (l i.succ + u)) := by
    rw [lintegral_finsetSum _ fun i _ => by exact (mA i).add (mB i)]
    exact Finset.sum_congr rfl fun i _ => (lintegral_add_left (mA i) _).symm
  rw [e1]
  calc ENNReal.ofReal (n / 8 * (mu l ^ 2 / RR l * gf l))
      = ENNReal.ofReal (n / 2 * (mu l / 2) * gf l / RR l) * ENNReal.ofReal (mu l / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ _ in Set.Ioo (mu l / 2) (mu l), ENNReal.ofReal (n / 2 * (mu l / 2) * gf l / RR l) := by
        rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
    _ ≤ ∫⁻ u in Set.Ioo (mu l / 2) (mu l),
        ∑ i ∈ II n, (KA i l (l i.castSucc - u) + KB i l (l i.succ + u)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := by linarith [hu.1]
        have h1 := ptwise hn l h u hu0 hu.2
        have h2 : n / 2 * (mu l / 2) * gf l / RR l ≤ n / 2 * u * gf l / RR l := by
          have := hu.1.le; gcongr
        refine (ENNReal.ofReal_le_ofReal (h2.trans h1)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          add_nonneg (ka_nonneg i _ _ h) (ka_nonneg i _ _ h)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.ofReal_add (ka_nonneg i _ _ h) (ka_nonneg i _ _ h)]
        unfold KA KB
        rw [sub_sub_cancel, add_sub_cancel_left, if_pos ⟨hu0, hu.2⟩, if_pos ⟨hu0, hu.2⟩]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem upper {n : ℕ} (hn : 5 ≤ n) :
    ∫⁻ l : Fin (n + 2) → ℝ, ENNReal.ofReal (n / 8 * (mu l ^ 2 / RR l * gf l)) ≤
      2 * ∫⁻ l : Fin (n + 2) → ℝ, ENNReal.ofReal (tw l) := by
  have mt : ∀ i : Fin (n + 1), Measurable fun l : Fin (n + 2) → ℝ =>
      (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
    intro i
    have h1 : Measurable fun l : Fin (n + 2) → ℝ => ENNReal.ofReal (tw l) := by
      unfold tw
      exact (cont_el.measurable.mul ((cont_el.measurable.mul cont_gf.measurable).div
        cont_RR.measurable)).ennreal_ofReal
    exact h1.indicator (Sm_meas i)
  have mA : ∀ i : Fin (n + 1), Measurable fun l : Fin (n + 2) → ℝ => ∫⁻ y, KA i l y :=
    fun i => (meas_KA i).lintegral_prod_right'
  have mB : ∀ i : Fin (n + 1), Measurable fun l : Fin (n + 2) → ℝ => ∫⁻ y, KB i l y :=
    fun i => (meas_KB i).lintegral_prod_right'
  calc _ ≤ ∫⁻ l : Fin (n + 2) → ℝ, ∑ i ∈ II n, ((∫⁻ y, KA i l y) + ∫⁻ y, KB i l y) :=
        lintegral_mono fun l => lower_slice hn l
    _ = ∑ i ∈ II n, ((∫⁻ l, ∫⁻ y, KA i l y) + ∫⁻ l, ∫⁻ y, KB i l y) := by
        rw [lintegral_finsetSum _ fun i _ => by exact (mA i).add (mB i)]
        exact Finset.sum_congr rfl fun i _ => lintegral_add_left (mA i) _
    _ ≤ ∑ i ∈ II n, 2 * ∫⁻ l : Fin (n + 2) → ℝ, (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [two_mul]; exact add_le_add (boundA i hi) (boundB i hi)
    _ = 2 * ∫⁻ l : Fin (n + 2) → ℝ, ∑ i ∈ II n, (Sm i).indicator (fun _ => ENNReal.ofReal (tw l)) l := by
        rw [← Finset.mul_sum, lintegral_finsetSum _ fun i _ => mt i]
    _ ≤ _ := by
        gcongr with l
        exact Sm_sum _ l _

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

/-- Weyl integration formula for the weighted ensemble -/
lemma law_gas (N : ℕ) : ∃ c : ℝ≥0∞, ∀ G : (Fin N → ℝ) → ℝ≥0∞, Measurable G →
    ∫⁻ a : MatrixEntries N, ENNReal.ofReal (gaussianWeight a) * G (eigenvalue a) =
      c * ∫⁻ l : Fin N → ℝ, ENNReal.ofReal (gf l) * G l := by
  obtain ⟨c, hc⟩ := law N
  refine ⟨c, fun G hG => ?_⟩
  have h1 : ∀ a : MatrixEntries N, gaussianWeight a = ga (eigenvalue a) := by
    intro a; unfold gaussianWeight ga; rw [trace_sq]
  simp_rw [h1]
  rw [hc (fun l => ENNReal.ofReal (ga l) * G l) (cont_ga.measurable.ennreal_ofReal.mul hG)]
  congr 1
  rw [← lintegral_indicator (Ch_measurable N)]
  refine lintegral_congr fun l => ?_
  by_cases hl : StrictAnti l
  · rw [Set.indicator_of_mem (show l ∈ {l : Fin N → ℝ | StrictAnti l} from hl), gf, vd_eq l hl,
      ENNReal.ofReal_mul (by positivity)]
    ring
  · rw [Set.indicator_of_notMem (show l ∉ {l : Fin N → ℝ | StrictAnti l} from hl)]
    have : gf l = 0 := by by_contra h; exact hl (strictAnti_of_gf l h)
    simp [this]

lemma abs_RR_le {n : ℕ} (l : Fin (n + 2) → ℝ) : |RR l| ≤ bb l :=
  sub_le_bb l _ _ (Fin.last_pos).ne

lemma abs_gap_le {n : ℕ} (l : Fin (n + 2) → ℝ) (i : Fin (n + 1)) : |gap l i| ≤ bb l :=
  sub_le_bb l _ _ Fin.castSucc_lt_succ.ne

lemma abs_mu_le {n : ℕ} (l : Fin (n + 2) → ℝ) : |mu l| ≤ bb l := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (gap l)
  have : mu l = gap l i := hi
  rw [this]; exact abs_gap_le l i

lemma int_mul_gf {n : ℕ} (F : (Fin (n + 2) → ℝ) → ℝ) (hF : Measurable F) (h : ∀ l, |F l| ≤ bb l) :
    Integrable fun l => F l * gf l := by
  have := int_poly (N := n + 2) (by omega) (1 + Fintype.card (Of (n + 2))) 1 (fun l => F l * vd l)
    (hF.mul cont_vd.measurable) fun l => by
      rw [abs_mul, abs_of_nonneg (vd_nonneg l), one_mul, pow_add, pow_one]
      exact mul_le_mul (h l) (vd_le l) (vd_nonneg l) (by linarith [one_le_bb l])
  refine this.congr (Eventually.of_forall fun l => ?_)
  simp only [gf]; ring

lemma mu_le_RR {n : ℕ} (l : Fin (n + 2) → ℝ) (h : StrictAnti l) : mu l ≤ RR l := by
  refine (mu_le l 0).trans ?_
  rw [← sum_gap]
  exact Finset.single_le_sum (fun i _ => (gap_pos l h i).le) (Finset.mem_univ 0)

lemma gas_pos (n : ℕ) : 0 < ∫ l : Fin (n + 2) → ℝ, gf l := by
  rw [integral_pos_iff_support_of_nonneg gf_nonneg (int_gf (by omega))]
  refine (cont_gf.isOpen_support).measure_pos volume ⟨fun i => -(i : ℝ), ?_⟩
  refine (gf_pos _ fun i j hij => ?_).ne'
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  linarith

/-- lower bound for the mean smallest gap of the gas -/
lemma gas_lower (n : ℕ) (r : ℝ) (hr : 0 < r) :
    r * (1 - r ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 3) * ∫ l : Fin (n + 2) → ℝ, gf l ≤
      ∫ l : Fin (n + 2) → ℝ, mu l * gf l := by
  have hs : 0 < r ^ 2 := by positivity
  have h1 := loop (m := n + 1) (r ^ 2) hs
  have i1 := int_Ww (N := n + 2) (by omega) (r ^ 2) hs
  have i2 := int_gf (N := n + 2) (by omega)
  have h2 : ∫ l : Fin (n + 2) → ℝ, (r * gf l - r ^ 3 * (Ww (r ^ 2) l * gf l)) ≤
      ∫ l : Fin (n + 2) → ℝ, mu l * gf l := by
    refine integral_mono ((i2.const_mul _).sub (i1.const_mul _))
      (int_mul_gf _ cont_mu.measurable abs_mu_le) fun l => ?_
    by_cases hgf : gf l = 0
    · simp [hgf]
    have hl := strictAnti_of_gf l hgf
    have hf := gf_nonneg l
    have hW := Ww_nonneg (r ^ 2) hs l
    have hm := mu_pos l hl
    have key : r - r ^ 3 * Ww (r ^ 2) l ≤ mu l := by
      rcases le_or_gt r (mu l) with h | h
      · have : 0 ≤ r ^ 3 * Ww (r ^ 2) l := by positivity
        linarith
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (gap l)
        have hi' : mu l = gap l i := hi
        have hg0 := gap_pos l hl i
        rw [hi'] at h
        have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
        set T : Fin (n + 2) → Fin (n + 2) → ℝ := fun a c =>
          if a = c then 0 else 2 * r ^ 2 / ((l a - l c) ^ 2 + r ^ 2) ^ 2
        have hT : ∀ a c, 0 ≤ T a c := fun a c => by simp only [T]; split_ifs <;> positivity
        have hb : ∀ t : ℝ, t ^ 2 = gap l i ^ 2 → 1 / (2 * r ^ 2) ≤ 2 * r ^ 2 / (t ^ 2 + r ^ 2) ^ 2 := by
          intro t ht
          rw [ht, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 : gap l i ^ 2 ≤ r ^ 2 := by gcongr
          have h4 : (gap l i ^ 2 + r ^ 2) ^ 2 ≤ (r ^ 2 + r ^ 2) ^ 2 := by gcongr
          nlinarith
        have t1 : 1 / (2 * r ^ 2) ≤ T i.castSucc i.succ := by
          simp only [T, if_neg hne]; exact hb _ rfl
        have t2 : 1 / (2 * r ^ 2) ≤ T i.succ i.castSucc := by
          simp only [T, if_neg hne.symm]; exact hb _ (by unfold gap; ring)
        have t3 : T i.castSucc i.succ + T i.succ i.castSucc ≤ Ww (r ^ 2) l := by
          have a1 : T i.castSucc i.succ ≤ ∑ c, T i.castSucc c :=
            Finset.single_le_sum (fun c _ => hT _ c) (Finset.mem_univ _)
          have a2 : T i.succ i.castSucc ≤ ∑ c, T i.succ c :=
            Finset.single_le_sum (fun c _ => hT _ c) (Finset.mem_univ _)
          have a3 : ∑ a ∈ {i.castSucc, i.succ}, ∑ c, T a c ≤ ∑ a, ∑ c, T a c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun a _ _ => Finset.sum_nonneg fun c _ => hT a c
          rw [Finset.sum_pair hne] at a3
          exact (add_le_add a1 a2).trans a3
        have t4 : 1 / r ^ 2 ≤ Ww (r ^ 2) l := by
          have : 1 / r ^ 2 = 1 / (2 * r ^ 2) + 1 / (2 * r ^ 2) := by field_simp; norm_num
          linarith
        have t5 : r ^ 3 * (1 / r ^ 2) ≤ r ^ 3 * Ww (r ^ 2) l := by gcongr
        have t6 : r ^ 3 * (1 / r ^ 2) = r := by field_simp
        linarith
    calc r * gf l - r ^ 3 * (Ww (r ^ 2) l * gf l) = (r - r ^ 3 * Ww (r ^ 2) l) * gf l := by ring
      _ ≤ _ := by gcongr
  rw [integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r ^ 3 by positivity)
  calc _ = r * (∫ l : Fin (n + 2) → ℝ, gf l) -
        r ^ 3 * (((n + 2 : ℕ) : ℝ) ^ 3 * ∫ l : Fin (n + 2) → ℝ, gf l) := by ring
    _ ≤ _ := by linarith

/-- upper bound for the mean smallest gap of the gas -/
lemma gas_upper {n : ℕ} (hn : 5 ≤ n) (t : ℝ) (ht : 0 < t) :
    ∫ l : Fin (n + 2) → ℝ, mu l * gf l ≤
      (t * (128 / (n * (n + 1) ^ 2)) + 1 / (2 * t)) * ∫ l : Fin (n + 2) → ℝ, RR l * gf l := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hU := upper hn
  have iR := int_mul_gf (n := n) RR cont_RR.measurable abs_RR_le
  have iM := int_mul_gf (n := n) mu cont_mu.measurable abs_mu_le
  have iQ : Integrable fun l : Fin (n + 2) → ℝ => mu l ^ 2 / RR l * gf l := by
    refine iM.mono' (((cont_mu.measurable.pow_const 2).div cont_RR.measurable).mul
      cont_gf.measurable).aestronglyMeasurable (Eventually.of_forall fun l => ?_)
    by_cases hgf : gf l = 0
    · simp [hgf]
    have hl := strictAnti_of_gf l hgf
    have h1 := mu_pos l hl
    have h2 := RR_pos l hl
    have h3 := mu_le_RR l hl
    have h4 := gf_nonneg l
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [div_le_iff₀ h2, pow_two]; gcongr
  have nQ : ∀ l : Fin (n + 2) → ℝ, 0 ≤ mu l ^ 2 / RR l * gf l := by
    intro l
    by_cases hgf : gf l = 0
    · simp [hgf]
    have := RR_pos l (strictAnti_of_gf l hgf)
    have := gf_nonneg l
    positivity
  have nR : ∀ l : Fin (n + 2) → ℝ, 0 ≤ RR l * gf l := by
    intro l
    by_cases hgf : gf l = 0
    · simp [hgf]
    exact mul_nonneg (RR_pos l (strictAnti_of_gf l hgf)).le (gf_nonneg l)
  have etw : ∀ l : Fin (n + 2) → ℝ, tw l = 16 / (n + 1) ^ 2 * (RR l * gf l) := by
    intro l
    by_cases hgf : gf l = 0
    · simp [tw, hgf]
    have := RR_pos l (strictAnti_of_gf l hgf)
    unfold tw el; field_simp; norm_num
  simp_rw [etw] at hU
  rw [← ofReal_integral_eq_lintegral_ofReal (iQ.const_mul _)
      (Eventually.of_forall fun l => mul_nonneg (by positivity) (nQ l)),
    ← ofReal_integral_eq_lintegral_ofReal (iR.const_mul _)
      (Eventually.of_forall fun l => mul_nonneg (by positivity) (nR l)),
    integral_const_mul, integral_const_mul] at hU
  have hR0 : 0 ≤ ∫ l : Fin (n + 2) → ℝ, RR l * gf l := integral_nonneg nR
  have hU2 : n / 8 * (∫ l : Fin (n + 2) → ℝ, mu l ^ 2 / RR l * gf l) ≤
      2 * (16 / (n + 1) ^ 2 * ∫ l : Fin (n + 2) → ℝ, RR l * gf l) := by
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [this, ← ENNReal.ofReal_mul (by norm_num)] at hU
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hU
  have hA : ∫ l : Fin (n + 2) → ℝ, mu l * gf l ≤
      ∫ l : Fin (n + 2) → ℝ, (t / 2 * (mu l ^ 2 / RR l * gf l) + 1 / (2 * t) * (RR l * gf l)) := by
    refine integral_mono iM ((iQ.const_mul _).add (iR.const_mul _)) fun l => ?_
    by_cases hgf : gf l = 0
    · simp [hgf]
    have h2 := RR_pos l (strictAnti_of_gf l hgf)
    have h4 := gf_nonneg l
    have key : mu l ≤ t / 2 * (mu l ^ 2 / RR l) + 1 / (2 * t) * RR l := by
      have e : t / 2 * (mu l ^ 2 / RR l) + 1 / (2 * t) * RR l - mu l =
          (t * mu l - RR l) ^ 2 / (2 * t * RR l) := by field_simp; ring
      have : 0 ≤ (t * mu l - RR l) ^ 2 / (2 * t * RR l) := by positivity
      linarith
    calc mu l * gf l ≤ (t / 2 * (mu l ^ 2 / RR l) + 1 / (2 * t) * RR l) * gf l := by gcongr
      _ = _ := by ring
  rw [integral_add (iQ.const_mul _) (iR.const_mul _), integral_const_mul, integral_const_mul] at hA
  have hQ : ∫ l : Fin (n + 2) → ℝ, mu l ^ 2 / RR l * gf l ≤
      256 / (n * (n + 1) ^ 2) * ∫ l : Fin (n + 2) → ℝ, RR l * gf l := by
    have h5 := mul_le_mul_of_nonneg_left hU2 (show (0 : ℝ) ≤ 8 / n by positivity)
    have e1 : 8 / (n : ℝ) * (n / 8 * (∫ l : Fin (n + 2) → ℝ, mu l ^ 2 / RR l * gf l)) =
        ∫ l : Fin (n + 2) → ℝ, mu l ^ 2 / RR l * gf l := by field_simp
    rw [e1] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp; ring
  have h6 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ t / 2 by positivity)
  calc _ ≤ _ := hA
    _ ≤ t / 2 * (256 / (n * (n + 1) ^ 2) * ∫ l : Fin (n + 2) → ℝ, RR l * gf l) +
        1 / (2 * t) * ∫ l : Fin (n + 2) → ℝ, RR l * gf l := by gcongr
    _ = _ := by ring

end OMA.P424831
end

section
open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace OMA.P424831
open OMA.S_mo_424831

lemma norm_le_trace {N : ℕ} (a : MatrixEntries N) :
    ∑ p, a p ^ 2 ≤ ((symmetricMatrix a) ^ 2).trace := by
  have hs : ∀ i j, symmetricMatrix a j i = symmetricMatrix a i j := fun i j => by
    simp [symmetricMatrix, min_comm, max_comm]
  have h1 : ((symmetricMatrix a) ^ 2).trace =
      ∑ q : Fin N × Fin N, symmetricMatrix a q.1 q.2 ^ 2 := by
    rw [pow_two, Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hs i j, pow_two]
  have h2 : ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, a p ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.1 ≤ q.2), symmetricMatrix a q.1 q.2 ^ 2 := by
    rw [Finset.sum_subtype (Finset.univ.filter fun q : Fin N × Fin N => q.1 ≤ q.2)
      (p := fun q => q.1 ≤ q.2) (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [← toE_symm a]
    rfl
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma int_gw {N : ℕ} (hN : 0 < N) : Integrable (gaussianWeight : MatrixEntries N → ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Integrable fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ =>
      Real.exp (-(N : ℝ) * ∑ p, x p ^ 2) := by
    have := Integrable.fintype_prod
      (μ := fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} => (volume : Measure ℝ))
      (f := fun _ (x : ℝ) => Real.exp (-(N : ℝ) * x ^ 2)) (fun _ => integrable_exp_neg_mul_sq hN')
    refine this.congr (Eventually.of_forall fun l => ?_)
    simp only
    rw [← Real.exp_sum, Finset.mul_sum]
  have h2 : Integrable fun a : MatrixEntries N => Real.exp (-(N : ℝ) * ∑ p, a p ^ 2) :=
    ((PiLp.volume_preserving_ofLp _).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding).2 h1
  refine h2.mono' cont_gw.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (gw_pos a).le]
  unfold gaussianWeight
  rw [Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (norm_le_trace a) hN'.le
  linarith

lemma transfer {n : ℕ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hlaw : ∀ G : (Fin (n + 2) → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) * G (eigenvalue a) =
      c * ∫⁻ l : Fin (n + 2) → ℝ, ENNReal.ofReal (gf l) * G l)
    (G : (Fin (n + 2) → ℝ) → ℝ) (hG : Measurable G) (hb : ∀ l, |G l| ≤ bb l)
    (h0 : ∀ l, Antitone l → 0 ≤ G l) :
    Integrable (fun a : MatrixEntries (n + 2) => gaussianWeight a * G (eigenvalue a)) ∧
    ∫ a : MatrixEntries (n + 2), gaussianWeight a * G (eigenvalue a) =
      c.toReal * ∫ l : Fin (n + 2) → ℝ, G l * gf l := by
  have hn : ∀ l : Fin (n + 2) → ℝ, 0 ≤ G l * gf l := by
    intro l
    by_cases hgf : gf l = 0
    · simp [hgf]
    exact mul_nonneg (h0 l (strictAnti_of_gf l hgf).antitone) (gf_nonneg l)
  have hna : ∀ a : MatrixEntries (n + 2), 0 ≤ gaussianWeight a * G (eigenvalue a) := fun a =>
    mul_nonneg (gw_pos a).le (h0 _ (eigenvalue_antitone a))
  have hm : AEStronglyMeasurable (fun a : MatrixEntries (n + 2) =>
      gaussianWeight a * G (eigenvalue a)) :=
    (cont_gw.measurable.aemeasurable.mul
      (hG.comp_aemeasurable eigenvalue_aemeasurable)).aestronglyMeasurable
  have e : ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a * G (eigenvalue a)) =
      c * ENNReal.ofReal (∫ l : Fin (n + 2) → ℝ, G l * gf l) := by
    rw [ofReal_integral_eq_lintegral_ofReal (int_mul_gf G hG hb) (Eventually.of_forall hn)]
    have h1 : ∀ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a * G (eigenvalue a)) =
        ENNReal.ofReal (gaussianWeight a) * ENNReal.ofReal (G (eigenvalue a)) := fun a =>
      ENNReal.ofReal_mul (gw_pos a).le
    have h2 : ∀ l : Fin (n + 2) → ℝ, ENNReal.ofReal (G l * gf l) =
        ENNReal.ofReal (gf l) * ENNReal.ofReal (G l) := fun l => by
      rw [mul_comm, ENNReal.ofReal_mul (gf_nonneg l)]
    simp_rw [h1, h2]
    exact hlaw (fun l => ENNReal.ofReal (G l)) hG.ennreal_ofReal
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall hna), e]
    exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hna) hm, e, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem final : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop,
        let weight := fun a : MatrixEntries (n + 2) => gaussianWeight a
        let weightedMinimum := fun a => weight a * minimumGap a
        let weightedAverage := fun a => weight a * averageGap a
        let average := ∫ a, weightedAverage a
        let normalizedMinimum := (∫ a, weightedMinimum a) / average
        Integrable weight ∧ 0 < (∫ a, weight a) ∧
          Integrable weightedMinimum ∧ Integrable weightedAverage ∧ 0 < average ∧
          c / Real.sqrt (n + 2 : ℝ) ≤ normalizedMinimum ∧
          normalizedMinimum ≤ C / Real.sqrt (n + 2 : ℝ) := by
  refine ⟨1 / 200, 257, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 5] with n hn
  intro weight weightedMinimum weightedAverage average normalizedMinimum
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have iw : Integrable weight := int_gw (by omega)
  have pw : 0 < ∫ a, weight a := integral_exp_pos iw
  obtain ⟨c, hlaw⟩ := law_gas (n + 2)
  set Zr := ∫ l : Fin (n + 2) → ℝ, gf l
  set Mr := ∫ l : Fin (n + 2) → ℝ, mu l * gf l
  set Rr := ∫ l : Fin (n + 2) → ℝ, RR l * gf l
  have hZr : 0 < Zr := gas_pos n
  have eZ : ENNReal.ofReal (∫ a, weight a) = c * ENNReal.ofReal Zr := by
    rw [ofReal_integral_eq_lintegral_ofReal iw (Eventually.of_forall fun a => (gw_pos a).le),
      ofReal_integral_eq_lintegral_ofReal (int_gf (by omega)) (Eventually.of_forall gf_nonneg)]
    simpa using hlaw (fun _ => 1) measurable_const
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at eZ
    exact absurd (ENNReal.ofReal_eq_zero.1 eZ) (not_le.2 pw)
  have hct : c ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.top_mul (ENNReal.ofReal_pos.2 hZr).ne'] at eZ
    exact ENNReal.ofReal_ne_top eZ
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hgap0 : ∀ l : Fin (n + 2) → ℝ, Antitone l → ∀ i, 0 ≤ gap l i := fun l hl i =>
    sub_nonneg.2 (hl Fin.castSucc_lt_succ.le)
  have hR0 : ∀ l : Fin (n + 2) → ℝ, Antitone l → 0 ≤ RR l := fun l hl =>
    sub_nonneg.2 (hl (Fin.zero_le _))
  obtain ⟨iM, eM⟩ := transfer c hct hlaw mu cont_mu.measurable abs_mu_le
    (fun l hl => (Finset.le_inf'_iff _ _).2 fun i _ => hgap0 l hl i)
  obtain ⟨iR, eR⟩ := transfer c hct hlaw RR cont_RR.measurable abs_RR_le hR0
  have eavg : weightedAverage = fun a => (gaussianWeight a * RR (eigenvalue a)) * (1 / (n + 1 : ℝ)) := by
    ext a
    have : averageGap a = RR (eigenvalue a) / (n + 1 : ℝ) := by rw [← sum_gap]; rfl
    simp only [weightedAverage, weight, this]; ring
  have eav : average = c.toReal * Rr * (1 / (n + 1 : ℝ)) := by
    simp only [average, eavg]
    rw [integral_mul_const, eR]
  -- the range
  have hRZ : Rr ≤ 32 * Zr := by
    have h1 := range_bd n
    have h2 := hlaw (fun l => ENNReal.ofReal (RR l)) cont_RR.measurable.ennreal_ofReal
    have h3 : ∫⁻ l : Fin (n + 2) → ℝ, ENNReal.ofReal (gf l) * ENNReal.ofReal (RR l) =
        ENNReal.ofReal Rr := by
      rw [ofReal_integral_eq_lintegral_ofReal (int_mul_gf RR cont_RR.measurable abs_RR_le)
        (Eventually.of_forall fun l => ?_)]
      · refine lintegral_congr fun l => ?_
        rw [← ENNReal.ofReal_mul (gf_nonneg l), mul_comm]
      · by_cases hgf : gf l = 0
        · simp [hgf]
        exact mul_nonneg (RR_pos l (strictAnti_of_gf l hgf)).le (gf_nonneg l)
    rw [h3] at h2
    have h4 : ∫⁻ a : MatrixEntries (n + 2), ENNReal.ofReal (gaussianWeight a) * ENNReal.ofReal (rg a)
        = c * ENNReal.ofReal Rr := h2
    rw [h4, ← ofReal_integral_eq_lintegral_ofReal iw (Eventually.of_forall fun a => (gw_pos a).le),
      eZ, mul_left_comm, ENNReal.mul_le_mul_iff_right hc0 hct, ← ENNReal.ofReal_mul (by norm_num)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  set S := Real.sqrt (n + 2 : ℝ) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSS : S ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
  have hlow : 3 / (8 * ((n + 2) * S)) * Zr ≤ Mr := by
    have h1 := gas_lower n (1 / (2 * ((n + 2) * S))) (by positivity)
    have h2 : 1 - (1 / (2 * ((n + 2 : ℝ) * S))) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 3 = 3 / 4 := by
      push_cast
      rw [div_pow, mul_pow, mul_pow, hSS]
      field_simp; norm_num
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    change _ = _ * _ * Zr
    field_simp; norm_num
  have hMr : 0 < Mr := lt_of_lt_of_le (by positivity) hlow
  have hup := gas_upper hn ((n + 1) * S) (by positivity)
  have hRr : 0 < Rr := by
    by_contra h
    have : Mr ≤ 0 := hup.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h))
    linarith
  have havg : 0 < average := by rw [eav]; positivity
  have enorm : normalizedMinimum = (n + 1) * Mr / Rr := by
    simp only [normalizedMinimum]
    rw [eav]
    have : ∫ a, weightedMinimum a = c.toReal * Mr := eM
    rw [this]; field_simp
  refine ⟨iw, pw, iM, ?_, havg, ?_, ?_⟩
  · rw [eavg]; exact iR.mul_const _
  · rw [enorm, div_le_div_iff₀ hS0 hRr]
    have h1 : 3 / (8 * ((n + 2) * S)) * (Rr / 32) ≤ Mr := by
      refine le_trans ?_ hlow
      gcongr; linarith
    have h2 : 3 * Rr ≤ 256 * (n + 2) * (Mr * S) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 256 * ((n + 2 : ℝ) * S) by positivity)
      have h4 : 3 / (8 * ((n + 2 : ℝ) * S)) * (Rr / 32) * (256 * ((n + 2) * S)) = 3 * Rr := by
        field_simp; norm_num
      rw [h4] at h3; linarith
    have h5 : 0 < Mr * S := by positivity
    nlinarith
  · rw [enorm, div_le_div_iff₀ hRr hS0]
    have h1 : (n + 1) * Mr * S ≤ (n + 1) * (((n + 1) * S * (128 / (n * (n + 1) ^ 2)) +
        1 / (2 * ((n + 1) * S))) * Rr) * S := by gcongr
    have h2 : (n + 1) * (((n + 1) * S * (128 / (n * (n + 1) ^ 2)) +
        1 / (2 * ((n + 1) * S))) * Rr) * S = (128 * S ^ 2 / n + 1 / 2) * Rr := by
      field_simp
    rw [h2, hSS] at h1
    refine h1.trans ?_
    gcongr
    have : 128 * ((n : ℝ) + 2) / n ≤ 256 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

end OMA.P424831
end

theorem OMA.solution : type_of% @OMA.S_mo_424831.main := OMA.P424831.final
