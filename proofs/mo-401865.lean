import OMAStatements.S_mo_401865

-- Problem: mo-401865
-- Credit: @apullin

open OMA.S_mo_401865 Matrix

namespace QuaternionAction

variable {n : ℕ}

lemma block_orth (n : ℕ) : Jblock n ∈ orthogonalGroup (Fin 4 × Fin n) ℝ := by
  have h : J0 * J0ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J0, mul_apply, Fin.sum_univ_succ, one_apply]
  rw [mem_orthogonalGroup_iff, Jblock, blockDiagonal_transpose, ← blockDiagonal_mul]
  simp only [h]
  exact blockDiagonal_one

lemma block_apply (v : Fin 4 × Fin n → ℝ) (i : Fin 4) (r : Fin n) :
    (Jblock n *ᵥ v) (i, r) = ∑ k, J0 i k * v (k, r) := by
  simp [Jblock, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

lemma quat_coords (u : Fin 4 × Fin n → ℝ) (r : Fin n) : toQuatVec n u r =
    (⟨u (0,r), u (1,r), u (2,r), -u (3,r)⟩ : Quaternion ℝ) := rfl

lemma block_quat (v : Fin 4 × Fin n → ℝ) (r : Fin n) :
    toQuatVec n (Jblock n *ᵥ v) r = toQuatVec n v r * ⟨0, 0, 1, 0⟩ := by
  rw [quat_coords, quat_coords]
  apply Quaternion.ext
  · erw [Quaternion.re_mul]; simp [block_apply, J0, Fin.sum_univ_succ]
  · erw [Quaternion.imI_mul]; simp [block_apply, J0, Fin.sum_univ_succ]
  · erw [Quaternion.imJ_mul]; simp [block_apply, J0, Fin.sum_univ_succ]
  · erw [Quaternion.imK_mul]; simp [block_apply, J0, Fin.sum_univ_succ]

lemma block_complex (v : Fin 4 × Fin n → ℝ) :
    toComplexVec n (Jblock n *ᵥ v) = J (Fin n) ℂ *ᵥ star (toComplexVec n v) := by
  rw [J, fromBlocks_mulVec]
  funext i; cases i <;> apply Complex.ext <;> simp [toComplexVec, block_apply, J0, Fin.sum_univ_succ, neg_mulVec]

lemma twist_mul (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) :
    (conjJ n A).1 * J (Fin n) ℂ = J (Fin n) ℂ * A.1.map star := by
  change J (Fin n) ℂ * A.1.map star * (-J (Fin n) ℂ) * J (Fin n) ℂ = _
  rw [Matrix.mul_assoc, Matrix.neg_mul, J_squared, neg_neg, Matrix.mul_one]

lemma fixed_iff (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) :
    conjJ n A = A ↔ A.1 * J (Fin n) ℂ = J (Fin n) ℂ * A.1.map star := by
  rw [← twist_mul]
  constructor
  · intro h
    rw [h]
  · intro h
    apply Subtype.ext
    have e := congrArg (fun M => M * J (Fin n) ℂ) h.symm
    simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj] using e

lemma fixed_sp (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) :
    conjJ n A = A ↔ A.1 ∈ symplecticGroup (Fin n) ℂ := by
  have h := transpose_mem_unitaryGroup_iff.mpr A.2
  have h₁ : A.1ᵀ * A.1.map star = 1 := by
    exact mem_unitaryGroup_iff.mp h
  have h₂ : A.1.map star * A.1ᵀ = 1 := by
    exact mem_unitaryGroup_iff'.mp h
  rw [fixed_iff, SymplecticGroup.mem_iff]
  constructor
  · intro e
    rw [e, Matrix.mul_assoc, h₂, Matrix.mul_one]
  · intro e
    have t := congrArg (fun M => M * A.1.map star) e
    simpa only [Matrix.mul_assoc, h₁, Matrix.mul_one] using t

lemma twist_act (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) (v : Fin 4 × Fin n → ℝ) :
    act n (conjJ n A) (Jblock n *ᵥ v) = Jblock n *ᵥ act n A v := by
  have hs (x : Fin n ⊕ Fin n → ℂ) : star (A.1 *ᵥ x) = A.1.map star *ᵥ star x := by
    funext i
    simp [mulVec, dotProduct]
  apply (toComplexVec n).injective
  simp only [act, Equiv.apply_symm_apply, block_complex, hs, mulVec_mulVec, twist_mul]

lemma conjugate_action (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) (v : Fin 4 × Fin n → ℝ) :
    act n (conjJ n A) v = Jblock n *ᵥ act n A ((Jblock n)ᵀ *ᵥ v) := by
  have h := twist_act A ((Jblock n)ᵀ *ᵥ v)
  rwa [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp (block_orth n), one_mulVec] at h

lemma outer_twist (hn : 0 < n) :
    ¬ ∃ g : unitaryGroup (Fin n ⊕ Fin n) ℂ, ∀ A, conjJ n A = g * A * g⁻¹ := by
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Complex.I • 1
  have hm : M ∈ unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp [M, star_smul, smul_smul]
  let z : unitaryGroup (Fin n ⊕ Fin n) ℂ := ⟨M, hm⟩
  rintro ⟨g, hg⟩
  have comm : g * z = z * g := by
    apply Subtype.ext
    change g.1 * M = M * g.1
    simp [M]
  have hz : conjJ n z = z := by rw [hg, comm, mul_inv_cancel_right]
  have eq := (fixed_iff z).mp hz
  have ms : M.map star = (-Complex.I) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    ext i j
    by_cases e : i = j <;> simp [M, one_apply, e]
  change M * J (Fin n) ℂ = J (Fin n) ℂ * M.map star at eq
  rw [ms] at eq
  simp only [M, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at eq
  let i : Fin n := ⟨0, hn⟩
  have v := congrArg (fun B => (B (Sum.inr i) (Sum.inl i)).im) eq
  norm_num [J] at v

-- The two complex coefficients of q in the basis 1, j act on v and vj.
lemma right_formula (v : Fin 4 × Fin n → ℝ) (q : Quaternion ℝ) :
    toComplexVec n ((toQuatVec n).symm (fun r => toQuatVec n v r * q)) =
      (⟨q.re, q.imI⟩ : ℂ) • toComplexVec n v +
      (⟨q.imJ, -q.imK⟩ : ℂ) • toComplexVec n (Jblock n *ᵥ v) := by
  funext i
  cases i with
  | inl r =>
    apply Complex.ext
    · change (toQuatVec n v r * q).re = _
      rw [quat_coords]
      erw [Quaternion.re_mul]
      simp [toComplexVec, block_apply, J0, Fin.sum_univ_succ]
      ring
    · change (toQuatVec n v r * q).imI = _
      rw [quat_coords]
      erw [Quaternion.imI_mul]
      simp [toComplexVec, block_apply, J0, Fin.sum_univ_succ]
      ring
  | inr r =>
    apply Complex.ext
    · change (toQuatVec n v r * q).imJ = _
      rw [quat_coords]
      erw [Quaternion.imJ_mul]
      simp [toComplexVec, block_apply, J0, Fin.sum_univ_succ]
      ring
    · change -(toQuatVec n v r * q).imK = _
      rw [quat_coords]
      erw [Quaternion.imK_mul]
      simp [toComplexVec, block_apply, J0, Fin.sum_univ_succ]
      ring

lemma complex_act (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) (v : Fin 4 × Fin n → ℝ) :
    toComplexVec n (act n A v) = A.1 *ᵥ toComplexVec n v :=
  Equiv.apply_symm_apply _ _

lemma fixed_right (A : unitaryGroup (Fin n ⊕ Fin n) ℂ) :
    conjJ n A = A ↔
      ∀ (w : Fin n → Quaternion ℝ) (q : Quaternion ℝ),
        toQuatVec n (act n A ((toQuatVec n).symm (fun r => w r * q))) =
          fun r => toQuatVec n (act n A ((toQuatVec n).symm w)) r * q := by
  constructor
  · intro h w q
    obtain ⟨v, rfl⟩ := (toQuatVec n).surjective w
    have e := twist_act A v
    rw [h] at e
    apply (toQuatVec n).symm.injective
    apply (toComplexVec n).injective
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, complex_act, right_formula,
      right_formula, mulVec_add, mulVec_smul, mulVec_smul, ← e, complex_act, complex_act]
  · intro h
    have commute (v : Fin 4 × Fin n → ℝ) : act n A (Jblock n *ᵥ v) = Jblock n *ᵥ act n A v := by
      have e := h (toQuatVec n v) ⟨0, 0, 1, 0⟩
      have ej (u : Fin 4 × Fin n → ℝ) :
          (fun r => toQuatVec n u r * ⟨0, 0, 1, 0⟩) = toQuatVec n (Jblock n *ᵥ u) :=
        (funext (block_quat u)).symm
      rw [ej, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ej] at e
      exact (toQuatVec n).injective e
    apply Subtype.ext
    apply ext_iff_mulVec.mpr
    intro x
    obtain ⟨v, rfl⟩ := (toComplexVec n).surjective x
    rw [← complex_act, ← complex_act, conjugate_action, ← commute, mulVec_mulVec,
      (mem_orthogonalGroup_iff _ _).mp (block_orth n), one_mulVec]

end QuaternionAction

open QuaternionAction

theorem OMA.solution : type_of% @OMA.S_mo_401865.main := by
  intro n hn
  refine ⟨block_orth n, block_quat, conjugate_action, ?_, ?_, outer_twist hn, fixed_sp,
    fixed_right⟩
  · intro A
    exact (conjJ n).symm_apply_apply A
  · intro h
    apply outer_twist hn
    exact ⟨1, fun A => by rw [h]; simp⟩

