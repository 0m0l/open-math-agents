import OMAStatements.S_arxiv_2407_04623
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2407_04623
open scoped Matrix ComplexOrder

lemma smul_pd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) (r : ℝ) (hr : 0 < r) :
    ((r:ℂ) • M).PosDef := by
  have : (0:ℂ) < (r:ℂ) := by exact_mod_cast hr
  exact hM.smul this

lemma adj_pd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) : A.adjugate.PosDef := by
  have hd : 0 < A.det := hA.det_pos
  have h : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.2 hd.ne'), one_smul]
  rw [h]
  exact hA.inv.smul hd

lemma pm_pd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) : (powerMatrix A).PosDef := by
  have : (0:ℂ) < ((Nat.factorial (n-1) : ℕ) : ℂ) := by exact_mod_cast Nat.factorial_pos _
  exact (adj_pd hA).smul this

lemma adj_smul_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    (c • M⁻¹).adjugate = (c^(n-1) * M.det⁻¹) • M := by
  have h1 : M⁻¹.adjugate = M.det⁻¹ • M := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
    have hu' : IsUnit M⁻¹.det := Matrix.isUnit_nonsing_inv_det M hu
    have e : M⁻¹.adjugate = M⁻¹.det • (M⁻¹)⁻¹ := by
      rw [Matrix.inv_def M⁻¹, smul_smul, Ring.mul_inverse_cancel _ hu', one_smul]
    rw [e, Matrix.nonsing_inv_nonsing_inv M hu, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [Matrix.adjugate_smul, h1, smul_smul, Fintype.card_fin]

lemma exists_A {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    isPowerPos H := by
  have hd : 0 < H.det := hH.det_pos
  obtain ⟨d, hd0, hde⟩ : ∃ d : ℝ, 0 < d ∧ (d:ℂ) = H.det := by
    rw [Complex.lt_def] at hd
    refine ⟨H.det.re, by simpa using hd.1, ?_⟩
    apply Complex.ext
    · simp
    · simpa using hd.2
  set f : ℝ := (Nat.factorial (n-1) : ℝ) with hf
  have hf0 : 0 < f := by rw [hf]; exact_mod_cast Nat.factorial_pos _
  have hm : n - 1 ≠ 0 := by omega
  -- A = c • H⁻¹ with c^(n-1) = d / f
  set c : ℝ := (d / f) ^ (((n-1 : ℕ) : ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hd0 hf0) _
  have hcp : c ^ (n-1) = d / f := Real.rpow_inv_natCast_pow (div_pos hd0 hf0).le hm
  refine ⟨(c:ℂ) • H⁻¹, smul_pd hH.inv c hc0, ?_⟩
  unfold powerMatrix
  have hdne : H.det ≠ 0 := by rw [← hde]; exact_mod_cast hd0.ne'
  rw [adj_smul_inv H hdne _ (by exact_mod_cast hc0.ne'), smul_smul]
  have : ((Nat.factorial (n-1) : ℕ) : ℂ) * ((c:ℂ)^(n-1) * H.det⁻¹) = 1 := by
    have e1 : ((Nat.factorial (n-1) : ℕ) : ℂ) = (f:ℂ) := by rw [hf]; norm_cast
    have e2 : (c:ℂ)^(n-1) = (d:ℂ) / (f:ℂ) := by exact_mod_cast congrArg (fun r : ℝ => (r:ℂ)) hcp
    have f1 : (f:ℂ) ≠ 0 := by exact_mod_cast hf0.ne'
    rw [e1, e2, hde]
    field_simp
  rw [this, one_smul]

lemma iff_pp {n : ℕ} (hn : 2 ≤ n) (H : Matrix (Fin n) (Fin n) ℂ) : H.PosDef ↔ isPowerPos H := by
  refine ⟨exists_A hn, ?_⟩
  rintro ⟨A, hA, rfl⟩
  exact pm_pd hA

lemma inj {n : ℕ} (hn : 2 ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : powerMatrix A = powerMatrix B) : A = B := by
  have hf : ((Nat.factorial (n-1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' : A.adjugate = B.adjugate := smul_right_injective _ hf h
  have ha : A.det ≠ 0 := hA.det_pos.ne'
  have hb : B.det ≠ 0 := hB.det_pos.ne'
  have hm : n - 1 ≠ 0 := by omega
  have hdet : A.det = B.det := by
    have := congrArg Matrix.det h'
    rw [Matrix.det_adjugate, Matrix.det_adjugate, Fintype.card_fin] at this
    have pa := hA.det_pos
    have pb := hB.det_pos
    rw [Complex.lt_def] at pa pb
    have ea : A.det = (A.det.re : ℂ) := Complex.ext (by simp) (by simpa using pa.2.symm)
    have eb : B.det = (B.det.re : ℂ) := Complex.ext (by simp) (by simpa using pb.2.symm)
    rw [ea, eb] at this ⊢
    have : A.det.re ^ (n-1) = B.det.re ^ (n-1) := by exact_mod_cast this
    have := (pow_left_inj₀ (by simpa using pa.1.le) (by simpa using pb.1.le) hm).1 this
    rw [this]
  have key : A.det • B = B.det • A := by
    have h1 : A * A.adjugate * B = A.det • B := by rw [Matrix.mul_adjugate]; simp
    have h2 : A * (B.adjugate * B) = B.det • A := by rw [Matrix.adjugate_mul]; simp
    rw [← h1, ← h2, h', Matrix.mul_assoc]
  rw [← hdet] at key
  exact (smul_right_injective _ ha key).symm

end OMA_H_S

open OMA.S_arxiv_2407_04623 in
open scoped Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04623.main := by
  intro n hn
  refine ⟨OMA_H_S.iff_pp hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨A, hA, e⟩ := OMA_H_S.exists_A hn hH
    refine ⟨A, ⟨hA, e⟩, ?_⟩
    rintro B ⟨hB, eB⟩
    exact OMA_H_S.inj hn hB hA (eB.trans e.symm)
  · intro A hA x y t
    rw [Matrix.vecMulVec_eq Unit, ← Matrix.smul_mul, ← Matrix.replicateCol_smul,
      Matrix.det_add_replicateCol_mul_replicateRow hA]
    have h : A.adjugate = A.det • A⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]
    rw [h, Matrix.smul_mulVec, dotProduct_smul, Matrix.det_unique (n := Unit)]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mulVec_smul]
    have e : (Matrix.replicateRow Unit (star y) * A⁻¹ * Matrix.replicateCol Unit (t • x)) default default
        = t * (star y ⬝ᵥ A⁻¹.mulVec x) := by
      rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol_apply,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [e, smul_eq_mul]
    ring
  · intro A g hg
    unfold powerMatrix
    have hg' : IsUnit gᴴ.det := by rw [Matrix.det_conjTranspose]; exact hg.star
    have k : ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → M.adjugate = M.det • M⁻¹ := by
      intro M hM
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hM, one_smul]
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, k g hg, k _ hg',
      Matrix.det_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · intro H₁ H₂ h1 h2
    rw [← OMA_H_S.iff_pp hn] at h1 h2 ⊢
    exact h1.add h2
  · intro t H ht h
    rw [← OMA_H_S.iff_pp hn] at h ⊢
    exact OMA_H_S.smul_pd h t ht
  · rintro H ⟨h1, h2⟩
    rw [← OMA_H_S.iff_pp hn] at h1 h2
    have h3 := h1.add h2
    rw [add_neg_cancel] at h3
    have i : Fin n := ⟨0, by omega⟩
    have := h3.diag_pos (i := i)
    simp at this
