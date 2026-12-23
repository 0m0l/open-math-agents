import OMAStatements.S_mo_122594
import Mathlib

open Matrix

namespace OMA.E12

noncomputable abbrev ee (n : ℕ) : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1

lemma vmv_mulVec {N : ℕ} (a b c : Fin N → ℝ) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma ee_dot_ee (n : ℕ) : ee n ⬝ᵥ ee n = 1 := by simp [ee]

lemma dot_ee (n : ℕ) (u : Fin (n+1) → ℝ) : u ⬝ᵥ ee n = u (Fin.last n) := by simp [ee]

lemma ee_dot (n : ℕ) (u : Fin (n+1) → ℝ) : ee n ⬝ᵥ u = u (Fin.last n) := by simp [ee]

noncomputable def gen (n : ℕ) (u : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  vecMulVec u (ee n) - vecMulVec (ee n) u

lemma gen_e (n : ℕ) (u : Fin (n+1) → ℝ) (hu0 : u (Fin.last n) = 0) : gen n u *ᵥ ee n = u := by
  rw [gen, sub_mulVec, vmv_mulVec, vmv_mulVec, ee_dot_ee, dot_ee, hu0]
  simp

lemma gen_u (n : ℕ) (u : Fin (n+1) → ℝ) (hu0 : u (Fin.last n) = 0) (hu1 : u ⬝ᵥ u = 1) :
    gen n u *ᵥ u = - ee n := by
  rw [gen, sub_mulVec, vmv_mulVec, vmv_mulVec, hu1, ee_dot, hu0]
  simp

lemma pow_e (n : ℕ) (u : Fin (n+1) → ℝ) (hu0 : u (Fin.last n) = 0) (hu1 : u ⬝ᵥ u = 1)
    (t : ℝ) (k : ℕ) :
    (t • gen n u) ^ (2*k) *ᵥ ee n = ((-1)^k * t^(2*k)) • ee n ∧
    (t • gen n u) ^ (2*k+1) *ᵥ ee n = ((-1)^k * t^(2*k+1)) • u := by
  induction k with
  | zero =>
    refine ⟨by simp only [mul_zero, pow_zero, one_mulVec, mul_one, one_smul], ?_⟩
    simp only [mul_zero, zero_add, pow_one, smul_mulVec, gen_e n u hu0]
    simp
  | succ k ih =>
    have h1 : (t • gen n u) ^ (2*(k+1)) *ᵥ ee n = ((-1)^(k+1) * t^(2*(k+1))) • ee n := by
      rw [show 2*(k+1) = (2*k+1)+1 by ring, pow_succ', ← mulVec_mulVec, ih.2, mulVec_smul,
        smul_mulVec, gen_u n u hu0 hu1, smul_smul, smul_neg, ← neg_smul]
      congr 1; ring
    refine ⟨h1, ?_⟩
    rw [pow_succ', ← mulVec_mulVec, h1, mulVec_smul, smul_mulVec, gen_e n u hu0, smul_smul]
    congr 1; ring

lemma exp_series (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    HasSum (fun m : ℕ => (((m.factorial : ℝ)⁻¹) • A ^ m) *ᵥ ee n)
      (NormedSpace.exp A *ᵥ ee n) := by
  have h : HasSum (fun m : ℕ => (((m.factorial : ℝ)⁻¹) • A ^ m)) (NormedSpace.exp A) := by
    open scoped Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact h.map (AddMonoidHom.mk' (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M *ᵥ ee n)
    (fun A B => add_mulVec A B _)) (Continuous.matrix_mulVec continuous_id continuous_const)

lemma exp_gen_e (n : ℕ) (u : Fin (n+1) → ℝ) (hu0 : u (Fin.last n) = 0) (hu1 : u ⬝ᵥ u = 1)
    (t : ℝ) : NormedSpace.exp (t • gen n u) *ᵥ ee n = Real.cos t • ee n + Real.sin t • u := by
  refine (exp_series n _).unique ?_
  refine HasSum.even_add_odd ?_ ?_
  · convert (Real.hasSum_cos t).smul_const (ee n) using 1
    funext k
    rw [smul_mulVec, (pow_e n u hu0 hu1 t k).1, smul_smul]
    congr 1; ring
  · convert (Real.hasSum_sin t).smul_const u using 1
    funext k
    rw [smul_mulVec, (pow_e n u hu0 hu1 t k).2, smul_smul]
    congr 1; ring

lemma exp_mem_SO {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (hX : Xᵀ = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ := by
  have orth : ∀ Y : Matrix (Fin N) (Fin N) ℝ, Yᵀ = -Y →
      NormedSpace.exp Y * (NormedSpace.exp Y)ᵀ = 1 := by
    intro Y hY
    rw [← Matrix.exp_transpose, hY, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨orth X hX, ?_⟩
  have h2 : X = (1/2 : ℝ) • X + (1/2 : ℝ) • X := by rw [← add_smul]; norm_num
  rw [h2, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.det_mul]
  have hY : ((1/2:ℝ) • X)ᵀ = -((1/2:ℝ) • X) := by rw [transpose_smul, hX, smul_neg]
  have := congrArg Matrix.det (orth _ hY)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact this

lemma H_le_SO (n : ℕ) : OMA.S_mo_122594.H n ≤ specialOrthogonalGroup (Fin (n+1)) ℝ := by
  unfold OMA.S_mo_122594.H
  rw [Submonoid.closure_le]
  rintro _ ⟨X, hX, rfl⟩
  exact exp_mem_SO X hX.1

lemma gen_mem (n : ℕ) (u : Fin (n+1) → ℝ) (t : ℝ) : t • gen n u ∈ OMA.S_mo_122594.hSet n := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [gen, vecMulVec_apply]
    ring
  · intro i j hi hj
    simp [gen, vecMulVec_apply, ee, hi, hj]


lemma dot_self_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma exists_h (n : ℕ) (w : Fin (n+2) → ℝ) (hw : w ⬝ᵥ w = 1) :
    ∃ h ∈ OMA.S_mo_122594.H (n+1), h *ᵥ ee (n+1) = w := by
  set c := w (Fin.last (n+1)) with hc
  set v := w - c • ee (n+1) with hv
  have hwv : w = v + c • ee (n+1) := by simp [v]
  have hvl : v (Fin.last (n+1)) = 0 := by simp [v, ee, c]
  have hvv : v ⬝ᵥ v = 1 - c^2 := by
    have hel : ee (n+1) (Fin.last (n+1)) = 1 := by simp [ee]
    rw [hwv] at hw
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, dot_ee, ee_dot,
      hvl, hel, smul_eq_mul] at hw
    linarith
  have hc2 : c^2 ≤ 1 := by have := dot_self_nonneg v; linarith
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
  set s := Real.sqrt (1 - c^2) with hs
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1.1 hc1.2
  have hsin : Real.sin (Real.arccos c) = s := Real.sin_arccos c
  have hss : s * s = v ⬝ᵥ v := by
    rw [hs, Real.mul_self_sqrt (by linarith), hvv]
  by_cases h0 : v = 0
  · let u : Fin (n+2) → ℝ := Pi.single 0 1
    have hu0 : u (Fin.last (n+1)) = 0 := by
      simp only [u]
      rw [Pi.single_apply, if_neg (Fin.last_pos.ne')]
    have hu1 : u ⬝ᵥ u = 1 := by simp [u]
    refine ⟨NormedSpace.exp (Real.arccos c • gen (n+1) u),
      Submonoid.subset_closure ⟨_, gen_mem _ u _, rfl⟩, ?_⟩
    rw [exp_gen_e _ u hu0 hu1, hcos, hsin]
    have : s = 0 := by
      rw [h0] at hss; simp at hss; exact hss
    rw [this, zero_smul, add_zero, hwv, h0, zero_add]
  · have hvpos : v ⬝ᵥ v ≠ 0 := fun h => h0 (dotProduct_self_eq_zero.mp h)
    have hs0 : s ≠ 0 := by
      intro h; apply hvpos; rw [← hss, h, zero_mul]
    let u : Fin (n+2) → ℝ := s⁻¹ • v
    have hu0 : u (Fin.last (n+1)) = 0 := by simp [u, hvl]
    have hu1 : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hss]
      field_simp
    refine ⟨NormedSpace.exp (Real.arccos c • gen (n+1) u),
      Submonoid.subset_closure ⟨_, gen_mem _ u _, rfl⟩, ?_⟩
    rw [exp_gen_e _ u hu0 hu1, hcos, hsin]
    simp only [u, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [hwv]; exact add_comm _ _

lemma exists_h' (n : ℕ) (k : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hk : k ∈ specialOrthogonalGroup (Fin (n+1)) ℝ) :
    ∃ h ∈ OMA.S_mo_122594.H n, h *ᵥ ee n = k *ᵥ ee n := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hk
  rcases n with _ | n
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hd : k 0 0 = 1 := by rw [← Matrix.det_fin_one k]; exact hk.2
    ext i
    fin_cases i
    simp [ee, hd]
  · apply exists_h
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hk.1, vecMul_one, ee_dot_ee]

end OMA.E12

open OMA.E12 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · intro hk
    obtain ⟨h, hH, he⟩ := exists_h' n k hk
    have hSO := H_le_SO n hH
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hSO
    have hhT : h * hᵀ = 1 := hSO.1
    have hTh : hᵀ * h = 1 := mul_eq_one_comm.mp hhT
    refine ⟨h, hH, hᵀ * k, ⟨?_, ?_⟩, ?_⟩
    · refine Submonoid.mul_mem _ ?_ hk
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, transpose_transpose,
        det_transpose]
      exact ⟨hTh, hSO.2⟩
    · rw [← mulVec_mulVec, ← he, mulVec_mulVec, hTh, one_mulVec]
    · rw [← mul_assoc, hhT, one_mul]
  · rintro ⟨h, hH, m, hm, rfl⟩
    exact Submonoid.mul_mem _ (H_le_SO n hH) hm.1
