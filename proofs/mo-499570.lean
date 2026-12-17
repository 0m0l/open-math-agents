import OMAStatements.S_mo_499570
import Mathlib
-- Credit: @pankajarm

open unitInterval

lemma OMA.mo499570_inner (n : ℕ) (v1 v2 : EuclideanSpace ℝ (Fin n))
    (h1 : ‖v1‖ = 1) (h2 : ‖v2‖ = 1) (h12 : inner ℝ v1 v2 = 0) (a b c d : ℝ) :
    inner ℝ (a • v1 + b • v2) (c • v1 + d • v2) = a * c + b * d := by
  have h21 : inner ℝ v2 v1 = 0 := by rw [real_inner_comm]; exact h12
  have s1 : inner ℝ v1 v1 = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have s2 : inner ℝ v2 v2 = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    s1, s2, h12, h21]
  ring

lemma OMA.mo499570_norm (n : ℕ) (v1 v2 : EuclideanSpace ℝ (Fin n))
    (h1 : ‖v1‖ = 1) (h2 : ‖v2‖ = 1) (h12 : inner ℝ v1 v2 = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • v1 + b • v2‖ = 1 := by
  have h := OMA.mo499570_inner n v1 v2 h1 h2 h12 a b a b
  rw [real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ‖a • v1 + b • v2‖ := norm_nonneg _
  nlinarith

noncomputable def OMA.mo499570_rot (n : ℕ) (t : ℝ) (p : OMA.S_mo_499570.Stiefel2 n) :
    OMA.S_mo_499570.Stiefel2 n :=
  ⟨(Real.cos t • p.1.1 + Real.sin t • p.1.2, (-Real.sin t) • p.1.1 + Real.cos t • p.1.2), by
    obtain ⟨⟨v1, v2⟩, h1, h2, h12⟩ := p
    refine ⟨OMA.mo499570_norm n v1 v2 h1 h2 h12 _ _ (Real.cos_sq_add_sin_sq t),
      OMA.mo499570_norm n v1 v2 h1 h2 h12 _ _ (by rw [neg_sq, add_comm]; exact Real.cos_sq_add_sin_sq t), ?_⟩
    rw [OMA.mo499570_inner n v1 v2 h1 h2 h12]
    ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_499570.main := by
  intro n
  refine ⟨{
    toFun := fun q => OMA.mo499570_rot n (Real.pi * (q.1 : ℝ)) q.2
    continuous_toFun := by
      unfold OMA.mo499570_rot
      apply Continuous.subtype_mk
      apply Continuous.prodMk <;> fun_prop
    map_zero_left := by
      intro x
      apply Subtype.ext
      simp [OMA.mo499570_rot]
    map_one_left := by
      intro x
      apply Subtype.ext
      simp [OMA.mo499570_rot, OMA.S_mo_499570.antipodalMap] }⟩
