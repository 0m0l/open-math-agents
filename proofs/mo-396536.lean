import OMAStatements.S_mo_396536
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory in
theorem lp_id_pos (p : NNReal) (hp : 1 < p) :
    0 < lpNorm (fun x : ℝ => x) (p : ENNReal) (gaussianReal 0 1) := by
  have hm : MemLp (fun x : ℝ => x) (p : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal p
  rcases (lpNorm_nonneg (f := fun x : ℝ => x) (p := (p : ENNReal)) (μ := gaussianReal 0 1)).lt_or_eq with h | h
  · exact h
  exfalso
  have hp0 : (p : ENNReal) ≠ 0 := by
    have : (0:NNReal) < p := lt_trans zero_lt_one hp
    exact_mod_cast this.ne'
  rw [eq_comm, lpNorm_eq_zero hm hp0] at h
  have h1 : (gaussianReal 0 1) {x : ℝ | ¬ (x = (0 : ℝ → ℝ) x)} = 0 := ae_iff.mp h
  have h2 : {x : ℝ | ¬ (x = (0 : ℝ → ℝ) x)} = {0}ᶜ := by ext x; simp
  rw [h2] at h1
  have h3 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton 0
  have := measure_union_le (μ := gaussianReal 0 1) ({0} : Set ℝ) {0}ᶜ
  rw [Set.union_compl_self, measure_univ, h1, h3] at this
  simp at this

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp ⟨C, hC⟩
  have hA := lp_id_pos p hp
  set A := lpNorm (fun x : ℝ => x) (p : ENNReal) (gaussianReal 0 1)
  have hp1 : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have key : ∀ t : ℝ, 0 < t → t * A ≤ C * t ^ (p:ℝ) := by
    intro t ht
    have h := hC (fun _ => t) contDiff_const (memLp_const t) (by simpa using memLp_const (0:ℝ))
      (by
        have : (fun x : ℝ => x * (fun _ => t) x - deriv (fun _ => t) x) = t • (fun x : ℝ => x) := by
          ext x; simp [mul_comm]
        rw [this]; exact (memLp_id_gaussianReal p).const_smul t)
    have e1 : (fun x : ℝ => x * (fun _ => t) x - deriv (fun _ => t) x) = t • (fun x : ℝ => x) := by
      ext x; simp [mul_comm]
    rw [e1, lpNorm_const_smul] at h
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow hp0, abs_of_pos ht] at h
    simpa [Real.nnnorm_of_nonneg ht.le] using h
  rcases le_or_gt C 0 with hc | hc
  · have := key 1 one_pos
    simp at this; linarith
  · set t := (A / (2 * C)) ^ (1 / ((p:ℝ) - 1)) with ht
    have hpos : 0 < A / (2*C) := by positivity
    have htp : 0 < t := Real.rpow_pos_of_pos hpos _
    have h1 : t ^ ((p:ℝ) - 1) = A / (2 * C) := by
      rw [ht, ← Real.rpow_mul hpos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    have h2 : t ^ (p:ℝ) = t * (A / (2*C)) := by
      rw [← h1, ← Real.rpow_one_add' htp.le (by linarith)]; congr 1; ring
    have := key t htp
    rw [h2] at this
    have : C * (t * (A / (2 * C))) = t * A / 2 := by field_simp
    nlinarith
