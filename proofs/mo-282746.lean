import OMAStatements.S_mo_282746
import Mathlib

namespace OMA_H_S
open OMA.S_mo_282746
variable {n : ℕ}

lemma sq_sign (i : Fin n) (S : Finset (Fin n)) : formSign i S * formSign i S = 1 := by
  unfold formSign
  rw [← mul_pow]; simp

lemma sign_insert (i j : Fin n) (S : Finset (Fin n)) (h : j ∉ S) :
    formSign i (insert j S) = if j < i then -formSign i S else formSign i S := by
  unfold formSign
  rw [Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · rfl

lemma sign_erase (i j : Fin n) (S : Finset (Fin n)) (h : j ∈ S) :
    formSign i (S.erase j) = if j < i then -formSign i S else formSign i S := by
  have := sign_insert i j (S.erase j) (by simp)
  rw [Finset.insert_erase h] at this
  split_ifs at this ⊢ <;> linarith

def A (i : Fin n) (ω : Form n) : Form n := fun S => wedge i ω S - iota i ω S

lemma cl_eq (v : Fin n → ℝ) (ω : Form n) (S : Finset (Fin n)) :
    clifford v ω S = ∑ i, v i * A i ω S := by
  simp [clifford, wedgeV, iotaV, A, mul_sub, Finset.sum_sub_distrib]

lemma A_sq (i : Fin n) (ω : Form n) (S : Finset (Fin n)) : A i (A i ω) S = -ω S := by
  by_cases h : i ∈ S
  · have e : formSign i (S.erase i) = formSign i S := by
      rw [sign_erase i i S h]; simp
    simp [A, wedge, iota, h, e, Finset.insert_erase h]
    rw [← mul_assoc, sq_sign, one_mul]
  · have e : formSign i (insert i S) = formSign i S := by
      rw [sign_insert i i S h]; simp
    simp [A, wedge, iota, h, e, Finset.erase_insert h]
    rw [← mul_assoc, sq_sign, one_mul]

lemma A_anti (i j : Fin n) (hij : i ≠ j) (ω : Form n) (S : Finset (Fin n)) :
    A i (A j ω) S = -A j (A i ω) S := by
  have hji := hij.symm
  rcases lt_or_gt_of_ne hij with hlt | hlt <;>
  have hlt' := not_lt_of_gt hlt <;>
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
  simp [A, wedge, iota, hi, hj, hij, hji, hlt, hlt', sign_insert, sign_erase,
    Finset.erase_right_comm (a := i) (b := j), Finset.insert_comm i j,
    Finset.erase_insert_of_ne] <;> ring

lemma sq (v : Fin n → ℝ) (ω : Form n) (S : Finset (Fin n)) :
    clifford v (clifford v ω) S = -(∑ i, v i ^ 2) * ω S := by
  have lin : ∀ i, A i (clifford v ω) S = ∑ j, v j * A i (A j ω) S := by
    intro i
    have : clifford v ω = fun T => ∑ j, v j * A j ω T := funext (cl_eq v ω)
    rw [this]
    unfold A wedge iota
    split_ifs with h
    all_goals simp only [sub_zero, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    all_goals refine Finset.sum_congr rfl (fun j _ => ?_)
    all_goals ring
  have h1 : clifford v (clifford v ω) S = ∑ i, ∑ j, v i * v j * A i (A j ω) S := by
    rw [cl_eq]
    simp only [lin, Finset.mul_sum, mul_assoc]
  have h2 : clifford v (clifford v ω) S = ∑ i, ∑ j, v i * v j * A j (A i ω) S := by
    rw [h1, Finset.sum_comm]
    simp only [mul_comm]
  have h3 : ∑ i, ∑ j, (v i * v j * A i (A j ω) S + v i * v j * A j (A i ω) S)
      = ∑ i, -(2 * v i ^2 * ω S) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · rw [A_sq]; ring
    · intro j _ hj
      rw [A_anti i j hj.symm]; ring
    · simp
  simp only [Finset.sum_add_distrib] at h3
  rw [← h1, ← h2, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h3
  linarith

lemma A_skew (i : Fin n) (a b : Form n) :
    formInner (A i a) b = -formInner a (A i b) := by
  unfold formInner
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun S _ => if i ∈ S then S.erase i else insert i S) ?_ ?_ (by simp) ?_
  · intro S _
    by_cases h : i ∈ S
    · have e : formSign i (S.erase i) = formSign i S := by
        rw [sign_erase i i S h]; simp
      simp [A, wedge, iota, h, e, Finset.insert_erase h]; ring
    · have e : formSign i (insert i S) = formSign i S := by
        rw [sign_insert i i S h]; simp
      simp [A, wedge, iota, h, e, Finset.erase_insert h]; ring
  · intro S _ _
    by_cases h : i ∈ S
    · simp only [h, if_true]; intro c
      have := Finset.notMem_erase i S
      rw [c] at this; exact this h
    · simp only [h, if_false]; intro c
      exact h (c ▸ Finset.mem_insert_self i S)
  · intro S _
    by_cases h : i ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]

lemma skew (v : Fin n → ℝ) (a b : Form n) :
    formInner (clifford v a) b = -formInner a (clifford v b) := by
  have l : formInner (clifford v a) b = ∑ i, v i * formInner (A i a) b := by
    unfold formInner
    simp only [cl_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have r : formInner a (clifford v b) = ∑ i, v i * formInner a (A i b) := by
    unfold formInner
    simp only [cl_eq, Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  rw [l, r, ← Finset.sum_neg_distrib]
  simp only [A_skew, mul_neg]

lemma iso (v : Fin n → ℝ) (ω : Form n) :
    formInner (clifford v ω) (clifford v ω) = (∑ i, v i ^ 2) * formInner ω ω := by
  rw [skew]
  unfold formInner
  simp only [sq, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.sum_neg_distrib]; ring

lemma comm (f : (Fin n → ℝ) → ℝ) (ω : (Fin n → ℝ) → Form n) (x : Fin n → ℝ)
    (S : Finset (Fin n)) (hf : DifferentiableAt ℝ f x)
    (hω : ∀ T : Finset (Fin n), DifferentiableAt ℝ (fun y => ω y T) x) :
    hodgeDirac (mulForm f ω) x S - f x * hodgeDirac ω x S = clifford (grad f x) (ω x) S := by
  have key : ∀ T (w : Fin n → ℝ), fderiv ℝ (fun y => mulForm f ω y T) x w
      = f x * fderiv ℝ (fun y => ω y T) x w + ω x T * fderiv ℝ f x w := by
    intro T w
    unfold mulForm
    rw [fderiv_fun_mul hf (hω T)]
    simp
  rw [cl_eq]
  unfold hodgeDirac OMA.S_mo_282746.extDeriv codiff
  simp only [key, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold A wedge iota grad
  split_ifs <;> ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_282746.main := by
  intro n
  refine ⟨OMA_H_S.comm, OMA_H_S.skew, OMA_H_S.sq, OMA_H_S.iso, ?_⟩
  intro f ω x M hf hω hM
  have : (fun S => OMA.S_mo_282746.hodgeDirac (OMA.S_mo_282746.mulForm f ω) x S
      - f x * OMA.S_mo_282746.hodgeDirac ω x S)
      = OMA.S_mo_282746.clifford (OMA.S_mo_282746.grad f x) (ω x) :=
    funext (fun S => OMA_H_S.comm f ω x S hf hω)
  rw [this, OMA_H_S.iso]
  exact mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg (fun S _ => mul_self_nonneg _))
