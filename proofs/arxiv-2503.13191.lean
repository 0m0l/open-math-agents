import OMAStatements.S_arxiv_2503_13191
import Mathlib

open OMA.S_arxiv_2503_13191

namespace OMA.P_arxiv_2503_13191

variable {E : Type} [Fintype E] [DecidableEq E] {d : ℕ}

/-- Unnormalized weight. -/
noncomputable def w (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (x : E → Bool) : ℝ :=
  Real.exp (∑ i, β i * s x i)

/-- The summand of the Stein operator for edge `m`. -/
noncomputable def T (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ)
    (x : E → Bool) (m : E) : ℝ :=
  sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
      (f (Function.update x m true) - f (Function.update x m false)) +
    f (Function.update x m false) - f x

theorem sigmoid_eq (L1 L0 : ℝ) :
    sigmoid (L1 - L0) = Real.exp L1 / (Real.exp L1 + Real.exp L0) := by
  unfold sigmoid
  rw [neg_sub, Real.exp_sub]
  have h1 := Real.exp_pos L1
  have h0 := Real.exp_pos L0
  field_simp

theorem pair_zero (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ)
    (m : E) (x : E → Bool) :
    w β s x * T β s f x m +
      w β s (Function.update x m (!x m)) * T β s f (Function.update x m (!x m)) m = 0 := by
  have e1 : ∀ b : Bool, Function.update (Function.update x m (!x m)) m b = Function.update x m b :=
    fun b => Function.update_idem _ _ _
  simp only [T, e1]
  have hsum : ∀ y : E → Bool, ∑ i, β i * (s (Function.update y m true) i -
      s (Function.update y m false) i) =
      (∑ i, β i * s (Function.update y m true) i) - ∑ i, β i * s (Function.update y m false) i := by
    intro y; rw [← Finset.sum_sub_distrib]; congr 1; funext i; ring
  rw [hsum, sigmoid_eq]
  set a := Real.exp (∑ i, β i * s (Function.update x m true) i)
  set b := Real.exp (∑ i, β i * s (Function.update x m false) i)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  cases hx : x m
  · -- x is the `false` configuration
    have hx0 : Function.update x m false = x := by
      rw [Function.update_eq_self_iff]; exact hx.symm
    have wx : w β s x = b := by simp only [w, b, hx0]
    have wfx : w β s (Function.update x m (!false)) = a := by simp [w, a]
    rw [wx, wfx, Bool.not_false]
    rw [hx0]
    field_simp
    ring
  · have hx1 : Function.update x m true = x := by
      rw [Function.update_eq_self_iff]; exact hx.symm
    have wx : w β s x = a := by simp only [w, a, hx1]
    have wfx : w β s (Function.update x m (!true)) = b := by simp [w, b]
    rw [wx, wfx, Bool.not_true]
    rw [hx1]
    field_simp
    ring

theorem edge_zero (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ) (m : E) :
    ∑ x : E → Bool, w β s x * T β s f x m = 0 := by
  let flip : (E → Bool) ≃ (E → Bool) :=
    { toFun := fun x => Function.update x m (!x m)
      invFun := fun x => Function.update x m (!x m)
      left_inv := fun x => by
        simp only [Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self]
      right_inv := fun x => by
        simp only [Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self] }
  have h1 : ∑ x : E → Bool, w β s x * T β s f x m =
      ∑ x : E → Bool, w β s (flip x) * T β s f (flip x) m :=
    (Equiv.sum_comp flip (fun x => w β s x * T β s f x m)).symm
  have h2 : ∑ x : E → Bool, (w β s x * T β s f x m + w β s (flip x) * T β s f (flip x) m) = 0 :=
    Finset.sum_eq_zero fun x _ => pair_zero β s f m x
  rw [Finset.sum_add_distrib, ← h1] at h2
  linarith

end OMA.P_arxiv_2503_13191

open OMA.P_arxiv_2503_13191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  have : ∀ x : E → Bool, ergmDensity β s x * steinOp β s f x =
      (∑ y : E → Bool, Real.exp (∑ i, β i * s y i))⁻¹ * ∑ m : E, w β s x * T β s f x m := by
    intro x
    unfold ergmDensity steinOp
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [w, T]
    ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_eq_zero fun m _ => edge_zero β s f m, mul_zero]
