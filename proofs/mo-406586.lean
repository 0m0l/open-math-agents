import OMAStatements.S_mo_406586
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_406586

theorem OMA.solution : type_of% @OMA.S_mo_406586.main := by
  constructor
  · intro p a U LU lam₀ v Lv h hU hL
    rw [funext h] at hL
    exact (hL.unique ((hU.pow p).const_mul a)).trans (by ring)
  intro a q v₁ v₂ d₁ d₂ f₁ f₂ e₁ e₂
  have hw (x : ℝ) : HasDerivAt (weightedWronskian a v₁ v₂) 0 x := by
    have h₁ := (f₁ x).hasDerivAt
    have h₂ := (f₂ x).hasDerivAt
    rw [neg_eq_iff_eq_neg.mp (e₁ x)] at h₁
    rw [neg_eq_iff_eq_neg.mp (e₂ x)] at h₂
    convert (((d₁ x).hasDerivAt.mul h₂).sub (h₁.mul (d₂ x).hasDerivAt)) using 1
    <;> first | rfl | ring
  have hc : ∀ x y, weightedWronskian a v₁ v₂ x = weightedWronskian a v₁ v₂ y :=
    is_const_of_deriv_eq_zero (fun x => (hw x).differentiableAt) (fun x => (hw x).deriv)
  refine ⟨hc, ?_⟩
  intro ht ha hv
  have hz (x : ℝ) : weightedWronskian a v₁ v₂ x = 0 := by
    apply tendsto_nhds_unique _ ht
    exact (tendsto_const_nhds (x := weightedWronskian a v₁ v₂ x)).congr (hc x)
  have hr (x : ℝ) : HasDerivAt (fun t => v₂ t / v₁ t) 0 x := by
    have hn : deriv v₂ x * v₁ x - v₂ x * deriv v₁ x = 0 := by
      apply mul_left_cancel₀ (ha x)
      rw [mul_zero, ← hz x]
      unfold weightedWronskian
      ring
    have hd := (d₂ x).hasDerivAt.div (d₁ x).hasDerivAt (hv x)
    rw [hn, zero_div] at hd
    exact hd
  refine ⟨v₂ 0 / v₁ 0, fun x => (div_eq_iff (hv x)).mp ?_⟩
  exact is_const_of_deriv_eq_zero (fun t => (hr t).differentiableAt)
    (fun t => (hr t).deriv) x 0
