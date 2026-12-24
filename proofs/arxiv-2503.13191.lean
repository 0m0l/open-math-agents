import OMAStatements.S_arxiv_2503_13191
import Mathlib

open OMA.S_arxiv_2503_13191

private lemma sigmoid_eq_exp_div (a b : ℝ) :
    sigmoid (a - b) = Real.exp a / (Real.exp a + Real.exp b) := by
  unfold sigmoid
  have ha : 0 < Real.exp a := Real.exp_pos a
  have hb : 0 < Real.exp b := Real.exp_pos b
  have h1 : Real.exp (-(a - b)) = Real.exp b / Real.exp a := by
    rw [show -(a - b) = b - a by ring, Real.exp_sub]
  rw [h1]
  field_simp

private lemma flip_involutive {E : Type} [DecidableEq E] (m : E) :
    Function.Involutive (fun x : E → Bool => Function.update x m (!x m)) := by
  intro x
  funext k
  by_cases h : k = m
  · subst h
    simp
  · simp [h]

private lemma update_flip {E : Type} [DecidableEq E] (m : E) (x : E → Bool) (b : Bool) :
    Function.update (Function.update x m (!x m)) m b = Function.update x m b := by
  simp

private lemma term_add_flip {E : Type} [DecidableEq E] {d : ℕ}
    (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ)
    (m : E) (x : E → Bool) :
    let g := fun y : E → Bool =>
      Real.exp (∑ i, β i * s y i) *
        (sigmoid (∑ i, β i * (s (Function.update y m true) i - s (Function.update y m false) i)) *
            (f (Function.update y m true) - f (Function.update y m false)) +
          f (Function.update y m false) - f y)
    g x + g (Function.update x m (!x m)) = 0 := by
  intro g
  dsimp only [g]
  rw [update_flip, update_flip]
  set x1 := Function.update x m true with hx1_def
  set x0 := Function.update x m false with hx0_def
  set a := ∑ i, β i * s x1 i with ha_def
  set b := ∑ i, β i * s x0 i with hb_def
  have hdiff : ∑ i, β i * (s x1 i - s x0 i) = a - b := by
    simp only [ha_def, hb_def, mul_sub, Finset.sum_sub_distrib]
  have hsig : sigmoid (a - b) = Real.exp a / (Real.exp a + Real.exp b) :=
    sigmoid_eq_exp_div a b
  have hpos : Real.exp a + Real.exp b ≠ 0 := ne_of_gt (add_pos (Real.exp_pos a) (Real.exp_pos b))
  rw [hdiff, hsig]
  cases hx : x m
  · have h1 : Function.update x m (!false) = x1 := by
      simp [hx1_def]
    have h0 : x = x0 := by
      funext k
      by_cases hk : k = m
      · subst hk; simp [hx0_def, hx]
      · simp [hx0_def, hk]
    rw [h1, h0, ← ha_def, ← hb_def]
    field_simp
    ring
  · have h0 : Function.update x m (!true) = x0 := by
      simp [hx0_def]
    have h1 : x = x1 := by
      funext k
      by_cases hk : k = m
      · subst hk; simp [hx1_def, hx]
      · simp [hx1_def, hk]
    rw [h0, h1, ← ha_def, ← hb_def]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  unfold ergmDensity steinOp
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_zero_iff]
  left
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  set g : (E → Bool) → ℝ := fun y =>
    Real.exp (∑ i, β i * s y i) *
      (sigmoid (∑ i, β i * (s (Function.update y m true) i - s (Function.update y m false) i)) *
          (f (Function.update y m true) - f (Function.update y m false)) +
        f (Function.update y m false) - f y)
  have hsum : ∑ x : E → Bool, g x = ∑ x : E → Bool, g (Function.update x m (!x m)) := by
    exact (Equiv.sum_comp (flip_involutive m).toPerm g).symm
  have hzero : ∑ x : E → Bool, (g x + g (Function.update x m (!x m))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact term_add_flip β s f m x
  rw [Finset.sum_add_distrib, ← hsum] at hzero
  linarith
