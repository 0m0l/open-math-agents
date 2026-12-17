import OMAStatements.S_mo_371128
import Mathlib

/-!
The first four identities are componentwise inner product algebra after unfolding.
For the last part, omega(-J g) y = G g y = alpha y. If omega X y = alpha y for all y then
<X.1 - g.2, y.2> - <X.2 + g.1, y.1> = 0 for all y; taking y = (-(X.2 + g.1), X.1 - g.2)
gives a sum of two squared norms equal to 0, so X.1 = g.2 and X.2 = -g.1, i.e. X = -J g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _ G ω J
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_,
    fun α g hα => ⟨fun y => ?_, fun X hX => ?_⟩⟩
  · ext <;> simp [J]
  · simp only [ω, G, J, inner_neg_left]
    ring
  · simp only [ω, G, J, Prod.fst_neg, Prod.snd_neg, neg_neg, inner_neg_left]
    ring
  · simp only [G, J, inner_neg_neg]
    ring
  · rw [hα]
    simp only [ω, G, J, Prod.fst_neg, Prod.snd_neg, neg_neg, inner_neg_left]
    ring
  · have h : ∀ y : V × V, inner ℝ (X.1 - g.2) y.2 - inner ℝ (X.2 + g.1) y.1 = 0 := by
      intro y
      have h0 := hX y
      rw [hα] at h0
      simp only [ω, G] at h0
      rw [inner_sub_left, inner_add_left]
      linarith
    have h2 := h (-(X.2 + g.1), X.1 - g.2)
    simp only [inner_neg_right] at h2
    have a1 := real_inner_self_nonneg (x := X.1 - g.2)
    have a2 := real_inner_self_nonneg (x := X.2 + g.1)
    have h3 : inner ℝ (X.1 - g.2) (X.1 - g.2) = 0 := by linarith
    have h4 : inner ℝ (X.2 + g.1) (X.2 + g.1) = 0 := by linarith
    refine Prod.ext ?_ ?_
    · simp only [J, Prod.fst_neg, neg_neg]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
    · simp only [J, Prod.snd_neg]
      exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 h4)
