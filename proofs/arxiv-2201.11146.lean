import OMAStatements.S_arxiv_2201_11146
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2201_11146 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146.main := by
  intro c ω t δ mass x₀ ν q hmass hm0 hc hcq hcq2 hω1 hω2 hF hω0 hd
  have h2 : ∀ ξ, (∫ x, interaction (c t) ω x ξ * q x ^ 2) =
      ω ξ * ξ * (-2 * ∫ x, c t x * q x) + ω ξ * ξ ^ 2 * mass := by
    intro ξ
    have hs : (fun x => c t (x + ξ) * q x ^ 2) = fun x =>
        (fun y => c t y * q y ^ 2 - 2 * ξ * (c t y * q y) + ξ ^ 2 * c t y) (x + ξ) := by
      funext x; simp only [q]; ring
    have hint : Integrable (fun x => c t (x + ξ) * q x ^ 2) := by
      rw [hs]
      exact ((hcq2.sub (hcq.const_mul (2 * ξ))).add (hc.const_mul (ξ ^ 2))).comp_add_right ξ
    have i1 : Integrable (fun y => c t y * q y ^ 2 - 2 * ξ * (c t y * q y)) :=
      hcq2.sub (hcq.const_mul _)
    have ht : (∫ x, c t (x + ξ) * q x ^ 2) =
        (∫ y, c t y * q y ^ 2) - 2 * ξ * (∫ y, c t y * q y) + ξ ^ 2 * mass := by
      rw [hs, integral_add_right_eq_self
        (fun y => c t y * q y ^ 2 - 2 * ξ * (c t y * q y) + ξ ^ 2 * c t y) ξ,
        integral_add i1 (hc.const_mul _),
        integral_sub hcq2 (hcq.const_mul _), integral_const_mul, integral_const_mul, hmass]
    have e2 : (fun x => interaction (c t) ω x ξ * q x ^ 2) =
        fun x => ω ξ * (c t (x + ξ) * q x ^ 2 - c t x * q x ^ 2) := by
      funext x; simp only [interaction]; ring
    rw [e2, integral_const_mul, integral_sub hint hcq2, ht]; ring
  have key : (∫ x, (∫ ξ, interaction (c t) ω x ξ ∂ν) * q x ^ 2) =
      mass * ∫ ξ, ω ξ * ξ ^ 2 ∂ν := by
    have h1 : (∫ x, (∫ ξ, interaction (c t) ω x ξ ∂ν) * q x ^ 2) =
        ∫ x, ∫ ξ, interaction (c t) ω x ξ * q x ^ 2 ∂ν := by
      congr 1; funext x; rw [← integral_mul_const]
    rw [h1, integral_integral_swap (f := fun x ξ => interaction (c t) ω x ξ * q x ^ 2) hF]
    simp only [h2]
    rw [integral_add (hω1.mul_const _) (hω2.mul_const _), integral_mul_const,
      integral_mul_const, hω0]
    ring
  rw [key, mul_div_cancel_left₀ _ hm0] at hd
  exact hd
