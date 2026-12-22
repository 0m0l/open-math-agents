import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1
import Mathlib

/-!
# Unsmoothing Selberg's off-diagonal prime correlation
For Xⱼ = 2^(2^j), let sⱼ = 1 + 1/log Xⱼ. At these real parameters > 1 the
mixed prime Dirichlet series is absolutely convergent. A uniform bound on these
sparse values suffices if the diagonal square mass on (x,x²] is bounded.

H1 follows from the primitive diagonal normality conjecture in the sibling step:
the main term changes by exactly log 2 on (x,x²]. H3 is an abstract Tauberian
lemma with an independent kernel-checked companion proof. Thus the open
analytic estimate is H2 once the sibling diagonal estimate is available.
-/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1
open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators

/-- A consequence of diagonal normality on each multiplicative shell. -/
def H1 : Prop := ∀ F : SelbergSeries, Primitive F → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
  (∑ n ∈ Finset.Ioc x (x^2), if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) ≤ K

/-- Uniform boundedness at one sequence of interior points tending to one. -/
def H2 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    ∃ M : ℝ, ∀ j : ℕ,
      let X : ℕ := 2^(2^j)
      ‖∑' n : ℕ, (Real.exp (-(Real.log n / Real.log X)) : ℂ) *
        (if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0)‖ ≤ M

/-- A general quantitative passage from absolutely weighted interior sums to sharp partial sums. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℂ) (K M : ℝ), b 0 = 0 →
    (∀ x : ℕ, 2 ≤ x → (∑ n ∈ Finset.Ioc x (x^2), ‖b n‖) ≤ K) →
    (∀ j : ℕ, let X : ℕ := 2^(2^j)
      ‖∑' n : ℕ, (Real.exp (-(Real.log n / Real.log X)) : ℂ) * b n‖ ≤ M) →
    ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Finset.range (N+1), b n‖ ≤ M + ‖b 2‖ + 5*K

lemma corr_as_sum (F G : SelbergSeries) (x : ℕ) :
    primeCorrelation F G x = ∑ n ∈ Finset.range (x+1),
      if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0 := by
  classical
  simp [primeCorrelation, Finset.sum_filter]

lemma mixed_mass (F G : SelbergSeries) (I : Finset ℕ) :
    (∑ n ∈ I, ‖if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0‖) ≤
      (∑ n ∈ I, if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) +
      (∑ n ∈ I, if n.Prime then ‖G.coefficient n‖^2 / (n:ℝ) else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs
  · rw [norm_div, norm_mul, norm_star, Complex.norm_natCast, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (‖F.coefficient n‖-‖G.coefficient n‖),
      mul_nonneg (norm_nonneg (F.coefficient n)) (norm_nonneg (G.coefficient n))]
  · simp

theorem main : H1 → H2 → H3 → OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 := by
  intro localMass abelBound unsmooth F G hF hG hFG
  obtain ⟨KF, boundF⟩ := localMass F hF
  obtain ⟨KG, boundG⟩ := localMass G hG
  obtain ⟨M, boundM⟩ := abelBound F G hF hG hFG
  let b (n : ℕ) : ℂ := if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0
  have h0 : b 0 = 0 := by simp [b]
  have mass (x : ℕ) (hx : 2 ≤ x) : ∑ n ∈ Finset.Ioc x (x^2), ‖b n‖ ≤ KF+KG :=
    (mixed_mass F G _).trans (add_le_add (boundF x hx) (boundG x hx))
  have h := unsmooth b (KF+KG) M h0 mass boundM
  exact ⟨_, by simpa only [corr_as_sum, b] using h⟩

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1
