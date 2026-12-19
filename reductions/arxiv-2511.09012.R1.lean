import OMAStatements.S_arxiv_2511_09012

/-!
# Conjunction split of `arxiv-2511.09012`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2511_09012_R1

open Asymptotics Filter
open scoped InnerProductSpace Topology
open OMA.S_arxiv_2511_09012

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (d : ℕ) (m : ℝ) (e : ℕ → EuclideanSpace ℝ (Fin d)),
      |m| < 1 →
      (∀ᶠ n in atTop, ‖e (n + 1)‖ < ‖e n‖) →
      (fun n => e (n + 1) - m • e n) =o[atTop] e →
      (∀ a b : ℝ, (1 - a - b + a * m + b * m ^ 2 = 0 ∧ a + 2 * b * m = 0) ↔
        (a = -2 * m / (1 - m) ^ 2 ∧ b = 1 / (1 - m) ^ 2)) ∧
      (fun n => blend (1 - m)⁻¹ (e n) (e (n + 1)) (e (n + 2))) =o[atTop] e ∧
      ((∀ n, e (n + 1) = m • e n) →
        ∀ n, blend (1 - m)⁻¹ (e n) (e (n + 1)) (e (n + 2)) = 0))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (d : ℕ) (θ : ℝ) (r s : EuclideanSpace ℝ (Fin d)), 0 < θ →
      ∀ w : ℝ, w ≠ fittedWeight θ r s → fitLoss θ r s (fittedWeight θ r s) < fitLoss θ r s w)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ θ m x : ℝ, 0 < θ → m ≠ 0 → |m| < 1 → x ≠ 0 →
      let r := m * x - x
      let w := fittedWeight θ r (m * r)
      let y := (1 - w) ^ 2 * x + (2 * w * (1 - w)) * (m * x) + w ^ 2 * (m ^ 2 * x)
      w ≠ (1 - m)⁻¹ ∧
        y = (m * θ ^ 2 / ((1 - m) ^ 4 * x ^ 2 + θ ^ 2)) ^ 2 * x ∧ y ≠ 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_09012.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2511_09012_R1
