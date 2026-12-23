import Mathlib

namespace OMA.S_mo_359147

open Filter Topology

/-- Is there a classification of higher-degree generalisations of confocal conic sections?
https://mathoverflow.net/questions/359147

An existence answer with arbitrarily high degrees: one equation with positive and
negative parameter ranges, whose two sets of level curves give orthogonal local
leaves everywhere in the plane. The curve at parameter `1` is a polynomial graph
of degree `n + 3`. -/
theorem main :
    ∀ n : ℕ, ∃ P : MvPolynomial (Fin 3) ℝ,
      (∀ p : ℝ × ℝ,
        (∃! s : ℝ, 0 < s ∧ P.eval ![p.1, p.2, s] = 0) ∧
        (∃! t : ℝ, t < 0 ∧ P.eval ![p.1, p.2, t] = 0)) ∧
      (∀ p : ℝ × ℝ, ∀ s t : ℝ, 0 < s → t < 0 →
        P.eval ![p.1, p.2, s] = 0 → P.eval ![p.1, p.2, t] = 0 →
        ∃ (f g : ℝ × ℝ → ℝ) (A B C D : ℝ),
          ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
          (∀ᶠ q in nhds p,
            (P.eval ![q.1, q.2, s] = 0 ↔ f q = f p) ∧
            (P.eval ![q.1, q.2, t] = 0 ↔ g q = g p)) ∧
          HasFDerivAt f (A • ContinuousLinearMap.fst ℝ ℝ ℝ +
            B • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
          HasFDerivAt g (C • ContinuousLinearMap.fst ℝ ℝ ℝ +
            D • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
          0 < A^2 + B^2 ∧ 0 < C^2 + D^2 ∧ A*C + B*D = 0) ∧
      (∀ y x : ℝ, P.eval ![x, y, 1] = 0 ↔ x = -y ^ (n + 3)) := by
  sorry

end OMA.S_mo_359147
