import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

/-! Degree four, separated roots, and geometric constraints on a possible counterexample.
Credit: @itzGreatL. Let T(n) = 2^(1/n)(1+1/n). The model has boundary length at most
2T(n). Projection bounds for chords and inscribed disks and a lower bound for collinear
roots then force any counterexample of degree at least five into the class in H4. -/

namespace OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
open Polynomial Set Erdos1044

/-- The fixed-degree lower bound through degree four. -/
def H1 : Prop := ∀ (n : ℕ), 0 < n → n ≤ 4 → ∀ p : ℂ[X], IsAdmissible p →
  p.natDegree = n → maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p

/-- Simple roots in distinct components have exactly the model length. -/
def H2 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  (p.roots.Nodup ∧ InjOn (connectedComponentIn S) (p.rootSet ℂ)) → maxBoundaryLength p = maxBoundaryLength (X^n-1)

/-- A strict counterexample would have noncollinear roots, short chords, and small inscribed disks. -/
def H3 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let T := (2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ))
  maxBoundaryLength p < maxBoundaryLength (X^n-1) →
    (¬ (∃ v : ℂ, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ z : ℂ, p.IsRoot z → (z/v).im = b)) ∧
    (∀ x ∈ S, ∀ y ∈ connectedComponentIn S x, ‖y-x‖ < T) ∧
    (∀ c : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ S → 2*Real.sqrt (r^2+r^2) < T)

/-- Comparison for the remaining noncollinear configurations with a repeated or unseparated root. -/
def H4 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let T := (2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ))
  ¬ (p.roots.Nodup ∧ InjOn (connectedComponentIn S) (p.rootSet ℂ)) →
  ((¬ (∃ v : ℂ, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ z : ℂ, p.IsRoot z → (z/v).im = b)) ∧
    (∀ x ∈ S, ∀ y ∈ connectedComponentIn S x, ‖y-x‖ < T) ∧
    (∀ c : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ S → 2*Real.sqrt (r^2+r^2) < T)) → maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H2 := by
  rintro low separated geometry residual n hn L ⟨p,hp,hd,rfl⟩
  by_cases small : n ≤ 4
  · exact low n hn small p hp hd
  have large : 5 ≤ n := by omega
  by_contra! h
  by_cases hs : p.roots.Nodup ∧ InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)
  · exact (ne_of_lt h) (separated n large p hp hd hs)
  · exact (not_le_of_gt h) (residual n large p hp hd hs (geometry n large p hp hd h))

end OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
