import Mathlib

/-!
# Escape from finitely many segment mirrors

Source: https://mathoverflow.net/questions/449522

This is the line-segment case discussed in the post. Following O'Rourke's
formulation at https://mathoverflow.net/questions/286155, mirrors reflect
at interior points of the segments, the closed segments are pairwise disjoint,
and the source lies outside all closed segments. Escape is witnessed by finitely
many specular reflections followed by a half-line avoiding the mirrors.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_449522

open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A finite sequence of specular reflections followed by an unobstructed ray. -/
def Escapes {m : ℕ} (a b : Fin m → Plane) (p : Plane) : Prop :=
  ∃ (n : ℕ) (x v : Fin (n + 1) → Plane) (flight : Fin n → ℝ) (mirror : Fin n → Fin m),
    x 0 = p ∧ ‖v 0‖ = 1 ∧
    (∀ j : Fin n,
      0 < flight j ∧ x j.succ = x j.castSucc + flight j • v j.castSucc ∧
      (∀ t : ℝ, 0 < t → t < flight j → ∀ i,
        x j.castSucc + t • v j.castSucc ∉ openSegment ℝ (a i) (b i)) ∧
      x j.succ ∈ openSegment ℝ (a (mirror j)) (b (mirror j)) ∧
      let tangent := b (mirror j) - a (mirror j)
      v j.succ = ((2 * ⟪v j.castSucc, tangent⟫_ℝ) / ‖tangent‖ ^ 2) • tangent -
        v j.castSucc) ∧
    ∀ t : ℝ, 0 < t → ∀ i,
      x (Fin.last n) + t • v (Fin.last n) ∉ openSegment ℝ (a i) (b i)

theorem main : ∀ (m : ℕ) (a b : Fin m → Plane),
    (∀ i, a i ≠ b i) →
    (∀ i j, i ≠ j → Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))) →
    ∀ p : Plane, (∀ i, p ∉ segment ℝ (a i) (b i)) → Escapes a b p := by
  sorry

end OMA.S_mo_449522
