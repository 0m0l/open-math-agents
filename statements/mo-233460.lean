import Mathlib

namespace OMA.S_mo_233460

/-- A staircase (maximal simplex of the standard staircase triangulation of `Δⁿ × Δᵏ`)
is a monotone lattice path from `(0, 0)` to `(n, k)` in `Fin (n + 1) × Fin (k + 1)`. -/
structure Staircase (n k : ℕ) where
  pts : Fin (n + k + 1) → Fin (n + 1) × Fin (k + 1)
  start_eq : pts 0 = (0, 0)
  end_eq : pts ⟨n + k, Nat.lt_succ_self _⟩ = (⟨n, Nat.lt_succ_self _⟩, ⟨k, Nat.lt_succ_self _⟩)
  step : ∀ t : Fin (n + k),
    ((pts t.succ).1.val = (pts t.castSucc).1.val + 1 ∧
      (pts t.succ).2.val = (pts t.castSucc).2.val) ∨
    ((pts t.succ).1.val = (pts t.castSucc).1.val ∧
      (pts t.succ).2.val = (pts t.castSucc).2.val + 1)

/-- The vertices of `Δⁿ × Δᵏ` belonging to a staircase `S`. -/
def Staircase.mem {n k : ℕ} (S : Staircase n k) (p : Fin (n + 1) × Fin (k + 1)) : Prop :=
  ∃ t : Fin (n + k + 1), S.pts t = p

/-- A height function `h` on the vertices of `Δⁿ × Δᵏ` witnesses that a staircase `S` is a
strict lower face (domain of linearity of the lower convex hull) if there exist affine
potentials `u, v` agreeing with `h` on `S` and strictly below `h` off `S`. -/
def IsRegularFace {n k : ℕ} (h : Fin (n + 1) × Fin (k + 1) → ℝ) (S : Staircase n k) : Prop :=
  ∃ (u : Fin (n + 1) → ℝ) (v : Fin (k + 1) → ℝ),
    (∀ p, S.mem p → u p.1 + v p.2 = h p) ∧
    (∀ p, ¬ S.mem p → u p.1 + v p.2 < h p)

/-- The standard staircase triangulation of `Δⁿ × Δᵏ` has `Nat.choose (n + k) n` maximal
simplices, and is regular (every staircase is a strict lower face of the height function
`h(i, j) = -(i * j)`). -/
theorem main :
    ∀ n k : ℕ,
      Nonempty (Staircase n k ≃ Fin (Nat.choose (n + k) n)) ∧
      (∃ h : Fin (n + 1) × Fin (k + 1) → ℝ, ∀ S : Staircase n k, IsRegularFace h S) := by
  sorry

end OMA.S_mo_233460
