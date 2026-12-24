import Mathlib

/-!
# Is there a locked equilateral fixed-angle chain with equal obtuse angles?

Source: Lummerzheim (thesis, 2022)
Problem page: https://lefttosolve.com/chemistry/p/locked-equilateral-obtuse-fixed-angle-chain
Credit: @nlhoahiep

Fix an angle `a` with `π/2 < a < π` and an integer `m ≥ 3`. A configuration is a polygonal chain `v_0, …, v_m` in
`ℝ³` with every `|v_i - v_{i-1}| = 1`, angle `a` at each of `v_1, …, v_{m-1}`, and no self-intersection. Call `(m, a)`
locked if two configurations exist that no continuous path of configurations joins, up to rigid motions of `ℝ³`. Does
a locked pair `(m, a)` exist? (Physical models suggest that it does; `main` states existence.)

Formalisation: a configuration is the tuple of its vertices; non-adjacent edges must be disjoint, and adjacent edges,
which meet at an angle in `(π/2, π)`, share only their common vertex. Joining up to orientation-preserving rigid
motions is the same as joining exactly, since these motions form a connected group acting on configurations; so
`(m, a)` is locked when the configuration space is not path-connected, which is the standard notion of a locked chain.
-/

namespace OMA.S_locked_equilateral_obtuse_fixed_angle_chain

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The edge `[v_e, v_{e+1}]` of an open chain `v_0, …, v_m`. -/
def edge {m : ℕ} (v : Fin (m + 1) → E3) (e : Fin m) : Set E3 :=
  segment ℝ (v e.castSucc) (v e.succ)

/-- A configuration of the open fixed-angle chain with edge lengths `l` and angle `a i` at the vertex `v_{i+1}`:
the lengths and angles are right, adjacent edges share only their common vertex and non-adjacent edges are disjoint. -/
def IsConfiguration {m : ℕ} (l : Fin m → ℝ) (a : ℕ → ℝ) (v : Fin (m + 1) → E3) : Prop :=
  (∀ e : Fin m, dist (v e.castSucc) (v e.succ) = l e) ∧
    (∀ e f : Fin m, f.val = e.val + 1 →
      EuclideanGeometry.angle (v e.castSucc) (v e.succ) (v f.succ) = a e.val) ∧
    (∀ e f : Fin m, f.val = e.val + 1 → edge v e ∩ edge v f ⊆ {v e.succ}) ∧
    ∀ e f : Fin m, e.val + 1 < f.val → Disjoint (edge v e) (edge v f)

/-- The configuration space. -/
def configurations {m : ℕ} (l : Fin m → ℝ) (a : ℕ → ℝ) : Set (Fin (m + 1) → E3) :=
  {v | IsConfiguration l a v}

/-- Some equilateral chain with equal obtuse angles is locked. -/
theorem main : ∃ (m : ℕ) (a : ℝ), 3 ≤ m ∧ Real.pi / 2 < a ∧ a < Real.pi ∧
    ∃ v w, v ∈ configurations (fun _ : Fin m => (1 : ℝ)) (fun _ => a) ∧
      w ∈ configurations (fun _ : Fin m => (1 : ℝ)) (fun _ => a) ∧
      ¬ JoinedIn (configurations (fun _ : Fin m => (1 : ℝ)) (fun _ => a)) v w := by
  sorry

end OMA.S_locked_equilateral_obtuse_fixed_angle_chain
