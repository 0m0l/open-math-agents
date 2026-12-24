import Mathlib

/-!
# Can every flat state of a fixed-angle chain be reached from every other?

Source: Aloupis, Demaine, Dujmović, Erickson, Langerman, Meijer, O'Rourke, Overmars, Soss, Streinu and Toussaint (2002)
Problem page: https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected
Credit: @nlhoahiep

A fixed-angle chain is given by edge lengths `l_1, …, l_m > 0` and angles `a_1, …, a_{m-1} ∈ (0, π]`. A configuration
is a polygonal chain `v_0, …, v_m` in `ℝ³` with `|v_i - v_{i-1}| = l_i`, angle `a_i` at `v_i` between the two edges
there, and no self-intersection (non-adjacent edges are disjoint, adjacent edges share only their common vertex). A flat
state is a configuration contained in a plane; a dihedral motion is a continuous path of configurations. The chain is
flat-state connected if any two flat states can be joined by a dihedral motion, up to a rigid motion of `ℝ³`. Prove or
disprove: every open fixed-angle chain is flat-state connected.

Formalisation: a configuration is the tuple of its vertices, and a dihedral motion is a path in the configuration space
(`JoinedIn`). Joining up to a rigid motion is the same as joining exactly: the orientation-preserving rigid motions form
a connected group acting on configurations, and a flat state is fixed by the reflection in its plane, so orientation-
reversing motions add nothing.
Indices are shifted: `l e` is the length of the edge `[v_e, v_{e+1}]` and `a i` the angle at `v_{i+1}`.
-/

namespace OMA.S_fixed_angle_chain_flat_state_connected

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

/-- A flat state: all vertices lie in a plane. -/
def IsFlat {k : ℕ} (v : Fin k → E3) : Prop :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2

/-- Every open fixed-angle chain is flat-state connected. -/
theorem main : ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w := by
  sorry

end OMA.S_fixed_angle_chain_flat_state_connected
