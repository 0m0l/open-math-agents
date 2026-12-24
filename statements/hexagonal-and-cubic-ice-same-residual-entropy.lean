import Mathlib

/-!
# Do hexagonal ice and cubic ice have exactly the same residual entropy?

Source: https://arxiv.org/abs/2511.22477
Problem page: https://lefttosolve.com/chemistry/p/hexagonal-and-cubic-ice-same-residual-entropy
Credit: @nlhoahiep

For even `L ≥ 4` two graphs have the `2L³` vertices `(t, x, y, k)`, `t ∈ {A, B}`, `x, y, k ∈ ℤ_L`. In both,
`(A, x, y, k)` is joined to `(B, x, y, k)`, `(B, x - 1, y, k)` and `(B, x, y - 1, k)`. Cubic ice `C_L`: also
`(B, x, y, k)` is joined to `(A, x, y, k + 1)`. Hexagonal ice `H_L`: also `(B, x, y, k)` is joined to `(B, x, y, k + 1)`
for even `k`, and `(A, x, y, k)` to `(A, x, y, k + 1)` for odd `k`. `W(G)` is the number of orientations of `G` with two
incoming edges at each vertex, and `S_c`, `S_h` are the `limsup` over even `L → ∞` of `log W / (2L³)` for `C_L`, `H_L`.
Question: is `S_h = S_c`?

Formalisation: `t` is `false` for `A` and `true` for `B`. An orientation is a Boolean relation `o` with, for every
edge `uv`, exactly one of `o u v`, `o v u` (`o u v` meaning the arrow points from `u` to `v`), and nothing off the edges.
The parity of `k ∈ ℤ_L` is that of its representative in `[0, L)`, well defined since `L` is even. The `limsup` over
even `L` is taken along `L = 2n`; the values lie in `[0, 2 log 2]`.
-/

namespace OMA.S_hexagonal_and_cubic_ice_same_residual_entropy

/-- The vertices `(t, x, y, k)`. -/
abbrev Site (L : ℕ) : Type := Bool × ZMod L × ZMod L × ZMod L

/-- The honeycomb-layer bonds: `(A, x, y, k)` to `(B, x, y, k)`, `(B, x - 1, y, k)` and `(B, x, y - 1, k)`. -/
def layerBond {L : ℕ} (u v : Site L) : Prop :=
  u.1 = false ∧ v.1 = true ∧ v.2.2.2 = u.2.2.2 ∧
    ((v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1) ∨ (v.2.1 = u.2.1 - 1 ∧ v.2.2.1 = u.2.2.1) ∨
      (v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 - 1))

/-- Cubic ice `C_L`. -/
def cubic (L : ℕ) : SimpleGraph (Site L) :=
  SimpleGraph.fromRel fun u v => layerBond u v ∨
    (u.1 = true ∧ v.1 = false ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 ∧ v.2.2.2 = u.2.2.2 + 1)

/-- Hexagonal ice `H_L`. -/
def hexagonal (L : ℕ) : SimpleGraph (Site L) :=
  SimpleGraph.fromRel fun u v => layerBond u v ∨
    (u.1 = true ∧ v.1 = true ∧ u.2.2.2.val % 2 = 0 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 ∧
      v.2.2.2 = u.2.2.2 + 1) ∨
    (u.1 = false ∧ v.1 = false ∧ u.2.2.2.val % 2 = 1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 ∧
      v.2.2.2 = u.2.2.2 + 1)

/-- The orientations of `G` obeying the ice rule: two incoming arrows at every vertex. -/
def iceStates {V : Type} (G : SimpleGraph V) : Set (V → V → Bool) :=
  {o | (∀ u v, G.Adj u v → (o u v = true ↔ o v u = false)) ∧ (∀ u v, ¬ G.Adj u v → o u v = false) ∧
    ∀ v, {u | o u v = true}.ncard = 2}

/-- `log W(G) / (2L³)` for a graph on the sites of size `L`. -/
noncomputable def entropyRatio (L : ℕ) (G : SimpleGraph (Site L)) : ℝ :=
  Real.log ((iceStates G).ncard : ℝ) / (2 * (L : ℝ) ^ 3)

/-- `S_c`, the residual entropy per site of cubic ice (`limsup` along even `L = 2n`). -/
noncomputable def cubicEntropy : ℝ :=
  Filter.limsup (fun n : ℕ => entropyRatio (2 * n) (cubic (2 * n))) Filter.atTop

/-- `S_h`, the residual entropy per site of hexagonal ice (`limsup` along even `L = 2n`). -/
noncomputable def hexagonalEntropy : ℝ :=
  Filter.limsup (fun n : ℕ => entropyRatio (2 * n) (hexagonal (2 * n))) Filter.atTop

/-- Hexagonal and cubic ice have the same residual entropy. -/
theorem main : hexagonalEntropy = cubicEntropy := by
  sorry

end OMA.S_hexagonal_and_cubic_ice_same_residual_entropy
