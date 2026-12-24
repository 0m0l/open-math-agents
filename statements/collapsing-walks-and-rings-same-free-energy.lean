import Mathlib

/-!
# Do collapsing walks and collapsing rings have the same free energy?

Source: Tesi, Janse van Rensburg, Orlandini and Whittington (1996)
Problem page: https://lefttosolve.com/chemistry/p/collapsing-walks-and-rings-same-free-energy
Credit: @nlhoahiep

For a polygon `w` in `ℤ³` (a simple closed curve made of `n` unit lattice edges) let `m(w)` be the number of pairs of
vertices of `w` at distance 1 not joined by an edge of `w`; for an `n`-step self-avoiding walk on `ℤ³` define `m(w)` in
the same way. For real `b` let `P_n(b)` be the sum of `exp(b m(w))` over polygons of length `n` up to translation, and
`C_n(b)` the same sum over `n`-step self-avoiding walks from the origin. `F(b) = lim (1/n) log P_n(b)` over even `n`
exists. Prove or disprove: for every `b > 0`, `(1/n) log C_n(b)` converges to `F(b)`.

Formalisation: polygons are counted rooted and oriented, which multiplies `P_n(b)` by `2n` and does not change `F`.
-/

namespace OMA.S_collapsing_walks_and_rings_same_free_energy

open Filter Topology

/-- Lattice neighbours in `ℤ³`: `ℓ¹` distance 1. -/
def Adjacent (x y : Fin 3 → ℤ) : Prop :=
  ∑ k, |x k - y k| = 1

/-- Rooted oriented polygons of length `n` in `ℤ³`: a cyclic sequence `w_0, …, w_{n-1}` of distinct points with
`w_0 = 0` and consecutive points (including `w_{n-1}`, `w_0`) lattice neighbours. Each polygon of length `n` up to
translation gives exactly `2n` of them (choice of the root and of the direction). -/
def polygons (n : ℕ) : Set (Fin n → Fin 3 → ℤ) :=
  {w | 3 ≤ n ∧ Function.Injective w ∧ (∀ i : Fin n, i.val = 0 → w i = 0) ∧
    ∀ i, Adjacent (w i) (w (finRotate n i))}

open scoped Classical in
/-- `m(w)`: pairs of vertices of the polygon at distance 1 that are not joined by an edge of it. -/
noncomputable def polygonContacts {n : ℕ} (w : Fin n → Fin 3 → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Adjacent (w p.1) (w p.2) ∧
    finRotate n p.1 ≠ p.2 ∧ finRotate n p.2 ≠ p.1).card

/-- `2n P_n(b)`, the sum of `exp(b m(w))` over rooted oriented polygons of length `n`. -/
noncomputable def polygonSum (n : ℕ) (b : ℝ) : ℝ :=
  ∑ᶠ w ∈ polygons n, Real.exp (b * (polygonContacts w : ℝ))

/-- `F(b) = lim (1/n) log P_n(b)` along even `n` (the factor `2n` does not change the limit, which is known to
exist). -/
noncomputable def freeEnergy (b : ℝ) : ℝ :=
  limUnder atTop fun k : ℕ => Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ))

/-- The `n`-step self-avoiding walks on `ℤ³` from the origin. -/
def walks (n : ℕ) : Set (Fin (n + 1) → Fin 3 → ℤ) :=
  {w | w 0 = 0 ∧ Function.Injective w ∧ ∀ j : Fin n, Adjacent (w j.castSucc) (w j.succ)}

open scoped Classical in
/-- `m(w)` for a walk: pairs of vertices at distance 1 that are not consecutive. -/
noncomputable def walkContacts {n : ℕ} (w : Fin (n + 1) → Fin 3 → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1.val + 1 < p.2.val ∧
    Adjacent (w p.1) (w p.2)).card

/-- `C_n(b)`. -/
noncomputable def walkSum (n : ℕ) (b : ℝ) : ℝ :=
  ∑ᶠ w ∈ walks n, Real.exp (b * (walkContacts w : ℝ))

/-- For every `b > 0` the walk free energy exists and equals the polygon free energy. -/
theorem main : ∀ b : ℝ, 0 < b →
    Tendsto (fun n : ℕ => Real.log (walkSum n b) / n) atTop (𝓝 (freeEnergy b)) := by
  sorry

end OMA.S_collapsing_walks_and_rings_same_free_energy
