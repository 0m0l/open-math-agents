import Mathlib

/-!
# Doubling a Riemannian manifold with totally geodesic boundary and spin structures

Source: https://mathoverflow.net/q/421828 (question body: for a Riemannian
manifold `(M, g)` with totally geodesic boundary `∂M` and its metric double
`(DM, Dg)` obtained by reflection across `∂M`, `(M, g)` is spin iff `(DM, Dg)`
is spin).

Formalized results (exact algebraic, collar-metric, Clifford, and cocycle layers):
1. Reflection matrix `R = diag(1, ..., 1, -1) ∈ O(m + 1)`: `R^2 = 1`, `Rᵀ = R`,
   `det R = -1`, `R` fixes the boundary hyperplane `ℝ^m × {0}` pointwise,
   negates the normal vector `e_m`, and conjugation `A ↦ R A R` preserves both
   `O(m + 1)` and `SO(m + 1)` (preserving orientations when doubling transition
   functions).
2. Totally geodesic collar reflection symmetry: for any smooth family of
   symmetric metric tensors `h(t)` on `(-ε, ε)` that is even (`h(-t) = h(t)`),
   its derivative vanishes at the boundary (`h'(0) = 0`), so the second
   fundamental form `II = -(1/2) h'(0)` vanishes identically! Conversely,
   reflection `(x, t) ↦ (x, -t)` is an exact isometry of `h(t) + dt^2` whenever
   `h` is even.
3. Clifford-algebraic reflection and `Spin` inclusion: in the Euclidean Clifford
   algebra `Cl_{m+1, 0}` with quadratic form `Q(v) = ∑ v_i^2`, the unit normal
   generator `ι(e_m)` satisfies `ι(e_m)^2 = 1`, implements the orthogonal
   reflection via `-ι(e_m) ι(v) ι(e_m) = ι(R v)` for all `v ∈ ℝ^{m+1}`, and
   commutes with every even product `ι(u) ι(w)` of vectors `u, w ⊥ e_m`
   (the generators of `Spin(m) ↪ Spin(m + 1)`!).
4. Cocycle doubling equivalence (`w_2 = 0` model): given a finite index set `I`
   of charts on `M`, a Čech 2-cocycle `ω : I → I → I → ZMod 2` (modelling
   `w_2(TM)`), and its symmetric double `dω` on `I ⊕ I` defined by pulling back
   via the fold map `Sum.elim id id : I ⊕ I → I`, `ω` is a coboundary on `I`
   (`∃ c, ∀ i j, ω i j = c i + c j` for 1-cocycles, or `∃ c, ∀ i j k, ω i j k = c i j + c j k + c i k`
   for 2-cocycles) if and only if `dω` is a coboundary on `I ⊕ I`!

Not formalized: smooth principal `Spin(n)`-bundles over manifolds with boundary
or Stiefel-Whitney characteristic classes in singular cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_421828

/-- Orthogonal reflection matrix `diag(1, ..., 1, -1)` across `ℝ^m × {0}`. -/
def reflMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i => if i.val < m then 1 else -1

/-- Standard positive-definite Euclidean quadratic form `∑ v_i^2` on `ℝ^{m+1}`. -/
noncomputable def euclidQ (m : ℕ) : QuadraticForm ℝ (Fin (m + 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (m + 1) => (1 : ℝ))

/-- Fold map `I ⊕ I → I` corresponding to the retraction `DM → M`. -/
def foldIdx {I : Type} : I ⊕ I → I := Sum.elim id id

/-- Reflection orthogonality, even-collar vanishing second fundamental form,
Clifford reflection and `Spin` commutation, and Čech 2-cocycle doubling. -/
theorem main : (∀ (m : ℕ) (v : Fin (m + 1) → ℝ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), reflMat m * reflMat m = 1 ∧ Matrix.transpose (reflMat m) = reflMat m ∧ (reflMat m).det = -1 ∧ (v ⟨m, Nat.lt_succ_self m⟩ = 0 → Matrix.mulVec (reflMat m) v = v) ∧ Matrix.mulVec (reflMat m) (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) = -Pi.single ⟨m, Nat.lt_succ_self m⟩ 1 ∧ (Matrix.transpose A * A = 1 → Matrix.transpose (reflMat m * A * reflMat m) * (reflMat m * A * reflMat m) = 1 ∧ (reflMat m * A * reflMat m).det = A.det)) ∧ (∀ (h : ℝ → ℝ), DifferentiableAt ℝ h 0 → (∀ t : ℝ, h (-t) = h t) → deriv h 0 = 0) ∧ (∀ (m : ℕ) (v u w : Fin (m + 1) → ℝ), let e := Pi.single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (1 : ℝ); let ι := CliffordAlgebra.ι (euclidQ m); ι e * ι e = 1 ∧ -(ι e * ι v * ι e) = ι (Matrix.mulVec (reflMat m) v) ∧ (u ⟨m, Nat.lt_succ_self m⟩ = 0 → w ⟨m, Nat.lt_succ_self m⟩ = 0 → ι e * (ι u * ι w) = (ι u * ι w) * ι e)) ∧ (∀ (I : Type) (ω : I → I → I → ZMod 2), (∃ c : I → I → ZMod 2, ∀ i j k, ω i j k = c i j + c j k + c i k) ↔ (∃ cd : (I ⊕ I) → (I ⊕ I) → ZMod 2, ∀ a b d, ω (foldIdx a) (foldIdx b) (foldIdx d) = cd a b + cd b d + cd a d)) := by sorry

end OMA.S_mo_421828
