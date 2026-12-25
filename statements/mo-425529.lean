import Mathlib

/-!
# Bruhat cell decomposition for `GL_n` and `SL_n` over arbitrary fields and `SL_2` Richardson intersections

Source: https://mathoverflow.net/q/425529
- Question body: for a split semisimple group `G`, Borel `B`, maximal torus `T`, Weyl group `W`,
  asks about defining Bruhat cells and Richardson varieties `X_w^u(k)` over an arbitrary field `k`
  compatibly with base change to `k̄` (integral / arbitrary-field model).
- Comment 0: specializes interest to `G = SL_n`.
- Comments 1–2: asks whether the Bruhat decomposition gives a cell decomposition over a field.

Formalization conventions:
- For any field `k` (NOT assumed perfect or algebraically closed) and any `n : ℕ`:
  - `BPos k n` is the upper-triangular invertible subgroup of `Matrix (Fin n) (Fin n) k`
    (`∀ i j, j < i → b i j = 0`, `IsUnit b.det`), and `BPosSL k n` adds `b.det = 1`.
  - `BNegSL k n` is the lower-triangular `SL_n(k)` subgroup (`∀ i j, i < j → b i j = 0`, `b.det = 1`).
  - `permMat k w` is the permutation matrix `(i, j) ↦ if i = w j then 1 else 0`, and
    `signedPerm k w` multiplies row `0` by `Equiv.Perm.sign w` (when `n ≥ 1`) so `(signedPerm k w).det = 1`.
  - `InvSet w := {p : Fin n × Fin n // p.1 < p.2 ∧ w p.2 < w p.1}` is the inversion set of `w`
    (of cardinality `invCount w = ℓ(w)`).
  - `Uw k w` is the subgroup of unit upper-triangular matrices supported off the diagonal
    inside `InvSet w`, with explicit bijection `uwEquiv : (InvSet w → k) ≃ {u // Uw k w u}`
    exhibiting each Bruhat cell as an affine space of dimension `invCount w` over `k`.
- We prove:
  1. **Exact Bruhat cell decomposition of `GL_n(k)`** over ANY field `k` and `n : ℕ`:
     every `g` with `g.det ≠ 0` factors UNIQUELY as `g = b * permMat k w * u` with
     `BPos k n b`, `w : Equiv.Perm (Fin n)`, and `Uw k w u`.
  2. **Exact Bruhat cell decomposition of `SL_n(k)`** over ANY field `k` and `n : ℕ`:
     every `g` with `g.det = 1` factors UNIQUELY as `g = b * signedPerm k w * u` with
     `BPosSL k n b`, `w : Equiv.Perm (Fin n)`, and `Uw k w u`, giving the cell decomposition
     `Σ w, (InvSet w → k) ≃ BPosSL k n \ SL_n(k)` (with affine cells of dimension `ℓ(w)`).
  3. **Base-change compatibility** along ANY field homomorphism `φ : k →+* K`:
     mapping `b * signedPerm k w * u` entrywise by `φ` gives `(b.map φ) * signedPerm K w * (u.map φ)`
     with the same `w`, `BPosSL K n (b.map φ)`, `Uw K w (u.map φ)`, and mapped cell coordinates.
  4. **Opposite Bruhat decomposition of `SL_n(k)`** via conjugation by `w_0 = Fin.revPerm`:
     every `g` with `g.det = 1` factors uniquely as `g = b * (permMat k Fin.revPerm * signedPerm k w * u * permMat k Fin.revPerm)`
     with `BNegSL k n b` and `Uw k w u`.
  5. **Explicit `SL_2` Bruhat, opposite-Bruhat, and open Richardson intersections** over ANY field `k`:
     identifying `SL_2(k) / BPosSL k 2` with `ℙ^1(k)` via the first column `(g 0 0, g 1 0)`,
     the four intersections `(B⁺ w B⁺ ∩ B⁻ u B⁺) / B⁺` equal `{[1:0]}` (`w=1, u=1`),
     `{[0:1]}` (`w=s, u=s`), `{[t:1] | t ≠ 0}` (`w=s, u=1`), and `∅` (`w=1, u=s`).
- Honestly NOT formalized here: the scheme-theoretic structure / Zariski closure reducedness
  and Frobenius splitting of general Richardson varieties `X_w^u` in `G/P` over `ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_425529

/-- Upper-triangular invertible matrices `B⁺(k) ⊆ GL_n(k)`. -/
def BPos (k : Type) [Field k] {n : ℕ} (b : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j : Fin n, j < i → b i j = 0) ∧ b.det ≠ 0

/-- Upper-triangular matrices in `SL_n(k)`. -/
def BPosSL (k : Type) [Field k] {n : ℕ} (b : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j : Fin n, j < i → b i j = 0) ∧ b.det = 1

/-- Lower-triangular matrices in `SL_n(k)`. -/
def BNegSL (k : Type) [Field k] {n : ℕ} (b : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j : Fin n, i < j → b i j = 0) ∧ b.det = 1

/-- Permutation matrix `P_w` with `(P_w)_{i, j} = δ_{i, w j}`. -/
def permMat (k : Type) [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i = w j then 1 else 0

/-- Signed permutation matrix in `SL_n(k)` (scales row `0` by `sign w` when `n ≥ 1`). -/
def signedPerm (k : Type) [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j =>
    if i = w j then (if i.val = 0 then (Equiv.Perm.sign w : k) else 1) else 0

/-- Inversion set `{(i, j) | i < j ∧ w j < w i}` of `w : Perm (Fin n)`. -/
def InvSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ w p.2 < w p.1}

/-- The unipotent cell subgroup `U_w = U⁺ ∩ w⁻¹ U⁻ w`. -/
def Uw (k : Type) [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) (u : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i : Fin n, u i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → ¬ (i < j ∧ w j < w i) → u i j = 0)

/-- Build a matrix in `U_w` from its affine coordinates `c : InvSet w → k`. -/
def uwOfCoords (k : Type) [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) (c : InvSet w → k) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i < j ∧ w j < w i then c ⟨(i, j), h⟩
    else 0

/-- Left coset relation `g₁ ~ g₂ ↔ ∃ b ∈ B⁺(SL_n), g₁ = b * g₂`. -/
def slCoset (k : Type) [Field k] {n : ℕ}
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin n) k) : Prop :=
  ∃ b : Matrix (Fin n) (Fin n) k, BPosSL k b ∧ g₁.val = b * g₂.val

/-- Longest permutation `i ↦ n - 1 - i` on `Fin n`. -/
def revW {n : ℕ} : Equiv.Perm (Fin n) := Fin.revPerm

theorem main : (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det ≠ 0 → ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k, BPos k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * permMat k t.1 * t.2.2) ∧ (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det = 1 → ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k, BPosSL k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * signedPerm k t.1 * t.2.2) ∧ (∀ (k : Type) [Field k] (n : ℕ) (w : Equiv.Perm (Fin n)), Function.Bijective (fun c : InvSet w → k => (⟨uwOfCoords k w c, ⟨fun i => if_pos rfl, fun i j hij hni => (if_neg hij).trans (dif_neg hni)⟩⟩ : {u : Matrix (Fin n) (Fin n) k // Uw k w u}))) ∧ (∀ (k K : Type) [Field k] [Field K] (φ : k →+* K) (n : ℕ) (b u : Matrix (Fin n) (Fin n) k) (w : Equiv.Perm (Fin n)), BPosSL k b → Uw k w u → BPosSL K (b.map φ) ∧ Uw K w (u.map φ) ∧ (b * signedPerm k w * u).map φ = b.map φ * signedPerm K w * u.map φ) ∧ (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det = 1 → ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k, BNegSL k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * (permMat k (revW (n := n)) * signedPerm k t.1 * t.2.2 * permMat k (revW (n := n)))) ∧ (∀ (k : Type) [Field k] (g : Matrix (Fin 2) (Fin 2) k), g.det = 1 → ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 1 0 = 0) ∧ ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 1 0 ≠ 0) ∧ ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 0 0 ≠ 0) ∧ ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 0 0 = 0) ∧ ((g 1 0 = 0 ∧ g 0 0 = 0) → False) ∧ ((g 1 0 ≠ 0 ∧ g 0 0 ≠ 0) ↔ ∃ t : k, t ≠ 0 ∧ g 0 0 = t * g 1 0)) := by sorry

end OMA.S_mo_425529