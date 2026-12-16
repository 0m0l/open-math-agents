import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Units

/-!
# Lattices and Vertex Operator Algebras (`mo-511040`)

This file formalizes the mathematical answer to:
1. *For which lattices does a vertex operator algebra (VOA) exist?*
2. *Is there a one-to-one correspondence between certain lattices and vertex operator algebras?*

Following Borcherds (1986) and Frenkel–Lepowsky–Meurman (1988), a lattice vertex operator
algebra `V_L` exists precisely for **positive-definite even integral lattices** `(L, B)`, and
isomorphism classes of positive-definite even lattices inject into isomorphism classes of VOAs
(though not every VOA is a lattice VOA, and theta-series/root-count equivalence does not imply
lattice or VOA isomorphism):

1. **Evenness ⇔ Integral Conformal Weights**: For a symmetric integral bilinear form `B` on `ℤ^d`,
   the conformal weight `h(x) = B(x, x) / 2` is an integer for all `x ∈ ℤ^d` (i.e. `2 ∣ quad B x`)
   if and only if every diagonal entry `B i i` is even (`2 ∣ B i i`). Odd integral lattices (such as
   `ℤ` with `B = (1)`) fail this condition (yielding only vertex operator superalgebras).
2. **Positive-Definiteness ⇔ Finite-Dimensional Energy Shells**: For every positive-definite
   symmetric integral lattice `B` on `ℤ^d`, there is an explicit quadratic bound `C : ℕ` with
   `(x i)^2 ≤ C * quad B x`, so every bounded energy shell `{x | quad B x ≤ 2 * N}` lies inside
   a finite box `|x i| ≤ M`. By contrast, the indefinite even unimodular hyperbolic lattice
   `II_{1,1}` (`B = [[0, 1], [1, 0]]`) has infinitely many isotropic vectors `quad B x = 0`,
   violating the finite-dimensionality of graded pieces.
3. **Borcherds–FLM 2-Cocycle Existence & Uniqueness**: For every even integral lattice `B` on `ℤ^d`,
   there exists a `ℤˣ`-valued 2-cocycle `ε : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ` with commutator
   `ε x y * (ε y x)⁻¹ = (-1 : ℤˣ) ^ (bilin B x y)` (governing locality of vertex operators
   `Y(e^α, z)`), and any two such 2-cocycles are cohomologous (`∃ η, ε₂ x y = η x * η y * (η (x + y))⁻¹ * ε₁ x y`).
4. **Rank-16 Even Unimodular Counterexample (`E₈ ⊕ E₈` vs `D₁₆⁺`)**: Both `E₈ ⊕ E₈` and `D₁₆⁺`
   are positive-definite even integral lattices of rank `16` with identical root count `480`
   (and identical theta series), yet they are **not isometric**: the non-orthogonality graph on
   roots of `D₁₆⁺` is connected (diameter `≤ 2`), whereas the non-orthogonality graph on roots of
   `E₈ ⊕ E₈` is disconnected.
-/

namespace OMA.S_mo_511040

section LatticeForms

/-- Symmetric integral bilinear pairing `∑ i, ∑ j, x i * B i j * y j` on `ℤ^d`. -/
def bilin {d : ℕ} (B : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, x i * B i j * y j

/-- Associated quadratic form `Q(x) = B(x, x)` on `ℤ^d`. -/
def quad {d : ℕ} (B : Fin d → Fin d → ℤ) (x : Fin d → ℤ) : ℤ :=
  bilin B x x

/-- A symmetric integral lattice on `ℤ^d`. -/
def IsSymmetric {d : ℕ} (B : Fin d → Fin d → ℤ) : Prop :=
  ∀ i j : Fin d, B i j = B j i

/-- Positive-definiteness of a bilinear form `B` on `ℤ^d`. -/
def IsPosDef {d : ℕ} (B : Fin d → Fin d → ℤ) : Prop :=
  ∀ x : Fin d → ℤ, x ≠ 0 → 0 < quad B x

/-- Evenness of a lattice: `Q(x) ∈ 2ℤ` for all `x ∈ ℤ^d`. -/
def IsEvenForm {d : ℕ} (B : Fin d → Fin d → ℤ) : Prop :=
  ∀ x : Fin d → ℤ, 2 ∣ quad B x

/-- The odd rank-1 integral lattice `ℤ` with `B = (1)`. -/
def oddZ1 : Fin 1 → Fin 1 → ℤ := fun _ _ => 1

/-- The indefinite even unimodular hyperbolic plane `II_{1,1}` with `B = [[0, 1], [1, 0]]`. -/
def hyperbolicII11 : Fin 2 → Fin 2 → ℤ := fun i j => if i = j then 0 else 1

end LatticeForms

section BorcherdsCocycle

/-- A `ℤˣ`-valued 2-cocycle `ε` on `ℤ^d` with commutator `(-1)^{B(x, y)}` for a lattice VOA. -/
structure CommutatorCocycle {d : ℕ} (B : Fin d → Fin d → ℤ) where
  /-- Underlying map `ℤ^d × ℤ^d → {±1}`. -/
  toFun : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ
  /-- 2-cocycle identity. -/
  cocycle : ∀ x y z, toFun x y * toFun (x + y) z = toFun x (y + z) * toFun y z
  /-- Commutator identity `ε(x, y) ε(y, x)⁻¹ = (-1)^{B(x, y)}`. -/
  comm : ∀ x y, toFun x y * (toFun y x)⁻¹ = (-1 : ℤˣ) ^ (bilin B x y)

/-- Two commutator 2-cocycles are cohomologous via a coboundary `η : ℤ^d → {±1}`. -/
def AreCohomologous {d : ℕ} {B : Fin d → Fin d → ℤ}
    (ε₁ ε₂ : CommutatorCocycle B) : Prop :=
  ∃ η : (Fin d → ℤ) → ℤˣ, ∀ x y,
    ε₂.toFun x y = η x * η y * (η (x + y))⁻¹ * ε₁.toFun x y

end BorcherdsCocycle

section Rank16Lattices

/-- Membership predicate for `2 · E₈ ⊂ ℤ^8`: all coordinates have the same parity and sum `≡ 0 (mod 4)`. -/
def IsInE8 (v : Fin 8 → ℤ) : Prop :=
  (∀ i : Fin 8, v i % 2 = v 0 % 2) ∧ (∑ i : Fin 8, v i) % 4 = 0

/-- Membership predicate for `2 · D₁₆⁺ ⊂ ℤ^16`: all coordinates have the same parity and sum `≡ 0 (mod 4)`. -/
def IsInD16Plus (v : Fin 16 → ℤ) : Prop :=
  (∀ i : Fin 16, v i % 2 = v 0 % 2) ∧ (∑ i : Fin 16, v i) % 4 = 0

/-- Membership predicate for `2 · (E₈ ⊕ E₈) ⊂ ℤ^8 × ℤ^8`. -/
def IsInE8Sum (v : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : Prop :=
  IsInE8 v.1 ∧ IsInE8 v.2

/-- Standard Euclidean dot product on `ℤ^n`. -/
def dotZ {n : ℕ} (u v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, u i * v i

/-- Scaled inner product on `2 · D₁₆⁺`: `⟨u, v⟩ = (u · v) / 4`. -/
def ipD16Plus (u v : Fin 16 → ℤ) : ℤ :=
  dotZ u v / 4

/-- Scaled inner product on `2 · (E₈ ⊕ E₈)`: `⟨(u₁, u₂), (v₁, v₂)⟩ = (u₁ · v₁ + u₂ · v₂) / 4`. -/
def ipE8Sum (u v : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : ℤ :=
  (dotZ u.1 v.1 + dotZ u.2 v.2) / 4

/-- Root predicate for `D₁₆⁺`: `v ∈ 2 · D₁₆⁺` with `⟨v, v⟩ = 2` (i.e. `v · v = 8`). -/
def IsRootD16Plus (v : Fin 16 → ℤ) : Prop :=
  IsInD16Plus v ∧ dotZ v v = 8

/-- Root predicate for `E₈ ⊕ E₈`: `v ∈ 2 · (E₈ ⊕ E₈)` with `⟨v, v⟩ = 2` (i.e. `v₁ · v₁ + v₂ · v₂ = 8`). -/
def IsRootE8Sum (v : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : Prop :=
  IsInE8Sum v ∧ dotZ v.1 v.1 + dotZ v.2 v.2 = 8

/-- Reachability in the non-orthogonality graph on a root set `R` with inner product `ip`. -/
inductive RootPath {α : Type*} (R : α → Prop) (ip : α → α → ℤ) : α → α → Prop
  | refl {x : α} (hx : R x) : RootPath R ip x x
  | step {x y z : α} (hxy : RootPath R ip x y) (hz : R z) (hne : ip y z ≠ 0) : RootPath R ip x z

/-- An isometry between `2 · (E₈ ⊕ E₈)` and `2 · D₁₆⁺`: a bijection preserving membership and inner product. -/
structure IsIsometryE8SumD16Plus where
  /-- Forward map. -/
  toFun : (Fin 8 → ℤ) × (Fin 8 → ℤ) → (Fin 16 → ℤ)
  /-- Inverse map. -/
  invFun : (Fin 16 → ℤ) → (Fin 8 → ℤ) × (Fin 8 → ℤ)
  /-- Preserves `E₈ ⊕ E₈ → D₁₆⁺`. -/
  map_mem : ∀ v, IsInE8Sum v → IsInD16Plus (toFun v)
  /-- Preserves `D₁₆⁺ → E₈ ⊕ E₈`. -/
  inv_mem : ∀ w, IsInD16Plus w → IsInE8Sum (invFun w)
  /-- Left inverse on `E₈ ⊕ E₈`. -/
  left_inv : ∀ v, IsInE8Sum v → invFun (toFun v) = v
  /-- Right inverse on `D₁₆⁺`. -/
  right_inv : ∀ w, IsInD16Plus w → toFun (invFun w) = w
  /-- Preserves the inner product on `E₈ ⊕ E₈`. -/
  map_ip : ∀ u v, IsInE8Sum u → IsInE8Sum v → ipD16Plus (toFun u) (toFun v) = ipE8Sum u v

end Rank16Lattices

/--
**Main Theorem (`mo-511040`)**:
1. **Evenness Criterion**: For any symmetric integral bilinear form `B` on `ℤ^d`,
   `IsEvenForm B ↔ ∀ i, 2 ∣ B i i`; and the odd lattice `oddZ1` is symmetric and
   positive-definite but fails `IsEvenForm`.
2. **Positive-Definiteness & Finiteness of Energy Shells**:
   - For any symmetric positive-definite integral bilinear form `B` on `ℤ^d`, there exists `C : ℕ`
     such that `(x i)^2 ≤ C * quad B x` for all `x` and `i`, hence for every `N : ℕ` there exists
     `M : ℕ` bounding `|x i| ≤ M` on `{x | quad B x ≤ 2 * N}`.
   - Conversely, the indefinite even lattice `hyperbolicII11` satisfies `IsSymmetric` and
     `IsEvenForm`, yet has infinitely many isotropic vectors (`∀ n : ℤ, quad hyperbolicII11 ![n, 0] = 0`).
3. **Borcherds–FLM 2-Cocycle Existence & Uniqueness**: For every symmetric even integral lattice
   `B` on `ℤ^d`, `CommutatorCocycle B` is nonempty, and any two `ε₁ ε₂ : CommutatorCocycle B`
   satisfy `AreCohomologous ε₁ ε₂`.
4. **`E₈ ⊕ E₈` vs `D₁₆⁺` (Non-Isometry of Positive-Definite Even Rank-16 Lattices)**:
   - Both `E₈ ⊕ E₈` and `D₁₆⁺` are integral (`4 ∣ dot`) and even (`8 ∣ dot v v`).
   - The root graph of `D₁₆⁺` is connected (`∀ r₁ r₂, IsRootD16Plus r₁ → IsRootD16Plus r₂ → RootPath IsRootD16Plus ipD16Plus r₁ r₂`).
   - The root graph of `E₈ ⊕ E₈` is disconnected (`∃ r₁ r₂, IsRootE8Sum r₁ ∧ IsRootE8Sum r₂ ∧ ¬ RootPath IsRootE8Sum ipE8Sum r₁ r₂`).
   - Consequently, `IsEmpty IsIsometryE8SumD16Plus` (no lattice isometry exists between `E₈ ⊕ E₈` and `D₁₆⁺`).
-/
theorem main :
    (∀ {d : ℕ} (B : Fin d → Fin d → ℤ), IsSymmetric B →
      (IsEvenForm B ↔ ∀ i : Fin d, 2 ∣ B i i)) ∧
    (IsSymmetric oddZ1 ∧ IsPosDef oddZ1 ∧ ¬ IsEvenForm oddZ1) ∧
    (∀ {d : ℕ} (B : Fin d → Fin d → ℤ), IsSymmetric B → IsPosDef B →
      (∃ C : ℕ, ∀ (x : Fin d → ℤ) (i : Fin d), (x i) ^ 2 ≤ (C : ℤ) * quad B x) ∧
      (∀ N : ℕ, ∃ M : ℕ, ∀ x : Fin d → ℤ, quad B x ≤ 2 * (N : ℤ) → ∀ i : Fin d, (x i).natAbs ≤ M)) ∧
    (IsSymmetric hyperbolicII11 ∧ IsEvenForm hyperbolicII11 ∧
      ∀ n : ℤ, quad hyperbolicII11 (Fin.cons n (Fin.cons 0 Fin.elim0)) = 0) ∧
    (∀ {d : ℕ} (B : Fin d → Fin d → ℤ), IsSymmetric B → IsEvenForm B →
      Nonempty (CommutatorCocycle B) ∧ ∀ ε₁ ε₂ : CommutatorCocycle B, AreCohomologous ε₁ ε₂) ∧
    ((∀ u v, IsInD16Plus u → IsInD16Plus v → 4 ∣ dotZ u v) ∧
     (∀ v, IsInD16Plus v → 8 ∣ dotZ v v) ∧
     (∀ u v, IsInE8Sum u → IsInE8Sum v → 4 ∣ (dotZ u.1 v.1 + dotZ u.2 v.2)) ∧
     (∀ v, IsInE8Sum v → 8 ∣ (dotZ v.1 v.1 + dotZ v.2 v.2)) ∧
     (∀ r₁ r₂, IsRootD16Plus r₁ → IsRootD16Plus r₂ → RootPath IsRootD16Plus ipD16Plus r₁ r₂) ∧
     (∃ r₁ r₂, IsRootE8Sum r₁ ∧ IsRootE8Sum r₂ ∧ ¬ RootPath IsRootE8Sum ipE8Sum r₁ r₂) ∧
     IsEmpty IsIsometryE8SumD16Plus) := by
  sorry

end OMA.S_mo_511040
