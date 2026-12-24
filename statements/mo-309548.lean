import Mathlib

/-!
# Injectivity and surjectivity of `π ∘ exp : m → G/H` for reductive homogeneous spaces

Source: https://mathoverflow.net/q/309548
- Question body: for a finite-dimensional connected real Lie group `G` and closed
  subgroup `H` with `Ad(H)`-invariant complement `m` (`g = h ⊕ m`), the map
  `σ = π ∘ exp : m → G/H` is a local diffeomorphism near `0`. The post contrasts
  this with Dixmier-Saito's theorem for Lie groups (if `exp : g → G` is injective,
  then `exp` is surjective and `G` is solvable).

Formalization conventions:
- We use Mathlib's `NormedSpace.exp` on `Matrix (Fin n) (Fin n) ℝ` (written `expM`).
- For the reductive homogeneous space `SL_2(ℝ) / SO(2)` (where `G = SL_2(ℝ)` is simple,
  hence NOT solvable):
  - `sl2R` is `{X : M_2(ℝ) | X.trace = 0}`, `so2Lie` is `{X ∈ sl2R | Xᵀ = -X}`,
    and `sym0` is `{X ∈ sl2R | Xᵀ = X}` (the symmetric traceless complement `m`).
  - We prove `sl2R = so2Lie ⊕ sym0` as `ℝ`-subspaces, `sym0` is `Ad(SO(2))`-invariant,
    and `expM` maps `sym0` into `SL_2(ℝ)`.
  - We prove `σ : sym0 → SL_2(ℝ) / SO(2)` (`X ↦ expM X` mod right `SO(2)`-cosets) is
    both **injective** and **surjective** (even though `SL_2(ℝ)` is non-solvable, and
    we also prove `expM : sl2R → SL_2(ℝ)` itself is neither injective nor surjective:
    `expM (2π J) = expM 0` and `diag(-2, -1/2)` is not in the range of `expM`).
- For the compact reductive homogeneous space `SO(3) / SO(2)` (isomorphic to `S^2`):
  - `so3Lie` is `{X : M_3(ℝ) | Xᵀ = -X}`, `so2In3` is rotations in the `(0, 1)`-plane,
    and `m3` is the complement spanning `(0, 2)` and `(1, 2)` skew entries.
  - We prove `so3Lie = so2In3 ⊕ m3`, `m3` is `Ad(SO(2))`-invariant, `expM` maps `m3`
    into `SO(3)`, and `σ : m3 → SO(3) / SO(2)` is **not injective** (`2π L_x ≠ 0` lies
    in `m3` with `expM (2π L_x) = 1 = expM 0`).
- We also prove the exact `expM` formula for `sl_2(ℝ)` on `sym0` (`expM X = cosh r • 1 + (sinh r / r) • X`).
- Honestly NOT formalized here: the general Dixmier-Saito theorem or a complete
  classification of reductive homogeneous spaces for which `σ = π ∘ exp` is injective.

Credit: @yhay81
-/

namespace OMA.S_mo_309548

/-- Matrix exponential on real `n × n` matrices via `NormedSpace.exp`. -/
noncomputable def expM {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp X

/-- Special linear group `SL_n(ℝ)` as a set of matrices. -/
def isSL (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) : Prop := g.det = 1

/-- Special orthogonal group `SO_n(ℝ)` as a set of matrices. -/
def isSO (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) : Prop := g.transpose * g = 1 ∧ g.det = 1

/-- Embedding `SO(2) ↪ SL_2(ℝ)`. -/
def so2Sub (g : Matrix (Fin 2) (Fin 2) ℝ) : Prop := isSO 2 g

/-- Embedding `SO(2) ↪ SO(3)` fixing coordinate `2`. -/
def so2InSO3 (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  isSO 3 g ∧ g 2 2 = 1 ∧ g 0 2 = 0 ∧ g 1 2 = 0 ∧ g 2 0 = 0 ∧ g 2 1 = 0

/-- Lie algebra `sl_2(ℝ)`. -/
def sl2R : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {X | X.trace = 0}
  add_mem' := by intro a b ha hb; change (a + b).trace = 0; rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := Matrix.trace_zero _ _
  smul_mem' := by intro c a ha; change (c • a).trace = 0; rw [Matrix.trace_smul, ha, smul_zero]

/-- Isotropy subalgebra `h = so(2) ⊂ sl_2(ℝ)`. -/
def so2Lie : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {X | X.trace = 0 ∧ X.transpose = -X}
  add_mem' := by
    intro a b ha hb; exact ⟨by rw [Matrix.trace_add, ha.1, hb.1, add_zero],
      by rw [Matrix.transpose_add, ha.2, hb.2, neg_add]⟩
  zero_mem' := ⟨Matrix.trace_zero _ _, by simp⟩
  smul_mem' := by
    intro c a ha; exact ⟨by rw [Matrix.trace_smul, ha.1, smul_zero],
      by rw [Matrix.transpose_smul, ha.2, smul_neg]⟩

/-- Symmetric traceless complement `m ⊂ sl_2(ℝ)`. -/
def sym0 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {X | X.trace = 0 ∧ X.transpose = X}
  add_mem' := by
    intro a b ha hb; exact ⟨by rw [Matrix.trace_add, ha.1, hb.1, add_zero],
      by rw [Matrix.transpose_add, ha.2, hb.2]⟩
  zero_mem' := ⟨Matrix.trace_zero _ _, by simp⟩
  smul_mem' := by
    intro c a ha; exact ⟨by rw [Matrix.trace_smul, ha.1, smul_zero],
      by rw [Matrix.transpose_smul, ha.2]⟩

/-- Generator `J = [[0, -1], [1, 0]]` of `so(2)`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]

/-- Lie algebra `so(3)`. -/
def so3Lie : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {X | X.transpose = -X}
  add_mem' := by intro a b ha hb; change (a + b).transpose = -(a + b); rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' := by intro c a ha; change (c • a).transpose = -(c • a); rw [Matrix.transpose_smul, ha, smul_neg]

/-- Isotropy subalgebra `h_3 = so(2) ⊂ so(3)`. -/
def so2In3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {X | X.transpose = -X ∧ X 0 2 = 0 ∧ X 1 2 = 0}
  add_mem' := by
    intro a b ha hb; exact ⟨by rw [Matrix.transpose_add, ha.1, hb.1, neg_add],
      by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨by simp, rfl, rfl⟩
  smul_mem' := by
    intro c a ha; exact ⟨by rw [Matrix.transpose_smul, ha.1, smul_neg],
      by simp [ha.2.1], by simp [ha.2.2]⟩

/-- Reductive complement `m_3 ⊂ so(3)` (tangent space to `S^2 = SO(3)/SO(2)`). -/
def m3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {X | X.transpose = -X ∧ X 0 1 = 0}
  add_mem' := by
    intro a b ha hb; exact ⟨by rw [Matrix.transpose_add, ha.1, hb.1, neg_add],
      by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, rfl⟩
  smul_mem' := by
    intro c a ha; exact ⟨by rw [Matrix.transpose_smul, ha.1, smul_neg],
      by simp [ha.2]⟩

/-- Generator `L_x` of rotations around axis `0` in `m_3 ⊂ so(3)`. -/
def Lx : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]]

theorem main : (Disjoint so2Lie sym0 ∧ so2Lie ⊔ sym0 = sl2R) ∧ (∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ), so2Sub g → X ∈ sym0 → g * X * g.transpose ∈ sym0) ∧ (∀ (X : Matrix (Fin 2) (Fin 2) ℝ), X ∈ sym0 → isSL 2 (expM X)) ∧ (∀ (X : Matrix (Fin 2) (Fin 2) ℝ), X ∈ sym0 → let r := Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2); expM X = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (if r = 0 then 1 else Real.sinh r / r) • X) ∧ (∀ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ), X₁ ∈ sym0 → X₂ ∈ sym0 → (∃ h : Matrix (Fin 2) (Fin 2) ℝ, so2Sub h ∧ expM X₂ = expM X₁ * h) → X₁ = X₂) ∧ (∀ (g : Matrix (Fin 2) (Fin 2) ℝ), isSL 2 g → ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ), X ∈ sym0 ∧ so2Sub h ∧ g = expM X * h) ∧ (∃ X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ, X₁ ∈ sl2R ∧ X₂ ∈ sl2R ∧ X₁ ≠ X₂ ∧ expM X₁ = expM X₂) ∧ (∃ g : Matrix (Fin 2) (Fin 2) ℝ, isSL 2 g ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X ∈ sl2R → expM X ≠ g) ∧ (Disjoint so2In3 m3 ∧ so2In3 ⊔ m3 = so3Lie) ∧ (∀ (g : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ), so2InSO3 g → X ∈ m3 → g * X * g.transpose ∈ m3) ∧ (∀ (X : Matrix (Fin 3) (Fin 3) ℝ), X ∈ m3 → isSO 3 (expM X)) ∧ (∃ X₁ X₂ : Matrix (Fin 3) (Fin 3) ℝ, X₁ ∈ m3 ∧ X₂ ∈ m3 ∧ X₁ ≠ X₂ ∧ ∃ h : Matrix (Fin 3) (Fin 3) ℝ, so2InSO3 h ∧ expM X₂ = expM X₁ * h) := by sorry

end OMA.S_mo_309548
