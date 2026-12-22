import Mathlib

/-!
# Intermediate compact groups between local unitaries and full unitaries

Source: https://mathoverflow.net/questions/158540
Credit: @kent234535

Setup of the source (for `p = 3` tensor factors). Consider the group of local unitary
operators `U(d₁) ⊗ U(d₂) ⊗ U(d₃)` acting on `ℂ^{d₁} ⊗ ℂ^{d₂} ⊗ ℂ^{d₃}`.
The source asks whether every compact group `G` of operators between
`U(d₁) ⊗ U(d₂) ⊗ U(d₃)` and `U(d₁ d₂ d₃)` must be one of the "obvious" groups formed
by grouping tensor factors into larger unitary groups and optionally adjoining swap
operators between factors of matching dimension:
- `U(d₁ d₂ d₃)`;
- `U(d₁ d₂) ⊗ U(d₃)` (and with the `(12) ↔ 3` swap if `d₁ d₂ = d₃`);
- `U(d₁) ⊗ U(d₂ d₃)` (and with the `1 ↔ (23)` swap if `d₂ d₃ = d₁`);
- `U(d₁ d₃) ⊗ U(d₂)` (and with the `(13) ↔ 2` swap if `d₁ d₃ = d₂`);
- `U(d₁) ⊗ U(d₂) ⊗ U(d₃)` extended by any subset of valid single-factor swaps.

We formalize the `p = 3` case of this question on `ℂ^{d₁} ⊗ ℂ^{d₂} ⊗ ℂ^{d₃}`, indexed
by `Fin d₁ × Fin d₂ × Fin d₃`.
-/

namespace OMA.S_mo_158540

/-- Tensor product of three matrices acting on `Fin d₁ × Fin d₂ × Fin d₃`. -/
def prod3 {d₁ d₂ d₃ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (U₃ : Matrix (Fin d₃) (Fin d₃) ℂ) :
    Matrix (Fin d₁ × Fin d₂ × Fin d₃) (Fin d₁ × Fin d₂ × Fin d₃) ℂ :=
  fun x y => U₁ x.1 y.1 * U₂ x.2.1 y.2.1 * U₃ x.2.2 y.2.2

/-- Tensor product grouping factors 1 and 2 together against factor 3. -/
def prod12_3 {d₁ d₂ d₃ : ℕ}
    (W : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
    (U₃ : Matrix (Fin d₃) (Fin d₃) ℂ) :
    Matrix (Fin d₁ × Fin d₂ × Fin d₃) (Fin d₁ × Fin d₂ × Fin d₃) ℂ :=
  fun x y => W (x.1, x.2.1) (y.1, y.2.1) * U₃ x.2.2 y.2.2

/-- Tensor product grouping factors 2 and 3 together against factor 1. -/
def prod1_23 {d₁ d₂ d₃ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (W : Matrix (Fin d₂ × Fin d₃) (Fin d₂ × Fin d₃) ℂ) :
    Matrix (Fin d₁ × Fin d₂ × Fin d₃) (Fin d₁ × Fin d₂ × Fin d₃) ℂ :=
  fun x y => U₁ x.1 y.1 * W x.2 y.2

/-- Tensor product grouping factors 1 and 3 together against factor 2. -/
def prod13_2 {d₁ d₂ d₃ : ℕ}
    (W : Matrix (Fin d₁ × Fin d₃) (Fin d₁ × Fin d₃) ℂ)
    (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin d₁ × Fin d₂ × Fin d₃) (Fin d₁ × Fin d₂ × Fin d₃) ℂ :=
  fun x y => W (x.1, x.2.2) (y.1, y.2.2) * U₂ x.2.1 y.2.1

/-- Set of local unitary operators `U(d₁) ⊗ U(d₂) ⊗ U(d₃)` inside `U(d₁ d₂ d₃)`. -/
def localUnitarySet (d₁ d₂ d₃ : ℕ) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | ∃ (U₁ : Matrix.unitaryGroup (Fin d₁) ℂ)
          (U₂ : Matrix.unitaryGroup (Fin d₂) ℂ)
          (U₃ : Matrix.unitaryGroup (Fin d₃) ℂ),
        M.1 = prod3 U₁.1 U₂.1 U₃.1 }

/-- Set of operators `U(d₁ d₂) ⊗ U(d₃)`. -/
def group12_3Set (d₁ d₂ d₃ : ℕ) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | ∃ (W : Matrix.unitaryGroup (Fin d₁ × Fin d₂) ℂ)
          (U₃ : Matrix.unitaryGroup (Fin d₃) ℂ),
        M.1 = prod12_3 W.1 U₃.1 }

/-- Set of operators `U(d₁) ⊗ U(d₂ d₃)`. -/
def group1_23Set (d₁ d₂ d₃ : ℕ) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | ∃ (U₁ : Matrix.unitaryGroup (Fin d₁) ℂ)
          (W : Matrix.unitaryGroup (Fin d₂ × Fin d₃) ℂ),
        M.1 = prod1_23 U₁.1 W.1 }

/-- Set of operators `U(d₁ d₃) ⊗ U(d₂)`. -/
def group13_2Set (d₁ d₂ d₃ : ℕ) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | ∃ (W : Matrix.unitaryGroup (Fin d₁ × Fin d₃) ℂ)
          (U₂ : Matrix.unitaryGroup (Fin d₂) ℂ),
        M.1 = prod13_2 W.1 U₂.1 }

/-- Permutation matrix on `Fin d₁ × Fin d₂ × Fin d₃` induced by an equivalence. -/
def permMatrix {d₁ d₂ d₃ : ℕ}
    (e : (Fin d₁ × Fin d₂ × Fin d₃) ≃ (Fin d₁ × Fin d₂ × Fin d₃)) :
    Matrix (Fin d₁ × Fin d₂ × Fin d₃) (Fin d₁ × Fin d₂ × Fin d₃) ℂ :=
  fun x y => if y = e x then 1 else 0

/-- Swap between tensor factors 1 and 2 when `d₁ = d₂`. -/
def swap12 {d₁ d₂ d₃ : ℕ} (h : d₁ = d₂) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | M.1 = permMatrix
      { toFun := fun x => (Fin.cast h.symm x.2.1, Fin.cast h x.1, x.2.2)
        invFun := fun x => (Fin.cast h.symm x.2.1, Fin.cast h x.1, x.2.2)
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp } }

/-- Swap between tensor factors 2 and 3 when `d₂ = d₃`. -/
def swap23 {d₁ d₂ d₃ : ℕ} (h : d₂ = d₃) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | M.1 = permMatrix
      { toFun := fun x => (x.1, Fin.cast h.symm x.2.2, Fin.cast h x.2.1)
        invFun := fun x => (x.1, Fin.cast h.symm x.2.2, Fin.cast h x.2.1)
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp } }

/-- Swap between tensor factors 1 and 3 when `d₁ = d₃`. -/
def swap13 {d₁ d₂ d₃ : ℕ} (h : d₁ = d₃) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  { M | M.1 = permMatrix
      { toFun := fun x => (Fin.cast h.symm x.2.2, x.2.1, Fin.cast h x.1)
        invFun := fun x => (Fin.cast h.symm x.2.2, x.2.1, Fin.cast h x.1)
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp } }

/-- Swap between `(1, 2)` and `3` when `d₁ * d₂ = d₃`. -/
def swap12_3 {d₁ d₂ d₃ : ℕ} (h : d₁ * d₂ = d₃) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  let e12 : (Fin d₁ × Fin d₂) ≃ Fin d₃ := finProdFinEquiv.trans (finCongr h)
  { M | M.1 = permMatrix
      { toFun := fun x =>
          let p := e12.symm x.2.2
          (p.1, p.2, e12 (x.1, x.2.1))
        invFun := fun x =>
          let p := e12.symm x.2.2
          (p.1, p.2, e12 (x.1, x.2.1))
        left_inv := fun ⟨a, b, c⟩ => by simp
        right_inv := fun ⟨a, b, c⟩ => by simp } }

/-- Swap between `1` and `(2, 3)` when `d₂ * d₃ = d₁`. -/
def swap1_23 {d₁ d₂ d₃ : ℕ} (h : d₂ * d₃ = d₁) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  let e23 : (Fin d₂ × Fin d₃) ≃ Fin d₁ := finProdFinEquiv.trans (finCongr h)
  { M | M.1 = permMatrix
      { toFun := fun x =>
          let p := e23.symm x.1
          (e23 x.2, p.1, p.2)
        invFun := fun x =>
          let p := e23.symm x.1
          (e23 x.2, p.1, p.2)
        left_inv := fun ⟨a, b, c⟩ => by simp
        right_inv := fun ⟨a, b, c⟩ => by simp } }

/-- Swap between `(1, 3)` and `2` when `d₁ * d₃ = d₂`. -/
def swap13_2 {d₁ d₂ d₃ : ℕ} (h : d₁ * d₃ = d₂) :
    Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ) :=
  let e13 : (Fin d₁ × Fin d₃) ≃ Fin d₂ := finProdFinEquiv.trans (finCongr h)
  { M | M.1 = permMatrix
      { toFun := fun x =>
          let p := e13.symm x.2.1
          (p.1, e13 (x.1, x.2.2), p.2)
        invFun := fun x =>
          let p := e13.symm x.2.1
          (p.1, e13 (x.1, x.2.2), p.2)
        left_inv := fun ⟨a, b, c⟩ => by simp
        right_inv := fun ⟨a, b, c⟩ => by simp } }

/-- The set of all "obvious" compact subgroups between `U(d₁) ⊗ U(d₂) ⊗ U(d₃)` and
`U(d₁ d₂ d₃)` listed in the source for `p = 3`. -/
def IsObviousGroup {d₁ d₂ d₃ : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ)) : Prop :=
  G = ⊤ ∨
  G = Subgroup.closure (group12_3Set d₁ d₂ d₃) ∨
  (∃ h : d₁ * d₂ = d₃, G = Subgroup.closure (group12_3Set d₁ d₂ d₃ ∪ swap12_3 h)) ∨
  G = Subgroup.closure (group1_23Set d₁ d₂ d₃) ∨
  (∃ h : d₂ * d₃ = d₁, G = Subgroup.closure (group1_23Set d₁ d₂ d₃ ∪ swap1_23 h)) ∨
  G = Subgroup.closure (group13_2Set d₁ d₂ d₃) ∨
  (∃ h : d₁ * d₃ = d₂, G = Subgroup.closure (group13_2Set d₁ d₂ d₃ ∪ swap13_2 h)) ∨
  (∃ S : Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ),
    S ⊆ (if h : d₁ = d₂ then swap12 h else ∅) ∪
        (if h : d₂ = d₃ then swap23 h else ∅) ∪
        (if h : d₁ = d₃ then swap13 h else ∅) ∧
    G = Subgroup.closure (localUnitarySet d₁ d₂ d₃ ∪ S))

/-- The `p = 3` case of the source's question: is every compact group `G` containing
`U(d₁) ⊗ U(d₂) ⊗ U(d₃)` inside `U(d₁ d₂ d₃)` one of the obvious groups? -/
theorem main :
    ∀ d₁ d₂ d₃ : ℕ, 0 < d₁ → 0 < d₂ → 0 < d₃ →
      ∀ G : Subgroup (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ),
        IsCompact (Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ))) →
        localUnitarySet d₁ d₂ d₃ ⊆ (G : Set (Matrix.unitaryGroup (Fin d₁ × Fin d₂ × Fin d₃) ℂ)) →
        IsObviousGroup G := by
  sorry

end OMA.S_mo_158540
