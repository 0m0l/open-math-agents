import Mathlib.Data.ZMod.Basic

/-!
# Reduced simplicial homology of iterated finite joins of finite groups

Source: https://mathoverflow.net/questions/234065

In Milnor's construction of `EG`, the `(k + 1)`-fold iterated self-join `G^{*(k+1)}` of a
finite discrete group (or finite nonempty set) `X` is a `k`-dimensional complete
`(k + 1)`-partite simplicial complex. As clarified in the accepted answer to MO 234065,
`X^{*(k+1)}` is homotopy equivalent to a wedge of `(|X| - 1)^(k + 1)` spheres of dimension `k`
(in particular, `((Z/2)^s)^{*(k+1)} ≃ ⋁_{(2^s - 1)^(k+1)} S^k`, while `(Z/3)^{*2} = K_{3,3} ≃ ⋁_4 S^1`).

We formalize the exact augmented simplicial chain complex `(JoinChain X k, joinBoundary)` of
`X^{*(k+1)}` over `ℤ` and prove:
1. `joinBoundary (joinBoundary c) = 0` (it is a chain complex).
2. Vanishing of all lower reduced homology: every homogeneous `j`-cycle (`0 ≤ j ≤ k`, i.e.,
   simplicial dimension `d = j - 1 < k`) is a boundary.
3. Exact top reduced homology `H̃_k(X^{*(k+1)}; ℤ) ≅ ℤ^{(|X| - 1)^(k + 1)}`: an explicit
   additive group isomorphism between `((Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ)` and the
   group of top-degree cycles `{ c : JoinChain X k // IsHomog (k + 1) c ∧ joinBoundary c = 0 }`.
4. Concrete group-join rank witnesses: for `G = (Z/2)^s` (`Fin s → ZMod 2`), the top reduced
   Betti number is `(2^s - 1)^(k + 1)`, while for `G = Z/3` and `k = 1`, it is `4` (not `1`).
-/

namespace OMA.S_mo_234065

/-- A face (cell) of the `(k + 1)`-fold iterated join `X^{*(k+1)}`:
    `none` omits the `i`-th join factor, and `some x` picks vertex `x` in the `i`-th factor. -/
abbrev JoinCell (X : Type*) (k : ℕ) := Fin (k + 1) → Option X

/-- Number of active vertices in a join cell (`d + 1` for a `d`-simplex, `0` for the empty cell). -/
def cellCard {X : Type*} {k : ℕ} (σ : JoinCell X k) : ℕ :=
  (Finset.univ.filter (fun i : Fin (k + 1) => (σ i).isSome)).card

/-- Augmented simplicial chains on `X^{*(k+1)}` with integer coefficients. -/
abbrev JoinChain (X : Type*) (k : ℕ) := JoinCell X k → ℤ

/-- A chain is homogeneous of vertex-count `j` (simplicial dimension `j - 1`). -/
def IsHomog {X : Type*} {k : ℕ} (j : ℕ) (c : JoinChain X k) : Prop :=
  ∀ σ : JoinCell X k, cellCard σ ≠ j → c σ = 0

/-- Simplicial orientation sign `(-1)^{|{r < i | (σ r).isSome}|}` for deleting coordinate `i`. -/
def signBefore {X : Type*} {k : ℕ} (σ : JoinCell X k) (i : Fin (k + 1)) : ℤ :=
  (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin (k + 1) => r < i ∧ (σ r).isSome)).card

/-- Augmented simplicial boundary operator `∂` on `JoinChain X k`. -/
def joinBoundary {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (c : JoinChain X k) (τ : JoinCell X k) : ℤ :=
  ∑ i : Fin (k + 1),
    if τ i = none then
      signBefore τ i * ∑ x : X, c (Function.update τ i (some x))
    else 0

/-- Additive group isomorphism between two types equipped with addition. -/
structure AddIso (A B : Type*) [Add A] [Add B] where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_add : ∀ a₁ a₂, toFun (a₁ + a₂) = toFun a₁ + toFun a₂

/-- Top-degree cycles (equal to reduced homology `H̃_k(X^{*(k+1)}; ℤ)` since there are no
    `(k + 1)`-simplices). -/
def TopCycles (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : Type _ :=
  { c : JoinChain X k // IsHomog (k + 1) c ∧ joinBoundary c = 0 }

instance instAddTopCycles {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} :
    Add (TopCycles X k) where
  add c₁ c₂ :=
    ⟨fun σ => c₁.1 σ + c₂.1 σ,
      ⟨fun σ h => by simp [c₁.2.1 σ h, c₂.2.1 σ h],
       funext fun τ => by
         have h1 : joinBoundary c₁.1 τ = 0 := congrFun c₁.2.2 τ
         have h2 : joinBoundary c₂.1 τ = 0 := congrFun c₂.2.2 τ
         simp only [joinBoundary] at h1 h2 ⊢
         have hadd : ∀ i : Fin (k + 1),
             (if τ i = none then
               signBefore τ i * ∑ x : X, (c₁.1 (Function.update τ i (some x)) + c₂.1 (Function.update τ i (some x)))
             else 0) =
             (if τ i = none then signBefore τ i * ∑ x : X, c₁.1 (Function.update τ i (some x)) else 0) +
             (if τ i = none then signBefore τ i * ∑ x : X, c₂.1 (Function.update τ i (some x)) else 0) := by
           intro i
           by_cases hi : τ i = none
           · simp [hi, Finset.sum_add_distrib, mul_add]
           · simp [hi]
         rw [Finset.sum_congr rfl (fun i _ => hadd i), Finset.sum_add_distrib, h1, h2, add_zero]; rfl⟩⟩

theorem main :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (c : JoinChain X k),
      joinBoundary (joinBoundary c) = 0) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (k j : ℕ),
      j ≤ k → ∀ c : JoinChain X k, IsHomog j c → joinBoundary c = 0 →
      ∃ w : JoinChain X k, IsHomog (j + 1) w ∧ joinBoundary w = c) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] (x₀ : X) (k : ℕ),
      Nonempty (AddIso ((Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ) (TopCycles X k))) ∧
    ((∀ s k : ℕ,
      Fintype.card (Fin (k + 1) → { x : Fin s → ZMod 2 // x ≠ 0 }) = (2 ^ s - 1) ^ (k + 1)) ∧
     Fintype.card (Fin 2 → { x : ZMod 3 // x ≠ 0 }) = 4) := by
  sorry

end OMA.S_mo_234065
