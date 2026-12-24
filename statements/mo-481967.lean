/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Logic.Basic

/-!
# Signature vs. Commensurability with Non-Orientable Orbifolds (`mo-481967`)

Formalizes the relationship between vanishing signature and commensurability with non-orientable
orbifolds for closed oriented `4n`-manifolds (answering MathOverflow 481967):

1. **First-Principles Sylvester Inertia Obstruction**: For any diagonalized symmetric bilinear
   intersection form `d : Fin m → Int` and any injective `Int`-linear orientation-reversing
   isometry `T` (`Q_d(T v) = -Q_d(v)`), the signature `σ(d) = posCount d - negCount d` must
   vanish (`σ(d) = 0`).
2. **Commensurability and Multiplicative Chiral Invariants in Dimension 8**: For closed oriented
   `8`-manifolds with Hirzebruch signature data `(p₁², p₂, σ)` satisfying `45 * σ = 7 * p₂ - p₁²`,
   finite oriented coverings multiply `(p₁², p₂, σ)` by the positive covering degree `deg > 0`,
   and orientation reversal negates `(p₁², p₂, σ)`. Consequently:
   - Commensurability preserves the vanishing of `σ`, `p₁²`, and `p₂`.
   - Any `8`-manifold commensurable with a non-orientable orbifold (i.e., sharing a finite cover
     that admits an orientation-reversing deck involution) must satisfy `σ = 0`, `p₁² = 0`, and
     `p₂ = 0`.
3. **Explicit Counterexample (`ℂP⁴ # -(ℂP² × ℂP²)`)**: The connected sum
   `M = ℂP⁴ # -(ℂP² × ℂP²)` satisfies Hirzebruch's signature relation with `σ(M) = 0`, yet has
   nonzero Pontryagin numbers `p₁²(M) = 7` and `p₂(M) = 1`. Therefore `M` has vanishing signature
   but cannot be commensurable with any non-orientable orbifold. More generally, every Hirzebruch
   triple `(7b, b, 0)` with `b ≠ 0` has `σ = 0` and is incommensurable with every non-orientable
   orbifold.
-/

namespace OMA.S_mo_481967

/-- Finite sum of an `Int`-valued function over `Fin m`. -/
def finSum : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

/-- Quadratic form associated to a diagonal symmetric bilinear form `d : Fin m → Int`. -/
def quadForm {m : Nat} (d : Fin m → Int) (v : Fin m → Int) : Int :=
  finSum fun i => d i * (v i * v i)

/-- Count of indices `i : Fin m` satisfying a decidable predicate `P`. -/
def countFin : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, P => countFin (fun i => P i.castSucc) + if P ⟨_, Nat.lt_succ_self _⟩ then 1 else 0

/-- Number of strictly positive diagonal entries of `d`. -/
def posCount {m : Nat} (d : Fin m → Int) : Nat :=
  countFin fun i => decide (0 < d i)

/-- Number of strictly negative diagonal entries of `d`. -/
def negCount {m : Nat} (d : Fin m → Int) : Nat :=
  countFin fun i => decide (d i < 0)

/-- Signature `σ(d) = posCount d - negCount d` of a diagonalized intersection form. -/
def signature {m : Nat} (d : Fin m → Int) : Int :=
  (posCount d : Int) - (negCount d : Int)

/-- An injective `Int`-linear orientation-reversing isometry of a diagonal quadratic form `d`. -/
structure OriRevIsometry {m : Nat} (d : Fin m → Int) where
  toFun : (Fin m → Int) → (Fin m → Int)
  map_zero : toFun (fun _ => 0) = fun _ => 0
  map_add : ∀ u v i, toFun (fun j => u j + v j) i = toFun u i + toFun v i
  map_smul : ∀ c v i, toFun (fun j => c * v j) i = c * toFun v i
  inj : ∀ v, (∀ i, toFun v i = 0) → ∀ i, v i = 0
  rev_quad : ∀ v, quadForm d (toFun v) = -quadForm d v

/-- Pontryagin and signature data of a closed oriented `8`-manifold satisfying Hirzebruch's
    signature theorem `45 * σ = 7 * p₂ - p₁²`. -/
structure Manifold8Data where
  p1sq : Int
  p2 : Int
  sig : Int
  hirzebruch : 45 * sig = 7 * p2 - p1sq

/-- Orientation reversal of an oriented `8`-manifold. -/
def Manifold8Data.reverse (M : Manifold8Data) : Manifold8Data where
  p1sq := -M.p1sq
  p2 := -M.p2
  sig := -M.sig
  hirzebruch := by
    have h := M.hirzebruch
    omega

/-- Connected sum of two oriented `8`-manifolds. -/
def Manifold8Data.connSum (M N : Manifold8Data) : Manifold8Data where
  p1sq := M.p1sq + N.p1sq
  p2 := M.p2 + N.p2
  sig := M.sig + N.sig
  hirzebruch := by
    have hM := M.hirzebruch
    have hN := N.hirzebruch
    omega

/-- Finite `d`-sheeted oriented covering relation `M' → M` (`d > 0`). -/
def IsFiniteCover (M' M : Manifold8Data) (d : Nat) : Prop :=
  0 < d ∧
    M'.p1sq = (d : Int) * M.p1sq ∧
    M'.p2 = (d : Int) * M.p2 ∧
    M'.sig = (d : Int) * M.sig

/-- Two oriented `8`-manifolds are commensurable if they share a common finite oriented cover. -/
def IsCommensurable (M₁ M₂ : Manifold8Data) : Prop :=
  ∃ (M' : Manifold8Data) (d₁ d₂ : Nat), IsFiniteCover M' M₁ d₁ ∧ IsFiniteCover M' M₂ d₂

/-- An oriented `8`-manifold `M` is commensurable with a non-orientable orbifold if it admits
    a finite oriented cover `M'` that is self-isomorphic to its orientation reversal `M'.reverse`
    (induced by an orientation-reversing deck transformation of the cover over the orbifold). -/
def IsCommensurableWithNonOrientable (M : Manifold8Data) : Prop :=
  ∃ (M' : Manifold8Data) (d : Nat), IsFiniteCover M' M d ∧ M' = M'.reverse

/-- Pontryagin and signature data of `ℂP⁴`: `p₁² = 25`, `p₂ = 10`, `σ = 1`. -/
def cp4Data : Manifold8Data where
  p1sq := 25
  p2 := 10
  sig := 1
  hirzebruch := by decide

/-- Pontryagin and signature data of `ℂP² × ℂP²`: `p₁² = 18`, `p₂ = 9`, `σ = 1`. -/
def cp2ProdData : Manifold8Data where
  p1sq := 18
  p2 := 9
  sig := 1
  hirzebruch := by decide

/-- Main theorem answering MathOverflow 481967 on signature vs. commensurability:
    (1) Any diagonalized intersection form admitting an orientation-reversing isometry has
        vanishing signature `σ(d) = 0`;
    (2) Commensurability preserves vanishing of `σ`, `p₁²`, and `p₂`, and commensurability with
        any non-orientable orbifold forces `σ = 0 ∧ p₁² = 0 ∧ p₂ = 0`;
    (3) The explicit `8`-manifold `M = ℂP⁴ # -(ℂP² × ℂP²)` has `σ(M) = 0` yet is not
        commensurable with any non-orientable orbifold; more generally, every Hirzebruch
        `8`-manifold with `σ = 0` and `p₂ ≠ 0` is incommensurable with every non-orientable
        orbifold. -/
theorem main :
    (∀ (m : Nat) (d : Fin m → Int), Nonempty (OriRevIsometry d) → signature d = 0) ∧
    ((∀ M₁ M₂ : Manifold8Data, IsCommensurable M₁ M₂ →
        (M₁.sig = 0 ↔ M₂.sig = 0) ∧
        (M₁.p1sq = 0 ↔ M₂.p1sq = 0) ∧
        (M₁.p2 = 0 ↔ M₂.p2 = 0)) ∧
      (∀ M : Manifold8Data, IsCommensurableWithNonOrientable M →
        M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0)) ∧
    ((let M := cp4Data.connSum cp2ProdData.reverse
      M.sig = 0 ∧ M.p1sq = 7 ∧ M.p2 = 1 ∧ ¬ IsCommensurableWithNonOrientable M) ∧
      (∀ M : Manifold8Data, M.sig = 0 → M.p2 ≠ 0 → ¬ IsCommensurableWithNonOrientable M)) := by
  sorry

end OMA.S_mo_481967
