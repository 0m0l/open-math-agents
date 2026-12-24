/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Algebra.Group.Defs

/-!
# `mo-263852`: Dimension of the moduli space of abelian varieties with a prescribed endomorphism algebra

By Albert's classification of division algebras `D` with positive involution over `Q` (with center
`K` of totally real degree `e_0` or CM degree `2 e_0`, and `[D : K] = d^2`) and Shimura's theory
of PEL moduli spaces (1963), an abelian variety of dimension `g >= 1` with an action of an order
of `D` has PEL moduli space of complex dimension determined by the four Albert types:
1. **Type I** (totally real `D = K`, `d = 1`): non-empty iff `e_0 | g`; setting `m = g / e_0`,
   the tangent space is `Sym_m(C)^(e_0)` of dimension `e_0 * m(m + 1) / 2`.
2. **Type II** (totally indefinite quaternion, `d = 2`): non-empty iff `2 e_0 | g`; setting
   `m = g / (2 e_0)`, the tangent space is `Sym_m(C)^(e_0)` of dimension `e_0 * m(m + 1) / 2`.
3. **Type III** (totally definite quaternion, `d = 2`): non-empty iff `2 e_0 | g`; setting
   `m = g / (2 e_0)`, the tangent space is `Alt_m(C)^(e_0)` of dimension `e_0 * m(m - 1) / 2`.
4. **Type IV** (CM division algebra, `d >= 1`): non-empty iff `e_0 d^2 | g`; setting
   `m = g / (e_0 d^2)` and signature `(r_nu, s_nu)` with `r_nu + s_nu = m d` at each pair of
   complex embeddings `nu`, the tangent space is `prod_nu Mat_{r_nu x s_nu}(C)` of dimension
   `sum_nu r_nu s_nu`, bounded sharply by `e_0 * floor((m d)^2 / 4)`.

In all four types, the PEL moduli dimension is bounded above by the Siegel moduli space dimension
`g(g + 1) / 2`, with equality iff `D = Q` (Type I with `e_0 = 1`), and vanishes iff Type III has
`g = 2 e_0` or Type IV has a definite (CM) signature `r_nu = 0` or `s_nu = 0` at every place `nu`.
-/

namespace OMA.S_mo_263852

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Fin n`. -/
def sumFin : ∀ (n : Nat), (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Explicit additive bijection between two additive types (witnessing exact rank/dimension). -/
structure AddBijection (A B : Type) (addA : A → A → A) (addB : B → B → B) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (addA x y) = addB (toFun x) (toFun y)

/-- Type I and Type II PEL tangent space: `e0`-tuples of `m x m` symmetric matrices over `G`. -/
abbrev SymTuple (e0 m : Nat) (G : Type) : Type :=
  { A : Fin e0 → Fin m → Fin m → G // ∀ ν i j, A ν i j = A ν j i }

/-- Pointwise addition on `SymTuple`. -/
def symTupleAdd {e0 m : Nat} {G : Type} [AddCommGroup G]
    (A B : SymTuple e0 m G) : SymTuple e0 m G :=
  ⟨fun ν i j => A.1 ν i j + B.1 ν i j, fun ν i j => by dsimp only; rw [A.2 ν i j, B.2 ν i j]⟩

/-- Type III PEL tangent space: `e0`-tuples of `m x m` skew-symmetric matrices over `G`. -/
abbrev SkewTuple (e0 m : Nat) (G : Type) [AddCommGroup G] : Type :=
  { A : Fin e0 → Fin m → Fin m → G //
    (∀ ν i j, A ν i j = -(A ν j i)) ∧ (∀ ν i, A ν i i = 0) }

/-- Pointwise addition on `SkewTuple`. -/
def skewTupleAdd {e0 m : Nat} {G : Type} [AddCommGroup G]
    (A B : SkewTuple e0 m G) : SkewTuple e0 m G :=
  ⟨fun ν i j => A.1 ν i j + B.1 ν i j,
   ⟨fun ν i j => by dsimp only; rw [A.2.1 ν i j, B.2.1 ν i j, neg_add_rev, add_comm],
    fun ν i => by dsimp only; rw [A.2.2 ν i, B.2.2 ν i, add_zero]⟩⟩

/-- Type IV PEL tangent space: `e0`-tuples of `r ν x s ν` rectangular matrices over `G`. -/
abbrev RectTuple (e0 : Nat) (r s : Fin e0 → Nat) (G : Type) : Type :=
  ∀ ν : Fin e0, Fin (r ν) → Fin (s ν) → G

/-- Pointwise addition on `RectTuple`. -/
def rectTupleAdd {e0 : Nat} {r s : Fin e0 → Nat} {G : Type} [AddCommGroup G]
    (A B : RectTuple e0 r s G) : RectTuple e0 r s G :=
  fun ν i j => A ν i j + B ν i j

/-- Pointwise addition on coordinate space `Fin n -> G`. -/
def vecFunAdd {n : Nat} {G : Type} [AddCommGroup G]
    (u v : Fin n → G) : Fin n → G :=
  fun i => u i + v i

/-- Albert-Shimura PEL classification datum for a division algebra `D` with positive involution. -/
inductive AlbertDatum : Type where
  | typeI (e0 : Nat) : AlbertDatum
  | typeII (e0 : Nat) : AlbertDatum
  | typeIII (e0 : Nat) : AlbertDatum
  | typeIV (e0 d : Nat) (r s : Fin e0 → Nat) : AlbertDatum

/-- Non-emptiness (existence) condition for a PEL moduli space of `g`-dimensional abelian
varieties (`g >= 1`) with Albert-Shimura datum `P`. -/
def pelValid (P : AlbertDatum) (g : Nat) : Prop :=
  1 ≤ g ∧
  match P with
  | .typeI e0 => 1 ≤ e0 ∧ e0 ∣ g
  | .typeII e0 => 1 ≤ e0 ∧ (2 * e0) ∣ g
  | .typeIII e0 => 1 ≤ e0 ∧ (2 * e0) ∣ g
  | .typeIV e0 d r s =>
      1 ≤ e0 ∧ 1 ≤ d ∧ (e0 * d * d) ∣ g ∧
      ∀ ν : Fin e0, r ν + s ν = (g / (e0 * d * d)) * d

/-- Exact complex dimension of the Shimura PEL moduli space for datum `P` in dimension `g`. -/
def pelDim (P : AlbertDatum) (g : Nat) : Nat :=
  match P with
  | .typeI e0 =>
      let m := g / e0
      e0 * (m * (m + 1) / 2)
  | .typeII e0 =>
      let m := g / (2 * e0)
      e0 * (m * (m + 1) / 2)
  | .typeIII e0 =>
      let m := g / (2 * e0)
      e0 * (m * (m - 1) / 2)
  | .typeIV e0 _ r s =>
      sumFin e0 (fun ν => r ν * s ν)

/-- Characterization of rigid (zero-dimensional) PEL moduli spaces. -/
def isRigidDatum (P : AlbertDatum) (g : Nat) : Prop :=
  match P with
  | .typeI _ => False
  | .typeII _ => False
  | .typeIII e0 => g = 2 * e0
  | .typeIV e0 _ r s => ∀ ν : Fin e0, r ν = 0 ∨ s ν = 0

/--
Albert-Shimura dimension theorem for PEL moduli spaces of abelian varieties with prescribed
endomorphism algebra `D`:
1. **Exact Tangent Space Realizations**: For every additive commutative group `G`, the tangent
   spaces of Type I/II (`SymTuple`), Type III (`SkewTuple`), and Type IV (`RectTuple`) admit
   explicit additive bijections with `G^dim` of exact dimensions `e0 * m(m+1)/2`, `e0 * m(m-1)/2`,
   and `sum_nu r_nu s_nu`.
2. **Sharp Type IV Dimension Bound**: For any Type IV parameters `e0 >= 1, d >= 1, m >= 1`
   (`g = e0 * d^2 * m`), every valid signature `(r, s)` with `r_nu + s_nu = m * d` satisfies
   `pelDim (.typeIV e0 d r s) g <= e0 * ((m * d)^2 / 4)`, and this bound is attained by a
   balanced signature.
3. **Universal Siegel Bound & Rigid Classification**: For every valid PEL datum `P` in dimension
   `g >= 1`:
   - `pelDim P g <= g * (g + 1) / 2`, with equality iff `P = .typeI 1` (`D = Q`, full Siegel
     space `A_g`);
   - `pelDim P g = 0` iff `isRigidDatum P g` (Type III with `g = 2 e0`, or Type IV with definite
     CM signature).
-/
theorem main :
    (∀ (e0 m : Nat) (G : Type) [AddCommGroup G],
      Nonempty (AddBijection (SymTuple e0 m G) (Fin (e0 * (m * (m + 1) / 2)) → G)
        symTupleAdd vecFunAdd)) ∧
    (∀ (e0 m : Nat) (G : Type) [AddCommGroup G],
      Nonempty (AddBijection (SkewTuple e0 m G) (Fin (e0 * (m * (m - 1) / 2)) → G)
        skewTupleAdd vecFunAdd)) ∧
    (∀ (e0 : Nat) (r s : Fin e0 → Nat) (G : Type) [AddCommGroup G],
      Nonempty (AddBijection (RectTuple e0 r s G) (Fin (sumFin e0 (fun ν => r ν * s ν)) → G)
        rectTupleAdd vecFunAdd)) ∧
    (∀ (e0 d m : Nat), 1 ≤ e0 → 1 ≤ d → 1 ≤ m →
      let g := e0 * d * d * m
      (∀ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) →
        pelDim (.typeIV e0 d r s) g ≤ e0 * ((m * d) * (m * d) / 4)) ∧
      (∃ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) ∧
        pelDim (.typeIV e0 d r s) g = e0 * ((m * d) * (m * d) / 4))) ∧
    (∀ (P : AlbertDatum) (g : Nat), pelValid P g →
      pelDim P g ≤ g * (g + 1) / 2 ∧
      (pelDim P g = g * (g + 1) / 2 ↔ P = .typeI 1) ∧
      (pelDim P g = 0 ↔ isRigidDatum P g)) := by
  sorry

end OMA.S_mo_263852
