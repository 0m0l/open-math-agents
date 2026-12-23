import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Statement of `arxiv-2510.21499`: Positivity for Certain Weyl Group Representations

Reference: G. Lusztig, "Positivity for certain Weyl group representations",
https://arxiv.org/abs/2510.21499

Let `E` be a finite-dimensional `ZMod 2`-vector space acting on a finite set `X`, and let
`F ≅ ℂ ⊗ K_E(X²)` be Lusztig's convolution algebra (§1.2–1.3) whose canonical basis consists of
irreducible `E`-equivariant vector bundles `[O]_ε` on `X²`. For classical Weyl groups (types
`B, C, D`), the two-sided cell summands `J_c` of the asymptotic Iwahori-Hecke algebra are
isomorphic to `F`, and a `W`-module in `Mod_c(W)` is positive if the basis `[O]_ε` acts by
matrices with entries in `ℝ_{≥ 0}`.

Our main theorem formalizes all seven pillars of Lusztig's paper (§§1–7):
1. (§1.2–1.3) Associativity and unitality of the convolution algebra `(F, ⋆, 1_F)`.
2. (§1.4–2.2, Theorem 1.6) Orbit-size formula `|M| = |E|·|C|/|U_{BCD}|` and positivity of
   Lusztig's left ideals `[[Co]]`: every basis element `[O']_ε` acts on the basis `B_{Co}` with
   non-negative integer (hence `ℝ_{≥ 0}`) matrix entries.
3. (§3, Theorem 3.2 & Corollary 3.3) Exact trace formula for `[O']_ε` on `[[Co]]` and
   independence of the character of `[[Co]]` from the choice of `(C, D, o)` with fixed
   `M = C ∩ D` and `P = C + D`.
4. (§4.1–4.2) Semisimple orbit-convolution algebras `F̄^e` and the explicit Fourier algebra
   isomorphism `τ : F ≃ ∏_{e ∈ E} F̄^e`.
5. (§4.3–4.6, Proposition 4.5 & Corollary 4.6) Two-sided ideal decomposition
   `F̄^e = ⨁_{e* ∈ E*} F̄^{e,e*}`, orthogonal central idempotent projections `π_{e*}`, trace
   formula on `F̄^{e,e*}`, and the square dimension formula `dim F̄^{e,e*} = (∑ |X̄_A|)²`.
6. (§5–6, Proposition 5.2, Theorem 5.3, Theorem 6.2 & §6.4–6.6) Center characterization
   `dim(z̄^e ∩ F̄^{e,e*}) = 1` (simplicity of `F̄^{e,e*}`), multiplicity-free simple decomposition
   `(M, P) ≅ ⨁_{(e,e*) ∈ M × P^⊥} ((e, e*))`, dimension formula, special simple `(0, E)`, and
   submodule monotonicity.
7. (§6.7 & §7) Quotient realization of every simple `((e, e*))` via `(M_e, P_{e*})`, complete
   classical Weyl group `W(B_2)` middle two-sided cell realization (`2² + 1² + 1² = 6`, special
   vs. left-cell positive modules), and a rank-2 strictly interpolating positive module.
-/

namespace OMA.S_arxiv_2510_21499

/-- The stabilizer subspace `A_x = {e ∈ E | e +ᵥ x = x}` of `x ∈ X` (Lusztig §1.1). -/
def stab (E : Type*) {X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (x : X) : Submodule (ZMod 2) E where
  carrier := {e : E | e +ᵥ x = x}
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ x = x
    rw [add_vadd, hb, ha]
  zero_mem' := zero_vadd E x
  smul_mem' c {a} ha := by
    change (c • a) +ᵥ x = x
    have hc : c = 0 ∨ c = 1 := by
      have hlt : c.val < 2 := ZMod.val_lt c
      have h01 : c.val = 0 ∨ c.val = 1 := by omega
      rcases h01 with h0 | h1
      · left; exact (ZMod.val_eq_zero c).mp h0
      · right; rw [← ZMod.natCast_zmod_val c, h1]; rfl
    rcases hc with rfl | rfl
    · simp [zero_vadd]
    · simpa using ha

/-- The finite set of all `ZMod 2`-subspaces of `E`. -/
noncomputable def subFinset (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    Finset (Submodule (ZMod 2) E) :=
  haveI : Finite (Submodule (ZMod 2) E) :=
    Finite.of_injective (fun A : Submodule (ZMod 2) E => (A : Set E)) SetLike.coe_injective
  (Set.toFinite (Set.univ : Set (Submodule (ZMod 2) E))).toFinset

/-- The finite set of all `ZMod 2`-linear forms on a subspace `A ≤ E`. -/
noncomputable def dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : Finset (A →ₗ[ZMod 2] ZMod 2) :=
  haveI : Finite (A →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : A →ₗ[ZMod 2] ZMod 2 => (f : A → ZMod 2)) DFunLike.coe_injective
  (Set.toFinite (Set.univ : Set (A →ₗ[ZMod 2] ZMod 2))).toFinset

/-- The finite set of all `ZMod 2`-linear forms `E →ₗ[ZMod 2] ZMod 2`. -/
noncomputable def dualEFinset (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    Finset (E →ₗ[ZMod 2] ZMod 2) :=
  haveI : Finite (E →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : E →ₗ[ZMod 2] ZMod 2 => (f : E → ZMod 2)) DFunLike.coe_injective
  (Set.toFinite (Set.univ : Set (E →ₗ[ZMod 2] ZMod 2))).toFinset

/-- The finite set of elements of a subspace `M ≤ E`. -/
noncomputable def memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : Finset E :=
  open scoped Classical in
  Finset.univ.filter (fun e : E => e ∈ M)

/-- The finite set of linear forms in the annihilator `P^⊥ = {e* ∈ E* | e*|_P = 0}` (§6.2). -/
noncomputable def annFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) : Finset (E →ₗ[ZMod 2] ZMod 2) :=
  open scoped Classical in
  (dualEFinset E).filter (fun eStar => ∀ p ∈ P, eStar p = 0)

/-- The sign character `(-1)^z ∈ {1, -1} ⊂ ℂ` for `z : ZMod 2`. -/
def signChar (z : ZMod 2) : ℂ :=
  if z = 0 then 1 else -1

/-- Restriction compatibility `ε̄₁ + ε̄₂ + ε̄₃ = 0` on `A ∩ B ∩ C` (Lusztig §1.2). -/
def restAgree {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A B C : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₃ : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ (e : E) (hA : e ∈ A) (hB : e ∈ B) (hC : e ∈ C),
    ε₁ ⟨e, hA, hB⟩ + ε₂ ⟨e, hB, hC⟩ + ε₃ ⟨e, hA, hC⟩ = 0

/-- Ambient function type for Lusztig's algebra `F = ⨁_{A,B} F_{AB}`. -/
abbrev FFun (E X : Type*) [AddCommGroup E] [Module (ZMod 2) E] :=
  ∀ (A B : Submodule (ZMod 2) E), X × X →
    ((A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) → ℂ

/-- Membership in Lusztig's algebra `F`: supported on `X_A × X_B` and `E`-invariant (§1.2). -/
def IsFElement {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (f : FFun E X) : Prop :=
  (∀ A B x y ε, (stab E x ≠ A ∨ stab E y ≠ B) → f A B (x, y) ε = 0) ∧
  (∀ A B (e : E) x y ε, f A B (e +ᵥ x, e +ᵥ y) ε = f A B (x, y) ε)

/-- Lusztig's convolution product `f₁ ⋆ f₂` on `F` (§1.2). -/
noncomputable def convMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (f₁ f₂ : FFun E X) : FFun E X :=
  fun A C p ε =>
    open scoped Classical in
    ∑ B ∈ subFinset E,
      ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
        ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
          if restAgree A B C ε₁ ε₂ ε then
            f₁ A B (p.1, y) ε₁ * f₂ B C (y, p.2) ε₂ *
              ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
               (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ))
          else 0

/-- Unit element `1_F = ∑_A [Δ_A]_0` of `F` (§1.3). -/
noncomputable def convOne (E X : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] : FFun E X :=
  fun A B p ε =>
    open scoped Classical in
    if A = B ∧ stab E p.1 = A ∧ p.1 = p.2 ∧ ε = 0 then 1 else 0

/-- Canonical basis element `[O]_{ε₀}` of `F` attached to `(x₀, y₀) ∈ X_A × X_B` (§1.3). -/
noncomputable def basisF {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (A B : Submodule (ZMod 2) E) (x₀ y₀ : X)
    (ε₀ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) : FFun E X :=
  fun A' B' p ε =>
    open scoped Classical in
    if h : A' = A ∧ B' = B then
      if stab E x₀ = A ∧ stab E y₀ = B ∧ (∃ e : E, p = (e +ᵥ x₀, e +ᵥ y₀)) ∧
         (∀ (e : E) (hA : e ∈ A') (hB : e ∈ B'),
           ε ⟨e, hA, hB⟩ = ε₀ ⟨e, h.1 ▸ hA, h.2 ▸ hB⟩) then 1 else 0
    else 0

/-- The stabilizer group `U_{B,C,D} = {(b, c, d) ∈ B × C × D | b + c + d = 0}` (§1.4). -/
def tripleStab {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B C D : Submodule (ZMod 2) E) : Set (E × E × E) :=
  {t | t.1 ∈ B ∧ t.2.1 ∈ C ∧ t.2.2 ∈ D ∧ t.1 + t.2.1 + t.2.2 = 0}

/-- Basis element `[M]_α` of Lusztig's left ideal `[[CD]]` attached to the `E × C`-orbit of
`(x₀, y₀) ∈ X_B × X_D` and `α ∈ (B ∩ C ∩ D)*` (§1.5). -/
noncomputable def basisMod {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (B C D : Submodule (ZMod 2) E) (x₀ y₀ : X)
    (α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) : FFun E X :=
  fun B' D' p ε =>
    open scoped Classical in
    if h : B' = B ∧ D' = D then
      if stab E x₀ = B ∧ stab E y₀ = D ∧
         (∃ (e : E) (c : C), p = (e +ᵥ x₀, (e + c.1) +ᵥ y₀)) ∧
         (∀ (e : E) (hB : e ∈ B) (hC : e ∈ C) (hD : e ∈ D),
           ε ⟨e, h.1.symm ▸ hB, h.2.symm ▸ hD⟩ = α ⟨e, ⟨hB, hC⟩, hD⟩) then 1 else 0
    else 0

/-- Trace of left multiplication by `f ∈ F` on the positive `F`-module `[[Co]]` where `o = E · z₀`
(§3.1, normalized over orbit and lift representatives). -/
noncomputable def modTrace {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (f : FFun E X) (C D : Submodule (ZMod 2) E) (z₀ : X) : ℂ :=
  open scoped Classical in
  ∑ B' ∈ subFinset E,
    ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B'),
      ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
        ∑ ε₀ ∈ dualFinset (B' ⊓ D),
          let α : (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
              map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
              map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
          let w : ℂ :=
            ((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab B' C D) : ℂ)) *
            ((Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) /
             (Nat.card (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))
          convMul f (basisMod B' C D x z α) B' D (x, z) ε₀ / w

/-- Membership in Lusztig's algebra `F̄^e`: functions on `(X^e)²` constant on `E`-orbits (§4.1). -/
def IsFBarElement {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (g : X × X → ℂ) : Prop :=
  (∀ x y, (e +ᵥ x ≠ x ∨ e +ᵥ y ≠ y) → g (x, y) = 0) ∧
  (∀ (e' : E) x y, g (e' +ᵥ x, e' +ᵥ y) = g (x, y))

/-- Convolution product `g₁ ♯ g₂` on `F̄^e` (§4.1). -/
def sharpMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (g₁ g₂ : X × X → ℂ) : X × X → ℂ :=
  fun p => ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y), g₁ (p.1, y) * g₂ (y, p.2)

/-- Unit element of `F̄^e` (§4.1). -/
def sharpOne {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [DecidableEq X] [AddAction E X] (e : E) : X × X → ℂ :=
  fun p => if e +ᵥ p.1 = p.1 ∧ p.1 = p.2 then 1 else 0

/-- Fourier transform `τ^e : F → F̄^e` (§4.1). -/
noncomputable def tau {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X] (e : E) (f : FFun E X) : X × X → ℂ :=
  fun p =>
    open scoped Classical in
    if h : e ∈ (stab E p.1 ⊓ stab E p.2 : Submodule (ZMod 2) E) then
      ∑ ε ∈ dualFinset (stab E p.1 ⊓ stab E p.2),
        f (stab E p.1) (stab E p.2) p ε * signChar (ε ⟨e, h⟩)
    else 0

/-- Inverse Fourier transform `τ⁻¹ : (∏_e F̄^e) → F` (§4.2). -/
noncomputable def tauInv {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [AddAction E X] (g : E → X × X → ℂ) : FFun E X :=
  fun A B p ε =>
    open scoped Classical in
    if stab E p.1 = A ∧ stab E p.2 = B then
      ((Nat.card (A ⊓ B : Submodule (ZMod 2) E) : ℂ)⁻¹) *
        ∑ e : E, if h : e ∈ (A ⊓ B : Submodule (ZMod 2) E) then
          g e p * signChar (ε ⟨e, h⟩) else 0
    else 0

/-- Shift operator `(T_{e'} g)(x, y) = g(e' + x, y)` on `F̄^e` (§4.3). -/
def shiftOp {E X : Type*} [AddCommGroup E] [AddAction E X]
    (e' : E) (g : X × X → ℂ) : X × X → ℂ :=
  fun p => g (e' +ᵥ p.1, p.2)

/-- Eigenspace two-sided ideal `F̄^{e, e*} ⊆ F̄^e` (§4.3). -/
def IsFBarEigen {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (g : X × X → ℂ) : Prop :=
  IsFBarElement e g ∧ ∀ e' : E, shiftOp e' g = signChar (eStar e') • g

/-- Orthogonal central idempotent projection `π_{e*} : F̄^e → F̄^{e, e*}` (§4.5). -/
noncomputable def projEigen {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X]
    (eStar : E →ₗ[ZMod 2] ZMod 2) (g : X × X → ℂ) : X × X → ℂ :=
  fun p => ((Nat.card E : ℂ)⁻¹) * ∑ e' : E, signChar (eStar e') * shiftOp e' g p

/-- Orbit indicator basis element `[O]` of `F̄^e` (§4.4). -/
noncomputable def basisFBar {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x₀ y₀ : X) : X × X → ℂ :=
  fun p =>
    open scoped Classical in
    if e +ᵥ x₀ = x₀ ∧ e +ᵥ y₀ = y₀ ∧ ∃ e' : E, p = (e' +ᵥ x₀, e' +ᵥ y₀) then 1 else 0

/-- Dimension `∑_{A ∈ L_X^{e, e*}} |X̄_A|` of the simple `F`-module `((e, e*))` (§4.6, §6.1). -/
noncomputable def simpleDim (E X : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) : ℂ :=
  open scoped Classical in
  ∑ A ∈ subFinset E,
    if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
      ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
        ((Nat.card E : ℂ) / (Nat.card A : ℂ))
    else 0

/-- Trace of left multiplication by `g ∈ F̄^e` on the ideal `F̄^{e, e*}` (§4.5). -/
noncomputable def fbarTrace {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (g : X × X → ℂ) : ℂ :=
  open scoped Classical in
  ∑ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
    ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
      sharpMul e (projEigen eStar g) (basisFBar e x y) (x, y) /
        ((Nat.card E : ℂ) / (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ))

/-- Center `z̄^e` of the algebra `F̄^e` (§5.1). -/
def IsFBarCenter {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X] (e : E) (f : X × X → ℂ) : Prop :=
  IsFBarElement e f ∧ ∀ g, IsFBarElement e g → sharpMul e f g = sharpMul e g f

/-- Explicit generator of the 1-dimensional center `z̄^e ∩ F̄^{e, e*}` (§5.3). -/
noncomputable def centerBasis {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) : X × X → ℂ :=
  fun p =>
    open scoped Classical in
    if e ∈ stab E p.1 ∧ (∀ a ∈ stab E p.1, eStar a = 0) then
      if h : ∃ e₀ : E, p.2 = e₀ +ᵥ p.1 then
        signChar (eStar h.choose) * (Nat.card (stab E p.1) : ℂ)
      else 0
    else 0

/-- Character `tr([O]_ε, ((e, e*)))` of the simple `F`-module `((e, e*))` (§6.1(b)). -/
noncomputable def simpleChar {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2)
    (A B : Submodule (ZMod 2) E) (x₀ y₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) : ℂ :=
  open scoped Classical in
  if h : A = B ∧ stab E x₀ = A ∧ stab E y₀ = B ∧
      e ∈ (A ⊓ B : Submodule (ZMod 2) E) ∧ (∀ a ∈ A, eStar a = 0) then
    if h₀ : ∃ e₀ : E, x₀ = e₀ +ᵥ y₀ then
      signChar (ε ⟨e, h.2.2.2.1⟩ + eStar h₀.choose)
    else 0
  else 0

/-- The `ZMod 2`-action on `Fin 3` realizing the middle two-sided cell of `W(B_2)` (§7.5):
`0` is fixed by `ZMod 2`, while `1` and `2` form a free orbit. -/
abbrev b2AddAction : AddAction (ZMod 2) (Fin 3) where
  vadd e x :=
    if e = 0 then x
    else if x = 0 then 0
    else if x = 1 then 2
    else 1
  zero_vadd x := by
    change (if (0 : ZMod 2) = 0 then x else _) = x
    simp
  add_vadd e₁ e₂ x := by
    have h1 : e₁ = 0 ∨ e₁ = 1 := by
      have hlt : e₁.val < 2 := ZMod.val_lt e₁
      have h01 : e₁.val = 0 ∨ e₁.val = 1 := by omega
      rcases h01 with h0 | h1'
      · left; exact (ZMod.val_eq_zero e₁).mp h0
      · right; rw [← ZMod.natCast_zmod_val e₁, h1']; rfl
    have h2 : e₂ = 0 ∨ e₂ = 1 := by
      have hlt : e₂.val < 2 := ZMod.val_lt e₂
      have h01 : e₂.val = 0 ∨ e₂.val = 1 := by omega
      rcases h01 with h0 | h1'
      · left; exact (ZMod.val_eq_zero e₂).mp h0
      · right; rw [← ZMod.natCast_zmod_val e₂, h1']; rfl
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      have hlt : x.val < 3 := x.isLt
      have h012 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
      rcases h012 with h0 | h1' | h2'
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext h1'
      · right; right; exact Fin.ext h2'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      rcases hx with rfl | rfl | rfl <;> decide

/-- Rank-2 `(ZMod 2 × ZMod 2)`-action on `Fin 3` illustrating strictly interpolating positive
modules `(M, P)` between special representations and left-cell modules (§7.5). -/
abbrev rank2AddAction : AddAction (ZMod 2 × ZMod 2) (Fin 3) where
  vadd e x := b2AddAction.vadd e.2 x
  zero_vadd x := b2AddAction.zero_vadd x
  add_vadd e₁ e₂ x := b2AddAction.add_vadd e₁.2 e₂.2 x

open scoped Classical in
theorem main :
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (f₁ f₂ f₃ : FFun E X),
      IsFElement f₁ → IsFElement f₂ → IsFElement f₃ →
      IsFElement (convMul f₁ f₂) ∧
      IsFElement (convOne E X) ∧
      convMul (convMul f₁ f₂) f₃ = convMul f₁ (convMul f₂ f₃) ∧
      convMul (convOne E X) f₁ = f₁ ∧
      convMul f₁ (convOne E X) = f₁) ∧
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (A B C D : Submodule (ZMod 2) E)
        (x₁ y₁ x₀ z₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
        (α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
      stab E x₁ = A → stab E y₁ = B → stab E x₀ = B → stab E z₀ = D →
      IsFElement (basisF A B x₁ y₁ ε) ∧
      IsFElement (basisMod B C D x₀ z₀ α) ∧
      (Nat.card {p : X × X | ∃ (e : E) (c : C), p = (e +ᵥ x₀, (e + c.1) +ᵥ z₀)} *
        Nat.card (tripleStab B C D) = Nat.card E * Nat.card C) ∧
      (∃ (N : ℕ) (S : Finset (X × X))
          (Y' : Finset ((A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)),
        (∀ m ∈ S, stab E m.1 = A ∧ stab E m.2 = D ∧ ∃ e : E, m.2 = e +ᵥ z₀) ∧
        (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ →
          ∀ (e : E) (c : C), m₂ ≠ (e +ᵥ m₁.1, (e + c.1) +ᵥ m₁.2)) ∧
        convMul (basisF A B x₁ y₁ ε) (basisMod B C D x₀ z₀ α) =
          fun A' D' p ε' =>
            ∑ m ∈ S, ∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A' D' p ε')) ∧
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (A B C D : Submodule (ZMod 2) E) (x₁ y₁ z₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
      stab E x₁ = A → stab E y₁ = B → stab E z₀ = D →
      ((¬ ∃ e : E, y₁ = e +ᵥ x₁) →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ = 0) ∧
      (∀ (hAB : A = B) (e : E), y₁ = e +ᵥ x₁ →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ =
          if e ∈ B ⊔ C ⊔ D ∧
             (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
               ε ⟨u, hAB.symm ▸ hB, hB⟩ = 0) then
            ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
              (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
          else 0) ∧
      (∀ (C' D' : Submodule (ZMod 2) E) (z₀' : X),
        stab E z₀' = D' → C ⊓ D = C' ⊓ D' → C ⊔ D = C' ⊔ D' →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ = modTrace (basisF A B x₁ y₁ ε) C' D' z₀')) ∧
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (f₁ f₂ : FFun E X) (g : E → X × X → ℂ),
      IsFElement f₁ → IsFElement f₂ → (∀ e', IsFBarElement e' (g e')) →
      IsFBarElement e (tau e f₁) ∧
      IsFBarElement e (sharpOne (X := X) e) ∧
      IsFBarElement e (sharpMul e (g e) (tau e f₁)) ∧
      sharpMul e (sharpOne e) (g e) = g e ∧
      sharpMul e (g e) (sharpOne e) = g e ∧
      tau e (convMul f₁ f₂) = sharpMul e (tau e f₁) (tau e f₂) ∧
      tau e (convOne E X) = sharpOne e ∧
      IsFElement (tauInv g) ∧
      tauInv (fun e' => tau e' f₁) = f₁ ∧
      tau e (tauInv g) = g e) ∧
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (g₁ g₂ : X × X → ℂ),
      IsFBarElement e g₁ → IsFBarEigen e eStar g₂ →
      IsFBarEigen e eStar (sharpMul e g₁ g₂) ∧
      IsFBarEigen e eStar (sharpMul e g₂ g₁) ∧
      IsFBarEigen e eStar (projEigen eStar g₁) ∧
      projEigen eStar (sharpMul e g₁ g₂) =
        sharpMul e (projEigen eStar g₁) (projEigen eStar g₂) ∧
      (∀ p, (∑ eS ∈ dualEFinset E, projEigen eS g₁ p) = g₁ p) ∧
      (g₂ ≠ 0 → eStar e = 0) ∧
      (eStar e = 0 →
        fbarTrace e eStar (sharpOne (X := X) e) = (simpleDim E X e eStar) ^ 2 ∧
        ∀ (x₀ y₀ : X), e +ᵥ x₀ = x₀ → e +ᵥ y₀ = y₀ →
          ((¬ ∃ e₀ : E, x₀ = e₀ +ᵥ y₀) ∨ (∃ a ∈ stab E y₀, eStar a ≠ 0) →
            fbarTrace e eStar (basisFBar e x₀ y₀) = 0) ∧
          (∀ e₀ : E, x₀ = e₀ +ᵥ y₀ → (∀ a ∈ stab E y₀, eStar a = 0) →
            fbarTrace e eStar (basisFBar e x₀ y₀) =
              signChar (eStar e₀) * simpleDim E X e eStar))) ∧
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X],
      (∀ (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (f : X × X → ℂ),
        (∃ x : X, e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0) →
        IsFBarCenter e (centerBasis (X := X) e eStar) ∧
        IsFBarEigen e eStar (centerBasis (X := X) e eStar) ∧
        centerBasis (X := X) e eStar ≠ 0 ∧
        (IsFBarCenter e f → IsFBarEigen e eStar f →
          ∃ c : ℂ, f = c • centerBasis (X := X) e eStar)) ∧
      (∀ (M D P : Submodule (ZMod 2) E), M ≤ D → D ≤ P →
        ∃ C : Submodule (ZMod 2) E, C ⊓ D = M ∧ C ⊔ D = P) ∧
      (∀ (A B C D : Submodule (ZMod 2) E) (x₀ y₀ z₀ : X)
          (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
        stab E x₀ = A → stab E y₀ = B → stab E z₀ = D →
        (∑ e ∈ memFinset (C ⊓ D),
          ∑ eStar ∈ annFinset (C ⊔ D),
            simpleChar e eStar A B x₀ y₀ ε) =
          modTrace (basisF A B x₀ y₀ ε) C D z₀) ∧
      (∀ (M P : Submodule (ZMod 2) E), M ≤ P →
        (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P, simpleDim E X e eStar) =
          ∑ A ∈ subFinset E,
            ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
              ((Nat.card E : ℂ) / (Nat.card A : ℂ)) *
            ((Nat.card (A ⊓ M : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
              (Nat.card (A ⊔ P : Submodule (ZMod 2) E) : ℂ)))) ∧
    ((∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2)
        (A B : Submodule (ZMod 2) E) (x₀ y₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
        eStar e = 0 → e ≠ 0 → eStar ≠ 0 →
        let M_e : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {e}
        let P_eS : Submodule (ZMod 2) E := LinearMap.ker eStar
        M_e ≤ P_eS ∧
        (∑ u ∈ memFinset M_e, ∑ uS ∈ annFinset P_eS, simpleChar u uS A B x₀ y₀ ε) =
          simpleChar e eStar A B x₀ y₀ ε +
          simpleChar 0 eStar A B x₀ y₀ ε +
          simpleChar e 0 A B x₀ y₀ ε +
          simpleChar 0 0 A B x₀ y₀ ε) ∧
      (letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
       let eS1 : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id
       simpleDim (ZMod 2) (Fin 3) 0 0 = 2 ∧
       simpleDim (ZMod 2) (Fin 3) 1 0 = 1 ∧
       simpleDim (ZMod 2) (Fin 3) 0 eS1 = 1 ∧
       simpleDim (ZMod 2) (Fin 3) 1 eS1 = 0 ∧
       (simpleDim (ZMod 2) (Fin 3) 0 0) ^ 2 +
         (simpleDim (ZMod 2) (Fin 3) 1 0) ^ 2 +
         (simpleDim (ZMod 2) (Fin 3) 0 eS1) ^ 2 = 6 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊤ 0 = 2 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊥ 1 = 3 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊤ ⊤ 0 = 3) ∧
      (letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
       let M : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := stab (ZMod 2 × ZMod 2) (1 : Fin 3)
       M ≠ ⊥ ∧ M ≠ ⊤ ∧
       (memFinset M).card * (annFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).card = 2 ∧
       modTrace (convOne (ZMod 2 × ZMod 2) (Fin 3)) M ⊤ 0 = 4)) := by
  sorry

end OMA.S_arxiv_2510_21499
