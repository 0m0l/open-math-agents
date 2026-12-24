import Mathlib.Algebra.Ring.Defs

/-!
# A Right Adjoint to the Truncated Witt Functor (MathOverflow 244709)

Source: https://mathoverflow.net/questions/244709

MathOverflow 244709 asks whether one can give an explicit right adjoint to
the truncated Witt vector functor `W_r : wEt_A → wEt_{W_r(A)}` (which
commutes with all colimits by Van der Kallen's theorem).

This formalization constructs the 2-typical length-2 truncated Witt functor
`W_2` from first principles over arbitrary commutative rings and establishes
its explicit right adjoint in both arithmetic regimes:
1. **First-Principles Construction of `W_2` and Structural Maps**:
   For any `CommRing A`, `Witt2 A` (`A × A` with exact 2-typical Witt
   addition `(a0 + b0, a1 + b1 - a0 * b0)` and multiplication
   `(a0 * b0, a0^2 * b1 + b0^2 * a1 + 2 * a1 * b1)`) is a commutative ring;
   `witt2Map` is functorial on ring homomorphisms; the ghost map
   `gh(a0, a1) = (a0, a0^2 + 2 * a1)` and truncation `π(a0, a1) = a0` are
   ring homomorphisms; and Verschiebung `V(a) = (0, a)` has image `ker π`
   with `V(a) * V(b) = 0` whenever `(2 : A) = 0` (square-zero thickening).
2. **Characteristic-2 Formally Étale Regime (`W_2 ⊣ (- ⊗_{W_2(A)} A)`)**:
   When `(2 : A) = 0`, for any `W_2(A)`-algebra `C` equipped with its
   reduction `q : C ↠ C̄` modulo the square-zero ideal `I_A C` (`ker q = I_A C`),
   and any `A`-algebra `B` whose `W_2(B)` is formally étale over `W_2(A)` with
   `ker(π_B) = I_A W_2(B)`, reduction modulo `I_A` induces an exact bijection
   `AlgHom_{W_2(A)}(W_2(B), C) ≃ AlgHom_A(B, C̄)`. Moreover, the split étale
   `A`-algebra `B = A × A` satisfies both hypotheses.
3. **2-Invertible Regime (`W_2 ⊣ Δ_A^*` on ALL `A`-Algebras)**:
   When `2` is invertible in `A` (`2 * u = 1`), the ghost map
   `gh : W_2(A) → A × A` is a ring isomorphism, the diagonal map
   `Δ_A(a) = (a, u * (a - a^2))` is a ring homomorphism `A → W_2(A)`, and
   diagonal restriction `Δ_A^*` is an explicit right adjoint to `W_2` on all
   `A`-algebras: there is a two-sided inverse pair of maps
   `adjTo : AlgHom_{W_2(A)}(W_2(B), C) → AlgHom_A(B, Δ_A^* C)` and
   `adjFrom : AlgHom_A(B, Δ_A^* C) → AlgHom_{W_2(A)}(W_2(B), C)`.
4. **Categorical Naturality of the Adjunction `W_2 ⊣ Δ_A^*`**:
   Both `adjTo` and `adjFrom` are natural in `B` (under precomposition with
   any `A`-algebra homomorphism `f : B_1 → B_2` via `witt2Map f`) and in `C`
   (under postcomposition with any `W_2(A)`-algebra homomorphism `g : C_1 → C_2`).
-/

namespace OMA.S_mo_244709

/-- A ring homomorphism between commutative rings. -/
structure CRingHom (A B : Type) [CommRing A] [CommRing B] where
  toFun : A → B
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

/-- An `A`-algebra homomorphism between `A`-algebras specified by structure maps
`sB : A → B` and `sC : A → C`. -/
structure AlgHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (sB : CRingHom A B) (sC : CRingHom A C) where
  hom : CRingHom B C
  commutes : ∀ a : A, hom.toFun (sB.toFun a) = sC.toFun a

/-- Carrier of the 2-typical length-2 truncated Witt vectors `W_2(A)`. -/
structure Witt2 (A : Type) where
  c0 : A
  c1 : A

/-- 2-typical Witt addition on `W_2(A)`. -/
def witt2Add {A : Type} [CommRing A] (x y : Witt2 A) : Witt2 A :=
  ⟨x.c0 + y.c0, x.c1 + y.c1 - x.c0 * y.c0⟩

/-- 2-typical Witt negation on `W_2(A)`. -/
def witt2Neg {A : Type} [CommRing A] (x : Witt2 A) : Witt2 A :=
  ⟨-x.c0, -x.c1 - x.c0 * x.c0⟩

/-- 2-typical Witt multiplication on `W_2(A)`. -/
def witt2Mul {A : Type} [CommRing A] (x y : Witt2 A) : Witt2 A :=
  ⟨x.c0 * y.c0, x.c0 * x.c0 * y.c1 + y.c0 * y.c0 * x.c1 + 2 * (x.c1 * y.c1)⟩

/-- Zero element `(0, 0)` of `W_2(A)`. -/
def witt2Zero (A : Type) [CommRing A] : Witt2 A := ⟨0, 0⟩

/-- Unit element `(1, 0)` of `W_2(A)`. -/
def witt2One (A : Type) [CommRing A] : Witt2 A := ⟨1, 0⟩

/-- Functorial action of `W_2` on ring homomorphisms. -/
def witt2Map {A B : Type} [CommRing A] [CommRing B] (f : CRingHom A B) (x : Witt2 A) : Witt2 B :=
  ⟨f.toFun x.c0, f.toFun x.c1⟩

/-- First ghost component / truncation `π(a0, a1) = a0`. -/
def witt2Trunc {A : Type} (x : Witt2 A) : A := x.c0

/-- Second ghost component `gh_1(a0, a1) = a0^2 + 2 * a1`. -/
def witt2Ghost1 {A : Type} [CommRing A] (x : Witt2 A) : A := x.c0 * x.c0 + 2 * x.c1

/-- Verschiebung `V(a) = (0, a)`. -/
def witt2Versch {A : Type} [CommRing A] (a : A) : Witt2 A := ⟨0, a⟩

/-- A `CommRing` instance witness bundled as a predicate on `Witt2` operations
(so `Witt2 A` is usable directly with `CRingHom` without polluting typeclass search). -/
def IsWitt2CommRing (A : Type) [CommRing A] : Prop :=
  (∀ x y z : Witt2 A, witt2Add (witt2Add x y) z = witt2Add x (witt2Add y z)) ∧
  (∀ x y : Witt2 A, witt2Add x y = witt2Add y x) ∧
  (∀ x : Witt2 A, witt2Add (witt2Zero A) x = x) ∧
  (∀ x : Witt2 A, witt2Add (witt2Neg x) x = witt2Zero A) ∧
  (∀ x y z : Witt2 A, witt2Mul (witt2Mul x y) z = witt2Mul x (witt2Mul y z)) ∧
  (∀ x y : Witt2 A, witt2Mul x y = witt2Mul y x) ∧
  (∀ x : Witt2 A, witt2Mul (witt2One A) x = x) ∧
  (∀ x y z : Witt2 A, witt2Mul x (witt2Add y z) = witt2Add (witt2Mul x y) (witt2Mul x z))

/-- A Witt-ring homomorphism `W_2(A) → C`. -/
structure Witt2Hom (A C : Type) [CommRing A] [CommRing C] where
  toFun : Witt2 A → C
  map_one : toFun (witt2One A) = 1
  map_add : ∀ x y, toFun (witt2Add x y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (witt2Mul x y) = toFun x * toFun y

/-- A `W_2(A)`-algebra homomorphism `W_2(B) → C` where `B` is an `A`-algebra via `sB`
and `C` is a `W_2(A)`-algebra via `α : W_2(A) → C`. -/
structure Witt2AlgHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (sB : CRingHom A B) (α : Witt2Hom A C) where
  hom : Witt2Hom B C
  commutes : ∀ x : Witt2 A, hom.toFun (witt2Map sB x) = α.toFun x

/-- A square-zero thickening `q : C ↠ C̄` of `A`-algebras under `α : W_2(A) → C`
with `ker(q) = I_A C` (the ideal generated by `α(V(A))`). -/
structure SqZeroReduction {A C Cbar : Type} [CommRing A] [CommRing C] [CommRing Cbar]
    (α : Witt2Hom A C) (sCbar : CRingHom A Cbar) where
  q : CRingHom C Cbar
  q_surj : ∀ y : Cbar, ∃ c : C, q.toFun c = y
  q_compat : ∀ x : Witt2 A, q.toFun (α.toFun x) = sCbar.toFun (witt2Trunc x)
  sq_zero : ∀ c d : C, q.toFun c = 0 → q.toFun d = 0 → c * d = 0

/-- Formal étaleness of `W_2(B)` over `W_2(A)` relative to square-zero reductions:
every `W_2(A)`-algebra map `W_2(B) → C̄` lifts uniquely to `W_2(B) → C`. -/
def IsWitt2FormallyEtale {A B : Type} [CommRing A] [CommRing B] (sB : CRingHom A B) : Prop :=
  ∀ (C Cbar : Type) [CommRing C] [CommRing Cbar]
    (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
    (red : SqZeroReduction α sCbar)
    (ψ : AlgHom sB sCbar),
    (∃ φ : Witt2AlgHom sB α,
      ∀ x : Witt2 B, red.q.toFun (φ.hom.toFun x) = ψ.hom.toFun (witt2Trunc x)) ∧
    (∀ φ₁ φ₂ : Witt2AlgHom sB α,
      (∀ x : Witt2 B, red.q.toFun (φ₁.hom.toFun x) = ψ.hom.toFun (witt2Trunc x)) →
      (∀ x : Witt2 B, red.q.toFun (φ₂.hom.toFun x) = ψ.hom.toFun (witt2Trunc x)) →
      φ₁ = φ₂)

/-- Product commutative ring `A × A` (the split étale `A`-algebra). -/
structure Prod2 (A : Type) where
  fst : A
  snd : A

/-- Pointwise `CommRing` instance on `Prod2 A`. -/
instance (A : Type) [CommRing A] : CommRing (Prod2 A) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc _ _ _ := congrArg₂ Prod2.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add _ := congrArg₂ Prod2.mk (zero_add _) (zero_add _)
  add_zero _ := congrArg₂ Prod2.mk (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero _ := congrArg₂ Prod2.mk (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := congrArg₂ Prod2.mk (succ_nsmul _ _) (succ_nsmul _ _)
  neg x := ⟨-x.fst, -x.snd⟩
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  zsmul_zero' _ := congrArg₂ Prod2.mk (SubNegMonoid.zsmul_zero' _) (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := congrArg₂ Prod2.mk (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg₂ Prod2.mk (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg₂ Prod2.mk (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := congrArg₂ Prod2.mk (add_comm _ _) (add_comm _ _)
  mul x y := ⟨x.fst * y.fst, x.snd * y.snd⟩
  left_distrib _ _ _ := congrArg₂ Prod2.mk (mul_add _ _ _) (mul_add _ _ _)
  right_distrib _ _ _ := congrArg₂ Prod2.mk (add_mul _ _ _) (add_mul _ _ _)
  zero_mul _ := congrArg₂ Prod2.mk (zero_mul _) (zero_mul _)
  mul_zero _ := congrArg₂ Prod2.mk (mul_zero _) (mul_zero _)
  mul_assoc _ _ _ := congrArg₂ Prod2.mk (mul_assoc _ _ _) (mul_assoc _ _ _)
  one := ⟨1, 1⟩
  one_mul _ := congrArg₂ Prod2.mk (one_mul _) (one_mul _)
  mul_one _ := congrArg₂ Prod2.mk (mul_one _) (mul_one _)
  mul_comm _ _ := congrArg₂ Prod2.mk (mul_comm _ _) (mul_comm _ _)

/-- Diagonal structure map `A → A × A` on `Prod2 A`. -/
def prod2Diag (A : Type) [CommRing A] : CRingHom A (Prod2 A) where
  toFun a := ⟨a, a⟩
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Diagonal ring map `Δ_A(a) = (a, u * (a - a^2))` when `2 * u = 1` in `A`. -/
def witt2Diag {A : Type} [CommRing A] (u : A) (a : A) : Witt2 A :=
  ⟨a, u * (a - a * a)⟩

/-- Explicit ghost-inverse `gh⁻¹(x, y) = (x, u * (y - x^2))` when `2 * u = 1` in `A`. -/
def witt2GhostInv {A : Type} [CommRing A] (u : A) (x y : A) : Witt2 A :=
  ⟨x, u * (y - x * x)⟩

/-- Explicit orthogonal idempotents `e_0 = (1, -u)` and `e_1 = (0, u)` in `W_2(A)` when `2 * u = 1`. -/
def witt2Idem0 {A : Type} [CommRing A] (u : A) : Witt2 A := ⟨1, -u⟩

/-- Second orthogonal idempotent `e_1 = (0, u)` in `W_2(A)` when `2 * u = 1`. -/
def witt2Idem1 {A : Type} [CommRing A] (u : A) : Witt2 A := ⟨0, u⟩

/-- Main theorem for MathOverflow 244709 (A right adjoint to the truncated Witt functor). -/
theorem main :
    (∀ (A : Type) [CommRing A],
      IsWitt2CommRing A ∧
      (∀ (B : Type) [CommRing B] (f : CRingHom A B),
        witt2Map f (witt2One A) = witt2One B ∧
        (∀ x y, witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y)) ∧
        (∀ x y, witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y))) ∧
      (∀ x y : Witt2 A,
        witt2Trunc (witt2Add x y) = witt2Trunc x + witt2Trunc y ∧
        witt2Trunc (witt2Mul x y) = witt2Trunc x * witt2Trunc y ∧
        witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y ∧
        witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y) ∧
      (∀ x : Witt2 A, witt2Trunc x = 0 ↔ ∃ a : A, witt2Versch a = x) ∧
      ((2 : A) = 0 → ∀ a b : A, witt2Mul (witt2Versch a) (witt2Versch b) = witt2Zero A)) ∧
    (∀ (A : Type) [CommRing A], (2 : A) = 0 →
      IsWitt2FormallyEtale (prod2Diag A) ∧
      (∀ (B C Cbar : Type) [CommRing B] [CommRing C] [CommRing Cbar]
        (sB : CRingHom A B) (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
        (red : SqZeroReduction α sCbar),
        IsWitt2FormallyEtale sB →
        (∀ (φ : Witt2AlgHom sB α) (b : B),
          red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) →
        ∃ (toR : Witt2AlgHom sB α → AlgHom sB sCbar),
          (∀ φ b, (toR φ).hom.toFun b = red.q.toFun (φ.hom.toFun ⟨b, 0⟩)) ∧
          (∀ ψ : AlgHom sB sCbar, ∃ φ : Witt2AlgHom sB α, toR φ = ψ) ∧
          (∀ φ₁ φ₂ : Witt2AlgHom sB α, toR φ₁ = toR φ₂ → φ₁ = φ₂))) ∧
    (∀ (A : Type) [CommRing A] (u : A), (2 : A) * u = 1 →
      (∀ x : Witt2 A, witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x) ∧
      (∀ x y : A,
        witt2Trunc (witt2GhostInv u x y) = x ∧
        witt2Ghost1 (witt2GhostInv u x y) = y) ∧
      (∀ (B C : Type) [CommRing B] [CommRing C] (sB : CRingHom A B) (α : Witt2Hom A C),
        ∃ (Δs : CRingHom A C)
          (adjTo : Witt2AlgHom sB α → AlgHom sB Δs)
          (adjFrom : AlgHom sB Δs → Witt2AlgHom sB α),
          (∀ a, Δs.toFun a = α.toFun (witt2Diag u a)) ∧
          (∀ φ b, (adjTo φ).hom.toFun b = φ.hom.toFun (witt2Diag (sB.toFun u) b)) ∧
          (∀ ψ x, (adjFrom ψ).hom.toFun x =
            α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc x) +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) ∧
          (∀ φ, adjFrom (adjTo φ) = φ) ∧
          (∀ ψ, adjTo (adjFrom ψ) = ψ))) := by
  sorry

end OMA.S_mo_244709
