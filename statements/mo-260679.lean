import Mathlib

/-!
# Geometric complexity theory for finite fields

Source: https://mathoverflow.net/questions/260679
Credit: @xiaolu2727

The source question (Alexey Milovanov, 2017) asks whether anyone develops GCT over the
algebraic closure of a finite field, and whether the proposed first step, a classification
of Weyl modules over finite fields, has been done.

The question asks for a research programme rather than stating a single proposition. The
standard reading taken here is the part of it that is a mathematical theorem for the
smallest reductive group: the classification of the Weyl modules of `GL₂` over an
algebraically closed field of characteristic `p`.

Conventions:

* `k` is an algebraically closed field of characteristic `p` with `p` prime. The source
  writes `\overline{\mathbb{F}_p}`; every algebraically closed field of characteristic `p`
  serves as a model of it here.
* For `a : ℕ` and `b : ℤ`, the Weyl module is `∇(a,b) = Sym^a(k²) ⊗ det^b`, modelled on
  the homogeneous polynomials of degree `a` in two variables (`weylRep`).
* `Irrep` is a finite-dimensional irreducible `GL₂(k)`-representation. `IsQuotient ρ σ`
  means that `σ` is a quotient of `ρ` by a `GL₂(k)`-invariant subspace.

What `main` states:

1. There is a family `L : ℕ × ℤ → Irrep k` such that every `L(a,b)` is an irreducible
   quotient of `∇(a,b)`, and different weights give non-isomorphic representations.
2. Every irreducible quotient of a Weyl module is isomorphic to one of the `L(a,b)`.
3. `∇(a,b)` is irreducible if and only if `a < p`.

The full decomposition of `∇(a,b)` into composition factors (the Jantzen sum formula) is a
stronger statement and is deliberately not part of this statement.

The body of `main` stays `sorry`: this file states the problem, it does not prove it.
-/

namespace OMA.S_mo_260679

open MvPolynomial

universe u

variable (k : Type u) [Field k]

/-- The polynomial `X₀`. -/
noncomputable abbrev X0 : MvPolynomial (Fin 2) k := MvPolynomial.X (0 : Fin 2)

/-- The polynomial `X₁`. -/
noncomputable abbrev X1 : MvPolynomial (Fin 2) k := MvPolynomial.X (1 : Fin 2)

/-- `Sym^a(k²)`, the space of homogeneous polynomials of degree `a` in two variables. -/
abbrev SymPow (a : ℕ) := ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k a)

/-- The substitution `X₀ ↦ g₀₀X₀ + g₁₀X₁`, `X₁ ↦ g₀₁X₀ + g₁₁X₁`. -/
noncomputable def subst (g : GL (Fin 2) k) : Fin 2 → MvPolynomial (Fin 2) k :=
  ![MvPolynomial.C (g.val 0 0) * X0 k + MvPolynomial.C (g.val 1 0) * X1 k,
    MvPolynomial.C (g.val 0 1) * X0 k + MvPolynomial.C (g.val 1 1) * X1 k]

def subst_zero (g : GL (Fin 2) k) :
    subst k g 0 = MvPolynomial.C (g.val 0 0) * X0 k + MvPolynomial.C (g.val 1 0) * X1 k := by
  simp [subst]

def subst_one (g : GL (Fin 2) k) :
    subst k g 1 = MvPolynomial.C (g.val 0 1) * X0 k + MvPolynomial.C (g.val 1 1) * X1 k := by
  simp [subst]

def subst_isHomogeneous (g : GL (Fin 2) k) (i : Fin 2) :
    (subst k g i).IsHomogeneous 1 := by
  fin_cases i
  · show (subst k g 0).IsHomogeneous 1
    rw [subst_zero k g]
    exact (MvPolynomial.isHomogeneous_C_mul_X (R := k) (g.val 0 0) (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_C_mul_X (R := k) (g.val 1 0) (1 : Fin 2))
  · show (subst k g 1).IsHomogeneous 1
    rw [subst_one k g]
    exact (MvPolynomial.isHomogeneous_C_mul_X (R := k) (g.val 0 1) (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_C_mul_X (R := k) (g.val 1 1) (1 : Fin 2))

/-- `g` acting on `Sym^a(k²)` by substitution. -/
noncomputable def symPowAct (a : ℕ) (g : GL (Fin 2) k) : SymPow k a →ₗ[k] SymPow k a :=
  (MvPolynomial.aeval (subst k g)).toLinearMap.restrict (by
    intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    simpa using hp.aeval (subst k g) (subst_isHomogeneous k g))

def subst_mul_apply (g h : GL (Fin 2) k) (i : Fin 2) :
    subst k (g * h) i = MvPolynomial.aeval (subst k g) (subst k h i) := by
  fin_cases i
  · show subst k (g * h) 0 = MvPolynomial.aeval (subst k g) (subst k h 0)
    rw [subst_zero k (g * h), subst_zero k h]
    simp [subst, MvPolynomial.algebraMap_eq, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · show subst k (g * h) 1 = MvPolynomial.aeval (subst k g) (subst k h 1)
    rw [subst_one k (g * h), subst_one k h]
    simp [subst, MvPolynomial.algebraMap_eq, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- `Sym^a(k²)` as a `GL₂(k)`-representation. -/
noncomputable def symPowRep (a : ℕ) : Representation k (GL (Fin 2) k) (SymPow k a) where
  toFun g := symPowAct k a g
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ((MvPolynomial.aeval (subst k (1 : GL (Fin 2) k))).toLinearMap.restrict _) x = x.1
    rw [LinearMap.coe_restrict_apply]
    have h : subst k (1 : GL (Fin 2) k) = (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k) := by
      funext i
      fin_cases i <;> simp [subst]
    rw [h]
    exact MvPolynomial.aeval_X_left_apply x.1
  map_mul' := by
    intro g h
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [symPowAct, Module.End.mul_apply, LinearMap.coe_restrict_apply,
      AlgHom.toLinearMap_apply]
    rw [MvPolynomial.comp_aeval_apply]
    have key : subst k (g * h) = fun i => MvPolynomial.aeval (subst k g) (subst k h i) :=
      funext (subst_mul_apply k g h)
    rw [key]

/-- The scalar `det(g)^b` of a matrix `g`. -/
noncomputable def detScalar (b : ℤ) (g : GL (Fin 2) k) : k :=
  ((Matrix.GeneralLinearGroup.det g ^ b : kˣ) : k)

def detScalar_one (b : ℤ) : detScalar k b 1 = 1 := by
  simp [detScalar]

def detScalar_mul (b : ℤ) (g h : GL (Fin 2) k) :
    detScalar k b (g * h) = detScalar k b g * detScalar k b h := by
  rw [detScalar, detScalar, detScalar, map_mul, mul_zpow, Units.val_mul]

/-- The Weyl module `∇(a,b) = Sym^a(k²) ⊗ det^b`. -/
noncomputable def weylRep (a : ℕ) (b : ℤ) : Representation k (GL (Fin 2) k) (SymPow k a) where
  toFun g := detScalar k b g • (symPowRep k a) g
  map_one' := by
    have h1 : (symPowRep k a) (1 : GL (Fin 2) k) = 1 := (symPowRep k a).map_one
    ext x
    simp [detScalar_one, h1]
  map_mul' := by
    intro g h
    have hρ : (symPowRep k a) (g * h) = (symPowRep k a) g * (symPowRep k a) h :=
      (symPowRep k a).map_mul g h
    ext x
    rw [hρ, Module.End.mul_apply]
    simp [LinearMap.smul_apply, detScalar_mul, smul_smul, mul_assoc, mul_comm]

/-- An irreducible finite-dimensional representation of `GL₂(k)`. -/
structure Irrep (k : Type u) [Field k] where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  rep : Representation k (GL (Fin 2) k) V
  simple : IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) rep.asModule

/-- `sigma` is a quotient of `rho`: there is a surjective `GL₂(k)`-equivariant map. -/
def IsQuotient {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (rho : Representation k (GL (Fin 2) k) V) (sigma : Representation k (GL (Fin 2) k) W) : Prop :=
  ∃ f : W →ₗ[k] V, (∀ (g : GL (Fin 2) k) (w : W), f (sigma g w) = rho g (f w)) ∧
    Function.Surjective f

/-- Package a representation and its simplicity proof as an `Irrep`. -/
def Irrep.ofRep {V : Type u} [AddCommGroup V] [Module k V]
    (rho : Representation k (GL (Fin 2) k) V)
    (h : IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) rho.asModule) : Irrep k :=
  { V := V, addCommGroup := inferInstance, module := inferInstance, rep := rho, simple := h }

/-- `I` is an irreducible quotient of the representation `rho`. -/
def IsIrrepQuotient {V : Type u} [AddCommGroup V] [Module k V]
    (rho : Representation k (GL (Fin 2) k) V) (I : Irrep k) : Prop :=
  letI := I.addCommGroup
  letI := I.module
  IsQuotient k rho I.rep

/-- Isomorphism of two irreducible representations. -/
def IrrepEquiv (I J : Irrep k) : Type u :=
  letI := I.addCommGroup
  letI := I.module
  letI := J.addCommGroup
  letI := J.module
  Representation.Equiv I.rep J.rep

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k],
    (∃ L : (ℕ × ℤ) → Irrep k,
      (∀ ab : ℕ × ℤ, IsIrrepQuotient k (weylRep k ab.1 ab.2) (L ab)) ∧
      (∀ ab cd : ℕ × ℤ, Nonempty (IrrepEquiv k (L ab) (L cd)) → ab = cd) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module k V] (rho : Representation k (GL (Fin 2) k) V)
          (h : IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) rho.asModule),
        (∃ ab : ℕ × ℤ, IsQuotient k (weylRep k ab.1 ab.2) rho) →
        ∃ ab : ℕ × ℤ,
          Nonempty (IrrepEquiv k (@Irrep.ofRep k _ V _ _ rho h) (L ab)))) ∧
    (∀ (a : ℕ) (b : ℤ),
      IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) (weylRep k a b).asModule ↔ a < p) := by
  sorry

end OMA.S_mo_260679
