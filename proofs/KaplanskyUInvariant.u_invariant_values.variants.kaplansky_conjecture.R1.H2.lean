import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_kaplansky_conjecture_R1
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Central.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.NormNum

/-!
This closes the existing index-preservation hypothesis H2 by reusing
KaplanskyQuadric.index_preservation from @sturdy4days' accepted PR #15971,
commit d65146ab20c80bc9399e34e5da7dff88f5635fb0.
https://github.com/lefttosolve2/open-math-agents/pull/15971
No new mathematical result or proof priority is claimed. All original
attribution is retained. The copied reduction namespace is consistently
renamed to OMA.ReusedKaplanskyReduction to coexist with the canonical import.
-/

/-!
# A field with u-invariant six

The final countable-tower construction comes from the accepted reduction
in Open Math Agents pull request 9836. Its source is included below for
single-file checking. The seed is the tensor product of the quaternion algebras
(−1,−1) and (2,t) over the countable field ℚ(t). Its Albert form is anisotropic
by the valuation at t and the irrationality of √2. The skew elements and a
noncommutative corner calculation prove that the tensor product is division.

We give an algebraic proof of Merkurjev's index result in the biquaternion case,
following Tignol's polynomial argument as presented by Elman, Karpenko and
Merkurjev, The Algebraic and Geometric Theory of Quadratic Forms, Chapter IV,
section 30 (Lemmas 30.1 and 30.2 and Corollary 30.9).

Extend the division algebra by five independent rational parameters. A root
of the radicand on the quadric's affine chart would successively give six
anticommuting elements with nonzero scalar squares in the original algebra.
For each parameter, a common polynomial lattice and its principal generator
conjugate all earlier roots to constants and the new root to an affine
polynomial. Comparing its coefficients supplies the next two generators.

The products of distinct generators have different characters under
conjugation, so all 64 are independent. A biquaternion algebra has dimension
16. The radicand is therefore a nonsquare in the division algebra. The
quadratic extension gives a point of the quadric and preserves division.
-/

section

/-!
# Reduction of Kaplansky's conjecture to Merkurjev's biquaternion index-preservation theorem

Kaplansky conjectured that every finite $u$-invariant of a field of characteristic not $2$ is a
power of $2$. Merkurjev disproved this by constructing a field of $u$-invariant $6$ via an
iterated tower of function fields of $7$-dimensional quadrics preserving a biquaternion division
algebra.

This reduction formalizes the complete Merkurjev tower construction in `main`: starting from a
countable field with a biquaternion division algebra (`H1`) and Merkurjev's one-step index
preservation theorem over $7$-dimensional diagonal forms (`H2`), we extract countable subfields
along an $\omega$-chain killing all $7$-dimensional forms by Cantor dovetailing, pass to the
direct limit field, show the biquaternion algebra remains a division algebra over the direct limit
(hence its $6$-dimensional Albert form is anisotropic), show every form of dimension $\ge 7$ is
isotropic, deduce `IsUInvariant 6`, and observe that $6$ is not a power of $2$.
-/

namespace OMA.ReusedKaplanskyReduction

open KaplanskyUInvariant QuadraticMap QuadraticForm
open scoped TensorProduct

/-- Merkurjev's index preservation theorem [Merkurjev1989]: if `QuaternionAlgebra K a 0 b ⊗[K]
QuaternionAlgebra K c 0 d` has no zero divisors over a field `K` of characteristic not `2`, then for
every `7`-dimensional diagonal quadratic form `∑ i, w i * x_i ^ 2` over `K`, there exists a field
extension `L / K` in which this `7`-dimensional form becomes isotropic while the base-changed
biquaternion algebra still has no zero divisors. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a b c d : K),
    NoZeroDivisors (QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d) →
    ∀ w : Fin 7 → K,
      ∃ (L : Type) (_ : Field L) (f : K →+* L),
        (∃ v : Fin 7 → L, v ≠ 0 ∧ ∑ i : Fin 7, f (w i) * v i ^ 2 = 0) ∧
        NoZeroDivisors (QuaternionAlgebra L (f a) 0 (f b) ⊗[L] QuaternionAlgebra L (f c) 0 (f d))

end OMA.ReusedKaplanskyReduction

end

section

open scoped TensorProduct
namespace KaplanskySeed

/-- Base change of a tensor product distributes over both factors, also for
noncommutative algebras. -/
noncomputable def tensor_basechange (K L A B : Type*) [CommRing K] [CommRing L]
    [Ring A] [Ring B] [Algebra K L] [Algebra K A] [Algebra K B] :
    L ⊗[K] (A ⊗[K] B) ≃ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.distribBaseChange K L A B)
    (by simp [Algebra.TensorProduct.one_def])
    ((LinearMap.map_mul_iff _).mpr <| by ext; simp)

end KaplanskySeed

end

section

open scoped TensorProduct
open Module

namespace KaplanskySeed

/-- Scalar extension of a quaternion algebra applies the field inclusion to
each parameter and each coordinate. -/
noncomputable def quaternion_basechange (K L : Type*) [Field K] [Field L] [Algebra K L]
    (a b c : K) :
    L ⊗[K] QuaternionAlgebra K a b c ≃ₐ[L]
      QuaternionAlgebra L (algebraMap K L a) (algebraMap K L b) (algebraMap K L c) := by
  classical
  let f := algebraMap K L
  let Q := QuaternionAlgebra K a b c
  let T := QuaternionAlgebra L (f a) (f b) (f c)
  let incl : Q →ₗ[K] T :=
    { toFun := fun x => ⟨f x.re,f x.imI,f x.imJ,f x.imK⟩
      map_add' := by intro x y; ext <;> simp [Q,T]
      map_smul' := by
        intro k x
        ext <;> change f (k * _) = k • f _ <;> rw [Algebra.smul_def] <;> exact map_mul f k _ }
  have one : incl 1=1 := by ext <;> simp [incl,Q,T]
  have mul (x y : Q) : incl (x*y) = incl x*incl y := by
    rcases x with ⟨_,_,_,_⟩
    rcases y with ⟨_,_,_,_⟩
    simp [incl,Q,T,QuaternionAlgebra.mk_mul_mk]
  let extended := incl.liftBaseChange L
  have surj : Function.Surjective extended := by
    rintro ⟨x,y,z,t⟩
    refine ⟨(x ⊗ₜ[K] (⟨1,0,0,0⟩ : Q)) + (y ⊗ₜ[K] (⟨0,1,0,0⟩ : Q)) +
      (z ⊗ₜ[K] (⟨0,0,1,0⟩ : Q)) + (t ⊗ₜ[K] (⟨0,0,0,1⟩ : Q)),?_⟩
    ext <;> simp [extended,incl,Q,T]
  have dim : finrank L (L ⊗[K] Q) = finrank L T :=
    (finrank_eq_card_basis ((QuaternionAlgebra.basisOneIJK a b c).baseChange L)).trans
      (finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (f a) (f b) (f c))).symm
  let : FiniteDimensional L (L ⊗[K] Q) := Module.Finite.of_basis ((QuaternionAlgebra.basisOneIJK a b c).baseChange L)
  let e : (L ⊗[K] Q) ≃ₗ[L] T := LinearEquiv.ofBijective extended
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩
  refine Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct e ?_ ?_
  · intro r s x y
    change extended ((r*s) ⊗ₜ[K] (x*y)) = extended (r ⊗ₜ[K] x) * extended (s ⊗ₜ[K] y)
    simp [extended,mul,smul_smul,mul_comm r s]
  · change extended (1 ⊗ₜ[K] 1) = 1
    simp [extended,one]

end KaplanskySeed

end

section

open scoped TensorProduct

namespace KaplanskySeed

/-- Extending scalars in the biquaternion algebra commutes with extending all
four of its Hilbert symbol parameters along the field inclusion. -/
noncomputable def biquaternion_basechange (K L : Type*) [Field K] [Field L] [Algebra K L]
    (a b c d : K) :
    L ⊗[K] (QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d) ≃ₐ[L]
      QuaternionAlgebra L (algebraMap K L a) 0 (algebraMap K L b) ⊗[L]
      QuaternionAlgebra L (algebraMap K L c) 0 (algebraMap K L d) := by
  let changeQ (u v : K) : L ⊗[K] QuaternionAlgebra K u 0 v ≃ₐ[L]
      QuaternionAlgebra L (algebraMap K L u) 0 (algebraMap K L v) := by
    exact cast (congrArg (fun z : L => L ⊗[K] QuaternionAlgebra K u 0 v ≃ₐ[L]
      QuaternionAlgebra L (algebraMap K L u) z (algebraMap K L v))
      (map_zero (algebraMap K L))) (quaternion_basechange K L u 0 v)
  exact (tensor_basechange K L _ _).trans (Algebra.TensorProduct.congr (changeQ a b) (changeQ c d))

end KaplanskySeed

end

section

/-!
For the diagonal characteristic-not-two case of the proof of EKM, Theorem
30.5, a right polynomial lattice is constructed from ordered Clifford
monomials. A generator for the lattice simultaneously conjugates the given
family to polynomials. Coefficient comparison then descends one variable.
-/

section

open Polynomial
namespace KaplanskyTower

/-- A nonzero additive subgroup of the polynomial ring over a division ring, closed under
right multiplication, is generated on the right by a monic polynomial. -/
theorem polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p*q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u*q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by
    obtain ⟨p,hp,notzero⟩ := nonzero
    exact ⟨p.natDegree,p,hp,notzero,rfl⟩
  obtain ⟨p,hp,np,degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)),degr]
  refine ⟨u,inI,mon,?_⟩
  intro v hv
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by
    have h := I.sub_mem hv (right u inI (v /ₘ u))
    rw [eq_sub_of_add_eq sum]
    exact h
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree :=
      Nat.find_min' inhabited ⟨v %ₘ u,inside,ne,rfl⟩
    omega
  exact ⟨v /ₘ u,by simpa [zero] using sum.symm⟩

/-- A fractional right polynomial ideal over a division ring is principal whenever it admits
a common left denominator. No centrality assumption on that denominator is needed. -/
theorem principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u*j p := by
  classical
  obtain ⟨c,hc,denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c⁻¹ * j (x+y) ∈ L
        simpa only [map_add,mul_add] using L.add_mem hx hy
      neg_mem' := by
        intro x hx
        change c⁻¹ * j (-x) ∈ L
        simpa only [map_neg,mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p*q ∈ I := by
    change c⁻¹ * j (p*q) ∈ L
    rw [map_mul,← mul_assoc]
    exact right _ hp _
  have inhabited : ∃ p ∈ I,p ≠ 0 := by
    obtain ⟨x,hx,xne⟩ := nonzero
    obtain ⟨a,ha⟩ := denom _ hx
    refine ⟨a,?_,?_⟩
    · change c⁻¹*j a ∈ L
      rwa [ha,inv_mul_cancel_left₀ hc]
    · intro az
      rw [az,map_zero] at ha
      exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p,hp,mon,gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹*j p,hp,mul_ne_zero (inv_ne_zero hc) nonzeroP,?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := denom x hx
  have eq : c⁻¹*j v = x := by rw [hv,inv_mul_cancel_left₀ hc]
  have mem : v ∈ I := by change c⁻¹*j v ∈ L; rwa [eq]
  obtain ⟨q,hq⟩ := gen v mem
  exact ⟨q, by rw [← eq,hq,map_mul,mul_assoc]⟩

/-- A family preserving the same fractional lattice can be conjugated simultaneously
into the polynomial ring. -/
theorem simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y*x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹*y*u := by
  obtain ⟨u,hu,une,gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u,une,?_⟩
  intro y hy
  obtain ⟨p,eq⟩ := gen (y*u) (stable y hy u hu)
  exact ⟨p,by rw [mul_assoc,eq,inv_mul_cancel_left₀ une]⟩

end KaplanskyTower

end

section

namespace KaplanskyStraight

/-- Ordered products of an anticommuting family are stable, up to central
coefficients, under left multiplication by every family member. -/
theorem stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ words : List E, 1∈words ∧ ∀ y∈ys, ∀ u∈words,
      ∃ v∈words,∃ c:R,y*u=v*algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1],by simp,by simp⟩
  | cons a ys ih =>
    obtain ⟨comm,rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail,one,stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a*v)
    have old {v:E} (h:v∈tail) : v∈all := List.mem_append_left _ h
    have new {v:E} (h:v∈tail) : a*v∈all := List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)
    refine ⟨all,old one,?_⟩
    intro y hy u hu
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y*u,new h,1,by simp⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨c,hc⟩ := square y (List.mem_cons_self)
        exact ⟨v,old hv,c,by rw [←mul_assoc,hc,Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v,hv,c,hc⟩ := stable y hy u h
        exact ⟨v,old hv,c,hc⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨w,hw,c,hc⟩ := stable y hy v hv
        exact ⟨a*w,new hw,-c,by rw [←mul_assoc,comm y hy,neg_mul,mul_assoc,hc,←mul_assoc,map_neg,mul_neg]⟩

end KaplanskyStraight

end

section

namespace KaplanskyStraight
open Polynomial

/-- The right polynomial span of the finite Clifford monomials is a
nonzero stable lattice with a common denominator. -/
theorem stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r:R, ∃p, j p = algebraMap R E r)
    (clear : ∀ w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ L : AddSubgroup E, (1:E)∈L ∧
      (∀ x∈L,∀p : Polynomial D,x*j p∈L) ∧
      (∃c:E,c≠0 ∧ ∀x∈L,∃p,j p=c*x) ∧
      ∀y∈ys,∀x∈L,y*x∈L := by
  classical
  obtain ⟨words,one,stable⟩ := stable_words ys anti square
  let A : Set E := {x | ∃ v∈words, ∃ p : Polynomial D, x = v*j p}
  let L := AddSubgroup.closure A
  have term (v : E) (hv:v∈words) (p : Polynomial D) : v*j p∈L :=
    AddSubgroup.subset_closure ⟨v,hv,p,rfl⟩
  obtain ⟨c,nz,clears⟩ := clear words
  refine ⟨L,by simpa using term 1 one 1,?_,⟨c,nz,?_⟩,?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      simpa [map_mul,mul_assoc] using term v hv (q*p)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨p,hp⟩ := clears v hv
      exact ⟨p*q,by rw [map_mul,hp,mul_assoc]⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,by rw [map_add,hp,hq,mul_add]⟩
    | neg x _ hx =>
      obtain ⟨p,hp⟩ := hx
      exact ⟨-p,by rw [map_neg,hp,mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨w,hw,b,hb⟩ := stable y hy v hv
      obtain ⟨p,hp⟩ := as_poly b
      rw [←mul_assoc,hb,←hp,mul_assoc,←map_mul]
      exact term w hw _
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg x _ hx => rw [mul_neg]; exact L.neg_mem hx

end KaplanskyStraight

end

section

namespace KaplanskyStraight
open Polynomial

theorem constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D)
    (h : q*q = C a) : q = C (q.coeff 0) := by
  by_cases q0 : q=0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h,natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
theorem components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p*p = C u * X^2+C v) :
    p.coeff 1*p.coeff 1 = u ∧ p.coeff 0*p.coeff 0 = v ∧
      p.coeff 1*p.coeff 0 = -(p.coeff 0*p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p=0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X^2+C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [←h,hd] at bound
    omega
  have hi : p.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ] at third
  change p.coeff 0*p.coeff 2 + p.coeff 1*p.coeff 1 + p.coeff 2*p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third,first,eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

end KaplanskyStraight

end

section

namespace KaplanskyStraight
open Polynomial

theorem step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀r : R,∃p,j p=algebraMap R E r)
    (clear : ∀w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀i,∃c:R,j (C (a i))=algebraMap R E c)
    (curScalar : ∃c:R,j (C u*X^2+C v)=algebraMap R E c)
    (osq : ∀i,old i*old i=j (C (a i))) (ysq : y*y=j (C u*X^2+C v))
    (anti : ∀i k,i≠k → old i*old k=-(old k*old i)) (cross : ∀i,old i*y=-(y*old i)) :
    ∃g : Fin m → D,∃b c:D, (∀i,g i*g i=a i) ∧ b*b=u ∧ c*c=v ∧ b*c=-(c*b) ∧
      (∀i k,i≠k → g i*g k=-(g k*g i)) ∧ (∀i,g i*b=-(b*g i)) ∧ (∀i,g i*c=-(c*g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b*a = -(a*b) := List.pairwise_cons.mpr ⟨by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact cross i, List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃r:R,w*w=algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [osq]; exact scalar i
  obtain ⟨L,one,closed,den,stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k,k0,hk⟩ := KaplanskyTower.simultaneous_polynomial j inj L ⟨1,one,one_ne_zero⟩ closed den {z | z∈ys} stable
  let conj (z : E) := k⁻¹*z*k
  have mul (x z : E) : conj x*conj z = conj (x*z) := by simp [conj,mul_assoc,k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃c:R,j p=algebraMap R E c) : conj (j p)=j p := by
    obtain ⟨c,hc⟩ := hp
    rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc,Algebra.commutes,←mul_assoc,inv_mul_cancel₀ k0,one_mul]
  obtain ⟨Y,hY⟩ := hk y (List.mem_cons_self)
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i=C (a i) := by
    apply inj
    rw [map_mul,hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y*Y=C u*X^2+C v := by
    apply inj
    rw [map_mul,hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p=conj x) (hq : j q=conj z) (xz:x*z=-(z*x)) :
      p*q=-(q*p) := by
    apply inj
    rw [map_neg,map_mul,map_mul,hp,hq,mul,mul,xz,neg]
  obtain ⟨b2,c2,bc⟩ := components_of_square Y u v Ysq
  refine ⟨g,Y.coeff 1,Y.coeff 0,fun i => ?_,b2,c2,bc,?_,?_,?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i)
    rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

end KaplanskyStraight

end

end

section

namespace KaplanskyIndex
open Finset

/-- Nonzero simultaneous eigenvectors with distinct eigenvalue profiles are
linearly independent. The operators need only be diagonal on the given family. -/
theorem independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b,hb,ne⟩ := possible
      obtain ⟨j,dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by
        simp [U,eig,sub_smul]
      have rel := congrArg U zero
      simp only [map_sum,map_smul,action,smul_smul,map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb,sub_self,mul_zero,zero_smul,add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm,hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun b hb => by by_contra bad; exact possible ⟨b,hb,bad⟩⟩
      rw [single,Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

end KaplanskyIndex

namespace KaplanskyIndex

/-- Six pairwise anticommuting units give sixty-four independent Clifford monomials.
Conjugation by each generator reads one sign of a monomial's eigenvalue profile. -/
theorem sixtyfour_le_finrank_of_anticommuting {K A : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] (g : Fin 6 → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    64 ≤ Module.finrank K A := by
  classical
  let flip (k : Fin 6) (l : List (Fin 6)) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Fin 64) := (List.finRange 6).filter (fun j => m.val.testBit j.val)
  let word (l : List (Fin 6)) := (l.map g).prod
  have move (k : Fin 6) (l : List (Fin 6)) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip,word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j::l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc,anti k j (Ne.symm eq),neg_mul,mul_assoc,ih]
        cases flip k l <;> simp [eq,mul_assoc]
  let v (m : Fin 64) : A := word (letters m)
  let T (k : Fin 6) : A →ₗ[K] A := {
    toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
    map_add' := fun _ _ => by simp [mul_add,add_mul]
    map_smul' := fun r x => by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  }
  let χ (m : Fin 64) (k : Fin 6) : K := if flip k (letters m) then -1 else 1
  have eig (m : Fin 64) (k : Fin 6) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ,v,h,mul_assoc,neg_mul]
  let decode (f : Fin 6 → Bool) : ℕ :=
    let parity := (List.finRange 6).foldr (fun i b => Bool.xor (f i) b) false
    ((List.finRange 6).map (fun k => if Bool.xor (f k) parity then 2 ^ k.val else 0)).sum
  have inverse : ∀ m : Fin 64, decode (fun k => flip k (letters m)) = m.val := by decide
  have sep {a b : Fin 64} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq))
      · rfl
    exact ne (Fin.ext ((inverse a).symm.trans ((congrArg decode flags).trans (inverse b))))
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

end KaplanskyIndex

namespace KaplanskyIndex
open scoped TensorProduct
open Polynomial

/-- A biquaternion algebra cannot represent the six nondegenerate generators
of an even Clifford algebra in rank seven. -/
theorem no_biquaternion_clifford_generators {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d : K) (weight : Fin 6 → K) (nz : ∀ i, weight i ≠ 0) :
    ¬ ∃ x : Fin 6 → (QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d),
      (∀ i, x i ^ 2 = algebraMap K _ (weight i)) ∧
      ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x,square,anti⟩
  let D := QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d
  have ux (i : Fin 6) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [square]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K D)
  let g (i : Fin 6) := (ux i).unit
  have size : Module.finrank K D = 16 := by
    rw [show Module.finrank K D = _ from Module.finrank_tensorProduct,
      QuaternionAlgebra.finrank_eq_four,QuaternionAlgebra.finrank_eq_four]
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (by rw [size]; decide : 0 < Module.finrank K D)
  have : FiniteDimensional K D := Module.finite_of_finrank_pos (by rw [size]; decide : 0 < Module.finrank K D)
  have dim : 64 ≤ Module.finrank K D := sixtyfour_le_finrank_of_anticommuting (K := K) g (fun i j h =>
    by simpa [g] using anti i j h)
  rw [size] at dim
  exact (by decide : ¬ 64 ≤ 4 * 4) dim

end KaplanskyIndex

namespace KaplanskyIndex
open scoped TensorProduct
open QuadraticMap CliffordAlgebra

end KaplanskyIndex

end

section

/-! A rational-parameter pencil extracts a Clifford frame from any square root on the affine chart, by iterating the one-variable straightening argument in EKM, Theorem 30.5. -/

section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

/-- Purely transcendental extension preserves the absence of zero divisors,
including for noncommutative coefficient algebras. -/
theorem ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [NoZeroDivisors A] : NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f := by
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap
      (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  let _ : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul,
        map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A),
      p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]
      rfl
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu,hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p,u,hp,hu⟩ := clear x
  obtain ⟨q,v,hq,hv⟩ := clear y
  have uv : u*v=0 := hf (by
    rw [map_mul,hu,hv,map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,xy,smul_zero,smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hq))

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The coefficientwise embedding of an algebra polynomial ring into its
scalar extension by the rational function field. -/
noncomputable def polynomialImage : A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

theorem polynomialImage_injective : Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

theorem polynomialImage_C (a : A) : polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage,Algebra.TensorProduct.includeLeft_apply]

theorem polynomialImage_map (p : K[X]) : polynomialImage K A (p.map (algebraMap K A)) =
    (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1:A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1:A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply,polyEquivTensor_symm_apply_tmul_eq_smul,one_smul]
  simp [polynomialImage, h]

/-- A finite list of rational scalar extensions admits one nonzero scalar polynomial
whose product with every member belongs to the polynomial algebra. -/
theorem polynomialImage_clear (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) :
      j (p.map (algebraMap K A)*u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1,0,one_ne_zero,by simp⟩
    | tmul r d =>
      refine ⟨r.denom,r.num.map (algebraMap K A) * C d,r.denom_ne_zero,?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,den]
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q.map (algebraMap K A)*u + p.map (algebraMap K A)*v,mul_ne_zero hp hq,?_⟩
      rw [map_add,mult,mult,hu,hv,smul_smul,smul_smul,mul_comm (s q),map_mul,smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p,hp,h⟩ := this
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨q,hq⟩ := h x hx
    refine ⟨q,?_⟩
    rw [show polynomialImage K A q = s p • x from hq,Algebra.smul_def]
    rfl
  induction xs with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,u,hp,hu⟩ := clear x
    obtain ⟨q,hq,htail⟩ := ih
    refine ⟨p*q, mul_ne_zero hp hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A)*u,by rw [mult,hu,smul_smul,mul_comm (s q),map_mul]⟩
    · obtain ⟨v,hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A)*v,by rw [mult,hv,smul_smul,map_mul]⟩


/-- The same common denominator as a central nonzero element of the tensor algebra. -/
theorem polynomialImage_clear_central [Nontrivial A] (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z*x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p,hp,h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := by
    intro hz
    have zeroP := polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))
    apply hp
    exact Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
      (zeroP.trans (Polynomial.map_zero _).symm)
  exact ⟨z,nz,Algebra.commutes _,h,p,eq⟩

end KaplanskyTrans

end

section

open scoped TensorProduct
open Polynomial
namespace KaplanskyStraight

/-- Over a rational-function extension of a finite division algebra, an anticommuting
family with one quadratic square specializes to a family with two more constant terms. -/
theorem ratFunc_step {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] {m : ℕ} (c : Fin m → K) (b a : K)
    (old : Fin m → RatFunc K ⊗[K] D) (y : RatFunc K ⊗[K] D)
    (osq : ∀ i, old i*old i = algebraMap (RatFunc K) _ (RatFunc.C (c i)))
    (ysq : y*y = algebraMap (RatFunc K) _ (RatFunc.C b*RatFunc.X^2+RatFunc.C a))
    (anti : ∀ i k, i ≠ k → old i*old k = -(old k*old i))
    (cross : ∀ i, old i*y = -(y*old i)) :
    ∃ g : Fin m → D, ∃ v w : D,
      (∀ i, g i*g i=algebraMap K D (c i)) ∧ v*v=algebraMap K D b ∧ w*w=algebraMap K D a ∧
      v*w=-(w*v) ∧ (∀ i k, i ≠ k → g i*g k=-(g k*g i)) ∧
      (∀ i, g i*v=-(v*g i)) ∧ (∀ i, g i*w=-(w*g i)) := by
  let E := RatFunc K ⊗[K] D
  let j := (KaplanskyTrans.polynomialImage K D).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  let : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K D)) = algebraMap K[X] E p :=
    KaplanskyTrans.polynomialImage_map K D p
  have i1 (k : K) : j (C (algebraMap K D k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K D b)*X^2+C (algebraMap K D a)) =
      algebraMap (RatFunc K) E (RatFunc.C b*RatFunc.X^2+RatFunc.C a) := by
    have h := central (C b*X^2+C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1:E) ≠ 0 := fun h => one_ne_zero
    (KaplanskyTrans.polynomialImage_injective K D (((map_one j).trans h).trans (map_zero j).symm))
  let : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  let : NoZeroDivisors E := KaplanskyTrans.ratFunc_noZeroDivisors K D
  let : IsDomain E := NoZeroDivisors.to_isDomain E
  let : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  apply step (R := K[X]) j (KaplanskyTrans.polynomialImage_injective K D)
    (fun p => ⟨_,central p⟩) ?_ (fun i => algebraMap K D (c i))
    (algebraMap K D b) (algebraMap K D a) old y ?_ ?_ ?_ ?_ anti cross
  · intro words
    obtain ⟨z,nz,hc,mem,p,hp⟩ := KaplanskyTrans.polynomialImage_clear_central K D words
    exact ⟨z,nz,mem⟩
  · intro i
    exact ⟨C (c i), by simpa using central (C (c i))⟩
  · refine ⟨C b*X^2+C a,?_⟩
    rw [i2]
    change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
    simp [RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  · intro i
    exact (osq i).trans (i1 _).symm
  · exact ysq.trans i2.symm

end KaplanskyStraight

end

section

open scoped TensorProduct
open Polynomial

namespace KaplanskyTrans

universe u

/-- A list of square roots with the Clifford anticommutation relations. -/
abbrev Frame {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ} (c : Fin n → K) :=
  ∃ g : Fin n → A, (∀ i, g i*g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i*g j = -(g j*g i)

theorem noncomm_basechange (K S T A : Type u) [Field K] [Field S] [Field T]
    [Ring A] [Algebra K A] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] :
    Nonempty ((T ⊗[K] A) ≃ₐ[T] T ⊗[S] (S ⊗[K] A)) :=
  ⟨AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S T T A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)⟩

/-- Unfold the variables of a diagonal affine pencil, preserving the
algebra and recovering a whole Clifford frame from one square root. -/
theorem pencil_induction
    (step : ∀ (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
        [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K),
      Frame (A := RatFunc K ⊗[K] A)
        (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
          (fun i => algebraMap K (RatFunc K) (c i))) →
      Frame (A := A) (Fin.cons a (Fin.cons b c))) (n : ℕ) (K A : Type u)
    [Field K] [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (a : K) (c : Fin n → K) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (t : Fin n → T) (δ : T),
      NoZeroDivisors (T ⊗[K] A) ∧
      δ = algebraMap K T a + ∑ i, algebraMap K T (c i) * t i ^ 2 ∧
      (∀ x : T ⊗[K] A, x*x = algebraMap T _ δ → Frame (A := A) (Fin.cons a c)) := by
  induction n generalizing K A with
  | zero =>
    let e := Algebra.TensorProduct.lid K A
    refine ⟨K, inferInstance, inferInstance, Fin.elim0, a,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), by simp, ?_⟩
    intro x hx
    refine ⟨fun _ => e x, ?_, ?_⟩
    · intro i
      have hi : i=0 := Fin.ext (by omega)
      subst i
      change e x * e x = algebraMap K A a
      rw [←map_mul, hx,e.commutes]
    · intro i j ne
      exact (ne (Fin.ext (by omega))).elim
  | succ n ih =>
    let S := RatFunc K
    let B := S ⊗[K] A
    let k := algebraMap K S
    let a' : S := k (c 0) * RatFunc.X ^ 2 + k a
    let c' (i : Fin n) := k (c i.succ)
    let _ : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      K S A k.injective
    obtain ⟨T, fT, algS, ts, δ, hd, value, lift⟩ := ih S B a' c'
    let j := algebraMap S T
    let _ : Algebra K T := (j.comp k).toAlgebra
    let _ : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := noncomm_basechange K S T A
    let _ := hd
    refine ⟨T, fT, inferInstance, Fin.cons (j RatFunc.X) ts, δ,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), ?_, ?_⟩
    · rw [value, Fin.sum_univ_succ]
      simp only [a', c', map_add, map_mul, map_pow, Fin.cons_zero, Fin.cons_succ]
      change j (k (c 0))*j RatFunc.X^2 + j (k a) + _ = j (k a) + (j (k (c 0))*j RatFunc.X^2 + _)
      ac_rfl
    · intro x hx
      have found := lift (e x) (by rw [←map_mul,hx,e.commutes])
      have descent := step K A a (c 0) (fun i => c i.succ) found
      have tu : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
      rwa [tu] at descent

end KaplanskyTrans

end

section

namespace KaplanskyTrans

theorem anticommuting_cons {A : Type*} [Ring A] {n : ℕ} (a : A) (v : Fin n → A)
    (old : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    (cross : ∀ i, v i * a = -(a * v i)) :
    let g : Fin (n+1) → A := Fin.cons a v
    ∀ i j, i ≠ j → g i * g j = -(g j * g i) := by
  intro g i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact False.elim (h rfl)
  · intro _
    exact (neg_neg _).symm.trans (congrArg Neg.neg (cross j)).symm
  · intro _
    exact cross i
  · intro h
    exact old i j fun eq => h (congrArg Fin.succ eq)

universe u

theorem frame_of_parts {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (a b : K) (r : Fin n → K) (g : Fin n → A) (v u : A)
    (old : ∀ i, g i*g i=algebraMap K A (r i)) (sqv : v*v=algebraMap K A b)
    (squ : u*u=algebraMap K A a) (pair : v*u=-(u*v))
    (anti : ∀ i j, i ≠ j → g i*g j=-(g j*g i))
    (yv : ∀ i, g i*v=-(v*g i)) (yu : ∀ i, g i*u=-(u*g i)) :
    Frame (A := A) (Fin.cons a (Fin.cons b r)) := by
  let h : Fin (n+1) → A := Fin.cons v g
  refine ⟨Fin.cons u h, ?_, anticommuting_cons u h (anticommuting_cons v g anti yv) ?_⟩
  · exact Fin.cases squ (Fin.cases sqv old)
  · exact Fin.cases pair yu

end KaplanskyTrans

end

section

open scoped TensorProduct
namespace KaplanskyTrans
universe u

/-- Integrate a six-generator obstruction and successive univariate pencil
straightenings into the affine equation of the original seven-dimensional form. -/
theorem rank_seven_radicand
    (step : ∀ (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
        [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K),
      Frame (A := RatFunc K ⊗[K] A)
        (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
          (fun i => algebraMap K (RatFunc K) (c i))) →
      Frame (A := A) (Fin.cons a (Fin.cons b c)))
    (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A]
    (w : Fin 7 → K) (nw : ∀ i, w i ≠ 0)
    (obstruction : ∀ (v : Fin 6 → K), (∀ i, v i ≠ 0) →
      ¬ ∃ g : Fin 6 → A, (∀ i, (g i)^2 = algebraMap K A (v i)) ∧
        ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (tail : Fin 6 → T) (δ : T),
      NoZeroDivisors (T ⊗[K] A) ∧
      algebraMap K T (w 0) * δ + ∑ i, algebraMap K T (w i.succ) * tail i^2 = 0 ∧
      ∀ x : T ⊗[K] A, x*x ≠ algebraMap T _ δ := by
  let v (i : Fin 6) : K := -(w i.succ / w 0)
  have vanish i : w 0*v i= -w i.succ := by
    simp only [v, mul_neg]
    rw [mul_comm, div_mul_cancel₀ _ (nw 0)]
  obtain ⟨T, fT, al, ts, δ, hd, val, extract⟩ :=
    pencil_induction step 5 K A (v 0) (fun j => v j.succ)
  let f := algebraMap K T
  refine ⟨T,fT,al,Fin.cons 1 ts,δ,hd,?_,?_⟩
  · change f (w 0) * δ + ∑ i, f (w i.succ) * (Fin.cons (α := fun _ => T) 1 ts i)^2 = 0
    have vm (i : Fin 6) : f (w 0) * f (v i) = -f (w i.succ) := by
      rw [←map_mul, vanish, map_neg]
    rw [Fin.sum_univ_succ, Fin.cons_zero, val]
    simp only [Fin.cons_succ, one_pow,mul_one]
    change f (w 0) * (f (v 0) + ∑ i, f (v i.succ) * ts i ^ 2) + _ = 0
    rw [mul_add, Finset.mul_sum, vm]
    simp_rw [←mul_assoc, vm, neg_mul]
    rw [Finset.sum_neg_distrib]
    ring
  · intro x hx
    obtain ⟨g, sqr, anti⟩ := extract x hx
    apply obstruction v (fun i => neg_ne_zero.mpr (div_ne_zero (nw i.succ) (nw 0)))
    refine ⟨g, ?_, anti⟩
    intro i
    have tu : Fin.cons (v 0) (fun j => v j.succ) = v := Fin.cons_self_tail v
    simpa only [sq,tu] using sqr i

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open scoped TensorProduct
universe u

theorem frame_step (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  let _ := NoZeroDivisors.to_isDomain A
  let _ := divisionRingOfFiniteDimensional K A
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := KaplanskyStraight.ratFunc_step
    c b a (fun i => g i.succ) (g 0)
    (fun i => sqs i.succ) (sqs 0)
    (fun i j ne => anti i.succ j.succ (fun h => ne (Fin.succ_injective n h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  exact frame_of_parts a b c h v u hh hv hu pair ha hy hz

/-- For a seven-variable nondegenerate diagonal form, the affine chart's
radicand is a nonsquare in the scalar-extended algebra whenever that
algebra cannot contain six anticommuting roots of nonzero squares. -/
theorem nonsquare_chart (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] (w : Fin 7 → K) (nw : ∀ i, w i ≠ 0)
    (obstruction : ∀ (v : Fin 6 → K), (∀ i, v i ≠ 0) →
      ¬ ∃ g : Fin 6 → A, (∀ i, (g i)^2 = algebraMap K A (v i)) ∧
        ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (tail : Fin 6 → T) (δ : T),
      NoZeroDivisors (T ⊗[K] A) ∧
      algebraMap K T (w 0)*δ + ∑ i, algebraMap K T (w i.succ)*tail i^2 = 0 ∧
      ∀ x : T ⊗[K] A, x*x ≠ δ ⊗ₜ[K] (1 : A) :=
  rank_seven_radicand (@frame_step) K A w nw obstruction

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open scoped TensorProduct

theorem biquaternion_chart (K : Type) [Field K] [NeZero (2 : K)] (a b c d : K) :
    let D : Type := QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d
    NoZeroDivisors D → ∀ w : Fin 7 → K, (∀ i, w i ≠ 0) →
      ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (tail : Fin 6 → T) (δ : T),
        NoZeroDivisors (T ⊗[K] D) ∧
        algebraMap K T (w 0) * δ + ∑ i, algebraMap K T (w i.succ) * tail i ^ 2 = 0 ∧
        ∀ x : T ⊗[K] D, x*x ≠ δ ⊗ₜ[K] (1 : D) := by
  intro D hD w hw
  let _ := hD
  have size : Module.finrank K D = 16 := by
    rw [show Module.finrank K D = _ from Module.finrank_tensorProduct,
      QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  let _ : Nontrivial D := Module.nontrivial_of_finrank_pos (by rw [size]; decide : 0 < Module.finrank K D)
  let _ : FiniteDimensional K D := Module.finite_of_finrank_pos (by rw [size]; decide : 0 < Module.finrank K D)
  exact nonsquare_chart K D w hw (KaplanskyIndex.no_biquaternion_clifford_generators a b c d)

end KaplanskyTrans

end

end

section

namespace KaplanskyQuadric

/-- Over a division ring, a central quadratic extension has no zero divisors
exactly when its radicand has no square root in the division ring. This
coordinate calculation uses the coefficient order arising from a central
indeterminate and does not require the division ring to commute. -/
theorem quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right
        exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 := by
      apply (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 := by
      apply (mul_eq_zero.mp (show b * (u * d + c) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag))
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real
      rw [sub_mul, sub_eq_neg_add]
      exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left
      (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

end KaplanskyQuadric

end

section

namespace KaplanskyQuadric
open scoped TensorProduct

/-- Scalar extension to a quadratic algebra preserves division precisely
when the radicand has no square root in the original division algebra. -/
theorem nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔
      ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl
    have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
        (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩
    · rintro ⟨rfl, rfl⟩
      simp [pair]
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v
      refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) :
      pair a b * pair c d = pair (a*c+b*algebraMap K D δ*d) (a*d+b*c) := by
    have ww : w*w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b*d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre,him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor
    intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x
    obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

end KaplanskyQuadric

end

section

namespace KaplanskyQuadric
open scoped TensorProduct
universe u v

/-- An affine chart of a diagonal quadric. A nonsquare radicand in the division algebra
gives a field over which the form has a nonzero isotropic vector and the scalar-extended
algebra continues to have no zero divisors. The tail may be specialized to independent
indeterminates, with its last coordinate set equal to one. -/
theorem split_diagonal_of_no_square {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    {n : ℕ} (w : Fin (n+1) → K) (tail : Fin n → K)
    (δ : K) (value : w 0 * δ + ∑ i, w i.succ * tail i ^ 2 = 0)
    (hD : ∀ u : D, u*u ≠ algebraMap K D δ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), NoZeroDivisors (L ⊗[K] D) ∧
      ∃ v : Fin (n+1) → L, v ≠ 0 ∧ ∑ i, algebraMap K L (w i) * v i ^ 2 = 0 := by
  let Q := QuadraticAlgebra K δ 0
  have : Fact (∀ r : K, r ^ 2 ≠ δ + 0 * r) := by
    constructor
    intro r eq
    apply hD (algebraMap K D r)
    rw [← map_mul]
    congr 1
    simpa [sq] using eq
  let s : Q := QuadraticAlgebra.omega
  let f := algebraMap K Q
  have square : s ^ 2 = f δ := by simp [sq, s, f, Q, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have nonzero : s ≠ 0 := by
    intro eq
    have im := congrArg QuadraticAlgebra.im eq
    exact one_ne_zero (show (1:K) = 0 from im)
  refine ⟨Q, inferInstance, inferInstance, (nosquare_iff_quadratic_tensor δ).2 hD,
    Fin.cons s (fun i => f (tail i)), ?_, ?_⟩
  · intro eq
    exact nonzero (by simpa only [Fin.cons_zero, Pi.zero_apply] using congr_fun eq 0)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, square]
    simpa only [f, map_add, map_sum, map_pow, map_mul, map_zero] using congrArg f value

end KaplanskyQuadric

end

section

namespace KaplanskyQuadric
open scoped TensorProduct
universe u v

/-- A square-root obstruction over an intermediate extension gives a point on
the form over a further extension preserving the algebra with which we started. -/
theorem split_over_composite {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {n : ℕ} (w : Fin (n+1) → K)
    (witness : ∃ (T : Type u) (_ : Field T) (_ : Algebra K T)
        (tail : Fin n → T) (δ : T),
      NoZeroDivisors (T ⊗[K] A) ∧
      algebraMap K T (w 0) * δ + ∑ i, algebraMap K T (w i.succ) * tail i ^ 2 = 0 ∧
      ∀ x : T ⊗[K] A, x*x ≠ algebraMap T _ δ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), NoZeroDivisors (L ⊗[K] A) ∧
      ∃ v : Fin (n+1) → L, v ≠ 0 ∧ ∑ i, algebraMap K L (w i) * v i ^ 2 = 0 := by
  obtain ⟨T, fieldT, algT, tail, δ, domain, value, noSquare⟩ := witness
  let B := T ⊗[K] A
  let : Nontrivial B := nontrivial_of_ne (0 : B) (algebraMap T B δ) (by simpa only [zero_mul] using noSquare 0)
  let : IsDomain B := NoZeroDivisors.to_isDomain B
  let : DivisionRing B := divisionRingOfFiniteDimensional T B
  obtain ⟨L, fieldL, algL, h, v, nonzero, point⟩ :=
    split_diagonal_of_no_square (D := B) (fun i => algebraMap K T (w i)) tail δ value noSquare
  let : Algebra K L := ((algebraMap T L).comp (algebraMap K T)).toAlgebra
  let : IsScalarTower K T L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : (L ⊗[K] A) ≃ₐ[L] L ⊗[T] (T ⊗[K] A) := AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K T L L A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)
  exact ⟨L, fieldL, inferInstance,
    Function.Injective.noZeroDivisors e e.injective (map_zero e) (map_mul e),
    v,nonzero,point⟩

/-- The degenerate diagonal case has a rational isotropic vector. In the
nondegenerate case a nonsquare on a generic affine chart suffices. -/
theorem index_preservation_of_chart
    (chart : ∀ (K : Type) [Field K] [NeZero (2 : K)] (a b c d : K),
      let D : Type := QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d
      NoZeroDivisors D → ∀ w : Fin 7 → K, (∀ i, w i ≠ 0) →
        ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (tail : Fin 6 → T) (δ : T),
          NoZeroDivisors (T ⊗[K] D) ∧
          algebraMap K T (w 0) * δ + ∑ i, algebraMap K T (w i.succ) * tail i ^ 2 = 0 ∧
          ∀ x : T ⊗[K] D, x*x ≠ δ ⊗ₜ[K] (1 : D)) :
    OMA.ReusedKaplanskyReduction.H2 := by
  classical
  intro K _ _ a b c d domain w
  by_cases hyp : ∀ i, w i ≠ 0
  · obtain ⟨L, fieldL, algL, domainL, v, nonzero, isotropic⟩ :=
      split_over_composite w (chart K a b c d domain w hyp)
    let e := (KaplanskySeed.biquaternion_basechange K L a b c d).symm
    exact ⟨L, fieldL, algebraMap K L, ⟨v, nonzero, isotropic⟩,
      Function.Injective.noZeroDivisors e e.injective (map_zero e) (map_mul e)⟩
  · push Not at hyp
    obtain ⟨i, hi⟩ := hyp
    refine ⟨K, inferInstance, RingHom.id K, ⟨Pi.single i 1, ?_, ?_⟩, domain⟩
    · intro h
      have := congr_fun h i
      simp at this
    · apply Finset.sum_eq_zero
      intro j hj
      by_cases eq : j = i
      · simp [eq, hi]
      · simp [Pi.single_eq_of_ne eq]

end KaplanskyQuadric

end

namespace KaplanskyQuadric

/-- Index preservation for a biquaternion division algebra under splitting a seven-dimensional diagonal form. -/
theorem index_preservation : OMA.ReusedKaplanskyReduction.H2 :=
  index_preservation_of_chart KaplanskyTrans.biquaternion_chart

end KaplanskyQuadric

section

open Polynomial
open scoped BigOperators

namespace KaplanskyTower

end KaplanskyTower

open Polynomial
open scoped Polynomial BigOperators

namespace Kaplansky

end Kaplansky

open Polynomial
open scoped Polynomial BigOperators

namespace Kaplansky

end Kaplansky

open scoped BigOperators

namespace Kaplansky

end Kaplansky

open scoped BigOperators
namespace Kaplansky

end Kaplansky

open scoped Polynomial

namespace Kaplansky

end Kaplansky

namespace KaplanskyCorner
open Matrix

end KaplanskyCorner

namespace KaplanskyCorner
open Matrix

end KaplanskyCorner

section

namespace KaplanskyCentral
open QuaternionAlgebra

end KaplanskyCentral

end

section

namespace KaplanskyCentral

end KaplanskyCentral

end

section

namespace KaplanskyCentral
open scoped TensorProduct
open TensorProduct

end KaplanskyCentral

end

section

namespace KaplanskyCentral
open scoped TensorProduct

end KaplanskyCentral

end

open scoped TensorProduct
namespace KaplanskyAlbert

end KaplanskyAlbert

namespace Kaplansky

end Kaplansky

open scoped TensorProduct

namespace Kaplansky

end Kaplansky

open scoped TensorProduct

namespace KaplanskyAlbert

end KaplanskyAlbert

open scoped TensorProduct
namespace KaplanskyAlbert

end KaplanskyAlbert

end

namespace KaplanskyAlbert

end KaplanskyAlbert

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_kaplansky_conjecture_R1.H2 :=
  KaplanskyQuadric.index_preservation
