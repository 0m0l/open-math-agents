import OMAStatements.S_mo_347823
import Mathlib

-- Problem: Automorphism group of a hypersurface and its sections
-- Upstream: statements/mo-347823.lean (OMA.S_mo_347823.main)
-- Credit: @damred

/-!
# A smooth quartic plane curve as a counterexample to the characteristic-zero strengthening

Take the Fermat quartic over the complex numbers. A smooth line section has four distinct
points. The projective linear involution of the line exchanging two pairs of those points
extends to an ambient projective transformation preserving the reduced intersection. Since
it moves a point, the section is not rigid. This refutes the proposed strengthening that
drops the rigidity assumption on the original hypersurface in characteristic zero.

The proof constructs the transformation in coordinates. For the four distinct roots rᵢ,
the two-by-two matrix with rows (μ,ν), (ω,−μ) exchanges rays (1,r₀), (1,r₁) and
(1,r₂), (1,r₃), where μ=r₂r₃−r₀r₁, ν=r₀+r₁−r₂−r₃ and ω=μ(r₀+r₁)+νr₀r₁.
Nullstellensatz transfers preservation of affine zeros to the projective zero locus.
-/


namespace MO347823PlaneQuartic
open MvPolynomial OMA.S_mo_347823

noncomputable def quart : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4

lemma quart_hom : quart.IsHomogeneous 4 := by
  unfold quart
  exact (((isHomogeneous_X ℂ _).pow 4).add ((isHomogeneous_X ℂ _).pow 4)).add ((isHomogeneous_X ℂ _).pow 4)

lemma quart_ne : quart ≠ 0 := by
  intro h
  have hh := congrArg (eval (fun _ : Fin 3 => (1 : ℂ))) h
  norm_num [quart] at hh

lemma pquart (x : Fin 3 → ℂ) (i : Fin 3) :
    eval x (pderiv i quart) = 4 * (x i)^3 := by
  fin_cases i <;> norm_num [quart, pderiv_pow, pderiv_X, Pi.single_apply, Fin.ext_iff] <;> congr 2 <;> decide

lemma quart_nonsing : nonsingular (n := 2) quart := by
  intro x hx _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨i, by rw [pquart]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hi)⟩

end MO347823PlaneQuartic

namespace MO347823PlaneQuartic
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData

/-- An ambient automorphism preserving a reduced closed locus restricts to it. -/
noncomputable def closedAut {X : Scheme} (Z : Closeds X) (e : X ≅ X)
    (he : e.hom '' (Z : Set X) = Z) (hi : e.inv '' (Z : Set X) = Z) :
    (vanishingIdeal Z).subscheme ≅ (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  have h (f : X ⟶ X) (hf : f '' (Z : Set X) = Z) : I ≤ I.map f := by
    change vanishingIdeal Z ≤ (vanishingIdeal Z).map f
    rw [map_vanishingIdeal, hf]
    have hz : Closeds.closure (Z : Set X) = Z := SetLike.coe_injective Z.isClosed.closure_eq
    rw [hz]
  let f := subschemeMap I I e.hom (h _ he)
  let g := subschemeMap I I e.inv (h _ hi)
  refine ⟨f,g,?_,?_⟩
  · rw [← cancel_mono I.subschemeι]; simp [f,g]
  · rw [← cancel_mono I.subschemeι]; simp [f,g]

lemma closedAut_fac {X : Scheme} (Z : Closeds X) (e : X ≅ X)
    (he : e.hom '' (Z : Set X) = Z) (hi : e.inv '' (Z : Set X) = Z) :
    (closedAut Z e he hi).hom ≫ (vanishingIdeal Z).subschemeι =
      (vanishingIdeal Z).subschemeι ≫ e.hom := by
  simp [closedAut]

lemma closedAut_ne {X : Scheme} (Z : Closeds X) (e : X ≅ X)
    (he : e.hom '' (Z : Set X) = Z) (hi : e.inv '' (Z : Set X) = Z)
    {x : X} (hx : x ∈ Z) (hne : e.hom x ≠ x) :
    (closedAut Z e he hi).hom ≠ 𝟙 _ := by
  intro h
  have hh := closedAut_fac Z e he hi
  rw [h, Category.id_comp] at hh
  have hx' : x ∈ Set.range (vanishingIdeal Z).subschemeι := by
    rw [range_subschemeι, coe_support_vanishingIdeal]; exact hx
  obtain ⟨y,rfl⟩ := hx'
  exact hne (congrArg (fun g : (vanishingIdeal Z).subscheme ⟶ X => g y) hh.symm)

end MO347823PlaneQuartic

section Mod2

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped HomogeneousIdeal

noncomputable section
namespace MO347823PlaneQuartic
abbrev Pol := MvPolynomial (Fin 3) ℂ
abbrev Gr := homogeneousSubmodule (Fin 3) ℂ
local instance graded : GradedAlgebra Gr := MvPolynomial.gradedAlgebra

noncomputable def sub (v : Fin 3 → Pol) (h : ∀ i, (v i).IsHomogeneous 1) :
    Gr →+*ᵍ Gr where
  toRingHom := (aeval v).toRingHom
  map_mem := by
    intro n P hP
    exact (one_mul n) ▸ (show P.IsHomogeneous n from hP).aeval v h

lemma irr {f g : Gr →+*ᵍ Gr} (h : f.comp g = .id Gr) :
    Gr₊ ≤ Gr₊.map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  have hg : g x ∈ Gr₊ := HomogeneousIdeal.mem_irrelevant_of_mem Gr hi (g.map_mem hx)
  have hfg : f (g x) = x := DFunLike.congr_fun h x
  rw [← hfg]
  exact Ideal.mem_map_of_mem _ hg

noncomputable def linearAut (f g : Gr →+*ᵍ Gr)
    (h : f.comp g = .id Gr) (h' : g.comp f = .id Gr) : Proj Gr ≅ Proj Gr where
  hom := Proj.map f (irr h)
  inv := Proj.map g (irr h')
  hom_inv_id := by rw [← Proj.map_comp]; simp [h,h',Proj.map_id]
  inv_hom_id := by rw [← Proj.map_comp]; simp [h,h',Proj.map_id]

noncomputable def projBase : Proj Gr ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero Gr ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Gr 0)))

lemma map_base (f : Gr →+*ᵍ Gr) (hf : Gr₊ ≤ Gr₊.map f)
    (hc : ∀ a : ℂ, f (C a) = C a) : Proj.map f hf ≫ projBase = projBase := by
  apply (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _
  rintro ⟨i,s,hs⟩
  change Proj.awayι Gr (f s) (f.map_mem hs) i.2 ≫ Proj.map f hf ≫ projBase = _
  refine (Proj.awayι_comp_map_assoc f hf i.2 s hs projBase).trans ?_
  change _ = Proj.awayι Gr (f s) (f.map_mem hs) i.2 ≫ projBase
  dsimp only [projBase]
  erw [Proj.awayι_toSpecZero_assoc Gr s hs i.2, Proj.awayι_toSpecZero_assoc Gr (f s) (f.map_mem hs) i.2]
  simp only [← Spec.map_comp]
  congr 1
  ext a
  change Localization.mk (f (C a)) ⟨f 1, _⟩ = Localization.mk (C a) (1 : Submonoid.powers (f s))
  rw [hc]
  congr 1
  apply Subtype.ext
  exact map_one f

noncomputable def ptMap (u : Fin 3 → ℂ) : Gr →+*ᵍ Gr :=
  sub (fun i => C (u i) * X 0) (fun i => (isHomogeneous_X ℂ 0).C_mul _)

noncomputable def pt (u : Fin 3 → ℂ) (hu : u ≠ 0) : ProjectiveSpectrum Gr where
  asHomogeneousIdeal := (⊥ : HomogeneousIdeal Gr).comap (ptMap u)
  isPrime := Ideal.comap_isPrime (ptMap u) ⊥
  not_irrelevant_le h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem Gr (show 0 < 1 by decide)
      (show X i ∈ Gr 1 from isHomogeneous_X ℂ i))
    change (aeval (fun j => C (u j) * X (0 : Fin 3)) (X i) : Pol) ∈ (⊥ : Ideal Pol) at hx
    exact hi (by simpa [Ideal.mem_bot] using hx)

end MO347823PlaneQuartic

end

end Mod2

section ModA


namespace MO347823PlaneQuartic
open MvPolynomial
noncomputable section
abbrev P := MvPolynomial (Fin 3) ℂ
noncomputable def lf (a : Fin 3 → ℂ) : P := ∑ i, C (a i) * X i
lemma exists_lf {l : P} (hl : l.IsHomogeneous 1) : ∃ a, lf a = l := by
  change l ∈ homogeneousSubmodule (Fin 3) ℂ 1 at hl
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at hl
  simpa [lf, Algebra.smul_def] using hl
lemma eval_lf (a v : Fin 3 → ℂ) : eval v (lf a) = ∑ i, a i * v i := by simp [lf]
def F (v : Fin 3 → ℂ) : ℂ := v 0^4 + v 1^4 + v 2^4

/-- Every plane through the origin contains a direction off the Fermat cone. -/
lemma free_direction (a : Fin 3 → ℂ) (ha : a ≠ 0) :
    ∃ w : Fin 3 → ℂ, (∑ i, a i * w i) = 0 ∧ F w ≠ 0 := by
  by_contra! h
  have h01 := h ![a 1,-a 0,0] (by simp [Fin.sum_univ_succ]; ring)
  have h02 := h ![a 2,0,-a 0] (by simp [Fin.sum_univ_succ]; ring)
  have h12 := h ![0,a 2,-a 1] (by simp [Fin.sum_univ_succ]; ring)
  simp [F] at h01 h02 h12
  have az : a 0^4 = 0 := by linear_combination (h01 + h02 - h12) / 2
  have bz : a 1^4 = 0 := by linear_combination (h01 - h02 + h12) / 2
  have cz : a 2^4 = 0 := by linear_combination (-h01 + h02 + h12) / 2
  apply ha
  funext i
  fin_cases i <;> first | exact eq_zero_of_pow_eq_zero az | exact eq_zero_of_pow_eq_zero bz | exact eq_zero_of_pow_eq_zero cz

end
end MO347823PlaneQuartic

end ModA

section ModB

open Matrix
noncomputable section
namespace MO347823PlaneQuartic
abbrev Vec3 := Fin 3 → ℂ
def basisVec (i : Fin 3) : Vec3 := Pi.single i 1
lemma dot_basis (a : Vec3) (i : Fin 3) : a ⬝ᵥ basisVec i = a i := by simp [basisVec]
lemma good_indices {a w : Vec3} (ha : a ≠ 0) (hw : w ≠ 0) (haW : a ⬝ᵥ w = 0) :
    ∃ i j : Fin 3, a i ≠ 0 ∧ w j ≠ 0 ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  refine ⟨i,?_⟩
  change a i ≠ 0 at hi
  by_contra! h
  have hw' (j) (hj : j ≠ i) : w j = 0 := by
    by_contra hh
    exact hj ((h j hi hh).symm)
  have hwi : a i * w i = 0 := by
    rw [← haW, dotProduct, Finset.sum_eq_single i]
    · intro j _ hji; simp [hw' j hji]
    · simp
  exact hw (by funext j; by_cases hji : j = i
               · subst j; exact (mul_eq_zero.mp hwi).resolve_left hi
               · exact hw' j hji)

lemma chartPlane {a w : Vec3} (ha : a ≠ 0) (hw : w ≠ 0) (haW : a ⬝ᵥ w = 0) :
    ∃ (v z : Vec3), a ⬝ᵥ v = 0 ∧ a ⬝ᵥ z = 1 ∧
      (Matrix.of ![v,w,z]).det ≠ 0 := by
  obtain ⟨i,j,hi,hj,hij⟩ := good_indices ha hw haW
  have hk : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k,hik,hjk⟩ := hk
  let v := basisVec k - (a k / a i) • basisVec i
  let z := (a i)⁻¹ • basisVec i
  refine ⟨v, z, ?_, ?_, ?_⟩
  · simp [v,dotProduct_sub,dotProduct_smul,dot_basis,smul_eq_mul,hi]
  · simp [z,dotProduct_smul,dot_basis,smul_eq_mul,hi]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [v,z,basisVec,Matrix.det_fin_three,Pi.single_apply, Fin.ext_iff]

end MO347823PlaneQuartic

end

end ModB

section ModC

open Matrix Polynomial
noncomputable section
namespace MO347823PlaneQuartic
abbrev V := Fin 3 → ℂ
def ferm (v : V) : ℂ := v 0^4 + v 1^4 + v 2^4
def grad (v : V) : V := fun i => 4 * v i ^ 3
def seg (v w : V) : ℂ[X] :=
  (C (v 0) + C (w 0) * X)^4 + (C (v 1) + C (w 1) * X)^4 + (C (v 2) + C (w 2) * X)^4
lemma seg_deg (v w : V) (hw : ferm w ≠ 0) : (seg v w).natDegree = 4 := by
  unfold seg; compute_degree <;> first | exact hw | decide
lemma seg_eval (v w : V) (t : ℂ) : (seg v w).eval t = ferm (v + t • w) := by
  simp [seg,ferm,smul_eq_mul]; ring
lemma seg_deriv (v w : V) (t : ℂ) : (seg v w).derivative.eval t = grad (v + t • w) ⬝ᵥ w := by
  simp [seg, grad, Matrix.vec3_dotProduct,smul_eq_mul, Polynomial.derivative_pow]; ring
lemma euler4 (u : V) : grad u ⬝ᵥ u = 4 * ferm u := by
  simp [grad,ferm,Matrix.vec3_dotProduct]; ring
lemma multiples {a b v w z : V} (ha : a ⬝ᵥ v = 0) (hb : a ⬝ᵥ w = 0)
    (hc : a ⬝ᵥ z = 1) (hd : (Matrix.of ![v,w,z]).det ≠ 0)
    (hv : b ⬝ᵥ v = 0) (hw : b ⬝ᵥ w = 0) : b = (b ⬝ᵥ z) • a := by
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct_comm v, dotProduct_comm w, dotProduct_comm z, ha,hb,hc,hv,hw,smul_eq_mul]
end MO347823PlaneQuartic

end

end ModC

section ModM


open MvPolynomial AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace MO347823PlaneQuartic
abbrev V3 := Fin 3 → ℂ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Pol3 := MvPolynomial (Fin 3) ℂ
abbrev A3 := homogeneousSubmodule (Fin 3) ℂ
local instance canonicalGrading1 : GradedAlgebra (homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
def lin3 (a : V3) : Pol3 := ∑ i, C (a i) * X i
lemma lin_hom (a : V3) : (lin3 a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℂ i).C_mul _)
def pull (B : M3) : A3 →+*ᵍ A3 where
  toRingHom := (aeval (fun i => lin3 (B i))).toRingHom
  map_mem := by
    intro n P hP
    exact (one_mul n) ▸ (show P.IsHomogeneous n from hP).aeval _ (fun i => lin_hom _)
@[simp] lemma pullX (B : M3) (i : Fin 3) : pull B (X i) = lin3 (B i) := aeval_X _ _
@[simp] lemma pullC (B : M3) (a : ℂ) : pull B (C a) = C a := aeval_C _ _
lemma pull_comp (A B : M3) : (pull B).comp (pull A) = pull (A * B) := by
  apply GradedRingHom.coe_ringHom_injective
  apply ringHom_ext
  · intro r
    change pull B (pull A (C r)) = pull (A * B) (C r)
    simp
  · intro i
    change pull B (pull A (X i)) = pull (A * B) (X i)
    simp only [pullX, lin3, map_sum, map_mul, pullC, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [mul_assoc]
lemma pull_one : pull (1 : M3) = .id A3 := by
  apply GradedRingHom.coe_ringHom_injective
  apply ringHom_ext
  · intro r; exact pullC 1 r
  · intro i
    change pull (1:M3) (X i) = X i
    rw [pullX]
    simp [lin3,Matrix.one_apply]

end MO347823PlaneQuartic

end

end ModM

section ModN

open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable section
namespace MO347823PlaneQuartic
abbrev PolN := MvPolynomial (Fin 3) ℂ
abbrev GrN := homogeneousSubmodule (Fin 3) ℂ
local instance canonicalGrading2 : GradedAlgebra (homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra

/-- Transfer containment on affine complex points to all homogeneous primes. -/
lemma proj_contains (f l p : PolN)
    (h : ∀ x : Fin 3 → ℂ, eval x f = 0 → eval x l = 0 → eval x p = 0)
    (I : ProjectiveSpectrum GrN) (hf : f ∈ I.asHomogeneousIdeal.toIdeal)
    (hl : l ∈ I.asHomogeneousIdeal.toIdeal) : p ∈ I.asHomogeneousIdeal.toIdeal := by
  let J : Ideal PolN := Ideal.span {f,l}
  have le : J ≤ I.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hl'
    · exact hf
    · rw [Set.mem_singleton_iff.mp hl']; exact hl
  have hrad : p ∈ J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J]
    intro x hx
    apply h x
    · exact hx f (Ideal.subset_span (by simp))
    · exact hx l (Ideal.subset_span (by simp))
  exact I.isPrime.isRadical.radical_le_iff.mpr le hrad

end MO347823PlaneQuartic

end

end ModN


section PlaneRoots
open Matrix Polynomial MvPolynomial
noncomputable section
namespace MO347823PlaneQuartic
lemma dl (a x : V3) (i : Fin 3) : MvPolynomial.eval x (pderiv i (lf a)) = a i := by
  classical
  simp [lf,pderiv_X,Pi.single_apply,Finset.sum_ite_eq']
lemma uq (x : V3) : MvPolynomial.eval x quart = ferm x := by simp [quart,ferm]
lemma nonzero_slice (v w z : V3) (hd : (Matrix.of ![v,w,z]).det ≠ 0) (t : ℂ) : v+t • w ≠ 0 := by
  intro hh
  let Q : M3 := Matrix.of ![v,w,z]
  have hQ : Function.Injective Q.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr
    (Q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  have hv : (![1,t,0] : V3) ᵥ* Q = 0 := by
    funext i
    simpa [Q,vecMul, dotProduct,Fin.sum_univ_succ,smul_eq_mul] using congrFun hh i
  have := hQ (show (![1,t,0] : V3) ᵥ* Q = (0:V3) ᵥ* Q from by simpa using hv)
  exact one_ne_zero (congrFun this 0)
lemma separable_slice (a v w z : V3) (hv : a ⬝ᵥ v = 0) (hw : a ⬝ᵥ w = 0) (hz : a ⬝ᵥ z = 1)
    (hd : (Matrix.of ![v,w,z]).det ≠ 0) (hfw : ferm w ≠ 0)
    (hs : OMA.S_mo_347823.smoothSection (n := 2) quart (lf a)) : (seg v w).Separable := by
  rcases hs with hdvd | htran
  · obtain ⟨g,hg⟩ := hdvd
    exfalso
    apply hfw
    rw [← uq, hg, map_mul, eval_lf, ← dotProduct, hw, zero_mul]
  · apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro t
    by_cases ht : (seg v w).eval t = 0
    · right
      change (seg v w).derivative.eval t ≠ 0
      intro hder
      let u := v+t • w
      have eu : ferm u = 0 := (seg_eval v w t).symm.trans ht
      have gw : grad u ⬝ᵥ w = 0 := (seg_deriv v w t).symm.trans hder
      have gv : grad u ⬝ᵥ v = 0 := by
        have e := euler4 u
        rw [eu, mul_zero] at e
        change grad u ⬝ᵥ (v+t • w) = 0 at e
        simpa [dotProduct_add,dotProduct_smul,gw] using e
      have gu := multiples hv hw hz hd gv gw
      have lu : MvPolynomial.eval u (lf a) = 0 := by
        rw [eval_lf, ← dotProduct]
        simp [u, dotProduct_add, dotProduct_smul, hv, hw]
      obtain ⟨i,hi⟩ := htran u (nonzero_slice _ _ _ hd t) ((uq u).trans eu) lu (grad u ⬝ᵥ z)
      apply hi
      rw [pquart, dl]; exact congrFun gu i
    · left; exact ht

lemma root_enum {p : ℂ[X]} (hd : p.natDegree = 4) (hs : p.Separable) :
    ∃ r : Fin 4 → ℂ, Function.Injective r ∧ ∀ t, p.eval t = 0 ↔ t ∈ Set.range r := by
  classical
  let S : Finset ℂ := ⟨p.roots,Polynomial.nodup_roots hs⟩
  have hp : p ≠ 0 := fun h => by simp [h] at hd
  have hS : Fintype.card S = 4 := by
    rw [Fintype.card_coe]; exact ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm).trans hd
  let e := Fintype.equivFinOfCardEq hS
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro t
  change _ ↔ ∃ i, (e.symm i).val = t
  constructor
  · intro h; have hmem : t ∈ S := (Polynomial.mem_roots hp).mpr h
    exact ⟨e ⟨t,hmem⟩, by simp⟩
  · rintro ⟨i,rfl⟩; exact (Polynomial.mem_roots hp).mp (e.symm i).property

end MO347823PlaneQuartic

end
end PlaneRoots

section PlaneT
open Matrix
noncomputable section
namespace MO347823PlaneQuartic
def mu (r : Fin 4 → ℂ) := r 2*r 3-r 0*r 1
def nu (r : Fin 4 → ℂ) := r 0+r 1-r 2-r 3
def om (r : Fin 4 → ℂ) := mu r*(r 0+r 1)+nu r*r 0*r 1
def mob (r : Fin 4 → ℂ) : M3 := !![mu r,nu r,0;om r,-mu r,0;0,0,1]
def mate : Fin 4 → Fin 4 := ![1,0,3,2]
def lam (r : Fin 4 → ℂ) (i : Fin 4) : ℂ := mu r+nu r*r i
def ray (t : ℂ) : V3 := ![1,t,0]
lemma mate_twice (i : Fin 4) : mate (mate i) = i := by fin_cases i <;> decide
lemma lambda_ne (r : Fin 4 → ℂ) (h : Function.Injective r) (i : Fin 4) : lam r i ≠ 0 := by
  have h02 := sub_ne_zero.mpr (h.ne (show (0 : Fin 4) ≠ 2 by decide))
  have h03 := sub_ne_zero.mpr (h.ne (show (0 : Fin 4) ≠ 3 by decide))
  have h12 := sub_ne_zero.mpr (h.ne (show (1 : Fin 4) ≠ 2 by decide))
  have h13 := sub_ne_zero.mpr (h.ne (show (1 : Fin 4) ≠ 3 by decide))
  fin_cases i
  · change lam r (0 : Fin 4) ≠ 0
    convert! mul_ne_zero h02 h03 using 1 <;> unfold lam mu nu <;> ring
  · change lam r (1 : Fin 4) ≠ 0
    convert! mul_ne_zero h12 h13 using 1 <;> unfold lam mu nu <;> ring
  · change lam r (2 : Fin 4) ≠ 0
    convert! neg_ne_zero.mpr (mul_ne_zero h02 h12) using 1 <;> unfold lam mu nu <;> ring
  · change lam r (3 : Fin 4) ≠ 0
    convert! neg_ne_zero.mpr (mul_ne_zero h03 h13) using 1 <;> unfold lam mu nu <;> ring
lemma mob_det (r : Fin 4 → ℂ) (h : Function.Injective r) : (mob r).det ≠ 0 := by
  have hr : (mob r).det = -(lam r 0 * lam r 1) := by simp [mob, Matrix.det_fin_three,lam,mu,nu,om]; ring
  rw [hr]; exact neg_ne_zero.mpr (mul_ne_zero (lambda_ne r h _) (lambda_ne r h _))
lemma mob_ray (r : Fin 4 → ℂ) (i : Fin 4) : (mob r) *ᵥ ray (r i) = lam r i • ray (r (mate i)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [mob,Matrix.mulVec, Matrix.vec3_dotProduct, ray,lam,mu,nu,om,mate,smul_eq_mul] <;> ring

end MO347823PlaneQuartic

end
end PlaneT

section PlaneCone
open Matrix Polynomial
noncomputable section
namespace MO347823PlaneQuartic
def transB (v w z : V3) : M3 := (Matrix.of ![v,w,z]).transpose
lemma transB_apply (v w z x : V3) :
    transB v w z *ᵥ x = x 0 • v + x 1 • w + x 2 • z := by
  funext i
  simp [transB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,smul_eq_mul,mul_comm,add_assoc]
lemma transB_ray (v w z : V3) (t : ℂ) : transB v w z *ᵥ ray t = v+t • w := by
  simp [transB_apply, ray]
lemma ferm_smul (c : ℂ) (v : V3) : ferm (c • v) = c^4*ferm v := by
  simp [ferm,smul_eq_mul]; ring
lemma cone_char (a v w z : V3) (hv : a ⬝ᵥ v = 0) (hw : a ⬝ᵥ w = 0) (hz : a ⬝ᵥ z = 1)
    (hd : (Matrix.of ![v,w,z]).det ≠ 0) (hfw : ferm w ≠ 0)
    (r : Fin 4 → ℂ) (hr : ∀ t, (seg v w).eval t = 0 ↔ t ∈ Set.range r) (x : V3) :
    (ferm x = 0 ∧ a ⬝ᵥ x = 0) ↔ ∃ (i : Fin 4) (c : ℂ), x = c • (v + r i • w) := by
  constructor
  · rintro ⟨hf,hl⟩
    let D := transB v w z
    let p := D⁻¹ *ᵥ x
    have hu : IsUnit D.det := by simpa [D,transB] using isUnit_iff_ne_zero.mpr hd
    have hh : D *ᵥ p = x := by simp [p,Matrix.mulVec_mulVec,D.mul_nonsing_inv hu]
    have hxp : x = p 0 • v + p 1 • w + p 2 • z := hh.symm.trans (transB_apply _ _ _ _)
    have hz0 : p 2 = 0 := by simpa [hxp,dotProduct_add,dotProduct_smul,hv,hw,hz] using hl
    rw [hz0,zero_smul,add_zero] at hxp
    by_cases he : p 0 = 0
    · rw [he,zero_smul,zero_add] at hxp
      have h1 : p 1 = 0 := by
        rw [hxp,ferm_smul] at hf
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hf).resolve_right hfw)
      exact ⟨0,0,by simp [hxp,h1]⟩
    · let t := p 1 / p 0
      have h10 : p 0*t = p 1 := by dsimp [t]; field_simp
      have hx0 : x = p 0 • (v+t • w) := by rwa [smul_add,smul_smul,h10]
      have hf0 : (seg v w).eval t = 0 := by
        rw [seg_eval]; rw [hx0,ferm_smul] at hf; exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ he)
      obtain ⟨i,hi⟩ := (hr _).mp hf0
      exact ⟨i,p 0,hi.symm ▸ hx0⟩
  · rintro ⟨i,c,rfl⟩
    have hi := (hr (r i)).mpr (Set.mem_range_self i)
    rw [seg_eval] at hi
    constructor
    · rw [ferm_smul,hi,mul_zero]
    · simp only [dotProduct_smul,dotProduct_add,hv,hw,smul_zero,add_zero]

end MO347823PlaneQuartic

end
end PlaneCone

section PlaneAction
open Matrix
noncomputable section
namespace MO347823PlaneQuartic
def gen (v w : V3) (r : Fin 4 → ℂ) (i : Fin 4) := v+r i • w
def inCone (v w : V3) (r : Fin 4 → ℂ) (x : V3) := ∃ (i : Fin 4) (c : ℂ), x = c • gen v w r i
def transMob (v w z : V3) (r : Fin 4 → ℂ) : M3 :=
  let D := transB v w z
  D * mob r * D⁻¹
lemma transMob_unit (v w z : V3) (r : Fin 4 → ℂ) (hr : Function.Injective r) (hd : (Matrix.of ![v,w,z]).det ≠ 0) :
    IsUnit (transMob v w z r).det := by
  let D := transB v w z
  have hu : IsUnit D.det := by simpa [D,transB] using isUnit_iff_ne_zero.mpr hd
  change IsUnit (D * mob r * D⁻¹).det
  simp [Matrix.det_mul, Matrix.det_nonsing_inv,hu,mob_det r hr,isUnit_iff_ne_zero] at *
  exact hu
lemma transMob_gen (v w z : V3) (r : Fin 4 → ℂ) (hd : (Matrix.of ![v,w,z]).det ≠ 0) (i) :
    transMob v w z r *ᵥ gen v w r i = lam r i • gen v w r (mate i) := by
  let D := transB v w z
  have hu : IsUnit D.det := by simpa [D,transB] using isUnit_iff_ne_zero.mpr hd
  change (D*mob r*D⁻¹) *ᵥ (v+r i • w) = _
  rw [← transB_ray v w z (r i)]
  change (D*mob r*D⁻¹) *ᵥ (D *ᵥ ray (r i)) = _
  rw [← mulVec_mulVec, mulVec_mulVec _ D⁻¹ D,D.nonsing_inv_mul hu,one_mulVec,← mulVec_mulVec,mob_ray,mulVec_smul]
  rw [show D *ᵥ ray (r (mate i)) = _ from transB_ray v w z _]; rfl
lemma transMob_cone (v w z : V3) (r : Fin 4 → ℂ) (hr : Function.Injective r) (hd : (Matrix.of ![v,w,z]).det ≠ 0) (x : V3) :
    inCone v w r (transMob v w z r *ᵥ x) ↔ inCone v w r x := by
  let T := transMob v w z r
  have inj : Function.Injective T.mulVec := Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp (transMob_unit _ _ _ _ hr hd))
  constructor
  · rintro ⟨i,c,hc⟩
    refine ⟨mate i,c / lam r (mate i),inj ?_⟩
    change T *ᵥ x = T *ᵥ ((c / lam r (mate i)) • gen v w r (mate i))
    rw [mulVec_smul,transMob_gen v w z r hd,mate_twice,smul_smul,div_mul_cancel₀ _ (lambda_ne _ hr _)]
    exact hc
  · rintro ⟨i,c,rfl⟩
    exact ⟨mate i,c*lam r i,by rw [mulVec_smul, transMob_gen v w z r hd,smul_smul]⟩
end MO347823PlaneQuartic

end
end PlaneAction

section PlaneScheme
open AlgebraicGeometry CategoryTheory MvPolynomial Matrix TopologicalSpace
open scoped HomogeneousIdeal
noncomputable section
namespace MO347823PlaneQuartic
local instance canonicalGrading3 : GradedAlgebra (homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
lemma eval_pull3 (T : M3) (x : V3) (p : Pol3) :
    MvPolynomial.eval x (pull T p) = MvPolynomial.eval (T *ᵥ x) p := by
  have h : (MvPolynomial.eval x).comp ((pull T : A3 →+*ᵍ A3) : Pol3 →+* Pol3) =
      MvPolynomial.eval (T *ᵥ x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; change MvPolynomial.eval x (pull T (C c)) = _; simp
    · intro i; change MvPolynomial.eval x (pull T (X i)) = _
      simp [lin3,Matrix.mulVec,dotProduct]
  exact DFunLike.congr_fun h p
def locus (f l : Pol3) : Closeds (Proj A3) :=
  ⟨ProjectiveSpectrum.zeroLocus A3 {f,l}, ProjectiveSpectrum.isClosed_zeroLocus _ _⟩
lemma mem_locus (f l : Pol3) (x : Proj A3) :
    x ∈ locus f l ↔ f ∈ x.asHomogeneousIdeal.toIdeal ∧ l ∈ x.asHomogeneousIdeal.toIdeal := by
  change {f,l} ⊆ (x.asHomogeneousIdeal : Set Pol3) ↔ _
  rw [Set.insert_subset_iff,Set.singleton_subset_iff]; rfl

lemma map_locus (f l : Pol3) (T : M3) (hT : A3₊ ≤ A3₊.map (pull T))
    (hence : ∀ x : V3, eval x f = 0 → eval x l = 0 → eval (T *ᵥ x) f = 0 ∧ eval (T *ᵥ x) l = 0) :
    Set.MapsTo (Proj.map (pull T) hT) (locus f l) (locus f l) := by
  intro x hx
  obtain ⟨hfx,hlx⟩ := (mem_locus f l x).mp hx
  apply (mem_locus f l ((Proj.map (pull T) hT) x)).mpr
  exact ⟨proj_contains f l (pull T f) (fun z h g => (eval_pull3 _ _ _).trans (hence z h g).1) x hfx hlx,
    proj_contains f l (pull T l) (fun z h g => (eval_pull3 _ _ _).trans (hence z h g).2) x hfx hlx⟩

lemma ptMap_lf (u a : V3) : ptMap u (lf a) = C (a ⬝ᵥ u) * X 0 := by
  simp [ptMap,sub,lf,dotProduct,Fin.sum_univ_succ,map_mul, mul_assoc]
  ring
lemma ptMap_quart (u : V3) : ptMap u quart = C (ferm u) * X 0^4 := by
  simp [ptMap,sub,quart,ferm,map_pow]; ring
lemma pt_in_locus (a u : V3) (hu : u ≠ 0) (hF : ferm u = 0) (hL : a ⬝ᵥ u = 0) :
    pt u hu ∈ locus quart (lf a) := by
  apply (mem_locus quart (lf a) (pt u hu)).mpr
  change ptMap u quart ∈ (⊥ : Ideal Pol3) ∧ ptMap u (lf a) ∈ (⊥ : Ideal Pol3)
  simp [ptMap_lf,ptMap_quart,hF,hL]

/-- Evaluate an arbitrary polynomial in a point's homogeneous prime at T=1. -/
lemma pt_eval (u : V3) (p : Pol3) : eval (fun _ => 1) (ptMap u p) = eval u p := by
  have h : (eval (fun _ : Fin 3 => (1:ℂ))).comp ((ptMap u : Gr →+*ᵍ Gr) : Pol3 →+* Pol3) = eval u := by
    apply MvPolynomial.ringHom_ext
    · intro c; change eval _ (aeval _ (C c)) = _; simp
    · intro i; change eval _ (aeval _ (X i)) = _; simp
  exact DFunLike.congr_fun h p

end MO347823PlaneQuartic

end
end PlaneScheme

section PlaneEnd
open AlgebraicGeometry CategoryTheory MvPolynomial Matrix TopologicalSpace
open scoped HomogeneousIdeal
noncomputable section
namespace MO347823PlaneQuartic
local instance canonicalGrading4 : GradedAlgebra (homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
lemma image_closed_preserved {X : Scheme} (Z : Closeds X) (e : X ≅ X)
    (h : Set.MapsTo e.hom (Z : Set X) Z) (hi : Set.MapsTo e.inv (Z : Set X) Z) :
    e.hom '' (Z : Set X) = Z := by
  apply Set.Subset.antisymm (Set.image_subset_iff.mpr h)
  intro x hx
  exact ⟨e.inv x, hi hx, show (e.inv ≫ e.hom) x = x from by simp⟩
lemma diff_form (v w z : V3) (hd : (Matrix.of ![v,w,z]).det ≠ 0) (r : Fin 4 → ℂ) :
    ∃ j : V3, ∀ i : Fin 4, j ⬝ᵥ gen v w r i = r i - r 0 := by
  let D := transB v w z
  have hu : IsUnit D.det := by simpa [D,transB] using isUnit_iff_ne_zero.mpr hd
  refine ⟨D⁻¹ 1 - r 0 • D⁻¹ 0,?_⟩
  intro i
  have he : D⁻¹ *ᵥ gen v w r i = ray (r i) := by
    change D⁻¹ *ᵥ (v+r i • w) = _
    rw [←transB_ray v w z (r i)]
    change D⁻¹ *ᵥ (D *ᵥ ray (r i)) = _
    rw [mulVec_mulVec,D.nonsing_inv_mul hu,one_mulVec]
  rw [sub_dotProduct,smul_dotProduct]
  change (D⁻¹ *ᵥ gen v w r i) 1 - r 0 * (D⁻¹ *ᵥ gen v w r i) 0 = _
  simp [he,ray]

set_option maxHeartbeats 2000000 in
lemma no_rigid (a v w z : V3) (hv : a ⬝ᵥ v = 0) (hw : a ⬝ᵥ w = 0) (hz : a ⬝ᵥ z = 1)
    (hd : (Matrix.of ![v,w,z]).det ≠ 0) (hfw : ferm w ≠ 0)
    (r : Fin 4 → ℂ) (hr : Function.Injective r) (hr' : ∀ t, (seg v w).eval t = 0 ↔ t ∈ Set.range r) :
    ¬ OMA.S_mo_347823.rigid (n := 2) {quart, lf a} := by
  let T := transMob v w z r
  have hu : IsUnit T.det := transMob_unit _ _ _ _ hr hd
  have hinv : (pull T).comp (pull T⁻¹) = .id Gr := by rw [pull_comp, T.nonsing_inv_mul hu,pull_one]
  have hinv' : (pull T⁻¹).comp (pull T) = .id Gr := by rw [pull_comp, T.mul_nonsing_inv hu,pull_one]
  let e := linearAut _ _ hinv hinv'
  let Z := locus quart (lf a)
  have eqv (x : V3) : (ferm x = 0 ∧ a ⬝ᵥ x = 0) ↔ inCone v w r x := cone_char _ _ _ _ hv hw hz hd hfw r hr' x
  have amb (x : V3) : (eval (T *ᵥ x) quart = 0 ∧ eval (T *ᵥ x) (lf a) = 0) ↔
      (eval x quart = 0 ∧ eval x (lf a) = 0) := by
    simp only [uq, eval_lf]
    exact (eqv _).trans ((transMob_cone v w z r hr hd x).trans (eqv _).symm)
  have heZ : Set.MapsTo e.hom (Z : Set (Proj Gr)) Z :=
    map_locus _ _ T (irr hinv) (fun x hf hl => (amb x).mpr ⟨hf,hl⟩)
  have heiZ : Set.MapsTo e.inv (Z : Set (Proj Gr)) Z := by
    apply map_locus _ _ T⁻¹ (irr hinv')
    intro x hf hl
    apply (amb _).mp
    simpa [Matrix.mulVec_mulVec,T.mul_nonsing_inv hu] using And.intro hf hl
  have hZ := image_closed_preserved Z e heZ heiZ
  have hiZ := image_closed_preserved Z e.symm heiZ heZ
  let u := gen v w r 0
  have hnon : u ≠ 0 := nonzero_slice _ _ _ hd _
  let x : Proj Gr := pt u hnon
  have hcone : inCone v w r u := ⟨0,1,by simp [u]⟩
  obtain ⟨hfu,hlu⟩ := (eqv u).mpr hcone
  have hx : x ∈ Z := pt_in_locus _ _ hnon hfu hlu
  obtain ⟨j,hj⟩ := diff_form _ _ _ hd r
  have huj : j ⬝ᵥ u = 0 := (hj 0).trans (sub_self _)
  have hmove : e.hom x ≠ x := by
    intro h
    have hmem : lf j ∈ x.asHomogeneousIdeal.toIdeal := by
      change ptMap u (lf j) ∈ (⊥ : Ideal Pol3)
      simp [ptMap_lf,huj]
    have hmem' : lf j ∈ (e.hom x).asHomogeneousIdeal.toIdeal :=
      (congrArg (fun y : Proj Gr => lf j ∈ y.asHomogeneousIdeal.toIdeal) h).mpr hmem
    change ptMap u (pull T (lf j)) ∈ (⊥ : Ideal Pol3) at hmem'
    rw [Ideal.mem_bot] at hmem'
    have hh := congrArg (eval (fun _ : Fin 3 => (1:ℂ))) hmem'
    rw [pt_eval,eval_pull3,eval_lf,←dotProduct,map_zero] at hh
    change j ⬝ᵥ (transMob v w z r *ᵥ gen v w r 0) = 0 at hh
    rw [transMob_gen _ _ _ _ hd,dotProduct_smul,hj] at hh
    exact sub_ne_zero.mpr (hr.ne (show mate 0 ≠ 0 by decide)) ((mul_eq_zero.mp hh).resolve_left (lambda_ne _ hr _))
  intro H
  apply closedAut_ne Z e hZ hiZ hx hmove
  apply H
  change (closedAut Z e hZ hiZ).hom ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ projBase = _
  rw [← Category.assoc,closedAut_fac,Category.assoc]
  rw [show e.hom ≫ projBase = projBase from map_base (pull T) (irr hinv) (pullC T)]
  rfl
end MO347823PlaneQuartic

end
end PlaneEnd

open MO347823PlaneQuartic in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347823.main) := by
  intro H
  obtain ⟨l,hl0,hl1,hsm,hrig⟩ := H ℂ 2 4 (by decide) (by decide)
    (by decide) (by decide) quart quart_ne quart_hom quart_nonsing (Or.inr ⟨inferInstance, by decide⟩)
  obtain ⟨a,rfl⟩ := exists_lf hl1
  have ha : a ≠ 0 := by rintro rfl; apply hl0; simp [lf]
  obtain ⟨w,haw,hfw⟩ := free_direction a ha
  have hw0 : w ≠ 0 := by rintro rfl; apply hfw; simp [F]
  obtain ⟨v,z,hv,hz,hd⟩ := chartPlane ha hw0 haw
  have sep := separable_slice a v w z hv haw hz hd hfw hsm
  obtain ⟨r,hinj,hr'⟩ := root_enum (seg_deg v w hfw) sep
  exact no_rigid _ _ _ _ hv haw hz hd hfw r hinj hr' hrig
