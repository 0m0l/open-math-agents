import OMAStatements.S_mo_257859
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open scoped BigOperators

open CategoryTheory CategoryTheory.Abelian MulOpposite
open scoped TensorProduct

section

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

local instance : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A

private theorem regular_tmul_smul (a : A) (b : Aᵐᵒᵖ) (x : A) :
    (a ⊗ₜ[K] b) • x = a * x * b.unop := by
  change AlgHom.mulLeftRight K A (a ⊗ₜ[K] b) x = _
  exact AlgHom.mulLeftRight_apply K A a b x

private def regularEvaluation : (A ⊗[K] Aᵐᵒᵖ) →ₗ[A ⊗[K] Aᵐᵒᵖ] A where
  toFun r := r • (1 : A)
  map_add' r s := add_smul r s 1
  map_smul' r s := mul_smul r s 1

private theorem regularEvaluation_tmul (a : A) (b : Aᵐᵒᵖ) :
    regularEvaluation K A (a ⊗ₜ[K] b) = a * b.unop := by
  change (a ⊗ₜ[K] b) • (1 : A) = _
  rw [regular_tmul_smul, mul_one]

private theorem regularEvaluation_surjective : Function.Surjective (regularEvaluation K A) :=
  fun a => ⟨a ⊗ₜ[K] (1 : Aᵐᵒᵖ), by rw [regularEvaluation_tmul, unop_one, mul_one]⟩

private def kernelGenerator (x : A) : (regularEvaluation K A).ker :=
  ⟨(1 : A) ⊗ₜ[K] op x - x ⊗ₜ[K] (1 : Aᵐᵒᵖ), by
    change regularEvaluation K A _ = 0
    simp [regularEvaluation_tmul]⟩

private theorem kernelGenerator_mul (x y : A) :
    kernelGenerator K A (x * y) =
      (x ⊗ₜ[K] (1 : Aᵐᵒᵖ)) • kernelGenerator K A y +
      ((1 : A) ⊗ₜ[K] op y) • kernelGenerator K A x := by
  apply Subtype.ext
  change (1 : A) ⊗ₜ[K] op (x * y) - (x * y) ⊗ₜ[K] (1 : Aᵐᵒᵖ) =
    (x ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[K] op y - y ⊗ₜ[K] (1 : Aᵐᵒᵖ)) +
    ((1 : A) ⊗ₜ[K] op y) * ((1 : A) ⊗ₜ[K] op x - x ⊗ₜ[K] (1 : Aᵐᵒᵖ))
  simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← op_mul]
  abel

private def derivationFromKernel (f : (regularEvaluation K A).ker →ₗ[A ⊗[K] Aᵐᵒᵖ] A) :
    A →ₗ[K] A where
  toFun x := f (kernelGenerator K A x)
  map_add' x y := by
    have hj : kernelGenerator K A (x + y) =
        kernelGenerator K A x + kernelGenerator K A y := by
      apply Subtype.ext
      change (1 : A) ⊗ₜ[K] op (x + y) - (x + y) ⊗ₜ[K] (1 : Aᵐᵒᵖ) =
        ((1 : A) ⊗ₜ[K] op x - x ⊗ₜ[K] (1 : Aᵐᵒᵖ)) +
        ((1 : A) ⊗ₜ[K] op y - y ⊗ₜ[K] (1 : Aᵐᵒᵖ))
      rw [MulOpposite.op_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    rw [hj, map_add]
  map_smul' k x := by
    have hj : kernelGenerator K A (k • x) =
        (algebraMap K (A ⊗[K] Aᵐᵒᵖ) k) • kernelGenerator K A x := by
      apply Subtype.ext
      change (1 : A) ⊗ₜ[K] op (k • x) - (k • x) ⊗ₜ[K] (1 : Aᵐᵒᵖ) =
        (algebraMap K (A ⊗[K] Aᵐᵒᵖ) k) *
          ((1 : A) ⊗ₜ[K] op x - x ⊗ₜ[K] (1 : Aᵐᵒᵖ))
      rw [← Algebra.smul_def]
      simp only [op_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub]
    change f (kernelGenerator K A (k • x)) = k • f (kernelGenerator K A x)
    rw [hj, map_smul, Algebra.TensorProduct.algebraMap_apply, regular_tmul_smul,
      unop_one, mul_one, Algebra.smul_def]

private theorem derivationFromKernel_mul
    (f : (regularEvaluation K A).ker →ₗ[A ⊗[K] Aᵐᵒᵖ] A) (x y : A) :
    derivationFromKernel K A f (x * y) =
      x * derivationFromKernel K A f y + derivationFromKernel K A f x * y := by
  change f (kernelGenerator K A (x * y)) = _
  rw [kernelGenerator_mul, map_add, map_smul, map_smul]
  simp only [regular_tmul_smul, unop_one, unop_op, mul_one, one_mul, derivationFromKernel,
    LinearMap.coe_mk, AddHom.coe_mk]

private def projectToRegularKernel (t : A ⊗[K] Aᵐᵒᵖ) : (regularEvaluation K A).ker :=
  ⟨t - regularEvaluation K A t ⊗ₜ[K] (1 : Aᵐᵒᵖ), by
    change regularEvaluation K A _ = 0
    simp [regularEvaluation_tmul]⟩

private theorem projectToRegularKernel_tmul (a : A) (b : Aᵐᵒᵖ) :
    projectToRegularKernel K A (a ⊗ₜ[K] b) =
      (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) • kernelGenerator K A b.unop := by
  apply Subtype.ext
  change a ⊗ₜ[K] b - regularEvaluation K A (a ⊗ₜ[K] b) ⊗ₜ[K] (1 : Aᵐᵒᵖ) =
    (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[K] op b.unop - b.unop ⊗ₜ[K] (1 : Aᵐᵒᵖ))
  simp only [regularEvaluation_tmul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, op_unop]

private theorem kernelHom_ext
    (f g : (regularEvaluation K A).ker →ₗ[A ⊗[K] Aᵐᵒᵖ] A)
    (h : ∀ x : A, f (kernelGenerator K A x) = g (kernelGenerator K A x)) : f = g := by
  ext s
  have hall (t : A ⊗[K] Aᵐᵒᵖ) :
      f (projectToRegularKernel K A t) = g (projectToRegularKernel K A t) := by
    induction t using TensorProduct.induction_on with
    | zero =>
      have hzero : projectToRegularKernel K A 0 = 0 := by
        apply Subtype.ext
        change _ - regularEvaluation K A 0 ⊗ₜ[K] (1 : Aᵐᵒᵖ) = _
        simp
      rw [hzero, map_zero, map_zero]
    | tmul a b => rw [projectToRegularKernel_tmul, map_smul, map_smul, h]
    | add u v hu hv =>
      have huv : projectToRegularKernel K A (u + v) =
          projectToRegularKernel K A u + projectToRegularKernel K A v := by
        apply Subtype.ext
        change u + v - regularEvaluation K A (u + v) ⊗ₜ[K] (1 : Aᵐᵒᵖ) = _
        simp only [map_add, TensorProduct.add_tmul, Submodule.coe_add, projectToRegularKernel]
        abel
      rw [huv, map_add, map_add, hu, hv]
  have hs : projectToRegularKernel K A s = s := by
    apply Subtype.ext
    change (s : A ⊗[K] Aᵐᵒᵖ) - regularEvaluation K A s ⊗ₜ[K] (1 : Aᵐᵒᵖ) = s
    simp [show regularEvaluation K A s = 0 from s.property]
  simpa only [hs] using hall s

private theorem ext_subsingleton_of_derivations_inner
    (hinner : ∀ d : A →ₗ[K] A, (∀ a b, d (a * b) = a * d b + d a * b) →
      ∃ c : A, ∀ x : A, d x = c * x - x * c) :
    Subsingleton (Ext (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A)
      (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A) 1) := by
  let E := A ⊗[K] Aᵐᵒᵖ
  let X := ModuleCat.of E A
  let := HasDerivedCategory.standard (ModuleCat.{0} E)
  let p := regularEvaluation K A
  let S := p.shortComplexKer
  have hs : S.ShortExact := LinearMap.shortExact_shortComplexKer (regularEvaluation_surjective K A)
  have : Projective S.X₂ := show Projective (ModuleCat.of E E) from inferInstance
  have hzero (e : Ext X X 1) : e = 0 := by
    obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hs X e (Ext.eq_zero_of_projective _)
      (rfl : 1 + 0 = 1)
    let f : S.X₁ ⟶ X := Ext.addEquiv₀ u
    obtain ⟨c, hc⟩ := hinner (derivationFromKernel K A f.hom)
      (derivationFromKernel_mul K A f.hom)
    let g : S.X₂ ⟶ X := ModuleCat.ofHom
      ({ toFun := fun r : E => r • c
         map_add' := fun r s => add_smul r s c
         map_smul' := fun r s => mul_smul r s c } : E →ₗ[E] A)
    have heq : S.f ≫ g = f := by
      apply ModuleCat.hom_ext
      apply kernelHom_ext
      intro x
      change ((1 : A) ⊗ₜ[K] op x - x ⊗ₜ[K] (1 : Aᵐᵒᵖ)) • c =
        derivationFromKernel K A f.hom x
      rw [hc, sub_smul, regular_tmul_smul, regular_tmul_smul, unop_op, unop_one,
        one_mul, mul_one]
    have hu' : (Ext.mk₀ S.f).comp (Ext.mk₀ g) (zero_add 0) = u := by
      rw [Ext.mk₀_comp_mk₀, heq]
      exact Ext.mk₀_addEquiv₀_apply u
    calc
      e = hs.extClass.comp u (rfl : 1 + 0 = 1) := hu.symm
      _ = 0 := by
        rw [← hu']
        exact hs.extClass_comp_assoc (Ext.mk₀ g)
  exact ⟨fun e e' => (hzero e).trans (hzero e').symm⟩

end

namespace Counterexample

/-
The multiplication table uses the word basis below. It was obtained from the radical of
the pairing (u,v) ↦ λ(uv) on the free algebra truncated after words of length five.
For the four generators 0,1,2,3, moving the first letter to the end multiplies λ by
2,4,6,6 respectively in F₇. The nonzero cyclic orbit representatives and their values are
0011:6, 0122:6, 0132:2, 0212:3, 0312:1, 0331:3, 00022:3, 11132:6, 11213:3.
The proof checks the multiplication, the Frobenius pairing, and the derivation
certificates directly from the finite tables.
-/

noncomputable section

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev F := ZMod 7
private abbrev I := Fin 32
private abbrev G := Fin 4
private abbrev V := I → F
private abbrev Row := List (I × F)

private def basis : Module.Basis I F V := Pi.basisFun F I

private def unitVec (i : I) : V := fun j => if i = j then 1 else 0

private theorem basis_apply (i : I) : basis i = unitVec i := by
  funext j
  simp [basis, unitVec, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private def den : Row → V
  | [] => 0
  | (i, c) :: tail => c • unitVec i + den tail

private theorem den_append (xs ys : Row) : den (xs ++ ys) = den xs + den ys := by
  induction xs with
  | nil => simp [den]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    simp [den, ih, add_assoc]

private theorem den_scale (c : F) (xs : Row) :
    den (xs.map (fun p => (p.1, c * p.2))) = c • den xs := by
  induction xs with
  | nil => simp [den]
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    simp [den, ih, smul_add, mul_smul]

private def mix (xs : Row) (f : I → Row) : Row :=
  xs.flatMap (fun p => (f p.1).map (fun q => (q.1, p.2 * q.2)))

private theorem den_mix (xs : Row) (f : I → Row) :
    den (mix xs f) = (basis.constr F (fun i => den (f i))) (den xs) := by
  induction xs with
  | nil => simp [mix, den]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    have h : (basis.constr F (fun i => den (f i))) (unitVec i) = den (f i) := by
      rw [← basis_apply, Module.Basis.constr_basis]
    change den ((f i).map (fun q => (q.1, c * q.2)) ++ mix xs f) =
      (basis.constr F (fun i => den (f i))) (c • unitVec i + den xs)
    rw [den_append, den_scale, map_add, map_smul, ih, h]

private def entry (k : I) : Row → F
  | [] => 0
  | (i, c) :: xs => if i = k then c + entry k xs else entry k xs

private theorem den_apply (xs : Row) (k : I) : den xs k = entry k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    by_cases h : i = k <;> simp [den, entry, unitVec, h, ih]

private theorem entry_eq_zero_of_absent (xs : Row) (k : I)
    (h : ∀ p ∈ xs, p.1 ≠ k) : entry k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    have hi : i ≠ k := h (i,c) List.mem_cons_self
    simp only [entry, if_neg hi]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

private def agrees (xs ys : Row) : Bool :=
  (xs ++ ys).all (fun p => decide (entry p.1 xs = entry p.1 ys))

private theorem agrees_sound {xs ys : Row} (h : agrees xs ys = true) : den xs = den ys := by
  classical
  funext k
  rw [den_apply, den_apply]
  by_cases hmem : ∃ p ∈ xs ++ ys, p.1 = k
  · obtain ⟨p,hp,rfl⟩ := hmem
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · have hx : ∀ p ∈ xs, p.1 ≠ k :=
      fun p hp e => hmem ⟨p, List.mem_append_left _ hp, e⟩
    have hy : ∀ p ∈ ys, p.1 ≠ k :=
      fun p hp e => hmem ⟨p, List.mem_append_right _ hp, e⟩
    rw [entry_eq_zero_of_absent xs k hx, entry_eq_zero_of_absent ys k hy]

private def tableData : Array (Array Row) := #[
  #[[(0,1)], [(1,1)], [(2,1)], [(3,1)], [(4,1)], [(5,1)], [(6,1)], [(7,1)], [(8,1)], [(9,1)], [(10,1)], [(11,1)], [(12,1)], [(13,1)], [(14,1)], [(15,1)], [(16,1)], [(17,1)], [(18,1)], [(19,1)], [(20,1)], [(21,1)], [(22,1)], [(23,1)], [(24,1)], [(25,1)], [(26,1)], [(27,1)], [(28,1)], [(29,1)], [(30,1)], [(31,1)]],
  #[[(1,1)], [(5,1)], [(16,2), (17,2), (19,5)], [(6,1)], [(20,2), (21,1)], [(17,1)], [(18,1)], [], [(29,4)], [(27,5)], [(27,4)], [], [(27,6)], [(30,3), (24,4)], [(27,2)], [], [(30,4)], [], [(27,6)], [], [], [], [], [], [(29,4)], [], [], [], [], [(31,2)], [], []],
  #[[(2,1)], [(7,1)], [(8,1)], [(9,1)], [(10,1)], [(30,2)], [], [(29,1)], [(19,1)], [(23,3)], [(25,6)], [(27,2), (28,5)], [(20,1)], [(29,4)], [(21,1)], [(29,6), (26,2)], [], [], [], [], [(28,3)], [], [], [], [(31,2)], [(27,2)], [(30,2)], [], [], [], [(31,2)], []],
  #[[(3,1)], [(11,1)], [(12,1)], [(13,1)], [], [(22,1)], [(30,3)], [], [(23,1)], [(29,2)], [(26,1)], [(24,1)], [], [], [], [], [], [(27,1)], [], [(28,1)], [], [(30,1)], [(29,1)], [], [], [], [], [(31,4)], [], [], [], []],
  #[[(4,1)], [], [(14,1)], [(15,1)], [(16,1)], [], [], [(28,1)], [(25,1)], [(29,3)], [], [(30,5)], [(26,1)], [], [(29,2)], [], [], [], [], [], [], [], [], [(30,1)], [], [], [], [], [(31,1)], [], [], []],
  #[[(5,1)], [(17,1)], [(30,1)], [(18,1)], [], [], [(27,6)], [], [(31,1)], [], [], [], [], [(29,2)], [], [], [], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], []],
  #[[(6,1)], [], [(27,6)], [(30,3), (24,4)], [], [], [], [], [], [(31,4)], [], [(29,4)], [], [], [], [], [], [], [], [], [], [], [(31,2)], [], [], [], [], [], [], [], [], []],
  #[[(7,1)], [(30,2)], [], [], [(28,6)], [], [], [], [], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(8,1)], [(29,1)], [(19,1)], [(23,3)], [(25,6)], [(31,4)], [], [], [], [], [(27,5)], [], [(28,3)], [], [], [(30,4)], [], [], [], [], [], [], [], [], [], [], [(31,4)], [], [], [], [], []],
  #[[(9,1)], [(27,2), (28,5)], [(20,1)], [(29,4)], [], [], [(31,6)], [], [], [], [(30,2)], [(31,2)], [], [], [], [], [], [], [], [], [], [(31,2)], [], [], [], [], [], [], [], [], [], []],
  #[[(10,1)], [], [(21,1)], [(29,6), (26,2)], [], [], [], [], [(27,2)], [], [], [(31,3)], [(30,2)], [], [], [], [], [], [], [], [], [], [], [(31,2)], [], [], [], [], [], [], [], []],
  #[[(11,1)], [(22,1)], [(27,2), (28,5)], [(30,3)], [(30,1)], [(27,1)], [], [], [], [(31,6)], [(31,2)], [], [(31,3)], [], [(31,1)], [], [], [], [(31,3)], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(12,1)], [], [(23,1)], [(29,2)], [(26,1)], [], [], [], [(28,1)], [], [], [(31,1)], [], [], [(30,1)], [], [], [], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], []],
  #[[(13,1)], [(24,1)], [], [], [], [(29,1)], [], [], [], [], [], [], [], [], [], [], [], [(31,4)], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(14,1)], [(28,1)], [(25,1)], [(29,3)], [], [], [], [], [], [(30,3)], [], [(31,5)], [], [], [], [], [], [], [], [], [(31,3)], [], [], [], [], [], [], [], [], [], [], []],
  #[[(15,1)], [(30,5)], [(26,1)], [], [], [], [], [], [(30,1)], [], [], [], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(16,1)], [], [(29,2)], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(17,1)], [], [], [(27,6)], [], [], [], [], [], [], [], [], [], [(31,4)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(18,1)], [], [], [(29,2)], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(19,1)], [], [], [], [(27,5)], [], [], [], [], [], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(20,1)], [], [], [], [(30,2)], [], [], [], [], [], [], [], [], [], [(31,2)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(21,1)], [], [(27,2)], [], [], [], [], [], [], [(31,6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(22,1)], [(27,1)], [], [], [], [], [(31,3)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(23,1)], [], [(28,1)], [], [], [], [], [], [], [], [(31,6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(24,1)], [(29,1)], [(31,1)], [], [], [(31,4)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(25,1)], [], [], [(30,3)], [], [], [], [], [], [], [], [], [(31,3)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(26,1)], [], [(30,1)], [], [], [], [], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(27,1)], [], [], [(31,3)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(28,1)], [], [], [], [(31,6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(29,1)], [(31,4)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(30,1)], [], [(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[(31,1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
]

private def table (i j : I) : Row := (tableData[i.val]?.getD #[])[j.val]?.getD []

private def wordData : Array (List G) := #[
  [],
  [0],
  [1],
  [2],
  [3],
  [0, 0],
  [0, 2],
  [1, 0],
  [1, 1],
  [1, 2],
  [1, 3],
  [2, 0],
  [2, 1],
  [2, 2],
  [3, 1],
  [3, 2],
  [3, 3],
  [0, 0, 0],
  [0, 0, 2],
  [1, 1, 1],
  [1, 2, 1],
  [1, 3, 1],
  [2, 0, 0],
  [2, 1, 1],
  [2, 2, 0],
  [3, 1, 1],
  [3, 2, 1],
  [2, 0, 0, 0],
  [2, 1, 1, 1],
  [2, 2, 0, 0],
  [3, 2, 1, 1],
  [3, 2, 1, 1, 1]
]

private def words (i : I) : List G := wordData[i.val]?.getD []

private def mult : V →ₗ[F] V →ₗ[F] V :=
  basis.constr F (fun i => basis.constr F (fun j => den (table i j)))

private theorem mult_basis (i j : I) : mult (unitVec i) (unitVec j) = den (table i j) := by
  rw [← basis_apply, ← basis_apply, mult, Module.Basis.constr_basis, Module.Basis.constr_basis]

private theorem mult_basis_left (i : I) :
    mult (unitVec i) = basis.constr F (fun j => den (table i j)) := by
  rw [← basis_apply, mult, Module.Basis.constr_basis]

set_option maxHeartbeats 2500000 in
private theorem mult_basis_right (j : I) :
    mult.flip (unitVec j) = basis.constr F (fun i => den (table i j)) := by
  apply basis.ext
  intro i
  rw [Module.Basis.constr_basis]
  change mult (basis i) (unitVec j) = _
  rw [basis_apply, mult_basis]

private theorem den_mix_left (i : I) (xs : Row) :
    den (mix xs (table i)) = mult (unitVec i) (den xs) := by
  rw [den_mix, mult_basis_left]

private theorem den_mix_right (j : I) (xs : Row) :
    den (mix xs (fun i => table i j)) = mult (den xs) (unitVec j) := by
  change den (mix xs (fun i => table i j)) = mult.flip (unitVec j) (den xs)
  rw [den_mix, mult_basis_right]

private def gen (j : G) : I := ⟨j.val + 1, by omega⟩

private def evalWordFrom (r : Row) : List G → Row
  | [] => r
  | j :: js => evalWordFrom (mix r (fun i => table i (gen j))) js

private def evalWord (w : List G) : Row := evalWordFrom [(0,1)] w

private theorem den_single (i : I) : den [(i,1)] = unitVec i := by simp [den]

set_option maxHeartbeats 2500000 in
private theorem checked_word (i : I) : agrees (evalWord (words i)) [(i,1)] = true := by
  fin_cases i <;> decide

set_option maxHeartbeats 2500000 in
private theorem checked_unit (i : I) :
    agrees (table 0 i) [(i,1)] = true ∧ agrees (table i 0) [(i,1)] = true := by
  fin_cases i <;> decide

set_option maxHeartbeats 2500000 in
private theorem checked_assoc (i : I) :
    ∀ (j : I) (g : G),
      agrees (mix (table i j) (fun h => table h (gen g)))
        (mix (table j (gen g)) (table i)) = true := by
  fin_cases i <;> decide

private theorem mult_one_left (x : V) : mult (unitVec 0) x = x := by
  have h : mult (unitVec 0) = LinearMap.id := by
    apply basis.ext
    intro j
    rw [basis_apply, mult_basis, LinearMap.id_apply, ← den_single]
    exact agrees_sound (checked_unit j).1
  exact DFunLike.congr_fun h x

private theorem mult_one_right (x : V) : mult x (unitVec 0) = x := by
  have h : mult.flip (unitVec 0) = LinearMap.id := by
    apply basis.ext
    intro j
    change mult (basis j) (unitVec 0) = basis j
    rw [basis_apply, mult_basis, ← den_single]
    exact agrees_sound (checked_unit j).2
  exact DFunLike.congr_fun h x

private theorem mult_assoc_gen (x y : V) (g : G) :
    mult (mult x y) (unitVec (gen g)) = mult x (mult y (unitVec (gen g))) := by
  let right := mult.flip (unitVec (gen g))
  have h : mult.compr₂ right = mult.compl₂ right := by
    apply basis.ext
    intro i
    apply basis.ext
    intro j
    change mult (mult (basis i) (basis j)) (unitVec (gen g)) =
      mult (basis i) (mult (basis j) (unitVec (gen g)))
    rw [basis_apply, basis_apply, mult_basis, mult_basis, ← den_mix_right, ← den_mix_left]
    exact agrees_sound (checked_assoc i j g)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

private theorem mult_assoc_word (x y : V) (r : Row)
    (hr : mult (mult x y) (den r) = mult x (mult y (den r))) (w : List G) :
    mult (mult x y) (den (evalWordFrom r w)) = mult x (mult y (den (evalWordFrom r w))) := by
  induction w generalizing r with
  | nil => exact hr
  | cons g gs ih =>
    apply ih
    rw [den_mix_right, ← mult_assoc_gen, hr, mult_assoc_gen, mult_assoc_gen]

private theorem mult_assoc (x y z : V) : mult (mult x y) z = mult x (mult y z) := by
  have h : mult (mult x y) = (mult x).comp (mult y) := by
    apply basis.ext
    intro i
    have hi : den (evalWord (words i)) = unitVec i :=
      (agrees_sound (checked_word i)).trans (den_single _)
    have h := mult_assoc_word x y [(0,1)] (by rw [den_single, mult_one_right, mult_one_right])
      (words i)
    simpa [LinearMap.comp_apply, basis_apply, ← hi, evalWord] using h
  exact DFunLike.congr_fun h z


private theorem sum_unit (x : V) : ∑ i : I, x i • unitVec i = x := by
  funext j
  simp [unitVec, Pi.smul_apply, eq_comm]

private theorem mult_sum (x y : V) :
    mult x y = ∑ i : I, ∑ j : I, (x i * y j) • den (table i j) := by
  calc
    mult x y = mult (∑ i, x i • unitVec i) (∑ j, y j • unitVec j) := by
      rw [sum_unit, sum_unit]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul, mult_basis]
      rw [Finset.sum_comm]
      simp only [mul_comm]

set_option maxHeartbeats 2500000 in
private theorem checked_levels (i : I) : ∀ j : I,
    (table i j).all (fun p => decide ((words i).length + (words j).length ≤
      (words p.1).length)) = true := by
  fin_cases i <;> decide

set_option maxHeartbeats 2500000 in
private theorem checked_levels_bounded (i : I) : (words i).length < 6 := by
  fin_cases i <;> decide

set_option maxHeartbeats 2500000 in
private theorem checked_positive (i : I) : i ≠ 0 → 0 < (words i).length := by
  fin_cases i <;> decide

private def HasOrder (n : ℕ) (x : V) : Prop :=
  ∀ i : I, (words i).length < n → x i = 0

private theorem mult_hasOrder {n m : ℕ} {x y : V} (hx : HasOrder n x) (hy : HasOrder m y) :
    HasOrder (n + m) (mult x y) := by
  intro k hk
  rw [mult_sum]
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : (words i).length < n
  · simp [hx i hi]
  by_cases hj : (words j).length < m
  · simp [hy j hj]
  rw [den_apply, entry_eq_zero_of_absent]
  · exact smul_zero _
  intro p hp hpk
  have hp' := of_decide_eq_true (List.all_eq_true.mp (checked_levels i j) p hp)
  rw [hpk] at hp'
  omega

private theorem hasOrder_one {x : V} (hx : x 0 = 0) : HasOrder 1 x := by
  intro i hi
  by_cases h : i = 0
  · simpa [h] using hx
  have := checked_positive i h
  omega

private def A := V

private def vec : A → V := fun x => x

private def elt : V → A := fun x => x

private instance candidateRing : Ring A where
  __ := (show AddCommGroup V from inferInstance)
  mul x y := elt (mult (vec x) (vec y))
  one := elt (unitVec 0)
  mul_assoc x y z := mult_assoc (vec x) (vec y) (vec z)
  one_mul x := mult_one_left (vec x)
  mul_one x := mult_one_right (vec x)
  left_distrib x y z := (mult (vec x)).map_add (vec y) (vec z)
  right_distrib x y z := (mult.flip (vec z)).map_add (vec x) (vec y)
  zero_mul x := (mult.flip (vec x)).map_zero
  mul_zero x := (mult (vec x)).map_zero

private instance : Module F A := (show Module F V from inferInstance)

private instance candidateAlgebra : Algebra F A :=
  Algebra.ofModule (fun c x y => (mult.flip (vec y)).map_smul c (vec x))
    (fun c x y => (mult (vec x)).map_smul c (vec y))

private instance candidateFiniteDimensional : FiniteDimensional F A := (show FiniteDimensional F V from inferInstance)

private instance : Nontrivial A := ⟨⟨elt (unitVec 0), 0, fun h => by
  have h' := congrArg (fun x : A => vec x 0) h
  change unitVec 0 0 = (0 : F) at h'
  simp [unitVec] at h'⟩⟩

private theorem vec_mul (x y : A) : vec (x * y) = mult (vec x) (vec y) := rfl

private theorem zero_coordinate_nilpotent (x : A) (hx : vec x 0 = 0) : IsNilpotent x := by
  have hp (n : ℕ) : HasOrder n (vec (x ^ n)) := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      rw [pow_succ, vec_mul]
      exact mult_hasOrder ih (hasOrder_one hx)
  refine ⟨6, ?_⟩
  change vec (x ^ 6) = (0 : V)
  exact funext fun i => hp 6 i (checked_levels_bounded i)

private theorem isUnit_of_coord_ne_zero (x : A) (h : vec x 0 ≠ 0) : IsUnit x := by
  let c := vec x 0
  let y : A := c⁻¹ • x
  have hc : c ≠ 0 := h
  have hy : vec (1 - y) 0 = 0 := by
    change (unitVec 0 : V) 0 - c⁻¹ * c = 0
    rw [inv_mul_cancel₀ hc]
    simp [unitVec]
  have hyunit : IsUnit y := by
    simpa only [sub_sub_cancel] using (zero_coordinate_nilpotent (1 - y) hy).isUnit_one_sub
  have heq : c • y = x := by rw [show y = c⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ h, one_smul]
  rw [← heq, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr h).map (algebraMap F A)).mul hyunit

private theorem candidate_local : IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : vec x 0 = 0
  · right
    apply isUnit_of_coord_ne_zero
    change (unitVec 0 : V) 0 - vec x 0 ≠ 0
    simp [unitVec, h]
  · exact Or.inl (isUnit_of_coord_ne_zero x h)



private abbrev Key := G × I
private abbrev Expr := List (Key × F)
private abbrev Jac := List (I × Key × F)

private def assign (d : A →ₗ[F] A) (p : Key) : F :=
  vec (d (elt (unitVec (gen p.1)))) p.2

private def evalE (v : Key → F) : Expr → F
  | [] => 0
  | (p,c) :: es => c * v p + evalE v es

private def coeffE (p : Key) : Expr → F
  | [] => 0
  | (q,c) :: es => (if q = p then c else 0) + coeffE p es

private theorem evalE_append (v : Key → F) (xs ys : Expr) :
    evalE v (xs ++ ys) = evalE v xs + evalE v ys := by
  induction xs with
  | nil => simp [evalE]
  | cons p xs ih => obtain ⟨k,c⟩ := p; simp [evalE, ih, add_assoc]

private theorem evalE_scale (v : Key → F) (a : F) (xs : Expr) :
    evalE v (xs.map (fun p => (p.1, a * p.2))) = a * evalE v xs := by
  induction xs with
  | nil => simp [evalE]
  | cons p xs ih => obtain ⟨k,c⟩ := p; simp [evalE, ih, mul_add, mul_assoc]

private theorem evalE_sum (v : Key → F) (xs : Expr) :
    evalE v xs = ∑ p : Key, coeffE p xs * v p := by
  induction xs with
  | nil => simp [evalE, coeffE]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [evalE, coeffE, ih, add_mul, Finset.sum_add_distrib]
    classical
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

private theorem coeffE_absent (xs : Expr) (p : Key) (h : ∀ a : F, (p,a) ∉ xs) :
    coeffE p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨k,c⟩ := q
    have hne : k ≠ p := by
      rintro rfl
      exact h c List.mem_cons_self
    simp only [coeffE, if_neg hne, zero_add]
    exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

private def unitExprCheck (k : Key) (xs : Expr) : Bool :=
  decide (coeffE k xs = 1) &&
    xs.all (fun p => decide (coeffE p.1 xs = if p.1 = k then 1 else 0))

private theorem unitExprCheck_sound {k : Key} {xs : Expr}
    (h : unitExprCheck k xs = true) (v : Key → F) : evalE v xs = v k := by
  classical
  simp only [unitExprCheck, Bool.and_eq_true] at h
  obtain ⟨hv, hall⟩ := h
  have he (p : Key) : coeffE p xs = if p = k then 1 else 0 := by
    by_cases e : p = k
    · subst p
      simpa using (of_decide_eq_true hv : coeffE k xs = 1)
    · simp only [if_neg e]
      by_cases hm : ∃ a : F, (p,a) ∈ xs
      · obtain ⟨a,ha⟩ := hm
        have hv := of_decide_eq_true (List.all_eq_true.mp hall (p,a) ha)
        simpa only [if_neg e] using hv
      · exact coeffE_absent xs p (fun a ha => hm ⟨a,ha⟩)
  rw [evalE_sum]
  simp [he, ite_mul, eq_comm]

private def evalJ (v : Key → F) (js : Jac) : Row :=
  js.map (fun p => (p.1, v p.2.1 * p.2.2))

private def fullRow (x : V) : Row := List.ofFn (fun j : I => (j,x j))

private theorem den_list (xs : Row) : den xs = (xs.map (fun p => p.2 • unitVec p.1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨i,c⟩ := x; simp [den, ih]

private theorem den_fullRow (x : V) : den (fullRow x) = x := by
  rw [den_list, fullRow, List.map_ofFn, List.sum_ofFn]
  exact sum_unit x

private theorem den_mult_rows (xs ys : Row) :
    den (mix xs (fun i => mix ys (table i))) = mult (den xs) (den ys) := by
  rw [den_mix]
  have h : (basis.constr F (fun i => den (mix ys (table i)))) = mult.flip (den ys) := by
    apply basis.ext
    intro i
    rw [Module.Basis.constr_basis, den_mix_left, basis_apply]
    rfl
  rw [h]
  rfl

private def wordVal : List G → Row
  | [] => [(0,1)]
  | g :: w => mix (wordVal w) (table (gen g))

private def jacLeft (g : G) (right : Row) : Jac :=
  (List.ofFn (fun j : I => j)).flatMap fun j =>
    (mix right (table j)).map (fun p => (p.1, (g,j), p.2))

private def jacRight (left : I) (right : Jac) : Jac :=
  right.flatMap fun p => (table left p.1).map (fun q => (q.1, p.2.1, p.2.2 * q.2))

private def jacWord : List G → Jac
  | [] => []
  | g :: w => jacLeft g (wordVal w) ++ jacRight (gen g) (jacWord w)

private theorem evalJ_left (v : Key → F) (g : G) (right : Row) :
    evalJ v (jacLeft g right) =
      mix (fullRow (fun j => v (g,j))) (fun j => mix right (table j)) := by
  simp [evalJ, jacLeft, mix, fullRow, List.map_flatMap, List.map_map, Function.comp_def]

private theorem evalJ_right (v : Key → F) (i : I) (js : Jac) :
    evalJ v (jacRight i js) = mix (evalJ v js) (table i) := by
  simp [evalJ, jacRight, mix, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, mul_assoc]

private theorem evalJ_append (v : Key → F) (xs ys : Jac) :
    evalJ v (xs ++ ys) = evalJ v xs ++ evalJ v ys := List.map_append

private theorem deriv_word (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b) (w : List G) :
    den (evalJ (assign d) (jacWord w)) = vec (d (elt (den (wordVal w)))) := by
  induction w with
  | nil =>
    have h0 := hd 1 1
    have h1 : d 1 = 0 := by
      have hs : d 1 + 0 = d 1 + d 1 := by simpa only [mul_one, one_mul, add_zero] using h0
      exact (add_left_cancel hs).symm
    simp only [jacWord, evalJ, List.map_nil, den, wordVal, den_single]
    change (0 : V) = vec (d 1)
    rw [h1]
    rfl
  | cons g w ih =>
    simp only [jacWord, evalJ_append, den_append, evalJ_left, den_mult_rows, den_fullRow,
      evalJ_right, den_mix_left, wordVal] at *
    rw [ih]
    change mult (vec (d (elt (unitVec (gen g))))) (den (wordVal w)) +
      mult (unitVec (gen g)) (vec (d (elt (den (wordVal w))))) = _
    rw [show elt (mult (unitVec (gen g)) (den (wordVal w))) =
      elt (unitVec (gen g)) * elt (den (wordVal w)) from rfl, hd]
    change _ + _ = _ + _
    exact add_comm _ _

private def jacScale (c : F) (xs : Jac) : Jac :=
  xs.map (fun p => (p.1, p.2.1, c * p.2.2))

private theorem den_evalJ_scale (v : Key → F) (c : F) (xs : Jac) :
    den (evalJ v (jacScale c xs)) = c • den (evalJ v xs) := by
  rw [← den_scale]
  simp [evalJ, jacScale, List.map_map, Function.comp_def, mul_left_comm]

private def projectJ (k : I) (xs : Jac) : Expr :=
  xs.filterMap (fun p => if p.1 = k then some p.2 else none)

private theorem eval_project (v : Key → F) (k : I) (xs : Jac) :
    evalE v (projectJ k xs) = den (evalJ v xs) k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,t,c⟩ := p
    rw [den_apply] at ih ⊢
    change evalE v (List.filterMap (fun p : I × Key × F =>
      if p.1 = k then some p.2 else none) xs) =
      entry k (List.map (fun p : I × Key × F => (p.1, v p.2.1 * p.2.2)) xs) at ih
    by_cases h : i = k
    · simp only [projectJ, List.filterMap_cons, if_pos h, evalE, evalJ, List.map_cons, entry]
      rw [← ih]
      exact congrArg (fun a : F => a + evalE v (projectJ k xs)) (mul_comm c (v t))
    · simp only [projectJ, List.filterMap_cons, if_neg h, evalJ, List.map_cons, entry]
      exact ih

set_option maxHeartbeats 2500000 in
private theorem checked_wordVal (i : I) : agrees (wordVal (words i)) [(i,1)] = true := by
  fin_cases i <;> decide

private theorem wordVal_eq (i : I) : den (wordVal (words i)) = unitVec i :=
  (agrees_sound (checked_wordVal i)).trans (den_single _)

set_option maxHeartbeats 2500000 in
private theorem checked_productWord (i : I) : ∀ g : G,
    agrees (wordVal (words i ++ [g])) (table i (gen g)) = true := by
  fin_cases i <;> decide

private def jacCombination (r : Row) : Jac :=
  r.flatMap (fun p => jacScale p.2 (jacWord (words p.1)))

private theorem eval_jacCombination (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b) (r : Row) :
    den (evalJ (assign d) (jacCombination r)) = vec (d (elt (den r))) := by
  induction r with
  | nil => change (0 : V) = vec (d 0); rw [map_zero]; rfl
  | cons p r ih =>
    obtain ⟨i,c⟩ := p
    change den (evalJ (assign d) (jacScale c (jacWord (words i)) ++ jacCombination r)) = _
    rw [evalJ_append, den_append, den_evalJ_scale, deriv_word d hd, wordVal_eq, ih]
    change _ = vec (d (c • elt (unitVec i) + elt (den r)))
    rw [map_add, map_smul]
    rfl

private def relation (i : I) (g : G) (k : I) : Expr :=
  projectJ k (jacWord (words i ++ [g]) ++ jacScale (-1) (jacCombination (table i (gen g))))

private theorem eval_relation (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b) (i : I) (g : G) (k : I) :
    evalE (assign d) (relation i g k) = 0 := by
  rw [relation, eval_project, evalJ_append, den_append, den_evalJ_scale, deriv_word d hd,
    agrees_sound (checked_productWord i g), eval_jacCombination d hd]
  simp

private theorem deriv_zero_of_assign_zero (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b) (hz : ∀ k, assign d k = 0) : d = 0 := by
  have hJ (ss : Jac) : den (evalJ (assign d) ss) = 0 := by
    induction ss with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨i,k,c⟩ := p
      change (assign d k * c) • unitVec i + den (evalJ (assign d) xs) = _
      simp [hz k, ih]
  change (show V →ₗ[F] V from d) = 0
  apply basis.ext
  intro i
  have h := deriv_word d hd (words i)
  rw [hJ, wordVal_eq] at h
  rw [basis_apply]
  change vec (d (elt (unitVec i))) = (0 : V)
  exact h.symm


private abbrev Piv := Fin 30
private abbrev Rel := Fin 98

private def pivotData : Array (Key × Row) := #[
  ((0,6),[(3,6)]),
  ((0,7),[(2,1)]),
  ((0,18),[(6,6), (21,1), (25,5)]),
  ((0,20),[(4,3)]),
  ((0,22),[(11,1), (23,2), (20,3), (25,2), (21,2)]),
  ((0,24),[(13,2), (16,2)]),
  ((0,27),[(22,3), (18,5)]),
  ((0,28),[(10,1), (18,6), (14,1)]),
  ((0,29),[(30,5), (24,2)]),
  ((0,30),[(16,5)]),
  ((0,31),[(29,4)]),
  ((1,7),[(1,6)]),
  ((1,20),[(12,2), (10,6), (14,6), (9,3), (22,1)]),
  ((1,21),[(18,4), (10,1)]),
  ((1,23),[(14,6), (9,3), (12,3), (10,6), (22,1), (18,6)]),
  ((1,26),[(15,6), (16,4)]),
  ((1,27),[(21,6), (25,2)]),
  ((1,28),[(20,6), (23,5)]),
  ((1,30),[(26,6)]),
  ((1,31),[(30,6)]),
  ((2,18),[(26,6), (5,1)]),
  ((2,23),[(30,4), (24,3), (8,4)]),
  ((2,27),[(17,3)]),
  ((2,28),[(19,6)]),
  ((2,29),[(22,2), (18,5)]),
  ((2,30),[(25,4), (21,4)]),
  ((2,31),[(27,6)]),
  ((3,28),[(16,5), (7,3)]),
  ((3,30),[(23,4), (20,6)]),
  ((3,31),[(28,3)])
]

private def relationData : Array (I × G × I) := #[
  (1,1,1),
  (1,1,2),
  (1,1,4),
  (1,1,5),
  (1,1,6),
  (1,1,8),
  (1,1,10),
  (1,1,12),
  (1,1,14),
  (1,1,15),
  (1,1,16),
  (1,1,17),
  (1,1,18),
  (1,1,19),
  (1,1,20),
  (1,1,21),
  (1,1,23),
  (1,1,24),
  (1,1,25),
  (1,1,26),
  (1,1,27),
  (1,1,28),
  (1,1,29),
  (1,1,30),
  (1,1,31),
  (1,3,5),
  (1,3,8),
  (1,3,17),
  (1,3,18),
  (1,3,19),
  (1,3,20),
  (1,3,21),
  (1,3,24),
  (1,3,25),
  (1,3,26),
  (1,3,27),
  (1,3,28),
  (1,3,29),
  (1,3,30),
  (1,3,31),
  (3,3,20),
  (3,3,23),
  (3,3,24),
  (3,3,25),
  (3,3,26),
  (3,3,27),
  (3,3,28),
  (3,3,29),
  (3,3,30),
  (3,3,31),
  (4,0,28),
  (4,0,30),
  (4,0,31),
  (5,1,31),
  (6,0,29),
  (6,0,31),
  (6,1,27),
  (6,1,29),
  (6,1,31),
  (6,2,27),
  (6,2,29),
  (6,2,31),
  (7,0,31),
  (7,1,30),
  (7,1,31),
  (7,2,31),
  (7,3,31),
  (8,0,31),
  (8,2,27),
  (8,2,28),
  (8,2,30),
  (8,2,31),
  (8,3,30),
  (8,3,31),
  (9,0,31),
  (9,2,31),
  (10,2,31),
  (10,3,31),
  (11,2,31),
  (11,3,31),
  (12,0,31),
  (12,2,30),
  (12,2,31),
  (12,3,31),
  (13,1,31),
  (13,2,31),
  (14,0,31),
  (14,2,30),
  (14,2,31),
  (14,3,31),
  (15,0,31),
  (15,2,31),
  (16,1,31),
  (16,2,31),
  (17,2,31),
  (19,2,31),
  (19,3,31),
  (22,2,31)
]

private def witnessData : Array (List (ℕ × F)) := #[
  [(31,1)],
  [(86,3), (61,3), (63,4), (43,4)],
  [(35,1), (30,1)],
  [(37,1)],
  [(38,1), (36,6)],
  [(35,2), (30,2), (90,3)],
  [(0,1)],
  [(1,1)],
  [(63,6)],
  [(44,1), (34,1), (55,4), (64,1), (46,6)],
  [(45,1), (55,2), (64,5), (46,2), (34,1)],
  [(0,6), (84,2), (124,6)],
  [(46,1), (34,6)],
  [(83,1), (52,5), (33,2), (31,5), (66,6), (93,1), (111,2), (99,6), (109,6), (65,4), (117,1), (80,4)],
  [(48,1)],
  [(93,4), (33,2), (31,5)],
  [(52,4), (33,2), (31,5), (80,2), (1,5), (92,6), (83,2)],
  [(91,4), (33,2), (31,5), (66,2), (1,5), (80,4), (111,3), (99,2), (109,2), (65,6), (117,5)],
  [(2,1)],
  [(33,5), (31,2), (120,6), (99,5), (111,5), (66,5), (1,2), (109,5), (117,6), (80,3)],
  [(3,1)],
  [(50,2), (123,6), (125,5), (104,2), (68,6), (62,6), (102,5), (126,1), (124,5), (100,6), (84,5), (3,4), (116,4)],
  [(4,1)],
  [(51,1), (96,1), (126,1), (84,2), (100,5), (124,5), (68,5), (62,5), (102,6)],
  [(5,1)],
  [(88,6), (84,6), (110,4), (124,1)],
  [(90,4), (35,4), (30,4), (53,1), (47,1), (107,2), (97,4), (94,6), (122,5)],
  [(6,1)],
  [(7,1)],
  [(8,1)],
  [(9,1)],
  [(10,1)],
  [(30,1)],
  [(33,1), (31,6)],
  [(86,5), (61,5), (63,4), (43,4)],
  [(34,1)],
  [(64,3), (46,4), (34,2)],
  [(41,1), (86,2), (61,2), (63,1), (43,1)],
  [(42,1), (37,2)],
  [(11,1)],
  [(33,1), (31,6), (99,1)],
  [(126,4), (0,1), (84,6), (102,6), (96,2), (100,3), (68,3), (62,3)],
  [(84,2), (3,4), (116,4), (126,1), (102,5), (124,5), (68,6), (62,6)],
  [(87,2), (37,5), (59,4), (36,1)],
  [(0,6), (84,1), (126,3), (96,1), (100,5), (68,5), (62,5)],
  [(47,2)],
  [(102,2), (126,6), (124,2), (100,1), (84,5), (3,3), (116,3), (125,6), (68,1), (62,1)],
  [(94,3), (53,1), (35,6), (30,6), (47,2), (107,1)],
  [(97,6), (94,2), (122,4), (11,5), (107,5)],
  [(105,5), (122,4), (11,5), (107,5), (114,4)],
  [(125,4), (104,4), (50,3), (68,3), (62,3), (96,2), (76,2), (102,2), (126,3)],
  [(106,6), (122,3), (11,2), (107,2)],
  [(12,1)],
  [(13,1)],
  [(96,3), (95,6), (88,2), (100,1), (68,1), (62,1), (102,2), (126,6)],
  [(14,1)],
  [(92,4), (83,6), (33,6), (31,1), (99,6)],
  [(69,6), (7,2), (42,3), (12,5), (13,1), (14,5), (82,4), (103,1), (101,3), (87,6), (59,5), (36,3)],
  [(15,1)],
  [(16,1)],
  [(17,1)],
  [(54,4), (5,3), (9,3)],
  [(18,1)],
  [(19,1)],
  [(56,3), (32,1)],
  [(70,4)],
  [(59,3), (36,6)],
  [(61,4), (60,3), (39,2), (86,4), (40,5)],
  [(63,5), (43,5), (61,3)],
  [(89,4), (59,6), (36,5)],
  [(122,2), (11,6), (107,6), (127,3)],
  [(76,3), (123,4)],
  [(73,6)],
  [(99,6), (33,3), (31,4), (66,6), (1,1), (117,3), (80,5)],
  [(98,6), (33,6), (31,1)],
  [(122,5), (11,1), (107,1), (127,2), (90,1), (35,1), (30,1)],
  [(74,2), (111,5), (33,1), (31,6), (66,1), (1,6), (99,3), (109,1), (65,3), (80,2), (117,6)],
  [(124,1)],
  [(33,1), (31,6), (111,2)],
  [(124,2), (100,1), (84,5), (68,1), (3,3), (62,1), (102,2), (116,3), (126,6)],
  [(110,4), (95,4)],
  [(115,2)],
  [(20,1)],
  [(75,5), (121,4)],
  [(118,3), (72,3), (78,3), (127,6), (90,3), (35,3), (30,3)],
  [(90,6), (35,6), (30,6), (112,1), (105,1), (127,3)],
  [(109,3), (65,2), (99,5), (74,5), (108,5), (91,3), (33,3), (31,4), (98,3), (20,6), (111,5), (117,6)],
  [(21,1)],
  [(85,4), (44,4), (34,3), (45,2), (46,3), (48,1), (2,3), (4,6), (73,1), (55,6)],
  [(114,2), (112,2), (127,5), (90,6), (35,6), (30,6)],
  [(101,6), (42,3), (37,1), (87,5), (59,4), (13,1), (69,3), (7,1), (12,6), (14,6), (89,3), (82,2), (103,4), (36,1)],
  [(22,1)],
  [(23,1)],
  [(24,1)],
  [(25,1)],
  [(26,1)],
  [(32,5)],
  [(55,1)],
  [(36,3)],
  [(39,3)],
  [(86,4), (40,5), (61,4), (63,4), (43,4)],
  [(57,1), (36,1)],
  [(58,1)],
  [(102,1), (81,4), (51,3), (96,6), (100,2), (68,2), (62,2)],
  [(71,1)],
  [(117,1), (66,4), (33,5), (31,2), (80,4)],
  [(111,2), (33,6), (31,1), (66,6), (1,1), (74,6), (99,4), (109,6), (65,4), (80,5), (117,1)],
  [(72,1)],
  [(93,1), (49,5), (33,4), (31,3)],
  [(62,2)],
  [(80,2), (1,6), (117,2), (66,1), (33,3), (31,4)],
  [(126,4), (0,1), (84,6), (102,4), (96,3), (100,1), (68,1), (62,1)],
  [(116,4), (96,4)],
  [(121,1), (75,4)],
  [(120,2), (99,4), (74,3), (111,4), (33,4), (31,3), (66,6), (65,1), (93,6), (49,2), (80,6), (117,4)],
  [(123,4), (76,4)],
  [(107,5), (11,5), (72,3), (119,3)],
  [(122,2), (72,1), (11,6), (78,2), (58,4), (118,1), (107,6)],
  [(117,5), (66,6), (33,4), (31,3), (77,1), (80,6)],
  [(119,1), (107,1), (72,2)],
  [(71,6), (67,2), (64,5), (46,2), (34,1)],
  [(127,4), (90,2), (35,2), (30,2), (113,3), (106,1), (21,6), (72,6)],
  [(103,3), (57,6), (36,6)],
  [(79,2), (23,2)],
  [(27,1)],
  [(82,2), (7,5)],
  [(28,1)],
  [(29,1)]
]



private def pivot (p : Piv) : Key × Row := pivotData[p.val]?.getD ((0,0), [])

private def rowByIndex (i : ℕ) : Expr :=
  if h : i < 30 then [((pivot ⟨i,h⟩).1,1)] else
    match relationData[i-30]? with
    | some (b,g,j) => relation b g j
    | none => []

private def combineExpr (xs : List (ℕ × F)) : Expr :=
  xs.flatMap fun p => (rowByIndex p.1).map fun q => (q.1, p.2 * q.2)

private theorem combineExpr_zero (v : Key → F) (h : ∀ i, evalE v (rowByIndex i) = 0)
    (xs : List (ℕ × F)) : evalE v (combineExpr xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change evalE v (((rowByIndex p.1).map fun q => (q.1, p.2 * q.2)) ++ combineExpr xs) = _
    rw [evalE_append, evalE_scale, h p.1, ih, mul_zero, add_zero]

private def witnessExpr (g : G) (j : I) : Expr :=
  combineExpr (witnessData[g.val * 32 + j.val]?.getD [])

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checked_witness (g : G) (j : I) :
    unitExprCheck (g,j) (witnessExpr g j) = true := by
  fin_cases g <;> fin_cases j <;> decide

private def pivotValue (p q : Piv) : F :=
  let g := gen (pivot q).1.1
  let k := (pivot q).1.2
  entry k (mix (pivot p).2 (fun i => table i g)) -
    entry k (mix (pivot p).2 (table g))

set_option maxHeartbeats 2500000 in
private theorem checked_pivot (p : Piv) : ∀ q : Piv,
    pivotValue p q = if p = q then 1 else 0 := by
  fin_cases p <;> decide

private def inner : A →ₗ[F] A →ₗ[F] A :=
  (show V →ₗ[F] V →ₗ[F] V from mult - mult.flip)

private theorem inner_apply (c x : A) : inner c x = c*x - x*c := rfl

private theorem inner_derivation (c x y : A) :
    inner c (x*y) = x * inner c y + inner c x * y := by
  simp only [inner_apply, mul_sub, sub_mul, mul_assoc]
  abel

private theorem inner_pivot_value (p q : Piv) :
    assign (inner (elt (den (pivot p).2))) (pivot q).1 = pivotValue p q := by
  change (mult (den (pivot p).2) (unitVec (gen (pivot q).1.1)) -
    mult (unitVec (gen (pivot q).1.1)) (den (pivot p).2)) (pivot q).1.2 = _
  rw [← den_mix_right, ← den_mix_left]
  change den _ _ - den _ _ = _
  rw [den_apply, den_apply]
  rfl

private theorem normalDerivation_zero (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    (h : ∀ p : Piv, assign d (pivot p).1 = 0) : d = 0 := by
  apply deriv_zero_of_assign_zero d hd
  intro k
  obtain ⟨g,j⟩ := k
  have hz (i : ℕ) : evalE (assign d) (rowByIndex i) = 0 := by
    unfold rowByIndex
    split
    · simp [evalE, h]
    · cases relationData[i-30]? with
      | none => rfl
      | some r =>
        obtain ⟨b,g,j⟩ := r
        exact eval_relation d hd b g j
  exact (unitExprCheck_sound (checked_witness g j) (assign d)).symm.trans
    (combineExpr_zero _ hz _)

private theorem derivations_inner (d : A →ₗ[F] A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b) :
    ∃ c : A, ∀ x : A, d x = c * x - x * c := by
  let c : A := ∑ p : Piv, assign d (pivot p).1 • elt (den (pivot p).2)
  have hc (q : Piv) : assign (inner c) (pivot q).1 = assign d (pivot q).1 := by
    calc
      assign (inner c) (pivot q).1 =
          ∑ p : Piv, assign d (pivot p).1 *
            assign (inner (elt (den (pivot p).2))) (pivot q).1 := by
        simp only [c, map_sum, map_smul, assign, LinearMap.sum_apply, LinearMap.smul_apply]
        change (∑ p : Piv, _ • vec (inner (elt (den (pivot p).2))
          (elt (unitVec (gen (pivot q).1.1))))) (pivot q).1.2 = _
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = _ := by
        simp [inner_pivot_value, checked_pivot, mul_ite]
  have hdiff (a b : A) : (d - inner c) (a * b) =
      a * (d - inner c) b + (d - inner c) a * b := by
    simp only [LinearMap.sub_apply, hd, inner_derivation, mul_sub, sub_mul]
    abel
  have hn (p : Piv) : assign (d - inner c) (pivot p).1 = 0 := by
    change assign d (pivot p).1 - assign (inner c) (pivot p).1 = 0
    rw [hc, sub_self]
  have heq := sub_eq_zero.mp (normalDerivation_zero (d - inner c) hdiff hn)
  exact ⟨c, fun x => DFunLike.congr_fun heq x⟩


private def radicalPart : Submodule A A where
  carrier := {x : A | vec x 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change vec x 0 + vec y 0 = 0; rw [hx,hy,add_zero]
  smul_mem' r x hx := by
    change mult (vec r) (vec x) 0 = 0
    exact mult_hasOrder (n := 0) (fun _ h => by omega) (hasOrder_one hx) 0 (by decide)

private theorem not_semisimple : ¬ IsSemisimpleRing A := by
  intro h
  let J := radicalPart
  have hJ : J ≠ ⊥ := by
    intro hbot
    have he : elt (unitVec 1) ∈ J := by
      change unitVec 1 0 = 0
      decide
    have hzero := (Submodule.mem_bot A).mp (hbot ▸ he)
    have hh := congrArg (fun x : A => vec x 1) hzero
    change unitVec 1 1 = (0 : F) at hh
    simp [unitVec] at hh
  have hJtop : J ≠ ⊤ := by
    intro ht
    have hm : (1 : A) ∈ J := ht.symm ▸ Submodule.mem_top
    change unitVec 0 0 = 0 at hm
    simp [unitVec] at hm
  obtain ⟨C, hC⟩ := exists_isCompl J
  have hCproper : C ≠ ⊤ := by
    intro e
    exact hJ (by simpa [e] using hC.inf_eq_bot)
  have hle : C ≤ J := by
    intro a ha
    change vec a 0 = 0
    by_contra hz
    obtain ⟨u, rfl⟩ := isUnit_of_coord_ne_zero a hz
    have h1 : (1 : A) ∈ C := by
      simpa [smul_eq_mul] using C.smul_mem (↑u⁻¹ : A) ha
    exact hCproper (top_unique (fun b _ => by simpa [smul_eq_mul] using C.smul_mem b h1))
  exact hJtop ((sup_eq_left.mpr hle).symm.trans hC.sup_eq_top)

private def lambdaData : Array F := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6]

private def inverseFrobData : Array Row := #[
  [(31,6)],
  [(29,5)],
  [(30,6)],
  [(27,2)],
  [(28,1)],
  [(30,2), (24,5)],
  [(22,2)],
  [(16,6)],
  [(26,6)],
  [(21,1)],
  [(23,1)],
  [(18,6)],
  [(25,2)],
  [(17,5)],
  [(20,3)],
  [(19,6)],
  [(7,6)],
  [(13,5)],
  [(25,5), (23,4), (11,2), (20,6), (21,5)],
  [(15,6)],
  [(14,2), (18,4)],
  [(22,1), (9,3), (18,1)],
  [(21,5), (6,3)],
  [(10,3), (18,5)],
  [(26,1), (5,6)],
  [(18,1), (12,6)],
  [(30,5), (24,2), (8,5)],
  [(3,5)],
  [(4,6)],
  [(1,3)],
  [(26,6), (5,1), (2,3)],
  [(0,6)]
]



private def scalarEval (v : I → F) : Row → F
  | [] => 0
  | (j,c) :: r => c * v j + scalarEval v r

private def lambdaV : V →ₗ[F] F :=
  basis.constr F (fun i => lambdaData[i.val]?.getD 0)

private def lambdaA : A →ₗ[F] F := lambdaV

private theorem lambda_row (r : Row) : lambdaV (den r) =
    scalarEval (fun i => lambdaData[i.val]?.getD 0) r := by
  induction r with
  | nil => simp [den, scalarEval]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    change lambdaV (c • unitVec i + den xs) = _
    rw [map_add, map_smul, ih, ← basis_apply i]
    change c * lambdaV (basis i) + _ = _
    rw [lambdaV, Module.Basis.constr_basis]
    rfl

private def frob : V →ₗ[F] V :=
  LinearMap.pi (fun i => lambdaV.comp (mult (unitVec i)))

private def functionalRow : Row → V →ₗ[F] F
  | [] => 0
  | (i,c) :: r => c • LinearMap.proj i + functionalRow r

private theorem functionalRow_apply (r : Row) (x : V) :
    functionalRow r x = scalarEval x r := by
  induction r with
  | nil => rfl
  | cons p r ih => obtain ⟨i,c⟩ := p; simp [functionalRow, scalarEval, ih]

private def inverseFrob : V →ₗ[F] V :=
  LinearMap.pi (fun i => functionalRow (inverseFrobData[i.val]?.getD []))

set_option maxHeartbeats 2500000 in
private theorem checked_frob (i : I) : ∀ j : I,
    scalarEval (fun k => scalarEval (fun t => lambdaData[t.val]?.getD 0) (table k j))
      (inverseFrobData[i.val]?.getD []) = unitVec j i := by
  fin_cases i <;> decide

private theorem frob_basis (k j : I) :
    frob (unitVec j) k = scalarEval (fun t => lambdaData[t.val]?.getD 0) (table k j) := by
  change lambdaV (mult (unitVec k) (unitVec j)) = _
  rw [mult_basis, lambda_row]

private theorem inverseFrob_left : Function.LeftInverse inverseFrob frob := by
  have h : inverseFrob.comp frob = LinearMap.id := by
    apply basis.ext
    intro j
    rw [basis_apply]
    funext i
    change functionalRow (inverseFrobData[i.val]?.getD []) (frob (unitVec j)) = unitVec j i
    rw [functionalRow_apply]
    simp only [show frob (unitVec j) =
      fun k => scalarEval (fun t => lambdaData[t.val]?.getD 0) (table k j) from
        funext fun k => frob_basis k j, checked_frob]
  exact fun x => DFunLike.congr_fun h x

private def frobEquiv : V ≃ₗ[F] V :=
  LinearEquiv.ofBijective frob ⟨inverseFrob_left.injective,
    LinearMap.injective_iff_surjective.mp inverseFrob_left.injective⟩

private theorem separates {x y : A}
    (h : ∀ b : A, lambdaA (b*x) = lambdaA (b*y)) : x = y := by
  change vec x = vec y
  apply inverseFrob_left.injective
  funext i
  exact h (elt (unitVec i))

private def represent (t : A →ₗ[F] F) (x : A) : A :=
  elt (frobEquiv.symm (fun i => t (elt (unitVec i) * x)))

private theorem represent_apply (t : A →ₗ[F] F) (x b : A) :
    lambdaA (b * represent t x) = t (b*x) := by
  have h : lambdaV.comp (mult.flip (vec (represent t x))) = t.comp (mult.flip (vec x)) := by
    apply basis.ext
    intro i
    rw [basis_apply]
    change frob (frobEquiv.symm (fun k => t (elt (unitVec k) * x))) i =
      t (elt (unitVec i) * x)
    exact congrFun (frobEquiv.apply_symm_apply _) i
  exact DFunLike.congr_fun h (vec b)

private theorem candidate_injective : Module.Injective A A := by
  apply Module.Baer.injective
  intro J g
  let P := J.restrictScalars F
  obtain ⟨W, hW⟩ := exists_isCompl P
  let q : A →ₗ[F] P := P.projectionOnto W hW
  let t : A →ₗ[F] F := lambdaA.comp ((g.restrictScalars F).comp q)
  let h : A →ₗ[A] A :=
    { toFun := represent t
      map_add' := fun x y => by
        apply separates
        intro b
        rw [mul_add, map_add, represent_apply, represent_apply, represent_apply, mul_add, map_add]
      map_smul' := fun a x => by
        change represent t (a*x) = a*represent t x
        apply separates
        intro b
        rw [represent_apply, ← mul_assoc b a x, ← represent_apply, mul_assoc] }
  refine ⟨h, fun x hx => ?_⟩
  change represent t x = g ⟨x,hx⟩
  apply separates
  intro b
  rw [represent_apply]
  have hbx : b*x ∈ P := J.smul_mem b hx
  change lambdaA (g (q (b*x))) = _
  rw [show q (b*x) = ⟨b*x,hbx⟩ from Submodule.projectionOnto_apply_of_mem_left hW hbx]
  change lambdaA (g (b • (⟨x,hx⟩ : J))) = _
  rw [map_smul]
  rfl


end

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257859.main) := by
  intro h
  have hn := @h Counterexample.F Counterexample.A inferInstance
    Counterexample.candidateRing Counterexample.candidateAlgebra Counterexample.candidateFiniteDimensional
    Counterexample.candidate_local Counterexample.candidate_injective Counterexample.not_semisimple
  have hs := ext_subsingleton_of_derivations_inner Counterexample.F Counterexample.A
    Counterexample.derivations_inner
  exact (not_nontrivial_iff_subsingleton.mpr hs) hn

