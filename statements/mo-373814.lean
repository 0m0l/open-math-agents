import Mathlib

/-!
# Perfect modules for the Beilinson algebra

Source: https://mathoverflow.net/questions/373814 (Mare)
Credit: @evnsnclr

For every Beilinson algebra in the question, the direct sum over its simple modules S of
Ext from S to the regular module in degree grade(S) is a tilting module.

The question's sum has n simple modules, and its n = 2 case is the two-arrow Kronecker
algebra. Accordingly, the positive integer n counts both the vertices and the arrows
between consecutive vertices. This is the presentation on page 1155 of the cited paper
with its index shifted by one (https://doi.org/10.1007/s11425-012-4388-9). Equivalently,
it is the upper triangular
matrix algebra with entries in the homogeneous polynomials of degree j - i in position
(i,j), using n variables. Paths with the same endpoints become equal precisely when
their arrow labels are related by adjacent swaps. With this indexing the projective space
mentioned in the opening sentence has dimension n - 1. The base is an arbitrary field
as in the cited presentation.

The summands indexed by the vertices use the one-dimensional left simples, on which
a matrix acts by its diagonal entry at that vertex. In the question's definition of U_M,
grade is the least degree with nonzero Ext into the left regular module, with infinity
for an empty set of degrees. The vertex simples have finite grade. The resulting
Ext group is a right module via right multiplication on that regular module, so W is
a left module over the opposite ring. Its finite product represents the indicated
finite direct sum. Tilting means finite generation, finite projective dimension,
vanishing positive self-Ext as in the question, and a finite exact coresolution of
the right regular module by direct summands of finite sums of W.

For n = 1, 2, 3, 4 over the fields of two and three elements, matrix ranks in the vertex
Koszul complexes gave grades (0, …, n - 1). In the Kronecker case the degree-zero
diagonal blocks have dimension one and the off-diagonal block has dimension two.
Using the computed grades and derived duality to compare self-Ext with Ext between
shifted simples gave dimension zero in each degree from 1 through n - 1 for n = 2, 3, 4.
At n = 1 the only block has dimension one and W is the regular module.

Not stated here: the separate endomorphism algebra isomorphism with the Koszul dual
and the open-ended request for a broader or geometric interpretation.
-/

namespace OMA.S_mo_373814

open CategoryTheory CategoryTheory.Abelian
open scoped BigOperators

universe u

/-- The Beilinson algebra in the matrix realization of its commutativity relations. -/
def beilinsonSubring (k : Type u) [Field k] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k)) where
  carrier := {a | (∀ i j, j < i → a i j = 0) ∧
    ∀ i j, (a i j).IsHomogeneous (j.val - i.val)}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro i j
    change (0 : MvPolynomial (Fin n) k).IsHomogeneous (j.val - i.val)
    exact MvPolynomial.isHomogeneous_zero (Fin n) k _
  one_mem' := by
    constructor
    · intro i j h
      exact Matrix.one_apply_ne (ne_of_gt h)
    · intro i j
      by_cases h : i = j
      · subst j
        simpa using (MvPolynomial.isHomogeneous_one (σ := Fin n) k)
      · rw [Matrix.one_apply_ne h]
        exact MvPolynomial.isHomogeneous_zero (Fin n) k _
  add_mem' := by
    intro a b ha hb
    exact ⟨fun i j h => by simp [ha.1 i j h, hb.1 i j h],
      fun i j => (ha.2 i j).add (hb.2 i j)⟩
  neg_mem' := by
    intro a ha
    exact ⟨fun i j h => by simp [ha.1 i j h], fun i j => (ha.2 i j).neg⟩
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hli : l < i
      · rw [ha.1 i l hli, zero_mul]
      · rw [hb.1 l j (lt_of_lt_of_le hij (le_of_not_gt hli)), mul_zero]
    · intro i j
      rw [Matrix.mul_apply]
      apply (MvPolynomial.homogeneousSubmodule (Fin n) k _).sum_mem
      intro l _
      by_cases hil : i ≤ l
      · by_cases hlj : l ≤ j
        · have hil' : i.val ≤ l.val := hil
          have hlj' : l.val ≤ j.val := hlj
          have hdeg : l.val - i.val + (j.val - l.val) = j.val - i.val := by omega
          rw [MvPolynomial.mem_homogeneousSubmodule, ← hdeg]
          exact (ha.2 i l).mul (hb.2 l j)
        · rw [hb.1 l j (lt_of_not_ge hlj), mul_zero]
          exact Submodule.zero_mem _
      · rw [ha.1 i l (lt_of_not_ge hil), zero_mul]
        exact Submodule.zero_mem _

abbrev Beilinson (k : Type u) [Field k] (n : ℕ) := ↥(beilinsonSubring k n)

/-- The diagonal character at a vertex. -/
noncomputable def vertexCharacter {k : Type u} [Field k] {n : ℕ} (i : Fin n) : Beilinson k n →+* k where
  toFun a := MvPolynomial.constantCoeff (a.val i i)
  map_zero' := map_zero MvPolynomial.constantCoeff
  map_one' := by simp
  map_add' _ _ := map_add MvPolynomial.constantCoeff _ _
  map_mul' a b := by
    change MvPolynomial.constantCoeff ((a.val * b.val) i i) =
      MvPolynomial.constantCoeff (a.val i i) * MvPolynomial.constantCoeff (b.val i i)
    rw [Matrix.mul_apply, Finset.sum_eq_single i, map_mul]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with h | h
      · rw [a.property.1 i l h, zero_mul]
      · rw [b.property.1 l i h, mul_zero]
    · simp

noncomputable def vertexSimple (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    ModuleCat.{u} (Beilinson k n) :=
  letI : Module (Beilinson k n) k := Module.compHom k (vertexCharacter i)
  ModuleCat.of (Beilinson k n) k

abbrev regular (R : Type u) [Ring R] : ModuleCat.{u} R := ModuleCat.of R R

open MulOpposite

/-- Right multiplication as an endomorphism of the left regular module. -/
def rightMultiplication {R : Type u} [Ring R] (a : R) : regular R ⟶ regular R :=
  ModuleCat.ofHom (LinearMap.mulRight R a)

/-- The action on Ext induced by right multiplication on the second argument. -/
noncomputable instance {R : Type u} [Ring R] (M : ModuleCat.{u} R) (g : ℕ) :
    Module Rᵐᵒᵖ (Ext M (regular R) g) where
  smul a x := x.comp (Ext.mk₀ (rightMultiplication (unop a))) (add_zero g)
  one_smul x := by
    change x.comp (Ext.mk₀ (rightMultiplication (1 : R))) _ = x
    simp [rightMultiplication]
  mul_smul a b x := by
    have h : rightMultiplication (unop b * unop a) =
        rightMultiplication (unop b) ≫ rightMultiplication (unop a) := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun y => (mul_assoc y (unop b) (unop a)).symm
    change x.comp (Ext.mk₀ (rightMultiplication (unop b * unop a))) _ =
      (x.comp (Ext.mk₀ (rightMultiplication (unop b))) _).comp
        (Ext.mk₀ (rightMultiplication (unop a))) _
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]
  smul_zero a := by
    change (0 : Ext M (regular R) g).comp (Ext.mk₀ (rightMultiplication (unop a))) _ = 0
    exact Ext.zero_comp M g _ g (add_zero g)
  smul_add a x y := by
    change (x + y).comp (Ext.mk₀ (rightMultiplication (unop a))) _ = _
    exact Ext.add_comp x y _ (add_zero g)
  add_smul a b x := by
    have h : rightMultiplication (unop (a + b)) =
        rightMultiplication (unop a) + rightMultiplication (unop b) := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun y => mul_add y (unop a) (unop b)
    change x.comp (Ext.mk₀ (rightMultiplication (unop (a + b)))) _ = _
    exact (congrArg (fun f => x.comp (Ext.mk₀ f) (add_zero g)) h).trans
      (by rw [Ext.mk₀_add, Ext.comp_add]
          rfl)
  zero_smul x := by
    change x.comp (Ext.mk₀ (rightMultiplication (0 : R))) _ = 0
    simp [rightMultiplication, LinearMap.mulRight_zero_eq_zero]

noncomputable def grade {R : Type u} [Ring R] (M : ModuleCat.{u} R) : ℕ∞ :=
  sInf {d | ∃ g : ℕ, d = (g : ℕ∞) ∧ Nontrivial (Ext M (regular R) g)}

noncomputable def W (k : Type u) [Field k] (n : ℕ) :
    ModuleCat.{u} (Beilinson k n)ᵐᵒᵖ :=
  ModuleCat.of _ (∀ i : Fin n, Ext (vertexSimple k i) (regular (Beilinson k n))
    (grade (vertexSimple k i)).toNat)

/-- Membership in add(T), the direct summands of finite direct sums of T. -/
def InAdd {R : Type u} [Ring R] (T M : ModuleCat.{u} R) : Prop :=
  ∃ (m : ℕ) (f : M ⟶ ModuleCat.of R (Fin m → T))
    (r : ModuleCat.of R (Fin m → T) ⟶ M), f ≫ r = 𝟙 M

/-- A finite exact coresolution of M by objects in add(T). -/
def HasAddCoresolution {R : Type u} [Ring R] (T : ModuleCat.{u} R) :
    ℕ → ModuleCat.{u} R → Prop
  | 0, M => InAdd T M
  | d + 1, M =>
    ∃ (N Q : ModuleCat.{u} R) (f : M ⟶ N) (g : N ⟶ Q),
      InAdd T N ∧ Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g ∧
        HasAddCoresolution T d Q

/-- Classical tilting for finitely generated modules. -/
def IsTilting {R : Type u} [Ring R] (T : ModuleCat.{u} R) : Prop :=
  Module.Finite R T ∧ projectiveDimension T ≠ ⊤ ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Ext T T i)) ∧
    ∃ d : ℕ, HasAddCoresolution T d (regular R)

theorem main : ∀ (k : Type u) [Field k] (n : ℕ), 0 < n → IsTilting (W k n) := by
  sorry

end OMA.S_mo_373814
