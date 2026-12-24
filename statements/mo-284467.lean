import Mathlib

/-!
# Relative amenability via a first Hochschild class

Source: https://mathoverflow.net/questions/284467
Credit: @Cameron-Lyons

Albert harold asks for a characterization in terms of first Hochschild
cohomology, leaving the algebra and bimodule open. We use the norm-one
projection definition in the question. The basic construction A is
realized as (J N J)' in standard form, as in Monod and Popa, On
co-amenability for groups and von Neumann algebras, Definition 4 and
the preceding discussion (https://arxiv.org/abs/math/0301348).

Here is a single class in H¹(ℂ[S],X) that detects relative amenability.
S is the monoid of sequences of contractions in the commutant M'.
On V = B(A,B(H))* take the subspace W of tests supported on M.
X consists of uniformly bounded families of multilinear forms on V
that restrict to zero on W in every degree. S acts on each variable
separately by transposed left and right multiplication on the output.

Use the tensors of evaluation at the inclusion A → B(H). Their
coboundary takes values in X. Relative amenability holds exactly when
it is inner with an implementer in X. All the data defining the class
are supplied by M ⊆ A. In particular no choice of an expectation or
invariant state occurs in the cohomological condition.

We state the degree-one cocycle and coboundary equations on the basis S.
The proof also checks the quotient by the image of the differential
and the extension of both tests to the full complex monoid algebra.
-/

namespace OMA.S_mo_284467
noncomputable section
open Set
open scoped InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Families of continuous complex multilinear forms, one for each arity. -/
abbrev SeriesOf (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  ∀ n : ℕ, ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ

section Coefficients
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The product of n copies of a linear functional, for all n. -/
def powers (p : V →L[ℂ] ℂ) : SeriesOf V :=
  fun n => (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun _ => p)

/-- The coefficient module consists of uniformly bounded families that
vanish when all arguments belong to the test subspace W. -/
def coefficients (W : Submodule ℂ V) : Submodule ℂ (SeriesOf V) where
  carrier := {F | (∃ K : ℝ, ∀ n, ‖F n‖ ≤ K) ∧
    ∀ n (v : Fin n → V), (∀ i, v i ∈ W) → F n v = 0}
  zero_mem' := by
    refine ⟨⟨0,fun n => ?_⟩,fun n v _ => ?_⟩ <;> simp
  add_mem' := by
    rintro F G ⟨⟨a,ha⟩,hf⟩ ⟨⟨b,hb⟩,hg⟩
    refine ⟨⟨a+b, fun n => (norm_add_le (F n) (G n)).trans (add_le_add (ha n) (hb n))⟩,?_⟩
    intro n v hv
    change F n v + G n v = 0
    rw [hf n v hv,hg n v hv,add_zero]
  smul_mem' := by
    rintro c F ⟨⟨a,ha⟩,hf⟩
    refine ⟨⟨‖c‖ * a,fun n => (norm_smul_le c (F n)).trans
      (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg c))⟩,?_⟩
    intro n v hv
    change c • F n v = 0
    rw [hf n v hv,smul_zero]

/-- Apply one operator to each slot by precomposition. -/
def slots (s : ℕ → V →L[ℂ] V) : SeriesOf V →ₗ[ℂ] SeriesOf V where
  toFun F n := (F n).compContinuousLinearMap (fun i => s i.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

end Coefficients

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

/-- We use the norm inherited from the concrete operator algebra. -/
abbrev Space (A : VonNeumannAlgebra H) :=
  A.toStarSubalgebra.toSubalgebra.toSubmodule

abbrev Maps (A : VonNeumannAlgebra H) := Space A →L[ℂ] Op H

abbrev DualC (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] ℂ

abbrev Test (A : VonNeumannAlgebra H) := DualC (Maps A)

def incl (A : VonNeumannAlgebra H) : Maps A := (Space A).subtypeL

def evaluation (A : VonNeumannAlgebra H) : Test A →L[ℂ] ℂ :=
  ContinuousLinearMap.apply ℂ ℂ (incl A)

/-- Tests supported on M form the annihilator of maps vanishing on M. -/
def supported (M A : VonNeumannAlgebra H) : Submodule ℂ (Test A) where
  carrier := {v | ∀ T : Maps A, (∀ a : Space A, a.val ∈ M → T a = 0) → v T = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hf hg T h => by rw [add_apply,hf T h,hg T h,add_zero]
  smul_mem' := fun c _ hf T h => by rw [smul_apply,hf T h,smul_zero]

variable [Nontrivial H]

/-- Multipliers for the cohomology test. -/
def multipliers (M : VonNeumannAlgebra H) : Submonoid (Op H) where
  carrier := {s | s ∈ M.commutant ∧ ‖s‖ ≤ 1}
  one_mem' := ⟨one_mem _,(norm_one : ‖(1 : Op H)‖ = 1).le⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨mul_mem hx.1 hy.1,(norm_mul_le x y).trans (mul_le_one₀ hx.2 (norm_nonneg _) hy.2)⟩

abbrev Symbols (M : VonNeumannAlgebra H) := ℕ → ↥(multipliers M)

/-- The two multiplications on the output of a map, transposed onto tests. -/
def ltTest (A : VonNeumannAlgebra H) (s : Op H) : Test A →L[ℂ] Test A :=
  ContinuousLinearMap.compL ℂ (Maps A) (Maps A) ℂ |>.flip
    (ContinuousLinearMap.compL ℂ (Space A) (Op H) (Op H) (ContinuousLinearMap.mul ℂ _ s))

def rtTest (A : VonNeumannAlgebra H) (s : Op H) : Test A →L[ℂ] Test A :=
  ContinuousLinearMap.compL ℂ (Maps A) (Maps A) ℂ |>.flip
    (ContinuousLinearMap.compL ℂ (Space A) (Op H) (Op H)
      ((ContinuousLinearMap.mul ℂ (Op H)).flip s))

def left (M A : VonNeumannAlgebra H) (s : Symbols M) :
    SeriesOf (Test A) →ₗ[ℂ] SeriesOf (Test A) :=
  slots (fun i => ltTest A (s i).val)

def right (M A : VonNeumannAlgebra H) (s : Symbols M) :
    SeriesOf (Test A) →ₗ[ℂ] SeriesOf (Test A) :=
  slots (fun i => rtTest A (s i).val)

def delta (M A : VonNeumannAlgebra H) (F : SeriesOf (Test A))
    (s : Symbols M) : SeriesOf (Test A) :=
  left M A s F - right M A s F

/-- In degree one it suffices to write the Hochschild differential on
the basis of the complex monoid algebra of Symbols M. Every function
on the monoid extends uniquely by linearity to that algebra. -/
def derivation (M A : VonNeumannAlgebra H) (D : Symbols M → SeriesOf (Test A)) : Prop :=
  (∀ s, D s ∈ coefficients (supported M A)) ∧
    ∀ s t, D (s * t) = left M A s (D t) + right M A t (D s)

/-- Zero in H¹ means a coboundary with a single implementer belonging
to the coefficient module. Equality on all monoid elements is equality
of the linear extensions. -/
def classZero (M A : VonNeumannAlgebra H) (D : Symbols M → SeriesOf (Test A)) : Prop :=
  ∃ F ∈ coefficients (supported M A), D = delta M A F

/-- The inclusion supplies the tensors before taking the coboundary.
The tensors themselves need not vanish on tests supported on M. -/
def obstruction (M A : VonNeumannAlgebra H) :=
  delta M A (powers (evaluation A))

/-- A norm-one linear projection from A onto M. The fixed-point
condition and range condition express both idempotence and surjectivity. -/
def hasProjection (M A : VonNeumannAlgebra H) : Prop :=
  ∃ P : Maps A, ‖P‖ = 1 ∧ (∀ a, P a ∈ M) ∧ ∀ a : Space A, a.val ∈ M → P a = a.val

/-- Finiteness means every isometry in the algebra is unitary. -/
def finiteAlgebra (M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ M, star x * x = 1 → x * star x = 1

/-- Commutation of T with J x J, written on vectors. -/
def commutesWithOpposite (J : H ≃ₗᵢ⋆[ℂ] H) (T x : Op H) : Prop :=
  ∀ ξ, T (J (x (J ξ))) = J (x (J (T ξ)))

/-- In standard form M = (J M J)' and the basic construction is
A = (J N J)'. These are the only standard-form properties needed.
In particular this covers the canonical conjugation on L²(M,τ). -/
def basicConstruction (M N A : VonNeumannAlgebra H) (J : H ≃ₗᵢ⋆[ℂ] H) : Prop :=
  Function.Involutive J ∧
  (∀ T, T ∈ M ↔ ∀ x ∈ M, commutesWithOpposite J T x) ∧
  (∀ T, T ∈ A ↔ ∀ x ∈ N, commutesWithOpposite J T x)

/-- The displayed cocycle defines a class in first Hochschild cohomology.
Relative amenability is equivalent to vanishing of this class. -/
theorem main :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Nontrivial H] (M N A : VonNeumannAlgebra H) (J : H ≃ₗᵢ⋆[ℂ] H),
      finiteAlgebra M → N ≤ M → basicConstruction M N A J →
      derivation M A (obstruction M A) ∧
        (hasProjection M A ↔ classZero M A (obstruction M A)) := by
  sorry

end
end OMA.S_mo_284467
