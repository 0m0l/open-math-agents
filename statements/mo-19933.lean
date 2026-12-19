import Mathlib

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

def period : ℂ := (2 * (Real.pi : ℂ)) * Complex.I

def base (w : ℂ) : {z : ℂ // z ≠ 0} := ⟨Complex.exp w, Complex.exp_ne_zero w⟩

def solution (a α w : ℂ) : ℂ := Complex.exp (a * Complex.exp w + α * w)

def multiplier (α : ℂ) (n : ℤ) : ℂ := Complex.exp (α * ((n : ℂ) * period))

def liftedEndpoint (w : ℂ) (γ : Path (base w) (base w)) : ℂ :=
  Complex.isCoveringMap_exp.liftPath γ w γ.source 1

def continuationScalar (a α w : ℂ) (γ : Path (base w) (base w)) : ℂ :=
  solution a α (liftedEndpoint w γ) / solution a α w

/-- The logarithmic inverse chart based at a chosen point of the covering. -/
def localCoordinate (w z : ℂ) : ℂ := w + Complex.log (z / Complex.exp w)

/-- The coefficient of the equation in the coordinate u = 1/z at infinity. -/
def infinityCoefficient (a α u : ℂ) : ℂ :=
  (a + α / u⁻¹) * (-(u ^ 2)⁻¹)

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

def entireAlgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' r := differentiable_const r
  zero_mem' := differentiable_const (0 : ℂ)
  one_mem' := differentiable_const (1 : ℂ)

abbrev Entire := ↥entireAlgebra

def entire (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Entire := ⟨f, hf⟩

instance : NoZeroDivisors Entire where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      have hex : ∃ a, f.val a ≠ 0 := by
        by_contra! hpoint
        exact hf (Subtype.ext (funext hpoint))
      obtain ⟨a, ha⟩ := hex
      have hn : ∀ᶠ z in 𝓝 a, f.val z ≠ 0 :=
        f.property.continuous.continuousAt (compl_singleton_mem_nhds_iff.mpr ha)
      apply Subtype.ext
      apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
      · exact fun w _ => (show Differentiable ℂ g.val from g.property).analyticAt w
      · exact fun w _ => (differentiable_const (0 : ℂ)).analyticAt w
      · filter_upwards [hn] with z hz
        have h' : f.val z * g.val z = 0 := congrArg (fun t : Entire => t.val z) h
        exact (mul_eq_zero.mp h').resolve_left hz

instance : IsDomain Entire := NoZeroDivisors.to_isDomain _

def entireD : Derivation ℂ Entire Entire where
  toFun f := entire (fun z => Complex.exp (-z) * deriv f.val z)
    ((Complex.differentiable_exp.comp differentiable_neg).mul f.property.deriv)
  map_add' f g := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv (f.val + g.val) z =
      Complex.exp (-z) * deriv f.val z + Complex.exp (-z) * deriv g.val z
    rw [deriv_add (f.property z) (g.property z), mul_add]
  map_smul' r f := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv (fun w => r * f.val w) z =
      r * (Complex.exp (-z) * deriv f.val z)
    rw [deriv_const_mul r (f.property z)]
    ring
  map_one_eq_zero' := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv (fun _ : ℂ => (1 : ℂ)) z = 0
    simp
  leibniz' f g := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv (f.val * g.val) z =
      f.val z * (Complex.exp (-z) * deriv g.val z) +
        g.val z * (Complex.exp (-z) * deriv f.val z)
    rw [deriv_mul (f.property z) (g.property z)]
    ring

abbrev Meromorphic := FractionRing Entire

abbrev efrac : Entire →+* Meromorphic := algebraMap Entire Meromorphic

def complexScalar : ℂ →+* Meromorphic := efrac.comp (algebraMap ℂ Entire)

section

local instance meromorphicOppositeModule :
    Module Meromorphicᵐᵒᵖ Meromorphic := Semiring.toOppositeModule
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
local instance meromorphicCentralScalar :
    IsCentralScalar Meromorphic Meromorphic := CommSemigroup.isCentralScalar

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
def meromorphicDualOnEntire : Entire →+* TrivSqZeroExt Meromorphic Meromorphic where
  toFun x := ⟨efrac x, efrac (entireD x)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change efrac (x + y) = efrac x + efrac y
      exact efrac.map_add x y
    · change efrac (entireD (x + y)) = efrac (entireD x) + efrac (entireD y)
      rw [entireD.map_add, map_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact efrac.map_mul x y
    · change efrac (entireD (x * y)) =
        efrac x * efrac (entireD y) + efrac (entireD x) * efrac y
      rw [entireD.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      rw [mul_comm (efrac y)]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
def meromorphicDual : Meromorphic →+* TrivSqZeroExt Meromorphic Meromorphic :=
  IsLocalization.lift (M := Entire⁰) (g := meromorphicDualOnEntire) (fun y => by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    exact isUnit_iff_ne_zero.mpr
      (fun hy => (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
        (IsFractionRing.injective Entire Meromorphic (hy.trans efrac.map_zero.symm))))

def meromorphicD (u : Meromorphic) : Meromorphic := (meromorphicDual u).snd

end

def deckOnEntire (a : ℂ) : Entire ≃+* Entire where
  toFun f := entire (fun z => f.val (z + a))
    (f.property.comp (differentiable_id.add (differentiable_const a)))
  invFun f := entire (fun z => f.val (z - a))
    (f.property.comp (differentiable_id.sub (differentiable_const a)))
  left_inv f := Subtype.ext (funext (fun z => by
    change f.val (z - a + a) = f.val z
    rw [sub_add_cancel]))
  right_inv f := Subtype.ext (funext (fun z => by
    change f.val (z + a - a) = f.val z
    rw [add_sub_cancel_right]))
  map_add' f g := Subtype.ext rfl
  map_mul' f g := Subtype.ext rfl

def deckOnField (a : ℂ) : Meromorphic ≃+* Meromorphic :=
  IsFractionRing.ringEquivOfRingEquiv (deckOnEntire a)

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

def entireCoordinate : Entire := entire Complex.exp Complex.differentiable_exp

def entireSolution (a α : ℂ) : Entire :=
  entire (solution a α)
    (((Complex.differentiable_exp.const_mul a).add
      (differentiable_id.const_mul α)).cexp)

def meromorphicCoordinate : Meromorphic := efrac entireCoordinate

def meromorphicSolution (a α : ℂ) : Meromorphic := efrac (entireSolution a α)

def coefficientElement (a α : ℂ) : Meromorphic :=
  algebraMap ℂ Meromorphic a + algebraMap ℂ Meromorphic α / meromorphicCoordinate

def baseField : IntermediateField ℂ Meromorphic :=
  IntermediateField.adjoin ℂ ({meromorphicCoordinate} : Set Meromorphic)

def pvField (a α : ℂ) : IntermediateField ↥baseField Meromorphic :=
  IntermediateField.adjoin ↥baseField ({meromorphicSolution a α} : Set Meromorphic)

def baseCoordinate : ↥baseField :=
  ⟨meromorphicCoordinate, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

def pvGenerator (a α : ℂ) : ↥(pvField a α) :=
  ⟨meromorphicSolution a α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

def baseCoefficient (a α : ℂ) : ↥baseField :=
  algebraMap ℂ ↥baseField a + algebraMap ℂ ↥baseField α / baseCoordinate

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

/-- Differential automorphisms preserve the derivation and fix the base field. -/
def differentialGalois (a α : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α)) : Prop :=
  ∀ x y, y.val = meromorphicD x.val → (σ y).val = meromorphicD (σ x).val

def galoisScalars (a α : ℂ) : Set ℂ :=
  {c | ∃ σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α),
    differentialGalois a α σ ∧
    σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α}

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Filter
open scoped Topology

/--
Scope: the first question of https://mathoverflow.net/questions/19933.
The conclusion of Schlesinger's density theorem persists for the family
`y' = (a + α / z) y` with `a ≠ 0` and `α.im ≠ 0`, despite the irregular
singularity at infinity. The base field and its Picard–Vessiot extension sit
in the field of quotients of entire functions on the logarithmic cover.
In this rank-one case the matrix group is the multiplicative group, and
Zariski density is expressed by polynomial vanishing on its scalar entries.
-/
theorem main :
    ∀ a α : ℂ, a ≠ 0 → α.im ≠ 0 →
      IsCoveringMap base ∧
      (∀ w z : ℂ, z ≠ 0 → Complex.exp (localCoordinate w z) = z) ∧
      (∀ w v : ℂ, -Real.pi < (v - w).im → (v - w).im ≤ Real.pi →
        localCoordinate w (Complex.exp v) = v) ∧
      (∀ w z : ℂ, z / Complex.exp w ∈ Complex.slitPlane →
        HasDerivAt (fun u => solution a α (localCoordinate w u))
          ((a + α / z) * solution a α (localCoordinate w z)) z) ∧
      (∀ u : ℂ, u ≠ 0 →
        deriv (fun v : ℂ => v⁻¹) u * (a + α / u⁻¹) = infinityCoefficient a α u) ∧
      (¬ ∃ b : ℂ, Tendsto (fun u : ℂ => u * infinityCoefficient a α u)
        (𝓝[≠] (0 : ℂ)) (𝓝 b)) ∧
      (∃ e : RatFunc ℂ ≃ₐ[ℂ] ↥baseField, e RatFunc.X = baseCoordinate) ∧
      meromorphicD meromorphicCoordinate = 1 ∧
      (∀ x : ↥baseField, meromorphicD x.val ∈ baseField) ∧
      (∀ x : ↥(pvField a α), meromorphicD x.val ∈ pvField a α) ∧
      pvGenerator a α ≠ 0 ∧
      meromorphicD (pvGenerator a α).val =
        (baseCoefficient a α).val * (pvGenerator a α).val ∧
      (∀ x : ↥(pvField a α), meromorphicD x.val = 0 ↔
        ∃ c : ℂ, x = algebraMap ℂ ↥(pvField a α) c) ∧
      galoisScalars a α = {c : ℂ | c ≠ 0} ∧
      (∀ σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α),
        differentialGalois a α σ →
        ∃ c : ℂ, c ≠ 0 ∧
          σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α) ∧
      (∀ (σ τ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α)),
        σ (pvGenerator a α) = τ (pvGenerator a α) → σ = τ) ∧
      (∀ w : ℂ, Set.range (continuationScalar a α w) = Set.range (multiplier α)) ∧
      (∀ w : ℂ, ∀ γ η : Path (base w) (base w), γ.Homotopic η →
        continuationScalar a α w γ = continuationScalar a α w η) ∧
      (∀ w z : ℂ, ∀ n : ℤ,
        solution a α (localCoordinate (w + (n : ℂ) * period) z) =
          solution a α (localCoordinate w z) * multiplier α n) ∧
      (∀ n : ℤ, ∃ σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α),
        differentialGalois a α σ ∧
        σ (pvGenerator a α) =
          algebraMap ℂ ↥(pvField a α) (multiplier α n) * pvGenerator a α ∧
        ∀ x : ↥(pvField a α),
          ((σ x : ↥(pvField a α)) : Meromorphic) =
            deckOnField ((n : ℂ) * period) (x : Meromorphic)) ∧
      (∀ w : ℂ, Set.range (continuationScalar a α w) ⊆ galoisScalars a α) ∧
      (∀ w : ℂ, ∀ p : Polynomial ℂ,
        (∀ c ∈ Set.range (continuationScalar a α w), p.eval c = 0) → p = 0) := by
  sorry

end OMA.S_mo_19933
