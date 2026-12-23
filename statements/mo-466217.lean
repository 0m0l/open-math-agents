import Mathlib

/-!
# On adelic integration
Source: https://mathoverflow.net/questions/466217

The question asks how a factorizable integral on the quotient of adelic GL(2) by the
positive real central scalars splits into local integrals. With product Haar measures
and the same dz/z normalization at infinity, the coefficient in that identity is 1.

The formalization uses Mathlib's finite adeles and the mixed real and complex space
for the infinite adeles. The normalized quotient measures are obtained by integrating
over a strip of length one in a logarithmic central coordinate. The finite measure
has the standard restricted product normalization on its finite cylinders. The
answer is the full factorization over the finite places and the archimedean quotient.
There is no answer on the source page.

Once the measures are normalized compatibly (product Haar measure, dz/z at infinity), the
identity follows directly from Fubini. No class-number factor appears because the post's
quotient removes only the positive central scalars at infinity. Constants such as h_K/w_K
typically enter only when one also quotients by K-rational points, which the post does
not do.
-/

namespace OMA.S_mo_466217

open MeasureTheory NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing BigOperators

noncomputable section

abbrev ArchRing (K : Type*) [Field K] := mixedEmbedding.mixedSpace K

abbrev Arch (K : Type*) [Field K] := GL (Fin 2) (ArchRing K)

abbrev FinitePart (K : Type*) [Field K] [NumberField K] := GL (Fin 2) 𝔸ᶠ[K]

abbrev Prime (K : Type*) [Field K] := HeightOneSpectrum (RingOfIntegers K)

abbrev Local (K : Type*) [Field K] [NumberField K] (v : Prime K) :=
  GL (Fin 2) (v.adicCompletion K)

def realDiagonal (K : Type*) [Field K] : ℝ →+* ArchRing K :=
  (RingHom.pi fun _ => RingHom.id ℝ).prod (RingHom.pi fun _ => Complex.ofRealHom)

def positiveUnits : Subgroup ℝˣ where
  carrier := {u | 0 < (u : ℝ)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change 0 < (a : ℝ) at ha
    change 0 < (b : ℝ) at hb
    change 0 < (a : ℝ) * (b : ℝ)
    exact mul_pos ha hb
  inv_mem' := by
    intro a ha
    change 0 < (↑(a⁻¹) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

def zPlus (K : Type*) [Field K] : Subgroup (Arch K) :=
  positiveUnits.map
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)).comp
      (Units.map (realDiagonal K).toMonoidHom))

def zPlusAdelic (K : Type*) [Field K] [NumberField K] :
    Subgroup (FinitePart K × Arch K) :=
  (⊥ : Subgroup (FinitePart K)).prod (zPlus K)

def archLog (K : Type*) [Field K] (v : InfinitePlace K) (a : Arch K) : ℝ := by
  classical
  let d : ArchRing K := (Matrix.GeneralLinearGroup.det a).val
  exact if hv : v.IsReal then Real.log |d.1 ⟨v, hv⟩| / 2
    else Real.log ‖d.2 ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp hv⟩‖ / 2

def strip (K : Type*) [Field K] (v : InfinitePlace K) : Set (Arch K) :=
  archLog K v ⁻¹' Set.Ico 0 1

def evalFinite (K : Type*) [Field K] [NumberField K] (v : Prime K) :
    FinitePart K →* Local K v :=
  Matrix.GeneralLinearGroup.map {
    toFun := fun a => a v
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

def integralSubgroup (K : Type*) [Field K] [NumberField K] (v : Prime K) :
    Set (Local K v) :=
  Set.range (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

def cylinder (K : Type*) [Field K] [NumberField K] (S : Finset (Prime K)) :
    Set (FinitePart K) :=
  {a | ∀ v ∉ S, evalFinite K v a ∈ integralSubgroup K v}

local instance (K : Type*) [Field K] : MeasurableSpace (Arch K) := borel _
local instance (K : Type*) [Field K] [NumberField K] : MeasurableSpace (FinitePart K) := borel _
local instance (K : Type*) [Field K] [NumberField K] (v : Prime K) :
    MeasurableSpace (Local K v) := borel _

local instance (K : Type*) [Field K] : MeasurableSpace (Arch K ⧸ zPlus K) :=
  MeasurableSpace.map QuotientGroup.mk inferInstance

local instance (K : Type*) [Field K] [NumberField K] :
    MeasurableSpace ((FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
  MeasurableSpace.map QuotientGroup.mk inferInstance

def archQuotientMeasure (K : Type*) [Field K] (v : InfinitePlace K)
    (μArch : Measure (Arch K)) : Measure (Arch K ⧸ zPlus K) :=
  (μArch.restrict (strip K v)).map QuotientGroup.mk

def adelicQuotientMeasure (K : Type*) [Field K] [NumberField K] (v : InfinitePlace K)
    (μf : Measure (FinitePart K)) (μArch : Measure (Arch K)) :
    Measure ((FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
  ((μf.prod μArch).restrict (Set.univ ×ˢ strip K v)).map QuotientGroup.mk

def finiteTest (K : Type*) [Field K] [NumberField K] (S : Finset (Prime K))
    (g : ∀ v, Local K v → ℂ) : FinitePart K → ℂ :=
  (cylinder K S).indicator fun a => ∏ v : S, g v (evalFinite K v a)

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] (v : InfinitePlace K)
      (μf : Measure (FinitePart K)) (μArch : Measure (Arch K))
      (μ : ∀ w : Prime K, Measure (Local K w)),
      ∀ [SigmaFinite μf] [SigmaFinite μArch] [∀ w, SigmaFinite (μ w)],
      Measure.IsHaarMeasure μf → Measure.IsHaarMeasure μArch →
      (∀ w, Measure.IsHaarMeasure (μ w) ∧ μ w (integralSubgroup K w) = 1) →
      ∀ (S : Finset (Prime K)),
      MeasurableSet (cylinder K S) →
      Measurable (fun a : FinitePart K => fun w : S => evalFinite K w a) →
      (μf.restrict (cylinder K S)).map (fun a => fun w : S => evalFinite K w a)
        = Measure.pi (fun w : S => μ w) →
      ∀ (g : ∀ w, Local K w → ℂ) (gArch : Arch K ⧸ zPlus K → ℂ)
        (G : (FinitePart K × Arch K) ⧸ zPlusAdelic K → ℂ),
      (∀ w, Measurable (g w)) → Measurable gArch → Measurable G →
      (∀ (a : FinitePart K) (b : Arch K),
        G (QuotientGroup.mk (a, b)) = finiteTest K S g a * gArch (QuotientGroup.mk b)) →
      (∫ x, G x ∂adelicQuotientMeasure K v μf μArch) =
        (∏ w : S, ∫ x, g w x ∂μ w) * ∫ y, gArch y ∂archQuotientMeasure K v μArch := by
  sorry

end

end OMA.S_mo_466217
