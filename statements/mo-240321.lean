import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace OMA.S_mo_240321

/-- Normalized Haar probability measure on a compact Hausdorff abelian group `G`. -/
noncomputable abbrev haarProb (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.Measure G :=
  MeasureTheory.Measure.addHaarMeasure ⊤

/-- `conv` is the convolution product on `L^∞(G, ℂ)` if `(conv f g)(x) = ∫ y, f y * g (x - y) ∂μ`
holds `μ`-almost everywhere for all `f, g ∈ L^∞(G, ℂ)` (uniquely determining `conv` via `Lp.ext`). -/
def IsLinftyConvolution {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (conv :
      MeasureTheory.Lp ℂ ⊤ (haarProb G) →L[ℂ]
        MeasureTheory.Lp ℂ ⊤ (haarProb G) →L[ℂ]
          MeasureTheory.Lp ℂ ⊤ (haarProb G)) : Prop :=
  ∀ f g : MeasureTheory.Lp ℂ ⊤ (haarProb G),
    (conv f g : G → ℂ) =ᵐ[haarProb G] fun x => ∫ y, f y * g (x - y) ∂(haarProb G)

/-- First Arens product `m □ n` on `A** = StrongDual ℂ (StrongDual ℂ A)` built purely from
`ContinuousLinearMap.compL` (`(firstArensProduct mul m n) φ = m (n ◁ φ)` by `rfl`, where
`(n ◁ φ) a = n (φ ◁ a)` and `(φ ◁ a) b = φ (mul a b)`). -/
noncomputable def firstArensProduct {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (mul : A →L[ℂ] A →L[ℂ] A)
    (m n : StrongDual ℂ (StrongDual ℂ A)) : StrongDual ℂ (StrongDual ℂ A) :=
  let step1 : StrongDual ℂ A →L[ℂ] A →L[ℂ] StrongDual ℂ A :=
    ((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp mul).flip
  m.comp ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ n).comp step1)

/-- An algebra multiplication `mul` on `B` is without order if left annihilation of `B` forces
`x = 0`, or right annihilation of `B` forces `x = 0`. -/
def IsWithoutOrder {B : Type*} [Zero B] (mul : B → B → B) : Prop :=
  (∀ x : B, (∀ y : B, mul x y = 0) → x = 0) ∨
    (∀ x : B, (∀ y : B, mul y x = 0) → x = 0)

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (conv :
        MeasureTheory.Lp ℂ ⊤ (haarProb G) →L[ℂ]
          MeasureTheory.Lp ℂ ⊤ (haarProb G) →L[ℂ]
            MeasureTheory.Lp ℂ ⊤ (haarProb G)),
      IsLinftyConvolution conv →
      IsWithoutOrder (fun m n => firstArensProduct conv m n) := by
  sorry

end OMA.S_mo_240321
