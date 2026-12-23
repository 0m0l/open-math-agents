import FormalConjectures.ErdosProblems.«706»
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Zorn
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Ultrafilter
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal
namespace D706
theorem compProd_map_base {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Z) [IsSFiniteKernel κ] (e : X ≃ᵐ Y) :
    (μ ⊗ₘ κ).map (Prod.map e id) = (μ.map e) ⊗ₘ (κ.comap e.symm e.symm.measurable) := by
  ext s hs
  have he : Measurable (Prod.map e (id : Z → Z)) := e.measurable.prodMap measurable_id
  rw [Measure.map_apply he hs,Measure.compProd_apply (he hs),Measure.compProd_apply hs]
  have hm : Measurable (fun y : Y => κ (e.symm y) (Prod.mk y ⁻¹' s)) := by
    change Measurable (fun y : Y => (κ.comap e.symm e.symm.measurable) y (Prod.mk y ⁻¹' s))
    exact Kernel.measurable_kernel_prodMk_left hs
  simp only [Kernel.comap_apply]
  rw [lintegral_map hm e.measurable]
  apply lintegral_congr
  intro x
  rw [e.symm_apply_apply]
  rfl
theorem condDistrib_baseEquiv {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsFiniteMeasure μ] {π : X → Y} {d : X → Z}
    (hπ : Measurable π) (hd : Measurable d) (e : Y ≃ᵐ W) :
    condDistrib d (e ∘ π) μ =ᵐ[(μ.map π).map e]
      (condDistrib d π μ).comap e.symm e.symm.measurable := by
  have hmap : (μ.map π).map e = μ.map (e ∘ π) := Measure.map_map e.measurable hπ
  rw [hmap]
  apply condDistrib_ae_eq_of_measure_eq_compProd (e ∘ π) hd.aemeasurable
  rw [← hmap, ← compProd_map_base, compProd_map_condDistrib hd.aemeasurable,
    Measure.map_map (e.measurable.prodMap measurable_id) (hπ.prodMk hd)]
  rfl
theorem condDistrib_equivariance {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsFiniteMeasure μ] {π : X → Y} {d : X → Z}
    (hπ : Measurable π) (hd : Measurable d)
    (T : X → X) (hT : MeasurePreserving T μ μ) (e : Y ≃ᵐ Y)
    (r : Z → Z) (hr : Measurable r)
    (hbase : π ∘ T = e ∘ π) (hφ : d ∘ T = r ∘ d) :
    ∀ᵐ x ∂μ, condDistrib d π μ (e (π x)) = (condDistrib d π μ (π x)).map r := by
  have h₀ := condDistrib_map (X:=π) (Y:=d) (ν:=μ) hπ.aemeasurable hd.aemeasurable hT.measurable.aemeasurable
  simp only [hT.map_eq,hbase,hφ] at h₀
  have h₁ := condDistrib_comp (mβ:=‹MeasurableSpace Y›) (Y:=d) (μ:=μ) π hd.aemeasurable hr
  have h₂ := condDistrib_baseEquiv μ hπ (hr.comp hd) e
  have hp : (μ.map π).map e = μ.map π := by
    rw [Measure.map_map e.measurable hπ, ← hbase,← Measure.map_map hπ hT.measurable,hT.map_eq]
  have hp' : μ.map (e ∘ π) = μ.map π := (Measure.map_map e.measurable hπ).symm.trans hp
  rw [hp] at h₂
  rw [hp'] at h₀
  have h₃ : ∀ᵐ w ∂(μ.map π),
      (condDistrib (r ∘ d) π μ (e.symm w)) = ((condDistrib d π μ (e.symm w)).map r) := by
    have H := ae_of_ae_map e.symm.measurable.aemeasurable
      (μ:=μ.map π) (f:=e.symm) (p:=fun w =>
        (condDistrib (r ∘ d) π μ w) = ((condDistrib d π μ w).map r))
    have he : (μ.map π).map e.symm = μ.map π := by
      conv_lhs => rw [← hp]
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    apply H
    rw [he]
    exact h₁.mono (fun w hw => hw.trans (Kernel.map_apply _ hr w))
  have hall := h₀.trans (h₂.trans (show ∀ᵐ w ∂(μ.map π),
    ((condDistrib (r ∘ d) π μ).comap e.symm e.symm.measurable) w =
      (condDistrib d π μ (e.symm w)).map r from h₃))
  rw [← hp'] at hall
  have hl := ae_of_ae_map (e.measurable.comp hπ).aemeasurable hall
  filter_upwards [hl] with x hx
  simpa only [e.symm_apply_apply,Function.comp_apply] using hx
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
structure FactorTag (X : Type*) [m₀ : MeasurableSpace X] where
  σ : MeasurableSpace X
  le : σ ≤ m₀
section FactorKernel
variable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : FactorTag X)
noncomputable def factorKernel : Kernel X X :=
  @Kernel.comap X X F.σ m₀ X m₀ (condExpKernel μ F.σ) id (measurable_id'' F.le)
instance : IsMarkovKernel (factorKernel μ F) := by
  unfold factorKernel
  infer_instance
theorem factorKernel_apply (x : X) :
    factorKernel μ F x = condExpKernel μ F.σ x := rfl
theorem factorKernel_covariant (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hTm : @Measurable X X F.σ F.σ T) (hTim : @Measurable X X F.σ F.σ T.symm) :
    ∀ᵐ x ∂μ, factorKernel μ F (T x) = (factorKernel μ F x).map T := by
  letI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let W : @MeasurableEquiv X X (F.σ ⊓ m₀) (F.σ ⊓ m₀) :=
    @MeasurableEquiv.mk X X (F.σ ⊓ m₀) (F.σ ⊓ m₀)
      (@MeasurableEquiv.toEquiv X X m₀ m₀ T)
      (fun u hu => ⟨hTm hu.1,T.measurable hu.2⟩)
      (fun u hu => ⟨hTim hu.1,T.symm.measurable hu.2⟩)
  have hpi : @Measurable X X m₀ (F.σ ⊓ m₀) id := measurable_id'' inf_le_right
  have H := @condDistrib_equivariance X X X m₀ (F.σ ⊓ m₀) m₀ _ _ μ _ id id
    hpi (@measurable_id X m₀) (T : X → X) hT W T T.measurable rfl rfl
  filter_upwards [H] with x hx
  have he : @MeasurableEquiv.toEquiv X X (F.σ ⊓ m₀) (F.σ ⊓ m₀) W = T.toEquiv := rfl
  have hw (z : X) : (@MeasurableEquiv.toEquiv X X (F.σ ⊓ m₀) (F.σ ⊓ m₀) W) z = T.toEquiv z := congrArg (fun e : X ≃ X => e z) he
  change (@condDistrib X X X m₀ _ _ m₀ (F.σ ⊓ m₀) id id μ _) ((@MeasurableEquiv.toEquiv X X (F.σ ⊓ m₀) (F.σ ⊓ m₀) W) x) = _ at hx
  rw [hw] at hx
  simpa only [MeasurableEquiv.coe_toEquiv,factorKernel_apply,condExpKernel_apply_eq_condDistrib,id_eq] using hx
theorem factorKernel_marginal : factorKernel μ F ∘ₘ μ = μ := by
  have H := condExpKernel_comp_trim (μ:=μ) F.le
  refine Eq.trans ?_ H
  ext U hU
  rw [Measure.bind_apply hU (factorKernel μ F).aemeasurable,
    Measure.bind_apply hU (condExpKernel (mΩ:=m₀) μ F.σ).aemeasurable]
  simp only [factorKernel_apply]
  exact (lintegral_trim F.le (measurable_condExpKernel (μ:=μ) (m:=F.σ) hU)).symm
end FactorKernel
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
section FactorSquare
variable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : FactorTag X)
theorem factorSquare_mixture :
    μ ⊗ₘ factorKernel μ F =
      (condExpKernel μ F.σ ×ₖ condExpKernel μ F.σ) ∘ₘ μ.trim F.le := by
  let κ := condExpKernel μ F.σ
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,
    Measure.bind_apply (hs.prod ht) (κ ×ₖ κ).aemeasurable]
  simp only [Kernel.prod_apply,Measure.prod_prod]
  let g (p : X × X) : ℝ≥0∞ := s.indicator (fun _ => κ p.1 t) p.2
  have hg : @Measurable (X × X) ℝ≥0∞ (F.σ.prod m₀) _ g := by
    let h (p : X × X) := κ p.1 t
    have hh : @Measurable (X × X) ℝ≥0∞ (F.σ.prod m₀) _ h :=
      (Kernel.measurable_coe κ ht).comp (@measurable_fst X X F.σ m₀)
    have H := hh.indicator (hs.preimage (@measurable_snd X X F.σ m₀))
    exact H
  have hdiag : @Measurable X (X × X) m₀ (F.σ.prod m₀) Function.diag :=
    (measurable_id'' F.le).prodMk measurable_id
  have H := @Measure.lintegral_compProd X X F.σ m₀ (μ.trim F.le) κ _ _ g hg
  rw [compProd_trim_condExpKernel F.le] at H
  rw [@lintegral_map X (X × X) m₀ (F.σ.prod m₀) μ g Function.diag hg hdiag] at H
  change (∫⁻ x, s.indicator (fun _ => κ x t) x ∂μ) = _ at H
  simp_rw [g,lintegral_indicator_const hs] at H
  rw [← lintegral_indicator hs]
  simp only [factorKernel_apply]
  have hEq : (fun x => s.indicator (fun _ => κ x t) x) = s.indicator (fun x => κ x t) := by
    funext x
    by_cases h : x ∈ s <;> simp [h]
  rw [hEq] at H
  simpa only [mul_comm] using H
end FactorSquare
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
theorem stationary_pair_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : Kernel X X) [IsMarkovKernel κ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (hκ : ∀ᵐ x ∂μ, κ (T x) = (κ x).map T) :
    MeasurePreserving (Prod.map T T) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  let hprod := hT.measurable.prodMap hT.measurable
  refine ⟨hprod,?_⟩
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hprod (hs.prod ht)]
  change (μ ⊗ₘ κ) ((T ⁻¹' s) ×ˢ (T ⁻¹' t)) = _
  rw [Measure.compProd_apply_prod (hs.preimage hT.measurable) (ht.preimage hT.measurable),
    Measure.compProd_apply_prod hs ht]
  have hw : (fun x => κ x (T ⁻¹' t)) =ᵐ[μ] (fun x => κ (T x) t) := by
    filter_upwards [hκ] with x hx
    rw [hx,Measure.map_apply hT.measurable ht]
  rw [lintegral_congr_ae (ae_mono Measure.restrict_le_self hw)]
  rw [← setLIntegral_map hs (Kernel.measurable_coe κ ht) hT.measurable,hT.map_eq]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
section FactorAgree
variable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : FactorTag X)
theorem factorSqure_flip :
    MeasurePreserving Prod.swap (μ ⊗ₘ factorKernel μ F) (μ ⊗ₘ factorKernel μ F) := by
  refine ⟨measurable_swap,?_⟩
  rw [factorSquare_mixture]
  let κ := condExpKernel μ F.σ
  ext s hs
  rw [Measure.map_apply measurable_swap hs,
    Measure.bind_apply (measurable_swap hs) (κ ×ₖ κ).aemeasurable,
    Measure.bind_apply hs (κ ×ₖ κ).aemeasurable]
  congr 1
  funext x
  simp only [Kernel.prod_apply]
  rw [← Measure.map_apply measurable_swap hs,Measure.prod_swap]
theorem factorKernel_agrees {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {f : X → E} (hf : @Measurable X E F.σ _ f) :
    ∀ᵐ p ∂(μ ⊗ₘ factorKernel μ F), f p.1 = f p.2 := by
  let S : Set (X × X) := {p | f p.1 ≠ f p.2}
  let κ := condExpKernel μ F.σ
  have Hm : @MeasurableSet (X × X) (F.σ.prod m₀) S :=
    (measurableSet_eq_fun
      (hf.comp (@measurable_fst X X F.σ m₀))
      ((hf.mono F.le le_rfl).comp (@measurable_snd X X F.σ m₀))).compl
  have Hm' : MeasurableSet S := by
    exact (measurableSet_eq_fun
      ((hf.mono F.le le_rfl).comp measurable_fst)
      ((hf.mono F.le le_rfl).comp measurable_snd)).compl
  rw [ae_iff]
  change (μ ⊗ₘ factorKernel μ F) S = 0
  rw [Measure.compProd_apply Hm']
  have hm : @Measurable X ℝ≥0∞ F.σ _ (fun x => κ x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left Hm
  change (∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ) = 0
  rw [← @lintegral_trim X F.σ m₀ μ F.le _ hm,
    ← @Measure.compProd_apply X X F.σ m₀ (μ.trim F.le) κ _ _ S Hm,
    compProd_trim_condExpKernel F.le, @Measure.map_apply X (X×X) m₀ (F.σ.prod m₀)
      μ Function.diag ((measurable_id'' F.le).prodMk measurable_id) S Hm]
  have hw : Function.diag ⁻¹' S = ∅ := by ext x; simp [S,Function.diag]
  rw [hw,measure_empty]
end FactorAgree
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped MeasureTheory
theorem factorKernel_towerIntegral {X E : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : FactorTag X) (hAB : A.σ ≤ B.σ)
    {f : X → E} (hf : Integrable f μ) :
    ∀ᵐ w ∂μ, (∫ y, (∫ z, f z ∂factorKernel μ B y) ∂factorKernel μ A w) =
      ∫ z, f z ∂factorKernel μ A w := by
  let FA := factorKernel μ A
  let FB := factorKernel μ B
  let g y := ∫ z, f z ∂FB y
  have hc : μ[f | B.σ] =ᵐ[μ] g := condExp_ae_eq_integral_condExpKernel B.le hf
  have hie : Integrable g μ := integrable_condExp.congr hc
  have hca := condExp_ae_eq_integral_condExpKernel A.le hie
  have hcf := condExp_ae_eq_integral_condExpKernel A.le hf
  have hT := condExp_condExp_of_le (μ:=μ) (f:=f) hAB B.le
  have H := hca.symm.trans ((condExp_congr_ae (m:=A.σ) hc.symm).trans (hT.trans hcf))
  exact H
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ComplexConjugate
theorem factorSquare_integral_normSq {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, ‖f x‖ ≤ C) :
    (∫ p : X×X, f p.1 * conj (f p.2) ∂(μ ⊗ₘ factorKernel μ B)) =
      ∫ x, (Complex.normSq (∫ y, f y ∂factorKernel μ B x) : ℂ) ∂μ := by
  let κ := condExpKernel μ B.σ
  let ν := μ.trim B.le
  let h (p : X×X) := f p.1 * conj (f p.2)
  have HI : Integrable h (μ ⊗ₘ factorKernel μ B) := by
    refine (integrable_const (C*C)).mono'
      ((hf.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall (fun p => ?_))
    change ‖f p.1 * conj (f p.2)‖ ≤ C*C
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hfb p.1) (hfb p.2) (norm_nonneg _) hC
  change (∫ p, h p ∂(μ ⊗ₘ factorKernel μ B)) = _
  rw [factorSquare_mixture, Measure.comp_eq_comp_const_apply] at HI ⊢
  rw [Kernel.integral_comp HI]
  simp only [Kernel.const_apply,Kernel.prod_apply,h,factorKernel_apply]
  have H (x : X) : (∫ p, f p.1 * conj (f p.2) ∂((κ x).prod (κ x))) =
      (Complex.normSq (∫ y, f y ∂κ x) : ℂ) := by
    calc
      _ = (∫ y, f y ∂κ x) * (∫ y, (fun z => conj (f z)) y ∂κ x) :=
        integral_prod_mul f (fun y => conj (f y))
      _ = _ := by rw [integral_conj, Complex.mul_conj]
  change (∫ x, ∫ p : X×X, f p.1 * conj (f p.2) ∂((κ x).prod (κ x)) ∂ν) = _
  simp_rw [H]
  have Hmeas : @StronglyMeasurable X ℂ _ B.σ
      (fun x => (Complex.normSq (∫ y, f y ∂κ x) : ℂ)) :=
    (Complex.continuous_ofReal.comp Complex.continuous_normSq).comp_stronglyMeasurable
      (hf.stronglyMeasurable.integral_kernel (κ:=κ))
  exact (integral_trim B.le Hmeas).symm
end D706
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace D706
theorem bounded_measurable_integrable {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : X → E} (hf : Measurable f) {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    Integrable f μ :=
  (integrable_const b).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
theorem conditional_norm_sq_le {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f μ) (h2 : Integrable (fun x => ‖f x‖^2) μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans ?_
  exact (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
    isClosed_Ici (Eventually.of_forall (fun _ => norm_nonneg _)) hf.norm h2
section RelativeAction
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
noncomputable def actRelativeKernel (K : X × Y → ℂ) (f : Y → ℂ) (x : X) : ℂ :=
  ∫ y, K (x,y) * f y ∂κ x
theorem actRelativeKernel_measurable {K : X × Y → ℂ} {f : Y → ℂ}
    (hK : Measurable K) (hf : Measurable f) :
    Measurable (actRelativeKernel κ K f) :=
  ((hK.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=κ)).measurable
theorem actRelativeKernel_bound {K : X × Y → ℂ} {f : Y → ℂ}
    (hK : Measurable K) (hf : Measurable f) {a b : ℝ} (ha : 0 ≤ a)
    (hKa : ∀ p, ‖K p‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b) (x : X) :
    ‖actRelativeKernel κ K f x‖ ≤ a*b := by
  have hm : Measurable (fun y => K (x,y)*f y) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul hf
  have hb (y : Y) : ‖K (x,y)*f y‖ ≤ a*b := by
    rw [norm_mul]
    exact mul_le_mul (hKa _) (hfb _) (norm_nonneg _) ha
  have hI := bounded_measurable_integrable (κ x) hm hb
  calc
    _ ≤ ∫ y, ‖K (x,y)*f y‖ ∂κ x := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, a*b ∂κ x := integral_mono hI.norm (integrable_const _) hb
    _ = _ := by simp
theorem actRelativeKernel_L2_le (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X × Y → ℂ} {f : Y → ℂ} (hK : Measurable K) (hf : Measurable f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hKa : ∀ p, ‖K p‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b) :
    ∫ x, ‖actRelativeKernel κ K f x‖^2 ∂μ ≤
      b^2 * ∫ p, ‖K p‖^2 ∂(μ ⊗ₘ κ) := by
  have hb0 (x : X) (y : Y) : ‖K (x,y)*f y‖ ≤ a*b := by
    rw [norm_mul]
    exact mul_le_mul (hKa _) (hfb _) (norm_nonneg _) ha
  have hm (x : X) : Measurable (fun y => K (x,y)*f y) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul hf
  have hK2 : Integrable (fun p => ‖K p‖^2) (μ ⊗ₘ κ) :=
    bounded_measurable_integrable _ (hK.norm.pow_const 2) (fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKa p) 2)
  have he (x : X) := bounded_measurable_integrable (κ x) (hm x) (hb0 x)
  have hI (x : X) : Integrable (fun y => ‖K (x,y)*f y‖^2) (κ x) :=
    bounded_measurable_integrable _ ((hm x).norm.pow_const 2) (fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb0 x y) _)
  have hP (x : X) : Integrable (fun y => b^2 * ‖K (x,y)‖^2) (κ x) :=
    (bounded_measurable_integrable (κ x)
      ((hK.comp ((measurable_const (a:=x)).prodMk measurable_id)).norm.pow_const 2)
      (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKa _) _)).const_mul _
  have hF : Integrable (fun x => ‖actRelativeKernel κ K f x‖^2) μ :=
    bounded_measurable_integrable _ ((actRelativeKernel_measurable κ hK hf).norm.pow_const 2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (actRelativeKernel_bound κ hK hf ha hKa hfb x) _)
  have hG := ((Measure.integrable_compProd_iff hK2.aestronglyMeasurable).mp hK2).2
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at hG
  rw [Measure.integral_compProd hK2,← integral_const_mul]
  apply integral_mono hF (hG.const_mul _)
  intro x
  change ‖actRelativeKernel κ K f x‖^2 ≤ b^2 * ∫ y, ‖K (x,y)‖^2 ∂κ x
  rw [← integral_const_mul]
  refine (conditional_norm_sq_le _ (he x) (hI x)).trans (integral_mono (hI x) (hP x) (fun y => ?_))
  rw [norm_mul,mul_pow,mul_comm (b^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfb _) _) (sq_nonneg _)
end RelativeAction
end D706
namespace D706
open MeasureTheory ProbabilityTheory Set Filter Function
section KernelShift
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
theorem actRelativeKernel_shift (T : X → X) (S : Y → Y) (hS : Measurable S)
    {K : X × Y → ℂ} (hK : Measurable K)
    {f : Y → ℂ} (hf : Measurable f)
    (hκ : ∀ᵐ x ∂μ, κ (T x) = (κ x).map S)
    (hKinv : ∀ᵐ p ∂(μ ⊗ₘ κ), K (T p.1,S p.2) = K p) :
    ∀ᵐ x ∂μ, actRelativeKernel κ K f (T x) = actRelativeKernel κ K (f ∘ S) x := by
  filter_upwards [hκ, Measure.ae_ae_of_ae_compProd hKinv] with x hx hx'
  rw [actRelativeKernel,actRelativeKernel,hx,integral_map hS.aemeasurable]
  · apply integral_congr_ae
    filter_upwards [hx'] with y hy
    simp [hy, Function.comp_apply]
  · exact ((hK.comp (measurable_const.prodMk measurable_id)).mul hf).aestronglyMeasurable
theorem actRelativeKernel_sub {K L : X × Y → ℂ} {f : Y → ℂ}
    (hK : Measurable K) (hL : Measurable L) (hf : Measurable f)
    {a b d : ℝ} (hb : 0 ≤ d) (hKa : ∀ p, ‖K p‖ ≤ a) (hLa : ∀ p, ‖L p‖ ≤ b)
    (hfb : ∀ y, ‖f y‖ ≤ d) (x : X) :
    actRelativeKernel κ K f x - actRelativeKernel κ L f x =
      actRelativeKernel κ (K-L) f x := by
  have hm : Measurable (fun y : Y => (x,y)) := measurable_const.prodMk measurable_id
  have hA : Integrable (fun y => K (x,y)*f y) (κ x) :=
    bounded_measurable_integrable _ ((hK.comp hm).mul hf) (fun y =>
      by rw [norm_mul,mul_comm (‖K (x,y)‖)]; exact mul_le_mul (hfb y) (hKa (x,y)) (norm_nonneg _) hb)
  have hB : Integrable (fun y => L (x,y)*f y) (κ x) :=
    bounded_measurable_integrable _ ((hL.comp hm).mul hf) (fun y =>
      by rw [norm_mul,mul_comm (‖L (x,y)‖)]; exact mul_le_mul (hfb y) (hLa (x,y)) (norm_nonneg _) hb)
  simp only [actRelativeKernel, Pi.sub_apply,sub_mul,integral_sub hA hB]
theorem actRelativeKernel_tensor {g : X → ℂ} {v f : Y → ℂ} (x : X) :
    actRelativeKernel κ (fun p => g p.1 * v p.2) f x =
      g x * ∫ y, v y * f y ∂κ x := by
  simp only [actRelativeKernel,mul_assoc,integral_const_mul]
end KernelShift
end D706
namespace D706
open MeasureTheory ProbabilityTheory Set Filter Function
theorem relativeKernel_exists_nonzero_output {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X × Y → ℂ} (hK : Measurable K) {C : ℝ} (hC : ∀ p, ‖K p‖ ≤ C)
    (hne : ¬ (K =ᵐ[μ ⊗ₘ κ] 0)) :
    ∃ t : Set Y, MeasurableSet t ∧
      ¬ (actRelativeKernel κ K (t.indicator (fun _ => 1)) =ᵐ[μ] 0) := by
  by_contra! h
  have hi : Integrable K (μ ⊗ₘ κ) := bounded_measurable_integrable _ hK hC
  have hr {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ p in s ×ˢ t, K p ∂(μ ⊗ₘ κ) = 0 := by
    rw [Measure.setIntegral_compProd hs ht hi.integrableOn]
    have he (x : X) :
        (∫ y in t, K (x,y) ∂κ x) = actRelativeKernel κ K (t.indicator (fun _ => 1)) x := by
      rw [← integral_indicator ht]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by by_cases hy : y ∈ t <;> simp [hy])
    simp_rw [he]
    calc
      _ = ∫ _x in s, (0:ℂ) ∂μ := setIntegral_congr_ae hs ((h t ht).mono (fun x hx _ => hx))
      _ = _ := by simp
  have huniv : ∫ p, K p ∂(μ ⊗ₘ κ) = 0 := by
    simpa using hr (s:=Set.univ) (t:=Set.univ) .univ .univ
  have H (s : Set (X × Y)) (hs : MeasurableSet s) : ∫ p in s, K p ∂(μ ⊗ₘ κ) = 0 := by
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic _ hset =>
      obtain ⟨s,hs,t,ht,rfl⟩ := hset
      exact hr hs ht
    | compl _ hs ih => rw [setIntegral_compl hs hi, huniv,ih,sub_zero]
    | iUnion f hd hm ih => rw [integral_iUnion hm hd hi.integrableOn]; simp [ih]
  exact hne (hi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => H s hs))
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
theorem relativeCentered_output_orthogonal {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {K : X × X → ℂ} (hK : Measurable K) {C : ℝ} (hC : 0 ≤ C) (hKb : ∀ p, ‖K p‖ ≤ C)
    (hcenter : ∀ᵐ y ∂μ, ∫ z, K (z,y) ∂factorKernel μ B y = 0)
    {f A : X → ℂ} (hf : Measurable f) (hA : @Measurable X ℂ B.σ _ A)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hfb : ∀ x, ‖f x‖ ≤ D) (hAb : ∀ x, ‖A x‖ ≤ E) :
    ∫ x, A x * (∫ y, K (x,y) * f y ∂factorKernel μ B x) ∂μ = 0 := by
  let κ := factorKernel μ B
  let R := μ ⊗ₘ κ
  let u (p : X×X) := A p.1 * (K p * f p.2)
  let v (p : X×X) := A p.2 * (K p * f p.2)
  let w (p : X×X) := (A p.1*f p.1)*K (p.2,p.1)
  have hAm := hA.mono B.le le_rfl
  have hu : Integrable u R := bounded_measurable_integrable R
    ((hAm.comp measurable_fst).mul (hK.mul (hf.comp measurable_snd))) (fun p => by
      change ‖A p.1*(K p*f p.2)‖ ≤ E*(C*D)
      rw [norm_mul,norm_mul]
      exact mul_le_mul (hAb p.1) (mul_le_mul (hKb p) (hfb p.2) (norm_nonneg _) hC) (by positivity) hE)
  have hw : Integrable w R := bounded_measurable_integrable R
    (((hAm.comp measurable_fst).mul (hf.comp measurable_fst)).mul (hK.comp measurable_swap)) (fun p => by
      change ‖(A p.1*f p.1)*K (p.2,p.1)‖ ≤ (E*D)*C
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hAb p.1) (hfb p.1) (norm_nonneg _) hE) (hKb p.swap)
        (norm_nonneg _) (by positivity))
  have hswap := factorSqure_flip μ B
  have hv : (∫ p, v p ∂ R) = ∫ p, w p ∂ R := by
    have hmap : R.map Prod.swap = R := hswap.map_eq
    have hw' : AEStronglyMeasurable w (R.map Prod.swap) := hmap.symm ▸ hw.aestronglyMeasurable
    have H' := integral_map (μ:=R) measurable_swap.aemeasurable hw'
    rw [hmap] at H'
    refine (integral_congr_ae ?_).trans H'.symm
    exact Eventually.of_forall (fun p => by dsimp [w,v,Function.comp_def]; ring)
  have huv : (∫ p, u p ∂ R) = ∫ p, v p ∂ R := by
    apply integral_congr_ae
    filter_upwards [factorKernel_agrees μ B hA] with p hp
    simp [u,v,hp]
  have hzero : (∫ p, w p ∂ R) = 0 := by
    rw [Measure.integral_compProd hw]
    simp_rw [w,integral_const_mul]
    have H : (fun x => (A x*f x)*(∫ y, K (y,x) ∂κ x)) =ᵐ[μ] 0 :=
      hcenter.mono (fun x hx => by change ∫ y, K (y,x) ∂κ x = 0 at hx; simp [hx])
    rw [integral_congr_ae H]
    change (∫ _ : X, (0:ℂ) ∂μ) = 0
    exact integral_zero _ _
  have H := Measure.integral_compProd hu
  simp_rw [u,integral_const_mul] at H
  exact H.symm.trans (huv.trans (hv.trans hzero))
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal
theorem factorKernel_map_joint {X E : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [mE : MeasurableSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {d : X → E} (hd : Measurable d) :
    @Measure.map X (X×E) m₀ (B.σ.prod mE) (fun x => (x,d x)) μ =
      (μ.trim B.le) ⊗ₘ (Kernel.map (condExpKernel μ B.σ) d) := by
  let k := condExpKernel μ B.σ
  have H := @Measure.compProd_map X X E B.σ m₀ mE (μ.trim B.le) k _ _ d hd
  rw [compProd_trim_condExpKernel B.le] at H
  rw [H]
  have hdiag : @Measurable X (X×X) m₀ (B.σ.prod m₀) Function.diag :=
    (measurable_id'' B.le).prodMk measurable_id
  have huv : @Measurable (X×X) (X×E) (B.σ.prod m₀) (B.σ.prod mE) (Prod.map id d) := by
    exact @Measurable.prodMap X X X E B.σ B.σ m₀ mE id d (@measurable_id X B.σ) hd
  rw [Measure.map_map huv hdiag]
  rfl
theorem factorKernel_map_equivariance {X E : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace E] [MeasurableEq E] (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {T : X → X} {S : E → E} {d : X → E} (hd : Measurable d) (hT : Measurable T) (hS : Measurable S)
    (hκ : ∀ᵐ x ∂μ, factorKernel μ B (T x) = (factorKernel μ B x).map T)
    (hde : ∀ᵐ x ∂μ, d (T x) = S (d x)) :
    ∀ᵐ x ∂μ, (factorKernel μ B (T x)).map d = ((factorKernel μ B x).map d).map S := by
  have H : ∀ᵐ x ∂μ, ∀ᵐ y ∂factorKernel μ B x, d (T y) = S (d y) := by
    apply Measure.ae_ae_of_ae_compProd (p:=fun p => d (T p.2)=S (d p.2))
    have hh := (Measure.snd_compProd μ (factorKernel μ B)).trans (factorKernel_marginal μ B)
    rw [← hh,Measure.snd] at hde
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hd.comp hT) (hS.comp hd))).mp hde
  filter_upwards [hκ,H] with x hx hx'
  rw [hx,Measure.map_map hd hT,Measure.map_map hS hd]
  exact Measure.map_congr hx'
end D706
namespace D706
theorem character_linear_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : AddChar E Circle) (hχ : Continuous (χ : E → Circle)) :
    ∃ L : E →L[ℝ] ℝ, ∀ t : E, χ t = Circle.exp (L t) := by
  let f : C(E,Circle) := ⟨χ,hχ⟩
  have hf0 : Circle.exp (0:ℝ) = f 0 := by simp [f]
  obtain ⟨F,⟨h0,hF⟩,huniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf0
  have hh (t : E) : Circle.exp (F t) = χ t :=
    congrFun hF t
  have hadd (s t : E) : F (s+t) = F s+F t := by
    let G : C(E,ℝ) :=
      ⟨fun x => F (s+x)-F s, (F.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
    have hg0 : G 0 = 0 := by simp [G]
    have hG : Circle.exp ∘ ⇑G = f := by
      funext x
      change Circle.exp (F (s+x)-F s) = χ x
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hh,hh, AddChar.map_add_eq_mul]
      calc
        _ = (χ s * (χ s)⁻¹) * χ x := by ac_rfl
        _ = _ := by simp
    have hGF : G = F := huniq G ⟨hg0,hG⟩
    have he := congrArg (fun w : C(E,ℝ) => w t) hGF
    change F (s+t)-F s = F t at he
    linarith
  let A : E →+ ℝ := { toFun := F, map_zero' := h0, map_add' := hadd }
  let L := A.toRealLinearMap (show Continuous A from F.continuous)
  exact ⟨L,fun t => (hh t).symm⟩
theorem complex_character_formula (χ : AddChar ℂ Circle) (hχ : Continuous (χ : ℂ → Circle)) :
    ∃ a b : ℝ, ∀ z : ℂ, χ z = Circle.exp (a*z.re+b*z.im) := by
  obtain ⟨L,hL⟩ := character_linear_phase χ hχ
  refine ⟨L 1,L Complex.I,fun z => ?_⟩
  rw [hL]
  have hz : z = z.re • (1:ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  congr 1
  nth_rw 1 [hz]
  simp only [map_add,map_smul,smul_eq_mul]
  ring
end D706
open Finset
namespace D706
section Averaging
variable {G : Type*} [AddCommGroup G]
noncomputable def av (N : ℕ) (g : G) (f : G → ℂ) (x : G) : ℂ :=
  (∑ j ∈ range N, f (x + j • g)) / N
theorem av_bound {N : ℕ} (hN : 0 < N) (g : G) {f : G → ℂ} {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (x : G) : ‖av N g f x‖ ≤ M := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [av, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc
    ‖∑ j ∈ range N, f (x+j • g)‖ ≤ ∑ j ∈ range N, ‖f (x+j • g)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ range N, M := sum_le_sum (fun j _ => hM _)
    _ = _ := by simp [mul_comm]
theorem av_sub (N : ℕ) (g : G) (f f' : G → ℂ) (x : G) :
    av N g (fun y => f y - f' y) x = av N g f x - av N g f' x := by
  simp only [av, sum_sub_distrib, sub_div]
theorem av_shift (N : ℕ) (g h : G) (f : G → ℂ) (x : G) :
    av N g (fun y => f (y+h)) x = av N g f (x+h) := by
  simp only [av]
  congr 1
  apply sum_congr rfl
  intro j hj
  congr 1
  abel
theorem av_diff_same {N : ℕ} (hN : 0 < N) (g : G) {f : G → ℂ} {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (x : G) :
    ‖av N g f (x+g) - av N g f x‖ ≤ 2*M/N := by
  unfold av
  rw [← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (∑ j ∈ range N, f (x+g+j • g)) - (∑ j ∈ range N, f (x+j • g)) =
      f (x+N • g) - f x := by
    have hh j : x+g+j • g = x+(j+1) • g := by rw [succ_nsmul]; abel
    simp_rw [hh]
    have ha := sum_range_succ' (fun j : ℕ => f (x+j • g)) N
    have hb := sum_range_succ (fun j : ℕ => f (x+j • g)) N
    simp only [zero_nsmul, add_zero] at ha
    rw [hb] at ha
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm,add_left_comm,add_assoc] using ha.symm
  rw [he]
  have H := norm_sub_le (f (x+N • g)) (f x)
  linarith [hM (x+N • g),hM x]
noncomputable def running (N : ℕ) (g : ℕ → G) : ℕ → (G → ℂ) → G → ℂ
  | 0, f => f
  | n+1, f => av N (g n) (running N g n f)
theorem running_bound {N : ℕ} (hN : 0 < N) (g : ℕ → G) (n : ℕ)
    {f : G → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : G) :
    ‖running N g n f x‖ ≤ M := by
  induction n generalizing x with
  | zero => exact hM x
  | succ n ih => exact av_bound hN _ ih _
theorem running_shift_bound {N : ℕ} (hN : 0 < N) (g : ℕ → G) (n i : ℕ)
    (hi : i < n) {f : G → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : G) :
    ‖running N g n f (x+g i) - running N g n f x‖ ≤ 2*M/N := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    change ‖av N (g n) (running N g n f) (x+g i) -
      av N (g n) (running N g n f) x‖ ≤ 2*M/N
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|hh
    · rw [← av_shift, ← av_sub]
      exact av_bound hN _ (ih hh) _
    · subst i
      exact av_diff_same hN _ (running_bound hN g n hM) _
end Averaging
end D706
namespace D706
section Wrapped
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
def wrapped (x : F) : F := x - (⌊x + 1/2⌋ : F)
theorem wrapped_identity {x : F} (h₁ : -(1/2 : F) ≤ x) (h₂ : x < 1/2) :
    wrapped x = x := by
  have h : ⌊x+1/2⌋=0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  unfold wrapped
  rw [h]
  simp only [Int.cast_zero, sub_zero]
theorem wrapped_add_int (x : F) (z : ℤ) : wrapped (x+z) = wrapped x := by
  unfold wrapped
  rw [show x+(z:F)+1/2 = x+1/2+z by ring, Int.floor_add_intCast, Int.cast_add]
  ring
theorem wrapped_add (x y : F) : wrapped (x+y) = wrapped (wrapped x+y) := by
  rw [show wrapped x+y = (x+y)+ ((-⌊x+1/2⌋ : ℤ) : F) by unfold wrapped; push_cast; ring,
    wrapped_add_int]
theorem wrapped_no_seam (x s : F) (hs : |s| < 1/4) {R : F} (hR : R ≤ 1/4)
    (h : |wrapped x| < R ∨ |wrapped (x+s)| < R) :
    wrapped (x+s) = wrapped x+s := by
  rcases h with hx|hx
  · have hh := abs_lt.mp hx
    have hh' := abs_lt.mp hs
    rw [wrapped_add]
    exact wrapped_identity (by linarith) (by linarith)
  · have hh := abs_lt.mp hx
    have hh' := abs_lt.mp hs
    have hb : wrapped x = wrapped (x+s)-s := by
      have he : x = (x+s)+(-s) := by ring
      calc
        wrapped x = wrapped ((x+s)+(-s)) := congrArg wrapped he
        _ = wrapped (wrapped (x+s)+(-s)) := wrapped_add (x+s) (-s)
        _ = wrapped (x+s)-s := by
          rw [wrapped_identity (by linarith) (by linarith), sub_eq_add_neg]
    rw [hb]
    ring
noncomputable def tent (R : ℝ) (x : ℝ) : ℝ := max (R-|x|) 0
theorem tent_lipschitz (R x y : ℝ) : |tent R x-tent R y| ≤ |x-y| := by
  unfold tent
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show R-|x|-(R-|y|)=|y|-|x| by ring]
  exact (abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)
noncomputable def profile (e : F →+* ℝ) (R : F) (χ : AddChar F Circle) (x : F) : ℂ :=
  (tent (e R) (e (wrapped x)) : ℂ) * (χ (wrapped x) : ℂ)
omit [IsStrictOrderedRing F] in
theorem profile_bound (e : F →+* ℝ) (hm : StrictMono e) {R : F} (hR : 0 ≤ R)
    (χ : AddChar F Circle) (x : F) : ‖profile e R χ x‖ ≤ e R := by
  unfold profile
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (abs_nonneg _)) (by simpa using hm.monotone hR)
theorem profile_small_shift (e : F →+* ℝ) (hm : StrictMono e)
    {R : F} (hR : R ≤ 1/4) (χ : AddChar F Circle) (x s : F) (hs : |s| < 1/4) :
    ‖profile e R χ (x+s) - (χ s : ℂ) * profile e R χ x‖ ≤ |e s| := by
  by_cases hh : |wrapped x| < R ∨ |wrapped (x+s)| < R
  · have he := wrapped_no_seam x s hs hR hh
    unfold profile
    rw [he, AddChar.map_add_eq_mul, Circle.coe_mul]
    have hE : (↑(tent (e R) (e (wrapped x + s))) : ℂ) *
        ((χ (wrapped x) : ℂ) * (χ s : ℂ)) -
        (χ s : ℂ) * ((↑(tent (e R) (e (wrapped x))) : ℂ) * (χ (wrapped x) : ℂ)) =
        (↑(tent (e R) (e (wrapped x+s)) - tent (e R) (e (wrapped x))) : ℂ) *
          ((χ (wrapped x) : ℂ) * (χ s : ℂ)) := by push_cast; ring
    rw [hE, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have h := tent_lipschitz (e R) (e (wrapped x+s)) (e (wrapped x))
    simpa [map_add] using h
  · push Not at hh
    have emap (a : F) : e |a| = |e a| := by
      by_cases h : 0 ≤ a
      · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using hm.monotone h)]
      · have hn : a ≤ 0 := by linarith
        rw [abs_of_nonpos hn, abs_of_nonpos (by simpa using hm.monotone hn), map_neg]
    have hz₁ : tent (e R) (e (wrapped x)) = 0 := by
      unfold tent
      apply max_eq_right
      have h := hm.monotone hh.1
      rwa [emap, ← sub_nonpos] at h
    have hz₂ : tent (e R) (e (wrapped (x+s))) = 0 := by
      unfold tent
      apply max_eq_right
      have h := hm.monotone hh.2
      rwa [emap, ← sub_nonpos] at h
    simp [profile,hz₁,hz₂]
theorem mesh_hit (N : ℕ) (hN : 0 < N) {R : F} (hR : R ≤ 1/4)
    (hmesh : (1:F) / (N:F) ≤ R/2) (x : F) :
    ∃ j : ℕ, j < N ∧ |wrapped (x+(j:F)/(N:F))| ≤ R/2 := by
  let m : ℤ := ⌊-(N:F)*x⌋
  let j := (m % (N:ℤ)).toNat
  have hn : (0:F) < N := by exact_mod_cast hN
  have hni : (0:ℤ) < N := by exact_mod_cast hN
  have hj : (j:ℤ) = m % (N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hjlt : j < N := by
    exact_mod_cast (show (j:ℤ) < N by rw [hj]; exact Int.emod_lt_of_pos _ hni)
  have heq : (j:ℤ) = m - (N:ℤ)*(m/(N:ℤ)) := by
    rw [hj, Int.emod_def]
  have hshift : x + (j:F)/(N:F) = (x+(m:F)/(N:F))+ ((-(m/(N:ℤ)):ℤ):F) := by
    have hc : (j:F) = (m:F) - (N:F)*((m/(N:ℤ):ℤ):F) := by exact_mod_cast heq
    rw [hc,Int.cast_neg]
    field_simp
    ring
  have hlow : -(1:F)/(N:F) ≤ x+(m:F)/(N:F) := by
    have H := Int.lt_floor_add_one (-(N:F)*x)
    have hh : -(N:F)*x - 1 < (m:F) := by
      have hh' : -(N:F)*x < (m:F)+1 := H
      linarith
    have hh' := (div_lt_div_iff_of_pos_right hn).2 hh
    rw [sub_div,neg_mul, neg_div, mul_div_cancel_left₀ _ (ne_of_gt hn)] at hh'
    rw [neg_div]
    linarith
  have hhigh : x+(m:F)/(N:F) ≤ 0 := by
    have H : (m:F) ≤ -(N:F)*x := Int.floor_le _
    have hh := (div_le_div_iff_of_pos_right hn).2 H
    rw [neg_mul,neg_div,mul_div_cancel_left₀ _ (ne_of_gt hn)] at hh
    linarith
  have hlow' : -(1/(N:F)) ≤ x+(m:F)/(N:F) := by simpa [neg_div] using hlow
  refine ⟨j,hjlt,?_⟩
  rw [hshift,wrapped_add_int,wrapped_identity (by linarith) (by linarith)]
  rw [abs_of_nonpos hhigh]
  linarith
end Wrapped
end D706
open Filter Set
open scoped Topology
namespace D706
end D706
open Filter
open scoped Topology
namespace D706
theorem vanishes_local {F : Type*} [NormedField F]
    (χ : F → ℂ) (hχ : χ 0 = 1) (hnc : ¬ ContinuousAt χ 0)
    (z : ℕ → ℂ) (d : F → ℝ) (hd : Tendsto d (𝓝 0) (𝓝 0))
    (e : F → ℕ → ℝ) (he : ∀ s, Tendsto (e s) atTop (𝓝 0))
    (hineq : ∀ᶠ s in 𝓝 0, ∀ᶠ n in atTop, ‖(χ s - 1) * z n‖ ≤ d s + e s n) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.continuousAt_iff] at hnc
  push Not at hnc
  obtain ⟨η,hη,hbad⟩ := hnc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : 0 < η*ε/2 := by positivity
  obtain ⟨δ,hδ,hd'⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hd.eventually (gt_mem_nhds ht)).and hineq)
  obtain ⟨s,hs,hlarge⟩ := hbad δ hδ
  obtain ⟨hd'',hh⟩ := hd' s hs
  have he' := (he s).eventually (gt_mem_nhds ht)
  filter_upwards [he',hh] with n hn hi
  rw [norm_mul] at hi
  have ha : η ≤ ‖χ s - 1‖ := by simpa [dist_eq_norm, hχ] using hlarge
  have hb : η * ‖z n‖ < η*ε := by
    have hh := (mul_le_mul_of_nonneg_right ha (norm_nonneg (z n))).trans hi
    linarith
  simpa [dist_eq_norm] using (lt_of_mul_lt_mul_left hb hη.le)
section RunningLinear
variable {G : Type*} [AddCommGroup G]
theorem av_const_mul (N : ℕ) (g : G) (f : G → ℂ) (x : G) (c : ℂ) :
    av N g (fun y => c * f y) x = c * av N g f x := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]
theorem running_sub (N : ℕ) (g : ℕ → G) (n : ℕ) (f f' : G → ℂ) (x : G) :
    running N g n (fun y => f y - f' y) x = running N g n f x - running N g n f' x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [running]
    rw [show running N g n (fun y => f y - f' y) =
      fun y => running N g n f y - running N g n f' y from funext ih]
    exact av_sub N (g n) _ _ x
theorem running_const_mul (N : ℕ) (g : ℕ → G) (n : ℕ) (f : G → ℂ) (x : G) (c : ℂ) :
    running N g n (fun y => c * f y) x = c * running N g n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [running]
    rw [show running N g n (fun y => c * f y) =
      fun y => c * running N g n f y from funext ih]
    exact av_const_mul N (g n) _ x c
theorem running_shift (N : ℕ) (g : ℕ → G) (n : ℕ) (f : G → ℂ) (x h : G) :
    running N g n (fun y => f (y+h)) x = running N g n f (x+h) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [running]
    rw [show running N g n (fun y => f (y+h)) =
      fun y => running N g n f (y+h) from funext ih]
    exact av_shift N (g n) h _ x
end RunningLinear
section LineProfile
variable {F : Type*} [NormedField F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
theorem wrapped_average_vanishes
    (e : F →+* ℝ) (hm : StrictMono e) (he : Continuous e)
    {R : F} (hR0 : 0 ≤ R) (hR : R ≤ 1/4) (χ : AddChar F Circle)
    (hnc : ¬ ContinuousAt (fun s : F => (χ s : ℂ)) 0)
    (g : ℕ → F) (hg : Function.Surjective g) (x : F) :
    Tendsto (fun n => running (n+1) g n (profile e R χ) x) atTop (𝓝 0) := by
  let f := profile e R χ
  have hB := profile_bound e hm hR0 χ
  have ht : Tendsto (fun n : ℕ => 2 * e R / (n+1 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (2*e R)).comp (tendsto_add_atTop_nat 1)
  apply vanishes_local (fun s => (χ s : ℂ)) (by simp) hnc _ (fun s => |e s|)
    (by simpa using (he.continuousAt (x:=(0:F))).abs.tendsto) (fun _ n => 2 * e R / (n+1 : ℝ))
    (fun _ => ht)
  have heS : ∀ᶠ s : F in 𝓝 0, |s| < 1/4 := by
    have hlim : Tendsto e (𝓝 (0:F)) (𝓝 (0:ℝ)) := by
      have hh := he.continuousAt (x:=(0:F))
      change Tendsto e (𝓝 (0:F)) (𝓝 (e 0)) at hh
      simpa only [map_zero] using hh
    have hh := hlim.eventually (Ioo_mem_nhds (show -(1/4:ℝ)<0 by norm_num)
      (show (0:ℝ)<1/4 by norm_num))
    filter_upwards [hh] with s hs
    exact abs_lt.mpr ⟨hm.lt_iff_lt.mp (by simpa only [map_neg, map_div₀, map_one, map_ofNat] using hs.1),
      hm.lt_iff_lt.mp (by simpa only [map_div₀, map_one, map_ofNat] using hs.2)⟩
  filter_upwards [heS] with s hs
  obtain ⟨i,rfl⟩ := hg s
  filter_upwards [eventually_gt_atTop i] with n hi
  let z := running (n+1) g n f x
  let y := running (n+1) g n f (x+g i)
  have h1 : ‖y - z‖ ≤ 2 * e R / (n+1 : ℝ) := by
    simpa [y,z,Nat.cast_succ] using running_shift_bound (N:=n+1) (by omega) g n i hi hB x
  have h2 : ‖y - (χ (g i) : ℂ) * z‖ ≤ |e (g i)| := by
    have hb (t : F) : ‖f (t+g i) - (χ (g i) : ℂ) * f t‖ ≤ |e (g i)| :=
      profile_small_shift e hm hR χ t (g i) hs
    have h := running_bound (N:=n+1) (by omega) g n hb x
    rwa [running_sub, running_shift, running_const_mul] at h
  change ‖((χ (g i) : ℂ) - 1) * z‖ ≤ |e (g i)| + _
  rw [show ((χ (g i) : ℂ) - 1) * z = (-(y-(χ (g i) : ℂ)*z))+(y-z) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add h2 h1)
end LineProfile
end D706
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
namespace D706
section Algebra
variable {F T : Type*} [Field F] [CommGroup T]
def preScale (a : F) (χ : AddChar F T) : AddChar F T :=
  χ.compAddMonoidHom (AddMonoidHom.mulLeft a)
@[simp] theorem preScale_apply (a x : F) (χ : AddChar F T) :
    preScale a χ x = χ (a*x) := rfl
instance : Module F (AddChar F T) where
  smul := preScale
  one_smul χ := by ext x; change χ (1*x) = χ x; rw [one_mul]
  mul_smul a b χ := by
    ext x; change χ (a*b*x) = χ (b*(a*x)); rw [mul_comm a b, mul_assoc]
  smul_zero a := by ext x; rfl
  smul_add a χ ψ := by ext x; rfl
  add_smul a b χ := by
    ext x; change χ ((a+b)*x) = χ (a*x) * χ (b*x)
    rw [add_mul, AddChar.map_add_eq_mul]
  zero_smul χ := by ext x; change χ (0*x) = 1; simp
@[simp] theorem smulChar_apply (a x : F) (χ : AddChar F T) :
    (a • χ) x = χ (a*x) := rfl
variable [TopologicalSpace F] [ContinuousMul F]
variable [TopologicalSpace T] [ContinuousMul T]
def ordinary : Submodule F (AddChar F T) where
  carrier := {χ | Continuous (χ : F → T)}
  zero_mem' := continuous_const
  add_mem' hχ hψ := hχ.mul hψ
  smul_mem' _ _ hχ := hχ.comp (continuous_const.mul continuous_id)
end Algebra
section Cosets
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
theorem cosets_disjoint (C : Submodule F V) {χ : V} (hχ : χ ∉ C)
    {a b : F} (hab : a ≠ b) :
    Disjoint {ψ : V | C.mkQ ψ = a • C.mkQ χ}
      {ψ : V | C.mkQ ψ = b • C.mkQ χ} := by
  refine Set.disjoint_left.mpr ?_
  intro ψ hψ hψ'
  change C.mkQ ψ = a • C.mkQ χ at hψ
  change C.mkQ ψ = b • C.mkQ χ at hψ'
  have h : (a-b) • C.mkQ χ = 0 := by
    rw [sub_smul, ← hψ, ← hψ', sub_self]
  exact hχ <| (Submodule.Quotient.mk_eq_zero C).mp <|
    (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
variable [MeasurableSpace V]
theorem coset_null (C : Submodule F V) (μ : Measure V) [IsFiniteMeasure μ]
    (χ : V) (hχ : χ ∉ C) (a : ℕ → F) (ha : Function.Injective a)
    (hmeas : ∀ n, MeasurableSet {ψ : V | C.mkQ ψ = a n • C.mkQ χ})
    (hinv : ∀ n, μ {ψ : V | C.mkQ ψ = a n • C.mkQ χ} =
      μ {ψ : V | C.mkQ ψ = C.mkQ χ}) :
    μ {ψ : V | C.mkQ ψ = C.mkQ χ} = 0 := by
  by_contra hn
  let S : ℕ → Set V := fun n => {ψ : V | C.mkQ ψ = a n • C.mkQ χ}
  have hdr : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun i j hij => cosets_disjoint C hχ (ha.ne hij)
  have heq : μ (⋃ n, S n) = ∞ := by
    rw [measure_iUnion hdr hmeas]
    simp_rw [S, hinv]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hn
  exact measure_ne_top μ _ heq
end Cosets
section CharTopology
variable {F T : Type*} [Field F] [CommGroup T]
instance evalTopology [TopologicalSpace T] : TopologicalSpace (AddChar F T) :=
  TopologicalSpace.induced (fun χ : AddChar F T => (χ : F → T)) inferInstance
instance evalMeasurable [TopologicalSpace T] : MeasurableSpace (AddChar F T) :=
  borel _
instance evalBorel [TopologicalSpace T] : BorelSpace (AddChar F T) :=
  ⟨rfl⟩
theorem continuous_eval [TopologicalSpace T] (x : F) :
    Continuous (fun χ : AddChar F T => χ x) :=
  (continuous_apply x).comp continuous_induced_dom
theorem continuous_eval_scalar [TopologicalSpace T] (a : F) :
    Continuous (fun χ : AddChar F T => a • χ) := by
  apply continuous_induced_rng.2
  exact continuous_pi (fun x => continuous_eval (a*x))
theorem continuous_sub_const [TopologicalSpace T] [ContinuousMul T]
    (ψ : AddChar F T) :
    Continuous (fun χ : AddChar F T => χ - ψ) := by
  apply continuous_induced_rng.2
  exact continuous_pi (fun x => (continuous_eval x).mul continuous_const)
open Topology in
theorem eval_closedEmbedding [TopologicalSpace T] [T2Space T] [ContinuousMul T] :
    IsClosedEmbedding (fun χ : AddChar F T => (χ : F → T)) := by
  refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
  have heq : Set.range (fun χ : AddChar F T => (χ : F → T)) =
      {f : F → T | f 0 = 1} ∩
       ⋂ x : F, ⋂ y : F, {f : F → T | f (x+y) = f x * f y} := by
    ext f
    constructor
    · rintro ⟨χ,rfl⟩
      exact ⟨χ.map_zero_eq_one,Set.mem_iInter.mpr (fun x => Set.mem_iInter.mpr
        (fun y => χ.map_add_eq_mul x y))⟩
    · rintro ⟨h0,h⟩
      exact ⟨⟨f,h0,fun x y => Set.mem_iInter.mp (Set.mem_iInter.mp h x) y⟩, rfl⟩
  rw [heq]
  exact ((isClosed_singleton (X:=T) (x:=1)).preimage (continuous_apply (0:F))).inter
    (isClosed_iInter (fun x : F => isClosed_iInter (fun y : F =>
      isClosed_eq (continuous_apply (x+y)) ((continuous_apply x).mul (continuous_apply y)))))
instance [TopologicalSpace T] [T2Space T] [ContinuousMul T] [CompactSpace T] :
    CompactSpace (AddChar F T) :=
  (eval_closedEmbedding (F:=F) (T:=T)).compactSpace
instance [TopologicalSpace T] [T2Space T] [ContinuousMul T] : T2Space (AddChar F T) :=
  (eval_closedEmbedding (F:=F) (T:=T)).isEmbedding.t2Space
instance [TopologicalSpace T] [T2Space T] [ContinuousMul T] [SecondCountableTopology T]
    [Countable F] : SecondCountableTopology (AddChar F T) :=
  (eval_closedEmbedding (F:=F) (T:=T)).isEmbedding.secondCountableTopology
instance [TopologicalSpace T] [ContinuousMul T] : IsTopologicalGroup (AddChar F T) where
  continuous_mul := continuous_induced_rng.2 (continuous_pi (fun x =>
    ((continuous_eval x).comp continuous_fst).mul ((continuous_eval x).comp continuous_snd)))
  continuous_inv := continuous_induced_rng.2 (continuous_pi (fun x => continuous_eval (-x)))
theorem integral_eval_zero (μ : Measure (AddChar F Circle))
    [IsMulLeftInvariant μ] {x : F} (χ : AddChar F Circle) (hx : (χ x : ℂ) ≠ 1) :
    (∫ ψ : AddChar F Circle, (ψ x : ℂ) ∂μ) = 0 := by
  let v : AddChar F Circle → ℂ := fun ψ => ψ x
  have h := integral_mul_left_eq_self (μ:=μ) v χ
  have he (ψ : AddChar F Circle) : v (χ * ψ) = (χ x : ℂ) * v ψ := rfl
  simp_rw [he] at h
  rw [integral_const_mul] at h
  exact eq_zero_of_mul_eq_self_left hx h
end CharTopology
section BorelCoset
variable {F T : Type*} [NormedField F] [Countable F] [CommGroup T]
  [MetricSpace T] [IsTopologicalGroup T]
omit [Countable F] in
theorem ordinary_iff_qtest (χ : AddChar F T) :
    χ ∈ ordinary ↔ ∀ ε : {ε : ℚ // 0 < ε}, ∃ δ : {δ : ℚ // 0 < δ},
      ∀ y : F, dist y 0 < (δ.1 : ℝ) → dist (χ y) 1 < (ε.1 : ℝ) := by
  change Continuous (χ : F → T) ↔ _
  constructor
  · intro h ε
    have he : 0 < (ε.1 : ℝ) := by exact_mod_cast ε.2
    obtain ⟨d,hd,hbd⟩ := Metric.continuousAt_iff.mp h.continuousAt _ he
    obtain ⟨δ,hδ,hd'⟩ := exists_rat_btwn hd
    refine ⟨⟨δ,by exact_mod_cast hδ⟩,fun y hy => ?_⟩
    simpa using hbd (lt_trans hy hd')
  · intro h
    have h0 : ContinuousAt (χ : F → T) (0 : F) := by
      refine Metric.continuousAt_iff.mpr (fun ε he => ?_)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
      obtain ⟨δ,hδ⟩ := h ⟨q,by exact_mod_cast hq⟩
      refine ⟨δ.1,by exact_mod_cast δ.2,fun y hy => ?_⟩
      simpa using (hδ y hy).trans hq'
    rw [continuous_iff_continuousAt]
    intro x
    have hx : ContinuousAt (fun y : F => χ (y-x)) x := by
      have hh : ContinuousAt (χ : F → T) (x-x) := by simpa using h0
      exact ContinuousAt.comp (f := fun y : F => y-x) hh (continuousAt_id.sub continuousAt_const)
    have hh := (continuousAt_const (y := χ x)).mul hx
    convert hh using 1
    ext y
    change χ y = χ x * χ (y-x)
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
theorem measurable_ordinary :
    MeasurableSet (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T)) := by
  have heq : (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T)) =
      ⋂ ε : {ε : ℚ // 0 < ε}, ⋃ δ : {δ : ℚ // 0 < δ},
      ⋂ y : F, if dist y 0 < (δ.1 : ℝ)
        then {χ | dist (χ y) 1 < (ε.1 : ℝ)} else Set.univ := by
    ext χ
    simp only [Set.mem_iInter, Set.mem_iUnion]
    change χ ∈ ordinary ↔ _
    rw [ordinary_iff_qtest]
    refine forall_congr' (fun ε => exists_congr (fun δ => forall_congr' (fun y => ?_)))
    split_ifs with h
    · simp only [Set.mem_ofPred, h, true_implies]
    · simp only [Set.mem_univ, h, false_implies]
  rw [heq]
  refine MeasurableSet.iInter (fun ε => MeasurableSet.iUnion (fun δ =>
    MeasurableSet.iInter (fun y => ?_)))
  split_ifs
  · exact isOpen_lt ((continuous_eval y).dist continuous_const) continuous_const
      |>.measurableSet
  · exact MeasurableSet.univ
theorem measurable_char_coset (χ : AddChar F T) :
    MeasurableSet {ψ : AddChar F T | ordinary.mkQ ψ = ordinary.mkQ χ} := by
  have heq : {ψ : AddChar F T | ordinary.mkQ ψ = ordinary.mkQ χ} =
      (fun ψ => ψ-χ) ⁻¹' (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T)) := by
    ext ψ
    change ordinary.mkQ ψ = ordinary.mkQ χ ↔ ψ-χ ∈ ordinary
    rw [← sub_eq_zero, ← map_sub]
    exact Submodule.Quotient.mk_eq_zero _
  rw [heq]
  exact (continuous_sub_const χ).measurable (measurable_ordinary (F:=F) (T:=T))
omit [Countable F] [IsTopologicalGroup T] in
theorem continuous_restrict {K : Type*} [Field K] (g : K →+ F) :
    Continuous (fun χ : AddChar F T => χ.compAddMonoidHom g) := by
  apply continuous_induced_rng.2
  exact continuous_pi (fun x => continuous_eval (g x))
omit [Countable F] in
theorem measurable_continuous_restriction {K : Type*} [NormedField K] [Countable K]
    (g : K →+ F) :
    MeasurableSet {χ : AddChar F T | Continuous (fun x : K => χ (g x))} := by
  exact (continuous_restrict (T:=T) g).measurable (measurable_ordinary (F:=K) (T:=T))
end BorelCoset
section InvariantLaw
variable {F T : Type*} [NormedField F] [Countable F] [CommGroup T]
  [MetricSpace T] [IsTopologicalGroup T]
theorem invariant_char_coset_null (μ : Measure (AddChar F T)) [IsFiniteMeasure μ]
    (a : ℕ → F) (ha : Function.Injective a)
    (han : ∀ i, a i ≠ 0)
    (hinv : ∀ i, μ.map (fun χ : AddChar F T => a i • χ) = μ)
    (χ : AddChar F T) (hχ : ¬ Continuous (χ : F → T)) :
    μ {ψ : AddChar F T | ordinary.mkQ ψ = ordinary.mkQ χ} = 0 := by
  let C := ordinary (F:=F) (T:=T)
  have hc : χ ∉ C := hχ
  change μ {ψ : AddChar F T | C.mkQ ψ = C.mkQ χ} = 0
  have hm (i : ℕ) : MeasurableSet {ψ : AddChar F T | C.mkQ ψ = a i • C.mkQ χ} := by
    have hh := measurable_char_coset (a i • χ)
    change MeasurableSet {ψ : AddChar F T | C.mkQ ψ = C.mkQ (a i • χ)} at hh
    simpa only [map_smul] using hh
  refine coset_null C μ χ hc a ha hm (fun i => ?_)
  let U : Set (AddChar F T) := {ψ : AddChar F T | C.mkQ ψ = a i • C.mkQ χ}
  change μ U = _
  calc
    μ U = (μ.map (fun ψ : AddChar F T => a i • ψ)) U :=
      congrArg (fun m : Measure (AddChar F T) => m U) (hinv i).symm
    _ = _ := by
      rw [Measure.map_apply (continuous_eval_scalar (T:=T) (a i)).measurable (hm i)]
      congr 1
      ext ψ
      change C.mkQ (a i • ψ) = a i • C.mkQ χ ↔ C.mkQ ψ = C.mkQ χ
      rw [map_smul, smul_right_inj (han i)]
theorem invariant_copies_null {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {N : Set X} (hN : MeasurableSet N) (hn : μ N = 0)
    (L : ℕ → Set X) (hm : ∀ i, MeasurableSet (L i))
    (hpair : ∀ i j, i ≠ j → L i ∩ L j ⊆ N)
    (hinv : ∀ i, μ (L i) = μ (L 0)) :
    μ (L 0) = 0 := by
  by_contra ht
  let S : ℕ → Set X := fun i => L i \ N
  have hp : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.2 fun x hx hy => hx.2 (hpair i j hij ⟨hx.1,hy.1⟩)
  have he (i : ℕ) : μ (S i) = μ (L 0) := (measure_sdiff_null hn).trans (hinv i)
  have htop : μ (⋃ i, S i) = ∞ := by
    rw [measure_iUnion hp (fun i => (hm i).diff hN)]
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero ht
  exact measure_ne_top μ _ htop
omit [Countable F] in
theorem continuous_difference :
    Continuous (fun p : AddChar F T × AddChar F T => p.1 - p.2) := by
  apply continuous_induced_rng.2
  exact continuous_pi (fun x =>
    ((continuous_eval x).comp continuous_fst).mul
      ((continuous_eval (-x)).comp continuous_snd))
theorem wild_difference [SecondCountableTopology T] (μ : Measure (AddChar F T)) [IsFiniteMeasure μ]
    (a : ℕ → F) (ha : Function.Injective a) (han : ∀ i, a i ≠ 0)
    (hinv : ∀ i, μ.map (fun χ : AddChar F T => a i • χ) = μ)
    (hμ : μ (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T)) = 0) :
    (μ.prod μ) {p : AddChar F T × AddChar F T | p.2 - p.1 ∈ ordinary} = 0 := by
  let C := ordinary (F:=F) (T:=T)
  let A : Set (AddChar F T × AddChar F T) := {p | p.2-p.1 ∈ C}
  have hm : MeasurableSet A := by
    exact (continuous_difference.comp (continuous_snd.prodMk continuous_fst)).measurable
      (measurable_ordinary (F:=F) (T:=T))
  change (μ.prod μ) A = 0
  rw [measure_prod_null hm]
  have haC : ∀ᵐ χ ∂μ, χ ∉ C := by
    change ∀ᵐ χ ∂μ, χ ∈ (↑C : Set (AddChar F T))ᶜ
    exact ae_iff.mpr (by simpa using hμ)
  filter_upwards [haC] with χ hχ
  have heq : (fun ψ => (χ,ψ)) ⁻¹' A =
      {ψ : AddChar F T | C.mkQ ψ = C.mkQ χ} := by
    ext ψ
    change ψ - χ ∈ C ↔ C.mkQ ψ = C.mkQ χ
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero C).symm
  rw [heq]
  exact invariant_char_coset_null μ a ha han hinv χ hχ
end InvariantLaw
section Restrict
variable {F K T : Type*} [NormedField F] [NormedField K] [Countable F] [Countable K]
  [CommGroup T] [MetricSpace T] [IsTopologicalGroup T]
omit [Countable F] [Countable K] in
theorem two_lines_continuous (χ : AddChar F T) (p q : K →+ F)
    (u v : F → K) (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ x, p (u x) + q (v x) = x)
    (hp : Continuous (fun y : K => χ (p y)))
    (hq : Continuous (fun y : K => χ (q y))) :
    Continuous (χ : F → T) := by
  convert (hp.comp hu).mul (hq.comp hv) using 1
  ext x
  change χ x = χ (p (u x)) * χ (q (v x))
  rw [← AddChar.map_add_eq_mul, huv]
theorem wild_line_null (μ : Measure (AddChar F T)) [IsFiniteMeasure μ]
    (g : K →+ F) (a : ℕ → F) (ha : a 0 = 1)
    (hinv : ∀ i, μ.map (fun χ : AddChar F T => a i • χ) = μ)
    (hμ : μ (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T)) = 0)
    (hind : ∀ i j, i ≠ j → ∃ u v : F → K, Continuous u ∧ Continuous v ∧
      ∀ x, a i * g (u x) + a j * g (v x) = x) :
    μ {χ : AddChar F T | Continuous (fun x : K => χ (g x))} = 0 := by
  let L : ℕ → Set (AddChar F T) :=
    fun i => {χ | Continuous (fun x : K => χ (a i * g x))}
  let N := (↑(ordinary (F:=F) (T:=T)) : Set (AddChar F T))
  have hm (i : ℕ) : MeasurableSet (L i) :=
    measurable_continuous_restriction ((AddMonoidHom.mulLeft (a i)).comp g)
  have he : L 0 = {χ : AddChar F T | Continuous (fun x : K => χ (g x))} := by
    ext χ
    simp [L,ha]
  rw [← he]
  refine invariant_copies_null μ measurable_ordinary hμ L hm (fun i j hij => ?_) (fun i => ?_)
  · intro χ hχ
    obtain ⟨u,v,hu,hv,huv⟩ := hind i j hij
    change Continuous (χ : F → T)
    exact two_lines_continuous χ ((AddMonoidHom.mulLeft (a i)).comp g)
      ((AddMonoidHom.mulLeft (a j)).comp g) u v hu hv huv hχ.1 hχ.2
  · have hset : L i = (fun χ : AddChar F T => a i • χ) ⁻¹' L 0 := by
      ext χ
      simp [L,ha]
    rw [hset, ← Measure.map_apply (continuous_eval_scalar (T:=T) (a i)).measurable (hm 0),
      hinv i]
end Restrict
end D706
open MeasureTheory
open scoped ENNReal
namespace D706
section AveragingIntegral
variable {G X : Type*} [AddCommGroup G] [TopologicalSpace X]
theorem continuous_running_param (N : ℕ) (g : ℕ → G) (n : ℕ)
    (f : X → G → ℂ) (h : ∀ t, Continuous (fun x => f x t)) (t : G) :
    Continuous (fun x => running N g n (f x) t) := by
  induction n generalizing t with
  | zero => exact h t
  | succ n ih =>
    change Continuous (fun x => (∑ j ∈ Finset.range N, running N g n (f x) (t+j • g n))/N)
    exact (continuous_finsetSum _ (fun j _ => ih _)).div_const _
variable [MeasurableSpace X] {μ : Measure X}
omit [TopologicalSpace X] in
theorem integral_running_param (N : ℕ) (g : ℕ → G) (n : ℕ)
    (f : X → G → ℂ) (h : ∀ t, Integrable (fun x => f x t) μ) (t : G) :
    Integrable (fun x => running N g n (f x) t) μ ∧
    (∫ x, running N g n (f x) t ∂μ) = running N g n (fun t => ∫ x, f x t ∂μ) t := by
  induction n generalizing t with
  | zero => exact ⟨h t,rfl⟩
  | succ n ih =>
    change Integrable (fun x => (∑ j ∈ Finset.range N, running N g n (f x) (t+j • g n))/N) μ ∧ _
    have hi (j : ℕ) (_ : j ∈ Finset.range N) := (ih (t+j • g n)).1
    refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
    change (∫ x, (∑ j ∈ Finset.range N, running N g n (f x) (t+j • g n)) / N ∂μ) =
      (∑ j ∈ Finset.range N, running N g n (fun t => ∫ x, f x t ∂μ) (t+j • g n)) / N
    rw [integral_div, integral_finsetSum _ hi]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (ih (t+j • g n)).2)
theorem av_re_lower {N : ℕ} (hN : 0 < N) (g : G) {f : G → ℂ} {m : ℝ}
    (hm : ∀ x, m ≤ (f x).re) (x : G) : m ≤ (av N g f x).re := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : (av N g f x).re = (∑ j ∈ Finset.range N, (f (x+j • g)).re)/(N:ℝ) := by
    unfold av
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum,
      div_eq_mul_inv]
  rw [he, le_div_iff₀ hn]
  calc
    m * (N:ℝ) = ∑ _j ∈ Finset.range N, m := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hm _)
theorem running_re_lower {N : ℕ} (hN : 0 < N) (g : ℕ → G) (n : ℕ)
    {f : G → ℂ} {m : ℝ} (hm : ∀ x, m ≤ (f x).re) (x : G) :
    m ≤ (running N g n f x).re := by
  induction n generalizing x with
  | zero => exact hm x
  | succ n ih => exact av_re_lower hN _ ih _
end AveragingIntegral
section ProfileMeasure
variable {F : Type*} [NormedField F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
  [Countable F]
variable (μ : Measure (AddChar F Circle)) [IsFiniteMeasure μ]
omit [IsStrictOrderedRing F] [Countable F] in
theorem profile_continuous (e : F →+* ℝ) (R x : F) :
    Continuous (fun χ : AddChar F Circle => profile e R χ x) :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_eval (T:=Circle) (wrapped x)))
omit [IsStrictOrderedRing F] [Countable F] in
theorem profile_integrable (e : F →+* ℝ) (R x : F) :
    Integrable (fun χ : AddChar F Circle => profile e R χ x) μ :=
  (profile_continuous e R x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
omit [Countable F] in
theorem integral_wrapped_average_tends_zero
    (e : F →+* ℝ) (hm : StrictMono e) (he : Continuous e) {R : F} (hR0 : 0 ≤ R) (hR : R ≤ 1/4)
    (hae : ∀ᵐ χ : AddChar F Circle ∂μ, ¬ ContinuousAt (fun s : F => (χ s : ℂ)) 0)
    (g : ℕ → F) (hg : Function.Surjective g) (x : F) :
    Tendsto (fun n => ∫ χ, running (n+1) g n (profile e R χ) x ∂μ) atTop (𝓝 0) := by
  suffices hh : Tendsto (fun n => ∫ χ, running (n+1) g n (profile e R χ) x ∂μ) atTop
      (𝓝 (∫ _χ : AddChar F Circle, (0:ℂ) ∂μ)) by simpa using hh
  refine tendsto_integral_of_dominated_convergence (fun _ => e R)
    (fun n => (continuous_running_param (n+1) g n (profile e R) (profile_continuous e R) x).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (fun χ => ?_)) ?_
  · exact running_bound (by omega) g n (profile_bound e hm hR0 χ) x
  · filter_upwards [hae] with χ hχ
    exact wrapped_average_vanishes e hm he hR0 hR χ hχ g hg x
omit [IsStrictOrderedRing F] [Countable F] [IsFiniteMeasure μ] in
theorem integral_profile_re (e : F →+* ℝ) (R x : F) :
    (∫ χ, profile e R χ x ∂μ).re =
      tent (e R) (e (wrapped x)) * (∫ χ, (χ (wrapped x) : ℂ) ∂μ).re := by
  simp only [profile, integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
theorem running_finsetSum {G J : Type*} [AddCommGroup G]
    (N : ℕ) (g : ℕ → G) (n : ℕ) (S : Finset J) (f : J → G → ℂ) (x : G) :
    running N g n (fun x => ∑ j ∈ S, f j x) x = ∑ j ∈ S, running N g n (f j) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [running, av, ih, Finset.sum_div]
    exact Finset.sum_comm
theorem line_spectral_small
    (e : F →+* ℝ) (hm : StrictMono e) (he : Continuous e) {R : F} (hR0 : 0 < R) (hR : R ≤ 1/4)
    (hae : ∀ᵐ χ : AddChar F Circle ∂μ, ¬ ContinuousAt (fun s : F => (χ s : ℂ)) 0)
    (N : ℕ) (hN : 0 < N) (hmesh : (1:F)/(N:F) ≤ R/2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : F, |t| < R ∧ (∫ χ : AddChar F Circle, (χ t : ℂ) ∂μ).re < δ := by
  by_contra hn
  push Not at hn
  obtain ⟨g,hg⟩ := exists_surjective_nat F
  let m (t : F) := (∫ χ : AddChar F Circle, (χ t : ℂ) ∂μ).re
  let P (x : F) : ℂ := ∫ χ, profile e R χ x ∂μ
  let xj := fun j : ℕ => (j:F)/(N:F)
  let S := Finset.range N
  let Q : F → ℂ := fun y => ∑ j ∈ S, P (y+xj j)
  have heR : 0 < e R := by simpa using hm hR0
  let C := δ * e R/2
  have hC : 0 < C := by dsimp [C]; positivity
  have emap (a : F) : e |a| = |e a| := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (by simpa using hm.monotone ha)]
    · rw [abs_of_nonpos ha, abs_of_nonpos (by simpa using hm.monotone ha), map_neg]
  have hP (x : F) : 0 ≤ (P x).re := by
    change 0 ≤ (∫ χ, profile e R χ x ∂μ).re
    rw [integral_profile_re]
    by_cases h : |wrapped x| < R
    · exact mul_nonneg (le_max_right _ _) ((le_of_lt hδ).trans (hn _ h))
    · have h' : e R ≤ |e (wrapped x)| := by
        simpa [emap] using hm.monotone (le_of_not_gt h)
      have hz : tent (e R) (e (wrapped x)) = 0 := max_eq_right (sub_nonpos.mpr h')
      rw [hz, zero_mul]
  have hQ (y : F) : C ≤ (Q y).re := by
    obtain ⟨j,hj,hnear⟩ := mesh_hit N hN hR hmesh y
    have hR' : |wrapped (y+xj j)| < R := by change |wrapped (y+(j:F)/(N:F))| < R; linarith
    have hb : e R/2 ≤ tent (e R) (e (wrapped (y+xj j))) := by
      have hh := hm.monotone hnear
      rw [emap, map_div₀, map_ofNat] at hh
      change e R/2 ≤ max (e R - |e (wrapped (y+(j:F)/(N:F)))|) 0
      exact (show e R/2 ≤ e R - |e (wrapped (y+(j:F)/(N:F)))| by linarith).trans
        (le_max_left _ _)
    have hhit : C ≤ (P (y+xj j)).re := by
      change C ≤ (∫ χ, profile e R χ (y+xj j) ∂μ).re
      rw [integral_profile_re]
      have h := mul_le_mul hb (hn _ hR') hδ.le (le_max_right _ _)
      linarith [show C = (e R/2)*δ by dsimp [C]; ring]
    exact hhit.trans (by
      change (P (y+xj j)).re ≤ (∑ i ∈ S, P (y+xj i)).re
      rw [Complex.re_sum]
      exact Finset.single_le_sum (f:=fun i => (P (y+xj i)).re) (fun i _ => hP _) (Finset.mem_range.mpr hj))
  have hlim (j : ℕ) : Tendsto (fun n => (running (n+1) g n P (xj j)).re) atTop (𝓝 0) := by
    have h := integral_wrapped_average_tends_zero μ e hm he hR0.le hR hae g hg (xj j)
    have h' : Tendsto (fun n => (∫ χ, running (n+1) g n (profile e R χ) (xj j) ∂μ).re)
        atTop (𝓝 0) := by
      simpa only [Complex.zero_re, Function.comp_def] using
        (Complex.continuous_re.continuousAt (x:=(0:ℂ))).tendsto.comp h
    convert h' using 1
    ext n
    exact congrArg Complex.re ((integral_running_param (n+1) g n (profile e R)
      (profile_integrable μ e R) _).2.symm)
  have hsum : Tendsto (fun n => ∑ j ∈ S, (running (n+1) g n P (xj j)).re) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun j _ => hlim j)
  have hL (n : ℕ) : C ≤ ∑ j ∈ S, (running (n+1) g n P (xj j)).re := by
    have h := running_re_lower (N:=n+1) (by omega) g n hQ 0
    simp only [Q, running_finsetSum, running_shift, zero_add] at h
    simpa only [Complex.re_sum] using h
  exact hC.not_ge (ge_of_tendsto' hsum hL)
end ProfileMeasure
end D706
open scoped ComplexConjugate
namespace D706
abbrev RealAlg := ↥(algebraicClosure ℚ ℝ).toSubfield
abbrev ComplexAlg := ↥(algebraicClosure ℚ ℂ)
theorem realAlg_countable : Countable RealAlg := by
  let h : Countable { x : ℝ // IsAlgebraic ℚ x } := Algebraic.countable ℚ ℝ
  let f (x : RealAlg) : { x : ℝ // IsAlgebraic ℚ x } :=
    ⟨(x:ℝ),mem_algebraicClosure_iff.mp x.2⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    exact congrArg (fun z => z.1) heq
  exact hf.countable
theorem complexAlg_countable : Countable ComplexAlg := by
  let h : Countable { x : ℂ // IsAlgebraic ℚ x } := Algebraic.countable ℚ ℂ
  let f (x : ComplexAlg) : { x : ℂ // IsAlgebraic ℚ x } :=
    ⟨(x:ℂ),mem_algebraicClosure_iff.mp x.2⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    exact congrArg (fun z => z.1) heq
  exact hf.countable
noncomputable instance : FloorRing RealAlg :=
  FloorRing.ofFloor _ (fun x : RealAlg => ⌊(x:ℝ)⌋) (fun n x => by
    change ((n:RealAlg):ℝ) ≤ (x:ℝ) ↔ _
    rw [show ((n:RealAlg):ℝ) = (n:ℝ) from map_intCast (algebraicClosure ℚ ℝ).toSubfield.subtype n]
    exact Int.le_floor.symm)
noncomputable def ri : RealAlg →+* ComplexAlg where
  toFun x := ⟨((x:ℝ):ℂ), (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).2 x.2⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp
noncomputable def Ialg : ComplexAlg := ⟨Complex.I, Complex.isIntegral_rat_I⟩
theorem alg_conj_mem (z : ComplexAlg) : conj (z:ℂ) ∈ algebraicClosure ℚ ℂ :=
  (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).2 z.2
theorem alg_re_mem (z : ComplexAlg) : (z : ℂ).re ∈ algebraicClosure ℚ ℝ := by
  have h : ((z : ℂ).re : ℂ) ∈ algebraicClosure ℚ ℂ := by
    have H := (algebraicClosure ℚ ℂ).div_mem
      ((algebraicClosure ℚ ℂ).add_mem z.2 (alg_conj_mem z))
      ((algebraicClosure ℚ ℂ).natCast_mem 2)
    convert H using 1
    have h2 : (2:ℂ) ≠ 0 := by norm_num
    apply (eq_div_iff h2).mpr
    apply Complex.ext <;> (simp [Complex.mul_re,Complex.mul_im] <;> ring)
  exact (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).1 h
theorem alg_im_mem (z : ComplexAlg) : (z : ℂ).im ∈ algebraicClosure ℚ ℝ := by
  have h := alg_re_mem (-(Ialg*z))
  convert h using 1
  change (z : ℂ).im = (-(Complex.I * (z : ℂ))).re
  simp [Complex.mul_re]
noncomputable def reAlg (z : ComplexAlg) : RealAlg := ⟨(z : ℂ).re, alg_re_mem z⟩
noncomputable def imAlg (z : ComplexAlg) : RealAlg := ⟨(z : ℂ).im, alg_im_mem z⟩
@[simp] theorem coe_ri (x : RealAlg) : (ri x : ℂ) = ((x:ℝ):ℂ) := rfl
@[simp] theorem coe_reAlg (z : ComplexAlg) : (reAlg z : ℝ) = (z : ℂ).re := rfl
@[simp] theorem coe_imAlg (z : ComplexAlg) : (imAlg z : ℝ) = (z : ℂ).im := rfl
theorem reAlg_continuous : Continuous reAlg :=
  (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
theorem imAlg_continuous : Continuous imAlg :=
  (Complex.continuous_im.comp continuous_subtype_val).subtype_mk _
theorem coordinate_reconstruct (a b : ComplexAlg) (ha : a ≠ 0)
    (hb : imAlg (b/a) ≠ 0) :
    ∃ u v : ComplexAlg → RealAlg, Continuous u ∧ Continuous v ∧
      ∀ z, a * ri (u z) + b * ri (v z) = z := by
  let w := b/a
  let v (z : ComplexAlg) := imAlg (z/a) / imAlg w
  let u (z : ComplexAlg) := reAlg (z/a) - reAlg w * v z
  have hv : Continuous v :=
    (imAlg_continuous.comp (continuous_id.div_const a)).div_const _
  have hu : Continuous u :=
    (reAlg_continuous.comp (continuous_id.div_const a)).sub (continuous_const.mul hv)
  refine ⟨u,v,hu,hv,fun z => ?_⟩
  have hba : b = a*w := by dsimp [w]; field_simp
  have h01 : (imAlg w:ℝ) ≠ 0 := by exact_mod_cast hb
  have hcomp : ri (u z) + w * ri (v z) = z/a := by
    apply Subtype.ext
    change (ri (u z) : ℂ) + (w:ℂ) * (ri (v z):ℂ) = ((z/a : ComplexAlg):ℂ)
    rw [coe_ri, coe_ri]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      change ((z/a : ComplexAlg):ℂ).re - (w:ℂ).re * (v z:ℝ) +
        (w:ℂ).re * (v z:ℝ) = _
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
      change (w:ℂ).im * (((z/a : ComplexAlg):ℂ).im / (w:ℂ).im) = _
      rw [mul_comm]
      exact div_mul_cancel₀ _ (show (w:ℂ).im ≠ 0 from h01)
  calc
    _ = a * (ri (u z) + w * ri (v z)) := by nth_rw 1 [hba]; ring
    _ = z := by rw [hcomp]; field_simp
noncomputable def cayley (t : RealAlg) : ComplexAlg :=
  (1 + Ialg * ri t) / (1 - Ialg * ri t)
theorem coe_cayley (t : RealAlg) : (cayley t : ℂ) = Complex.mk 1 t / Complex.mk 1 (-(t:ℝ)) := by
  change (1 + Complex.I * ((t:ℝ):ℂ)) / (1 - Complex.I * ((t:ℝ):ℂ)) = _
  congr 1 <;> (apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im])
theorem cayley_norm (t : RealAlg) : ‖(cayley t : ℂ)‖ = 1 := by
  rw [coe_cayley, norm_div]
  have hd : Complex.mk 1 (-(t:ℝ)) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have he : ‖Complex.mk 1 (t:ℝ)‖ = ‖Complex.mk 1 (-(t:ℝ))‖ := by
    rw [Complex.norm_def,Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply]
  rw [he, div_self (norm_ne_zero_iff.mpr hd)]
theorem cayley_re_pos (t : RealAlg) (ht : |(t:ℝ)| < 1) : 0 < (cayley t : ℂ).re := by
  rw [coe_cayley, Complex.div_re, ← add_div]
  change 0 < (1*1 + (t:ℝ)*(-(t:ℝ))) / Complex.normSq (Complex.mk 1 (-(t:ℝ)))
  rw [Complex.normSq_apply]
  apply div_pos
  · have hb := sq_lt_sq.mpr (show |(t:ℝ)| < |(1:ℝ)| by simpa using ht)
    nlinarith
  · change 0 < 1 * 1 + (-(t:ℝ))*(-(t:ℝ))
    nlinarith [sq_nonneg (t:ℝ)]
theorem cayley_injective : Function.Injective cayley := by
  intro t s h
  have hs : Complex.mk 1 (-(s:ℝ)) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have ht : Complex.mk 1 (-(t:ℝ)) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have h' := congrArg (fun z : ComplexAlg => (z:ℂ)) h
  rw [coe_cayley,coe_cayley] at h'
  have H := congrArg Complex.im ((div_eq_div_iff ht hs).mp h')
  apply Subtype.ext
  simp [Complex.mul_im] at H
  linarith
noncomputable def rotation (n : ℕ) : ComplexAlg :=
  cayley ((n:RealAlg)/(n+1)/2)
theorem rotation_zero : rotation 0 = 1 := by
  simp [rotation,cayley]
theorem rotation_norm (n : ℕ) : ‖(rotation n : ℂ)‖ = 1 := cayley_norm _
theorem rotation_injective : Function.Injective rotation := by
  intro n m h
  have hh := cayley_injective h
  have he : (n:ℝ)/(n+1)/2 = (m:ℝ)/(m+1)/2 := by
    have H := congrArg (algebraicClosure ℚ ℝ).toSubfield.subtype hh
    simpa only [map_div₀, map_natCast, map_add, map_one, map_ofNat] using H
  have hn : (n+1:ℝ) ≠ 0 := by positivity
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  apply (Nat.cast_inj (R:=ℝ)).mp
  field_simp at he
  linarith
theorem rotation_re_pos (n : ℕ) : 0 < (rotation n : ℂ).re := by
  apply cayley_re_pos
  change |(algebraicClosure ℚ ℝ).toSubfield.subtype ((n:RealAlg)/(n+1)/2)| < 1
  simp only [map_div₀, map_natCast, map_add, map_one, map_ofNat]
  rw [abs_of_nonneg (by positivity)]
  have he : (n:ℝ)/(n+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith
theorem ratio_nonparallel (a b : ComplexAlg) (hd : a ≠ b)
    (han : ‖(a:ℂ)‖=1) (hbn : ‖(b:ℂ)‖=1)
    (ha : 0 < (a:ℂ).re) (hb : 0 < (b:ℂ).re) :
    imAlg (b/a) ≠ 0 := by
  intro hi
  have haz : (a:ℂ) ≠ 0 := by intro h; simp [h] at han
  let v : ℂ := (b:ℂ)/(a:ℂ)
  have hz : v.im = 0 := by
    change ((imAlg (b/a):RealAlg):ℝ) = 0
    rw [hi]
    rfl
  have hre : v = (v.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hz
  have hn : ‖v‖=1 := by dsimp [v]; rw [norm_div,han,hbn,div_one]
  have hba : (b:ℂ)=v*(a:ℂ) := by dsimp [v]; exact (div_mul_cancel₀ _ haz).symm
  have hreal := congrArg Complex.re hba
  simp only [Complex.mul_re, hz, zero_mul, sub_zero] at hreal
  have hp : 0 < v.re := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg h ha.le
    linarith
  have hv : v.re=1 := by
    rw [hre, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hn
    exact hn
  have H : (b:ℂ)=(a:ℂ) := by rw [hba,hre,hv,Complex.ofReal_one,one_mul]
  exact hd (Subtype.ext H.symm)
theorem rotation_nonparallel {i j : ℕ} (h : i ≠ j) :
    imAlg (rotation j / rotation i) ≠ 0 :=
  ratio_nonparallel _ _ (rotation_injective.ne h) (rotation_norm i) (rotation_norm j)
    (rotation_re_pos i) (rotation_re_pos j)
theorem rotated_coordinates (c : ComplexAlg) (hc : c ≠ 0) {i j : ℕ} (h : i ≠ j) :
    ∃ u v : ComplexAlg → RealAlg, Continuous u ∧ Continuous v ∧
      ∀ z, rotation i * (c*ri (u z)) + rotation j * (c*ri (v z)) = z := by
  have ha : rotation i ≠ 0 := by
    intro he
    simpa [he] using rotation_norm i
  have hratio : (rotation j*c)/(rotation i*c) = rotation j/rotation i := by
    field_simp
  obtain ⟨u,v,hu,hv,hh⟩ :=
    coordinate_reconstruct (rotation i*c) (rotation j*c) (mul_ne_zero ha hc)
      (by rw [hratio]; exact rotation_nonparallel h)
  exact ⟨u,v,hu,hv,fun z => by simpa [mul_assoc] using hh z⟩
end D706
namespace D706
local instance : Countable RealAlg := realAlg_countable
local instance : Countable ComplexAlg := complexAlg_countable
theorem algebraic_wild_line (μ : Measure (AddChar ComplexAlg Circle)) [IsFiniteMeasure μ]
    (hinv : ∀ a : ComplexAlg, ‖(a:ℂ)‖=1 → μ.map (fun χ => a • χ) = μ)
    (hμ : μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set (AddChar ComplexAlg Circle)) = 0)
    (c : ComplexAlg) (hc : c ≠ 0) :
    μ {χ : AddChar ComplexAlg Circle | Continuous (fun x : RealAlg => χ (c*ri x))} = 0 := by
  let g : RealAlg →+ ComplexAlg := (AddMonoidHom.mulLeft c).comp ri.toAddMonoidHom
  exact wild_line_null μ g rotation rotation_zero (fun i => hinv _ (rotation_norm i)) hμ
    (fun i j h => rotated_coordinates c hc h)
theorem ordinary_of_continuous_complexAt {F : Type*} [NormedField F] (χ : AddChar F Circle)
    (h : ContinuousAt (fun s : F => (χ s : ℂ)) 0) :
    χ ∈ ordinary := by
  change Continuous (χ : F → Circle)
  have h0 : ContinuousAt (χ : F → Circle) 0 := by
    rw [Metric.continuousAt_iff] at h ⊢
    intro ε hε
    obtain ⟨d,hd,hbd⟩ := h ε hε
    exact ⟨d,hd,fun y hy => hbd hy⟩
  rw [continuous_iff_continuousAt]
  intro x
  have hx : ContinuousAt (fun y : F => χ (y-x)) x := by
    have hh : ContinuousAt (χ : F → Circle) (x-x) := by simpa using h0
    exact ContinuousAt.comp (f := fun y : F => y-x) hh (continuousAt_id.sub continuousAt_const)
  convert (continuousAt_const (y := χ x)).mul hx using 1
  funext y
  change χ y = χ x * χ (y-x)
  rw [← AddChar.map_add_eq_mul]
  congr 1
  abel
theorem algebraic_line_small (μ : Measure (AddChar ComplexAlg Circle)) [IsFiniteMeasure μ]
    (hinv : ∀ a : ComplexAlg, ‖(a:ℂ)‖=1 → μ.map (fun χ => a • χ) = μ)
    (hμ : μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set (AddChar ComplexAlg Circle)) = 0)
    (c : ComplexAlg) (hc : c ≠ 0) {R : RealAlg} (hR0 : 0 < R) (hR : R ≤ 1/4)
    (N : ℕ) (hN : 0 < N) (hmesh : (1:RealAlg)/(N:RealAlg) ≤ R/2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : RealAlg, |t| < R ∧
      (∫ χ : AddChar ComplexAlg Circle, (χ (c*ri t) : ℂ) ∂μ).re < δ := by
  let g : RealAlg →+ ComplexAlg := (AddMonoidHom.mulLeft c).comp ri.toAddMonoidHom
  let f (χ : AddChar ComplexAlg Circle) : AddChar RealAlg Circle := χ.compAddMonoidHom g
  let ν := μ.map f
  have hf : Continuous f := continuous_restrict g
  let C := (↑(ordinary (F:=RealAlg) (T:=Circle)) : Set (AddChar RealAlg Circle))
  have hz : ν C = 0 := by
    rw [show ν C = (μ.map f) C from rfl, Measure.map_apply hf.measurable measurable_ordinary]
    exact algebraic_wild_line μ hinv hμ c hc
  have ha : ∀ᵐ χ ∂ν, χ ∉ C := ae_iff.mpr (by simpa using hz)
  have hae : ∀ᵐ χ : AddChar RealAlg Circle ∂ν,
      ¬ ContinuousAt (fun s : RealAlg => (χ s : ℂ)) 0 := by
    filter_upwards [ha] with χ hχ
    exact fun h => hχ (ordinary_of_continuous_complexAt χ h)
  let e := (algebraicClosure ℚ ℝ).toSubfield.subtype
  have hem : StrictMono e := fun _ _ h => h
  have hec : Continuous e := continuous_subtype_val
  obtain ⟨t,ht,ht'⟩ := line_spectral_small ν e hem hec hR0 hR hae N hN hmesh δ hδ
  refine ⟨t,ht,?_⟩
  have hg : Continuous (fun χ : AddChar RealAlg Circle => (χ t : ℂ)) :=
    continuous_subtype_val.comp (continuous_eval (T:=Circle) t)
  rw [show ν = μ.map f from rfl, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable] at ht'
  exact ht'
theorem algebraic_line_small_simultaneous {I : Type*} (S : Finset I)
    (μ : Measure (AddChar ComplexAlg Circle)) [IsFiniteMeasure μ]
    (hinv : ∀ a : ComplexAlg, ‖(a:ℂ)‖=1 → μ.map (fun χ => a • χ) = μ)
    (hμ : μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set (AddChar ComplexAlg Circle)) = 0)
    (c : I → ComplexAlg) (hc : ∀ i ∈ S, c i ≠ 0)
    (hpos : ∀ i ∈ S, ∀ t : RealAlg, 0 ≤
      (∫ χ : AddChar ComplexAlg Circle, (χ (c i*ri t):ℂ) ∂μ).re)
    {R : RealAlg} (hR0 : 0 < R) (hR : R ≤ 1/4) (N : ℕ) (hN : 0 < N)
    (hmesh : (1:RealAlg)/(N:RealAlg) ≤ R/2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : RealAlg, |t| < R ∧ ∀ i ∈ S,
      (∫ χ : AddChar ComplexAlg Circle, (χ (c i*ri t) : ℂ) ∂μ).re < δ := by
  let D := AddChar ComplexAlg Circle
  let C := ordinary (F:=ComplexAlg) (T:=Circle)
  let fs (a : ComplexAlg) := fun χ : D => a • χ
  let ν := ∑ i ∈ S, μ.map (fs (c i))
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (∑ i ∈ S, μ.map (fs (c i))) univ < ∞
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i hi => measure_lt_top _ _)
  have hfs (a : ComplexAlg) : Continuous (fs a) := continuous_eval_scalar a
  have invν (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1) : ν.map (fs a) = ν := by
    change (∑ i ∈ S, μ.map (fs (c i))).map (fs a) = ∑ i ∈ S, μ.map (fs (c i))
    rw [Measure.map_finset_sum (hfs a).measurable.aemeasurable]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Measure.map_map (hfs a).measurable (hfs (c i)).measurable,
      show fs a ∘ fs (c i) = fs (c i) ∘ fs a by
        funext x; simp [fs, smul_smul, mul_comm],
      ← Measure.map_map (hfs (c i)).measurable (hfs a).measurable]
    rw [show μ.map (fs a) = μ from hinv a ha]
  have wildν : ν (↑C : Set D) = 0 := by
    change (∑ i ∈ S, μ.map (fs (c i))) (↑C : Set D) = 0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Measure.map_apply (hfs (c i)).measurable measurable_ordinary]
    have hset : fs (c i) ⁻¹' (↑C : Set D) = (↑C : Set D) := by
      ext χ
      exact C.smul_mem_iff (hc i hi)
    rw [hset]
    exact hμ
  obtain ⟨t,ht,ht'⟩ :=
    algebraic_line_small ν invν wildν 1 one_ne_zero hR0 hR N hN hmesh δ hδ
  refine ⟨t,ht,?_⟩
  let F : D → ℂ := fun χ => χ (ri t)
  have hcF : Continuous F :=
    continuous_subtype_val.comp (continuous_eval (T:=Circle) (ri t))
  have hFi (i : I) (hi : i ∈ S) : Integrable F (μ.map (fs (c i))) :=
    hcF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (i : I) : (∫ χ, F χ ∂(μ.map (fs (c i)))) =
      ∫ χ : D, (χ (c i*ri t) : ℂ) ∂μ := by
    rw [integral_map (hfs (c i)).measurable.aemeasurable hcF.aestronglyMeasurable]
    rfl
  simp only [one_mul] at ht'
  change (∫ χ, F χ ∂(∑ i ∈ S, μ.map (fs (c i)))).re < δ at ht'
  rw [integral_finsetSum_measure hFi, Complex.re_sum] at ht'
  simp_rw [he] at ht'
  intro i hi
  exact (Finset.single_le_sum (f:=fun i => (∫ χ : D, (χ (c i*ri t) : ℂ) ∂μ).re)
    (fun j hj => hpos j hj t) hi).trans_lt ht'
end D706
namespace D706
theorem char_uniformContinuous {F : Type*} [NormedField F] (χ : AddChar F Circle)
    (hχ : Continuous (χ : F → Circle)) : UniformContinuous (fun x : F => (χ x : ℂ)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp ((continuous_subtype_val.comp hχ).continuousAt (x:=(0:F))) ε hε
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  have hh : dist (χ (x-y) : ℂ) (χ 0 : ℂ) < ε := hb (by simpa [dist_eq_norm] using hxy)
  simp only [AddChar.map_zero_eq_one, Circle.coe_one] at hh
  change dist (χ (x-y) : ℂ) (1:ℂ) < ε at hh
  change dist (χ x : ℂ) (χ y : ℂ) < ε
  rw [dist_eq_norm] at hh ⊢
  have he : (χ x : ℂ) = (χ (x-y) : ℂ) * (χ y : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [he, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one]
  exact hh
theorem dense_complexAlg : DenseRange (fun z : ComplexAlg => (z:ℂ)) := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast z.re) (ε/2) (by linarith)
  obtain ⟨b,⟨b,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast z.im) (ε/2) (by linarith)
  let r : ComplexAlg := (a:ComplexAlg)+Ialg*(b:ComplexAlg)
  refine ⟨(r:ℂ),⟨r,rfl⟩,?_⟩
  have hr : (r:ℂ) = (a:ℂ) + Complex.I*(b:ℂ) := by
    let e := (algebraicClosure ℚ ℂ).subtype
    rfl
  rw [dist_eq_norm,hr]
  have H := Complex.norm_le_abs_re_add_abs_im (z - ((a:ℂ)+Complex.I*(b:ℂ)))
  simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at H
  exact H.trans_lt (by rw [Real.dist_eq] at ha hb; linarith)
theorem algebraic_ordinary_frequency (χ : AddChar ComplexAlg Circle)
    (hc : Continuous (χ : ComplexAlg → Circle)) :
    ∃ a b : ℝ, ∀ z : ComplexAlg, χ z = Circle.exp (a*(z:ℂ).re+b*(z:ℂ).im) := by
  let e (z : ComplexAlg) : ℂ := z
  let u : IsUniformInducing e := isUniformInducing_val _
  let D : IsDenseInducing e := u.isDenseInducing dense_complexAlg
  let q (z : ComplexAlg) : ℂ := χ z
  let ψ := D.extend q
  have hu : UniformContinuous q := char_uniformContinuous χ hc
  have hψ : Continuous ψ :=
    (uniformContinuous_uniformly_extend u dense_complexAlg hu).continuous
  have hEq (z : ComplexAlg) : ψ (e z) = (χ z : ℂ) :=
    uniformly_extend_of_ind u dense_complexAlg hu z
  have hψm : ∀ a b, ψ (a+b) = ψ a * ψ b := by
    have H := (dense_complexAlg.prodMap dense_complexAlg).equalizer
      (hψ.comp (continuous_fst.add continuous_snd)) ((hψ.comp continuous_fst).mul
        (hψ.comp continuous_snd)) ?_
    · exact fun a b => congrFun H (a,b)
    · funext p
      change ψ (e (p.1+p.2)) = ψ (e p.1) * ψ (e p.2)
      simp [hEq,AddChar.map_add_eq_mul]
  have hn : ∀ z, ‖ψ z‖ = 1 := by
    have H := dense_complexAlg.equalizer hψ.norm (continuous_const (y:=(1:ℝ))) ?_
    · exact congrFun H
    · funext z
      change ‖ψ (e z)‖ = 1
      rw [hEq,Circle.norm_coe]
  let Ψ : AddChar ℂ Circle :=
    { toFun := fun z => ⟨ψ z,mem_sphere_zero_iff_norm.mpr (hn z)⟩
      map_zero_eq_one' := by
        apply Subtype.ext
        change ψ (e 0) = (1:ℂ)
        simp [hEq]
      map_add_eq_mul' := fun a b => by
        apply Subtype.ext
        exact hψm a b }
  have hΨ : Continuous (Ψ : ℂ → Circle) := hψ.subtype_mk _
  obtain ⟨a,b,hm⟩ := complex_character_formula Ψ hΨ
  refine ⟨a,b,fun z => ?_⟩
  have he : Ψ (e z) = χ z := Subtype.ext (hEq z)
  rw [← he,hm]
theorem linear_phase_injective {a b : ℝ} (h : ∀ t : ℝ, Circle.exp (a*t) = Circle.exp (b*t)) :
    a = b := by
  by_contra hn
  let t := Real.pi/(a-b)
  have he : (a-b)*t = Real.pi := by dsimp [t]; field_simp [sub_ne_zero.mpr hn]
  have h' : Circle.exp ((a-b)*t) = 1 := by
    rw [sub_mul, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h t]
    simp
  rw [he] at h'
  exact Circle.exp_pi_ne_one h'
noncomputable def phaseChar (a : ℝ × ℝ) : AddChar ComplexAlg Circle :=
  { toFun := fun z => Circle.exp (a.1*(z:ℂ).re+a.2*(z:ℂ).im)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro z w
      rw [← Circle.exp_add]
      congr 1
      change a.1*((z:ℂ)+(w:ℂ)).re+a.2*((z:ℂ)+(w:ℂ)).im = _
      simp only [Complex.add_re,Complex.add_im]
      ring }
theorem phaseChar_continuous : Continuous phaseChar := by
  apply continuous_induced_rng.2
  exact continuous_pi (fun z : ComplexAlg => Circle.exp.continuous.comp
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
theorem phaseChar_injective : Function.Injective phaseChar := by
  intro a b hab
  let F (c : ℝ × ℝ) (z : ℂ) := Circle.exp (c.1*z.re+c.2*z.im)
  have hc c : Continuous (F c) := Circle.exp.continuous.comp
    ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
  have he := dense_complexAlg.equalizer (hc a) (hc b) (funext fun z => congrArg
    (fun χ : AddChar ComplexAlg Circle => χ z) hab)
  refine Prod.ext (linear_phase_injective (fun t => ?_)) (linear_phase_injective (fun t => ?_))
  · simpa [F] using congrFun he (t:ℂ)
  · simpa [F,Complex.mul_re,Complex.mul_im] using congrFun he ((t:ℂ)*Complex.I)
theorem ordinary_eq_phase_range :
    (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set (AddChar ComplexAlg Circle)) =
      Set.range phaseChar := by
  ext χ
  constructor
  · intro h
    obtain ⟨a,b,hab⟩ := algebraic_ordinary_frequency χ h
    exact ⟨(a,b),DFunLike.ext _ _ (fun z => (hab z).symm)⟩
  · rintro ⟨a,rfl⟩
    change Continuous (fun z : ComplexAlg => Circle.exp (a.1*(z:ℂ).re+a.2*(z:ℂ).im))
    exact Circle.exp.continuous.comp ((continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).add
      (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)))
theorem phaseChar_measurableEmbedding : MeasurableEmbedding phaseChar := by
  have hcf := complexAlg_countable
  have hpc : PolishSpace Circle := (Metric.isClosed_sphere (x:=(0:ℂ)) (ε:=1)).polishSpace
  have hp : PolishSpace (AddChar ComplexAlg Circle) :=
    (eval_closedEmbedding (F:=ComplexAlg) (T:=Circle)).polishSpace
  exact phaseChar_continuous.measurableEmbedding phaseChar_injective
end D706
open ProbabilityTheory MeasureTheory
open scoped ENNReal
namespace D706
section Normalize
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y)
noncomputable def normalizeKernel : Kernel X Y :=
  { toFun := fun x => if κ x Set.univ = 0 then Measure.dirac y₀ else (κ x Set.univ)⁻¹ • κ x
    measurable' := by
      classical
      refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
      have hz : MeasurableSet {x | κ x Set.univ = 0} :=
        measurableSet_eq_fun (κ.measurable_coe MeasurableSet.univ) measurable_const
      have he : (fun x => (if κ x Set.univ = 0 then Measure.dirac y₀
          else (κ x Set.univ)⁻¹ • κ x) s) =
          fun x => if κ x Set.univ = 0 then Measure.dirac y₀ s
          else (κ x Set.univ)⁻¹ * κ x s := by
        funext x
        split_ifs <;> simp [Measure.smul_apply, smul_eq_mul]
      rw [he]
      exact Measurable.ite hz measurable_const
        ((κ.measurable_coe MeasurableSet.univ).inv.mul (κ.measurable_coe hs)) }
omit [IsFiniteKernel κ] in
theorem normalizeKernel_apply (x : X) :
    normalizeKernel κ y₀ x =
      if κ x Set.univ = 0 then Measure.dirac y₀ else (κ x Set.univ)⁻¹ • κ x := rfl
instance normalizeKernel_markov : IsMarkovKernel (normalizeKernel κ y₀) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [normalizeKernel_apply]
  split_ifs with h
  · exact measure_univ
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top (κ x) _)]
end Normalize
end D706
namespace D706
open ProbabilityTheory MeasureTheory
open scoped ENNReal
local instance : Countable ComplexAlg := complexAlg_countable
abbrev DAlg := AddChar ComplexAlg Circle
noncomputable def frequency (χ : DAlg) : ℂ :=
  let v := phaseChar_measurableEmbedding.invFun χ
  (v.1:ℂ)+Complex.I*(v.2:ℂ)
theorem frequency_measurable : Measurable frequency :=
  ((Complex.continuous_ofReal.comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).measurable.comp
      phaseChar_measurableEmbedding.measurable_invFun
noncomputable def phaseComplex (z : ℂ) : DAlg := phaseChar (z.re,z.im)
theorem phase_frequency (χ : DAlg) (hχ : χ ∈ ordinary) :
    phaseComplex (frequency χ) = χ := by
  change χ ∈ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) at hχ
  rw [ordinary_eq_phase_range] at hχ
  obtain ⟨p,rfl⟩ := hχ
  unfold phaseComplex frequency
  rw [phaseChar_measurableEmbedding.leftInverse_invFun]
  simp [Complex.mul_re,Complex.mul_im]
section CosetKernels
variable {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg) [IsMarkovKernel κ]
set_option maxHeartbeats 2000000 in
theorem measurable_param_difference :
    Measurable (fun p : (X × DAlg) × DAlg => p.2-p.1.2) := by
  have hh : Measurable (fun p : DAlg × DAlg => p.1-p.2) :=
    (continuous_difference (F:=ComplexAlg) (T:=Circle)).measurable
  have hp : Measurable (fun p : (X × DAlg) × DAlg => (p.2,p.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact hh.comp hp
noncomputable def cosetDifferenceKernel : Kernel (X × DAlg) DAlg :=
  Kernel.map (Kernel.id ×ₖ κ.comap Prod.fst measurable_fst) (fun p => p.2-p.1.2)
theorem cosetDifferenceKernel_apply (x : X) (z : DAlg) :
    cosetDifferenceKernel κ (x,z) = (κ x).map (fun d => d-z) := by
  ext s hs
  rw [cosetDifferenceKernel, Kernel.map_apply' _ measurable_param_difference _ hs,
    Kernel.id_prod_apply' _ _ (measurable_param_difference hs), Kernel.comap_apply,
    Measure.map_apply (continuous_sub_const z).measurable hs]
  rfl
noncomputable def cosetFrequencyKernel : Kernel (X × DAlg) ℂ :=
  Kernel.map ((cosetDifferenceKernel κ).restrict
    (measurable_ordinary (F:=ComplexAlg) (T:=Circle))) frequency
theorem cosetFrequencyKernel_apply (x : X) (z : DAlg) :
    cosetFrequencyKernel κ (x,z) =
      (((κ x).map (fun d => d-z)).restrict
        (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)).map frequency := by
  rw [cosetFrequencyKernel, Kernel.map_apply _ frequency_measurable,Kernel.restrict_apply,
    cosetDifferenceKernel_apply]
instance cosetDifferenceKernel_markov : IsMarkovKernel (cosetDifferenceKernel κ) :=
  Kernel.IsMarkovKernel.map _ measurable_param_difference
instance cosetFrequencyKernel_finite : IsFiniteKernel (cosetFrequencyKernel κ) := by
  unfold cosetFrequencyKernel
  infer_instance
noncomputable def cosetNormalized : Kernel (X × DAlg) ℂ :=
  normalizeKernel (cosetFrequencyKernel κ) 0
instance cosetNormalized_markov : IsMarkovKernel (cosetNormalized κ) :=
  normalizeKernel_markov _ _
end CosetKernels
theorem phaseComplex_injective : Function.Injective phaseComplex := by
  intro u v h
  have he := phaseChar_injective h
  apply Complex.ext
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he
theorem phaseComplex_add (u v : ℂ) : phaseComplex (u+v) = phaseComplex u + phaseComplex v := by
  apply DFunLike.ext
  intro z
  change Circle.exp (((u+v).re*(z:ℂ).re+(u+v).im*(z:ℂ).im)) =
    Circle.exp (u.re*(z:ℂ).re+u.im*(z:ℂ).im) *
      Circle.exp (v.re*(z:ℂ).re+v.im*(z:ℂ).im)
  rw [← Circle.exp_add]
  congr 1
  simp only [Complex.add_re,Complex.add_im]
  ring
theorem phaseComplex_sub (u v : ℂ) : phaseComplex (u-v) = phaseComplex u - phaseComplex v := by
  have h := phaseComplex_add (u-v) v
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm
theorem phaseComplex_mem (w : ℂ) : phaseComplex w ∈ ordinary := by
  change phaseComplex w ∈ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)
  rw [ordinary_eq_phase_range]
  exact ⟨(w.re,w.im),rfl⟩
theorem frequency_shift (χ : DAlg) (hχ : χ ∈ ordinary) (w : ℂ) :
    frequency (χ-phaseComplex w) = frequency χ - w := by
  have hh : χ-phaseComplex w ∈ ordinary := Submodule.sub_mem _ hχ (phaseComplex_mem w)
  apply phaseComplex_injective
  rw [phase_frequency _ hh, phaseComplex_sub, phase_frequency _ hχ]
theorem cosetFrequencyKernel_shift {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) (z : DAlg) (w : ℂ) :
    cosetFrequencyKernel κ (x,z+phaseComplex w) =
      (cosetFrequencyKernel κ (x,z)).map (fun v => v-w) := by
  let C := (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)
  have hc : MeasurableSet C := measurable_ordinary
  have hs : Measurable (fun v : ℂ => v-w) := (continuous_id.sub continuous_const).measurable
  rw [cosetFrequencyKernel_apply,cosetFrequencyKernel_apply,Measure.map_map hs frequency_measurable]
  ext A hA
  rw [Measure.map_apply frequency_measurable hA,
    Measure.map_apply (hs.comp frequency_measurable) hA,
    Measure.restrict_apply (frequency_measurable hA),
    Measure.restrict_apply ((hs.comp frequency_measurable) hA),
    Measure.map_apply (continuous_sub_const _).measurable ((frequency_measurable hA).inter hc),
    Measure.map_apply (continuous_sub_const _).measurable (((hs.comp frequency_measurable) hA).inter hc)]
  congr 1
  ext d
  change (frequency (d-(z+phaseComplex w)) ∈ A ∧ d-(z+phaseComplex w) ∈ ordinary) ↔
    (frequency (d-z)-w ∈ A ∧ d-z ∈ ordinary)
  rw [sub_add_eq_sub_sub]
  have h3 : d-z-phaseComplex w ∈ ordinary ↔ d-z ∈ ordinary :=
    Submodule.sub_mem_iff_left _ (phaseComplex_mem w)
  rw [h3]
  exact and_congr_left_iff.mpr (fun h => by rw [frequency_shift _ h])
end D706
open MeasureTheory
open scoped ENNReal
namespace D706
section Center
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def lift1 (x : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x,1)
noncomputable def centered_norm (x : E) : ℝ := ‖lift1 x‖
omit [InnerProductSpace ℝ E] in
theorem lift1_diff (x y : E) : ‖lift1 x-lift1 y‖ = ‖x-y‖ := by
  rw [lift1,lift1, ← WithLp.toLp_sub]
  simpa only [Prod.mk_sub_mk, sub_self] using WithLp.norm_toLp_fst 2 E ℝ (x-y)
omit [InnerProductSpace ℝ E] in
theorem centered_norm_diff (x y : E) : |centered_norm x-centered_norm y| ≤ ‖x-y‖ := by
  rw [centered_norm,centered_norm, ← lift1_diff]
  exact abs_norm_sub_norm_le _ _
omit [InnerProductSpace ℝ E] in
theorem centered_norm_continuous : Continuous (centered_norm : E → ℝ) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa [Real.dist_eq, dist_eq_norm] using centered_norm_diff x y
theorem lift1_same_ray {x y : E} (h : SameRay ℝ (lift1 x) (lift1 y)) : x = y := by
  have hh := h.norm_smul_eq
  have hnorm := congrArg (fun z : WithLp 2 (E × ℝ) => (WithLp.ofLp z).2) hh
  change ‖lift1 x‖ * (1:ℝ) = ‖lift1 y‖ * (1:ℝ) at hnorm
  simp only [mul_one] at hnorm
  have he := (sameRay_iff_of_norm_eq hnorm).mp h
  exact congrArg (fun z : WithLp 2 (E × ℝ) => (WithLp.ofLp z).1) he
theorem lift1_no_ray_scaled {x y : E} (h : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ SameRay ℝ (a • lift1 x) (b • lift1 y) := by
  intro hh
  have hx : lift1 x ≠ 0 := by
    intro he
    have H := congrArg (fun z : WithLp 2 (E × ℝ) => (WithLp.ofLp z).2) he
    change (1:ℝ)=0 at H
    norm_num at H
  have hy : lift1 y ≠ 0 := by
    intro he
    have H := congrArg (fun z : WithLp 2 (E × ℝ) => (WithLp.ofLp z).2) he
    change (1:ℝ)=0 at H
    norm_num at H
  exact h (lift1_same_ray
    (((SameRay.sameRay_pos_smul_right _ ha).trans hh (fun hn => (smul_ne_zero ha.ne' hx hn).elim)).trans
      (SameRay.sameRay_pos_smul_left _ hb) (fun hn => (smul_ne_zero hb.ne' hy hn).elim)))
theorem centered_norm_strict (x y : E) (h : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) :
    centered_norm (a • x+b • y) < a*centered_norm x+b*centered_norm y := by
  have he : lift1 (a • x+b • y) = a • lift1 x + b • lift1 y := by
    apply WithLp.ofLp_injective
    change (a • x+b • y,(1:ℝ)) = (a • x+b • y,a*1+b*1)
    rw [mul_one,mul_one,hab]
  rw [centered_norm,he]
  calc
    _ < ‖a • lift1 x‖+‖b • lift1 y‖ :=
      norm_add_lt_of_not_sameRay (lift1_no_ray_scaled h ha hb)
    _ = _ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le]; rfl
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
noncomputable def centerIntegrand (x s : E) : ℝ := centered_norm (s-x) - centered_norm x
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centered_norm_neg (x : E) : centered_norm (-x) = centered_norm x := by
  simp [centered_norm,lift1,WithLp.prod_norm_eq_of_L2]
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centerIntegrand_abs_le (x s : E) : |centerIntegrand x s| ≤ ‖s‖ := by
  unfold centerIntegrand
  rw [← centered_norm_neg x]
  simpa using centered_norm_diff (s-x) (-x)
omit [InnerProductSpace ℝ E] in
theorem centerIntegrand_integrable (s : E) : Integrable (fun x => centerIntegrand x s) μ := by
  apply Integrable.mono' (integrable_const ‖s‖)
  · unfold centerIntegrand
    exact ((centered_norm_continuous.comp (continuous_const.sub continuous_id)).sub
      centered_norm_continuous).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using centerIntegrand_abs_le x s)
noncomputable def centerObjective (s : E) : ℝ := ∫ x, centerIntegrand x s ∂μ
omit [InnerProductSpace ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem centerObjective_zero : centerObjective μ (0:E) = 0 := by
  simp [centerObjective, centerIntegrand, centered_norm_neg]
omit [InnerProductSpace ℝ E] in
theorem centerObjective_diff [IsProbabilityMeasure μ] (s t : E) :
    |centerObjective μ s - centerObjective μ t| ≤ ‖s-t‖ := by
  let f (x : E) := centerIntegrand x s - centerIntegrand x t
  have hf : Integrable f μ :=
    (centerIntegrand_integrable μ s).sub (centerIntegrand_integrable μ t)
  have he (x : E) : f x = centered_norm (s-x) - centered_norm (t-x) := by
    simp [f,centerIntegrand]
  have hb (x : E) : ‖f x‖ ≤ ‖s-t‖ := by
    rw [he, Real.norm_eq_abs]
    simpa [sub_sub_sub_cancel_right] using centered_norm_diff (s-x) (t-x)
  have hi := integral_mono hf.norm (integrable_const ‖s-t‖) hb
  calc
    _ = ‖∫ x, f x ∂μ‖ := by
      rw [integral_sub (centerIntegrand_integrable μ s) (centerIntegrand_integrable μ t),
        Real.norm_eq_abs]
      rfl
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by simpa [measureReal_def] using hi
omit [InnerProductSpace ℝ E] in
theorem centerObjective_continuous [IsProbabilityMeasure μ] :
    Continuous (centerObjective μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  simpa [Real.dist_eq, dist_eq_norm] using centerObjective_diff μ s t
theorem centerObjective_strict [IsProbabilityMeasure μ] {s t : E} (h : s ≠ t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    centerObjective μ (a • s + b • t) <
      a * centerObjective μ s + b * centerObjective μ t := by
  let f (x : E) := a * centerIntegrand x s + b * centerIntegrand x t -
    centerIntegrand x (a • s+b • t)
  have hf : Integrable f μ :=
    (((centerIntegrand_integrable μ s).const_mul a).add
      ((centerIntegrand_integrable μ t).const_mul b)).sub (centerIntegrand_integrable μ _)
  have hpos (x : E) : 0 < f x := by
    have hh := centered_norm_strict (s-x) (t-x) (sub_left_injective (b:=x).ne h) ha hb hab
    dsimp [f,centerIntegrand]
    have he : a • (s-x) + b • (t-x) = a • s + b • t - x := by
      rw [smul_sub,smul_sub]
      calc _ = a • s+b • t-(a+b) • x := by rw [add_smul]; abel
           _ = _ := by rw [hab,one_smul]
    rw [he] at hh
    have hc := congrArg (fun z : ℝ => z*centered_norm x) hab
    rw [add_mul,one_mul] at hc
    linarith
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall (fun x => (hpos x).ne')
  have hi : 0 < ∫ x, f x ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hf).2 (by simp [hs])
  have hiEq := integral_sub (((centerIntegrand_integrable μ s).const_mul a).add
      ((centerIntegrand_integrable μ t).const_mul b)) (centerIntegrand_integrable μ (a • s+b • t))
  have hiEq' : (∫ x, f x ∂μ) =
      (∫ x, a * centerIntegrand x s + b * centerIntegrand x t ∂μ) -
      centerObjective μ (a • s+b • t) := by
    exact hiEq
  rw [hiEq'] at hi
  rw [integral_add ((centerIntegrand_integrable μ s).const_mul a)
    ((centerIntegrand_integrable μ t).const_mul b), integral_const_mul, integral_const_mul] at hi
  exact sub_pos.mp hi
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centerIntegrand_lower (x s : E) : ‖s‖-2*centered_norm x ≤ centerIntegrand x s := by
  unfold centerIntegrand
  have hd := norm_sub_le (lift1 (s-x)) (lift1 (-x))
  rw [lift1_diff, sub_neg_eq_add, sub_add_cancel] at hd
  rw [← centered_norm, ← centered_norm, centered_norm_neg] at hd
  linarith
omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem center_mass_ball [IsProbabilityMeasure μ] :
    ∃ r : ℕ, (3/4:ℝ) ≤ μ.real {x | centered_norm x ≤ r} := by
  let A (r : ℕ) : Set E := {x | centered_norm x ≤ r}
  have hA : Monotone A := by
    intro m n hm x hx
    change centered_norm x ≤ (m:ℝ) at hx
    change centered_norm x ≤ (n:ℝ)
    exact hx.trans (by exact_mod_cast hm)
  have he : (⋃ r, A r) = Set.univ := by
    refine Set.eq_univ_of_forall (fun x => ?_)
    obtain ⟨r,hr⟩ := exists_nat_gt (centered_norm x)
    exact Set.mem_iUnion.mpr ⟨r,hr.le⟩
  have H := hA.measure_iUnion (μ:=μ)
  rw [he,measure_univ] at H
  have ht : (3/4:ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by simp)]
    norm_num
  have ht' : (3/4:ℝ≥0∞) < ⨆ r, μ (A r) := H ▸ ht
  obtain ⟨r,hr⟩ := lt_iSup_iff.mp ht'
  refine ⟨r,?_⟩
  have hh := ENNReal.toReal_mono (measure_ne_top μ _) hr.le
  simpa [measureReal_def,A,ENNReal.toReal_div] using hh
omit [InnerProductSpace ℝ E] in
theorem centerObjective_coercive [IsProbabilityMeasure μ] :
    ∃ r : ℕ, ∀ s : E, ‖s‖/2 - 2*r ≤ centerObjective μ s := by
  obtain ⟨r,h⟩ := center_mass_ball μ
  let A : Set E := {x | centered_norm x ≤ r}
  let α := μ.real A
  have hα : (3/4:ℝ) ≤ α := h
  have hmA : MeasurableSet A := isClosed_le centered_norm_continuous continuous_const |>.measurableSet
  have hu : α ≤ 1 := by
    simpa [α, measureReal_def] using (measureReal_mono (μ:=μ) (Set.subset_univ A))
  refine ⟨r, fun s => ?_⟩
  let f (x : E) := A.indicator (fun _ => 2*‖s‖-2*(r:ℝ)) x + (-‖s‖)
  have hf : Integrable f μ :=
    ((integrable_const _).indicator hmA).add (integrable_const _)
  have hineq (x : E) : f x ≤ centerIntegrand x s := by
    by_cases hx : x ∈ A
    · have h₁ := centerIntegrand_lower x s
      have h₂ : centered_norm x ≤ r := hx
      simp only [f, Set.indicator_of_mem hx]
      linarith
    · have h₁ := neg_le_of_abs_le (centerIntegrand_abs_le x s)
      simpa only [f, Set.indicator_of_notMem hx, zero_add] using h₁
  have hi := integral_mono hf (centerIntegrand_integrable μ s) hineq
  have hEq : (∫ x, f x ∂μ) = α*(2*‖s‖-2*(r:ℝ))-‖s‖ := by
    dsimp [f]
    rw [integral_add ((integrable_const _).indicator hmA) (integrable_const _),
      integral_indicator_const _ hmA, integral_const]
    simp [α,measureReal_def,smul_eq_mul,sub_eq_add_neg]
  rw [hEq] at hi
  change _ ≤ centerObjective μ s at hi
  have hA := mul_nonneg (show 0 ≤ α - 3/4 by linarith) (norm_nonneg s)
  have hB := mul_nonneg (show 0 ≤ 1-α by linarith) (show (0:ℝ) ≤ r by positivity)
  exact (show ‖s‖/2-2*(r:ℝ) ≤ α*(2*‖s‖-2*(r:ℝ))-‖s‖ by nlinarith).trans hi
theorem center_exists_unique [IsProbabilityMeasure μ] [ProperSpace E] :
    ∃! z : E, ∀ s : E, centerObjective μ z ≤ centerObjective μ s := by
  obtain ⟨r,hr⟩ := centerObjective_coercive μ
  let B := Metric.closedBall (0:E) (4*(r:ℝ)+1)
  have h0 : (0:E) ∈ B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0:E) (4*(r:ℝ)+1)).exists_isMinOn
    ⟨0,h0⟩ (centerObjective_continuous μ).continuousOn
  have hmin' (s : E) : centerObjective μ z ≤ centerObjective μ s := by
    by_cases hs : s ∈ B
    · exact hmin hs
    · have hlow : 4*(r:ℝ)+1 < ‖s‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hs
      have hpos : 0 < centerObjective μ s := by linarith [hr s]
      have h : centerObjective μ z ≤ 0 := (hmin h0).trans_eq (centerObjective_zero μ)
      exact h.trans hpos.le
  refine ⟨z,hmin', fun y hy => ?_⟩
  by_contra hn
  have H := centerObjective_strict μ hn (show 0 < (1/2:ℝ) by norm_num)
    (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  have he := le_antisymm (hy z) (hmin' y)
  rw [he] at H
  have hlim := hmin' ((1/2:ℝ) • y + (1/2:ℝ) • z)
  linarith
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centerIntegrand_translate (x s a : E) :
    centerIntegrand (x+a) (s+a) = centerIntegrand x s - centerIntegrand x (-a) := by
  unfold centerIntegrand
  rw [show s+a-(x+a)=s-x by abel,
    show -a-x=-(x+a) by abel, centered_norm_neg (x+a)]
  ring
omit [InnerProductSpace ℝ E] in
theorem centerObjective_translate [IsProbabilityMeasure μ] (a s : E) :
    centerObjective (μ.map (fun x : E => x+a)) (s+a) =
      centerObjective μ s - centerObjective μ (-a) := by
  have ha : Continuous (fun x : E => x+a) := continuous_id.add continuous_const
  have hm : AEMeasurable (fun x : E => x+a) μ := ha.measurable.aemeasurable
  simp only [centerObjective]
  rw [integral_map hm (centerIntegrand_integrable _ _).aestronglyMeasurable]
  have h : (fun x => centerIntegrand (x+a) (s+a)) =
      (fun x => centerIntegrand x s - centerIntegrand x (-a)) :=
    funext (fun x => centerIntegrand_translate x s a)
  change (∫ x, centerIntegrand (x+a) (s+a) ∂μ) = _
  rw [h, integral_sub (centerIntegrand_integrable μ s) (centerIntegrand_integrable μ (-a))]
theorem centerObjective_rotate [IsProbabilityMeasure μ]
    (T : E ≃ₗᵢ[ℝ] E) (s : E) :
    centerObjective (μ.map T) (T s) = centerObjective μ s := by
  have hm : AEMeasurable T μ := T.continuous.measurable.aemeasurable
  simp only [centerObjective]
  rw [integral_map hm (centerIntegrand_integrable _ _).aestronglyMeasurable]
  congr 1
  funext x
  have hn (x : E) : centered_norm (T x) = centered_norm x := by
    simp [centered_norm,lift1,WithLp.prod_norm_eq_of_L2,T.norm_map]
  simp [centerIntegrand, ← map_sub, hn]
noncomputable def lawCenter [IsProbabilityMeasure μ] [ProperSpace E] : E :=
  Classical.choose (center_exists_unique μ)
theorem lawCenter_min [IsProbabilityMeasure μ] [ProperSpace E] (s : E) :
    centerObjective μ (lawCenter μ) ≤ centerObjective μ s :=
  (Classical.choose_spec (center_exists_unique μ)).1 s
theorem lawCenter_unique [IsProbabilityMeasure μ] [ProperSpace E] (y : E)
    (hy : ∀ s, centerObjective μ y ≤ centerObjective μ s) :
    y = lawCenter μ := (Classical.choose_spec (center_exists_unique μ)).2 y hy
theorem lawCenter_levelSet_compact [IsProbabilityMeasure μ] [ProperSpace E] (r : ℝ) :
    IsCompact {y : E | centerObjective μ y ≤ r} := by
  obtain ⟨N,hN⟩ := centerObjective_coercive μ
  have hc : IsClosed {y : E | centerObjective μ y ≤ r} :=
    isClosed_le (centerObjective_continuous μ) continuous_const
  have hb : {y : E | centerObjective μ y ≤ r} ⊆ Metric.closedBall 0 (2*(r+2*N)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    change centerObjective μ x ≤ r at hx
    linarith [hN x]
  exact (isCompact_closedBall _ _).of_isClosed_subset hc hb
end Center
end D706
open Filter Set
open scoped Topology
namespace D706
theorem measurable_unique_minimizer {X E : Type*} [MeasurableSpace X] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ → E) (hd : DenseRange d)
    (f : X → E → ℝ) (hf : ∀ x, Continuous (f x))
    (hm : ∀ y, Measurable (fun x => f x y)) (z : X → E)
    (hmin : ∀ x y, f x (z x) ≤ f x y)
    (huniq : ∀ x y, f x y = f x (z x) → y = z x)
    (hc : ∀ x, IsCompact {y : E | f x y ≤ f x (z x)+1}) :
    Measurable z := by
  classical
  let v (x : X) := ⨅ j, f x (d j)
  have hv : Measurable v := Measurable.iInf (fun j => hm (d j))
  have hv_eq (x : X) : v x = f x (z x) := by
    have H : BddBelow (Set.range (fun j => f x (d j))) :=
      ⟨f x (z x), fun y hy => by
        obtain ⟨j,hj⟩ := hy
        rw [← hj]
        exact hmin x (d j)⟩
    refine le_antisymm ?_ (le_ciInf (fun j => hmin x (d j)))
    have hh : Set.range d ⊆ {y : E | v x ≤ f x y} := by
      rintro _ ⟨j,rfl⟩
      exact ciInf_le H j
    exact closure_minimal hh (isClosed_le continuous_const (hf x)) (hd (z x))
  let error (n : ℕ) := 1/(n+1 : ℝ)
  have hErr (n : ℕ) : 0 < error n := by dsimp [error]; positivity
  have he1 (n : ℕ) : error n ≤ 1 := by
    dsimp [error]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have htErr : Tendsto error atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hExists (n : ℕ) (x : X) : ∃ i : ℕ, f x (d i) < v x + error n :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (hErr n))
  let u (n : ℕ) (x : X) := d (Nat.find (hExists n x))
  have hu (n : ℕ) : Measurable (u n) :=
    (measurable_of_countable d).comp
      (measurable_find (hExists n) (fun i => measurableSet_lt (hm (d i)) (hv.add measurable_const)))
  have hb (n : ℕ) (x : X) : f x (u n x) < f x (z x) + error n := by
    simpa only [u,hv_eq] using Nat.find_spec (hExists n x)
  refine measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr (fun x => ?_))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := {y : E | f x y ≤ f x (z x)+1} ∩ (Metric.ball (z x) ε)ᶜ
  have hK : IsCompact K := (hc x).inter_right (Metric.isOpen_ball.isClosed_compl)
  by_cases hn : K.Nonempty
  · obtain ⟨y,hy,hymin⟩ := hK.exists_isMinOn hn (hf x).continuousOn
    have hy' : z x ≠ y := by
      intro h
      exact hy.2 (h ▸ Metric.mem_ball_self hε)
    have hgap : 0 < f x y - f x (z x) := by
      apply sub_pos.mpr
      exact lt_of_le_of_ne (hmin x y) (fun he => hy' (huniq x y he.symm).symm)
    have hevent := htErr.eventually (Iio_mem_nhds hgap)
    filter_upwards [hevent] with n he
    by_contra hn'
    have hz : u n x ∈ K :=
      ⟨(hb n x).le.trans (add_le_add_right (he1 n) _), hn'⟩
    have hlo : f x y ≤ f x (u n x) := hymin hz
    have hhi := hb n x
    linarith
  · exact Eventually.of_forall (fun n => by
      by_contra hn'
      exact hn ⟨u n x,(hb n x).le.trans (add_le_add_right (he1 n) _),hn'⟩)
end D706
namespace D706
open ProbabilityTheory
theorem lawCenter_kernel_measurable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel X E) [IsMarkovKernel κ] (d : ℕ → E) (hd : DenseRange d) :
    Measurable (fun x => lawCenter (κ x)) := by
  refine measurable_unique_minimizer d hd (fun x => centerObjective (κ x))
    (fun x => centerObjective_continuous (κ x)) (fun s => ?_) (fun x => lawCenter (κ x))
    (fun x => lawCenter_min (κ x)) (fun x y hy => ?_) (fun x => lawCenter_levelSet_compact (κ x) _)
  · have hcont : Continuous (fun x : E => centerIntegrand x s) :=
      (centered_norm_continuous.comp (continuous_const.sub continuous_id)).sub
        centered_norm_continuous
    exact hcont.stronglyMeasurable.integral_kernel.measurable
  · exact lawCenter_unique (κ x) y (fun s => hy.trans_le (lawCenter_min (κ x) s))
end D706
namespace D706
open ProbabilityTheory MeasureTheory
open scoped ENNReal
local instance : Countable ComplexAlg := complexAlg_countable
theorem lawCenter_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : E) (hν : ν = μ.map (fun x => x+a)) :
    lawCenter ν = lawCenter μ + a := by
  apply (lawCenter_unique ν _ (fun s => ?_)).symm
  have he : s = (s-a)+a := (sub_add_cancel _ _).symm
  nth_rw 1 [he]
  rw [hν, centerObjective_translate, centerObjective_translate]
  exact sub_le_sub_right (lawCenter_min μ _) _
theorem cosetNormalized_shift {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) (z : DAlg) (w : ℂ)
    (h : cosetFrequencyKernel κ (x,z) Set.univ ≠ 0) :
    cosetNormalized κ (x,z+phaseComplex w) =
      (cosetNormalized κ (x,z)).map (fun v => v-w) := by
  have hm : Measurable (fun v : ℂ => v-w) := (continuous_id.sub continuous_const).measurable
  simp only [cosetNormalized, normalizeKernel_apply,cosetFrequencyKernel_shift,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, if_neg h]
  rw [Measure.map_smul]
noncomputable def cosetCenter {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (xz : X × DAlg) : DAlg :=
  xz.2+phaseComplex (lawCenter (cosetNormalized κ xz))
set_option maxHeartbeats 1500000 in
theorem cosetCenter_measurable {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (d : ℕ → ℂ) (hd : DenseRange d) :
    Measurable (cosetCenter κ) := by
  have hf : Continuous phaseComplex :=
    phaseChar_continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  have hc : Continuous (fun p : DAlg × DAlg => p.1 + p.2) := by
    apply continuous_induced_rng.2
    exact continuous_pi (fun x =>
      ((continuous_eval x).comp continuous_fst).mul ((continuous_eval x).comp continuous_snd))
  have hk : Measurable (fun p : X × DAlg => lawCenter (cosetNormalized κ p)) :=
    lawCenter_kernel_measurable (cosetNormalized κ) d hd
  have hh : Measurable (fun p : X × DAlg => phaseComplex (lawCenter (cosetNormalized κ p))) :=
    hf.measurable.comp hk
  exact hc.measurable.comp (measurable_snd.prodMk hh)
theorem cosetCenter_shift {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) (z : DAlg) (w : ℂ)
    (h : cosetFrequencyKernel κ (x,z) Set.univ ≠ 0) :
    cosetCenter κ (x,z+phaseComplex w) = cosetCenter κ (x,z) := by
  have he : cosetNormalized κ (x,z+phaseComplex w) =
      (cosetNormalized κ (x,z)).map (fun v => v+(-w)) := by
    simpa [sub_eq_add_neg] using cosetNormalized_shift κ x z w h
  have hh := lawCenter_translate _ _ (-w) he
  simp only [cosetCenter, hh, ← sub_eq_add_neg, phaseComplex_sub]
  abel
open scoped ComplexConjugate
theorem phaseComplex_scale (a : ComplexAlg) (v : ℂ) :
    a • phaseComplex v = phaseComplex (conj (a:ℂ)*v) := by
  apply DFunLike.ext
  intro z
  rw [smulChar_apply]
  change Circle.exp (v.re*((a:ℂ)*(z:ℂ)).re+v.im*((a:ℂ)*(z:ℂ)).im) =
    Circle.exp ((conj (a:ℂ)*v).re*(z:ℂ).re+(conj (a:ℂ)*v).im*(z:ℂ).im)
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
theorem frequency_scale (a : ComplexAlg) (χ : DAlg) (hχ : χ ∈ ordinary) :
    frequency (a • χ) = conj (a:ℂ)*frequency χ := by
  have hh : a • χ ∈ ordinary := Submodule.smul_mem _ _ hχ
  apply phaseComplex_injective
  rw [phase_frequency _ hh, ← phaseComplex_scale, phase_frequency _ hχ]
noncomputable def freqRotation (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let v : ℂ := conj (a:ℂ)
  have hn : ‖v‖=1 := (Complex.norm_conj _).trans ha
  have hz : v ≠ 0 := by intro h; simpa [h] using hn
  { toLinearEquiv :=
      { toFun := fun x => v*x
        invFun := fun x => v⁻¹*x
        left_inv := fun x => by change v⁻¹*(v*x)=x; rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]
        right_inv := fun x => by change v*(v⁻¹*x)=x; rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
        map_add' := fun x y => by exact mul_add _ _ _
        map_smul' := fun a x => by simp only [Complex.real_smul, RingHom.id_apply]; ring }
    norm_map' := fun x => by change ‖v*x‖=‖x‖; rw [norm_mul,hn,one_mul] }
@[simp] theorem freqRotation_apply (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1) (v : ℂ) :
    freqRotation a ha v = conj (a:ℂ)*v := rfl
theorem cosetFrequencyKernel_rotate {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x y : X) (z : DAlg) (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1)
    (hy : κ y = (κ x).map (fun d => a • d)) :
    cosetFrequencyKernel κ (y,a • z) =
      (cosetFrequencyKernel κ (x,z)).map (freqRotation a ha) := by
  let C := (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)
  have hc : MeasurableSet C := measurable_ordinary
  have hs : Measurable (freqRotation a ha) := (freqRotation a ha).continuous.measurable
  have hsc : Measurable (fun d : DAlg => a • d) :=
    (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) a).measurable
  have hsc' : a ≠ 0 := by intro h; simp [h] at ha
  rw [cosetFrequencyKernel_apply,cosetFrequencyKernel_apply,hy,
    Measure.map_map (continuous_sub_const _).measurable hsc,
    Measure.map_map hs frequency_measurable]
  ext A hA
  rw [Measure.map_apply frequency_measurable hA,
    Measure.map_apply (hs.comp frequency_measurable) hA,
    Measure.restrict_apply (frequency_measurable hA),
    Measure.restrict_apply ((hs.comp frequency_measurable) hA),
    Measure.map_apply ((continuous_sub_const _).measurable.comp hsc)
      ((frequency_measurable hA).inter hc),
    Measure.map_apply (continuous_sub_const _).measurable (((hs.comp frequency_measurable) hA).inter hc)]
  congr 1
  ext d
  change (frequency (a • d - a • z) ∈ A ∧ a • d - a • z ∈ ordinary) ↔
    (freqRotation a ha (frequency (d-z)) ∈ A ∧ d-z ∈ ordinary)
  rw [← smul_sub,Submodule.smul_mem_iff _ hsc']
  exact and_congr_left_iff.mpr (fun h => by rw [frequency_scale _ _ h, freqRotation_apply])
theorem cosetNormalized_rotate {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x y : X) (z : DAlg) (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1)
    (hy : κ y = (κ x).map (fun d => a • d))
    (h : cosetFrequencyKernel κ (x,z) Set.univ ≠ 0) :
    cosetNormalized κ (y,a • z) =
      (cosetNormalized κ (x,z)).map (freqRotation a ha) := by
  have hm := (freqRotation a ha).continuous.measurable
  simp only [cosetNormalized, normalizeKernel_apply,cosetFrequencyKernel_rotate κ x y z a ha hy,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, if_neg h]
  rw [Measure.map_smul]
theorem lawCenter_rotate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : E ≃ₗᵢ[ℝ] E) (hν : ν = μ.map T) :
    lawCenter ν = T (lawCenter μ) := by
  apply (lawCenter_unique ν _ (fun s => ?_)).symm
  obtain ⟨x,rfl⟩ := T.surjective s
  rw [hν, centerObjective_rotate, centerObjective_rotate]
  exact lawCenter_min μ _
theorem cosetCenter_rotate {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x y : X) (z : DAlg) (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1)
    (hy : κ y = (κ x).map (fun d => a • d))
    (h : cosetFrequencyKernel κ (x,z) Set.univ ≠ 0) :
    cosetCenter κ (y,a • z) = a • cosetCenter κ (x,z) := by
  have he := cosetNormalized_rotate κ x y z a ha hy h
  have hh := lawCenter_rotate _ _ (freqRotation a ha) he
  simp only [cosetCenter,hh,smul_add,freqRotation_apply, ← phaseComplex_scale]
end D706
namespace D706
theorem finite_uniform_atoms {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : 0 < c)
    (ha : ∀ᵐ a ∂μ, μ {a} = c) :
    ∃ S : Finset A, μ (↑S : Set A)ᶜ = 0 ∧
      (∀ a ∈ S, μ {a} = c) ∧ (S.card : ℝ≥0∞)*c = 1 := by
  classical
  let B : Set A := {a | μ {a}=c}
  have hB : B.Finite := by
    by_contra hb
    let j := Set.Infinite.natEmbedding B hb
    let U : ℕ → Set A := fun i => { (j i).1 }
    have hDis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
      intro i k hik
      apply Set.disjoint_singleton.mpr
      exact fun he => hik (j.injective (Subtype.ext he))
    have hme (i : ℕ) : MeasurableSet (U i) := measurableSet_singleton _
    have hc' (i : ℕ) : μ (U i) = c := (j i).2
    have H : μ (⋃ i, U i) = ∞ := by
      rw [measure_iUnion hDis hme]
      simp_rw [hc']
      exact ENNReal.tsum_const_eq_top_of_ne_zero hc.ne'
    exact measure_ne_top μ _ H
  let S := hB.toFinset
  have he : (↑S : Set A) = B := hB.coe_toFinset
  have hcS : μ (↑S : Set A)ᶜ = 0 := by
    rw [he]
    exact ae_iff.mp ha
  have hmS : μ (↑S : Set A) = 1 := by
    have H := measure_add_measure_compl (μ:=μ) S.measurableSet
    rwa [hcS,add_zero,measure_univ] at H
  have hp (a : A) (ha : a ∈ S) : μ {a} = c := by
    change a ∈ (↑S : Set A) at ha
    rw [he] at ha
    exact ha
  refine ⟨S,hcS,hp,?_⟩
  have H := measure_biUnion_finset (μ:=μ) (s:=S) (f:=fun a => ({a} : Set A))
    (fun a _ b _ hab => Set.disjoint_singleton.mpr hab) (fun a _ => measurableSet_singleton _)
  have he' : (⋃ a ∈ S, ({a} : Set A)) = (↑S : Set A) := by ext a; simp
  rw [he',hmS] at H
  rw [Finset.sum_congr rfl (fun a ha => hp a ha)] at H
  simpa [nsmul_eq_mul] using H.symm
end D706
namespace D706
open MeasureTheory Set ProbabilityTheory
noncomputable def cosetMass {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    (xz : X × DAlg) : ℝ≥0∞ := cosetFrequencyKernel κ xz Set.univ
theorem cosetMass_measurable {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg) :
    Measurable (cosetMass κ) := Kernel.measurable_coe _ MeasurableSet.univ
theorem cosetMass_apply {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg) [IsMarkovKernel κ] (x : X) (z : DAlg) :
    cosetMass κ (x,z) = κ x {d | d-z ∈ ordinary} := by
  letI : Countable ComplexAlg := complexAlg_countable
  rw [cosetMass,cosetFrequencyKernel_apply,Measure.map_apply frequency_measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Measure.map_apply (continuous_sub_const _).measurable measurable_ordinary]
  rfl
theorem cosetMass_rotate {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x y : X) (z : DAlg) (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1)
    (hy : κ y = (κ x).map (fun d => a • d)) :
    cosetMass κ (y,a • z) = cosetMass κ (x,z) := by
  rw [cosetMass,cosetFrequencyKernel_rotate κ x y z a ha hy,
    Measure.map_apply (freqRotation a ha).continuous.measurable MeasurableSet.univ,Set.preimage_univ]
  rfl
theorem cosetCenter_sub_mem {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) (z : DAlg) :
    cosetCenter κ (x,z) - z ∈ ordinary := by
  simpa only [cosetCenter, Prod.snd, add_sub_cancel_left] using phaseComplex_mem
    (lawCenter (cosetNormalized κ (x,z)))
theorem cosetCenter_eq_iff {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) {z d : DAlg} (h : cosetMass κ (x,z) ≠ 0) :
    cosetCenter κ (x,d) = cosetCenter κ (x,z) ↔ d-z ∈ ordinary := by
  constructor
  · intro he
    have H := Submodule.sub_mem (ordinary (F:=ComplexAlg) (T:=Circle))
      (cosetCenter_sub_mem κ x z) (cosetCenter_sub_mem κ x d)
    rw [he] at H
    convert H using 1
    abel
  · intro hd
    change d-z ∈ (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) at hd
    rw [ordinary_eq_phase_range] at hd
    let w := frequency (d-z)
    have hw : phaseComplex w = d-z := phase_frequency (d-z) (by rwa [← ordinary_eq_phase_range] at hd)
    have hh : d=z+phaseComplex w := by rw [hw]; abel
    nth_rw 1 [hh]
    exact cosetCenter_shift κ x z w h
theorem centerLaw_atom_eq_cosetMass {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) (z : DAlg) (hm : cosetMass κ (x,z) ≠ 0) :
    ((κ x).map (fun d => cosetCenter κ (x,d))) {cosetCenter κ (x,z)} = cosetMass κ (x,z) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hc : Measurable (fun d => cosetCenter κ (x,d)) :=
    (cosetCenter_measurable κ s hs).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hc (measurableSet_singleton _),cosetMass_apply]
  congr 1
  ext d
  exact cosetCenter_eq_iff κ x hm
theorem centerLaw_uniform {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    [IsMarkovKernel κ] (x : X) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ᵐ z ∂κ x, cosetMass κ (x,z) = c) :
    let β := (κ x).map (fun d => cosetCenter κ (x,d))
    ∃ B : Finset DAlg, β (↑B : Set DAlg)ᶜ = 0 ∧
      (∀ a ∈ B, β {a} = c) ∧ (B.card : ℝ≥0∞)*c = 1 := by
  intro β
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hf : Measurable (fun d => cosetCenter κ (x,d)) :=
    (cosetCenter_measurable κ s hs).comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure β := Measure.isProbabilityMeasure_map hf.aemeasurable
  apply finite_uniform_atoms β hc
  change ∀ᵐ a ∂(κ x).map (fun d => cosetCenter κ (x,d)), β {a} = c
  rw [ae_map_iff hf.aemeasurable] 
  · filter_upwards [h] with z hz
    exact (centerLaw_atom_eq_cosetMass κ x z (by simpa [hz] using hc.ne')).trans hz
  · letI : Countable ComplexAlg := complexAlg_countable
    apply measurableSet_eq_fun _ measurable_const
    have hdiag : MeasurableSet {p : DAlg × DAlg | p.2=p.1} := by
      let E (q : ComplexAlg) : Set (DAlg × DAlg) := {p | (p.2 q : ℂ) = (p.1 q : ℂ)}
      have he : {p : DAlg × DAlg | p.2=p.1} = ⋂ q, E q := by
        ext p
        simp only [Set.mem_setOf_eq,Set.mem_iInter]
        exact ⟨fun h q => congrArg (fun z : DAlg => (z q : ℂ)) h,
          fun h => DFunLike.ext _ _ (fun q => Subtype.ext (h q))⟩
      rw [he]
      exact MeasurableSet.iInter (fun q => measurableSet_eq_fun
        ((continuous_subtype_val.comp (continuous_eval (T:=Circle) q)).measurable.comp measurable_snd) ((continuous_subtype_val.comp (continuous_eval (T:=Circle) q)).measurable.comp measurable_fst))
    exact measurable_measure_prodMk_left (ν:=β) hdiag
end D706
namespace D706
open MeasureTheory ProbabilityTheory Filter Set Function
theorem actionInvariantFunction_constant {G X E : Type*} [SMul G X]
    [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace.CountablySeparated E] [Nonempty E]
    {μ : Measure X} [ErgodicSMul G X μ] (f : X → E) (hf : Measurable f)
    (hinv : ∀ a : G, ∀ᵐ x ∂μ, f (a • x) = f x) :
    ∃ c, f =ᵐ[μ] Function.const X c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet (fun U hU => ?_)
  apply eventuallyConst_set.mp
  apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G:=G) (hf hU)
  intro a
  exact ((hinv a).mono (fun x hx => by
    change f (a • x) ∈ U ↔ f x ∈ U
    rw [hx])).set_eq
theorem positive_relative_mass_uniform {G X Y : Type*} [SMul G X]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (κ : Kernel Y DAlg) [IsMarkovKernel κ]
    (f : X → Y) (d : X → DAlg) (hf : Measurable f) (hd : Measurable d)
    (r : G → ComplexAlg) (hr : ∀ a, ‖(r a:ℂ)‖=1)
    (hjoint : μ.map (fun x => (f x,d x)) = ν ⊗ₘ κ)
    (hde : ∀ a : G, ∀ᵐ x ∂μ, d (a • x)=r a • d x)
    (hκ : ∀ a : G, ∀ᵐ x ∂μ, κ (f (a • x))=(κ (f x)).map (fun z => r a • z))
    (hpos : 0 < ∫⁻ p, cosetMass κ p ∂(ν ⊗ₘ κ)) :
    ∃ c > (0:ℝ≥0∞), ∀ᵐ y ∂ν, ∀ᵐ z ∂κ y, cosetMass κ (y,z)=c := by
  let F : X → ℝ≥0∞ := fun x => cosetMass κ (f x,d x)
  have hFm : Measurable F := (cosetMass_measurable κ).comp (hf.prodMk hd)
  have hI (a : G) : ∀ᵐ x ∂μ, F (a • x)=F x := by
    filter_upwards [hde a,hκ a] with x hx hx'
    dsimp only [F]
    rw [hx,cosetMass_rotate κ _ _ _ _ (hr a) hx']
  obtain ⟨c,hc⟩ := actionInvariantFunction_constant F hFm hI
  refine ⟨c,?_ ,?_⟩
  · have H : (∫⁻ p, cosetMass κ p ∂(ν ⊗ₘ κ)) = c := by
      rw [← hjoint,lintegral_map (cosetMass_measurable κ) (hf.prodMk hd)]
      change (∫⁻ x, F x ∂μ) = c
      rw [lintegral_congr_ae hc]
      simp
    rw [← H]
    exact hpos
  · apply Measure.ae_ae_of_ae_compProd (p:=fun p => cosetMass κ p = c)
    rw [← hjoint,ae_map_iff (hf.prodMk hd).aemeasurable
      (measurableSet_eq_fun (cosetMass_measurable κ) measurable_const)]
    exact hc
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
noncomputable def centerLaw {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] : Kernel Y DAlg :=
  Kernel.map (Kernel.id ×ₖ κ) (cosetCenter κ)
theorem centerLaw_apply {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] (y : Y) :
    centerLaw κ y = (κ y).map (fun d => cosetCenter κ (y,d)) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hc := cosetCenter_measurable κ s hs
  ext u hu
  rw [centerLaw,Kernel.map_apply' _ hc _ hu,Kernel.id_prod_apply' _ _ (hc hu),
    Measure.map_apply (show Measurable (fun d => cosetCenter κ (y,d)) from
      hc.comp (measurable_const.prodMk measurable_id)) hu]
  rfl
instance centerLaw_markov {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] : IsMarkovKernel (centerLaw κ) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  exact Kernel.IsMarkovKernel.map _ (cosetCenter_measurable κ s hs)
theorem centerLaw_uniform_kernel {Y : Type*} [MeasurableSpace Y] (κ : Kernel Y DAlg)
    [IsMarkovKernel κ] {c : ℝ≥0∞} (hc : 0 < c) (ν : Measure Y)
    (h : ∀ᵐ y ∂ν, ∀ᵐ z ∂κ y, cosetMass κ (y,z)=c) :
    ∀ᵐ y ∂ν, ∃ B : Finset DAlg, (centerLaw κ y) (↑B : Set DAlg)ᶜ = 0 ∧
      (∀ a ∈ B, (centerLaw κ y) {a} = c) ∧ (B.card : ℝ≥0∞)*c = 1 := by
  filter_upwards [h] with y hy
  rw [centerLaw_apply]
  exact centerLaw_uniform κ y hc hy
theorem finiteUniform_measure {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) (B : Finset A) {c : ℝ≥0∞}
    (h : μ (↑B : Set A)ᶜ = 0) (hB : ∀ a ∈ B, μ {a}=c) :
    μ = ∑ a ∈ B, c • Measure.dirac a := by
  classical
  ext U hU
  have hcap : μ (U ∩ ↑B) = μ U := by
    apply measure_congr
    have H := ae_iff.mpr h
    filter_upwards [H] with x hx
    exact propext ⟨fun h₀ => h₀.1, fun h₀ => ⟨h₀,hx⟩⟩
  rw [← hcap]
  have H : (U ∩ ↑B : Set A) = ⋃ a ∈ B.filter (· ∈ U), {a} := by
    ext x; simp [and_comm]
  rw [H,measure_biUnion_finset
    (fun a _ b _ hab => Set.disjoint_singleton.mpr hab) (fun a _ => measurableSet_singleton a),
    Measure.finsetSum_apply]
  calc
    _ = ∑ _a ∈ B.filter (· ∈ U), c := Finset.sum_congr rfl (fun a ha => hB a (Finset.mem_filter.mp ha).1)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      simp [Measure.smul_apply,Measure.dirac_apply' _ hU,smul_eq_mul]
      split_ifs <;> simp_all
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
theorem centerLaw_rotate {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] (x y : Y) (a : ComplexAlg) (ha : ‖(a:ℂ)‖=1)
    (hy : κ y = (κ x).map (fun d => a • d))
    (hpos : ∀ᵐ z ∂κ x, cosetMass κ (x,z) ≠ 0) :
    centerLaw κ y = (centerLaw κ x).map (fun d => a • d) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  have H (w : Y) : Measurable (fun z => cosetCenter κ (w,z)) :=
    (cosetCenter_measurable κ s hs).comp (measurable_const.prodMk measurable_id)
  have hsc : Measurable (fun d : DAlg => a • d) :=
    (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) a).measurable
  rw [centerLaw_apply,centerLaw_apply,hy,Measure.map_map (H y) hsc, Measure.map_map hsc (H x)]
  apply Measure.map_congr
  filter_upwards [hpos] with z hz
  exact cosetCenter_rotate κ x y z a ha hy hz
theorem centerLaw_zero_ordinary {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] (x : Y) :
    (centerLaw κ x) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) =
      κ x (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ℂ
  letI : Countable ComplexAlg := complexAlg_countable
  have hc : Measurable (fun z => cosetCenter κ (x,z)) :=
    (cosetCenter_measurable κ s hs).comp (measurable_const.prodMk measurable_id)
  rw [centerLaw_apply,Measure.map_apply hc measurable_ordinary]
  congr 1
  ext d
  change cosetCenter κ (x,d) ∈ ordinary ↔ d ∈ ordinary
  have H := cosetCenter_sub_mem κ x d
  constructor
  · intro hd
    have H' := Submodule.sub_mem (ordinary (F:=ComplexAlg) (T:=Circle)) hd H
    simpa using H'
  · intro hd
    have H' := Submodule.add_mem (ordinary (F:=ComplexAlg) (T:=Circle)) H hd
    simpa using H'
theorem centerLaw_marginal_wild {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y DAlg) [IsMarkovKernel κ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (hκ : (κ ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0) :
    (centerLaw κ ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0 := by
  letI : Countable ComplexAlg := complexAlg_countable
  rw [Measure.bind_apply measurable_ordinary (centerLaw κ).aemeasurable]
  simp_rw [centerLaw_zero_ordinary]
  exact (Measure.bind_apply measurable_ordinary κ.aemeasurable).symm.trans hκ
end D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
namespace D706
theorem fiber_pushforward {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X A) [IsMarkovKernel κ]
    {f : X×A → B} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (fun p => (p.1,f p)) = μ ⊗ₘ Kernel.map (Kernel.id ×ₖ κ) f := by
  let ψ (p : X×A) := (p.1,f p)
  have hψ : Measurable ψ := measurable_fst.prodMk hf
  let η := Kernel.map (Kernel.id ×ₖ κ) f
  letI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hf
  apply Measure.ext_prod
  intro s t hs ht
  change ((μ ⊗ₘ κ).map ψ) (s ×ˢ t) = (μ ⊗ₘ η) (s ×ˢ t)
  rw [Measure.map_apply hψ (hs.prod ht),Measure.compProd_apply (hψ (hs.prod ht)),
    Measure.compProd_apply_prod hs ht,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    have HP : Prod.mk x ⁻¹' (ψ ⁻¹' (s ×ˢ t)) = Prod.mk x ⁻¹' (f ⁻¹' t) := by
      ext z; simp [ψ,hx]
    rw [HP]
    exact (Kernel.map_apply' _ hf _ ht).trans (Kernel.id_prod_apply' _ _ (hf ht)) |>.symm
  · rw [indicator_of_notMem hx]
    have HP : Prod.mk x ⁻¹' (ψ ⁻¹' (s ×ˢ t)) = ∅ := by ext z; simp [ψ,hx]
    rw [HP,measure_empty]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
noncomputable def factorToKernel {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : FactorTag X) (d : X → DAlg) (_hd : Measurable d) :
    @Kernel X DAlg B.σ inferInstance :=
  @Kernel.map X X B.σ m₀ DAlg _ (condExpKernel μ B.σ) d
instance factorToKernel_markov {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : FactorTag X) (d : X → DAlg) (hd : Measurable d) :
    @IsMarkovKernel X DAlg B.σ _ (factorToKernel μ B d hd) :=
  @Kernel.IsMarkovKernel.map X X B.σ m₀ DAlg _ d (condExpKernel μ B.σ) _ hd
theorem center_factor_joint {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) {d : X → DAlg} (hd : Measurable d) :
    let ν := μ.trim B.le
    let κ := factorToKernel μ B d hd
    let b (x : X) := @cosetCenter X B.σ κ inferInstance (x,d x)
    Measurable b ∧
      @Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,b x)) μ = @Measure.compProd X DAlg B.σ _ ν (@centerLaw X B.σ κ inferInstance) := by
  dsimp only
  let κ := factorToKernel μ B d hd
  letI : @IsMarkovKernel X DAlg B.σ _ κ := factorToKernel_markov μ B d hd
  let ν := μ.trim B.le
  letI : @IsProbabilityMeasure X B.σ ν := ⟨by change (μ.trim B.le) Set.univ = 1; rw [trim_measurableSet_eq B.le MeasurableSet.univ,measure_univ]⟩
  let b (x : X) := @cosetCenter X B.σ κ inferInstance (x,d x)
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hc := @cosetCenter_measurable X B.σ κ inferInstance q hq
  have hj : @Measurable X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) :=
    (measurable_id'' B.le).prodMk hd
  have hb : Measurable b := hc.comp hj
  refine ⟨hb,?_⟩
  have hu : @Measurable (X×DAlg) (X×DAlg) (B.σ.prod inferInstance) (B.σ.prod inferInstance)
      (fun p => (p.1,@cosetCenter X B.σ κ inferInstance p)) :=
    (@measurable_fst X DAlg B.σ _).prodMk hc
  change @Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,b x)) μ =
    @Measure.compProd X DAlg B.σ _ ν (@centerLaw X B.σ κ inferInstance)
  have H := @fiber_pushforward X DAlg DAlg B.σ _ _ ν _ κ _ (@cosetCenter X B.σ κ inferInstance) hc
  change _ = @Measure.compProd X DAlg B.σ _ ν (@centerLaw X B.σ κ inferInstance) at H
  rw [← H]
  have J := factorKernel_map_joint μ B hd
  change _ = @Measure.compProd X DAlg B.σ _ ν κ at J
  rw [← J,Measure.map_map hu hj]
  rfl
theorem center_factor_kernel_ae {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) {d : X → DAlg} (hd : Measurable d) :
    let ν := μ.trim B.le
    let κ := factorToKernel μ B d hd
    let b (x : X) := @cosetCenter X B.σ κ inferInstance (x,d x)
    ∀ᵐ x ∂ν, (@centerLaw X B.σ κ inferInstance) x = (condExpKernel μ B.σ x).map b := by
  dsimp only
  let κ := factorToKernel μ B d hd
  letI : @IsMarkovKernel X DAlg B.σ _ κ := factorToKernel_markov μ B d hd
  let ν := μ.trim B.le
  let b (x : X) := @cosetCenter X B.σ κ inferInstance (x,d x)
  have H := center_factor_joint μ B hd
  have hb : Measurable b := H.1
  have hh := (factorKernel_map_joint μ B hb).symm.trans H.2
  letI : Countable ComplexAlg := complexAlg_countable
  have J := Kernel.ae_eq_of_compProd_eq hh
  filter_upwards [J] with x hx
  rw [← hx,Kernel.map_apply _ hb]
end D706
open Finset
open scoped BigOperators
namespace D706
theorem finite_good_bin {M B m : ℕ} (hM : 20*m^2*B < M)
    (b : Fin M → Fin B) (e : Fin M → ℝ)
    (h0 : ∀ i, 0 ≤ e i) (hs : ∑ i, e i ≤ M/1000) :
    ∃ r : Fin B, ∃ J : Finset (Fin M), 10*m^2 < J.card ∧
      (∀ j ∈ J, b j=r ∧ e j ≤ 1/100) := by
  classical
  let G := univ.filter (fun i => e i ≤ 1/100)
  let N := univ.filter (fun i => ¬ e i ≤ 1/100)
  have hc : G.card+N.card = M := by
    simpa [G,N] using (card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i => e i ≤ 1/100))
  have hN : (N.card:ℝ)/100 ≤ (M:ℝ)/1000 := by
    apply le_trans _ hs
    calc
      _ = ∑ _i ∈ N, (1/100:ℝ) := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ ∑ i ∈ N, e i := Finset.sum_le_sum (fun i hi => (not_le.mp (mem_filter.mp hi).2).le)
      _ ≤ ∑ i, e i := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ N) (fun i _ _ => h0 i)
  have hG : (9:ℝ)*(M:ℝ)/10 ≤ G.card := by
    have H : (G.card:ℝ)+N.card=M := by exact_mod_cast hc
    linarith
  by_contra h
  have H (r : Fin B) : (G.filter (fun i => b i=r)).card ≤ 10*m^2 := by
    apply le_of_not_gt
    intro hl
    apply h
    refine ⟨r,G.filter (fun i => b i=r),hl,?_⟩
    intro i hi
    exact ⟨(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩
  have hcard : G.card ≤ B*(10*m^2) := by
    rw [card_eq_sum_card_fiberwise (f:=b) (t:=univ) (fun _ _ => mem_univ _)]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=univ) (fun r _ => H r)
  have hr : (G.card:ℝ) ≤ (B:ℝ)*(10*(m:ℝ)^2) := by exact_mod_cast hcard
  have hMr : (20:ℝ)*(m:ℝ)^2*(B:ℝ) < M := by exact_mod_cast hM
  nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (show (0:ℝ) ≤ B by positivity)]
end D706
namespace D706
open MeasureTheory Set
open scoped ENNReal
theorem finite_good_bin_matching {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure X) [IsProbabilityMeasure μ] {M B m : ℕ} (hm : 0 < m) (hM : 20*m^2*B < M)
    (b : Fin M → Fin B) (a : Fin M → X → E) (Q : Fin B → X → E)
    (ha : ∀ i, Measurable (a i)) (hQ : ∀ j, Measurable (Q j))
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∑ i, μ.real {x | δ/2 ≤ dist (a i x) (Q (b i) x)} ≤ M/1000) :
    ∃ (K : ℕ) (u : Fin K → Fin M) (j0 : Fin M), Function.Injective u ∧ 10*m^2 < K ∧
      (95:ℝ)/100 ≤ ∫ x, ((Finset.univ.filter (fun i : Fin K => dist (a (u i) x) (a j0 x) < δ)).card:ℝ)/K ∂μ := by
  classical
  let e (i : Fin M) := μ.real {x | δ/2 ≤ dist (a i x) (Q (b i) x)}
  obtain ⟨r,J,hJ,hjr⟩ := finite_good_bin hM b e (fun _ => measureReal_nonneg) hs
  have hn : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0,hj0⟩ := hn
  let K := J.card
  let v : Fin K ≃ J := J.equivFin.symm
  let u (i : Fin K) := (v i).val
  have hu : Function.Injective u := Subtype.val_injective.comp v.injective
  let A (i : Fin K) := {x | dist (a (u i) x) (a j0 x) < δ}
  have hA (i) : MeasurableSet (A i) := measurableSet_lt ((ha _).dist (ha _)) measurable_const
  have herror (i : Fin K) : μ.real (A i)ᶜ ≤ 1/50 := by
    have H : (A i)ᶜ ⊆ {x | δ/2 ≤ dist (a (u i) x) (Q (b (u i)) x)} ∪
        {x | δ/2 ≤ dist (a j0 x) (Q (b j0) x)} := by
      intro x hx
      by_contra! h
      rw [Set.mem_compl_iff] at hx
      apply hx
      change dist (a (u i) x) (a j0 x) < δ
      have hB : b (u i)=b j0 := ((hjr _ (v i).property).1).trans (hjr _ hj0).1.symm
      have hp := dist_triangle (a (u i) x) (Q (b (u i)) x) (a j0 x)
      rw [hB,dist_comm (Q (b j0) x)] at hp
      have h₁ : ¬ δ/2 ≤ dist (a (u i) x) (Q (b (u i)) x) := fun h₁ => h (Or.inl h₁)
      have h₂ : ¬ δ/2 ≤ dist (a j0 x) (Q (b j0) x) := fun h₂ => h (Or.inr h₂)
      linarith [not_le.mp (hB ▸ h₁),not_le.mp h₂]
    have H0 := (measureReal_mono (μ:=μ) H).trans (measureReal_union_le _ _)
    change μ.real (A i)ᶜ ≤ e (u i)+e j0 at H0
    exact H0.trans (by linarith [(hjr (u i) (v i).property).2,(hjr j0 hj0).2])
  have hg (i) : (49:ℝ)/50 ≤ μ.real (A i) := by
    have HH := measureReal_add_measureReal_compl (μ:=μ) (hA i)
    simp only [probReal_univ] at HH
    linarith [herror i]
  refine ⟨K,u,j0,hu,hJ,?_⟩
  let g (i : Fin K) := (A i).indicator (fun _ => (1:ℝ))
  have hg' (i : Fin K) : Integrable (g i) μ := (integrable_const 1).indicator (hA i)
  have he (x : X) : ((Finset.univ.filter (fun i : Fin K => dist (a (u i) x) (a j0 x) < δ)).card:ℝ) =
      ∑ i, g i x := by simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,g,A,Set.indicator_apply,Set.mem_setOf_eq]
  have hK : 0 < (K:ℝ) := by exact_mod_cast (show 0<J.card by omega)
  simp_rw [he,integral_div]
  rw [integral_finset_sum _ (fun i _ => hg' i)]
  apply (le_div_iff₀ hK).mpr
  calc
    _ ≤ (K:ℝ)*(49/50) := by nlinarith
    _ = ∑ _ : Fin K, (49/50:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      simpa [g,integral_indicator (hA i),setIntegral_const,smul_eq_mul] using hg i)
end D706
open Finset
open scoped BigOperators
namespace D706
theorem finite_collision_mass {M m : ℕ} (hm : 0 < m) (hM : 0 < M)
    (S : Finset (Fin M)) (a : Fin M → ℂ) (b : Fin m × Fin m → ℂ)
    (ρ : ℝ) (hnear : ∀ i ∈ S, ∃ j, ‖a i-b j‖ ≤ 2*ρ) :
    (((S.card:ℝ)/(M:ℝ))^2/(m:ℝ)^2) - 1/(M:ℝ) ≤
      (∑ i : Fin M, ∑ j : Fin M,
        if i ≠ j ∧ ‖a i-a j‖ ≤ 4*ρ then (1:ℝ) else 0)/(M:ℝ)^2 := by
  classical
  let c (i : Fin M) : Fin m × Fin m := if h : i ∈ S then (hnear i h).choose else ⟨⟨0,hm⟩,⟨0,hm⟩⟩
  have hc {i : Fin M} (h : i ∈ S) : ‖a i-b (c i)‖ ≤ 2*ρ := by
    simpa [c,h] using (hnear i h).choose_spec
  let N := (S ×ˢ S).filter (fun p => c p.1 = c p.2)
  let F (z : Fin m × Fin m) := S.filter (fun i => c i = z)
  have he (z : Fin m × Fin m) :
      N.filter (fun p => c p.1=z) = F z ×ˢ F z := by
    ext p
    simp only [N,F,mem_filter,mem_product]
    exact ⟨fun ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ => ⟨⟨h1,h4⟩,⟨h2,h3.symm.trans h4⟩⟩,
      fun ⟨⟨h1,h3⟩,⟨h2,h4⟩⟩ => ⟨⟨⟨h1,h2⟩,h3.trans h4.symm⟩,h3⟩⟩
  have hs : S.card = ∑ z : Fin m × Fin m, (F z).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_univ (c i))
  have hN : N.card = ∑ z : Fin m × Fin m, (F z).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (t:=univ) (f:=fun p => c p.1) (fun _ _ => mem_univ _)]
    simp_rw [he,card_product,pow_two]
  have hw : (S.card:ℝ)^2 ≤ (m:ℝ)^2 * (N.card:ℝ) := by
    have H := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun z : Fin m × Fin m => ((F z).card:ℝ))
    have HS : (S.card:ℝ) = ∑ z : Fin m × Fin m, ((F z).card:ℝ) := by exact_mod_cast hs
    have HN : (N.card:ℝ) = ∑ z : Fin m × Fin m, ((F z).card:ℝ)^2 := by exact_mod_cast hN
    rw [← HS,← HN] at H
    simpa [Fintype.card_prod,pow_two] using H
  let D : Finset (Fin M × Fin M) := univ.image (fun i => (i,i))
  let C : Finset (Fin M × Fin M) :=
    univ.filter (fun p => p.1 ≠ p.2 ∧ ‖a p.1-a p.2‖ ≤ 4*ρ)
  have hsub : N ⊆ D ∪ C := by
    intro p hp
    obtain ⟨hh,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hh
    by_cases h : p.1=p.2
    · exact mem_union_left _ (mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl h⟩)
    · apply Finset.mem_union_right _
      refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
      have hh := norm_sub_le (a p.1-b (c p.1)) (a p.2-b (c p.1))
      have ht : ‖a p.2-b (c p.1)‖ ≤ 2*ρ := he.symm ▸ hc hp₂
      rw [sub_sub_sub_cancel_right] at hh
      linarith [hc hp₁]
  have hd : D.card ≤ M := by
    exact (card_image_le).trans (by simp)
  have hle : (N.card:ℝ) ≤ (M:ℝ)+(C.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right hd _)))
  have hce : (C.card:ℝ) = ∑ i : Fin M, ∑ j : Fin M,
      if i ≠ j ∧ ‖a i-a j‖ ≤ 4*ρ then (1:ℝ) else 0 := by
    simp only [C,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Fintype.sum_prod_type]
  rw [← hce]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hXY : (S.card:ℝ)^2 ≤ (m:ℝ)^2 * ((M:ℝ)+(C.card:ℝ)) :=
    hw.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hdiv : ((S.card:ℝ)^2/(m:ℝ)^2) ≤ (M:ℝ)+(C.card:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hXY)
  have hsub : ((S.card:ℝ)^2/(m:ℝ)^2) - (M:ℝ) ≤ C.card :=
    (_root_.sub_le_iff_le_add).mpr (by simpa [add_comm] using hdiv)
  have hp := (div_le_div_iff_of_pos_right (show (0:ℝ)<(M:ℝ)^2 from by positivity)).mpr hsub
  have heq : (((S.card:ℝ)/(M:ℝ))^2/(m:ℝ)^2) - 1/(M:ℝ) =
      (((S.card:ℝ)^2/(m:ℝ)^2) - (M:ℝ))/(M:ℝ)^2 := by
    field_simp
  rwa [heq]
end D706
open MeasureTheory ProbabilityTheory
namespace D706
theorem fiber_collision_contradiction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {M m : ℕ} (hm : 0 < m) (hM : 10*m^2 < M)
    (q : X → ℝ) (p : Fin M → Fin M → X → ℝ)
    (hq : MemLp q 2 μ) (hq2 : Integrable (fun x => q x ^ 2) μ)
    (hp : ∀ i j, Integrable (p i j) μ)
    (hmatch : (95:ℝ)/100 ≤ ∫ x, q x ∂μ)
    (hsmall : ∀ i j, ∫ x, p i j x ∂μ ≤ 1/(4*(m:ℝ)^2))
    (hfiber : ∀ᵐ x ∂μ, q x^2/(m:ℝ)^2 - 1/(M:ℝ) ≤
      (∑ i : Fin M, ∑ j : Fin M, p i j x)/(M:ℝ)^2) :
    False := by
  let r : ℝ := m
  let K : ℝ := M
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hm
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < M by omega)
  have hr2 : 0 < r^2 := by positivity
  have hK2 : 0 < K^2 := by positivity
  have hKm : 10*r^2 < K := by dsimp [r,K]; exact_mod_cast hM
  have hv := variance_nonneg q μ
  rw [variance_eq_sub hq] at hv
  have hqi : (95/100:ℝ)^2 ≤ ∫ x, q x ^ 2 ∂μ :=
    (pow_le_pow_left₀ (by norm_num) hmatch 2).trans (sub_nonneg.mp hv)
  have hsum : ∑ i : Fin M, ∑ j : Fin M, (∫ x, p i j x ∂μ) ≤ K^2 * (1/(4*r^2)) := by
    calc
      _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, (1/(4*r^2)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsmall i j))
      _ = _ := by simp [K,nsmul_eq_mul]; ring
  have hp0 (i : Fin M) : Integrable (fun x => ∑ j : Fin M, p i j x) μ :=
    integrable_finsetSum _ (fun j _ => hp i j)
  have hi := integral_mono_ae
    ((hq2.div_const (r^2)).sub (integrable_const (1/K)))
    ((integrable_finsetSum _ (fun i _ => hp0 i)).div_const (K^2)) hfiber
  change (∫ x, q x^2/r^2 - 1/K ∂μ) ≤
    (∫ x, (∑ i : Fin M, ∑ j : Fin M, p i j x)/K^2 ∂μ) at hi
  rw [integral_sub (hq2.div_const (r^2)) (integrable_const _),
    integral_div, integral_const, integral_div, integral_finsetSum _ (fun i _ => hp0 i)] at hi
  simp_rw [integral_finsetSum _ (fun j _ => hp _ j)] at hi
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hi
  have hup : (∑ i : Fin M, ∑ j : Fin M, (∫ x, p i j x ∂μ))/K^2 ≤
      1/(4*r^2) := (div_le_iff₀ hK2).mpr (by simpa [mul_comm] using hsum)
  have hlow : (95/100:ℝ)^2/r^2 - 1/K ≤ 1/(4*r^2) :=
    (sub_le_sub_right ((div_le_div_iff_of_pos_right hr2).2 hqi) _).trans (hi.trans hup)
  have h10 : 1/K < 1/(10*r^2) := one_div_lt_one_div_of_lt (by positivity) hKm
  have hu : (95/100:ℝ)^2/r^2 - 1/(10*r^2) < 1/(4*r^2) := by linarith
  have hconst : (95/100:ℝ)^2/r^2 - 1/(10*r^2) = ((95/100:ℝ)^2 - 1/10)/r^2 := by ring
  rw [hconst, show (1:ℝ)/(4*r^2) = (1/4:ℝ)/r^2 by ring,
    div_lt_div_iff_of_pos_right hr2] at hu
  norm_num at hu
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
theorem fiber_measurable_collision {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    {M m : ℕ} (hm : 0 < m) (hM : 10*m^2 < M)
    (S : X → Finset (Fin M))
    (hS : ∀ i, MeasurableSet {x | i ∈ S x})
    (a : Z → Fin M → ℂ) (ha : ∀ i, Measurable (fun z => a z i))
    (b : X → Fin m × Fin m → ℂ) (ρ : ℝ)
    (hnear : ∀ᵐ x ∂μ, ∀ᵐ z ∂κ x, ∀ i ∈ S x, ∃ j, ‖a z i-b x j‖ ≤ 2*ρ)
    (hmatch : (95:ℝ)/100 ≤ ∫ x, ((S x).card:ℝ)/(M:ℝ) ∂μ)
    (hsmall : ∀ i j, i ≠ j → ∫ x, (κ x).real {z | ‖a z i-a z j‖ ≤ 4*ρ} ∂μ ≤ 1/(4*(m:ℝ)^2)) :
    False := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  let q (x : X) := ((S x).card:ℝ)/(M:ℝ)
  let E (i j : Fin M) := {z | i ≠ j ∧ ‖a z i-a z j‖ ≤ 4*ρ}
  have hE (i j : Fin M) : MeasurableSet (E i j) :=
    (MeasurableSet.const _).inter (measurableSet_le ((ha i).sub (ha j)).norm measurable_const)
  let p (i j : Fin M) (x : X) := (κ x).real (E i j)
  have hp0 (i j) : Measurable (p i j) := (Kernel.measurable_coe κ (hE i j)).ennreal_toReal
  have hp (i j) : Integrable (p i j) μ :=
    bounded_measurable_integrable _ (hp0 i j) (b:=1) (fun x => by
      change ‖(κ x).real (E i j)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hqc (x : X) : q x = (∑ i : Fin M, if i ∈ S x then (1:ℝ) else 0)/(M:ℝ) := by
    change ((S x).card:ℝ)/(M:ℝ) = _
    congr 1
    have H : S x = Finset.univ.filter (fun i => i ∈ S x) := by ext i; simp
    conv_lhs => rw [H,Finset.card_filter]
    push_cast
    simp
  have hqm : Measurable q := by
    rw [show q = (fun x => (∑ i : Fin M, if i ∈ S x then (1:ℝ) else 0)/(M:ℝ)) from funext hqc]
    exact (Finset.measurable_sum _ (fun i _ => Measurable.ite (hS i) measurable_const measurable_const)).div_const _
  have hq0 (x) : 0 ≤ q x := by dsimp [q]; positivity
  have hq1 (x) : q x ≤ 1 := by
    have H : (S x).card ≤ M := by simpa using Finset.card_le_univ (S x)
    exact (div_le_iff₀ hM').mpr (by simpa using (show ((S x).card:ℝ) ≤ M by exact_mod_cast H))
  have hq : MemLp q 2 μ := MemLp.of_bound hqm.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hq0 x)] using hq1 x))
  have hq2 : Integrable (fun x => q x ^ 2) μ := bounded_measurable_integrable _ (hqm.pow_const 2) (b:=1) (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [hq0 x,hq1 x])
  have hs (i j) : (∫ x, p i j x ∂μ) ≤ 1/(4*(m:ℝ)^2) := by
    by_cases h : i=j
    · simp [p,E,h]
    · simpa [p,E,h] using hsmall i j h
  refine fiber_collision_contradiction μ hm hM q p hq hq2 hp hmatch hs ?_
  filter_upwards [hnear] with x hx
  let v (i j : Fin M) (z : Z) := (E i j).indicator (fun _ => (1:ℝ)) z
  have hv (i j) : Integrable (v i j) (κ x) := (integrable_const 1).indicator (hE i j)
  have HT : ∀ᵐ z ∂κ x, q x^2/(m:ℝ)^2-1/(M:ℝ) ≤
      (∑ i : Fin M, ∑ j : Fin M, v i j z)/(M:ℝ)^2 := by
    filter_upwards [hx] with z hz
    simpa [q,v,E,Set.indicator_apply] using
      finite_collision_mass hm (by omega : 0<M) (S x) (a z) (b x) ρ hz
  have H := integral_mono_ae (integrable_const _) 
    ((integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hv i j))).div_const ((M:ℝ)^2)) HT
  rw [integral_const,probReal_univ,one_smul,integral_div,
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hv i j))] at H
  simp_rw [integral_finset_sum _ (fun j _ => hv _ j),v,integral_indicator (hE _ _),setIntegral_const,smul_eq_mul,mul_one] at H
  exact H
end D706
open scoped ComplexConjugate BigOperators
open Set
namespace D706
def phaseMoment {m : ℕ} (a : Fin m → Circle) (u : Fin 2 →₀ ℕ) : ℂ :=
  ∑ i, u.prod fun n e => (![a i,conj (a i : ℂ)] : Fin 2 → ℂ) n ^ e
theorem phaseMoment_continuous {m : ℕ} (u : Fin 2 →₀ ℕ) :
    Continuous (fun a : Fin m → Circle => phaseMoment a u) := by
  classical
  unfold phaseMoment Finsupp.prod
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_prod
  intro n _
  fin_cases n
  · exact (continuous_subtype_val.comp (continuous_apply i)).pow _
  · exact (Complex.continuous_conj.comp (continuous_subtype_val.comp (continuous_apply i))).pow _
theorem phaseMoment_support {m : ℕ} (a b : Fin m → Circle)
    (h : ∀ u, phaseMoment a u = phaseMoment b u) :
    ∀ i, ∃ j, a i = b j := by
  classical
  let eval (z : Circle) := MvPolynomial.eval (![z,conj (z : ℂ)] : Fin 2 → ℂ)
  have he (P : MvPolynomial (Fin 2) ℂ) : ∑ i, eval (a i) P = ∑ i, eval (b i) P := by
    induction P using MvPolynomial.induction_on' with
    | monomial u c =>
      simp only [eval, MvPolynomial.eval_monomial, ← Finset.mul_sum]
      exact congrArg (c * ·) (h u)
    | add P Q hp hq =>
      simp only [map_add,Finset.sum_add_distrib,hp,hq]
  let P : MvPolynomial (Fin 2) ℂ := ∏ j,
    (MvPolynomial.X 0 - MvPolynomial.C (b j : ℂ)) *
    (MvPolynomial.X 1 - MvPolynomial.C (conj (b j : ℂ)))
  let q (z : Circle) : ℂ := ∏ j, ((z : ℂ)-(b j : ℂ))
  have hP (z : Circle) : eval z P = q z * conj (q z) := by
    simp only [P,q,eval, map_prod, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_sub]
    rw [← Finset.prod_mul_distrib]
  have hb (j : Fin m) : q (b j) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hh : ∑ i, (‖q (a i)‖ ^ 2 : ℝ) = 0 := by
    have H := he P
    simp only [hP,hb, map_zero,zero_mul,Finset.sum_const_zero] at H
    simpa [Complex.mul_conj,Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using congrArg Complex.re H
  intro i
  have H := Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
    (sq_nonneg ‖q (a j)‖)) |>.mp hh i (Finset.mem_univ i)
  have hz : q (a i) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (q (a i))])
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨j,Subtype.ext (sub_eq_zero.mp hj)⟩
theorem finite_moments_locate_phases {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U : Finset (Fin 2 →₀ ℕ), ∃ δ > 0,
    ∀ a b : Fin m → Circle,
      (∀ u ∈ U, ‖phaseMoment a u - phaseMoment b u‖ < δ) →
      ∀ i, ∃ j, dist (a i) (b j) < ρ := by
  classical
  let C := (Fin m → Circle) × (Fin m → Circle)
  let B : Set C := ⋃ i : Fin m, ⋂ j : Fin m, {p : C | ρ ≤ dist (p.1 i) (p.2 j)}
  have hB : IsCompact B := by
    apply IsClosed.isCompact
    exact isClosed_iUnion_of_finite (fun i => isClosed_iInter (fun j =>
      isClosed_le continuous_const (((continuous_apply i).comp continuous_fst).dist
        ((continuous_apply j).comp continuous_snd))))
  let U (v : (Fin 2 →₀ ℕ) × ℕ) : Set C :=
    {p | 1/((v.2:ℝ)+1) < ‖phaseMoment p.1 v.1 - phaseMoment p.2 v.1‖}
  have hU (v : (Fin 2 →₀ ℕ) × ℕ) : IsOpen (U v) :=
    isOpen_lt continuous_const ((((phaseMoment_continuous v.1).comp continuous_fst).sub
      ((phaseMoment_continuous v.1).comp continuous_snd)).norm)
  have hcover : B ⊆ ⋃ v, U v := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    have ht : ∃ v, phaseMoment p.1 v ≠ phaseMoment p.2 v := by
      by_contra! h
      obtain ⟨j,hj⟩ := phaseMoment_support _ _ h i
      have hh := Set.mem_iInter.mp hi j
      exact hρ.not_ge (by simpa [hj] using hh)
    obtain ⟨v,hv⟩ := ht
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
    exact Set.mem_iUnion.mpr ⟨(v,n),hn⟩
  obtain ⟨s,hs⟩ := hB.elim_finite_subcover U hU hcover
  let N := s.sup Prod.snd
  refine ⟨s.image Prod.fst,1/((N:ℝ)+1),by positivity,?_⟩
  intro a b hab i
  by_contra! hi
  have hc : (a,b) ∈ B := Set.mem_iUnion.mpr ⟨i,Set.mem_iInter.mpr hi⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hs hc)
  obtain ⟨hvs,hv⟩ := Set.mem_iUnion.mp hv
  have hle : (v.2:ℝ) ≤ N := by exact_mod_cast Finset.le_sup (f:=Prod.snd) hvs
  have hδ : 1/((N:ℝ)+1) ≤ 1/((v.2:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (hab v.1 (Finset.mem_image_of_mem _ hvs)).not_ge (le_trans hδ hv.le)
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate BigOperators
noncomputable def onePhaseMoment (u : Fin 2 →₀ ℕ) (z : Circle) : ℂ :=
  u.prod fun n e => (![z,conj (z:ℂ)] : Fin 2 → ℂ) n ^ e
theorem onePhaseMoment_continuous (u : Fin 2 →₀ ℕ) : Continuous (onePhaseMoment u) := by
  unfold onePhaseMoment Finsupp.prod
  apply continuous_finset_prod
  intro i _
  fin_cases i
  · exact continuous_subtype_val.pow _
  · exact (Complex.continuous_conj.comp continuous_subtype_val).pow _
theorem onePhaseMoment_norm (u : Fin 2 →₀ ℕ) (z : Circle) :
    ‖onePhaseMoment u z‖ = 1 := by
  unfold onePhaseMoment Finsupp.prod
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  fin_cases i <;> simp [norm_pow,Circle.norm_coe]
noncomputable def measurePhaseVector {Z : Type*} [MeasurableSpace Z]
    (e : Z → Circle) (m : ℕ) (U : Finset (Fin 2 →₀ ℕ)) (μ : Measure Z) :
    (↑U → ℂ) := fun u => (m:ℂ)*(∫ z, onePhaseMoment u (e z) ∂μ)
theorem measurePhase_kernel_measurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (e : Z → Circle)
    (he : ∀ u, StronglyMeasurable (fun z => onePhaseMoment u (e z)))
    (m : ℕ) (U : Finset (Fin 2 →₀ ℕ)) (κ : Kernel X Z) :
    Measurable (fun x => measurePhaseVector e m U (κ x)) := by
  exact measurable_pi_lambda _ (fun u => measurable_const.mul ((he u).integral_kernel (κ:=κ)).measurable)
theorem measurePhase_norm_le {Z : Type*} [MeasurableSpace Z] (e : Z → Circle)
    (m : ℕ) (U : Finset (Fin 2 →₀ ℕ)) (μ : Measure Z) [IsProbabilityMeasure μ] :
    ‖measurePhaseVector e m U μ‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun u => ?_)
  rw [measurePhaseVector,norm_mul,Complex.norm_natCast]
  have h := norm_integral_le_integral_norm (μ:=μ) (fun z => onePhaseMoment u (e z))
  simp_rw [onePhaseMoment_norm] at h
  have H : ‖∫ z, onePhaseMoment u (e z) ∂μ‖ ≤ 1 := by simpa using h
  simpa using mul_le_mul_of_nonneg_left H (Nat.cast_nonneg m : (0:ℝ) ≤ m)
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate BigOperators
theorem measurePhase_uniform {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (e : Z → Circle) (m : ℕ) (hm : 0 < m) (U : Finset (Fin 2 →₀ ℕ)) (u : ↑U) (a : Fin m → Z) :
    measurePhaseVector e m U (∑ i : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (a i)) u =
      phaseMoment (e ∘ a) u.1 := by
  have hc : ((m:ℝ≥0∞)⁻¹) ≠ ⊤ := by simpa using (show m ≠ 0 by omega)
  have hc' : ((m:ℝ≥0∞)⁻¹) ≠ 0 := by simp
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [measurePhaseVector,integral_finsetSum_measure]
  · have H (i : Fin m) : (∫ z, onePhaseMoment u (e z) ∂(((m:ℝ≥0∞)⁻¹) • Measure.dirac (a i))) =
        (m:ℂ)⁻¹*onePhaseMoment u (e (a i)) := by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    simp_rw [H,Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hm',one_mul]
    rfl
  · intro j _
    rw [integrable_smul_measure hc' hc]
    exact integrable_dirac (by finiteness)
theorem close_measurePhase_support {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (U : Finset (Fin 2 →₀ ℕ)) (δ : ℝ), 0 < δ ∧
      ∀ (e f : Z → Circle) (a : Fin m → Z),
      dist (measurePhaseVector e m U (∑ i : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (a i)))
           (measurePhaseVector f m U (∑ i : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (a i))) < δ →
      ∀ i, ∃ j, dist (e (a i)) (f (a j)) < ρ := by
  obtain ⟨U,δ,hδ,H⟩ := finite_moments_locate_phases (m:=m) hρ
  refine ⟨U,δ,hδ,fun e f a h => H (e ∘ a) (f ∘ a) ?_⟩
  intro u hu
  rw [dist_eq_norm] at h
  have HI := (norm_le_pi_norm _ (⟨u,hu⟩ : ↑U)).trans_lt h
  simpa only [Pi.sub_apply,measurePhase_uniform e m hm U ⟨u,hu⟩ a,
    measurePhase_uniform f m hm U ⟨u,hu⟩ a] using HI
end D706
namespace D706
theorem unit_product_near {a b c d : Circle} {ρ : ℝ} (h1 : dist a b < ρ) (h2 : dist c d < ρ) :
    ‖(a:ℂ)*(c:ℂ)-(b:ℂ)*(d:ℂ)‖ ≤ 2*ρ := by
  change dist (a:ℂ) (b:ℂ) < ρ at h1
  change dist (c:ℂ) (d:ℂ) < ρ at h2
  rw [dist_eq_norm] at h1 h2
  have H := norm_add_le (((a:ℂ)-(b:ℂ))*(c:ℂ)) ((b:ℂ)*((c:ℂ)-(d:ℂ)))
  rw [show ((a:ℂ)-(b:ℂ))*(c:ℂ)+(b:ℂ)*((c:ℂ)-(d:ℂ)) =
    (a:ℂ)*(c:ℂ)-(b:ℂ)*(d:ℂ) from by ring,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe] at H
  linarith
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate BigOperators
noncomputable def frequencyPhasePair {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    (m : ℕ) (U : Finset (Fin 2 →₀ ℕ)) (a b : ComplexAlg) (x : X) :
    (↑U → ℂ) × (↑U → ℂ) :=
  (measurePhaseVector (fun χ => χ a) m U (κ x),measurePhaseVector (fun χ => χ b) m U (κ x))
theorem frequencyPhasePair_measurable {X : Type*} [MeasurableSpace X] (κ : Kernel X DAlg)
    (m : ℕ) (U : Finset (Fin 2 →₀ ℕ)) (a b : ComplexAlg) :
    Measurable (frequencyPhasePair κ m U a b) := by
  apply Measurable.prodMk <;> apply measurePhase_kernel_measurable
  all_goals exact fun u => ((onePhaseMoment_continuous u).comp (continuous_eval _)).measurable.stronglyMeasurable
theorem finite_phase_fiber_impossible {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X DAlg) [IsMarkovKernel κ]
    {M B m : ℕ} (hm : 0 < m) (hM : 20*m^2*B < M)
    (hκ : ∀ᵐ x ∂μ, ∃ d : Fin m → DAlg,
      κ x = ∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j))
    (l : Fin M → Fin B) (a b : Fin M → ComplexAlg)
    (U : Finset (Fin 2 →₀ ℕ)) {δ ρ : ℝ} (hδ : 0 < δ)
    (hDetach : ∀ (e f : DAlg → Circle) (d : Fin m → DAlg),
      dist (measurePhaseVector e m U (∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j)))
           (measurePhaseVector f m U (∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j))) < δ →
      ∀ i, ∃ j, dist (e (d i)) (f (d j)) < ρ)
    (Q : Fin B → X → (↑U → ℂ) × (↑U → ℂ)) (hQ : ∀ j, Measurable (Q j))
    (happrox : ∑ i, μ.real {x | δ/2 ≤ dist (frequencyPhasePair κ m U (a i) (b i) x) (Q (l i) x)} ≤ M/1000)
    (hsmall : ∀ i j, i ≠ j →
      ∫ x, (κ x).real {χ | ‖(χ (a i+b i):ℂ)-(χ (a j+b j):ℂ)‖ ≤ 4*ρ} ∂μ ≤ 1/(4*(m:ℝ)^2)) :
    False := by
  classical
  let F (i : Fin M) := frequencyPhasePair κ m U (a i) (b i)
  have hF (i : Fin M) : Measurable (F i) := frequencyPhasePair_measurable κ m U (a i) (b i)
  obtain ⟨K,u,j₀,hu,hK,hmatch⟩ := finite_good_bin_matching μ hm hM l F Q hF hQ hδ happrox
  let S (x : X) := Finset.univ.filter (fun i : Fin K => dist (F (u i) x) (F j₀ x) < δ)
  have hS (i : Fin K) : MeasurableSet {x | i ∈ S x} := by
    simpa [S] using (measurableSet_lt ((hF (u i)).dist (hF j₀)) measurable_const)
  let d (x : X) : Fin m → DAlg := if h : ∃ d : Fin m → DAlg,
      κ x = ∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j) then h.choose else fun _ => 0
  have hd : ∀ᵐ x ∂μ, κ x = ∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d x j) := by
    filter_upwards [hκ] with x hx
    simpa [d,hx] using hx.choose_spec
  let A (z : DAlg) (i : Fin K) := (z (a (u i)+b (u i)):ℂ)
  have hA (i : Fin K) : Measurable (fun z => A z i) :=
    (continuous_subtype_val.comp (continuous_eval (T:=Circle) (a (u i)+b (u i)))).measurable
  let D (x : X) (j : Fin m × Fin m) :=
    (d x j.1 (a j₀):ℂ)*(d x j.2 (b j₀):ℂ)
  refine fiber_measurable_collision μ κ hm hK S hS A hA D ρ ?_ hmatch
    (fun i j h => hsmall _ _ (fun h' => h (hu h'))) 
  filter_upwards [hd] with x hx
  have ha : ∀ᵐ z ∂κ x, z ∈ Set.range (d x) := by
    rw [ae_iff]
    change κ x (Set.range (d x))ᶜ = 0
    rw [hx,Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Measure.smul_apply,Measure.dirac_apply' _]
    · simp
    · exact (Set.finite_range _).measurableSet.compl
  filter_upwards [ha] with z hz
  obtain ⟨j,rfl⟩ := hz
  intro i hi
  have hi' : dist (F (u i) x) (F j₀ x) < δ := (Finset.mem_filter.mp hi).2
  have hL : dist (F (u i) x).1 (F j₀ x).1 < δ := (by rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]; exact le_max_left _ _ : _ ≤ dist (F (u i) x) (F j₀ x)).trans_lt hi'
  have hR : dist (F (u i) x).2 (F j₀ x).2 < δ := (by rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]; exact le_max_right _ _ : _ ≤ dist (F (u i) x) (F j₀ x)).trans_lt hi'
  dsimp [F,frequencyPhasePair] at hL hR
  rw [hx] at hL hR
  obtain ⟨j₁,hj₁⟩ := hDetach (fun χ => χ (a (u i))) (fun χ => χ (a j₀)) (d x) hL j
  obtain ⟨j₂,hj₂⟩ := hDetach (fun χ => χ (b (u i))) (fun χ => χ (b j₀)) (d x) hR j
  refine ⟨(j₁,j₂),?_⟩
  simp only [A,D,AddChar.map_add_eq_mul,Circle.coe_mul]
  exact unit_product_near hj₁ hj₂
end D706
namespace D706
section DirectSpectral
open scoped ComplexConjugate
open scoped BigOperators
variable {F : Type*} [Field F]
noncomputable def cv (χ : AddChar F Circle) (x : F) : ℂ := (χ x : ℂ)
theorem cv_cont (x : F) : Continuous (fun χ : AddChar F Circle => cv χ x) :=
  continuous_subtype_val.comp (continuous_eval (T:=Circle) x)
@[simp] theorem cv_add (χ : AddChar F Circle) (x y : F) :
    cv χ (x+y) = cv χ x * cv χ y := by simp [cv, AddChar.map_add_eq_mul]
theorem cv_conj (χ : AddChar F Circle) (x : F) :
    conj (cv χ x) = cv χ (-x) := by
  unfold cv
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
end DirectSpectral
end D706
namespace D706
open MeasureTheory Filter Set
open scoped ENNReal BigOperators ComplexConjugate
end D706
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace D706
theorem norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖=1) (n : ℕ) :
    ‖z^n-1‖ ≤ n * ‖z-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul,one_mul]
    calc
      _ = ‖(z^n-1)*z+(z-1)‖ := by congr 1; ring
      _ ≤ ‖(z^n-1)*z‖+‖z-1‖ := norm_add_le _ _
      _ ≤ _ := by simpa [norm_mul,hz] using add_le_add_right ih ‖z-1‖
noncomputable def phasePowerSum (N : ℕ) (z : Circle) : ℂ :=
  ∑ i : Fin N, (z : ℂ)^(i:ℕ)
theorem phasePowerSum_norm (N : ℕ) (hN : 0 < N) (z : Circle)
    (hz : ‖(z:ℂ)-1‖ ≤ 1/(2*N)) : (N:ℝ)/2 ≤ ‖phasePowerSum N z‖ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h (i : Fin N) : ‖(z:ℂ)^(i:ℕ)-1‖ ≤ 1/2 := by
    refine (norm_pow_sub_one_le _ (Circle.norm_coe z) _).trans ?_
    have hi : ((i:ℕ):ℝ) ≤ N := by exact_mod_cast i.isLt.le
    calc
      _ ≤ (N:ℝ)*(1/(2*N)) := mul_le_mul hi hz (norm_nonneg _) hn.le
      _ = _ := by field_simp
  have he : phasePowerSum N z - (N:ℂ) = ∑ i : Fin N, ((z:ℂ)^(i:ℕ)-1) := by
    simp [phasePowerSum,Finset.sum_sub_distrib]
  have hu : ‖phasePowerSum N z - (N:ℂ)‖ ≤ N/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
    simp [div_eq_mul_inv,nsmul_eq_mul]
  have H := norm_sub_norm_le (N:ℂ) (phasePowerSum N z)
  rw [norm_natCast, norm_sub_rev] at H
  linarith
theorem phasePowerSum_measure (N : ℕ) (hN : 0 < N) [MeasurableSpace Circle] [BorelSpace Circle]
    (μ : Measure Circle) [IsProbabilityMeasure μ]
    (hpair : ∀ i j : Fin N, i ≠ j →
      ‖∫ z, (z : ℂ)^(i:ℕ) * conj ((z : ℂ)^(j:ℕ)) ∂μ‖ ≤ 1/N) :
    μ.real {z : Circle | ‖(z:ℂ)-1‖ ≤ 1/(2*N)} ≤ 8/N := by
  let f (z : Circle) := ‖phasePowerSum N z‖ ^ 2
  let g (i j : Fin N) (z : Circle) := (z : ℂ)^(i:ℕ) * conj ((z : ℂ)^(j:ℕ))
  have hg (i j : Fin N) : Continuous (g i j) :=
    (continuous_subtype_val.pow _).mul (Complex.continuous_conj.comp (continuous_subtype_val.pow _))
  have hgi (i j : Fin N) : Integrable (g i j) μ :=
    (hg i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgs (i : Fin N) : Integrable (fun z => ∑ j : Fin N, g i j z) μ :=
    integrable_finsetSum _ (fun j _ => hgi i j)
  have hfcont : Continuous f :=
    (continuous_finsetSum Finset.univ (fun _ _ => continuous_subtype_val.pow _)).norm.pow _
  have hfi : Integrable f μ :=
    hfcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (z : Circle) : f z = (∑ i : Fin N, ∑ j : Fin N, g i j z).re := by
    have H : (∑ i : Fin N, ∑ j : Fin N, g i j z) =
        phasePowerSum N z * conj (phasePowerSum N z) := by
      simp only [g,phasePowerSum,_root_.map_sum,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [H,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hs : ∫ z, f z ∂μ = ∑ i : Fin N, ∑ j : Fin N, (∫ z, g i j z ∂μ).re := by
    simp_rw [heq]
    have hr := integral_re (integrable_finsetSum _ (fun i _ => hgs i) :
      Integrable (fun z => ∑ i : Fin N, ∑ j : Fin N, g i j z) μ)
    change (∫ z, (∑ i : Fin N, ∑ j : Fin N, g i j z).re ∂μ) = _
    change (∫ z, (∑ i : Fin N, ∑ j : Fin N, g i j z).re ∂μ) =
      (∫ z, ∑ i : Fin N, ∑ j : Fin N, g i j z ∂μ).re at hr
    rw [hr, integral_finsetSum _ (fun i _ => hgs i), Complex.re_sum]
    simp_rw [integral_finsetSum _ (fun j _ => hgi _ j),Complex.re_sum]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb (i j : Fin N) : (∫ z, g i j z ∂μ).re ≤ if i=j then (1:ℝ) else 1/N := by
    classical
    split_ifs with h
    · subst j
      have hh (z : Circle) : g i i z = 1 := by
        change (↑z : ℂ)^(i:ℕ) * conj ((z : ℂ)^(i:ℕ)) = 1
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow]
        simp only [Circle.norm_coe,one_pow,Complex.ofReal_one]
      simp only [hh,integral_const,probReal_univ,one_smul,Complex.one_re,le_refl]
    · exact (Complex.re_le_norm _).trans (hpair i j h)
  calc
    _ ≤ μ.real {z | ((N:ℝ)/2)^2 ≤ f z} := measureReal_mono (fun z hz =>
      pow_le_pow_left₀ (by positivity) (phasePowerSum_norm N hN z hz) _)
    _ ≤ 8/N := by
      have H := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (Filter.Eventually.of_forall
        (fun z => sq_nonneg ‖phasePowerSum N z‖)) hfi (((N:ℝ)/2)^2)
      have HS : (∫ z, f z ∂μ) ≤ 2*N := by
        rw [hs]
        calc
          _ ≤ ∑ i : Fin N, ∑ j : Fin N, (if i=j then (1:ℝ) else 1/N) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
          _ ≤ ∑ i : Fin N, ∑ j : Fin N, ((if i=j then (1:ℝ) else 0)+1/N) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            split_ifs
            · exact le_add_of_nonneg_right (by positivity)
            · simp
          _ = _ := by
            simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
            simp [nsmul_eq_mul, hn.ne']
            field_simp
            <;> ring
      have hp : (0:ℝ) < (N/2)^2 := by positivity
      refine le_of_mul_le_mul_left (H.trans (HS.trans (le_of_eq ?_))) hp
      change 2*(N:ℝ) = ((N:ℝ)/2)^2*(8/(N:ℝ))
      field_simp <;> ring
end D706
namespace D706
open MeasureTheory Set
open scoped ComplexConjugate BigOperators
theorem cv_nsmul {F : Type*} [Field F] (χ : AddChar F Circle) (x : F) (n : ℕ) :
    cv χ (n • x) = cv χ x ^ n := by
  induction n with
  | zero => simp [cv]
  | succ n ih => rw [succ_nsmul,cv_add,ih,pow_succ,mul_comm]
theorem cv_norm_one {F : Type*} [Field F] (χ : AddChar F Circle) (x : F) :
    ‖cv χ x‖=1 := Circle.norm_coe _
theorem cv_sub_dist {F : Type*} [Field F] (χ : AddChar F Circle) (x y : F) :
    ‖cv χ x-cv χ y‖ = ‖cv χ (x-y)-1‖ := by
  have H : cv χ (x-y)*cv χ y = cv χ x := by rw [← cv_add,sub_add_cancel]
  calc
    _ = ‖(cv χ (x-y)-1)*cv χ y‖ := by rw [sub_mul,one_mul,H]
    _ = _ := by rw [norm_mul,cv_norm_one,mul_one]
theorem phase_frequency_small_collision {F : Type*} [Field F] (N : ℕ) (hN : 0 < N)
    (μ : Measure (AddChar F Circle)) [IsProbabilityMeasure μ] (x y : F)
    (h : ∀ i j : Fin N, i ≠ j →
      ‖∫ χ, cv χ ((i:ℕ) • (x-y) - (j:ℕ) • (x-y)) ∂μ‖ ≤ 1/N) :
    μ.real {χ | ‖cv χ x-cv χ y‖ ≤ 1/(2*N)} ≤ 8/N := by
  letI mCircle : MeasurableSpace Circle := borel Circle
  letI bCircle : BorelSpace Circle := ⟨rfl⟩
  let e (χ : AddChar F Circle) := χ (x-y)
  let η := μ.map e
  have he : Measurable e := (continuous_eval (T:=Circle) (x-y)).measurable
  letI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map he.aemeasurable
  have hc : η.real {z : Circle | ‖(z:ℂ)-1‖ ≤ 1/(2*N)} ≤ 8/N := by
    apply phasePowerSum_measure N hN η
    intro i j hij
    have H : Continuous (fun z : Circle => (z:ℂ)^(i:ℕ)*conj ((z:ℂ)^(j:ℕ))) :=
      (continuous_subtype_val.pow _).mul (Complex.continuous_conj.comp (continuous_subtype_val.pow _))
    rw [integral_map he.aemeasurable H.aestronglyMeasurable]
    convert h i j hij using 4 with χ
    change (cv χ (x-y))^(i:ℕ) * conj (cv χ (x-y)^(j:ℕ)) = _
    simp only [← cv_nsmul,cv_conj,← cv_add,sub_eq_add_neg]
  let S : Set Circle := {z | ‖(z:ℂ)-1‖ ≤ 1/(2*N)}
  have hs : MeasurableSet S := measurableSet_le
    (@Continuous.measurable Circle ℝ _ mCircle inferInstance _ _ _ _
      ((continuous_subtype_val.sub continuous_const).norm : Continuous (fun z : Circle => ‖(z:ℂ)-1‖)))
    measurable_const
  change (η S).toReal ≤ _ at hc
  change ((μ.map e) S).toReal ≤ _ at hc
  rw [Measure.map_apply he hs] at hc
  have hw : e ⁻¹' S = {χ | ‖cv χ x-cv χ y‖ ≤ 1/(2*N)} := by
    ext χ
    change ‖cv χ (x-y)-1‖ ≤ 1/(2*N) ↔ ‖cv χ x-cv χ y‖ ≤ 1/(2*N)
    rw [cv_sub_dist]
  rw [hw] at hc
  exact hc
end D706
open MeasureTheory Filter Set
namespace D706
theorem choose_jointly_small_fiber {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    (a : X → ℝ) (b : I → X → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : Integrable a μ) (hb : ∀ i, Integrable (b i) μ)
    (hapos : ∀ x, 0 ≤ a x) (hbpos : ∀ i x, 0 ≤ b i x)
    (h : (∫ x, a x ∂μ)/α+(∑ i, (∫ x, b i x ∂μ)/β) < 1) :
    ∃ x, P x ∧ a x < α ∧ ∀ i, b i x < β := by
  classical
  by_contra! hbad
  let f x := a x/α+(∑ i, b i x/β)
  have hf : Integrable f μ :=
    (ha.div_const _).add (integrable_finset_sum _ (fun i _ => (hb i).div_const _))
  have H : ∀ᵐ x ∂μ, 1 ≤ f x := by
    filter_upwards [hP] with x hx
    by_cases H₀ : α ≤ a x
    · have hAx : 1 ≤ a x/α := (le_div_iff₀ hα).2 (by simpa using H₀)
      exact hAx.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => div_nonneg (hbpos i x) hβ.le)))
    · obtain ⟨i,hi⟩ := hbad x hx (lt_of_not_ge H₀)
      have hBx : 1 ≤ b i x/β := (le_div_iff₀ hβ).2 (by simpa using hi)
      exact (hBx.trans (Finset.single_le_sum (f:=fun i => b i x/β)
        (fun i _ => div_nonneg (hbpos i x) hβ.le) (Finset.mem_univ _))).trans
        (le_add_of_nonneg_left (div_nonneg (hapos x) hα.le))
  have he : (∫ x, f x ∂μ) = (∫ x, a x ∂μ)/α + ∑ i, (∫ x, b i x ∂μ)/β := by
    rw [show f = (fun x => a x/α + ∑ i, b i x/β) from rfl,
      integral_add (ha.div_const _) (integrable_finset_sum _ (fun i _ => (hb i).div_const _)),
      integral_finset_sum _ (fun i _ => (hb i).div_const _)]
    simp_rw [integral_div]
  have C := integral_mono_ae (integrable_const 1) hf H
  rw [he] at C
  exact h.not_ge (by simpa using C)
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal BigOperators
theorem choose_simultaneous_arc_fiber {X F : Type*} [MeasurableSpace X] [Field F]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ]
    {M N : ℕ} (hN : 0 < N) (a : Fin M → F)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    (e : X → ℝ) (he : Integrable e μ) (he0 : ∀ x, 0 ≤ e x)
    (heε : (∫ x, e x ∂μ) ≤ 1/4000)
    (hFour : ∀ (i j : Fin M) (l k : Fin N), i ≠ j → l ≠ k →
      ∫ x, ‖∫ χ, cv χ ((l:ℕ) • (a i-a j) - (k:ℕ) • (a i-a j)) ∂κ x‖^2 ∂μ ≤
        (1/(N:ℝ))^2/(4*((M:ℝ)^2*(N:ℝ)^2+1))) :
    ∃ x, P x ∧ e x < 1/1000 ∧
      ∀ i j, i ≠ j →
        (κ x).real {χ | ‖cv χ (a i)-cv χ (a j)‖ ≤ 1/(2*N)} ≤ 8/N := by
  classical
  let I := (Fin M × Fin M) × (Fin N × Fin N)
  let d (u : I) := (u.2.1:ℕ) • (a u.1.1-a u.1.2) - (u.2.2:ℕ) • (a u.1.1-a u.1.2)
  let K := ((M:ℝ)^2*(N:ℝ)^2+1)
  let η := (1/(N:ℝ))^2
  have hK : 0<K := by dsimp [K]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  let b (u : I) (x : X) := if u.1.1 ≠ u.1.2 ∧ u.2.1 ≠ u.2.2 then
    ‖∫ χ, cv χ (d u) ∂κ x‖^2 else 0
  have hb (u : I) : Integrable (b u) μ := by
    by_cases H : u.1.1 ≠ u.1.2 ∧ u.2.1 ≠ u.2.2
    · have hM : Measurable (fun x => ∫ χ, cv χ (d u) ∂κ x) :=
        (cv_cont (d u)).measurable.stronglyMeasurable.integral_kernel.measurable
      suffices H' : Integrable (fun x => ‖∫ χ, cv χ (d u) ∂κ x‖^2) μ by
        simpa [b,H] using H'
      refine (integrable_const (1:ℝ)).mono' (hM.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
      have hX := norm_integral_le_integral_norm (μ:=κ x) (fun χ => cv χ (d u))
      have hx : ‖∫ χ, cv χ (d u) ∂κ x‖ ≤ 1 := by simpa [cv,Circle.norm_coe] using hX
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (∫ χ, cv χ (d u) ∂κ x)]
    · simp [b,H]
  have hb0 (i x) : 0 ≤ b i x := by dsimp [b]; split_ifs <;> positivity
  have hf (i : I) : ∫ x, b i x ∂μ ≤ η/(4*K) := by
    by_cases H : i.1.1 ≠ i.1.2 ∧ i.2.1 ≠ i.2.2
    · simpa [b,H,d,η,K] using hFour i.1.1 i.1.2 i.2.1 i.2.2 H.1 H.2
    · simp [b,H]
      positivity
  have hsum : (∑ i, (∫ x, b i x ∂μ)/η) ≤ 1/4 := by
    calc
      _ ≤ ∑ _ : I, (1/(4*K)) := by
        apply Finset.sum_le_sum
        intro i _
        have hI := (div_le_div_iff_of_pos_right hη).mpr (hf i)
        exact hI.trans_eq (by field_simp)
      _ = ((M:ℝ)^2*(N:ℝ)^2)/(4*K) := by simp [I,Fintype.card_prod,pow_two,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ (by positivity : 0<4*K)).mpr (by dsimp [K]; linarith)
  have he' : (∫ x, e x ∂μ)/(1/1000)+(∑ i, (∫ x, b i x ∂μ)/η) < 1 := by linarith
  obtain ⟨x,hx,hx',hxb⟩ :=
    choose_jointly_small_fiber μ hP e b (by norm_num) hη he hb he0 hb0 he'
  refine ⟨x,hx,hx',?_⟩
  intro i j hij
  apply phase_frequency_small_collision N hN (κ x) (a i) (a j)
  intro l k hlk
  have H := hxb ((i,j),(l,k))
  change (if i ≠ j ∧ l ≠ k then ‖∫ χ, cv χ ((l:ℕ) • (a i-a j) - (k:ℕ) • (a i-a j)) ∂κ x‖^2 else 0) < η at H
  rw [if_pos ⟨hij,hlk⟩] at H
  dsimp [η] at H
  exact le_of_lt (by nlinarith [norm_nonneg (∫ χ, cv χ (d ((i,j),(l,k))) ∂κ x),
    (show (0:ℝ)≤1/N by positivity)])
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
theorem factorKernel_lift_ae {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {P : X → Prop} (hP : MeasurableSet {x | P x}) (hP' : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂factorKernel μ B w, P x := by
  apply Measure.ae_ae_of_ae_compProd (p:=fun p => P p.2)
  have he := (Measure.snd_compProd μ (factorKernel μ B)).trans (factorKernel_marginal μ B)
  rw [← he,Measure.snd,ae_map_iff measurable_snd.aemeasurable hP] at hP'
  exact hP'
theorem integral_factorKernel_comp {X E : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {f : X → E} (hf : Integrable f μ) :
    (∫ y, ∫ x, f x ∂factorKernel μ B y ∂μ) = ∫ x, f x ∂μ := by
  exact (integral_congr_ae (condExp_ae_eq_integral_condExpKernel B.le hf).symm).trans
    (integral_condExp B.le)
theorem conditional_measure_real_tower {X Z : Type*} [m₀ : MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : FactorTag X) (hAB : A.σ ≤ B.σ)
    (β : Kernel X Z) [IsMarkovKernel β] (b : X → Z) (hb : Measurable b)
    {s : Set Z} (hs : MeasurableSet s) (hβ : ∀ᵐ x ∂μ, β x = (factorKernel μ B x).map b) :
    ∀ᵐ w ∂μ, (∫ x, (β x).real s ∂factorKernel μ A w) = ((factorKernel μ A w).map b).real s := by
  let V := (b ⁻¹' s).indicator (fun _ => (1:ℝ))
  have hs' := hb hs
  have hV : Integrable V μ := (integrable_const 1).indicator hs'
  have H := factorKernel_towerIntegral μ A B hAB hV
  have hI (M : Measure X) : (∫ x, V x ∂M) = (M.map b).real s := by
    change (∫ x, (b ⁻¹' s).indicator (fun _ => (1:ℝ)) x ∂M) = _
    rw [integral_indicator hs',setIntegral_const,smul_eq_mul,mul_one,map_measureReal_apply hb hs]
  simp_rw [hI] at H
  have hP : MeasurableSet {x | (β x).real s = ((factorKernel μ B x).map b).real s} :=
    measurableSet_eq_fun ((Kernel.measurable_coe β hs).ennreal_toReal)
      (by simp_rw [map_measureReal_apply hb hs]; exact ((Kernel.measurable_coe _ hs').ennreal_toReal))
  filter_upwards [H, factorKernel_lift_ae μ A hP (hβ.mono (by intro x hx; rw [hx]))] with w hw hw'
  exact (integral_congr_ae hw').trans hw
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
theorem finite_selector_apply_measurable {X I E : Type*} [m₀ : MeasurableSpace X] [Fintype I]
    [mE : MeasurableSpace E] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {j : X → I} (hj : @Measurable X I m ⊤ j) (Q : I → X → E)
    (hQ : ∀ i, @Measurable X E m₀ mE (Q i)) : @Measurable X E m₀ mE (fun x => Q (j x) x) := by
  intro s hs
  have H : (fun x => Q (j x) x) ⁻¹' s = ⋃ i, (j ⁻¹' {i}) ∩ ((Q i) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨j x,rfl,h⟩,fun ⟨i,hi,hx⟩ => hi.symm ▸ hx⟩
  rw [H]
  letI : MeasurableSpace X := m₀
  apply @MeasurableSet.iUnion X I m₀
  intro i
  exact @MeasurableSet.inter X m₀ _ _ (hm _ ((@hj) trivial)) (hQ i hs)
theorem factorKernel_selector_agrees {X I : Type*} [Fintype I] [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {j : X → I} (hj : @Measurable X I B.σ ⊤ j) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂factorKernel μ B w, j x = j w := by
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  letI : MeasurableEq I := ⟨(Set.toFinite _).measurableSet⟩
  have H := factorKernel_agrees μ B hj
  exact Measure.ae_ae_of_ae_compProd (H.mono (fun _ h => h.symm))
theorem integral_factorKernel_real {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) {s : Set X} (hs : MeasurableSet s) :
    (∫ x, (factorKernel μ B x).real s ∂μ) = μ.real s := by
  have H := integral_factorKernel_comp μ B ((integrable_const (1:ℝ)).indicator hs)
  simpa only [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] using H
theorem factorKernel_error_integrable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) {s : Set X} (hs : MeasurableSet s) :
    Integrable (fun x => (factorKernel μ B x).real s) μ := by
  refine bounded_measurable_integrable _ ((Kernel.measurable_coe _ hs).ennreal_toReal) (b:=1) ?_
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
theorem factorKernel_lift_ae' {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂factorKernel μ B w, P x := by
  let κ := factorKernel μ B
  have hMP : MeasurePreserving Prod.snd (μ ⊗ₘ κ) μ :=
    ⟨measurable_snd,(Measure.snd_compProd _ _).trans (factorKernel_marginal μ B)⟩
  exact Measure.ae_ae_of_ae_compProd (hMP.quasiMeasurePreserving.ae hP)
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
theorem finite_phase_relative_fiber {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : FactorTag X) (hAB : A.σ ≤ B.σ)
    (β : Kernel X DAlg) [IsMarkovKernel β] (b : X → DAlg) (hb : Measurable b)
    (hβ : ∀ᵐ x ∂μ, β x = (factorKernel μ B x).map b)
    {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (hNbig : (8:ℝ)/N ≤ 1/(4*(m:ℝ)^2))
    (hβm : ∀ᵐ x ∂μ, ∃ d : Fin m → DAlg,
      β x = ∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j))
    (U : Finset (Fin 2 →₀ ℕ)) {δ : ℝ} (hδ : 0 < δ)
    (hDetach : ∀ (e f : DAlg → Circle) (d : Fin m → DAlg),
      dist (measurePhaseVector e m U (∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j)))
           (measurePhaseVector f m U (∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j))) < δ →
      ∀ i, ∃ j, dist (e (d i)) (f (d j)) < 1/(8*N))
    (J : Type) [Fintype J] (Q : J → X → (↑U → ℂ)) (hQ : ∀ j, Measurable (Q j))
    (M : ℕ) (hM : 20*m^2*(Fintype.card (J×J)) < M)
    (p q : Fin M → ComplexAlg)
    (j k : Fin M → X → J) (hj : ∀ i, @Measurable X J A.σ ⊤ (j i))
    (hk : ∀ i, @Measurable X J A.σ ⊤ (k i))
    (hAppL : ∀ i, μ.real {x | δ/2 ≤ dist (measurePhaseVector (fun χ => χ (p i)) m U (β x)) (Q (j i x) x)} ≤ 1/10000)
    (hAppR : ∀ i, μ.real {x | δ/2 ≤ dist (measurePhaseVector (fun χ => χ (q i)) m U (β x)) (Q (k i x) x)} ≤ 1/10000)
    (hFour : ∀ (i j : Fin M) (l k : Fin N), i ≠ j → l ≠ k →
      ∫ x, ‖∫ χ, cv χ ((l:ℕ) • ((p i+q i)-(p j+q j)) - (k:ℕ) • ((p i+q i)-(p j+q j)))
        ∂((factorKernel μ A x).map b)‖^2 ∂μ ≤ (1/(N:ℝ))^2/(4*((M:ℝ)^2*(N:ℝ)^2+1))) :
    False := by
  classical
  let K := Fintype.card (J×J)
  let κ := factorKernel μ A
  let ηW : Kernel X DAlg := Kernel.map κ b
  letI : IsMarkovKernel ηW := Kernel.IsMarkovKernel.map κ hb
  have hηW (x : X) : ηW x = (κ x).map b := Kernel.map_apply _ hb x
  let E (i : Fin M) := {x | δ/2 ≤ dist (measurePhaseVector (fun χ => χ (p i)) m U (β x)) (Q (j i x) x)}
  let D (i : Fin M) := {x | δ/2 ≤ dist (measurePhaseVector (fun χ => χ (q i)) m U (β x)) (Q (k i x) x)}
  have hV (z : ComplexAlg) : Measurable (fun x => measurePhaseVector (fun χ => χ z) m U (β x)) :=
    measurePhase_kernel_measurable _ (fun u =>
      ((onePhaseMoment_continuous u).comp (continuous_eval (T:=Circle) z)).measurable.stronglyMeasurable) _ _ _
  have hE (i) : MeasurableSet (E i) :=
    measurableSet_le measurable_const ((hV _).dist (@finite_selector_apply_measurable X J (↥U → ℂ) m₀ _ _ A.σ A.le _ (hj i) Q hQ))
  have hD (i) : MeasurableSet (D i) :=
    measurableSet_le measurable_const ((hV _).dist (@finite_selector_apply_measurable X J (↥U → ℂ) m₀ _ _ A.σ A.le _ (hk i) Q hQ))
  let e (x : X) : ℝ := (∑ i, ((κ x).real (E i)+(κ x).real (D i)))/(M:ℝ)
  have he (i) : Integrable (fun x => (κ x).real (E i)+(κ x).real (D i)) μ :=
    (factorKernel_error_integrable μ A (hE i)).add (factorKernel_error_integrable μ A (hD i))
  have hIe : Integrable e μ := (integrable_finset_sum _ (fun i _ => he i)).div_const _
  have he0 (x) : 0 ≤ e x := div_nonneg
    (Finset.sum_nonneg (fun _ _ => add_nonneg measureReal_nonneg measureReal_nonneg)) (Nat.cast_nonneg _)
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hIe0 : (∫ x, e x ∂μ) ≤ 1/4000 := by
    change (∫ x, (∑ i, ((κ x).real (E i)+(κ x).real (D i)))/(M:ℝ) ∂μ) ≤ _
    rw [integral_div,integral_finset_sum _ (fun i _ => he i)]
    apply (div_le_iff₀ hM0).mpr
    calc
      _ = ∑ i, (μ.real (E i)+μ.real (D i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_add (factorKernel_error_integrable μ A (hE i)) (factorKernel_error_integrable μ A (hD i)),
          integral_factorKernel_real μ A (hE i),integral_factorKernel_real μ A (hD i)]
      _ ≤ ∑ _ : Fin M, (1/5000:ℝ) := Finset.sum_le_sum (fun i _ => by linarith [hAppL i,hAppR i])
      _ ≤ _ := by simp [nsmul_eq_mul]; linarith
  let C (i j : Fin M) := {χ : DAlg | ‖cv χ (p i+q i)-cv χ (p j+q j)‖ ≤ 4*(1/(8*N:ℝ))}
  have hC (i j) : MeasurableSet (C i j) :=
    measurableSet_le (((cv_cont _).measurable.sub (cv_cont _).measurable).norm) measurable_const
  have hC' (i j) :
      ∀ᵐ w ∂μ, (∫ x, (β x).real (C i j) ∂κ w) = (ηW w).real (C i j) := by
    simp_rw [hηW]
    exact conditional_measure_real_tower μ A B hAB β b hb (hC i j) hβ
  have hJK (i) : ∀ᵐ w ∂μ, ∀ᵐ x ∂κ w, j i x=j i w ∧ k i x=k i w := by
    filter_upwards [factorKernel_selector_agrees μ A (hj i),factorKernel_selector_agrees μ A (hk i)] with w h1 h2
    exact h1.and h2
  let P (w : X) := (∀ᵐ x ∂κ w, ∃ d : Fin m → DAlg,
      β x = ∑ j : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (d j)) ∧
    (∀ i, ∀ᵐ x ∂κ w, j i x = j i w ∧ k i x = k i w) ∧
    (∀ i j, (∫ x, (β x).real (C i j) ∂κ w) = (ηW w).real (C i j))
  have hP : ∀ᵐ w ∂μ, P w :=
    (factorKernel_lift_ae' μ A hβm).and (Filter.eventually_all.mpr hJK |>.and
      (Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hC' i))))
  have hF : ∀ (i j : Fin M) (l k : Fin N), i ≠ j → l ≠ k →
      ∫ x, ‖∫ χ, cv χ ((l:ℕ) • ((p i+q i)-(p j+q j)) - (k:ℕ) • ((p i+q i)-(p j+q j))) ∂ηW x‖^2 ∂μ ≤
        (1/(N:ℝ))^2/(4*((M:ℝ)^2*(N:ℝ)^2+1)) := by simpa only [hηW] using hFour
  obtain ⟨w,hw,eh,hpair⟩ := choose_simultaneous_arc_fiber μ ηW hN (fun i => p i+q i) hP e hIe he0 hIe0 hF
  let f : J×J ≃ Fin K := Fintype.equivFin _
  let l (i : Fin M) := f (j i w,k i w)
  let V (t : Fin K) (x : X) := (Q (f.symm t).1 x,Q (f.symm t).2 x)
  have hVm (t) : Measurable (V t) := (hQ _).prodMk (hQ _)
  have happrox : ∑ i, (κ w).real {x | δ/2 ≤ dist (frequencyPhasePair β m U (p i) (q i) x) (V (l i) x)} ≤ M/1000 := by
    have H (i : Fin M) : (κ w).real {x | δ/2 ≤ dist (frequencyPhasePair β m U (p i) (q i) x) (V (l i) x)} ≤
        (κ w).real (E i)+(κ w).real (D i) := by
      have hh : ∀ᵐ x ∂κ w, x ∈ {x | δ/2 ≤ dist (frequencyPhasePair β m U (p i) (q i) x) (V (l i) x)} →
          x ∈ E i ∪ D i := by
        filter_upwards [hw.2.1 i] with x hx hx'
        have H' : V (l i) x = (Q (j i x) x,Q (k i x) x) := by simp [V,l,hx.1,hx.2]
        change δ/2 ≤ dist (frequencyPhasePair β m U (p i) (q i) x) (V (l i) x) at hx'
        rw [H',frequencyPhasePair,Prod.dist_eq] at hx'
        exact (le_max_iff.mp hx').elim Or.inl Or.inr
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh)).trans (measureReal_union_le _ _)
    apply (Finset.sum_le_sum (fun i _ => H i)).trans
    change (∑ i, ((κ w).real (E i)+(κ w).real (D i))) / (M:ℝ) < 1/1000 at eh
    have H' := (div_lt_iff₀ hM0).mp eh
    linarith
  refine finite_phase_fiber_impossible (κ w) β hm hM hw.1 l p q U hδ hDetach V hVm happrox ?_
  intro i j hij
  have H := hpair i j hij
  have Hρ : 4*(1/(8*N:ℝ)) = 1/(2*N) := by ring
  change (∫ x, (β x).real (C i j) ∂κ w) ≤ _
  rw [hw.2.2 i j]
  exact (by simpa only [C,Hρ] using H : (ηW w).real (C i j) ≤ 8/N).trans hNbig
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal
theorem finite_center_packet {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [SMul G X] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (B : FactorTag X) (r : G → ComplexAlg) (hr : ∀ a, ‖(r a:ℂ)‖=1)
    {d : X → DAlg} (hd : Measurable d)
    (hde : ∀ a, ∀ᵐ x ∂μ, d (a • x) = r a • d x)
    (hWild : μ.map d (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0)
    (hT : ∀ a : G, Measurable (fun x : X => a • x))
    (hκ : ∀ a : G, ∀ᵐ x ∂μ, factorKernel μ B (a • x) =
      (factorKernel μ B x).map (fun y : X => a • y))
    (hPos : 0 < ∫⁻ p, @cosetMass X B.σ (factorToKernel μ B d hd) p
      ∂(@Measure.compProd X DAlg B.σ _ (μ.trim B.le) (factorToKernel μ B d hd))) :
    ∃ (m : ℕ) (b : X → DAlg) (β : @Kernel X DAlg B.σ _), @IsMarkovKernel X DAlg B.σ _ β ∧ 0 < m ∧
      Measurable b ∧ (∀ a, ∀ᵐ x ∂μ, b (a • x) = r a • b x) ∧
      μ.map b (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0 ∧
      (∀ a, ∀ᵐ x ∂μ, β (a • x) = (β x).map (fun z => r a • z)) ∧
      (∀ᵐ x ∂μ, β x = (factorKernel μ B x).map b) ∧
      (∀ᵐ x ∂μ, ∃ e : Fin m → DAlg,
        β x = ∑ i : Fin m, ((m:ℝ≥0∞)⁻¹) • Measure.dirac (e i)) := by
  letI : Countable ComplexAlg := complexAlg_countable
  let ν := μ.trim B.le
  letI : @IsProbabilityMeasure X B.σ ν := ⟨by
    change (μ.trim B.le) univ = 1
    rw [trim_measurableSet_eq B.le MeasurableSet.univ,measure_univ]⟩
  let κ := factorToKernel μ B d hd
  letI hκM : @IsMarkovKernel X DAlg B.σ _ κ := factorToKernel_markov μ B d hd
  let b (x : X) := @cosetCenter X B.σ κ hκM (x,d x)
  let β := @centerLaw X B.σ κ hκM
  have hkEq (x : X) : κ x = (factorKernel μ B x).map d := @Kernel.map_apply X X B.σ m₀ DAlg _ _ _ hd x
  have H (a : G) : ∀ᵐ x ∂μ, κ (a • x)=(κ x).map (fun z => r a • z) := by
    simp_rw [hkEq]
    exact factorKernel_map_equivariance μ B hd (hT a) ((continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) (r a)).measurable)
      (hκ a) (hde a)
  have hj : @Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) μ = ν ⊗ₘ κ :=
    factorKernel_map_joint μ B hd
  obtain ⟨c,hc,hc'⟩ :=
    @positive_relative_mass_uniform G X X _ m₀ B.σ μ _ _ ν _ κ _ id d (measurable_id'' B.le)
      hd r hr hj hde H hPos
  have hca : ∀ᵐ x ∂μ, ∀ᵐ z ∂κ x, @cosetMass X B.σ κ (x,z)=c := ae_of_ae_trim B.le hc'
  have hcp : ∀ᵐ x ∂μ, @cosetMass X B.σ κ (x,d x)=c := by
    letI : MeasurableSpace (X×DAlg) := B.σ.prod inferInstance
    have hP : MeasurableSet {p : X×DAlg | @cosetMass X B.σ κ p = c} :=
      measurableSet_eq_fun (@cosetMass_measurable X B.σ κ) measurable_const
    have hjm : Measurable (fun x : X => (x,d x)) := (measurable_id'' B.le).prodMk hd
    have H₀ : ∀ᵐ p ∂(ν ⊗ₘ κ), @cosetMass X B.σ κ p=c := Measure.ae_compProd_of_ae_ae hP hc'
    rw [← hj] at H₀
    exact (ae_map_iff hjm.aemeasurable hP).mp H₀
  have hbe (a : G) : ∀ᵐ x ∂μ, b (a • x)=r a • b x := by
    filter_upwards [hde a,H a,hcp] with x hx hx' hx''
    have hp : @cosetMass X B.σ κ (x,d x) ≠ 0 := by rw [hx'']; exact hc.ne'
    change @cosetCenter X B.σ κ hκM (a • x,d (a • x))= _
    rw [hx]
    exact @cosetCenter_rotate X B.σ κ hκM x (a • x) (d x) (r a) (hr a) hx'
      (by exact hp)
  have hβe (a : G) : ∀ᵐ x ∂μ, β (a • x)=(β x).map (fun z => r a • z) := by
    filter_upwards [H a,hca] with x hx hx'
    exact @centerLaw_rotate X B.σ κ hκM x (a • x) (r a) (hr a) hx
      (hx'.mono (fun z hz => by rw [hz]; exact hc.ne'))
  have hβc : ∀ᵐ x ∂μ, β x=(factorKernel μ B x).map b :=
    ae_of_ae_trim B.le (center_factor_kernel_ae μ B hd)
  have hJointB := center_factor_joint μ B hd
  have hb : Measurable b := hJointB.1
  have hbMarg : μ.map b = β ∘ₘ ν := by
    have H₀ := congrArg (fun z => @Measure.snd X DAlg B.σ _ z) hJointB.2
    rw [Measure.snd_compProd] at H₀
    change _ = β ∘ₘ ν at H₀
    rw [← H₀]
    symm
    change @Measure.map (X×DAlg) DAlg (B.σ.prod inferInstance) _ Prod.snd
      (@Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,b x)) μ) = _
    letI : MeasurableSpace (X×DAlg) := B.σ.prod inferInstance
    have hb' : @Measurable X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,b x)) := (measurable_id'' B.le).prodMk hb
    exact Measure.map_map (@measurable_snd X DAlg B.σ _) hb'
  have hdMarg : μ.map d = κ ∘ₘ ν := by
    have H₀ := congrArg (fun z => @Measure.snd X DAlg B.σ _ z) hj
    rw [Measure.snd_compProd] at H₀
    rw [← H₀]
    symm
    change @Measure.map (X×DAlg) DAlg (B.σ.prod inferInstance) _ Prod.snd
      (@Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) μ) = _
    letI : MeasurableSpace (X×DAlg) := B.σ.prod inferInstance
    have hd' : @Measurable X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) := (measurable_id'' B.le).prodMk hd
    exact Measure.map_map (@measurable_snd X DAlg B.σ _) hd'
  have hbWild : μ.map b (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0 := by
    rw [hbMarg]
    exact @centerLaw_marginal_wild X B.σ κ hκM ν _ (hdMarg ▸ hWild)
  have hFinite := ae_of_ae_trim B.le (@centerLaw_uniform_kernel X B.σ κ hκM c hc ν hc')
  obtain ⟨x₀,J₀,_,_,hJ₀⟩ := hFinite.exists
  let m := J₀.card
  have hm : 0 < m := by by_contra! h; simp [show J₀.card=0 by omega] at hJ₀
  have hC : c = (m:ℝ≥0∞)⁻¹ := by
    rw [← one_div]
    exact (ENNReal.eq_div_iff (by simp [hm.ne']) (by simp)).mpr hJ₀
  refine ⟨m,b,β,@centerLaw_markov X B.σ κ hκM,hm,hb,hbe,hbWild,hβe,hβc,?_⟩
  filter_upwards [hFinite] with x hx
  obtain ⟨J,hJ,hJc,hJm⟩ := hx
  have hC' (n : ℕ) (h : (n:ℝ≥0∞)*c=1) : (n:ℝ) = 1/c.toReal := by
    have H₁ := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at H₁
    have hpos : 0 < c.toReal := by rw [hC,ENNReal.toReal_inv,ENNReal.toReal_natCast]; positivity
    exact (eq_div_iff hpos.ne').mpr H₁
  have heq : J.card=m := by exact_mod_cast ((hC' J.card hJm).trans (hC' m hJ₀).symm)
  let e : Fin m ≃ J := (finCongr heq.symm).trans J.equivFin.symm
  refine ⟨fun i => (e i).val,?_⟩
  rw [finiteUniform_measure (β x) J hJ hJc,hC]
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
section ConditionalDifference
variable {X F : Type*} [MeasurableSpace X] [NormedField F] [Countable F]
noncomputable def conditionalDifference (κ : Kernel X (AddChar F Circle)) :
    Kernel X (AddChar F Circle) :=
  Kernel.map (κ ×ₖ κ) (fun p => p.1-p.2)
theorem conditionalDifference_markov (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ] :
    IsMarkovKernel (conditionalDifference κ) := Kernel.IsMarkovKernel.map _
      (continuous_difference (F:=F) (T:=Circle)).measurable
theorem conditionalDifference_integral (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ]
    (x : X) (z : F) :
    (∫ χ, cv χ z ∂(conditionalDifference κ x)) =
      (Complex.normSq (∫ χ, cv χ z ∂κ x) : ℂ) := by
  have hm := (continuous_difference (F:=F) (T:=Circle)).measurable
  simp only [conditionalDifference, Kernel.map_apply _ hm, Kernel.prod_apply]
  rw [integral_map hm.aemeasurable (cv_cont z).aestronglyMeasurable]
  have he (p : AddChar F Circle × AddChar F Circle) :
      cv (p.1-p.2) z = cv p.1 z * conj (cv p.2 z) := by
    change (↑(p.1 z * p.2 (-z)) : ℂ) = _
    rw [Circle.coe_mul, cv_conj]
    rfl
  simp_rw [he]
  have h := integral_prod_mul (μ:=κ x) (ν:=κ x) (fun χ => cv χ z)
    (fun χ => conj (cv χ z))
  rw [h, integral_conj, Complex.mul_conj]
theorem conditionalDifference_global_integral (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ] (z : F) :
    (∫ χ, cv χ z ∂(conditionalDifference κ ∘ₘ μ)) =
      ∫ x, (Complex.normSq (∫ χ, cv χ z ∂κ x) : ℂ) ∂μ := by
  have hK := conditionalDifference_markov κ
  have hi : Integrable (fun χ => cv χ z) (conditionalDifference κ ∘ₘ μ) :=
    (cv_cont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  simp_rw [conditionalDifference_integral, Kernel.const_apply]
end ConditionalDifference
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate
theorem conditionalDifference_covariance {X F : Type*} [MeasurableSpace X] [NormedField F] [Countable F]
    (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ] {x y : X} (c : F)
    (h : κ y = (κ x).map (fun d => c • d)) :
    conditionalDifference κ y = (conditionalDifference κ x).map (fun d => c • d) := by
  let e (d : AddChar F Circle) := c • d
  let Δ (p : AddChar F Circle × AddChar F Circle) := p.1-p.2
  have he : Measurable e := (continuous_eval_scalar (F:=F) (T:=Circle) c).measurable
  have hΔ : Measurable Δ := (continuous_difference (F:=F) (T:=Circle)).measurable
  change ((κ ×ₖ κ).map Δ) y = (((κ ×ₖ κ).map Δ) x).map e
  simp only [Kernel.map_apply _ hΔ,Kernel.prod_apply,h]
  rw [Measure.map_prod_map _ _ he he,Measure.map_map hΔ (he.prodMap he),Measure.map_map he hΔ]
  congr 1
  funext p
  exact (smul_sub c p.1 p.2).symm
theorem conditionalDifference_invariant {X F : Type*} [MeasurableSpace X] [NormedField F] [Countable F]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X (AddChar F Circle)) [IsMarkovKernel κ]
    (c : F) (T : X → X) (hT : MeasurePreserving T μ μ)
    (hκ : ∀ᵐ x ∂μ, κ (T x) = (κ x).map (fun d => c • d)) :
    ((conditionalDifference κ) ∘ₘ μ).map (fun d => c • d) = (conditionalDifference κ) ∘ₘ μ := by
  let e (d : AddChar F Circle) := c • d
  let δ := conditionalDifference κ
  have he : Measurable e := (continuous_eval_scalar (F:=F) (T:=Circle) c).measurable
  letI : IsMarkovKernel δ := conditionalDifference_markov κ
  have H (s : Set (AddChar F Circle)) (hs : MeasurableSet s) :
      (fun x => δ x (e ⁻¹' s)) =ᵐ[μ] (fun x => δ (T x) s) := by
    filter_upwards [hκ] with x hx
    rw [conditionalDifference_covariance κ c hx,Measure.map_apply he hs]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply he hs,Measure.bind_apply (he hs) δ.aemeasurable,Measure.bind_apply hs δ.aemeasurable]
  change ∫⁻ x, δ x (e ⁻¹' s) ∂μ = _
  rw [lintegral_congr_ae (H s hs),← lintegral_map (Kernel.measurable_coe δ hs) hT.measurable,hT.map_eq]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate
theorem conditionalDifference_ordinary_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X DAlg) [IsMarkovKernel κ] :
    letI : Countable ComplexAlg := complexAlg_countable
    ((conditionalDifference κ) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) =
      ∫⁻ p, cosetMass κ p ∂(μ ⊗ₘ κ) := by
  letI : Countable ComplexAlg := complexAlg_countable
  let C := ordinary (F:=ComplexAlg) (T:=Circle)
  let A : Set DAlg := ↑C
  have hA : MeasurableSet A := measurable_ordinary
  let Δ := (fun p : DAlg×DAlg => p.1-p.2)
  have hΔ : Measurable Δ := continuous_difference.measurable
  have He (x : X) : (conditionalDifference κ x) A = ∫⁻ z, cosetMass κ (x,z) ∂κ x := by
    rw [conditionalDifference,Kernel.map_apply' _ hΔ _ hA,Kernel.prod_apply,Measure.prod_apply (hΔ hA)]
    apply lintegral_congr
    intro z
    rw [cosetMass_apply]
    congr 1
    ext d
    change z-d ∈ C ↔ d-z ∈ C
    rw [← neg_sub]
    exact C.neg_mem_iff
  rw [Measure.bind_apply hA (conditionalDifference κ).aemeasurable, Measure.lintegral_compProd (cosetMass_measurable κ)]
  exact lintegral_congr He
theorem factorToKernel_bot_eq {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d : X → DAlg} (hd : Measurable d) (x : X) :
    factorToKernel μ ⟨⊥,bot_le⟩ d hd x = μ.map d := by
  let B : @FactorTag X m₀ := ⟨⊥,bot_le⟩
  let ν := μ.trim B.le
  letI : @IsProbabilityMeasure X B.σ ν := ⟨by
    change (μ.trim B.le) univ = 1
    rw [trim_measurableSet_eq B.le MeasurableSet.univ,measure_univ]⟩
  let κ := factorToKernel μ B d hd
  letI : @IsMarkovKernel X DAlg B.σ _ κ := factorToKernel_markov μ B d hd
  have hj : @Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) μ = ν ⊗ₘ κ :=
    factorKernel_map_joint μ B hd
  have hMarg : μ.map d = κ ∘ₘ ν := by
    have H := congrArg (fun z => @Measure.snd X DAlg B.σ _ z) hj
    rw [Measure.snd_compProd] at H
    rw [← H]
    letI : MeasurableSpace (X×DAlg) := B.σ.prod inferInstance
    symm
    change @Measure.map (X×DAlg) DAlg (B.σ.prod inferInstance) _ Prod.snd
      (@Measure.map X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) μ) = _
    have hd' : @Measurable X (X×DAlg) m₀ (B.σ.prod inferInstance) (fun x => (x,d x)) := (measurable_id'' B.le).prodMk hd
    exact Measure.map_map (@measurable_snd X DAlg B.σ _) hd'
  change κ x = μ.map d
  rw [hMarg]
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable]
  have H := eq_const_of_measurable_bot (@Kernel.measurable_coe X DAlg B.σ _ κ s hs)
  rw [show (fun y => κ y s) = fun _ => κ x s from by
    obtain ⟨c,hc⟩ := H
    exact hc.trans (funext (fun _ => (congrFun hc x).symm))]
  simp
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal
theorem finite_wild_line_sampling {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X DAlg) [IsMarkovKernel κ]
    (hInv :
      letI : Countable ComplexAlg := complexAlg_countable
      ∀ a : ComplexAlg, ‖(a:ℂ)‖=1 →
        ((conditionalDifference κ) ∘ₘ μ).map (fun d => a • d) = (conditionalDifference κ) ∘ₘ μ)
    (hWild :
      letI : Countable ComplexAlg := complexAlg_countable
      ((conditionalDifference κ) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)=0)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin M → RealAlg, (∀ i, |(a i:ℝ)| ≤ 2) ∧
      ∀ (i j : Fin M) (l k : Fin N), i ≠ j → l ≠ k →
        ∫ x, ‖∫ χ, cv χ ((l:ℕ) • (ri (a i)-ri (a j)) - (k:ℕ) • (ri (a i)-ri (a j))) ∂κ x‖^2 ∂μ < ε := by
  classical
  letI : Countable ComplexAlg := complexAlg_countable
  let δ := (conditionalDifference κ) ∘ₘ μ
  letI : IsMarkovKernel (conditionalDifference κ) := conditionalDifference_markov κ
  let I := (Fin M × Fin M) × (Fin N × Fin N)
  let S : Finset I := Finset.univ.filter (fun u => u.1.1 ≠ u.1.2 ∧ u.2.1 ≠ u.2.2)
  let c (u : I) := (((u.1.1.val:ℕ):ComplexAlg)-((u.1.2.val:ℕ):ComplexAlg)) *
    (((u.2.1.val:ℕ):ComplexAlg)-((u.2.2.val:ℕ):ComplexAlg))
  have hc : ∀ i ∈ S, c i ≠ 0 := by
    intro i hi
    have H := (Finset.mem_filter.mp hi).2
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => H.1 (Fin.ext (Nat.cast_injective h))))
      (sub_ne_zero.mpr (fun h => H.2 (Fin.ext (Nat.cast_injective h))))
  have hRe (z : ComplexAlg) :
    (∫ χ : DAlg, cv χ z ∂δ).re = ∫ x, ‖∫ χ, cv χ z ∂κ x‖^2 ∂μ := by
    rw [conditionalDifference_global_integral μ κ,integral_complex_ofReal,Complex.ofReal_re]
    simp [Complex.sq_norm]
  have hnR : (0:RealAlg) < ((M+1:ℕ):RealAlg) := by positivity
  let R : RealAlg := 1/(8*((M+1:ℕ):RealAlg))
  have hr0 : 0<R := div_pos zero_lt_one (mul_pos (by norm_num) hnR)
  have hr : R ≤ 1/4 := by
    dsimp [R]
    rw [div_le_div_iff₀ (by positivity) (show (0:RealAlg)<4 by norm_num)]
    have hc : (1:RealAlg) ≤ ((M+1:ℕ):RealAlg) := by exact_mod_cast Nat.succ_pos M
    linarith
  let L : ℕ := 16*(M+1)
  have hL : 0<L := by dsimp [L]; positivity
  have hR : (1:RealAlg)/(L:RealAlg) ≤ R/2 := by
    dsimp [L,R]
    push_cast
    field_simp
    ring_nf
    rfl
  obtain ⟨t,ht,ht'⟩ := algebraic_line_small_simultaneous S δ hInv hWild c hc
    (by intro i hi t; change 0 ≤ (∫ χ : DAlg, cv χ (c i*ri t) ∂δ).re; rw [hRe]; positivity)
    hr0 hr L hL hR ε hε
  let a (i : Fin M) := (i.val:RealAlg)*t
  have hab (i : Fin M) : |(a i:ℝ)| ≤ 2 := by
    have htC : |(t:ℝ)| < 1/(8*((M:ℝ)+1)) := by
      change |t| < 1/(8*((M+1:ℕ):RealAlg)) at ht
      exact_mod_cast ht
    have hi : ((i.val:ℕ):ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show i.val≤M+1 by omega)
    rw [show (a i:ℝ) = (i.val:ℝ)*(t:ℝ) by simp [a],abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ ((M:ℝ)+1)*(1/(8*((M:ℝ)+1))) := mul_le_mul hi htC.le (abs_nonneg _) (by positivity)
      _ = 1/8 := by field_simp
      _ ≤ 2 := by norm_num
  refine ⟨a,hab,?_⟩
  intro i j l k hij hlk
  let q : I := ((i,j),(l,k))
  have hq : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hlk⟩
  have H := ht' q hq
  change (∫ χ : DAlg, cv χ (c q*ri t) ∂δ).re < ε at H
  rw [hRe] at H
  have Eq : (l:ℕ) • (ri (a i)-ri (a j)) - (k:ℕ) • (ri (a i)-ri (a j))=c q*ri t := by
    simp [a,c,q,nsmul_eq_mul]
    ring
  simpa only [Eq] using H
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
noncomputable def relativeCharKernel {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) (b : X → DAlg) (_hb : Measurable b) :
    Kernel X DAlg := Kernel.map (factorKernel μ A) b
instance relativeCharKernel_markov {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) (b : X → DAlg) (hb : Measurable b) :
    IsMarkovKernel (relativeCharKernel μ A b hb) := Kernel.IsMarkovKernel.map _ hb
def RelativeWildGood {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [SMul G X] (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) (r : G → ComplexAlg) : Prop :=
  letI : Countable ComplexAlg := complexAlg_countable
  ∀ (b : X → DAlg) (hb : Measurable b),
    (∀ a, ∀ᵐ x ∂μ, b (a • x) = r a • b x) →
    μ.map b (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0 →
    ((conditionalDifference (relativeCharKernel μ A b hb)) ∘ₘ μ)
      (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg) = 0
theorem relative_wild_good_transport {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [SMul G X] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (B : FactorTag X) (r : G → ComplexAlg) (hr : ∀ a, ‖(r a:ℂ)‖=1)
    (hrsurj : ∀ z : ComplexAlg, ‖(z:ℂ)‖=1 → ∃ a : G, r a=z)
    (hTwo : ∀ x : RealAlg, |(x:ℝ)| ≤ 2 → ∃ a b : G, r a + r b = ri x)
    (hT : ∀ a : G, MeasurePreserving (fun x : X => a • x) μ μ)
    (hκB : ∀ a : G, ∀ᵐ x ∂μ, factorKernel μ B (a • x) =
      (factorKernel μ B x).map (fun y : X => a • y))
    (hApprox : ∀ (U : Finset (Fin 2 →₀ ℕ)) (H : X → (↑U → ℂ)),
      @Measurable X _ B.σ _ H → (∃ R : ℝ, ∀ x, ‖H x‖ ≤ R) →
      ∀ δ : ℝ, 0 < δ → ∃ A : FactorTag X, A.σ ≤ B.σ ∧ RelativeWildGood μ A r ∧
        (∀ a : G, ∀ᵐ x ∂μ, factorKernel μ A (a • x) =
          (factorKernel μ A x).map (fun y : X => a • y)) ∧
        ∃ (J : Type) (_ : Fintype J) (Q : J → X → (↑U → ℂ)),
        (∀ j, Measurable (Q j)) ∧ ∀ a : G, ∃ j : X → J, @Measurable X J A.σ ⊤ j ∧
          μ.real {x | δ ≤ dist (H (a • x)) (Q (j x) x)} ≤ 1/10000) :
    RelativeWildGood μ B r := by
  letI : Countable ComplexAlg := complexAlg_countable
  intro d hd hde hdWild
  let C : Set DAlg := ↑(ordinary (F:=ComplexAlg) (T:=Circle))
  let ν := μ.trim B.le
  letI : @IsProbabilityMeasure X B.σ ν := ⟨by
    change (μ.trim B.le) univ = 1
    rw [trim_measurableSet_eq B.le MeasurableSet.univ,measure_univ]⟩
  let κB := factorToKernel μ B d hd
  letI : @IsMarkovKernel X DAlg B.σ _ κB := factorToKernel_markov μ B d hd
  have he (x : X) : κB x = relativeCharKernel μ B d hd x :=
    (@Kernel.map_apply X X B.σ m₀ DAlg _ _ _ hd x).trans
      ((Kernel.map_apply _ hd x : relativeCharKernel μ B d hd x = _).symm)
  have hEq : @Measure.bind X DAlg B.σ _ ν (@conditionalDifference X ComplexAlg B.σ _ κB) =
      (conditionalDifference (relativeCharKernel μ B d hd)) ∘ₘ μ := by
    ext s hs
    have Hm : @Measurable X ℝ≥0∞ B.σ _ (fun x => (@conditionalDifference X ComplexAlg B.σ _ κB) x s) :=
      @Kernel.measurable_coe X DAlg B.σ _ (@conditionalDifference X ComplexAlg B.σ _ κB) s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_trim B.le Hm]
    apply lintegral_congr
    intro x
    have hΔ : Measurable (fun p : DAlg×DAlg => p.1-p.2) := continuous_difference.measurable
    simp only [conditionalDifference,Kernel.map_apply _ hΔ,Kernel.prod_apply,he]
  by_contra hn
  have hPos : 0 < ∫⁻ p, @cosetMass X B.σ κB p ∂(ν ⊗ₘ κB) := by
    rw [← @conditionalDifference_ordinary_mass X B.σ ν _ κB _,hEq]
    exact pos_iff_ne_zero.mpr hn
  obtain ⟨m,b,β,hβMk,hm,hb,hbe,hbWild,hβe,hβc,hβm⟩ :=
    finite_center_packet μ B r hr hd hde hdWild (fun a => (hT a).measurable) hκB hPos
  let β' : Kernel X DAlg := Kernel.comap β (fun x : X => x) (measurable_id'' B.le)
  letI : @IsMarkovKernel X DAlg B.σ _ β := hβMk
  letI : IsMarkovKernel β' := Kernel.IsMarkovKernel.comap β (measurable_id'' B.le)
  let N := 32*m^2+1
  have hN : 0<N := by dsimp [N]; positivity
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hNbig : (8:ℝ)/N ≤ 1/(4*(m:ℝ)^2) := by
    apply (div_le_div_iff₀ hNR (by positivity)).mpr
    dsimp [N]
    push_cast
    linarith
  obtain ⟨U,δ,hδ,hDetach⟩ := close_measurePhase_support (Z:=DAlg) hm (ρ:=1/(8*N)) (by positivity)
  let H (x : X) := measurePhaseVector (fun χ : DAlg => χ 1) m U (β x)
  have hHm : @Measurable X _ B.σ _ H :=
    @measurePhase_kernel_measurable X DAlg B.σ _ _ (fun u =>
      ((onePhaseMoment_continuous u).comp (continuous_eval (T:=Circle) (1:ComplexAlg))).measurable.stronglyMeasurable) _ _ β
  have hHB (x : X) : ‖H x‖ ≤ m := by
    letI : IsProbabilityMeasure (β x) := @IsMarkovKernel.isProbabilityMeasure X DAlg B.σ _ β hβMk x
    exact measurePhase_norm_le _ _ _ _
  obtain ⟨A,hAB,hGood,hκA,J,hJ,Q,hQ,hApp⟩ := hApprox U H hHm ⟨m,hHB⟩ (δ/2) (by positivity)
  let κA : Kernel X DAlg := relativeCharKernel μ A b hb
  have hκA' (x : X) : κA x = (factorKernel μ A x).map b := Kernel.map_apply _ hb x
  have hWild : ((conditionalDifference κA) ∘ₘ μ) C = 0 := hGood b hb hbe hbWild
  have hInv (z : ComplexAlg) (hz : ‖(z:ℂ)‖=1) :
      ((conditionalDifference κA) ∘ₘ μ).map (fun d => z • d) = (conditionalDifference κA) ∘ₘ μ := by
    obtain ⟨a,rfl⟩ := hrsurj z hz
    refine conditionalDifference_invariant μ κA (r a) _ (hT a) ?_
    simp_rw [hκA']
    exact factorKernel_map_equivariance μ A hb (hT a).measurable ((continuous_eval_scalar (T:=Circle) (r a)).measurable)
      (hκA a) (hbe a)
  letI : Fintype J := hJ
  let M := 20*m^2*(Fintype.card (J×J))+1
  have hM : 20*m^2*(Fintype.card (J×J)) < M := by dsimp [M]; omega
  let ε := (1/(N:ℝ))^2/(4*((M:ℝ)^2*(N:ℝ)^2+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨a,ha,ha'⟩ := finite_wild_line_sampling μ κA hInv hWild M N hε
  choose v w hvw using (fun i => hTwo (a i) (ha i))
  have hHrot (g : G) : (fun x => H (g • x)) =ᵐ[μ]
      (fun x => measurePhaseVector (fun χ : DAlg => χ (r g)) m U (β' x)) := by
    filter_upwards [hβe g] with x hx
    dsimp only [H,β']
    rw [hx,Kernel.comap_apply]
    funext u
    unfold measurePhaseVector
    have hme : AEStronglyMeasurable (fun χ : DAlg => onePhaseMoment u.1 (χ 1))
        (Measure.map (fun z : DAlg => r g • z) (β x)) :=
      ((onePhaseMoment_continuous u).comp (continuous_eval (T:=Circle) 1)).measurable.aestronglyMeasurable
    rw [integral_map (continuous_eval_scalar (T:=Circle) (r g)).measurable.aemeasurable hme]
    simp [smulChar_apply]
  choose j hj hj' using (fun i => hApp (v i))
  choose k hk hk' using (fun i => hApp (w i))
  have hA (i : Fin M) : μ.real {x | δ/2 ≤ dist (measurePhaseVector (fun χ : DAlg => χ (r (v i))) m U (β' x)) (Q (j i x) x)} ≤ 1/10000 := by
    have H₀ : {x | δ/2 ≤ dist (measurePhaseVector (fun χ : DAlg => χ (r (v i))) m U (β' x)) (Q (j i x) x)} =ᵐ[μ]
      {x | δ/2 ≤ dist (H (v i • x)) (Q (j i x) x)} := (hHrot (v i)).mono (fun x hx =>
        congrArg (fun z => δ/2 ≤ dist z (Q (j i x) x)) hx.symm)
    rw [measureReal_congr H₀]
    exact hj' i
  have hB (i : Fin M) : μ.real {x | δ/2 ≤ dist (measurePhaseVector (fun χ : DAlg => χ (r (w i))) m U (β' x)) (Q (k i x) x)} ≤ 1/10000 := by
    have H₀ : {x | δ/2 ≤ dist (measurePhaseVector (fun χ : DAlg => χ (r (w i))) m U (β' x)) (Q (k i x) x)} =ᵐ[μ]
      {x | δ/2 ≤ dist (H (w i • x)) (Q (k i x) x)} := (hHrot (w i)).mono (fun x hx =>
        congrArg (fun z => δ/2 ≤ dist z (Q (k i x) x)) hx.symm)
    rw [measureReal_congr H₀]
    exact hk' i
  refine finite_phase_relative_fiber μ A B hAB β' b hb hβc hm hN hNbig hβm U hδ hDetach
    J Q hQ M hM (r ∘ v) (r ∘ w) j k hj hk hA hB ?_
  intro i j l k hij hlk
  simpa only [Function.comp_apply,hvw,← hκA'] using (ha' i j l k hij hlk).le
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
theorem relative_wild_good_bot {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [SMul G X] (μ : Measure X) [IsProbabilityMeasure μ] (r : G → ComplexAlg)
    (rr : ∀ z : ComplexAlg, ‖(z:ℂ)‖=1 → ∃ g, r g=z)
    (hT : ∀ a : G, MeasurePreserving (fun x : X => a • x) μ μ) :
    RelativeWildGood μ ⟨⊥,bot_le⟩ r := by
  letI : Countable ComplexAlg := complexAlg_countable
  intro b hb he hbw
  let C : Set DAlg := ↑(ordinary (F:=ComplexAlg) (T:=Circle))
  let ν := μ.map b
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hb.aemeasurable
  have hn (i : ℕ) : rotation i≠0 := by
    intro hi
    have H := rotation_norm i
    rw [hi,(algebraicClosure ℚ ℂ).coe_zero,norm_zero] at H
    exact zero_ne_one H
  have hν (i : ℕ) : ν.map (fun d => rotation i • d)=ν := by
    obtain ⟨g,hg⟩ := rr _ (rotation_norm i)
    rw [← hg]
    have hm : Measurable (fun d : DAlg => r g • d) :=
      (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) (r g)).measurable
    change (μ.map b).map (fun d => r g • d)=μ.map b
    have H : (fun y : X => r g • b y) =ᵐ[μ] fun y => b (g • y) := Filter.EventuallyEq.symm (he g)
    rw [Measure.map_map hm hb]
    change μ.map (fun y : X => r g • b y)=μ.map b
    rw [Measure.map_congr H]
    change μ.map (b ∘ (fun y : X => g • y))=μ.map b
    rw [← Measure.map_map hb (hT g).measurable,(hT g).map_eq]
  have hW := wild_difference (T:=Circle) ν rotation rotation_injective hn hν hbw
  let κ := relativeCharKernel μ ⟨⊥,bot_le⟩ b hb
  have hκ (x : X) : κ x = ν := by
    change (Kernel.map (factorKernel μ ⟨⊥,bot_le⟩) b) x = _
    rw [Kernel.map_apply _ hb]
    exact ((@Kernel.map_apply X X ⊥ m₀ DAlg _ _ _ hb x).symm).trans (factorToKernel_bot_eq μ hb x)
  let Δ := fun p : DAlg×DAlg => p.1-p.2
  have hmΔ : Measurable Δ := continuous_difference.measurable
  change ((conditionalDifference κ) ∘ₘ μ) C = 0
  rw [Measure.bind_apply (measurable_ordinary (F:=ComplexAlg) (T:=Circle))
    (conditionalDifference κ).aemeasurable]
  have H (x : X) : conditionalDifference κ x C = 0 := by
    rw [conditionalDifference,Kernel.map_apply' _ hmΔ _ measurable_ordinary,Kernel.prod_apply,hκ]
    convert hW using 2
    ext p
    change p.1-p.2 ∈ ordinary ↔ p.2-p.1 ∈ ordinary
    rw [← neg_sub]
    exact Submodule.neg_mem_iff _
  rw [show (fun x => conditionalDifference κ x C) = fun _=>0 from funext H,lintegral_zero]
end D706
namespace D706
section ProductTensor
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
theorem tensor_memLp_two {f : X → ℂ} {g : Y → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : X × Y => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.1.comp_fst).mul (hg.1.comp_snd))).mpr
  change Integrable (fun p : X × Y => ‖f p.1 * g p.2‖ ^ 2) (μ.prod ν)
  simp only [norm_mul,mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).smul_prod
    ((memLp_two_iff_integrable_sq_norm hg.1).mp hg)
noncomputable def tensorL2 (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (tensor_memLp_two (Lp.memLp f) (Lp.memLp g)).toLp _
theorem tensorL2_coe (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tensorL2 f g =ᵐ[μ.prod ν] fun p => f p.1 * g p.2 :=
  MemLp.coeFn_toLp _
theorem L2_norm_sq_integral {A : Type*} [MeasurableSpace A] {η : Measure A} (f : Lp ℂ 2 η) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂η := by
  have H := norm_sq_eq_re_inner (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at H
  rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)] at H
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using H
end ProductTensor
open Set
end D706
namespace D706
open Set InnerProductSpace
section GeneralRectangle
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
def rectangleIndicators : Set (Lp ℂ 2 ρ) :=
  {z | ∃ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
    z = indicatorConstLp (μ:=ρ) 2 (hs.prod ht) (measure_ne_top _ _) (1:ℂ)}
theorem rectangleIndicator_dense :
    (Submodule.span ℂ (rectangleIndicators ρ)).topologicalClosure = ⊤ := by
  let S := (Submodule.span ℂ (rectangleIndicators ρ))
  change S.topologicalClosure = ⊤
  letI : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro k hk
  have hr {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ p in s ×ˢ t, k p ∂ρ = 0 := by
    let j := indicatorConstLp (μ:=ρ) 2 (hs.prod ht) (measure_ne_top _ _) (1:ℂ)
    have hj : j ∈ S := Submodule.subset_span ⟨s,t,hs,ht,rfl⟩
    have H := (Submodule.mem_orthogonal _ _).mp hk _ (S.le_topologicalClosure hj)
    rw [MeasureTheory.L2.inner_def] at H
    rw [← integral_indicator (hs.prod ht)]
    refine (integral_congr_ae ?_).trans H
    filter_upwards [indicatorConstLp_coeFn (μ:=ρ) (p:=2) (hs:=hs.prod ht)
      (hμs:=measure_ne_top ρ (s ×ˢ t)) (c:=(1:ℂ))] with x hx
    change j x = _ at hx
    rw [hx]
    by_cases h : x ∈ s ×ˢ t <;> simp [h,RCLike.inner_apply]
  have hi : Integrable k ρ := (Lp.memLp k).integrable (by norm_num)
  have huniv : ∫ p, k p ∂ρ = 0 := by
    simpa using hr (s:=Set.univ) (t:=Set.univ) .univ .univ
  have H (s : Set (X × Y)) (hs : MeasurableSet s) : ∫ p in s, k p ∂ρ = 0 := by
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic _ hset =>
      obtain ⟨s,hs,t,ht,rfl⟩ := hset
      exact hr hs ht
    | compl _ hs ih => rw [setIntegral_compl hs hi, huniv,ih,sub_zero]
    | iUnion f hd hm ih => rw [integral_iUnion hm hd hi.integrableOn]; simp [ih]
  exact Lp.ext ((hi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => H s hs)).trans
    (Lp.coeFn_zero _ _ _).symm)
end GeneralRectangle
end D706
namespace D706
open Set Filter
structure RectPiece (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  left : Set X
  right : Set Y
  left_meas : MeasurableSet left
  right_meas : MeasurableSet right
  weight : ℂ
namespace RectPiece
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
noncomputable def eval (r : RectPiece X Y) : X × Y → ℂ :=
  (r.left ×ˢ r.right).indicator (fun _ => r.weight)
theorem measurable_eval (r : RectPiece X Y) : Measurable r.eval :=
  measurable_const.indicator (r.left_meas.prod r.right_meas)
theorem eval_bound (r : RectPiece X Y) (p : X × Y) : ‖r.eval p‖ ≤ ‖r.weight‖ := by
  by_cases h : p ∈ r.left ×ˢ r.right <;> simp [eval,h]
noncomputable def series (l : List (RectPiece X Y)) (p : X × Y) :=
  (l.map (fun r => r.eval p)).sum
theorem series_measurable (l : List (RectPiece X Y)) : Measurable (series l) := by
  induction l with
  | nil => exact measurable_const
  | cons r l ih => exact r.measurable_eval.add ih
theorem series_bound (l : List (RectPiece X Y)) (p : X × Y) :
    ‖series l p‖ ≤ (l.map (fun r => ‖r.weight‖)).sum := by
  induction l with
  | nil => simp [series]
  | cons r l ih =>
    exact (norm_add_le _ _).trans (add_le_add (r.eval_bound p) ih)
theorem series_append (u v : List (RectPiece X Y)) (p : X × Y) :
    series (u ++ v) p = series u p + series v p := by simp [series]
theorem series_smul (c : ℂ) (l : List (RectPiece X Y)) (p : X × Y) :
    series (l.map (fun r => {r with weight := c*r.weight})) p = c * series l p := by
  induction l with
  | nil => simp [series]
  | cons r l ih =>
    have H : ({r with weight := c*r.weight} : RectPiece X Y).eval p = c*r.eval p := by
      by_cases h : p ∈ r.left ×ˢ r.right <;> simp [eval,h]
    simp only [series,List.map_cons,List.sum_cons] at ih ⊢
    rw [H,ih,mul_add]
theorem span_rectangle_as_series (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (k : Lp ℂ 2 ρ) (hk : k ∈ Submodule.span ℂ (rectangleIndicators ρ)) :
    ∃ l : List (RectPiece X Y), (k : X × Y → ℂ) =ᵐ[ρ] series l := by
  induction hk using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨s,t,hs,ht,rfl⟩ := hj
    refine ⟨[⟨s,t,hs,ht,1⟩],?_⟩
    filter_upwards [indicatorConstLp_coeFn (μ:=ρ) (p:=2) (hs:=hs.prod ht)
      (hμs:=measure_ne_top ρ _) (c:=(1:ℂ))] with p hp
    simpa [series,eval] using hp
  | zero => exact ⟨[], Lp.coeFn_zero _ _ _⟩
  | add u v _ _ hu hv =>
    obtain ⟨l,hl⟩ := hu
    obtain ⟨m,hm⟩ := hv
    refine ⟨l++m,?_⟩
    filter_upwards [Lp.coeFn_add u v,hl,hm] with p ha hp hq
    change (u+v) p = u p + v p at ha
    rw [ha,hp,hq,series_append]
  | smul c u _ hu =>
    obtain ⟨l,hl⟩ := hu
    refine ⟨l.map (fun r => {r with weight := c*r.weight}),?_⟩
    filter_upwards [Lp.coeFn_smul c u,hl] with p ha hp
    change (c • u) p = c * u p at ha
    rw [ha,hp,series_smul]
theorem series_approximation (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    {K : X × Y → ℂ} (hK : MemLp K 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (RectPiece X Y), ∫ p, ‖K p - series l p‖^2 ∂ρ < ε^2 := by
  let k := hK.toLp K
  let S := (Submodule.span ℂ (rectangleIndicators ρ))
  have hk : k ∈ closure (↑S : Set (Lp ℂ 2 ρ)) := by
    change k ∈ S.topologicalClosure
    rw [rectangleIndicator_dense]
    trivial
  obtain ⟨j,hj,hclose⟩ := Metric.mem_closure_iff.mp hk ε hε
  obtain ⟨l,hl⟩ := span_rectangle_as_series ρ j hj
  refine ⟨l,?_⟩
  have he : (∫ p, ‖K p - series l p‖^2 ∂ρ) = ‖k-j‖^2 := by
    rw [L2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub k j, hK.coeFn_toLp, hl] with p hp hkp hjp
    change (k-j) p = k p - j p at hp
    change k p = K p at hkp
    rw [hp,hkp,hjp]
  rw [he]
  rw [dist_eq_norm] at hclose
  exact pow_lt_pow_left₀ hclose (norm_nonneg _) (by norm_num)
end RectPiece
end D706
namespace D706
open MeasureTheory ProbabilityTheory Set Filter Function
section FactoredKernel
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel Z Y) [IsMarkovKernel κ]
    (π : X → Z) (hπ : Measurable π)
noncomputable def pieceCoefficient (r : RectPiece X Y) (f : Y → ℂ) (z : Z) :=
  ∫ y, (r.right.indicator (fun _ => r.weight)) y * f y ∂κ z
theorem pieceCoefficient_measurable (r : RectPiece X Y) (f : Y → ℂ) (hf : Measurable f) :
    Measurable (pieceCoefficient κ r f) := by
  have H := (measurable_const.indicator r.right_meas : Measurable (r.right.indicator (fun _ => r.weight))).mul hf
  exact (H.stronglyMeasurable.integral_kernel (κ:=κ)).measurable
noncomputable def seriesAction (l : List (RectPiece X Y)) (f : Y → ℂ) (x : X) :=
  (l.map (fun r => (r.left.indicator (fun _ => (1:ℂ))) x * pieceCoefficient κ r f (π x))).sum
theorem piece_action (r : RectPiece X Y) (f : Y → ℂ) (x : X) :
    actRelativeKernel (κ.comap π hπ) r.eval f x =
      (r.left.indicator (fun _ => (1:ℂ))) x * pieceCoefficient κ r f (π x) := by
  let g := r.left.indicator (fun _ => (1:ℂ))
  let v := r.right.indicator (fun _ => r.weight)
  have he : r.eval = fun p => g p.1 * v p.2 := by
    funext p
    by_cases h1 : p.1 ∈ r.left <;> by_cases h2 : p.2 ∈ r.right <;>
      simp [RectPiece.eval,g,v,h1,h2]
  rw [he,actRelativeKernel_tensor]
  rfl
theorem series_action_eq (l : List (RectPiece X Y)) (f : Y → ℂ) (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ y, ‖f y‖ ≤ B) (x : X) :
    actRelativeKernel (κ.comap π hπ) (RectPiece.series l) f x =
      seriesAction κ π l f x := by
  induction l with
  | nil =>
    simp [actRelativeKernel, RectPiece.series,seriesAction]
  | cons r l ih =>
    have H (g : X × Y → ℂ) (hg : Measurable g) (a : ℝ) (ha : ∀ p, ‖g p‖ ≤ a) :
        Integrable (fun y => g (x,y)*f y) (κ (π x)) :=
      bounded_measurable_integrable _ ((hg.comp (measurable_const.prodMk measurable_id)).mul hf)
        (fun y => by rw [norm_mul,mul_comm (‖g (x,y)‖)]; exact mul_le_mul (hfB y) (ha _) (norm_nonneg _) hB)
    have h1 := H r.eval r.measurable_eval _ r.eval_bound
    have h2 := H (RectPiece.series l) (RectPiece.series_measurable l) _ (RectPiece.series_bound l)
    have hc : actRelativeKernel (κ.comap π hπ) (RectPiece.series (r::l)) f x =
        actRelativeKernel (κ.comap π hπ) r.eval f x +
        actRelativeKernel (κ.comap π hπ) (RectPiece.series l) f x := by
      change (∫ y, (r.eval (x,y) + RectPiece.series l (x,y))*f y ∂κ (π x)) = _
      simp_rw [add_mul]
      exact integral_add h1 h2
    rw [hc,piece_action κ π hπ,ih]
    simp [seriesAction]
theorem uniform_kernel_rectangle_approx (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X × Y → ℂ} (hK : Measurable K) {A : ℝ} (hA : 0 ≤ A)
    (hKA : ∀ p, ‖K p‖ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (RectPiece X Y), ∀ f : Y → ℂ, Measurable f →
      (∀ y, ‖f y‖ ≤ 1) →
      ∫ x, ‖actRelativeKernel (κ.comap π hπ) K f x - seriesAction κ π l f x‖^2 ∂μ < ε^2 := by
  let η := κ.comap π hπ
  have K2 : MemLp K 2 (μ ⊗ₘ η) :=
    MemLp.of_bound hK.aestronglyMeasurable A (Eventually.of_forall hKA)
  obtain ⟨l,hl⟩ := RectPiece.series_approximation (μ ⊗ₘ η) K2 hε
  refine ⟨l, fun f hf hb => ?_⟩
  let B := (l.map (fun r => ‖r.weight‖)).sum
  have hB (p : X × Y) : ‖RectPiece.series l p‖ ≤ B := RectPiece.series_bound l p
  have hnB : 0 ≤ B := List.sum_nonneg (fun a ha => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg _)
  have H (p : X × Y) : ‖(K - RectPiece.series l) p‖ ≤ A+B :=
    (norm_sub_le _ _).trans (add_le_add (hKA p) (hB p))
  change (∫ x, ‖actRelativeKernel η K f x - seriesAction κ π l f x‖^2 ∂μ) < _
  simp_rw [← series_action_eq κ π hπ l f hf zero_le_one hb]
  change (∫ x, ‖actRelativeKernel η K f x - actRelativeKernel η (RectPiece.series l) f x‖^2 ∂μ) < _
  simp_rw [actRelativeKernel_sub η hK (RectPiece.series_measurable l) hf zero_le_one hKA hB hb]
  exact ((actRelativeKernel_L2_le η μ (hK.sub (RectPiece.series_measurable l)) hf
    (add_nonneg hA hnB) zero_le_one H hb).trans_lt (by simpa using hl))
end FactoredKernel
end D706
open Set Metric
namespace D706
theorem finite_measurable_net {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : Fin (n+1) → E) (i : E → Fin (n+1)),
      Measurable i ∧ (∀ j, g j ∈ S) ∧ ∀ x ∈ S, dist x (g (i x)) < ε := by
  classical
  let U (x : S) := ball x.1 ε
  have H : S ⊆ ⋃ x : S, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self hε⟩
  obtain ⟨F,hF⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) H
  have hfne : F.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hF hx)
    exact ⟨j,(mem_iUnion.mp hj).1⟩
  obtain ⟨n,hn⟩ : ∃ n, F.card=n+1 := ⟨F.card-1, by have := F.card_pos.mpr hfne; omega⟩
  let e : Fin (n+1) ≃ F := (finCongr hn.symm).trans F.equivFin.symm
  let g (j : Fin (n+1)) : E := (e j).1.1
  have hg (j : Fin (n+1)) : g j ∈ S := (e j).1.2
  have hcov (x : E) (hx : x ∈ S) : ∃ j : Fin (n+1), dist x (g j)<ε := by
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hf,hb⟩ := mem_iUnion.mp hc
    exact ⟨e.symm ⟨c,hf⟩, by simpa [g,U] using hb⟩
  let P (x : E) (k : ℕ) := ∃ h : k < n+1, x ∈ S → dist x (g ⟨k,h⟩)<ε
  have hP (x : E) : ∃ k, P x k := by
    by_cases hx : x ∈ S
    · obtain ⟨j,hj⟩ := hcov x hx
      exact ⟨j.1,j.2,fun _ => hj⟩
    · exact ⟨0,by omega, fun h => (hx h).elim⟩
  let i (x : E) : Fin (n+1) := ⟨Nat.find (hP x),(Nat.find_spec (hP x)).choose⟩
  refine ⟨n,g,i,?_,hg,?_⟩
  · have hm : Measurable (fun x => Nat.find (hP x)) := by
      apply measurable_find
      intro k
      by_cases hk : k < n+1
      · have he : {x | P x k} = Sᶜ ∪ ball (g ⟨k,hk⟩) ε := by
          ext x
          change (∃ h : k < n+1, x ∈ S → dist x (g ⟨k,h⟩) < ε) ↔ _
          exact ⟨fun ⟨h,h'⟩ => (imp_iff_not_or.mp h'), fun h' => ⟨hk,imp_iff_not_or.mpr h'⟩⟩
        rw [he]
        exact hS.isClosed.measurableSet.compl.union Metric.isOpen_ball.measurableSet
      · have he : {x | P x k} = ∅ := by
          ext x
          exact ⟨fun ⟨h,_⟩ => (hk h).elim,False.elim⟩
        rw [he]
        exact MeasurableSet.empty
    apply measurable_to_countable'
    intro j
    have H : i ⁻¹' ({j} : Set (Fin (n+1))) = (fun x => Nat.find (hP x)) ⁻¹' ({j.1} : Set ℕ) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    rw [H]
    exact hm (measurableSet_singleton _)
  · intro x hx
    exact (Nat.find_spec (hP x)).choose_spec hx
end D706
namespace D706
open Set Metric
open scoped BigOperators
theorem finite_coeff_quantization {I : Type*} [Fintype I] {X Y : Type*} [MeasurableSpace X]
    (H : I → Y → ℂ) (M : I → ℝ) (hM : ∀ i, 0 ≤ M i) (hH : ∀ i y, ‖H i y‖ ≤ M i)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ (n : ℕ) (Q : Fin (n+1) → I → ℂ),
      ∀ b : X → I → ℂ, Measurable b → (∀ x i, ‖b x i‖≤B) →
        ∃ j : X → Fin (n+1), Measurable j ∧ ∀ x y,
          ‖(∑ k, b x k * H k y) - ∑ k, Q (j x) k * H k y‖ < δ := by
  let S : Set (I → ℂ) := {v | ∀ k, v k ∈ Metric.closedBall 0 B}
  have hc : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hn : S.Nonempty := ⟨0,fun _ => by simpa [Metric.mem_closedBall] using hB⟩
  let C := (∑ k, M k)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => hM k)
  let ε := δ/(C+1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨n,Q,i,hi,_,hcover⟩ := finite_measurable_net hc hn hε
  refine ⟨n,Q,?_⟩
  intro b hb hbb
  refine ⟨i ∘ b,hi.comp hb,?_⟩
  intro x y
  have t := hcover (b x) (fun k => by simpa [Metric.mem_closedBall,dist_eq_norm] using hbb x k)
  rw [dist_eq_norm] at t
  have hin (k : I) : ‖b x k-Q (i (b x)) k‖ ≤ ε := (norm_le_pi_norm (b x-Q (i (b x))) k).trans t.le
  calc
    _ = ‖∑ k, (b x k - Q (i (b x)) k) * H k y‖ := by
      simp only [Function.comp_apply,Finset.sum_sub_distrib,sub_mul]
    _ ≤ ∑ k, ‖(b x k - Q (i (b x)) k) * H k y‖ := norm_sum_le _ _
    _ ≤ ∑ k, ε * M k := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset I)) => by
      rw [norm_mul]
      exact mul_le_mul (hin k) (hH k y) (norm_nonneg _) hε.le)
    _ = ε*C := (Finset.mul_sum _ _ _).symm
    _ < δ := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (show 0 < C+1 by linarith)]
      nlinarith
end D706
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace D706
section RelativeSet
structure BaseSigma (X : Type*) [m₀ : MeasurableSpace X] where
  σ : MeasurableSpace X
  le : σ ≤ m₀
variable {X G : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : BaseSigma X) (T : G → X → X)
def RelativeSetApprox (A : Set X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ (I : Type) (_ : Fintype I) (C : I → Set X), (∀ i, MeasurableSet (C i)) ∧
    ∀ g, ∃ i : X → I, @Measurable X I m.σ ⊤ i ∧
      μ ((T g ⁻¹' A) ∆ {x | x ∈ C (i x)}) < ε
theorem relativeSetApprox_empty :
    RelativeSetApprox μ m T ∅ := by
  intro ε he
  refine ⟨Unit, inferInstance, (fun _ => ∅), (fun _ => .empty),
    (fun g => ⟨fun _ => (), measurable_const,?_⟩)⟩
  simpa using he
theorem relativeSetApprox_compl {A : Set X} (h : RelativeSetApprox μ m T A) :
    RelativeSetApprox μ m T Aᶜ := by
  intro ε he
  obtain ⟨I,hi,C,hC,h⟩ := h ε he
  refine ⟨I,hi,(fun j => (C j)ᶜ),(fun j => (hC j).compl),?_⟩
  intro g
  obtain ⟨i,hi,hi'⟩ := h g
  refine ⟨i,hi,?_⟩
  change μ ((T g ⁻¹' Aᶜ) ∆ {x | x ∉ C (i x)}) < ε
  rw [preimage_compl]
  exact (by rw [show {x | x ∉ C (i x)} = ({x | x ∈ C (i x)})ᶜ from rfl, compl_symmDiff_compl]; exact hi')
theorem relativeSetApprox_union {A B : Set X} (hA : RelativeSetApprox μ m T A)
    (hB : RelativeSetApprox μ m T B) :
    RelativeSetApprox μ m T (A∪B) := by
  intro ε he
  have hh : 0 < ε/2 := ENNReal.half_pos he.ne'
  obtain ⟨I,hI,C,hC,h⟩ := hA _ hh
  obtain ⟨J,hJ,D,hD,h'⟩ := hB _ hh
  letI : Fintype I := hI
  letI : Fintype J := hJ
  refine ⟨I × J,inferInstance,(fun p => C p.1 ∪ D p.2),fun p => (hC p.1).union (hD p.2),?_⟩
  intro g
  obtain ⟨i,hi,hi'⟩ := h g
  obtain ⟨j,hj,hj'⟩ := h' g
  have hm : @Measurable X (I×J) m.σ ⊤ (fun x => (i x,j x)) := by
    apply @measurable_to_countable' (I × J) X ⊤ _ m.σ
    rintro ⟨a,b⟩
    have heq : (fun x => (i x,j x)) ⁻¹' ({(a,b)} : Set (I × J)) =
        i ⁻¹' {a} ∩ j ⁻¹' {b} := by ext x; simp
    rw [heq]
    exact (hi trivial).inter (hj trivial)
  refine ⟨fun x => (i x,j x),hm,?_⟩
  rw [preimage_union]
  have hsub : ((T g ⁻¹' A ∪ T g ⁻¹' B) ∆ {x | x ∈ C (i x) ∪ D (j x)}) ⊆
      (((T g ⁻¹' A) ∆ {x | x ∈ C (i x)}) ∪ ((T g ⁻¹' B) ∆ {x | x ∈ D (j x)})) :=
    by
      change ((T g ⁻¹' A ∪ T g ⁻¹' B) ∆ ({x | x ∈ C (i x)} ∪ {x | x ∈ D (j x)})) ⊆ _
      exact Set.union_symmDiff_union_subset (s:=T g ⁻¹' A) (t:=T g ⁻¹' B)
        (u:={x | x ∈ C (i x)}) (v:={x | x ∈ D (j x)})
  refine (measure_mono hsub |>.trans (measure_union_le _ _)).trans_lt ?_
  simpa using ENNReal.add_lt_add hi' hj'
theorem relativeSetApprox_of_measureApprox {A : Set X} (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B, MeasurableSet (A ∆ B) ∧ μ (A ∆ B) < ε ∧
      RelativeSetApprox μ m T B) :
    RelativeSetApprox μ m T A := by
  intro ε he
  have hh : 0 < ε/2 := ENNReal.half_pos he.ne'
  obtain ⟨B,hBm,hB,ha⟩ := hA _ hh
  obtain ⟨I,hI,C,hC,h⟩ := ha _ hh
  refine ⟨I,hI,C,hC,?_⟩
  intro g
  obtain ⟨i,hi,hi'⟩ := h g
  refine ⟨i,hi,?_⟩
  let P := {x | x ∈ C (i x)}
  have hL : μ ((T g ⁻¹' A) ∆ (T g ⁻¹' B)) < ε/2 := by
    rw [← preimage_symmDiff,(hT g).measure_preimage hBm.nullMeasurableSet]
    exact hB
  have hsub := symmDiff_triangle (T g ⁻¹' A) (T g ⁻¹' B) P
  refine (measure_mono hsub |>.trans (measure_union_le _ _)).trans_lt ?_
  simpa using ENNReal.add_lt_add hL hi'
end RelativeSet
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal symmDiff Topology
theorem relativeSetApprox_iUnion {X G : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (m : BaseSigma X) (T : G → X → X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (A : ℕ → Set X) (hAm : ∀ n, MeasurableSet (A n))
    (hA : ∀ n, RelativeSetApprox μ m T (A n)) :
    RelativeSetApprox μ m T (⋃ n, A n) := by
  let B n := Set.accumulate A n
  let U := ⋃ n, A n
  have hB (n : ℕ) : RelativeSetApprox μ m T (B n) := by
    induction n with
    | zero => simpa [B,Set.accumulate] using hA 0
    | succ n ih =>
      rw [show B (n+1)=B n ∪ A (n+1) by simp [B,Set.accumulate_succ]]
      exact relativeSetApprox_union μ m T ih (hA (n+1))
  have hBm (n : ℕ) : MeasurableSet (B n) := by
    induction n with
    | zero => simpa [B,Set.accumulate] using hAm 0
    | succ n ih => simpa [B,Set.accumulate_succ] using ih.union (hAm (n+1))
  have hUm : MeasurableSet U := MeasurableSet.iUnion hAm
  have hBU : (⋃ n, B n) = U := Set.iUnion_accumulate
  have hmono : Antitone (fun n => U \ B n) := fun i j hij =>
    Set.diff_subset_diff_right (Set.monotone_accumulate hij)
  have he : (⋂ n, U \ B n) = ∅ := by
    ext x
    refine ⟨fun h => False.elim ?_,False.elim⟩
    have H := Set.mem_iInter.mp h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hBU.symm ▸ (H 0).1)
    exact (H i).2 hi
  have H := tendsto_measure_iInter_atTop (μ:=μ)
    (fun n => (hUm.diff (hBm n)).nullMeasurableSet) hmono ⟨0,measure_ne_top μ _⟩
  rw [he,measure_empty] at H
  apply relativeSetApprox_of_measureApprox μ m T hT
  intro ε he'
  obtain ⟨n,hn⟩ := ((tendsto_order.mp H).2 ε he').exists
  have hsub : B n ⊆ U := (Set.subset_iUnion B n).trans (le_of_eq hBU)
  have hx : U ∆ B n = U \ B n := (symmDiff_comm _ _).trans (symmDiff_of_le hsub)
  exact ⟨B n,(hUm.symmDiff (hBm n)),by rwa [hx],hB n⟩
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal symmDiff
section RelativeSigma
variable {X G : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (m : BaseSigma X) (T : G → X → X) (hT : ∀ g, MeasurePreserving (T g) μ μ)
def relativeCompactSigma : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ RelativeSetApprox μ m T A
  measurableSet_empty := ⟨MeasurableSet.empty,relativeSetApprox_empty μ m T⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,relativeSetApprox_compl μ m T h.2⟩
  measurableSet_iUnion := fun A h =>
    ⟨MeasurableSet.iUnion (fun n => (h n).1),relativeSetApprox_iUnion μ m T hT A
      (fun n => (h n).1) (fun n => (h n).2)⟩
theorem relativeCompactSigma_le : relativeCompactSigma μ m T hT ≤ ‹MeasurableSpace X› :=
  fun _ h => h.1
theorem relativeCompactSigma_base
    (hm : ∀ g, @Measurable X X m.σ m.σ (T g)) :
    m.σ ≤ relativeCompactSigma μ m T hT := by
  intro A hA
  refine ⟨m.le A hA,?_⟩
  intro ε he
  classical
  refine ⟨Bool,inferInstance,(fun b => if b then Set.univ else ∅),fun b => by cases b <;> simp,?_⟩
  intro g
  let i (x : X) := decide (x ∈ T g ⁻¹' A)
  refine ⟨i,?_,?_⟩
  · have H := hm g hA
    apply @measurable_to_countable' Bool X ⊤ _ m.σ
    intro b
    cases b
    · convert H.compl using 1
      ext x
      simp [i]
    · convert H using 1
      ext x
      simp [i]
  · have heq : {x | x ∈ if i x then Set.univ else ∅} = T g ⁻¹' A := by
      ext x
      by_cases h : T g x ∈ A <;> simp [i,h]
    rw [heq,symmDiff_self]
    exact (by simpa using he)
theorem relativeCompactSigma_preimage [Mul G]
    (ha : ∀ g k, T (g*k) = T g ∘ T k) (g : G) :
    @Measurable X X (relativeCompactSigma μ m T hT) (relativeCompactSigma μ m T hT) (T g) := by
  intro A hA
  refine ⟨(hT g).measurable hA.1,?_⟩
  intro ε hε
  obtain ⟨I,hI,C,hC,H⟩ := hA.2 ε hε
  refine ⟨I,hI,C,hC,?_⟩
  intro k
  rw [← preimage_comp,← ha]
  exact H (g*k)
end RelativeSigma
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal symmDiff
theorem measurable_tuple_top {X : Type*} {m : MeasurableSpace X} {I : Type*} [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)] (f : ∀ i, X → J i)
    (hf : ∀ i, @Measurable X (J i) m ⊤ (f i)) :
    @Measurable X (∀ i, J i) m ⊤ (fun x i => f i x) := by
  apply @measurable_to_countable' (∀ i, J i) X ⊤ _ m
  intro u
  have H : (fun x i => f i x) ⁻¹' ({u} : Set (∀ i, J i)) = ⋂ i, (f i) ⁻¹' {u i} := by
    ext x
    simp only [Set.mem_preimage,mem_singleton_iff,mem_iInter]
    exact ⟨fun h i => congrFun h i,funext⟩
  rw [H]
  exact MeasurableSet.iInter (fun i => hf i trivial)
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal symmDiff
end D706
namespace D706
open Set Filter MeasureTheory
open scoped ENNReal symmDiff Topology
theorem measure_small_band {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (r : ℝ) (hz : μ {x | f x=r}=0)
    {ε : ℝ≥0∞} (he : 0 < ε) : ∃ δ > 0, μ {x | |f x-r| ≤ δ} < ε := by
  let A (n : ℕ) := {x | |f x-r| ≤ 1/(n+1:ℝ)}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (continuous_abs.measurable.comp (hf.sub measurable_const)) measurable_const
  have ha : Antitone A := by
    intro n m hnm x hx
    have H : (n:ℝ) ≤ m := by exact_mod_cast hnm
    change |f x-r| ≤ 1/(m+1:ℝ) at hx
    change |f x-r| ≤ 1/(n+1:ℝ)
    exact hx.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have heq : (⋂ n, A n) = {x | f x=r} := by
    ext x
    simp only [mem_iInter,mem_setOf_eq]
    constructor
    · intro h
      by_contra hd
      have hp : 0 < |f x-r| := abs_pos.mpr (sub_ne_zero.mpr hd)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
      exact (lt_irrefl _ (hn.trans_le (h n))).elim
    · intro h n
      simp [A,h]
      positivity
  have H := tendsto_measure_iInter_atTop (μ:=μ) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top μ _⟩
  rw [heq,hz] at H
  obtain ⟨n,hn⟩ := (tendsto_order.mp H).2 ε he |>.exists
  exact ⟨1/(n+1:ℝ),by positivity,hn⟩
theorem sublevel_near_fail_subset {X : Type*} (f g : X → ℝ) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {x | f x < r} ∆ {x | g x < r} ⊆ {x | |f x-r| ≤ δ} ∪ {x | δ ≤ |f x-g x|} := by
  intro x hx
  by_contra! h
  have hb : ¬ |f x-r| ≤ δ := fun h₀ => h (Or.inl h₀)
  have hc : ¬ δ ≤ |f x-g x| := fun h₀ => h (Or.inr h₀)
  have H := abs_lt.mp (not_le.mp hc)
  rcases Set.mem_symmDiff.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · change f x < r at h1
    change ¬ g x < r at h2
    rw [abs_of_neg (sub_neg.mpr h1)] at hb
    exact (not_le.mp hb).not_ge (by linarith [H.1,not_lt.mp h2])
  · change g x < r at h1
    change ¬ f x < r at h2
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h2))] at hb
    exact (not_le.mp hb).not_ge (by linarith [H.2])
end D706
namespace D706
open Set Filter MeasureTheory
open scoped ENNReal symmDiff
theorem measurable_from_nonatomic_sublevels {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (S : MeasurableSpace X)
    (h : ∀ r : ℝ, μ {x | f x=r}=0 → @MeasurableSet X S {x | f x < r}) :
    @Measurable X ℝ S _ f := by
  let A : Set ℝ := {r | 0 < μ {x | f x=r}}
  have hD : Dense Aᶜ := (Measure.countable_meas_level_set_pos hf).dense_compl ℝ
  apply measurable_of_Iio
  intro r
  have H (n : ℕ) : ∃ t, t ∈ Aᶜ ∧ r-1/(n+1:ℝ) < t ∧ t < r := by
    have H₀ : (Set.Ioo (r-1/(n+1:ℝ)) r).Nonempty := Set.nonempty_Ioo.mpr (sub_lt_self _ (by positivity))
    obtain ⟨t,ht,ht'⟩ := hD.inter_open_nonempty _ isOpen_Ioo H₀
    exact ⟨t,ht',ht.1,ht.2⟩
  choose t ht hl hu using H
  have he : f ⁻¹' (Set.Iio r) = ⋃ n, {x | f x < t n} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n,by linarith [hl n]⟩
    · rintro ⟨n,hx⟩
      exact hx.trans (hu n)
  rw [he]
  exact MeasurableSet.iUnion (fun n => h (t n) (nonpos_iff_eq_zero.mp (not_lt.mp (ht n))))
end D706
namespace D706
open Set Filter MeasureTheory
open scoped ENNReal symmDiff
theorem measurable_relativeCompact_of_orbitProb {X G : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : BaseSigma X) (T : G → X → X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ) {f : X → ℝ} (hf : Measurable f)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (I : Type) (_ : Fintype I) (C : I → X → ℝ), (∀ i, Measurable (C i)) ∧
        ∀ g, ∃ i : X → I, @Measurable X I B.σ ⊤ i ∧
          μ {x | δ ≤ |f (T g x) - C (i x) x|} < ε) :
    @Measurable X ℝ (relativeCompactSigma μ B T hT) _ f := by
  refine measurable_from_nonatomic_sublevels μ hf _ (fun r hr => ?_)
  refine ⟨measurableSet_lt hf measurable_const,?_⟩
  intro ε hε
  classical
  by_cases hfin : ε = ∞
  · subst ε
    refine ⟨Unit,inferInstance,fun _ => ∅,fun _ => MeasurableSet.empty,?_⟩
    exact fun g => ⟨fun _ => (),measurable_const,measure_lt_top _ _⟩
  have hhalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ,hδ,ha⟩ := measure_small_band μ hf r hr hhalf
  obtain ⟨I,hI,C,hC,H⟩ := h δ hδ (ε/2) hhalf
  refine ⟨I,hI,fun i => {x | C i x < r},fun i => measurableSet_lt (hC i) measurable_const,?_⟩
  intro g
  obtain ⟨i,hi,hi'⟩ := H g
  refine ⟨i,hi,?_⟩
  have K : μ {x | |f (T g x)-r| ≤ δ} = μ {x | |f x-r| ≤ δ} := by
    exact (hT g).measure_preimage (measurableSet_le
      (continuous_abs.measurable.comp (hf.sub measurable_const)) measurable_const).nullMeasurableSet
  exact ((measure_mono (sublevel_near_fail_subset (fun x => f (T g x)) (fun x => C (i x) x) r hδ)).trans
    (measure_union_le _ _)).trans_lt (by
      rw [K]
      simpa using (ENNReal.add_lt_add ha hi' : _ < ε/2+ε/2))
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
theorem measure_large_diff_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖^2) μ)
    {δ e : ℝ} (hd : 0 < δ) (he : 0 < e)
    (h : ∫ x, ‖f x‖^2 ∂μ < e*δ^2) :
    μ {x | δ ≤ ‖f x‖} < ENNReal.ofReal e := by
  have H := meas_ge_le_lintegral_div (μ:=μ) ((hf.norm.pow_const 2).ennreal_ofReal.aemeasurable)
    (ε:=ENNReal.ofReal (δ^2)) (by exact (ENNReal.ofReal_pos.mpr (pow_pos hd 2)).ne') ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _))] at H
  have hh : {x | δ ≤ ‖f x‖} = {x | ENNReal.ofReal (δ^2) ≤ ENNReal.ofReal (‖f x‖^2)} := by
    ext x
    simp only [Set.mem_setOf_eq,ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    exact (sq_le_sq₀ hd.le (norm_nonneg _)).symm
  rw [hh]
  refine H.trans_lt ?_
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hd 2), ENNReal.ofReal_lt_ofReal_iff he]
  exact (div_lt_iff₀ (pow_pos hd 2)).mpr h
theorem seriesAction_eq_finSum {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel Z Y) (π : X → Z) (l : List (RectPiece X Y)) (f : Y → ℂ) (x : X) :
    seriesAction κ π l f x = ∑ j : Fin l.length,
      pieceCoefficient κ l[j] f (π x) * ((l[j]).left.indicator (fun _ => (1:ℂ)) x) := by
  unfold seriesAction
  let v (r : RectPiece X Y) := r.left.indicator (fun _ => (1:ℂ)) x * pieceCoefficient κ r f (π x)
  change (l.map v).sum = _
  calc
    _ = ∑ j : Fin l.length, v l[j] := by
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
      rfl
    _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
theorem compact_kernel_orbit {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) (T : G → X → X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ) {K : X × X → ℂ} (hK : Measurable K)
    {A : ℝ} (hA : 0 ≤ A) (hKA : ∀ p, ‖K p‖ ≤ A)
    {f : X → ℂ} (hf : Measurable f) (hfb : ∀ x, ‖f x‖ ≤ 1)
    (hκ : ∀ g, ∀ᵐ x ∂μ, factorKernel μ B (T g x) = (factorKernel μ B x).map (T g))
    (hKinv : ∀ g, ∀ᵐ p ∂(μ ⊗ₘ factorKernel μ B), K (T g p.1,T g p.2) = K p) :
    @Measurable X ℂ (relativeCompactSigma μ ⟨B.σ,B.le⟩ T hT) _ (actRelativeKernel (factorKernel μ B) K f) := by
  classical
  let η := factorKernel μ B
  let κ := condExpKernel μ B.σ
  let π := (id : X → X)
  have hπ : @Measurable X X m₀ B.σ π := measurable_id'' B.le
  let F := actRelativeKernel η K f
  have hF := actRelativeKernel_measurable η hK hf
  suffices H : ∀ (D : ℂ → ℝ), Continuous D → (∀ a b, |D a-D b| ≤ ‖a-b‖) →
    @Measurable X ℝ (relativeCompactSigma μ ⟨B.σ,B.le⟩ T hT) _ (D ∘ F) by
    have hr := H Complex.re Complex.continuous_re (fun a b => Complex.abs_re_le_norm (a-b))
    have hi := H Complex.im Complex.continuous_im (fun a b => Complex.abs_im_le_norm (a-b))
    convert (Complex.continuous_ofReal.measurable.comp hr).add
      ((Complex.continuous_ofReal.measurable.comp hi).mul (measurable_const (a:=Complex.I))) using 1
    funext x
    exact (Complex.re_add_im (F x)).symm
  intro D hD hD'
  apply measurable_relativeCompact_of_orbitProb μ _ T hT (hD.measurable.comp hF)
  intro δ hδ ε hε
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, 0<e ∧ ENNReal.ofReal e < ε := by
    by_cases h : ε = ⊤
    · exact ⟨1,by norm_num,by simp [h]⟩
    · let c := ε.toReal/2
      have hc : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' h
      refine ⟨c,by dsimp [c]; positivity,?_⟩
      rw [← ENNReal.ofReal_toReal h, ENNReal.ofReal_lt_ofReal_iff hc]
      dsimp [c]
      linarith
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, 0<a ∧ a^2=e*(δ/2)^2 := by
    exact ⟨Real.sqrt e*(δ/2),by positivity,by rw [mul_pow,Real.sq_sqrt he.le]⟩
  obtain ⟨l,hl⟩ := @uniform_kernel_rectangle_approx X X X m₀ m₀ B.σ κ _ π hπ μ _ K hK A hA hKA a ha
  let I := Fin l.length
  let R (i : I) := l[i]
  let H (i : I) := (R i).left.indicator (fun _ => (1:ℂ))
  let M := ∑ i : I, ‖(R i).weight‖
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hH (i : I) (x : X) : ‖H i x‖ ≤ 1 := by
    by_cases h : x ∈ (R i).left <;> simp [H,h]
  have hHM (i : I) : Measurable (H i) := measurable_const.indicator (R i).left_meas
  obtain ⟨n,Q,hQ⟩ := @finite_coeff_quantization I _ X X B.σ H (fun _ => 1) (fun _ => zero_le_one) hH M (δ/2) hM (by positivity)
  let C (j : Fin (n+1)) (x : X) := D (∑ k, Q j k * H k x)
  have hC (j) : Measurable (C j) :=
    hD.measurable.comp (Finset.measurable_sum _ (fun k _ => measurable_const.mul (hHM k)))
  refine ⟨Fin (n+1),inferInstance,C,hC,?_⟩
  intro g
  let f' := f ∘ T g
  have hfm : Measurable f' := hf.comp (hT g).measurable
  have hfb' : ∀ x, ‖f' x‖ ≤ 1 := fun x => hfb _
  let b (x : X) (k : I) := @pieceCoefficient X X X m₀ m₀ B.σ κ (R k) f' x
  let hκMk : @IsMarkovKernel X X B.σ m₀ κ := inferInstance
  have hbK (k : I) : @Measurable X ℂ B.σ _ (fun x => b x k) :=
    @pieceCoefficient_measurable X X X m₀ m₀ B.σ κ hκMk (R k) f' hfm
  have hb : @Measurable X (I → ℂ) B.σ _ b := by
    letI : MeasurableSpace X := B.σ
    exact measurable_pi_lambda b hbK
  have hbb (x k) : ‖b x k‖ ≤ M := by
    have H₀ (y : X) : ‖(R k).right.indicator (fun _ => (R k).weight) y*f' y‖ ≤ ‖(R k).weight‖ := by
      rw [norm_mul]
      by_cases hy : y ∈ (R k).right
      · simpa [hy] using mul_le_mul_of_nonneg_left (hfb' y) (norm_nonneg ((R k).weight))
      · simp [hy]
    have H₁ : Integrable (fun y => (R k).right.indicator (fun _ => (R k).weight) y*f' y) (κ x) :=
      bounded_measurable_integrable _ ((measurable_const.indicator (R k).right_meas).mul hfm) H₀
    calc
      _ ≤ ∫ y, ‖(R k).right.indicator (fun _ => (R k).weight) y*f' y‖ ∂κ x :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _y, ‖(R k).weight‖ ∂κ x :=
        integral_mono H₁.norm (integrable_const _) H₀
      _ ≤ M := by
        simpa using (Finset.single_le_sum (f:=fun i => ‖(R i).weight‖)
          (fun i _ => norm_nonneg _) (Finset.mem_univ k))
  obtain ⟨j,hj,hj'⟩ := hQ b hb hbb
  have hJ : @Measurable X (Fin (n+1)) B.σ ⊤ j := by
    exact @measurable_to_countable' (Fin (n+1)) X ⊤ _ B.σ j (fun u => hj (measurableSet_singleton u))
  refine ⟨j,hJ,?_⟩
  let L := @seriesAction X X X m₀ m₀ B.σ κ π l f'
  have hLc (x : X) : L x = ∑ k, b x k * H k x := @seriesAction_eq_finSum X X X m₀ m₀ B.σ κ π l f' x
  have hL : Measurable L := by
    rw [show L = (fun x => ∑ k, b x k * H k x) from funext hLc]
    apply Finset.measurable_sum
    intro k _
    exact ((@pieceCoefficient_measurable X X X m₀ m₀ B.σ κ hκMk (R k) f' hfm).comp hπ).mul (hHM k)
  let U := actRelativeKernel η K f'
  have hU := actRelativeKernel_measurable η hK hfm
  have hU' : (fun x => F (T g x)) =ᵐ[μ] U :=
    actRelativeKernel_shift η μ (T g) (T g) (hT g).measurable hK hf (hκ g) (hKinv g)
  have hQ' (x : X) : ‖L x - (∑ k, Q (j x) k * H k x)‖ < δ/2 := by
    rw [hLc]
    exact hj' x x
  have hI : Integrable (fun x => ‖U x-L x‖^2) μ := by
    refine bounded_measurable_integrable _ ((hU.sub hL).norm.pow_const 2) (b:=(A+M)^2) ?_
    intro x
    have hLx : ‖L x‖ ≤ M := by
      rw [hLc]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      calc
        _ ≤ ‖b x i‖ * 1 := mul_le_mul_of_nonneg_left (hH i x) (norm_nonneg _)
        _ ≤ ‖(R i).weight‖ := by
          simp only [mul_one]
          have hB (y : X) : ‖(R i).right.indicator (fun _ => (R i).weight) y*f' y‖ ≤ ‖(R i).weight‖ := by
            rw [norm_mul]
            by_cases hy : y ∈ (R i).right
            · simpa [hy] using mul_le_mul_of_nonneg_left (hfb' y) (norm_nonneg ((R i).weight))
            · simp [hy]
          exact (norm_integral_le_integral_norm _).trans (by
            simpa using (integral_mono
              (bounded_measurable_integrable (κ x) ((measurable_const.indicator (R i).right_meas).mul hfm) hB).norm
              (integrable_const _) hB))
    have hUx : ‖U x‖ ≤ A := by simpa using actRelativeKernel_bound η hK hfm hA hKA hfb' x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hUx hLx)) _
  have hsmall : μ {x | δ/2 ≤ ‖U x-L x‖} < ENNReal.ofReal e :=
    measure_large_diff_L2 μ (hU.sub hL) hI (by positivity) he (by
      rw [← ha']
      have HH := hl f' hfm hfb'
      change (∫ x, ‖U x - L x‖^2 ∂μ) < a^2 at HH ⊢
      exact HH)
  apply lt_trans ?_ he'
  refine (measure_mono_ae ?_).trans_lt hsmall
  filter_upwards [hU'] with x hx hx'
  change δ ≤ |D (F (T g x))-C (j x) x| at hx'
  change δ/2 ≤ ‖U x-L x‖
  rw [hx] at hx'
  let v := ∑ k, Q (j x) k * H k x
  change δ ≤ |D (U x)-D v| at hx'
  have hh : δ ≤ ‖U x-L x‖ + ‖L x-v‖ := (hx'.trans (hD' (U x) v)).trans
    (norm_sub_le_norm_sub_add_norm_sub (U x) (L x) v)
  have hh' : ‖L x-v‖ < δ/2 := hQ' x
  linarith
end D706
open MeasureTheory Set Filter
open scoped ENNReal
namespace D706
theorem centered_event_kernel {P : Type*} [MeasurableSpace P] (ρ : Measure P)
    [IsProbabilityMeasure ρ] {A : Set P} (hA : MeasurableSet A)
    (h0 : 0 < ρ A) (h1 : 0 < ρ Aᶜ) {G : Type*} (T : G → P → P)
    (hInv : ∀ a, T a ⁻¹' A =ᵐ[ρ] A) :
    ∃ K : P → ℂ, Measurable K ∧ (∀ p, ‖K p‖ ≤ 1) ∧
      (∫ p, K p ∂ρ) = 0 ∧ ¬K =ᵐ[ρ] 0 ∧ ∀ a, ∀ᵐ p ∂ρ, K (T a p) = K p := by
  let c := ρ.real A
  let K (p : P) := A.indicator (fun _ => (1:ℂ)) p - (c:ℂ)
  have hc : 0 < c := ENNReal.toReal_pos h0.ne' (measure_ne_top ρ A)
  have hsum : c+ρ.real Aᶜ = 1 := by
    have H := measure_add_measure_compl (μ:=ρ) hA
    rw [measure_univ] at H
    exact (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm.trans
      (congrArg ENNReal.toReal H)
  have hc1 : c < 1 := by
    have H := ENNReal.toReal_pos h1.ne' (measure_ne_top ρ Aᶜ)
    change 0 < ρ.real Aᶜ at H
    linarith
  refine ⟨K,(measurable_const.indicator hA).sub measurable_const,?_,?_,?_,?_⟩
  · intro p
    by_cases hp : p ∈ A
    · simp [K,hp,← Complex.ofReal_one,← Complex.ofReal_sub,abs_of_nonneg (by linarith : 0≤1-c),hc.le]
    · simpa [K,hp,abs_of_nonneg hc.le] using hc1.le
  · have H : Integrable (A.indicator (fun _ : P => (1:ℂ))) ρ := (integrable_const _).indicator hA
    simp [K,integral_sub H (integrable_const _),integral_indicator hA,c,Complex.real_smul]
  · intro he
    have hne (p : P) : K p ≠ 0 := by
      by_cases hp : p ∈ A
      · simp only [K,indicator_of_mem hp,sub_ne_zero]
        exact_mod_cast hc1.ne'
      · simp only [K,indicator_of_notMem hp,zero_sub,neg_ne_zero]
        exact_mod_cast hc.ne'
    obtain ⟨p,hp⟩ := he.exists
    exact hne _ hp
  · intro a
    filter_upwards [hInv a] with p hp
    change (T a p ∈ A) = (p ∈ A) at hp
    by_cases h : p ∈ A <;> simp [K,h,hp]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate
theorem relative_compact_strict {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X) (T : G → X → X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (hκ : ∀ g, ∀ᵐ x ∂μ, factorKernel μ B (T g x)=(factorKernel μ B x).map (T g))
    (hB : B.σ ≤ relativeCompactSigma μ ⟨B.σ,B.le⟩ T hT)
    {A : Set (X × X)} (hA : MeasurableSet A)
    (h0 : 0 < (μ ⊗ₘ factorKernel μ B) A) (h1 : 0 < (μ ⊗ₘ factorKernel μ B) Aᶜ)
    (hInv : ∀ g, Prod.map (T g) (T g) ⁻¹' A =ᵐ[μ ⊗ₘ factorKernel μ B] A) :
    B.σ < relativeCompactSigma μ ⟨B.σ,B.le⟩ T hT := by
  let κ := factorKernel μ B
  let ρ := μ ⊗ₘ κ
  obtain ⟨K,hK,hKb,hK0,hKne,hKi⟩ :=
    centered_event_kernel ρ hA h0 h1 (fun g => Prod.map (T g) (T g)) hInv
  have hKi' (g : G) : ∀ᵐ p ∂ρ, K (T g p.1,T g p.2)=K p := hKi g
  let L : X×X → ℂ := K ∘ Prod.swap
  have hL : Measurable L := hK.comp measurable_swap
  have hLi (g) : ∀ᵐ p ∂ρ, L (T g p.1,T g p.2)=L p := by
    have H := (factorSqure_flip μ B).quasiMeasurePreserving.ae (hKi' g)
    exact H
  have hLb (p : X×X) : ‖L p‖ ≤ 1 := hKb p.swap
  let u := actRelativeKernel κ L (fun _ => 1)
  have hu : Measurable u := actRelativeKernel_measurable κ hL measurable_const
  have hui (g) : ∀ᵐ x ∂μ, u (T g x)=u x :=
    actRelativeKernel_shift κ μ (T g) (T g) (hT g).measurable hL measurable_const (hκ g) (hLi g)
  obtain ⟨c,hc⟩ := hErg u hu hui
  have hI : Integrable K ρ := bounded_measurable_integrable _ hK hKb
  have hLc : (∫ p, L p ∂ρ) = ∫ p, K p ∂ρ :=
    (factorSqure_flip μ B).integral_comp (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X).measurableEmbedding K
  have hL0 : ∫ p, L p ∂ρ = 0 := hLc.trans hK0
  have hlu : Integrable L ρ := bounded_measurable_integrable _ hL hLb
  have huc : ∫ x, u x ∂μ = c := (integral_congr_ae hc).trans (by simp)
  have hCu : (∫ p, L p ∂ρ) = ∫ x, u x ∂μ := by simpa [u,actRelativeKernel] using Measure.integral_compProd hlu
  have hcenter : ∀ᵐ y ∂μ, ∫ z, K (z,y) ∂κ y = 0 := by
    have hcc : c=0 := huc.symm.trans (hCu.symm.trans hL0)
    filter_upwards [hc] with y hy
    simpa [u,actRelativeKernel,L,hcc] using hy
  obtain ⟨s,hs,hne⟩ := relativeKernel_exists_nonzero_output κ μ hK hKb hKne
  let F : X → ℂ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have hFb (x : X) : ‖F x‖ ≤ 1 := by by_cases h : x ∈ s <;> simp [F,h]
  let w := actRelativeKernel κ K F
  have hw : Measurable w := actRelativeKernel_measurable κ hK hF
  have hwb (x : X) : ‖w x‖ ≤ 1 :=
    (actRelativeKernel_bound κ hK hF zero_le_one hKb hFb x).trans (by norm_num)
  have hwc := compact_kernel_orbit μ B T hT hK zero_le_one hKb hF hFb hκ hKi'
  refine lt_of_le_of_ne hB (fun H => ?_)
  rw [← H] at hwc
  have hwcm : @Measurable X ℂ B.σ _ (fun x => conj (w x)) :=
    Complex.continuous_conj.measurable.comp hwc
  have hzero := relativeCentered_output_orthogonal μ B hK zero_le_one hKb hcenter hF hwcm
    (D:=1) (E:=1) zero_le_one zero_le_one hFb (fun x => by simpa using hwb x)
  have he : (∫ x, (Complex.normSq (w x) : ℂ) ∂μ) = 0 := by
    convert hzero using 1
    congr 1
    funext x
    rw [← Complex.mul_conj,mul_comm]
    rfl
  have hwi : Integrable (fun x => Complex.normSq (w x)) μ := by
    refine bounded_measurable_integrable _ (Complex.continuous_normSq.measurable.comp hw) (b:=1) ?_
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),← Complex.sq_norm]
    nlinarith [hwb x,norm_nonneg (w x)]
  have he' : (∫ x, Complex.normSq (w x) ∂μ)=0 := by
    have hh := congrArg Complex.re he
    rw [integral_complex_ofReal,Complex.ofReal_re,Complex.zero_re] at hh
    exact hh
  have H := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg (w x)) hwi).mp he'
  apply hne
  filter_upwards [H] with x hx
  exact Complex.normSq_eq_zero.mp hx
end D706
namespace D706
open Set Filter MeasureTheory ProbabilityTheory
theorem maximal_compact_factor {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [Group G] (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (ha : ∀ g k, (T (g*k) : X → X) = T g ∘ T k)
    (hi : ∀ g, (T g).symm = T g⁻¹)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (P : MeasurableSpace X → Prop)
    (hPbot : P ⊥)
    (hPchain : ∀ s : Set (MeasurableSpace X), s.Nonempty → IsChain (· ≤ ·) s →
      (∀ B ∈ s, B ≤ m₀ ∧ P B ∧ ∀ g, @Measurable X X B B (T g)) → P (sSup s))
    (hPcomp : ∀ (B : BaseSigma X), P B.σ → (∀ g, @Measurable X X B.σ B.σ (T g)) →
      P (relativeCompactSigma μ B (fun g => ⇑(T g)) hT)) :
    ∃ B : FactorTag X, P B.σ ∧ (∀ g, @Measurable X X B.σ B.σ (T g)) ∧
      ∀ A : Set (X×X), MeasurableSet A →
        (∀ g, Prod.map (T g) (T g) ⁻¹' A =ᵐ[μ ⊗ₘ factorKernel μ B] A) →
        (μ ⊗ₘ factorKernel μ B) A = 0 ∨ (μ ⊗ₘ factorKernel μ B) Aᶜ = 0 := by
  let S : Set (MeasurableSpace X) := {B | B ≤ m₀ ∧ P B ∧ ∀ g, @Measurable X X B B (T g)}
  have hbot : (⊥ : MeasurableSpace X) ∈ S := ⟨bot_le,hPbot,fun g => measurable_iff_comap_le.mpr (by rw [MeasurableSpace.comap_bot])⟩
  have H (s : Set (MeasurableSpace X)) (hs : s ⊆ S) (hc : IsChain (· ≤ ·) s)
      (z : MeasurableSpace X) (hz : z ∈ s) :
      ∃ B ∈ S, ∀ a ∈ s, a ≤ B := by
    refine ⟨sSup s,⟨sSup_le (fun a ha => (hs ha).1),hPchain s ⟨z,hz⟩ hc hs,?_⟩,fun a ha => le_sSup ha⟩
    intro g
    rw [measurable_iff_comap_le,sSup_eq_iSup',MeasurableSpace.comap_iSup]
    exact iSup_le (fun b => (measurable_iff_comap_le.mp ((hs b.property).2.2 g)).trans (le_iSup _ b))
  obtain ⟨B,_,hB,hBmax⟩ := zorn_le_nonempty₀ S H ⊥ hbot
  letI : MeasurableSpace X := m₀
  let B' : @FactorTag X m₀ := ⟨B,hB.1⟩
  let B'' : @BaseSigma X m₀ := ⟨B,hB.1⟩
  refine ⟨B',hB.2.1,hB.2.2,?_⟩
  intro A hA hInv
  by_contra! h
  have hk (g : G) : ∀ᵐ x ∂μ, factorKernel μ B' (T g x)=(factorKernel μ B' x).map (T g) :=
    factorKernel_covariant μ B' (T g) (hT g) (hB.2.2 g) (by rw [hi g]; exact hB.2.2 g⁻¹)
  have hBsub := relativeCompactSigma_base μ B'' (fun g => ⇑(T g)) hT hB.2.2
  have hstrict := relative_compact_strict μ B' (fun g => ⇑(T g)) hT hErg hk hBsub hA
    (pos_iff_ne_zero.mpr h.1) (pos_iff_ne_zero.mpr h.2) hInv
  apply not_le_of_gt hstrict
  apply hBmax _ hBsub
  exact ⟨relativeCompactSigma_le μ B'' (fun g => ⇑(T g)) hT,hPcomp B'' hB.2.1 hB.2.2,
    relativeCompactSigma_preimage μ B'' (fun g => ⇑(T g)) hT ha⟩
end D706
namespace D706
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff
theorem relativeSimpleFunctionApproxMeas {X G : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (m : BaseSigma X) (T : G → X → X)
    {I : Type} [Fintype I] (A : I → Set X) (hA : ∀ i, RelativeSetApprox μ m T (A i))
    {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] (v : I → E) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → X → E), (∀ j, Measurable (Q j)) ∧
      ∀ g, ∃ j : X → J, @Measurable X J m.σ ⊤ j ∧
        μ {x | (∑ i, (A i).indicator (fun _ => v i) (T g x)) ≠ Q (j x) x} < ε := by
  classical
  let δ := ε / (Fintype.card I + 1 : ℝ≥0∞)
  have hδ : 0 < δ := ENNReal.div_pos he.ne' (by simp)
  have H (i : I) := hA i δ hδ
  choose J hJ U hU hJ' using H
  letI : ∀ i, Fintype (J i) := hJ
  let Q (j : ∀ i, J i) (x : X) := ∑ i, (U i (j i)).indicator (fun _ => v i) x
  refine ⟨∀ i, J i,inferInstance,Q,?_,?_⟩
  · intro j
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hU i (j i)))
  intro g
  choose j hj hj' using (fun i => hJ' i g)
  refine ⟨fun x i => j i x, measurable_tuple_top j hj,?_⟩
  let B i := (T g ⁻¹' A i) ∆ {x | x ∈ U i (j i x)}
  have hs : {x | (∑ i, (A i).indicator (fun _ => v i) (T g x)) ≠ Q (fun i => j i x) x} ⊆ ⋃ i, B i := by
    intro x hx
    by_contra! h
    apply hx
    apply Finset.sum_congr rfl
    intro i _
    have hi : x ∉ B i := fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
    have H : T g x ∈ A i ↔ x ∈ U i (j i x) := by
      change ¬ (x ∈ (T g ⁻¹' A i) ∆ {y | y ∈ U i (j i y)}) at hi
      simpa only [Set.mem_symmDiff,Set.mem_preimage,Set.mem_setOf_eq,not_or,not_and,not_not,iff_def] using hi
    by_cases hxi : T g x ∈ A i
    · simp [hxi,H.mp hxi]
    · simp [hxi,H.not.mp hxi]
  refine (measure_mono hs).trans_lt ((measure_iUnion_le B).trans_lt ?_)
  rw [tsum_fintype]
  by_cases hI : Fintype.card I = 0
  · haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp hI
    simpa using he
  · letI : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hI)
    refine (ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hj' i)).trans_le ?_
    have hpos : 0 < (Fintype.card I+1:ℝ≥0∞) := by positivity
    have hne : (Fintype.card I+1:ℝ≥0∞) ≠ ∞ := by simp
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,δ]
    calc
      _ ≤ (Fintype.card I + 1 : ℝ≥0∞) * (ε/(Fintype.card I+1)) :=
        by gcongr; exact le_self_add
      _ = ε := ENNReal.mul_div_cancel hpos.ne' hne
theorem relativeCompact_measurable_net {X G : Type*} [m₀ : MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (B : BaseSigma X) (T : G → X → X) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : X → E} (hf : @Measurable X E (relativeCompactSigma μ B T hT) _ f)
    {M : ℝ} (hM : 0 ≤ M) (hfb : ∀ x, ‖f x‖ ≤ M) {δ : ℝ} {ε : ℝ≥0∞}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → X → E), (∀ j, Measurable (Q j)) ∧
      ∀ g, ∃ j : X → J, @Measurable X J B.σ ⊤ j ∧
        μ {x | δ ≤ ‖f (T g x) - Q (j x) x‖} < ε := by
  classical
  let S := Metric.closedBall (0:E) M
  obtain ⟨n,C,i,hi,_,hC⟩ := finite_measurable_net (S:=S) (isCompact_closedBall _ _)
    ⟨0,by simpa [S,Metric.mem_closedBall] using hM⟩ hδ
  let j : X → Fin (n+1) := i ∘ f
  have hj : @Measurable X _ (relativeCompactSigma μ B T hT) _ j := hi.comp hf
  let A (k : Fin (n+1)) := j ⁻¹' {k}
  have hA (k) : RelativeSetApprox μ B T (A k) := (hj (measurableSet_singleton k)).2
  obtain ⟨J,hJ,Q,hQm,hQ⟩ := relativeSimpleFunctionApproxMeas μ B T A hA C hε
  refine ⟨J,hJ,Q,hQm,?_⟩
  intro g
  obtain ⟨v,hv,hv'⟩ := hQ g
  refine ⟨v,hv,(measure_mono ?_).trans_lt hv'⟩
  intro x hx
  by_contra! h
  have Hu : (∑ k, (A k).indicator (fun _ => C k) (T g x)) = C (j (T g x)) := by
    rw [Finset.sum_eq_single (j (T g x))]
    · simp [A,j]
    · intro k _ hne
      simp [A,hne.symm]
    · simp
  have hfS (z) : f z ∈ S := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hfb z
  have hvx : ¬ (∑ k, (A k).indicator (fun _ => C k) (T g x)) ≠ Q (v x) x := h
  have he : Q (v x) x = C (j (T g x)) := (not_not.mp hvx).symm.trans Hu
  change δ ≤ ‖f (T g x)-Q (v x) x‖ at hx
  rw [he] at hx
  exact (not_lt.mpr hx) (by
    have H := hC (f (T g x)) (hfS (T g x))
    rw [dist_eq_norm] at H
    exact H)
end D706
namespace D706
theorem chain_generate {X : Type*} (S : Set (MeasurableSpace X)) :
    sSup S = MeasurableSpace.generateFrom {U : Set X | ∃ s ∈ S, MeasurableSet[s] U} := by
  ext U
  rw [MeasurableSpace.measurableSet_sSup]
  rfl
theorem chain_measure_approx {X : Type*} [m : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set (MeasurableSpace X)} (hS : IsChain (· ≤ ·) S) (hn : S.Nonempty)
    (hSm : ∀ s ∈ S, s ≤ m) {U : Set X} (hU : MeasurableSet[sSup S] U) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (s : MeasurableSpace X), s ∈ S ∧ ∃ V : Set X, MeasurableSet[s] V ∧ μ (V ∆ U) < ε := by
  let L : MeasurableSpace X := sSup S
  let C : Set (Set X) := {V | ∃ k ∈ S, MeasurableSet[k] V}
  have hL : L ≤ m := sSup_le hSm
  let η : @Measure X L := @Measure.trim X L m μ hL
  letI : IsFiniteMeasure η := isFiniteMeasure_trim hL
  obtain ⟨s₀,hs₀⟩ := hn
  have hr : IsSetRing C := by
    refine ⟨⟨s₀,hs₀,.empty⟩, ?_, ?_⟩
    · rintro V W ⟨s,hs,hVs⟩ ⟨t,ht,hWt⟩
      rcases hS.total hs ht with hst | hts
      · exact ⟨t,ht,(hst V hVs).union hWt⟩
      · exact ⟨s,hs,hVs.union (hts W hWt)⟩
    · rintro V W ⟨s,hs,hVs⟩ ⟨t,ht,hWt⟩
      rcases hS.total hs ht with hst | hts
      · exact ⟨t,ht,(hst V hVs).diff hWt⟩
      · exact ⟨s,hs,hVs.diff (hts W hWt)⟩
  have hC : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ η (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, by simp, ?_, by simp⟩
    exact Set.singleton_subset_iff.mpr ⟨s₀,hs₀,.univ⟩
  obtain ⟨V,⟨s,hs,hsV⟩,hV⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing X L η
    _ C hr hC (chain_generate S) U hU ε hε
  refine ⟨s,hs,V,hsV,?_⟩
  rwa [trim_measurableSet_eq hL ((le_sSup hs V hsV).symmDiff hU)] at hV
end D706
open Set Metric
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal symmDiff BigOperators
theorem finite_stage_of_chain {A I : Type*} [Preorder A] [Finite I]
    {S : Set A} (hS : IsChain (·≤·) S) (hne : S.Nonempty)
    {f : I → A} (hf : ∀ i, f i∈S) :
    ∃ a∈S, ∀ i, f i≤a := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  suffices ∀ U : Finset I, ∃ a∈S, ∀ i∈U, f i≤a from by simpa using this Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => obtain ⟨a,ha⟩:=hne; exact ⟨a,ha,by simp⟩
  | @insert i U hi h =>
    obtain ⟨a,ha,hUa⟩ := h
    rcases hS.total ha (hf i) with hle | hge
    · refine ⟨f i,hf i,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rfl
      · exact (hUa j hj).trans hle
    · exact ⟨a,ha,fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ hge) (hUa j)⟩
theorem chain_finite_approx {X E : Type*} [m₀ : MeasurableSpace X]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set (MeasurableSpace X)}
    (hS : IsChain (· ≤ ·) S) (hne : S.Nonempty) (hSm : ∀ s∈S, s ≤ m₀)
    {H : X → E} (hH : @Measurable X E (sSup S) _ H)
    {R δ : ℝ} (hR : 0 ≤ R) (hHB : ∀ x, ‖H x‖≤R)
    {ε : ℝ≥0∞} (hδ : 0<δ) (hε : 0<ε) :
    ∃ s ∈ S, ∃ (J : Type) (_ : Fintype J) (Q : J → E) (j : X → J),
      @Measurable X J s ⊤ j ∧ μ {x | δ≤dist (H x) (Q (j x))}<ε := by
  classical
  let K := Metric.closedBall (0:E) R
  obtain ⟨n,C,i,hi,_,hcover⟩ := finite_measurable_net (S:=K) (isCompact_closedBall _ _)
    ⟨0,by simp [K,hR]⟩ hδ
  let U (k : Fin (n+1)) := (i ∘ H) ⁻¹' {k}
  have hU (k : Fin (n+1)) : MeasurableSet[sSup S] (U k) :=
    (hi.comp hH) (measurableSet_singleton k)
  let η := ε/(n+1:ℝ≥0∞)
  have hη : 0<η := ENNReal.div_pos hε.ne' (by simp)
  have hA (k : Fin (n+1)) := chain_measure_approx μ hS hne hSm (hU k) hη
  choose f hf V hVm hV using hA
  obtain ⟨s,hs,hle⟩ := finite_stage_of_chain hS hne hf
  let P (x : X) (k : ℕ) := ∃ h : k<n+1, x ∈ V ⟨k,h⟩
  let j (x : X) : Fin (n+1) :=
    if h : ∃ k, P x k then ⟨Nat.find h,(Nat.find_spec h).choose⟩ else 0
  have hj : @Measurable X (Fin (n+1)) s ⊤ j := by
    letI : MeasurableSpace X := s
    letI : MeasurableSpace (Fin (n+1)) := ⊤
    letI : MeasurableSingletonClass (Fin (n+1)) := ⟨fun _ => trivial⟩
    have hPm (k : ℕ) : MeasurableSet {x | P x k} := by
      by_cases hk : k<n+1
      · change MeasurableSet {x | ∃ h : k<n+1, x∈V ⟨k,h⟩}
        simpa [hk] using (hle ⟨k,hk⟩ _ (hVm ⟨k,hk⟩))
      · have he : {x | P x k} = ∅ := by
          ext x; exact ⟨fun ⟨h,_⟩ => (hk h).elim,False.elim⟩
        rw [he]; exact MeasurableSet.empty
    have hE : MeasurableSet {x | ∃ k, P x k} := by
      rw [show {x | ∃ k, P x k} = ⋃ k, {x | P x k} by ext x; simp]
      exact MeasurableSet.iUnion hPm
    apply measurable_to_countable'
    intro k
    have he : j ⁻¹' ({k}:Set (Fin (n+1))) =
        ({x | P x k ∧ ∀ l : ℕ, l<(k:ℕ) → ¬ P x l}) ∪ ({x | ¬ ∃ l, P x l} ∩ {x | (0:Fin (n+1))=k}) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_setOf_eq,Set.mem_inter_iff]
      by_cases hx : ∃ l, P x l
      · simp [j,hx]
        constructor
        · intro h
          have he : Nat.find hx = k := congrArg Fin.val h
          exact ⟨he ▸ Nat.find_spec hx,fun l hl => Nat.find_min hx (he.symm ▸ hl)⟩
        · intro h
          apply Fin.ext
          exact le_antisymm (Nat.find_min' hx h.1) (le_of_not_gt (fun hl => h.2 _ hl (Nat.find_spec hx)))
      · simp [j,hx,show ¬P x k from fun h => hx ⟨k,h⟩]
    rw [he]
    have Hb : MeasurableSet {x | P x k ∧ ∀ l : ℕ, l<(k:ℕ) → ¬ P x l} := by
      rw [show {x | P x k ∧ ∀ l : ℕ, l<(k:ℕ) → ¬ P x l} =
          {x | P x k} ∩ ⋂ l : ℕ, ⋂ _ : l<(k:ℕ), {x|P x l}ᶜ by ext x; simp]
      exact (hPm k).inter (MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun _ : l<(k:ℕ) => (hPm l).compl)))
    have hZ : MeasurableSet {x : X | (0:Fin (n+1))=k} := by
      by_cases h : (0:Fin (n+1))=k
      · rw [show {x : X | (0:Fin (n+1))=k} = univ by ext x; simp [h]]; exact MeasurableSet.univ
      · rw [show {x : X | (0:Fin (n+1))=k} = ∅ by ext x; simp [h]]; exact MeasurableSet.empty
    exact Hb.union (hE.compl.inter hZ)
  refine ⟨s,hs,Fin (n+1),inferInstance,C,j,hj,(measure_mono (t:=⋃ l, V l ∆ U l) ?_).trans_lt ?_⟩
  · intro x hx
    by_contra hn
    have he (l : Fin (n+1)) : x∈V l ↔ x∈U l := by
      have hh : x∉V l ∆ U l := fun h => hn (Set.mem_iUnion.mpr ⟨l,h⟩)
      simpa only [Set.mem_symmDiff,not_or,not_and,not_not,iff_def] using hh
    let k := i (H x)
    have hP' : ∃ l, P x l := ⟨k, k.isLt,(he k).mpr rfl⟩
    have hjk : j x=k := by
      have Hj := Nat.find_spec hP'
      obtain ⟨hl,hh⟩ := Hj
      have Hk : i (H x) = (⟨Nat.find hP',hl⟩ : Fin (n+1)) :=
        (he ⟨Nat.find hP',hl⟩).mp hh
      simpa [j,hP',k] using Hk.symm
    rw [Set.mem_setOf_eq,hjk] at hx
    exact (not_lt.mpr hx) (hcover (H x) (by simpa [K,Metric.mem_closedBall] using hHB x))
  · refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    refine (ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hV k)).trans_le ?_
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,η]
    push_cast
    exact le_of_eq (ENNReal.mul_div_cancel (a:=(n:ℝ≥0∞)+1) (by positivity) (by simp))
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
theorem measures_const_of_null_invariants {X G : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : G → X → X)
    (hN : ∀ E : Set X, MeasurableSet E → (∀ g, T g ⁻¹' E =ᵐ[μ] E) → μ E=0 ∨ μ Eᶜ=0)
    {f : X → ℂ} (hf : Measurable f) (hI : ∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) :
    ∃ c, f =ᵐ[μ] Function.const X c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro E hE
  have H := hN (f ⁻¹' E) (hf hE) (fun g => (hI g).mono (fun x hx =>
    congrArg (fun y => y∈E) hx))
  rcases H with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h)
  · exact Or.inl ((ae_iff).mpr (by exact h))
theorem maximal_relative_wild {X G : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [Group G] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (r : G → ComplexAlg) (hr : ∀ a, ‖(r a:ℂ)‖=1)
    (rr : ∀ z : ComplexAlg, ‖(z:ℂ)‖=1 → ∃ g, r g=z)
    (hTwo : ∀ x : RealAlg, |(x:ℝ)| ≤ 2 → ∃ a b : G, r a+r b=ri x) :
    ∃ A : FactorTag X, RelativeWildGood μ A r ∧
      (∀ a : G, @Measurable X X A.σ A.σ (fun x : X => a • x)) ∧
      (∀ a : G, ∀ᵐ x ∂μ, factorKernel μ A (a • x) = (factorKernel μ A x).map (fun y : X => a • y)) ∧
      ∀ f : X×X → ℂ, Measurable f →
        (∀ g : G, ∀ᵐ p ∂(μ ⊗ₘ factorKernel μ A), f (g • p.1,g • p.2)=f p) →
        ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ A] Function.const (X×X) c := by
  let T (g : G) : X ≃ᵐ X := MeasurableEquiv.smul g
  have hT (g : G) : MeasurePreserving (T g) μ μ := measurePreserving_smul g μ
  have hTa (g k : G) : (T (g*k) : X → X)=T g ∘ T k := funext (fun x => mul_smul g k x)
  have hi (g : G) : (T g).symm = T g⁻¹ := by ext x; rfl
  have hErg (f : X → ℂ) (hf : Measurable f) (hI : ∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) :
      ∃ c, f =ᵐ[μ] Function.const X c := by
    refine measures_const_of_null_invariants μ (fun g => ⇑(T g)) ?_ hf hI
    intro E hE hInv
    have H := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G:=G) (μ:=μ) hE hInv
    rcases (eventuallyConst_set'.mp H) with h | h
    · exact Or.inl (ae_eq_empty.mp h)
    · exact Or.inr (ae_eq_univ.mp h)
  let P (m : MeasurableSpace X) := ∀ h : m ≤ m₀, @RelativeWildGood X G m₀ _ _ μ _ (@FactorTag.mk X m₀ m h) r
  have hbot : P ⊥ := fun _ => relative_wild_good_bot μ r rr hT
  have hk (A : FactorTag X) (hA : ∀ a, @Measurable X X A.σ A.σ (T a)) (a : G) :
      ∀ᵐ x ∂μ, factorKernel μ A (a • x) =
        (factorKernel μ A x).map (fun y : X => a • y) :=
    factorKernel_covariant μ A (T a) (hT a) (hA a) (by rw [hi]; exact hA _)
  let ε : ℝ≥0∞ := 1/10000
  have hε : 0<ε := by norm_num [ε]
  have hε' : ε.toReal=(1/10000:ℝ) := by norm_num [ε]
  have hεt : ε ≠ ∞ := by simp [ε]
  have hnchain (S : Set (MeasurableSpace X)) (hne : S.Nonempty) (hS : IsChain (·≤·) S)
      (hs : ∀ a∈S, a ≤ m₀ ∧ P a ∧ ∀ g, @Measurable X X a a (T g)) :
      P (sSup S) := by
    intro hL
    let B : FactorTag X := ⟨sSup S,hL⟩
    have hBs (g : G) : @Measurable X X B.σ B.σ (T g) := by
      change @Measurable X X (sSup S) (sSup S) (T g)
      rw [measurable_iff_comap_le,sSup_eq_iSup',MeasurableSpace.comap_iSup]
      exact iSup_le (fun b => (measurable_iff_comap_le.mp ((hs b b.property).2.2 g)).trans (le_iSup _ b))
    refine relative_wild_good_transport μ B r hr rr hTwo hT (hk B hBs) ?_
    intro U H hH hHB δ hδ
    obtain ⟨R,hR⟩ := hHB
    have hR0 : 0≤R := (norm_nonneg _).trans (hR (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)))
    obtain ⟨s,hs',J,hJ,Q,j,hj,happrox⟩ :=
      chain_finite_approx μ hS hne (fun s hs' => (hs s hs').1) hH hR0 hR hδ hε
    letI : MeasurableSpace X := m₀
    let A : @FactorTag X m₀ := ⟨s,(hs s hs').1⟩
    refine ⟨A,le_sSup hs',(hs s hs').2.1 A.le,hk A (hs s hs').2.2,
        J,hJ,(fun j _ => Q j),(fun _ => measurable_const),?_⟩
    intro g
    refine ⟨fun x => j (T g x),hj.comp ((hs s hs').2.2 g),?_⟩
    have hjm : @Measurable X J m₀ ⊤ j := hj.mono A.le le_rfl
    have hM : MeasurableSet {x | δ≤dist (H x) (Q (j x))} := by
      letI : MeasurableSpace J := ⊤
      letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
      exact measurableSet_le measurable_const ((hH.mono hL le_rfl).dist
        ((measurable_of_countable (α:=J) Q).comp hjm))
    rw [show {x | δ≤dist (H (g • x)) (Q (j (T g x)))} =
        T g ⁻¹' {x | δ≤dist (H x) (Q (j x))} by rfl,measureReal_def,
      ← Measure.map_apply (hT g).measurable hM,(hT g).map_eq,← hε']
    exact ENNReal.toReal_mono hεt happrox.le
  have hncomp (A : BaseSigma X) (hA : P A.σ)
      (hAs : ∀ a, @Measurable X X A.σ A.σ (T a)) :
      P (relativeCompactSigma μ A (fun g => ⇑(T g)) hT) := by
    intro he
    let B : FactorTag X := ⟨_,he⟩
    let A' : FactorTag X := ⟨A.σ,A.le⟩
    have hBs : ∀ a, @Measurable X X B.σ B.σ (T a) :=
      relativeCompactSigma_preimage μ A (fun g => ⇑(T g)) hT hTa
    refine relative_wild_good_transport μ B r hr rr hTwo hT (hk B hBs) ?_
    intro U H hH hHB δ hδ
    obtain ⟨R,hR⟩ := hHB
    have hR0 : 0≤R := (norm_nonneg _).trans (hR (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)))
    obtain ⟨J,hJ,Q,hQ,happrox⟩ := relativeCompact_measurable_net μ A
      (fun g => ⇑(T g)) hT hH hR0 hR hδ hε
    refine ⟨A',relativeCompactSigma_base μ A (fun g => ⇑(T g)) hT hAs,hA A.le,
      hk A' hAs,J,hJ,Q,hQ,?_⟩
    intro g
    obtain ⟨j,hj,hj'⟩ := happrox g
    refine ⟨j,hj,?_⟩
    simp_rw [measureReal_def,dist_eq_norm,← hε']
    exact ENNReal.toReal_mono hεt hj'.le
  obtain ⟨A,hA,hAs,hPair⟩ := maximal_compact_factor μ T hT hTa hi hErg P hbot hnchain hncomp
  refine ⟨A,hA A.le,hAs,hk A hAs,?_⟩
  exact fun f hf hI => measures_const_of_null_invariants (μ ⊗ₘ factorKernel μ A)
    (fun g => Prod.map (T g) (T g)) hPair hf hI
end D706
namespace D706
open Filter Set Function
open scoped ENNReal ComplexConjugate Topology
theorem alg_norm_mem (x : ComplexAlg) : ‖(x:ℂ)‖ ∈ algebraicClosure ℚ ℝ := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [Complex.sq_norm,Complex.normSq_apply]
  exact ((alg_re_mem x).mul (alg_re_mem x)).add ((alg_im_mem x).mul (alg_im_mem x))
noncomputable def normAlg (x : ComplexAlg) : RealAlg := ⟨‖(x:ℂ)‖,alg_norm_mem x⟩
theorem alg_unit_sequence {z : ℂ} (hz : ‖z‖=1) :
    ∃ a : ℕ → ComplexAlg, (∀ n, ‖(a n:ℂ)‖=1) ∧ Tendsto (fun n => (a n:ℂ)) atTop (𝓝 z) := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp (dense_complexAlg z)
  choose y hy using hx
  have H : Tendsto (fun n => (y n:ℂ)) atTop (𝓝 z) := by simpa only [hy] using hlim
  have hnon : ∀ᶠ n in atTop, 0<‖(y n:ℂ)‖ := by
    have HN := H.norm
    rw [hz] at HN
    exact HN.eventually (Ioi_mem_nhds zero_lt_one)
  let a (n : ℕ) := if y n = 0 then 1 else y n / ri (normAlg (y n))
  have ha (n : ℕ) : ‖(a n:ℂ)‖=1 := by
    by_cases h : y n=0
    · simp [a,h]
    · have h' : (y n:ℂ) ≠ 0 := by
        intro he; exact h (Subtype.ext he)
      dsimp only [a]
      rw [if_neg h,(algebraicClosure ℚ ℂ).coe_div,coe_ri,norm_div,Complex.norm_real,normAlg]
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h')]
  refine ⟨a,ha,?_⟩
  have hden : Tendsto (fun n => (‖(y n:ℂ)‖:ℂ)) atTop (𝓝 (1:ℂ)) := by
    simpa [hz,Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp H.norm)
  have he := H.div hden one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [hnon] with n hn
  have hn' : y n ≠ 0 := by
    intro he
    rw [he,(algebraicClosure ℚ ℂ).coe_zero,norm_zero] at hn
    exact (lt_irrefl _ hn)
  simp only [a,if_neg hn',(algebraicClosure ℚ ℂ).coe_div,coe_ri,normAlg]
  rfl
end D706
namespace D706
theorem finite_hilbert_jensen {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type*} [Fintype I] [Nonempty I] (v : I → H) :
    ‖((Fintype.card I : ℝ)⁻¹) • (∑ i, v i)‖^2 ≤
      ((Fintype.card I : ℝ)⁻¹) * ∑ i, ‖v i‖^2 := by
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),mul_pow]
  calc
    _ ≤ ((Fintype.card I : ℝ)⁻¹)^2 * (∑ i, ‖v i‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (sq_nonneg _)
    _ ≤ ((Fintype.card I : ℝ)⁻¹)^2 * ((Fintype.card I : ℝ) * ∑ i, ‖v i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖v i‖))
    _ = _ := by field_simp
theorem finite_shift_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (v : I → J → H) :
    ‖((Fintype.card I : ℝ)⁻¹) • (∑ i, ((Fintype.card J : ℝ)⁻¹) • (∑ j, v i j))‖^2 ≤
      ((Fintype.card J : ℝ)⁻¹)^2 * ∑ j : J, ∑ k : J,
        ((Fintype.card I : ℝ)⁻¹) * ∑ i : I, (inner ℂ (v i j) (v i k)).re := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine (finite_hilbert_jensen (fun i => ((Fintype.card J : ℝ)⁻¹) • (∑ j, v i j))).trans ?_
  have h (i : I) : ‖((Fintype.card J : ℝ)⁻¹) • (∑ j, v i j)‖^2 =
      ((Fintype.card J : ℝ)⁻¹)^2 * ∑ j : J, ∑ k : J, (inner ℂ (v i j) (v i k)).re := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,norm_sq_eq_re_inner (𝕜:=ℂ)]
    simp only [sum_inner,inner_sum,Complex.re_sum,RCLike.re_eq_complex_re]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Finset.mul_sum]
  change ((Fintype.card I : ℝ)⁻¹) *
    (((Fintype.card J : ℝ)⁻¹)^2 * ∑ i : I, ∑ j : J, ∑ k : J, (inner ℂ (v i j) (v i k)).re) ≤ _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_of_eq
  congr 1
  funext j
  rw [Finset.sum_comm]
end D706
namespace D706
open Filter
open scoped Topology InnerProductSpace BigOperators
noncomputable def hAvg {H : Type*} [AddCommMonoid H] [SMul ℝ H] {I : Type*}
    [Fintype I] (v : I → H) : H :=
  ((Fintype.card I : ℝ)⁻¹) • (∑ i, v i)
theorem hAvg_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type*} [Fintype I] [Nonempty I] {v : I → H} {C : ℝ} (h : ∀ i, ‖v i‖ ≤ C) :
    ‖hAvg v‖ ≤ C := by
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [hAvg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_eq_div]
  apply (div_le_iff₀ hn).mpr
  exact (norm_sum_le _ _).trans (by simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => h i))
theorem hAvg_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type*} [Fintype I] (f g : I → H) :
    hAvg f - hAvg g = hAvg (fun i => f i - g i) := by
  simp [hAvg,Finset.sum_sub_distrib,smul_sub]
theorem hAvg_comm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I J : Type*} [Fintype I] [Fintype J] (v : I → J → H) :
    hAvg (fun i => hAvg (fun j => v i j)) = hAvg (fun j => hAvg (fun i => v i j)) := by
  simp only [hAvg,← Finset.smul_sum,smul_smul]
  rw [mul_comm,Finset.sum_comm]
theorem hAvg_const {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type*} [Fintype I] [Nonempty I] (x : H) :
    hAvg (fun _ : I => x) = x := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [hAvg,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hn]
theorem vanDerCorput_of_finite_shifts {G H : Type*} [AddGroup G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (m : ℕ → ℕ) (u : ∀ n : ℕ, Fin (m n+1) → G) (v : G → H) (a : G → ℝ)
    (hshift : ∀ g : G,
      Tendsto (fun n => hAvg (fun i => v (g+u n i)) - hAvg (fun i => v (u n i))) atTop (𝓝 0))
    (hcor : ∀ g k : G, ∀ ε > (0:ℝ),
      ∀ᶠ n in atTop, hAvg (fun i => (inner ℂ (v (g+u n i)) (v (k+u n i))).re) ≤ a (g-k)+ε)
    (hsmall : ∀ ε > (0:ℝ), ∃ (M : ℕ) (s : Fin (M+1) → G),
      hAvg (fun j => hAvg (fun k => a (s j-s k))) < ε) :
    Tendsto (fun n => hAvg (fun i => v (u n i))) atTop (𝓝 0) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := (ε/2)^2/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M,s,hs⟩ := hsmall δ hδ
  have h1 (j : Fin (M+1)) : ∀ᶠ n in atTop,
      ‖hAvg (fun i => v (s j+u n i)) - hAvg (fun i => v (u n i))‖ < ε/2 := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp (hshift (s j)) (ε/2) (by linarith))
  have h2 (j k : Fin (M+1)) : ∀ᶠ n in atTop,
      hAvg (fun i => (inner ℂ (v (s j+u n i)) (v (s k+u n i))).re) ≤ a (s j-s k)+δ :=
    hcor _ _ δ hδ
  filter_upwards [Filter.eventually_all.mpr h1,
    Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (h2 j))]
    with n hn hn'
  let X := hAvg (fun i => v (u n i))
  let Y := hAvg (fun j => hAvg (fun i => v (s j + u n i)))
  have hXY : ‖X-Y‖ ≤ ε/2 := by
    rw [norm_sub_rev]
    change ‖Y-X‖ ≤ _
    dsimp only [Y]
    rw [← hAvg_const (I:=Fin (M+1)) (x:=X),hAvg_sub]
    exact hAvg_norm_le (fun j => (hn j).le)
  have he2 : ‖Y‖^2 ≤ hAvg (fun j => hAvg (fun k =>
      hAvg (fun i => (inner ℂ (v (s j+u n i)) (v (s k+u n i))).re))) := by
    dsimp only [Y]
    rw [← hAvg_comm (fun i j => v (s j+ u n i))]
    have H := finite_shift_energy_bound (fun (i : Fin (m n+1)) (j : Fin (M+1)) => v (s j+u n i))
    simpa [hAvg,smul_eq_mul,Finset.mul_sum,mul_assoc,pow_two] using H
  have hm : hAvg (fun j => hAvg (fun k =>
      hAvg (fun i => (inner ℂ (v (s j+u n i)) (v (s k+u n i))).re))) ≤
      hAvg (fun j => hAvg (fun k => a (s j-s k)))+δ := by
    calc
      _ ≤ hAvg (fun j => hAvg (fun k => a (s j-s k)+δ)) := by
        simp only [hAvg,smul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun k _ => hn' j k)
      _ = _ := by
        have hAdd (x : Fin (M+1) → ℝ) :
            hAvg (fun i => x i+δ) = hAvg x+δ := by
          change (↑(Fintype.card (Fin (M+1))) : ℝ)⁻¹ * (∑ i, (x i+δ)) = _
          rw [Finset.sum_add_distrib,mul_add]
          change hAvg x + hAvg (fun _ : Fin (M+1) => δ) = _
          rw [hAvg_const]
        simp_rw [hAdd]
  have hY : ‖Y‖ < ε/2 := by
    have H := he2.trans hm |>.trans_lt (add_lt_add_left hs δ)
    change ‖Y‖^2 < δ+δ at H
    dsimp only [δ] at H
    nlinarith [norm_nonneg Y]
  rw [dist_zero_right]
  change ‖X‖ < ε
  have H := norm_add_le (X-Y) Y
  rw [sub_add_cancel] at H
  linarith
end D706
namespace D706
open Filter Finset
open scoped BigOperators Topology
theorem hAvg_equiv {H I J : Type*} [AddCommMonoid H] [SMul ℝ H] [Fintype I] [Fintype J]
    (e : I ≃ J) (f : J → H) : hAvg (fun i => f (e i)) = hAvg f := by
  rw [hAvg,hAvg,Fintype.card_congr e,Equiv.sum_comp e]
theorem hAvg_prod {H I J : Type*} [AddCommMonoid H] [Module ℝ H] [Fintype I] [Fintype J]
    (f : I × J → H) : hAvg f = hAvg (fun i => hAvg (fun j => f (i,j))) := by
  rw [hAvg,Fintype.card_prod,Fintype.sum_prod_type, Nat.cast_mul,mul_inv]
  simp only [hAvg,← Finset.smul_sum,smul_smul]
theorem hAvg_one_dir {G H : Type*} [AddCommGroup G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (hN : 0 < N) (g : G) (f : G → H) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : G) :
    ‖hAvg (fun i : Fin N => f (x+g+i.val • g)) - hAvg (fun i : Fin N => f (x+i.val • g))‖ ≤ 2*C/N := by
  have he : (∑ i : Fin N, f (x+g+i.val • g)) - (∑ i : Fin N, f (x+i.val • g)) =
      f (x+N • g) - f x := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (x+g+j • g)),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => f (x+j • g))]
    have hh j : x+g+j • g = x+(j+1) • g := by rw [succ_nsmul]; abel
    simp_rw [hh]
    have ha := sum_range_succ' (fun j : ℕ => f (x+j • g)) N
    have hb := sum_range_succ (fun j : ℕ => f (x+j • g)) N
    simp only [zero_nsmul, add_zero] at ha
    rw [hb] at ha
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm,add_left_comm,add_assoc] using ha.symm
  simp only [hAvg,Fintype.card_fin,← smul_sub,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have Hb := (norm_sub_le (f (x+N • g)) (f x)).trans (add_le_add (hC _) (hC _))
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  linarith
def AvgBox (N : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin N × AvgBox N k
instance (N k : ℕ) : Fintype (AvgBox N k) := by
  induction k with
  | zero => change Fintype Unit; infer_instance
  | succ k ih => change Fintype (Fin N × AvgBox N k); exact instFintypeProd _ _
instance {N k : ℕ} [NeZero N] : Nonempty (AvgBox N k) := by
  induction k with
  | zero => change Nonempty Unit; infer_instance
  | succ k ih => change Nonempty (Fin N × AvgBox N k); exact ⟨0,Classical.choice ih⟩
def boxVal {G : Type*} [AddCommGroup G] (N : ℕ) (g : ℕ → G) : (k : ℕ) → AvgBox N k → G
  | 0, _ => 0
  | k+1, x => x.1.val • g k + boxVal N g k x.2
theorem hAvg_box_shift {G H : Type*} [AddCommGroup G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} [NeZero N] (g : ℕ → G) (n i : ℕ) (hi : i < n)
    (f : G → H) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : G) :
    ‖hAvg (fun z : AvgBox N n => f (x+g i+boxVal N g n z)) -
      hAvg (fun z : AvgBox N n => f (x+boxVal N g n z))‖ ≤ 2*C/N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    change ‖hAvg (fun z : Fin N × AvgBox N n => f (x+g i+(z.1.val • g n+boxVal N g n z.2))) -
      hAvg (fun z : Fin N × AvgBox N n => f (x+(z.1.val • g n+boxVal N g n z.2)))‖ ≤ _
    rw [hAvg_prod,hAvg_prod]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|hh
    · rw [hAvg_sub]
      apply hAvg_norm_le
      intro j
      convert ih hh (x+j.val • g n) using 4 <;> first | rfl | (funext k; congr 1; abel) | abel
    · subst i
      rw [hAvg_comm (fun (j : Fin N) (z : AvgBox N n) => f (x+g n+(j.val • g n+boxVal N g n z))),
        hAvg_comm (fun (j : Fin N) (z : AvgBox N n) => f (x+(j.val • g n+boxVal N g n z))),hAvg_sub]
      apply hAvg_norm_le
      intro z
      have HH := hAvg_one_dir hN (g n) f hC (x+boxVal N g n z)
      have e1 (j : Fin N) : x+g n+(j.val • g n+boxVal N g n z) = x+boxVal N g n z+g n+j.val • g n := by abel
      have e2 (j : Fin N) : x+(j.val • g n+boxVal N g n z) = x+boxVal N g n z+j.val • g n := by abel
      simpa only [e1,e2] using HH
theorem exists_uniform_asymptotic_average {G : Type} [AddCommGroup G] [Countable G] :
    ∃ (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G),
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (f : G → H) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (g : G),
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0) := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat G
  let m n := Fintype.card (AvgBox (n+1) n)-1
  have hcard (n) : Fintype.card (AvgBox (n+1) n) = m n+1 := by
    have H := Fintype.card_pos (α:=AvgBox (n+1) n)
    dsimp [m]
    omega
  let e (n : ℕ) : (AvgBox (n+1) n) ≃ Fin (m n+1) := Fintype.equivFinOfCardEq (hcard n)
  refine ⟨m,fun n i => boxVal (n+1) g n ((e n).symm i),?_⟩
  intro H _ _ f C hC h
  obtain ⟨i,rfl⟩ := hg h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (2*C))).2 ε hε
  filter_upwards [H,Filter.eventually_gt_atTop i] with n hn hi
  rw [dist_zero_right, hAvg_equiv (e n).symm (fun z => f (g i+boxVal (n+1) g n z)),
    hAvg_equiv (e n).symm (fun z => f (boxVal (n+1) g n z))]
  have HN := hAvg_box_shift (N:=n+1) g n i hi f hC 0
  simp only [zero_add] at HN
  refine HN.trans_lt ?_
  refine lt_of_le_of_lt ?_ hn
  by_cases hn' : n=0
  · omega
  · exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ((norm_nonneg (f 0)).trans (hC 0)))
      (by exact_mod_cast Nat.pos_of_ne_zero hn') (by exact_mod_cast Nat.le_succ n)
end D706
open Filter Set
open scoped Topology InnerProductSpace
namespace D706
theorem closed_strong_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : ℕ → H →L[ℂ] H) (hA : ∀ n, ‖A n‖ ≤ 1) :
    IsClosed {x | Tendsto (fun n => A n x) atTop (𝓝 0)} := by
  refine closure_subset_iff_isClosed.mp (fun x hx => ?_)
  rw [Metric.mem_closure_iff] at hx
  change Tendsto (fun n => A n x) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := hx (ε/2) (by linarith)
  change Tendsto (fun n => A n y) atTop (𝓝 0) at hy
  have hh := Metric.tendsto_nhds.mp hy (ε/2) (by linarith)
  filter_upwards [hh] with n hn
  rw [dist_zero_right] at hn ⊢
  rw [dist_eq_norm] at hxy
  have hB := (A n).le_of_opNorm_le (hA n) (x-y)
  rw [one_mul] at hB
  have ht := norm_add_le (A n (x-y)) (A n y)
  rw [← map_add, sub_add_cancel] at ht
  linarith
theorem ergodic_from_generators {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Submodule ℂ H) [CompleteSpace S]
    (A : ℕ → H →L[ℂ] H) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hfix : ∀ x ∈ S, ∀ n, A n x = x) (D : Set H)
    (hD : ∀ x ∈ D, Tendsto (fun n => A n x) atTop (𝓝 0))
    (hspan : Sᗮ ≤ (Submodule.span ℂ D).topologicalClosure) (x : H) :
    Tendsto (fun n => A n x) atTop (𝓝 (S.starProjection x)) := by
  let T : Submodule ℂ H :=
    { carrier := {x | Tendsto (fun n => A n x) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        simpa [add_zero] using hu.add hv
      smul_mem' := by
        intro c u hu
        simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul hu) }
  have hT : IsClosed (T : Set H) := closed_strong_zero A hA
  have hDT : Submodule.span ℂ D ≤ T := Submodule.span_le.mpr hD
  have hC : (Submodule.span ℂ D).topologicalClosure ≤ T := by
    change closure (↑(Submodule.span ℂ D) : Set H) ⊆ (T : Set H)
    exact closure_minimal hDT hT
  let y := S.starProjection x
  have hy : y ∈ S := (S.orthogonalProjectionOnto x).2
  have hxy : x-y ∈ T := hC (hspan (Submodule.sub_starProjection_mem_orthogonal x))
  have hxy' : Tendsto (fun n => A n (x-y)) atTop (𝓝 0) := hxy
  have hy' : Tendsto (fun n => A n y) atTop (𝓝 y) := by
    simp [hfix y hy]
  simpa only [← map_add, sub_add_cancel, zero_add] using hxy'.add hy'
section CommonInvariant
variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def commonFixed (U : G → H ≃ₗᵢ[ℂ] H) : Submodule ℂ H where
  carrier := {x | ∀ g, U g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' hu hv g := by rw [map_add, hu g, hv g]
  smul_mem' a x hx g := by rw [map_smul,hx g]
omit [CompleteSpace H] in
theorem commonFixed_closed (U : G → H ≃ₗᵢ[ℂ] H) :
    IsClosed (commonFixed U : Set H) := by
  change IsClosed {x | ∀ g, U g x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun g => isClosed_eq (U g).continuous continuous_id)
theorem commonFixed_eq_orthogonal (U : G → H ≃ₗᵢ[ℂ] H) :
    commonFixed U = (Submodule.span ℂ {z | ∃ g x, z = U g x - x})ᗮ := by
  ext z
  constructor
  · intro hz
    refine (Submodule.mem_orthogonal _ _).mpr (fun x hx => ?_)
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_left,hx,hy,zero_add])
      (fun a x _ hx => by rw [inner_smul_left,hx,mul_zero]) hx
    obtain ⟨g,y,rfl⟩ := hy
    rw [inner_sub_left, ← show U g z = z from hz g, LinearIsometryEquiv.inner_map_map,
      show U g z = z from hz g, sub_self]
  · intro hz g
    have hh := (Submodule.mem_orthogonal _ _).mp hz (U g z-z)
      (Submodule.subset_span ⟨g,z,rfl⟩)
    rw [inner_sub_left,sub_eq_zero] at hh
    exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜:=ℂ)
      (by rw [LinearIsometryEquiv.norm_map])
      (by rw [hh]; exact (norm_sq_eq_re_inner (𝕜:=ℂ) z).symm)
noncomputable def commonProjection (U : G → H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  letI : CompleteSpace (commonFixed U) := (commonFixed_closed U).completeSpace_coe
  (commonFixed U).starProjection
theorem common_ergodic_projection (U : G → H ≃ₗᵢ[ℂ] H)
    (A : ℕ → H →L[ℂ] H) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hfix : ∀ x ∈ commonFixed U, ∀ n, A n x = x)
    (ht : ∀ g x, Tendsto (fun n => A n (U g x-x)) atTop (𝓝 0)) (x : H) :
    Tendsto (fun n => A n x) atTop (𝓝 (commonProjection U x)) := by
  let S := commonFixed U
  have hS : CompleteSpace S := (commonFixed_closed U).completeSpace_coe
  let D : Set H := {z | ∃ g x, z = U g x-x}
  have hspan : Sᗮ ≤ (Submodule.span ℂ D).topologicalClosure := by
    rw [show S=(Submodule.span ℂ D)ᗮ from commonFixed_eq_orthogonal U,
      Submodule.orthogonal_orthogonal_eq_closure]
  exact ergodic_from_generators S A hA hfix D
    (fun z hz => by obtain ⟨g,y,rfl⟩ := hz; exact ht g y) hspan x
end CommonInvariant
end D706
namespace D706
open Filter
open scoped Topology BigOperators
theorem unitary_average_tendsto {G H : Type} [AddCommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → H) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (U : G → H ≃ₗᵢ[ℂ] H) (hU : ∀ g k x, U (g+k) x=U g (U k x)) (x : H) :
    Tendsto (fun n => hAvg (fun i => U (u n i) x)) atTop (𝓝 (commonProjection U x)) := by
  let A (n : ℕ) : H →L[ℂ] H := ((Fintype.card (Fin (m n+1)):ℝ)⁻¹) •
    ∑ i : Fin (m n+1), (U (u n i)).toLinearIsometry.toContinuousLinearMap
  have ha (n : ℕ) (x : H) : A n x = hAvg (fun i => U (u n i) x) := by
    simp [A,hAvg]
  have hAn (n : ℕ) : ‖A n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,ha]
    exact hAvg_norm_le (fun _ => by simp)
  have hAf (x : H) (hx : x ∈ commonFixed U) (n : ℕ) : A n x = x := by
    rw [ha]
    simp_rw [show ∀ g, U g x=x from hx]
    exact hAvg_const _
  have hAt (g : G) (y : H) : Tendsto (fun n => A n (U g y-y)) atTop (𝓝 0) := by
    simp_rw [map_sub,ha,← hU,add_comm _ g]
    exact hu (fun k => U k y) ‖y‖ (fun _ => by simp) g
  simpa only [ha] using common_ergodic_projection U A hAn hAf hAt x
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate
noncomputable def koopman {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) : (X →₂[μ] ℂ) ≃ₗᵢ[ℂ] (X →₂[μ] ℂ) :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ T hT) (by
    intro f
    refine ⟨Lp.compMeasurePreserving T.symm hT.symm f,?_⟩
    change (Lp.compMeasurePreserving T hT) ((Lp.compMeasurePreserving T.symm hT.symm) f) = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving ((Lp.compMeasurePreserving T.symm hT.symm) f) hT,
      hT.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hT.symm)] with x hx hx'
    exact hx.trans (hx'.trans (congrArg (⇑f) (T.symm_apply_apply x))))
theorem koopman_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (f : X →₂[μ] ℂ) :
    (⇑(koopman μ T hT f)) =ᵐ[μ] (⇑f ∘ T) := Lp.coeFn_compMeasurePreserving _ _
theorem koopman_comp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T S U : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hU : MeasurePreserving U μ μ) (h : (U : X → X) = S ∘ T) (f : X →₂[μ] ℂ) :
    koopman μ U hU f = koopman μ T hT (koopman μ S hS f) := by
  apply Lp.ext
  filter_upwards [koopman_ae μ U hU f,koopman_ae μ T hT (koopman μ S hS f),
    hT.quasiMeasurePreserving.ae (koopman_ae μ S hS f)] with x hx hx' hx''
  rw [hx,hx']
  change f (U x) = (koopman μ S hS f) (T x)
  rw [hx'',h]
  rfl
theorem fixed_koopman_const {X G : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : G → X ≃ᵐ X) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    {f : X →₂[μ] ℂ} (hf : ∀ g, koopman μ (T g) (hT g) f = f) :
    ∃ c, (⇑f) =ᵐ[μ] Function.const X c := by
  let f' := (Lp.aestronglyMeasurable f).mk f
  have he : (⇑f) =ᵐ[μ] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hfe (g) : ∀ᵐ x ∂μ, f' (T g x) = f' x := by
    have H := koopman_ae μ (T g) (hT g) f
    rw [hf g] at H
    filter_upwards [H,he,(hT g).quasiMeasurePreserving.ae he] with x hx hx' hx''
    exact hx''.symm.trans (hx.symm.trans hx')
  obtain ⟨c,hc⟩ := hErg f' (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable hfe
  exact ⟨c,he.trans hc⟩
theorem invariantL2_corr_limit {X G : Type} [MeasurableSpace X] [AddCommGroup G]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hTa : ∀ g h, (T (g+h) : X → X) = T h ∘ T g)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → X →₂[μ] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (f g : X →₂[μ] ℂ) (hf : (∫ x, f x ∂μ)=0) :
    Tendsto (fun n => hAvg (fun i => inner ℂ f (koopman μ (T (u n i)) (hT (u n i)) g)))
      atTop (𝓝 0) := by
  let U z := koopman μ (T z) (hT z)
  have hU (a b : G) (f : X →₂[μ] ℂ) : U (a+b) f = U a (U b f) :=
    koopman_comp μ (T a) (T b) (T (a+b)) (hT a) (hT b) (hT (a+b)) (hTa a b) f
  have hlim := unitary_average_tendsto m u hu U hU g
  let P := commonProjection U g
  have hP : P ∈ commonFixed U := by
    letI : CompleteSpace (commonFixed U) := (commonFixed_closed U).completeSpace_coe
    dsimp [P,commonProjection]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c,hc⟩ := fixed_koopman_const μ T hT hErg (f:=P) hP
  have hz : inner ℂ f P = 0 := by
    rw [L2.inner_def]
    have H : (fun x => inner ℂ (f x) (P x)) =ᵐ[μ] fun x => conj (f x) * c := by
      filter_upwards [hc] with x hx
      simp [hx,RCLike.inner_apply,mul_comm]
    rw [integral_congr_ae H,integral_mul_const,integral_conj,hf]
    simp
  have hlim' := ((continuous_const.inner continuous_id : Continuous (fun x => inner ℂ f x)).tendsto _).comp hlim
  rw [hz] at hlim'
  convert hlim' using 1
  funext n
  simp [hAvg,← Complex.coe_smul, inner_smul_right,inner_sum,U]
end D706
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal
namespace D706
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
noncomputable def factorMean {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) (f : X→ℂ) (x : X) : ℂ :=
  ∫ y, f y ∂factorKernel μ A x
theorem factorMean_measurable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f : X→ℂ}
    (hf : Measurable f) :
    @Measurable X ℂ A.σ _ (factorMean μ A f) := by
  exact (hf.stronglyMeasurable.integral_kernel (κ:=condExpKernel μ A.σ)).measurable
theorem factorMean_norm_le {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f : X→ℂ}
    {C : ℝ} (hf : ∀ x, ‖f x‖≤C) (x : X) :
    ‖factorMean μ A f x‖≤C := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_of_nonneg (μ:=factorKernel μ A x) (ae_of_all _ (fun x => norm_nonneg (f x)))
    (integrable_const C) (ae_of_all _ hf)
  simpa using h
theorem factorMean_fixed {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f : X→ℂ}
    (hf : @Measurable X ℂ A.σ _ f) : factorMean μ A f =ᵐ[μ] f := by
  have H := Measure.ae_ae_of_ae_compProd (factorKernel_agrees μ A hf)
  filter_upwards [H] with x hx
  change (∫ y, f y ∂factorKernel μ A x)=f x
  have he : f =ᵐ[factorKernel μ A x] (fun _=>f x) := hx.mono (fun _ h => h.symm)
  exact (integral_congr_ae he).trans (by simp)
theorem factorMean_centered {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f : X→ℂ}
    (hf : Measurable f) {C : ℝ} (hB : ∀ x, ‖f x‖≤C) :
    factorMean μ A (f-factorMean μ A f) =ᵐ[μ] (0 : X → ℂ) := by
  have hfM := factorMean_measurable μ A hf
  filter_upwards [factorMean_fixed μ A hfM] with x hx
  change (∫ y, f y-factorMean μ A f y ∂factorKernel μ A x)=0
  rw [integral_sub (bounded_measurable_integrable _ hf hB)
    (bounded_measurable_integrable _ (hfM.mono A.le le_rfl) (factorMean_norm_le μ A hB))]
  exact sub_eq_zero.mpr hx.symm
theorem factorMean_mul {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f g : X→ℂ}
    (hf : @Measurable X ℂ A.σ _ f) :
    factorMean μ A (f*g) =ᵐ[μ] (f*factorMean μ A g) := by
  have H := Measure.ae_ae_of_ae_compProd (factorKernel_agrees μ A hf)
  filter_upwards [H] with x hx
  change (∫ y, f y*g y ∂factorKernel μ A x)=f x*(∫ y, g y ∂factorKernel μ A x)
  rw [← integral_const_mul]
  exact integral_congr_ae (hx.mono (fun y hy => congrArg (fun z => z*g y) hy.symm))
theorem factorMean_covariance {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X) {f : X→ℂ}
    (hf : Measurable f) {T : X → X} (hT : Measurable T)
    (hκ : ∀ᵐ x ∂μ, factorKernel μ A (T x) = (factorKernel μ A x).map T) :
    factorMean μ A (f ∘ T) =ᵐ[μ] factorMean μ A f ∘ T := by
  filter_upwards [hκ] with x hx
  change (∫ y, f (T y) ∂factorKernel μ A x)=∫ y, f y ∂factorKernel μ A (T x)
  rw [hx,integral_map hT.aemeasurable hf.aestronglyMeasurable]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
noncomputable instance dualAlgPolish : PolishSpace DAlg := by
  letI : Countable ComplexAlg := complexAlg_countable
  letI : PolishSpace Circle := show PolishSpace ↥(Metric.sphere (0:ℂ) 1) from (Metric.isClosed_sphere (x:=(0:ℂ)) (ε:=1)).polishSpace
  exact (eval_closedEmbedding (F:=ComplexAlg) (T:=Circle)).polishSpace
noncomputable def factorSpectrum (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (A : FactorTag DAlg) (z : ComplexAlg) : ℝ :=
  ∫ χ, Complex.normSq (factorMean μ A (fun ψ => cv ψ z) χ) ∂μ
theorem factorSpectrum_bounds (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (A : FactorTag DAlg) (z : ComplexAlg) :
    0≤factorSpectrum μ A z ∧ factorSpectrum μ A z≤1 := by
  refine ⟨integral_nonneg (fun _ => Complex.normSq_nonneg _),?_⟩
  have H (χ : DAlg) : Complex.normSq (factorMean μ A (fun ψ => cv ψ z) χ)≤1 := by
    rw [Complex.normSq_eq_norm_sq]
    have H := factorMean_norm_le μ A (f:=fun ψ => cv ψ z) (C:=1) (fun ψ => (Circle.norm_coe (ψ z)).le) χ
    exact (pow_le_pow_left₀ (norm_nonneg _) H _).trans_eq (one_pow _)
  exact (integral_mono_of_nonneg (ae_of_all μ (fun _ => Complex.normSq_nonneg _))
    (integrable_const (1:ℝ)) (ae_of_all μ H)).trans_eq (by simp)
theorem factorSpectrum_zero (μ : Measure DAlg) [IsProbabilityMeasure μ] (A : FactorTag DAlg) :
    factorSpectrum μ A 0=1 := by
  simp [factorSpectrum,cv,AddChar.map_zero_eq_one,factorMean]
theorem factorSpectrum_covariant (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (A : FactorTag DAlg) {u : ComplexAlg}
    (hT : MeasurePreserving (fun χ : DAlg => u • χ) μ μ)
    (hκ : ∀ᵐ χ ∂μ, factorKernel μ A (u • χ) =
      (factorKernel μ A χ).map (fun ψ : DAlg => u • ψ)) (z : ComplexAlg) :
    factorSpectrum μ A (u*z)=factorSpectrum μ A z := by
  have h := factorMean_covariance μ A (f:=fun ψ => cv ψ z) (cv_cont z).measurable hT.measurable hκ
  have h' : (fun χ => Complex.normSq (factorMean μ A (fun ψ => cv ψ (u*z)) χ)) =ᵐ[μ]
      fun χ => Complex.normSq (factorMean μ A (fun ψ => cv ψ z) (u • χ)) :=
    h.mono (fun χ hχ => congrArg Complex.normSq hχ)
  unfold factorSpectrum
  rw [integral_congr_ae h']
  let F (χ : DAlg) := Complex.normSq (factorMean μ A (fun ψ => cv ψ z) χ)
  have hm : Measurable F := Complex.continuous_normSq.measurable.comp
    ((factorMean_measurable μ A (cv_cont z).measurable).mono A.le le_rfl)
  have H := integral_map (μ:=μ) hT.measurable.aemeasurable (f:=F) hm.aestronglyMeasurable
  rw [hT.map_eq] at H
  exact H.symm
theorem factorSpectrum_radial (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (A : FactorTag DAlg)
    (hT : ∀ u : ComplexAlg, ‖(u:ℂ)‖=1 → MeasurePreserving (fun χ : DAlg => u • χ) μ μ)
    (hκ : ∀ u : ComplexAlg, ‖(u:ℂ)‖=1 → ∀ᵐ χ ∂μ, factorKernel μ A (u • χ) =
      (factorKernel μ A χ).map (fun ψ : DAlg => u • ψ))
    {z y : ComplexAlg} (h : ‖(z:ℂ)‖=‖(y:ℂ)‖) :
    factorSpectrum μ A z=factorSpectrum μ A y := by
  by_cases hy : y=0
  · have hz : z=0 := by
      apply Subtype.ext
      apply norm_eq_zero.mp
      simpa [hy] using h
    rw [hz,hy]
  let a := z/y
  have hy' : (y:ℂ)≠0 := fun h => hy (Subtype.ext h)
  have ha : ‖(a:ℂ)‖=1 := by
    dsimp only [a]
    rw [(algebraicClosure ℚ ℂ).coe_div,norm_div,h,div_self (norm_ne_zero_iff.mpr hy')]
  have he : a*y=z := div_mul_cancel₀ _ hy
  exact he ▸ factorSpectrum_covariant μ A (hT a ha) (hκ a ha) y
theorem factorSpectrum_small_positive (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (A : FactorTag DAlg)
    (hT : ∀ u : ComplexAlg, ‖(u:ℂ)‖=1 → MeasurePreserving (fun χ : DAlg => u • χ) μ μ)
    (hκ : ∀ u : ComplexAlg, ‖(u:ℂ)‖=1 → ∀ᵐ χ ∂μ, factorKernel μ A (u • χ) =
      (factorKernel μ A χ).map (fun ψ : DAlg => u • ψ))
    (hWild : letI : Countable ComplexAlg := complexAlg_countable
      ((conditionalDifference (factorKernel μ A)) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)) : Set DAlg)=0)
    (R : RealAlg) (hR : 0<R) (ε : ℝ) (he : 0<ε) :
    ∃ t : RealAlg, 0<t ∧ t<R ∧ factorSpectrum μ A (ri t)<ε := by
  letI : Countable ComplexAlg := complexAlg_countable
  let κ := factorKernel μ A
  letI : IsMarkovKernel (conditionalDifference κ) := conditionalDifference_markov κ
  let ν := (conditionalDifference κ) ∘ₘ μ
  letI : IsProbabilityMeasure ν := inferInstance
  have hν (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) :
      ν.map (fun d => u • d)=ν := conditionalDifference_invariant μ κ u _ (hT u hu) (hκ u hu)
  let ε' := min ε 1
  have hε' : 0<ε' := lt_min he zero_lt_one
  let R' := min R (1/4)
  have hR' : 0<R' := lt_min hR (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:RealAlg)/R')
  have hN0 : (0:RealAlg)<N := lt_trans (div_pos (by norm_num) hR') hN
  have hNp : 0<N := by exact_mod_cast hN0
  have hmesh : (1:RealAlg)/(N:RealAlg) ≤ R'/2 := by
    apply (div_le_iff₀ hN0).mpr
    have H := (div_lt_iff₀ hR').mp hN
    nlinarith
  obtain ⟨a,ha,ha'⟩ := algebraic_line_small ν hν hWild 1 one_ne_zero hR' (min_le_right _ _) N hNp hmesh ε' hε'
  have hM := conditionalDifference_global_integral μ κ (ri a)
  have hM' : (∫ χ, cv χ (ri a) ∂ν) = (factorSpectrum μ A (ri a):ℂ) := by
    simpa [factorSpectrum,factorMean,integral_complex_ofReal,ν,κ] using hM
  change (∫ χ, cv χ (1*ri a) ∂ν).re < ε' at ha'
  rw [one_mul,hM',Complex.ofReal_re] at ha'
  have han : a≠0 := by
    intro hz
    rw [hz,map_zero,factorSpectrum_zero] at ha'
    exact (not_lt.mpr (min_le_right _ _)) ha'
  refine ⟨|a|,abs_pos.mpr han,ha.trans_le (min_le_left _ _),?_⟩
  have hEq : ‖(ri |a|:ℂ)‖=‖(ri a:ℂ)‖ := by
    rw [coe_ri,coe_ri,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact abs_abs (a:ℝ)
  exact (factorSpectrum_radial μ A hT hκ hEq).trans_lt (ha'.trans_le (min_le_left _ _))
end D706
namespace D706
open Polynomial
noncomputable def Rot : Subgroup ComplexAlgˣ where
  carrier := {u | ‖((↑u : ComplexAlg) : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change ‖((↑u : ComplexAlg) : ℂ) * ((↑v : ComplexAlg) : ℂ)‖ = 1
    rw [norm_mul,hu,hv,one_mul]
  inv_mem' {u} hu := by
    change ‖((↑(u⁻¹) : ComplexAlg) : ℂ)‖ = 1
    have h : ((↑(u⁻¹) : ComplexAlg) : ℂ) = (((↑u : ComplexAlg) : ℂ))⁻¹ := by
      rw [Units.val_inv_eq_inv_val]
      exact (algebraicClosure ℚ ℂ).coe_inv _
    rw [h,norm_inv,hu,inv_one]
noncomputable def rotCoe : Rot →* ComplexAlg :=
  (Units.coeHom ComplexAlg).comp Rot.subtype
theorem rotCoe_norm (u : Rot) : ‖(rotCoe u : ℂ)‖ = 1 := u.2
theorem rotCoe_injective : Function.Injective rotCoe := fun _ _ h => Subtype.ext (Units.ext h)
theorem rot_countable : Countable Rot := by
  letI : Countable ComplexAlg := complexAlg_countable
  exact rotCoe_injective.countable
theorem rot_pow_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun u : Rot => u^n) := by
  intro u
  letI : IsAlgClosure ℚ ComplexAlg := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsAlgClosed ComplexAlg := IsAlgClosure.isAlgClosed ℚ (K:=ComplexAlg)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (rotCoe u) hn
  have hnz : z ≠ 0 := by
    rintro rfl
    have H := rotCoe_norm u
    rw [← hz,zero_pow hn.ne'] at H
    simpa using H
  have hnorm := rotCoe_norm u
  rw [← hz] at hnorm
  change ‖(algebraicClosure ℚ ℂ).subtype (z^n)‖ = 1 at hnorm
  rw [map_pow,norm_pow] at hnorm
  have hunit : ‖(z:ℂ)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [one_pow]
    exact hnorm
  let v : Rot := ⟨Units.mk0 z hnz,hunit⟩
  refine ⟨v,rotCoe_injective ?_⟩
  rw [map_pow]
  change z^n = rotCoe u
  exact hz
end D706
namespace D706
theorem algebraic_real_sum_two_rotations (x : RealAlg) (hx : |(x:ℝ)| ≤ 2) :
    ∃ a b : Rot, rotCoe a + rotCoe b = ri x := by
  let R : ComplexAlg := ri x/2
  have hR : (R:ℂ) = ((x:ℝ):ℂ)/2 := by
    change ((ri x/2 : ComplexAlg) : ℂ) = _
    rw [(algebraicClosure ℚ ℂ).coe_div,coe_ri]
    change ((x:ℝ):ℂ) / (algebraicClosure ℚ ℂ).subtype 2 = _
    rw [map_ofNat]
  letI : IsAlgClosure ℚ ComplexAlg := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsAlgClosed ComplexAlg := IsAlgClosure.isAlgClosed ℚ (K:=ComplexAlg)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1-R^2) (n:=2) (by omega)
  have hc : (z : ℂ)^2 = 1 - (((x:ℝ):ℂ)/2)^2 := by
    have H : ((z^2 : ComplexAlg) : ℂ) = ((1-R^2 : ComplexAlg):ℂ) := congrArg Subtype.val hz
    rw [(algebraicClosure ℚ ℂ).coe_pow] at H
    have H' := (algebraicClosure ℚ ℂ).subtype.map_sub (1:ComplexAlg) (R^2)
    change ((1-R^2 : ComplexAlg):ℂ) = ((1:ComplexAlg):ℂ) - ((R^2:ComplexAlg):ℂ) at H'
    rw [H', (algebraicClosure ℚ ℂ).coe_one, (algebraicClosure ℚ ℂ).coe_pow, hR] at H
    exact H
  have hr : ((z : ℂ).re)^2 - ((z : ℂ).im)^2 = 1 - ((x:ℝ)/2)^2 := by
    have H := congrArg Complex.re hc
    rw [pow_two,pow_two,Complex.mul_re,Complex.sub_re] at H
    have hxdiv : (((x:ℝ):ℂ)/2) = (((x:ℝ)/2 : ℝ):ℂ) := by norm_cast
    rw [hxdiv,Complex.mul_re] at H
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.one_re] at H
    linarith
  have hi : (z:ℂ).im = 0 := by
    have H := congrArg Complex.im hc
    rw [pow_two,pow_two,Complex.mul_im,Complex.sub_im] at H
    have hxdiv : (((x:ℝ):ℂ)/2) = (((x:ℝ)/2 : ℝ):ℂ) := by norm_cast
    rw [hxdiv,Complex.mul_im] at H
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,mul_zero,zero_mul,add_zero,sub_zero] at H
    have hs : ((z:ℂ).re)*((z:ℂ).im)=0 := by nlinarith
    rcases mul_eq_zero.mp hs with hz'|hz'
    · obtain ⟨hxl,hxu⟩ := abs_le.mp hx
      have hh := mul_nonneg (show 0 ≤ 2-(x:ℝ) by linarith) (show 0 ≤ 2+(x:ℝ) by linarith)
      have hh' : ((x:ℝ)/2)^2 ≤ 1 := by nlinarith
      rw [hz'] at hr
      nlinarith [sq_nonneg ((z:ℂ).im)]
    · exact hz'
  let a := R+Ialg*z
  let b := R-Ialg*z
  have hnorm (sgn : ℝ) (hs : sgn=1 ∨ sgn= -1) :
      ‖((x:ℝ):ℂ)/2 + (sgn:ℂ)*Complex.I*(z:ℂ)‖=1 := by
    let u : ℂ := ((x:ℝ):ℂ)/2 + (sgn:ℂ)*Complex.I*(z:ℂ)
    have hR0 : (((x:ℝ):ℂ)/2) = (((x:ℝ)/2:ℝ):ℂ) := by norm_cast
    have hRre : ((((x:ℝ):ℂ)/2)).re = (x:ℝ)/2 := by rw [hR0]; rfl
    have hRim : ((((x:ℝ):ℂ)/2)).im = 0 := by rw [hR0]; rfl
    have hre : u.re = (x:ℝ)/2 := by simp [u,Complex.add_re,Complex.mul_re,Complex.mul_im,hi,hRre]
    have him : u.im = sgn*(z:ℂ).re := by simp [u,Complex.add_im,Complex.mul_re,Complex.mul_im,hi,hRim]
    have H : Complex.normSq u = 1 := by
      rw [Complex.normSq_apply,hre,him]
      rcases hs with h|h <;> rw [h] <;> nlinarith
    rw [Complex.norm_def,H,Real.sqrt_one]
  have ha : ‖(a:ℂ)‖=1 := by
    have H := hnorm 1 (.inl rfl)
    change ‖(algebraicClosure ℚ ℂ).subtype (R+Ialg*z)‖=1
    have hx' : ((R+Ialg*z : ComplexAlg):ℂ) = (R:ℂ)+Complex.I*(z:ℂ) := rfl
    change ‖((R+Ialg*z : ComplexAlg):ℂ)‖=1
    rw [hx',hR]
    simpa only [Complex.ofReal_one,one_mul] using H
  have hb : ‖(b:ℂ)‖=1 := by
    have H := hnorm (-1) (.inr rfl)
    change ‖(algebraicClosure ℚ ℂ).subtype (R-Ialg*z)‖=1
    change ‖↑(R-Ialg*z : ComplexAlg)‖=1
    have hx' : ((R-Ialg*z : ComplexAlg):ℂ) = (R:ℂ)-Complex.I*(z:ℂ) := rfl
    change ‖((R-Ialg*z : ComplexAlg):ℂ)‖=1
    rw [hx',hR]
    simpa [sub_eq_add_neg,neg_mul] using H
  have ha0 : a ≠ 0 := by intro he; rw [he] at ha; simp at ha
  have hb0 : b ≠ 0 := by intro he; rw [he] at hb; simp at hb
  refine ⟨⟨Units.mk0 a ha0,ha⟩,⟨Units.mk0 b hb0,hb⟩,?_⟩
  change a+b=ri x
  dsimp [a,b,R]
  ring
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
noncomputable instance rotAction : MulAction Rot DAlg := MulAction.compHom DAlg rotCoe
instance rotMeasurableConst : MeasurableConstSMul Rot DAlg :=
  ⟨fun a => (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) (rotCoe a)).measurable⟩
theorem rotAction_apply (a : Rot) (χ : DAlg) : a • χ = rotCoe a • χ := rfl
theorem rotCoe_surj_unit (z : ComplexAlg) (hz : ‖(z:ℂ)‖=1) : ∃ a : Rot, rotCoe a=z := by
  have hn : z≠0 := by
    intro he
    rw [he,(algebraicClosure ℚ ℂ).coe_zero,norm_zero] at hz
    exact zero_ne_one hz
  exact ⟨⟨Units.mk0 z hn,hz⟩,rfl⟩
theorem rot_preimage_zero (a : Rot) : (fun χ : DAlg => a • χ) ⁻¹' {0}={0} := by
  ext d
  simp only [Set.mem_preimage,Set.mem_singleton_iff]
  rw [rotAction_apply,smul_eq_zero]
  have hn : rotCoe a≠0 := Units.ne_zero _
  simp [hn]
theorem rot_ordinary_split (μ : Measure DAlg) [IsProbabilityMeasure μ] [ErgodicSMul Rot DAlg μ] :
    (∀ᵐ χ ∂μ, χ ∈ ordinary (F:=ComplexAlg) (T:=Circle)) ∨
    μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0 := by
  letI : Countable ComplexAlg := complexAlg_countable
  let C := ordinary (F:=ComplexAlg) (T:=Circle)
  have he (a : Rot) : (fun χ : DAlg => a • χ) ⁻¹' (↑C:Set DAlg)=(↑C:Set DAlg) := by
    ext d
    change rotCoe a • d∈C ↔ d∈C
    refine ⟨fun h => ?_,fun h => C.smul_mem _ h⟩
    have H := C.smul_mem (rotCoe a)⁻¹ h
    have hn : rotCoe a≠0 := Units.ne_zero (a:ComplexAlgˣ)
    rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at H
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G:=Rot) (μ:=μ)
    (measurable_ordinary (F:=ComplexAlg) (T:=Circle)) (fun a => by rw [he a]; exact Filter.EventuallyEq.rfl)
  rcases eventuallyConst_set'.mp h with h | h
  · exact Or.inr (ae_eq_empty.mp h)
  · exact Or.inl (eventuallyEq_univ.mp h)
end D706
namespace D706
open Filter Finset
open scoped Topology InnerProductSpace BigOperators
theorem unitary_corr_difference_avg {G H : Type*} [AddCommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) (hU : ∀ a b x, U (a+b) x = U a (U b x))
    (h0 : ∀ x, U 0 x=x) (x : H) {I : Type*} [Fintype I] (s : I → G) :
    hAvg (fun i => hAvg (fun j => (inner ℂ x (U (s j-s i) x)).re)) =
      ‖hAvg (fun i => U (s i) x)‖^2 := by
  let c : ℝ := ((Fintype.card I:ℝ)⁻¹)
  have he (i j : I) : inner ℂ x (U (s j-s i) x) = inner ℂ (U (s i) x) (U (s j) x) := by
    rw [← (U (s i)).inner_map_map,← hU]
    have H : s i + (s j-s i)=s j := by abel
    rw [H]
  simp_rw [he]
  change ((Fintype.card I:ℝ)⁻¹) * (∑ i, ((Fintype.card I:ℝ)⁻¹)*(∑ j, (inner ℂ (U (s i) x) (U (s j) x)).re)) =
    ‖c • (∑ i, U (s i) x)‖^2
  rw [← Finset.mul_sum,norm_smul,Real.norm_of_nonneg (by dsimp [c]; positivity),mul_pow,
    norm_sq_eq_re_inner (𝕜:=ℂ),sum_inner]
  simp only [inner_sum,Complex.re_sum,RCLike.re_eq_complex_re,c]
  ring
theorem small_symmetric_correlation_shifts {G H : Type} [AddCommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) (hU : ∀ a b x, U (a+b) x = U a (U b x))
    (h0 : ∀ x, U 0 x=x) (x : H) (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (h : Tendsto (fun n => hAvg (fun i => U (u n i) x)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (s : Fin (M+1) → G),
      hAvg (fun i => hAvg (fun j => (inner ℂ x (U (s i-s j) x)).re)) < ε := by
  have H := (continuous_pow 2).tendsto (‖(0:H)‖) |>.comp h.norm
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at H
  obtain ⟨n,hn⟩ := ((tendsto_order.mp H).2 ε hε).exists
  refine ⟨m n,u n,?_⟩
  rw [hAvg_comm (fun i j => (inner ℂ x (U (u n i-u n j) x)).re)]
  exact (unitary_corr_difference_avg U hU h0 x (u n)).trans_lt hn
end D706
namespace D706
open MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate BigOperators
theorem hAvg_mul_real {I : Type*} [Fintype I] (c : ℝ) (f : I → ℝ) :
    hAvg (fun i => c*f i) = c*hAvg f := by
  simp only [hAvg,smul_eq_mul,← Finset.mul_sum]
  ring
theorem vanDerCorput_of_positive_auto {G H L : Type} [AddCommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (m : ℕ → ℕ) (u : ∀ n : ℕ, Fin (m n+1) → G) (v : G → H)
    (U : G → L ≃ₗᵢ[ℂ] L) (hU : ∀ a b x, U (a+b) x = U a (U b x)) (h0 : ∀ x, U 0 x=x)
    (x : L) (a : G →+ G) (ha : Surjective a)
    (hmean : Tendsto (fun n => hAvg (fun i => U (u n i) x)) atTop (𝓝 0))
    (hshift : ∀ g : G,
      Tendsto (fun n => hAvg (fun i => v (g+u n i)) - hAvg (fun i => v (u n i))) atTop (𝓝 0))
    (d : G → ℂ) (C : ℝ) (hC : 0 ≤ C) (hD : ∀ g, ‖d g‖≤C)
    (hP : ∀ g : G, inner ℂ x (U (a g) x) = (((inner ℂ x (U (a g) x)).re):ℂ) ∧
        0 ≤ (inner ℂ x (U (a g) x)).re)
    (hlim : ∀ g k : G,
      Tendsto (fun n => hAvg (fun i => inner ℂ (v (g+u n i)) (v (k+u n i)))) atTop
        (𝓝 (inner ℂ x (U (a (g-k)) x) * d (g-k)))) :
    Tendsto (fun n => hAvg (fun i => v (u n i))) atTop (𝓝 0) := by
  let f (z : G) := C * (inner ℂ x (U (a z) x)).re
  apply vanDerCorput_of_finite_shifts m u v f hshift
  · intro g k ε hε
    have H := Complex.continuous_re.continuousAt.tendsto.comp (hlim g k)
    have Hr : (fun n => (hAvg (fun i => inner ℂ (v (g+u n i)) (v (k+u n i)))).re) =
        fun n => hAvg (fun i => (inner ℂ (v (g+u n i)) (v (k+u n i))).re) := by
      funext n
      simp only [hAvg,Complex.smul_re,Complex.re_sum]
    rw [Function.comp_def,Hr] at H
    have hb : (inner ℂ x (U (a (g-k)) x)*d (g-k)).re ≤ f (g-k) := by
      nth_rw 1 [(hP (g-k)).1]
      rw [Complex.re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hD _)) (hP _).2).trans_eq (mul_comm _ _)
    exact (((tendsto_order.mp H).2 _ (lt_of_le_of_lt hb (lt_add_of_pos_right _ hε))).mono
      (fun _ hx => hx.le))
  · intro ε hε
    have hpos : 0 < C+1 := by linarith
    obtain ⟨M,s,hs⟩ := small_symmetric_correlation_shifts U hU h0 x m u hmean (div_pos hε hpos)
    choose t ht using (fun i => ha (s i))
    refine ⟨M,t,?_⟩
    have he (i j : Fin (M+1)) : f (t i-t j) =
        C * (inner ℂ x (U (s i-s j) x)).re := by
      simp [f,map_sub,ht]
    simp_rw [he,hAvg_mul_real]
    have hn : (0:ℝ) ≤ hAvg (fun i => hAvg (fun j => (inner ℂ x (U (s i-s j) x)).re)) := by
      simp only [hAvg,smul_eq_mul]
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_nonneg
      intro i hi
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_nonneg
      intro j hj
      simpa only [map_sub,ht] using (hP (t i-t j)).2
    exact (mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) hn).trans_lt
      ((mul_lt_mul_of_pos_left hs hpos).trans_eq (by field_simp))
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem finite_mean_product_limit {X G : Type} [MeasurableSpace X] [AddCommGroup G]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hTa : ∀ g h, (T (g+h) : X → X) = T h ∘ T g)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → X →₂[μ] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ A) (hgB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun n => hAvg (fun i => ∫ x, f x*g (T (u n i) x) ∂μ))
      atTop (𝓝 ((∫ x, f x ∂μ)*(∫ x, g x ∂μ))) := by
  let c := ∫ x, f x ∂μ
  let f' (x : X) := conj (f x-c)
  have hfm : Measurable f' := Complex.continuous_conj.measurable.comp (hf.sub measurable_const)
  have hf'B (x) : ‖f' x‖ ≤ A+‖c‖ := by
    change ‖conj (f x-c)‖ ≤ _
    rw [Complex.norm_conj]
    exact (norm_sub_le _ _).trans (add_le_add_left (hfB x) _)
  have hfl : MemLp f' 2 μ := MemLp.of_bound hfm.aestronglyMeasurable _ (Eventually.of_forall hf'B)
  have hgl : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hgB)
  let fL := hfl.toLp f'
  let gL := hgl.toLp g
  have hfi : Integrable f μ := (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ hfB)
  have hgi : Integrable g μ := (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hgB)
  have hfL0 : ∫ x, fL x ∂μ=0 := by
    rw [integral_congr_ae (MemLp.coeFn_toLp hfl)]
    change (∫ x, conj (f x-c) ∂μ)=0
    rw [integral_conj,integral_sub hfi (integrable_const c)]
    simp [c]
  have hF := invariantL2_corr_limit μ T hT hTa hErg m u hu fL gL hfL0
  have hB (a : G) : inner ℂ fL (koopman μ (T a) (hT a) gL) =
      (∫ x, f x*g (T a x) ∂μ)-c*(∫ x, g x ∂μ) := by
    rw [L2.inner_def]
    have H : (fun x => inner ℂ (fL x) ((koopman μ (T a) (hT a) gL) x)) =ᵐ[μ]
        fun x => f x*g (T a x) - c*g (T a x) := by
      filter_upwards [MemLp.coeFn_toLp hfl,koopman_ae μ (T a) (hT a) gL,
        (hT a).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hgl)] with x hx hx' hx''
      change fL x = _ at hx
      change gL (T a x) = _ at hx''
      rw [RCLike.inner_apply,hx',Function.comp_apply,hx,hx'']
      simp only [f',map_sub,starRingEnd_self_apply]
      ring
    have hfg : Integrable (fun x => f x*g (T a x)) μ := by
      refine (integrable_const (A*B)).mono' (hf.mul (hg.comp (T a).measurable)).aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul (hfB x) (hgB _) (norm_nonneg _) ((norm_nonneg (f x)).trans (hfB x))
    have hgT : Integrable (fun x => g (T a x)) μ := by
      refine (integrable_const B).mono' (hg.comp (T a).measurable).aestronglyMeasurable ?_
      exact ae_of_all _ (fun x => hgB _)
    rw [integral_congr_ae H,integral_sub hfg (hgT.const_mul _),integral_const_mul,
      (hT a).integral_comp (T a).measurableEmbedding g]
  let d := c*(∫ x, g x ∂μ)
  simp_rw [hB,← hAvg_sub,hAvg_const] at hF
  have H := hF.add (tendsto_const_nhds (x:=d) (f:=atTop))
  simpa [d,c] using H
end D706
namespace D706
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem ergodic_centered_avg_zero {X G : Type} [MeasurableSpace X] [AddCommGroup G]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hTa : ∀ g h, (T (g+h) : X → X) = T h ∘ T g)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → X →₂[μ] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (f : X →₂[μ] ℂ) (hf : (∫ x, f x ∂μ)=0) :
    Tendsto (fun n => hAvg (fun i => koopman μ (T (u n i)) (hT (u n i)) f)) atTop (𝓝 0) := by
  let U z := koopman μ (T z) (hT z)
  have hU (a b : G) (f : X →₂[μ] ℂ) : U (a+b) f = U a (U b f) :=
    koopman_comp μ (T a) (T b) (T (a+b)) (hT a) (hT b) (hT (a+b)) (hTa a b) f
  have hlim := unitary_average_tendsto m u hu U hU f
  let P := commonProjection U f
  letI : CompleteSpace (commonFixed U) := (commonFixed_closed U).completeSpace_coe
  have hP : P ∈ commonFixed U := Submodule.starProjection_apply_mem _ _
  obtain ⟨c,hc⟩ := fixed_koopman_const μ T hT hErg (f:=P) hP
  have hz : inner ℂ f P = 0 := by
    rw [L2.inner_def]
    have H : (fun x => inner ℂ (f x) (P x)) =ᵐ[μ] fun x => conj (f x) * c := by
      filter_upwards [hc] with x hx
      simp [hx,RCLike.inner_apply,mul_comm]
    rw [integral_congr_ae H,integral_mul_const,integral_conj,hf]
    simp
  have h0 : inner ℂ P P = 0 := by
    have H := Submodule.starProjection_inner_eq_zero (K:=commonFixed U) f P hP
    change inner ℂ (f-P) P=0 at H
    simpa [inner_sub_left,hz] using H
  have hP0 := inner_self_eq_zero.mp h0
  change Tendsto _ _ (𝓝 P) at hlim
  rw [hP0] at hlim
  exact hlim
theorem finite_moving_product_limit {X G : Type} [MeasurableSpace X] [AddCommGroup G]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hTa : ∀ g h, (T (g+h) : X → X) = T h ∘ T g)
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ g, ∀ᵐ x ∂μ, f (T g x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → X →₂[μ] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (a b : G →+ G) (ha : Surjective a) (hab : Surjective (b-a))
    {F K C : X → ℂ} (hF : Measurable F) (hK : Measurable K) (hC : Measurable C)
    {A B D : ℝ} (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (hFb : ∀ x, ‖F x‖≤A) (hKb : ∀ x, ‖K x‖≤B) (hCb : ∀ x, ‖C x‖≤D)
    (hmean : ∫ x, F x ∂μ=0)
    (hauto : ∀ g, ∃ t : ℝ, 0≤t ∧ (∫ x, conj (F (T g x))*F x ∂μ)=(t:ℂ)) :
    Tendsto (fun n => hAvg (fun i => ∫ x, C x*F (T (a (u n i)) x)*K (T (b (u n i)) x) ∂μ))
      atTop (𝓝 0) := by
  let U z := koopman μ (T z) (hT z)
  have hU (i j : G) (f : X →₂[μ] ℂ) : U (i+j) f = U i (U j f) :=
    koopman_comp μ (T i) (T j) (T (i+j)) (hT i) (hT j) (hT (i+j)) (hTa i j) f
  have hU0 (f : X →₂[μ] ℂ) : U 0 f=f := by
    apply (U 0).injective
    rw [← hU,zero_add]
  let V (g : G) (x : X) := F (T (a g) x)*K (T (b g) x)
  have hVm (g) : Measurable (V g) := (hF.comp (T _).measurable).mul (hK.comp (T _).measurable)
  have hVb (g x) : ‖V g x‖≤A*B := by
    dsimp only [V]
    rw [norm_mul]
    exact mul_le_mul (hFb _) (hKb _) (norm_nonneg _) hA
  have hmV (g) : MemLp (V g) 2 μ := MemLp.of_bound (hVm g).aestronglyMeasurable _ (ae_of_all _ (hVb g))
  have hmF : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable _ (ae_of_all _ hFb)
  let v (g) := (hmV g).toLp (V g)
  let f := hmF.toLp F
  have hfb0 : (∫ x, f x ∂μ)=0 := (integral_congr_ae (MemLp.coeFn_toLp hmF)).trans hmean
  have hMb (g) : ‖v g‖≤A*B := by
    have he : ∀ᵐ x ∂μ, ‖v g x‖≤A*B := by
      filter_upwards [MemLp.coeFn_toLp (hmV g)] with x hx
      change v g x=V g x at hx
      simpa only [hx] using hVb g x
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg hA hB) he
  have hSyn (g : G) : inner ℂ f (U g f) = ∫ x, conj (F (T (-g) x))*F x ∂μ := by
    rw [L2.inner_def]
    have he : (fun x => inner ℂ (f x) (U g f x)) =ᵐ[μ] fun x => (conj (F (T (-g) (T g x))))*F (T g x) := by
      have h0T : (T (0:G) : X→X)=id := by
        funext x
        apply (T 0).injective
        exact (congrFun (hTa 0 0) x).symm.trans (by simp)
      have hInv (x : X) : T (-g) (T g x)=x := by
        change (T (-g) ∘ T g) x=x
        rw [← hTa,add_neg_cancel,h0T]
        rfl
      filter_upwards [MemLp.coeFn_toLp hmF,koopman_ae μ (T g) (hT g) f,
        (hT g).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hmF)] with x hx hx' hx''
      change f x = _ at hx
      change f (T g x) = _ at hx''
      simp [RCLike.inner_apply,U] at hx' ⊢
      rw [hInv,hx',hx,hx'']
      exact mul_comm _ _
    rw [integral_congr_ae he]
    exact (hT g).integral_comp (T g).measurableEmbedding (fun x => conj (F (T (-g) x))*F x)
  have ha' : Surjective (-a : G →+ G) := fun z => by
    obtain ⟨y,hy⟩ := ha (-z)
    exact ⟨y,by simp [hy]⟩
  have hV := vanDerCorput_of_positive_auto m u v U hU hU0 f (-a) ha'
      (ergodic_centered_avg_zero μ T hT hTa hErg m u hu f hfb0) (hu v _ hMb)
      (fun z => ∫ x, conj (K (T (b z) x))*K x ∂μ) (B*B) (mul_nonneg hB hB) ?_ ?_ ?_
  · have hmC : MemLp (fun x => conj (C x)) 2 μ :=
      MemLp.of_bound (Complex.continuous_conj.measurable.comp hC).aestronglyMeasurable D (ae_of_all _ (by simpa using hCb))
    let c := hmC.toLp (fun x => conj (C x))
    have hlim := ((continuous_const.inner continuous_id : Continuous (fun x => inner ℂ c x)).tendsto _).comp hV
    have hcv (g : G) : inner ℂ c (v g) = ∫ x, C x*F (T (a g) x)*K (T (b g) x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hmC,MemLp.coeFn_toLp (hmV g)] with x hx hx'
      change c x = _ at hx
      change v g x = _ at hx'
      simp only [hx,hx',RCLike.inner_apply,starRingEnd_self_apply,V]
      ring
    simp only [Function.comp_def,inner_zero_right] at hlim
    convert hlim using 1
    funext n
    simp [hAvg,← Complex.coe_smul,inner_smul_right,inner_sum,hcv]
  · intro z
    have hD (x : X) : ‖conj (K (T (b z) x))*K x‖ ≤ B*B := by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (hKb _) (hKb _) (norm_nonneg _) hB
    exact (norm_integral_le_integral_norm _).trans
      (by simpa using integral_mono_of_nonneg (ae_of_all μ (fun x => norm_nonneg _)) (integrable_const (B*B)) (ae_of_all μ hD))
  · intro z
    rw [hSyn]
    obtain ⟨d,hd,hde⟩ := hauto (a z)
    simpa [hde] using hd
  · intro i j
    let P (x : X) := conj (F (T (a (i-j)) x))*F x
    let Q (x : X) := conj (K (T (b (i-j)) x))*K x
    let w (n : ℕ) (k : Fin (m n+1)) := (b-a) (j+u n k)
    have hP : Measurable P := (Complex.continuous_conj.measurable.comp (hF.comp (T _).measurable)).mul hF
    have hQ : Measurable Q := (Complex.continuous_conj.measurable.comp (hK.comp (T _).measurable)).mul hK
    have hPb (x) : ‖P x‖≤A*A := by
      simp only [P,norm_mul,Complex.norm_conj]
      exact mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hA
    have hQb (x) : ‖Q x‖≤B*B := by
      simp only [Q,norm_mul,Complex.norm_conj]
      exact mul_le_mul (hKb _) (hKb _) (norm_nonneg _) hB
    have hw : ∀ (f : G → X →₂[μ] ℂ) (R : ℝ), (∀ x, ‖f x‖ ≤ R) → ∀ g,
        Tendsto (fun n => hAvg (fun k => f (g+w n k))-hAvg (fun k => f (w n k))) atTop (𝓝 0) := by
      intro f R hf g
      obtain ⟨z,rfl⟩ := hab g
      have H := hu (fun x => f ((b-a) (j+x))) R (fun x => hf _) z
      simpa only [w,← map_add,add_left_comm] using H
    have h := finite_mean_product_limit μ T hT hTa hErg m w hw hP hQ hPb hQb
    have hVhere (x : G) :
        inner ℂ (v (i+x)) (v (j+x)) = ∫ y, P y * Q (T ((b-a) (j+x)) y) ∂μ := by
      rw [← (hT (a (j+x))).integral_comp (T (a (j+x))).measurableEmbedding
        (fun y => P y * Q (T ((b-a) (j+x)) y)),L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hmV (i+x)),MemLp.coeFn_toLp (hmV (j+x))] with y hy hy'
      change v (i+x) y = _ at hy
      change v (j+x) y = _ at hy'
      have hTa' (s t) : T s (T t y)=T (t+s) y := (congrFun (hTa t s) y).symm
      simp only [RCLike.inner_apply,hy,hy',V,P,Q,hTa',map_mul]
      have h1 : a (j+x)+a (i-j)=a (i+x) := by rw [← map_add]; congr 1; abel
      have h2 : a (j+x)+(b-a) (j+x)=b (j+x) := by simp
      have h3 : b (j+x)+b (i-j)=b (i+x) := by rw [← map_add]; congr 1; abel
      rw [h1,h2,h3]
      ring
    simp_rw [hVhere,hSyn]
    simpa [P,Q,w] using h
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
def pairLift {X : Type*} (f : X → ℂ) (p : X×X) : ℂ := f p.1 * conj (f p.2)
theorem pairLift_measurable {X : Type*} [MeasurableSpace X] {f : X→ℂ} (hf : Measurable f) :
    Measurable (pairLift f) :=
  (hf.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd))
theorem pairLift_norm_bound {X : Type*} {f : X→ℂ} {A : ℝ} (hA : 0≤A)
    (hfB : ∀ x, ‖f x‖≤A) (p : X×X) : ‖pairLift f p‖≤A*A := by
  simp only [pairLift,norm_mul,Complex.norm_conj]
  exact mul_le_mul (hfB p.1) (hfB p.2) (norm_nonneg _) hA
theorem relative_three_centered_limit {X G : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [AddCommGroup G] (μ : Measure X) [IsProbabilityMeasure μ] (B : FactorTag X)
    (T : G → X ≃ᵐ X)
    (hT : ∀ a, MeasurePreserving (T a) μ μ)
    (hTa : ∀ a b, (T (a+b) : X → X) = T b ∘ T a)
    (hκ : ∀ a, ∀ᵐ x ∂μ, factorKernel μ B (T a x) = (factorKernel μ B x).map (T a))
    (hErgR : ∀ f : X×X → ℂ, Measurable f →
      (∀ a, ∀ᵐ x ∂(μ ⊗ₘ factorKernel μ B), f (Prod.map (T a) (T a) x)=f x) →
      ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ B] Function.const (X×X) c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → (X×X) →₂[μ ⊗ₘ factorKernel μ B] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (a b : G →+ G) (ha : Surjective a) (hab : Surjective (b-a))
    {f g h : X → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {A D K : ℝ} (hA : 0≤A) (hD : 0≤D) (hK : 0≤K)
    (hfB : ∀ x, ‖f x‖≤A) (hgB : ∀ x, ‖g x‖≤D) (hhB : ∀ x, ‖h x‖≤K)
    (hc : ∀ᵐ x ∂μ, (∫ y, g y ∂factorKernel μ B x)=0) :
    Tendsto (fun n => hAvg (fun i => ∫ x,
      Complex.normSq (∫ y, f y*g (T (a (u n i)) y)*h (T (b (u n i)) y)
        ∂factorKernel μ B x) ∂μ)) atTop (𝓝 0) := by
  let κ := factorKernel μ B
  let ν := μ ⊗ₘ κ
  let S (a : G) : (X×X) ≃ᵐ (X×X) := (T a).prodCongr (T a)
  have hS (a) : MeasurePreserving (S a) ν ν := stationary_pair_preserving μ κ (T a) (hT a) (hκ a)
  have hSa (a b) : (S (a+b) : X×X → X×X) = S b ∘ S a := by
    funext p
    have H (x) := congrFun (hTa a b) x
    exact Prod.ext (H p.1) (H p.2)
  have hG0 : ∫ p, pairLift g p ∂ν = 0 := by
    have h := factorSquare_integral_normSq μ B hg hD hgB
    change (∫ p, pairLift g p ∂ν) = _ at h
    rw [h,integral_congr_ae (g:=fun _ => 0) (hc.mono (by intro x hx; simp [hx])),integral_zero]
  have hAuto (i : G) : ∃ t : ℝ, 0≤t ∧
      (∫ p, conj (pairLift g (S i p))*pairLift g p ∂ν)=(t:ℂ) := by
    let j (x : X) := conj (g (T i x))*g x
    have hJ : Measurable j := (Complex.continuous_conj.measurable.comp (hg.comp (T i).measurable)).mul hg
    have hJb (x) : ‖j x‖≤D*D := by
      simp only [j,norm_mul,Complex.norm_conj]
      exact mul_le_mul (hgB _) (hgB _) (norm_nonneg _) hD
    refine ⟨∫ x, Complex.normSq (∫ y, j y ∂κ x) ∂μ,integral_nonneg (fun _ => Complex.normSq_nonneg _),?_⟩
    rw [← integral_complex_ofReal,← factorSquare_integral_normSq μ B hJ (mul_nonneg hD hD) hJb]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simp only [j,pairLift,S,map_mul,starRingEnd_self_apply]
      change (conj (g (T i x.1)) * g (T i x.2)) * (g x.1 * conj (g x.2)) =
        (conj (g (T i x.1)) * g x.1) * (g (T i x.2) * conj (g x.2))
      ring)
  have H := finite_moving_product_limit ν S hS hSa hErgR m u hu a b ha hab
    (pairLift_measurable hg) (pairLift_measurable hh) (pairLift_measurable hf)
    (mul_nonneg hD hD) (mul_nonneg hK hK) (mul_nonneg hA hA)
    (pairLift_norm_bound hD hgB) (pairLift_norm_bound hK hhB)
    (pairLift_norm_bound hA hfB) hG0 hAuto
  have he (j : G) : (∫ p, pairLift f p * pairLift g (S (a j) p)*pairLift h (S (b j) p) ∂ν) =
      (↑(∫ x, Complex.normSq (∫ y, f y*g (T (a j) y)*h (T (b j) y) ∂κ x) ∂μ):ℂ) := by
    let v (x : X) := f x*g (T (a j) x)*h (T (b j) x)
    have hV : Measurable v := (hf.mul (hg.comp (T _).measurable)).mul (hh.comp (T _).measurable)
    have hVb (x) : ‖v x‖≤(A*D)*K := by
      simp only [v,norm_mul]
      exact mul_le_mul (mul_le_mul (hfB _) (hgB _) (norm_nonneg _) hA) (hhB _) (norm_nonneg _) (mul_nonneg hA hD)
    rw [← integral_complex_ofReal,← factorSquare_integral_normSq μ B hV (mul_nonneg (mul_nonneg hA hD) hK) hVb]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => by
      change f p.1*conj (f p.2) * (g (T (a j) p.1)*conj (g (T (a j) p.2))) *
        (h (T (b j) p.1)*conj (h (T (b j) p.2))) =
        v p.1 * conj (v p.2)
      simp only [v,map_mul]
      ring)
  simp_rw [he] at H
  have H' := (Complex.continuous_re.tendsto 0).comp H
  convert H' using 1
  funext n
  change hAvg _ = (hAvg (fun i : Fin (m n+1) => (↑(∫ x, Complex.normSq (∫ y,
    f y*g (T (a (u n i)) y)*h (T (b (u n i)) y) ∂κ x) ∂μ):ℂ))).re
  simp only [hAvg,← Complex.coe_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,Complex.ofReal_re,smul_eq_mul,κ]
  all_goals simp
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem factorMean_replace_middle {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X)
    {f g h : X→ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {g₀ : X→ℂ} (hg₀ : @Measurable X ℂ A.σ _ g₀)
    {F G H D : ℝ} (hfB : ∀ x, ‖f x‖≤F) (hgB : ∀ x, ‖g x‖≤G)
    (hhB : ∀ x, ‖h x‖≤H) (hg₀B : ∀ x, ‖g₀ x‖≤D) :
    (fun x => factorMean μ A (f*g*h) x-g₀ x*factorMean μ A (f*h) x) =ᵐ[μ]
      factorMean μ A (f*(g-g₀)*h) := by
  let i (x : X) := f x*g x*h x
  let j (x : X) := g₀ x*(f x*h x)
  have he (x : X) : f x*(g x-g₀ x)*h x = i x-j x := by dsimp [i,j];ring
  have hMul := factorMean_mul μ A (g:=f*h) hg₀
  filter_upwards [hMul] with x hx
  have hInt (g : X→ℂ) (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖≤B) :
      Integrable g (factorKernel μ A x) := bounded_measurable_integrable _ hg hB
  have hi : Integrable i (factorKernel μ A x) := hInt i ((hf.mul hg).mul hh)
     (B:=F*G*H) (fun y => by
       dsimp only [i]
       rw [norm_mul,norm_mul]
       exact mul_le_mul (mul_le_mul (hfB y) (hgB y) (norm_nonneg _) ((norm_nonneg _).trans (hfB y)))
         (hhB y) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hfB y)) ((norm_nonneg _).trans (hgB y))))
  have hj : Integrable j (factorKernel μ A x) := hInt j ((hg₀.mono A.le le_rfl).mul (hf.mul hh))
     (B:=D*(F*H)) (fun y => by
       dsimp only [j]
       rw [norm_mul,norm_mul]
       exact mul_le_mul (hg₀B y) (mul_le_mul (hfB y) (hhB y) (norm_nonneg _) ((norm_nonneg _).trans (hfB y)))
         (by positivity) ((norm_nonneg _).trans (hg₀B y)))
  change (factorMean μ A i x)-g₀ x*factorMean μ A (f*h) x = factorMean μ A (fun x => f x*(g x-g₀ x)*h x) x
  change factorMean μ A j x=g₀ x*factorMean μ A (f*h) x at hx
  rw [← hx]
  simp only [factorMean,he]
  exact (integral_sub hi hj).symm
theorem relative_three_replace_middle_energy {X G : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [AddCommGroup G] (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X)
    (T : G → X ≃ᵐ X)
    (hT : ∀ a, MeasurePreserving (T a) μ μ)
    (hTa : ∀ a b, (T (a+b) : X → X) = T b ∘ T a)
    (hTm : ∀ a, @Measurable X X A.σ A.σ (T a))
    (hκ : ∀ a, ∀ᵐ x ∂μ, factorKernel μ A (T a x) = (factorKernel μ A x).map (T a))
    (hErgR : ∀ f : X×X → ℂ, Measurable f →
      (∀ a, ∀ᵐ x ∂(μ ⊗ₘ factorKernel μ A), f (Prod.map (T a) (T a) x)=f x) →
      ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ A] Function.const (X×X) c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → (X×X) →₂[μ ⊗ₘ factorKernel μ A] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (a b : G →+ G) (ha : Surjective a) (hab : Surjective (b-a))
    {f g h : X → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfB : ∀ x, ‖f x‖≤1) (hgB : ∀ x, ‖g x‖≤1) (hhB : ∀ x, ‖h x‖≤1) :
    Tendsto (fun n => hAvg (fun i => ∫ x,
        ‖factorMean μ A (fun y => f y*g (T (a (u n i)) y)*h (T (b (u n i)) y)) x -
         (factorMean μ A g) (T (a (u n i)) x) *
         factorMean μ A (fun y => f y*h (T (b (u n i)) y)) x‖^2 ∂μ)) atTop (𝓝 0) := by
  let g₀ := factorMean μ A g
  have hg₀ : @Measurable X ℂ A.σ _ g₀ := factorMean_measurable μ A hg
  have hB := factorMean_norm_le μ A hgB
  let gC := fun x => g x - g₀ x
  have hG : Measurable gC := hg.sub (hg₀.mono A.le le_rfl)
  have hGB (x) : ‖gC x‖≤2 := (norm_sub_le _ _).trans (by linarith [hgB x,hB x])
  have hC := factorMean_centered μ A hg hgB
  have HH := relative_three_centered_limit μ A T hT hTa hκ hErgR m u hu a b ha hab hf hG hh
    (by norm_num) (by norm_num) (by norm_num) hfB hGB hhB hC
  have he (j : G) := factorMean_replace_middle μ A hf (hg.comp (T (a j)).measurable)
    (hh.comp (T (b j)).measurable) (hg₀.comp (hTm (a j))) hfB
    (fun x => hgB (T (a j) x)) (fun x => hhB (T (b j) x)) (fun x => hB (T (a j) x))
  convert HH using 1
  funext n
  congr 1
  funext i
  exact integral_congr_ae ((he (u n i)).mono (fun x hx => by
    change ‖_‖^2=Complex.normSq _
    rw [Complex.normSq_eq_norm_sq]
    exact congrArg (fun z : ℂ => ‖z‖^2) hx))
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
theorem hAvg_real_mono {I : Type*} [Fintype I] {f g : I→ℝ} (h : ∀ i, f i≤g i) : hAvg f≤hAvg g := by
  simp only [hAvg,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)
theorem hAvg_real_affine {I : Type*} [Fintype I] [Nonempty I] (a b : ℝ) (f : I→ℝ) :
    hAvg (fun i => a*f i + b)=a*hAvg f+b := by
  have hn : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hAvg,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Finset.mul_sum,nsmul_eq_mul]
  field_simp
theorem finite_normsq_transfer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (f g : ∀ n : ℕ, Fin (m n+1) → X → ℂ)
    (hf : ∀ n i, Measurable (f n i)) (hg : ∀ n i, Measurable (g n i))
    (hfB : ∀ n i, ∀ᵐ x ∂μ, ‖f n i x‖≤1) (hgB : ∀ n i, ∀ᵐ x ∂μ, ‖g n i x‖≤1)
    (he : Tendsto (fun n => hAvg (fun i => ∫ x, ‖f n i x-g n i x‖^2 ∂μ)) atTop (𝓝 0)) :
    Tendsto (fun n =>
        hAvg (fun i => ∫ x, Complex.normSq (f n i x) ∂μ)
          - hAvg (fun i => ∫ x, Complex.normSq (g n i x) ∂μ)) atTop (𝓝 0) := by
  have hi (n) (i : Fin (m n+1)) :
      Integrable (fun x => Complex.normSq (f n i x)) μ ∧ Integrable (fun x => Complex.normSq (g n i x)) μ := by
    constructor
    · refine (integrable_const (1:ℝ)).mono' (Complex.continuous_normSq.measurable.comp (hf n i)).aestronglyMeasurable ?_
      filter_upwards [hfB n i] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (f n i x)]
    · refine (integrable_const (1:ℝ)).mono' (Complex.continuous_normSq.measurable.comp (hg n i)).aestronglyMeasurable ?_
      filter_upwards [hgB n i] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (g n i x)]
  have heI (n) (i : Fin (m n+1)) : Integrable (fun x => ‖f n i x-g n i x‖^2) μ := by
    refine (integrable_const (4:ℝ)).mono' (((hf n i).sub (hg n i)).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hfB n i,hgB n i] with x h₁ h₂
    have H := norm_sub_le (f n i x) (g n i x)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (f n i x-g n i x)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε/2
  have hd : 0<d := by dsimp [d]; positivity
  have HE := (tendsto_order.mp he).2 (d*d) (by positivity)
  filter_upwards [HE] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,hAvg_sub]
  have hest (i : Fin (m n+1)) :
      |(∫ x, Complex.normSq (f n i x) ∂μ)-(∫ x, Complex.normSq (g n i x) ∂μ)|
       ≤ (1/d)*(∫ x, ‖f n i x-g n i x‖^2 ∂μ)+d := by
    rw [← integral_sub (hi n i).1 (hi n i).2]
    have H : ∀ᵐ x ∂μ, ‖Complex.normSq (f n i x)-Complex.normSq (g n i x)‖ ≤
        (1/d)*‖f n i x-g n i x‖^2+d := by
      filter_upwards [hfB n i,hgB n i] with x h₁ h₂
      rw [Real.norm_eq_abs,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,show ‖f n i x‖^2 - ‖g n i x‖^2 = (‖f n i x‖-‖g n i x‖)*(‖f n i x‖+‖g n i x‖) by ring]
      have hN : |‖f n i x‖-‖g n i x‖|≤‖f n i x-g n i x‖ := abs_norm_sub_norm_le _ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤‖f n i x‖+‖g n i x‖)]
      have HB := mul_le_mul hN (show ‖f n i x‖+‖g n i x‖≤2 from by linarith)
        (by positivity) (norm_nonneg _)
      refine HB.trans ?_
      have Hd : 2*‖f n i x-g n i x‖*d ≤ ‖f n i x-g n i x‖^2+d*d := by
        nlinarith [sq_nonneg (‖f n i x-g n i x‖-d)]
      have H' := (le_div_iff₀ hd).mpr Hd
      convert H' using 1 <;> field_simp [hd.ne'] <;> ring
    have H' := integral_mono_of_nonneg (μ:=μ) (ae_of_all _ (fun x => norm_nonneg _))
      (((heI n i).const_mul (1/d)).add (integrable_const d)) H
    change (∫ x, ‖Complex.normSq (f n i x)-Complex.normSq (g n i x)‖ ∂μ) ≤
      (∫ x, (1/d)*‖f n i x-g n i x‖^2+d ∂μ) at H'
    rw [integral_add ((heI n i).const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at H'
    exact (norm_integral_le_integral_norm _).trans H'
  have hh (i : Fin (m n+1)) := hest i
  have hbound : |hAvg (fun i => (∫ x, Complex.normSq (f n i x) ∂μ)-
      (∫ x, Complex.normSq (g n i x) ∂μ))| ≤
      hAvg (fun i => (1/d)*(∫ x, ‖f n i x-g n i x‖^2 ∂μ)+d) := by
    have hN : 0≤((Fintype.card (Fin (m n+1)):ℝ)⁻¹) := by positivity
    simp only [hAvg,smul_eq_mul,abs_mul,abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hh i)))
      (by positivity)
  rw [hAvg_real_affine] at hbound
  refine hbound.trans_lt ?_
  have h : (1/d)*hAvg (fun i => ∫ x, ‖f n i x-g n i x‖^2 ∂μ)<d := by
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_lt_iff₀ hd).mpr hn
  dsimp [d] at h ⊢
  linarith
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem factor_two_energy_limit {X G : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [AddCommGroup G] (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X)
    (T : G → X ≃ᵐ X)
    (hT : ∀ a, MeasurePreserving (T a) μ μ)
    (hTa : ∀ a b, (T (a+b) : X → X) = T b ∘ T a)
    (hTm : ∀ a, @Measurable X X A.σ A.σ (T a))
    (hκ : ∀ a, ∀ᵐ x ∂μ, factorKernel μ A (T a x) = (factorKernel μ A x).map (T a))
    (hErg : ∀ f : X → ℂ, Measurable f → (∀ a, ∀ᵐ x ∂μ, f (T a x)=f x) →
      ∃ c, f =ᵐ[μ] Function.const X c)
    (hErgR : ∀ f : X×X → ℂ, Measurable f →
      (∀ a, ∀ᵐ x ∂(μ ⊗ₘ factorKernel μ A), f (Prod.map (T a) (T a) x)=f x) →
      ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ A] Function.const (X×X) c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → (X×X) →₂[μ ⊗ₘ factorKernel μ A] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (hu' : ∀ (f : G → X →₂[μ] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (a : G →+ G) (ha : Surjective a)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x, ‖f x‖≤1) (hgB : ∀ x, ‖g x‖≤1) :
    Tendsto (fun n => hAvg (fun i => ∫ x,
        Complex.normSq (factorMean μ A (fun y => f y*g (T (a (u n i)) y)) x) ∂μ)) atTop
      (𝓝 ((∫ x, Complex.normSq (factorMean μ A f x) ∂μ)*(∫ x, Complex.normSq (factorMean μ A g x) ∂μ))) := by
  let L (n : ℕ) (i : Fin (m n+1)) (x : X) :=
    factorMean μ A (fun y => f y*g (T (a (u n i)) y)) x
  let P (n : ℕ) (i : Fin (m n+1)) (x : X) :=
    factorMean μ A g (T (a (u n i)) x)*factorMean μ A f x
  have hL (n) (i : Fin (m n+1)) : Measurable (L n i) :=
    (factorMean_measurable μ A (hf.mul (hg.comp (T _).measurable))).mono A.le le_rfl
  have hfP := (factorMean_measurable μ A hf).mono A.le le_rfl
  have hgP := (factorMean_measurable μ A hg).mono A.le le_rfl
  have hP (n) (i : Fin (m n+1)) : Measurable (P n i) := (hgP.comp (T _).measurable).mul hfP
  have hL' (n) (i : Fin (m n+1)) (x : X) : ‖L n i x‖≤1 := by
    refine factorMean_norm_le μ A (C:=1) (fun y => ?_) x
    rw [norm_mul]
    exact (mul_le_mul (hfB _) (hgB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hP' (n) (i : Fin (m n+1)) (x : X) : ‖P n i x‖≤1 := by
    dsimp only [P]
    rw [norm_mul]
    exact (mul_le_mul (factorMean_norm_le μ A hgB _) (factorMean_norm_le μ A hfB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ha' : Surjective ((0:G →+ G)-a) := by
    intro z
    obtain ⟨j,hj⟩ := ha (-z)
    exact ⟨j,by simp [hj]⟩
  have H := relative_three_replace_middle_energy μ A T hT hTa hTm hκ hErgR m u hu a 0 ha ha'
    hf hg (measurable_const (a:=(1:ℂ))) hfB hgB (fun _ => by simp)
  have hE : Tendsto (fun n => hAvg (fun i => ∫ x, ‖L n i x-P n i x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa [L,P] using H
  have HL := finite_normsq_transfer μ m L P hL hP
    (fun n i => ae_of_all _ (hL' n i)) (fun n i => ae_of_all _ (hP' n i)) hE
  let W (n : ℕ) (i : Fin (m n+1)) := a (u n i)
  have hWa (v : G → X →₂[μ] ℂ) (C : ℝ) (hv : ∀ x, ‖v x‖≤C) (z : G) :
      Tendsto (fun n => hAvg (fun i => v (z+W n i))-hAvg (fun i => v (W n i))) atTop (𝓝 0) := by
    obtain ⟨q,rfl⟩ := ha z
    simpa only [W,map_add] using hu' (fun y => v (a y)) C (fun y => hv _) q
  let F (x : X) : ℂ := Complex.normSq (factorMean μ A f x)
  let G' (x : X) : ℂ := Complex.normSq (factorMean μ A g x)
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp (Complex.continuous_normSq.measurable.comp hfP)
  have hG : Measurable G' := Complex.continuous_ofReal.measurable.comp (Complex.continuous_normSq.measurable.comp hgP)
  have hFB (x : X) : ‖F x‖≤1 := by
    change ‖(Complex.normSq (factorMean μ A f x):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (factorMean_norm_le μ A hfB _) _).trans_eq (one_pow _)
  have hGB (x : X) : ‖G' x‖≤1 := by
    change ‖(Complex.normSq (factorMean μ A g x):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (factorMean_norm_le μ A hgB _) _).trans_eq (one_pow _)
  have HS := finite_mean_product_limit μ T hT hTa hErg m W hWa hF hG hFB hGB
  have HE (n : ℕ) (i : Fin (m n+1)) :
      (∫ x, F x*G' (T (W n i) x) ∂μ)=(↑(∫ x, Complex.normSq (P n i x) ∂μ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simp only [F,G',W,P,Complex.normSq_mul,Complex.ofReal_mul,mul_comm])
  simp_rw [HE] at HS
  have HS' := Complex.continuous_re.continuousAt.tendsto.comp HS
  have HP : Tendsto (fun n => hAvg (fun i => ∫ x, Complex.normSq (P n i x) ∂μ)) atTop
      (𝓝 ((∫ x, Complex.normSq (factorMean μ A f x) ∂μ)*(∫ x, Complex.normSq (factorMean μ A g x) ∂μ))) := by
    convert HS' using 1
    · funext n
      change hAvg _ = (hAvg (fun i : Fin (m n+1) => (↑(∫ x, Complex.normSq (P n i x) ∂μ):ℂ))).re
      simp only [hAvg,← Complex.coe_smul,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re,smul_eq_mul]
      all_goals simp
    · congr 1
      simp only [F,G',integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  have H := HL.add HP
  simpa [L] using H
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem factor_three_energy_upper {X G : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    [AddCommGroup G] (μ : Measure X) [IsProbabilityMeasure μ] (A : FactorTag X)
    (T : G → X ≃ᵐ X)
    (hT : ∀ a, MeasurePreserving (T a) μ μ)
    (hTa : ∀ a b, (T (a+b) : X → X) = T b ∘ T a)
    (hTm : ∀ a, @Measurable X X A.σ A.σ (T a))
    (hκ : ∀ a, ∀ᵐ x ∂μ, factorKernel μ A (T a x) = (factorKernel μ A x).map (T a))
    (hErgR : ∀ f : X×X → ℂ, Measurable f →
      (∀ a, ∀ᵐ x ∂(μ ⊗ₘ factorKernel μ A), f (Prod.map (T a) (T a) x)=f x) →
      ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ A] Function.const (X×X) c)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G)
    (hu : ∀ (f : G → (X×X) →₂[μ ⊗ₘ factorKernel μ A] ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → ∀ g,
      Tendsto (fun n => hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (a b : G→+G) (ha : Surjective a) (hab : Surjective (b-a))
    {f g h : X → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfB : ∀ x, ‖f x‖≤1) (hgB : ∀ x, ‖g x‖≤1) (hhB : ∀ x, ‖h x‖≤1) :
    ∀ η>0, ∀ᶠ n in atTop, hAvg (fun i => ∫ x,
        Complex.normSq (factorMean μ A (fun y => f y*g (T (a (u n i)) y)*h (T (b (u n i)) y)) x) ∂μ)
      ≤ (∫ x, Complex.normSq (factorMean μ A g x) ∂μ) + η := by
  let L (n : ℕ) (i : Fin (m n+1)) (x : X) :=
    factorMean μ A (fun y => f y*g (T (a (u n i)) y)*h (T (b (u n i)) y)) x
  let P (n : ℕ) (i : Fin (m n+1)) (x : X) :=
    factorMean μ A g (T (a (u n i)) x)*factorMean μ A (fun y => f y*h (T (b (u n i)) y)) x
  have hL (n) (i : Fin (m n+1)) : Measurable (L n i) :=
    (factorMean_measurable μ A ((hf.mul (hg.comp (T _).measurable)).mul
      (hh.comp (T _).measurable))).mono A.le le_rfl
  have hgP := (factorMean_measurable μ A hg).mono A.le le_rfl
  have hP (n) (i : Fin (m n+1)) : Measurable (P n i) := (hgP.comp (T _).measurable).mul
    ((factorMean_measurable μ A (hf.mul (hh.comp (T _).measurable))).mono A.le le_rfl)
  have hL' (n) (i : Fin (m n+1)) (x : X) : ‖L n i x‖≤1 := by
    refine factorMean_norm_le μ A (C:=1) (fun y => ?_) x
    rw [norm_mul,norm_mul]
    exact (mul_le_mul ((mul_le_mul (hfB _) (hgB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (hhB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFH (z : G) (x : X) : ‖factorMean μ A (fun y => f y*h (T z y)) x‖≤1 := by
    refine factorMean_norm_le μ A (C:=1) (fun y => ?_) x
    rw [norm_mul]
    exact (mul_le_mul (hfB _) (hhB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hP' (n) (i : Fin (m n+1)) (x : X) : ‖P n i x‖≤1 := by
    dsimp only [P]
    rw [norm_mul]
    exact (mul_le_mul (factorMean_norm_le μ A hgB _) (hFH _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hE := relative_three_replace_middle_energy μ A T hT hTa hTm hκ hErgR m u hu a b ha hab hf hg hh hfB hgB hhB
  have HL := finite_normsq_transfer μ m L P hL hP
    (fun n i => ae_of_all _ (hL' n i)) (fun n i => ae_of_all _ (hP' n i)) hE
  intro η hη
  filter_upwards [(tendsto_order.mp HL).2 η hη] with n hn
  change hAvg _ ≤ _
  have HE (i : Fin (m n+1)) :
      (∫ x, Complex.normSq (P n i x) ∂μ)≤∫ x, Complex.normSq (factorMean μ A g x) ∂μ := by
    let j (x : X) := Complex.normSq (factorMean μ A g x)
    have hj : Measurable j := Complex.continuous_normSq.measurable.comp hgP
    have hjB (x) : ‖j x‖≤1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (factorMean_norm_le μ A hgB _) _).trans_eq (one_pow _)
    have hjI : Integrable (fun x => j (T (a (u n i)) x)) μ :=
      bounded_measurable_integrable _ (hj.comp (T _).measurable) (fun x => hjB _)
    have hfI : Integrable (fun x => Complex.normSq (P n i x)) μ := bounded_measurable_integrable _
      (Complex.continuous_normSq.measurable.comp (hP n i)) (b:=1) (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hP' n i x) _).trans_eq (one_pow _))
    have HB (x) : Complex.normSq (P n i x)≤j (T (a (u n i)) x) := by
      dsimp only [P,j]
      rw [Complex.normSq_mul]
      have hB : Complex.normSq (factorMean μ A (fun y => f y*h (T (b (u n i)) y)) x)≤1 := by
        rw [Complex.normSq_eq_norm_sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hFH _ _) _).trans_eq (one_pow _)
      exact (mul_le_mul_of_nonneg_left hB (Complex.normSq_nonneg _)).trans_eq (mul_one _)
    exact (integral_mono hfI hjI HB).trans_eq ((hT _).integral_comp (T _).measurableEmbedding j)
  have HB := hAvg_real_mono HE
  rw [hAvg_const] at HB
  change hAvg (fun i => ∫ x, Complex.normSq (L n i x) ∂μ) - _ < _ at hn
  linarith
end D706
namespace D706
open Filter Set Function
open scoped ENNReal BigOperators Topology
noncomputable def empWeight {G I : Type*} [DecidableEq G] [Fintype I] (u : I→G) (x : G) : ℝ :=
  hAvg (fun i => if u i=x then (1:ℝ) else 0)
theorem emp_nonneg {G I : Type*} [DecidableEq G] [Fintype I] (u : I→G) (x : G) :
    0≤empWeight u x := by
  simp only [empWeight,hAvg,smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
theorem emp_weighted_sum {G I : Type*} [DecidableEq G] [Fintype I] (u : I→G)
    (s : Finset G) (hs : ∀ i, u i∈s) (f : G→ℝ) :
    (∑ x∈s, empWeight u x * f x)=hAvg (fun i => f (u i)) := by
  let c : ℝ := ((Fintype.card I:ℝ)⁻¹)
  change (∑ x∈s, (c*(∑ i, if u i=x then (1:ℝ) else 0))*f x)=c*(∑ i, f (u i))
  have he : (∑ x∈s, (c*(∑ i, if u i=x then (1:ℝ) else 0))*f x) =
      c* (∑ x∈s, ∑ i, (if u i=x then (1:ℝ) else 0)*f x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul,mul_assoc]
  rw [he,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (u i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h (hs i)).elim
theorem emp_shift {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] (u : I→G) (z x : G) :
    empWeight u (x+z)=empWeight (fun i => u i-z) x := by
  simp only [empWeight]
  congr 1
  funext i
  simp only [sub_eq_iff_eq_add]
theorem exists_uniform_bounded_box_error {G : Type} [AddCommGroup G] [Countable G] :
    ∃ (m : ℕ → ℕ) (u : ∀ n, Fin (m n+1) → G),
      ∀ g : G, ∀ᶠ n in atTop,
        ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
        (f : G → H) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C),
        ‖hAvg (fun i => f (g+u n i)) - hAvg (fun i => f (u n i))‖ ≤ 2*C/(n+1) := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat G
  let m n := Fintype.card (AvgBox (n+1) n)-1
  have hcard (n) : Fintype.card (AvgBox (n+1) n) = m n+1 := by
    have H := Fintype.card_pos (α:=AvgBox (n+1) n)
    dsimp [m]
    omega
  let e (n : ℕ) : (AvgBox (n+1) n) ≃ Fin (m n+1) := Fintype.equivFinOfCardEq (hcard n)
  refine ⟨m,fun n i => boxVal (n+1) g n ((e n).symm i),?_⟩
  intro h
  obtain ⟨i,rfl⟩ := hg h
  filter_upwards [Filter.eventually_gt_atTop i] with n hi H _ _ f C hC
  rw [hAvg_equiv (e n).symm (fun z => f (g i+boxVal (n+1) g n z)),
    hAvg_equiv (e n).symm (fun z => f (boxVal (n+1) g n z))]
  have HN := hAvg_box_shift (N:=n+1) g n i hi f hC 0
  simpa only [zero_add,Nat.cast_succ] using HN
theorem emp_variation_of_uniform {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]
    (u : I→G) (z : G) (s : Finset G) (hs : ∀ i, u i∈s ∧ u i-z∈s)
    (R : ℝ)
    (h : ∀ f : G→ℝ, (∀ x, ‖f x‖≤1) →
      ‖hAvg (fun i => f (-z+u i)) - hAvg (fun i => f (u i))‖≤R) :
    (∑ x∈s, |empWeight u (x+z)-empWeight u x|)≤R := by
  let f (x : G) : ℝ := if empWeight u x ≤ empWeight u (x+z) then 1 else -1
  have hf (x : G) : ‖f x‖≤1 := by dsimp [f]; split <;> norm_num
  have hF := h f hf
  have he (x : G) : |empWeight u (x+z)-empWeight u x|=
      empWeight u (x+z)*f x-empWeight u x*f x := by
    dsimp [f]
    split_ifs with hc
    · simp [abs_of_nonneg (sub_nonneg.mpr hc)]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hc))]
      ring
  simp_rw [he,Finset.sum_sub_distrib,emp_shift]
  rw [emp_weighted_sum _ _ (fun i => (hs i).2),emp_weighted_sum _ _ (fun i => (hs i).1)]
  refine (le_abs_self _).trans ?_
  simpa [Real.norm_eq_abs,sub_eq_add_neg,add_comm] using hF
end D706
namespace D706
open Filter Set Function
open scoped Topology
theorem asymptotic_after_shift_pow {G H : Type} [AddCommGroup G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ → ℕ) (u : ∀ n : ℕ, Fin (m n+1) → G)
    (hu : ∀ z : G, ∀ᶠ n in atTop,
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (f : G→V) (C : ℝ), (∀ x, ‖f x‖≤C) →
        ‖hAvg (fun i => f (z+u n i))-hAvg (fun i => f (u n i))‖ ≤ 2*C/(n+1))
    (v : ℕ → G) (a : G →+ G) (ha : Surjective a)
    (f : G→H) (C : ℝ) (hf : ∀ x, ‖f x‖≤C) (z : G) :
    Tendsto (fun n => hAvg (fun i => f (z+a (u n i+v n)))-
      hAvg (fun i => f (a (u n i+v n)))) atTop (𝓝 0) := by
  obtain ⟨g,rfl⟩ := ha z
  have H (n : ℕ) (h : ∀ (f : G→H) (C : ℝ), (∀ x, ‖f x‖≤C) →
      ‖hAvg (fun i => f (g+u n i))-hAvg (fun i => f (u n i))‖≤2*C/(n+1)) :
      ‖hAvg (fun i => f (a g+a (u n i+v n)))-
      hAvg (fun i => f (a (u n i+v n)))‖≤2*C/(n+1) := by
    have H := h (fun x => f (a (x+v n))) C (fun x => hf _)
    simpa only [add_assoc,map_add] using H
  have H' := (hu g).mono (fun n hn => H n (fun f C hf => hn f C hf))
  refine squeeze_zero_norm' H' ?_
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2*C)).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def,Nat.cast_succ] using h
end D706
namespace D706
open Polynomial BigOperators
theorem affine_cayley_independence {E I : Type*} [Field E] [CharZero E] [Fintype I]
    {c : E} (hc : c ≠ 0) (hci : IsIntegral ℚ c)
    (t : I → ℚ) (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hn : ∀ i, 1-(algebraMap ℚ E (t i))*c ≠ 0)
    (hcard : Fintype.card I ≤ (minpoly ℚ c).natDegree+1)
    (b : I → ℚ) (hb : ∑ i, b i = 0)
    (h : ∑ i, algebraMap ℚ E (b i) * ((1+algebraMap ℚ E (t i)*c)/(1-algebraMap ℚ E (t i)*c))=0) :
    ∀ i, b i = 0 := by
  classical
  intro i
  let L (j : I) : ℚ[X] := 1 - C (t j) * X
  let S : Finset I := Finset.univ
  let P : ℚ[X] := ∑ j ∈ S, C (b j) * ∏ k ∈ S.erase j, L k
  let d (j : I) : E := 1-(algebraMap ℚ E (t j))*c
  have he (j) : aeval c (L j) = d j := by simp [L,d]
  have hE (j) : (1+algebraMap ℚ E (t j)*c)/(1-algebraMap ℚ E (t j)*c) = 2/(d j)-1 := by
    dsimp [d]
    have hn' := hn j
    generalize (algebraMap ℚ E) (t j) * c = z at *
    field_simp
    ring
  have hb' : (∑ j, (algebraMap ℚ E (b j))) = 0 := by rw [← _root_.map_sum,hb,map_zero]
  have h' : (∑ j, algebraMap ℚ E (b j) * (d j)⁻¹) = 0 := by
    simp_rw [hE,mul_sub,mul_one,div_eq_mul_inv,← mul_left_comm (2:E),Finset.sum_sub_distrib,
      ← Finset.mul_sum,hb',sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hL (j) : (L j).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  have hS (j) : j ∈ S := Finset.mem_univ _
  have hdeg : P.natDegree ≤ (minpoly ℚ c).natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply natDegree_mul_le.trans
    simp only [natDegree_C,zero_add]
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ S.erase j, 1 := Finset.sum_le_sum (fun k _ => hL k)
      _ = S.card-1 := by simp [Finset.card_erase_of_mem (hS j)]
      _ ≤ _ := by dsimp [S]; omega
  have hP0 : P.eval 0 = 0 := by simp [P,L,S,eval_finsetSum,eval_prod,hb]
  have hPa : aeval c P=0 := by
    have H (j) : (∏ k ∈ S.erase j, d k) = (d j)⁻¹ * ∏ k ∈ S, d k := by
      conv_rhs => rw [← Finset.mul_prod_erase S d (hS j)]
      rw [← mul_assoc,inv_mul_cancel₀ (hn j),one_mul]
    simp only [P,_root_.map_sum,map_mul,aeval_C,map_prod,he,H,← mul_assoc,← Finset.sum_mul,S,h',zero_mul]
  have hp : P=0 := by
    obtain ⟨Q,hQ⟩ := minpoly.dvd ℚ c hPa
    have hQ0 : Q.eval 0 = 0 := by
      rw [hQ,eval_mul] at hP0
      rcases mul_eq_zero.mp hP0 with h | h
      · exact False.elim ((minpoly.coeff_zero_ne_zero hci hc) (by simpa only [coeff_zero_eq_eval_zero] using h))
      · exact h
    by_contra Z
    have h₀ : Q ≠ 0 := by intro h₀; exact Z (by simp [hQ,h₀])
    have hd := natDegree_mul (minpoly.ne_zero hci) h₀
    rw [hQ,hd] at hdeg
    have hQd : Q.natDegree=0 := by omega
    exact h₀ (by rw [eq_C_of_natDegree_eq_zero hQd,coeff_zero_eq_eval_zero,hQ0,C_0])
  have hPti := congrArg (Polynomial.eval (t i)⁻¹) hp
  simp only [P,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_zero] at hPti
  rw [Finset.sum_eq_single i] at hPti
  · have hLi (k : I) (hk : k ∈ S.erase i) : (L k).eval (t i)⁻¹ ≠ 0 := by
      simp only [L,eval_sub,eval_one,eval_mul,eval_C,eval_X]
      intro heq
      have hh := sub_eq_zero.mp heq
      have hy : t k = t i := by
        calc
          _ = (t k * (t i)⁻¹)*t i := by simp [← mul_assoc,ht0 i]
          _ = _ := by rw [← hh,one_mul]
      exact (Finset.ne_of_mem_erase hk) (ht hy)
    exact (mul_eq_zero.mp hPti).resolve_right (Finset.prod_ne_zero_iff.mpr hLi)
  · intro j hj hji
    have hj' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,hS i⟩
    have hzero : (L i).eval (t i)⁻¹ = 0 := by simp [L,ht0 i]
    rw [Finset.prod_eq_zero hj' hzero,mul_zero]
  · intro hni
    exact False.elim (hni (hS i))
end D706
open Set
namespace D706
theorem finite_proper_submodule_avoid {I E : Type*} [Field E] [Infinite E]
    {V : Type*} [AddCommGroup V] [Module E V]
    (p : I → Submodule E V) (S : Finset I) (hp : ∀ i ∈ S, ∃ v, v ∉ p i) :
    ∃ v, ∀ i ∈ S, v ∉ p i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert j S hj ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    obtain ⟨y,hy⟩ := hp j (Finset.mem_insert_self _ _)
    let A (i : I) := {t : E | x + t • y ∈ p i}
    have H (i : I) (hi : i ∈ insert j S) : (A i).Finite := by
      by_cases h : y ∈ p i
      · have hiS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left (by rintro rfl; exact hy h)
        have hAi : A i = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          apply hx i hiS
          have hh := (p i).sub_mem ht ((p i).smul_mem t h)
          simpa [A] using hh
        simp [hAi]
      · apply Set.Subsingleton.finite
        intro a ha b hb
        by_contra hab
        apply h
        have hsub := (p i).sub_mem ha hb
        have he : (x + a • y) - (x + b • y) = (a-b) • y := by rw [sub_smul]; abel
        change (x + a • y) - (x + b • y) ∈ p i at hsub
        rw [he] at hsub
        simpa [smul_smul,sub_ne_zero.mpr hab] using (p i).smul_mem (a-b)⁻¹ hsub
    have H' : (⋃ i ∈ (↑(insert j S) : Set I), A i).Finite := (Finset.finite_toSet (insert j S)).biUnion H
    obtain ⟨t,ht⟩ := H'.exists_notMem
    refine ⟨x+t•y,fun i hi hi' => ht ?_⟩
    exact Set.mem_biUnion hi hi'
theorem finite_submodule_span_avoid {I E : Type*} [Field E] [Infinite E]
    {V : Type*} [AddCommGroup V] [Module E V]
    (W : Submodule E V) (p : I → Submodule E V) (S : Finset I)
    (hp : ∀ i ∈ S, ¬ W ≤ p i) : ∃ v ∈ W, ∀ i ∈ S, v ∉ p i := by
  have H (i : I) (hi : i ∈ S) : ∃ v : W, v ∉ (p i).comap W.subtype := by
    by_contra! h
    apply hp i hi
    intro v hv
    exact h ⟨v,hv⟩
  obtain ⟨v,hv⟩ := finite_proper_submodule_avoid (fun i => (p i).comap W.subtype) S H
  exact ⟨v,v.property,fun i hi => hv i hi⟩
end D706
namespace D706
open Polynomial IntermediateField Set Module
theorem primitive_in_generating_submodule {E : Type*} [Field E] [CharZero E]
    [FiniteDimensional ℚ E] (W : Submodule ℚ E)
    (hW : IntermediateField.adjoin ℚ (↑W : Set E) = ⊤) :
    ∃ c ∈ W, IntermediateField.adjoin ℚ ({c} : Set E) = ⊤ := by
  classical
  letI : Finite (IntermediateField ℚ E) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ E (Field.exists_primitive_element ℚ E)
  letI : Fintype (IntermediateField ℚ E) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (IntermediateField ℚ E)).filter (· ≠ ⊤)
  have H (F : IntermediateField ℚ E) (hF : F ∈ S) : ¬ W ≤ F.toSubmodule := by
    intro hh
    have H' : IntermediateField.adjoin ℚ (↑W : Set E) ≤ F :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx => hh hx)
    exact (Finset.mem_filter.mp hF).2 (eq_top_iff.mpr (hW ▸ H'))
  obtain ⟨c,hc,hc'⟩ := finite_submodule_span_avoid W (fun F => F.toSubmodule) S H
  refine ⟨c,hc,?_⟩
  by_contra hn
  let F := IntermediateField.adjoin ℚ ({c} : Set E)
  have hf : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  exact hc' F hf (IntermediateField.mem_adjoin_simple_self ℚ c)
theorem cayley_span_of_card {E I : Type*} [Field E] [CharZero E]
    [FiniteDimensional ℚ E] [Fintype I] {c : E} (hc : c ≠ 0)
    (hgen : IntermediateField.adjoin ℚ ({c} : Set E) = ⊤)
    (t : I → ℚ) (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hn : ∀ i, 1-(algebraMap ℚ E (t i))*c ≠ 0) (hd : Fintype.card I = finrank ℚ E+1) :
    Submodule.span ℚ (Set.range (fun i => (1+algebraMap ℚ E (t i)*c)/(1-algebraMap ℚ E (t i)*c))) = ⊤ := by
  let u (i : I) := (1+algebraMap ℚ E (t i)*c)/(1-algebraMap ℚ E (t i)*c)
  have hmin := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ c).mp hgen
  have ha : AffineIndependent ℚ u := by
    rw [affineIndependent_iff_of_fintype]
    intro b hb h
    apply affine_cayley_independence hc (IsIntegral.of_finite ℚ c) t ht ht0 hn (by omega) b hb
    simpa only [u,Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hb (0:E),
      Finset.weightedVSubOfPoint_apply, vsub_eq_sub,sub_zero, Algebra.smul_def] using h
  have hspan := (ha.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr hd
  have H := affineSpan_le_toAffineSubspace_span (k:=ℚ) (s:=Set.range u)
  rw [hspan] at H
  exact eq_top_iff.mpr (fun x _ => H (by simp : x ∈ (⊤ : AffineSubspace ℚ E)))
end D706
namespace D706
open Set IntermediateField Module
open scoped ComplexConjugate
theorem number_field_many_unit_directions {J : Type*} [Finite J] (a : J → ℂ)
    (haR : ∀ j, (a j).im = 0) (haInt : ∀ j, IsIntegral ℚ (a j)) :
    let N := IntermediateField.adjoin ℚ (insert Complex.I (Set.range a))
    ∃ u : ℕ → N, (∀ n, ‖(u n : ℂ)‖ = 1) ∧
      ∀ S : Finset ℕ, S.card = finrank ℚ N+1 →
        Submodule.span ℚ (Set.range (fun n : S => u n)) = ⊤ := by
  classical
  let A := insert Complex.I (Set.range a)
  let N := IntermediateField.adjoin ℚ A
  change ∃ u : ℕ → N, (∀ n, ‖(u n : ℂ)‖ = 1) ∧ _
  letI : Finite A := (Set.finite_range a).insert Complex.I |>.to_subtype
  letI : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_adjoin (K:=ℚ) (S:=A) (by
    intro x hx
    rcases hx with rfl | ⟨j,rfl⟩
    · exact Complex.isIntegral_rat_I
    · exact haInt j)
  let zI : N := ⟨Complex.I,IntermediateField.subset_adjoin ℚ A (Set.mem_insert _ _)⟩
  let zA (j : J) : N := ⟨a j,IntermediateField.subset_adjoin ℚ A (Set.mem_insert_of_mem _ (Set.mem_range_self _))⟩
  let W : Submodule ℚ N :=
    { carrier := {z | (z:ℂ).re = 0}
      zero_mem' := Complex.zero_re
      add_mem' := fun {x y} hx hy => by
        change (x:ℂ).re=0 at hx
        change (y:ℂ).re=0 at hy
        change ((x:ℂ)+(y:ℂ)).re=0
        simp [hx,hy]
      smul_mem' := fun q x hx => by
        change (((q:ℂ)*(x:ℂ))).re = 0
        change (x:ℂ).re = 0 at hx
        simp [Complex.mul_re,hx] }
  have hzI : zI ∈ W := Complex.I_re
  let F := IntermediateField.adjoin ℚ (↑W : Set N)
  have hzIF : zI ∈ F := IntermediateField.subset_adjoin ℚ _ hzI
  have hzF (j : J) : zA j ∈ F := by
    have H : zI*zA j ∈ W := by
      change (Complex.I*a j).re=0
      simp [Complex.mul_re,haR j]
    have hi0 : zI ≠ 0 := by
      intro h
      have hh := congrArg Subtype.val h
      exact Complex.I_ne_zero hh
    have hh := F.div_mem (IntermediateField.subset_adjoin ℚ _ H) hzIF
    convert hh using 1
    field_simp [hi0]
  have hN : N ≤ F.map N.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hx with rfl | ⟨j,rfl⟩
    · exact ⟨zI,hzIF,rfl⟩
    · exact ⟨zA j,hzF j,rfl⟩
  have hW : F = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y,hy,he⟩ := hN x.property
    exact (N.val.injective he) ▸ hy
  obtain ⟨c,hcW,hcgen⟩ := primitive_in_generating_submodule W hW
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0,IntermediateField.adjoin_zero] at hcgen
    have hZ : zI ∈ (⊥ : IntermediateField ℚ N) := by rw [hcgen]; trivial
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hZ
    have H : (q:ℂ)=Complex.I := congrArg Subtype.val hq
    have Him := congrArg Complex.im H
    simpa using Him
  let t (n : ℕ) : ℚ := (n+1 : ℕ)
  have ht0 (n) : t n ≠ 0 := by dsimp [t]; positivity
  have ht : Function.Injective t := by
    intro n m h
    change ((n+1:ℕ):ℚ)=((m+1:ℕ):ℚ) at h
    exact Nat.succ.inj (Nat.cast_injective h)
  have hn (n) : 1-algebraMap ℚ N (t n)*c ≠ 0 := by
    intro h
    have H := congrArg (fun z : N => (z:ℂ).re) h
    change (1-((t n:ℚ):ℂ)*(c:ℂ)).re=(0:ℂ).re at H
    change (c:ℂ).re=0 at hcW
    simp [Complex.mul_re,hcW] at H
  let u (n : ℕ) : N := (1+algebraMap ℚ N (t n)*c)/(1-algebraMap ℚ N (t n)*c)
  refine ⟨u,?_,?_⟩
  · intro n
    change ‖(1+((t n:ℚ):ℂ)*(c:ℂ))/(1-((t n:ℚ):ℂ)*(c:ℂ))‖ = 1
    change (c:ℂ).re=0 at hcW
    have HE : conj (1+((t n:ℚ):ℂ)*(c:ℂ)) = 1-((t n:ℚ):ℂ)*(c:ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hcW]
    have hd : (1-((t n:ℚ):ℂ)*(c:ℂ)) ≠ 0 := by
      intro h
      have hc0 := congrArg Complex.re h
      simp [Complex.mul_re,hcW] at hc0
    rw [norm_div, ← HE,Complex.norm_conj,div_self (by rw [← Complex.norm_conj,HE]; exact norm_ne_zero_iff.mpr hd)]
  · intro S hS
    exact cayley_span_of_card hc hcgen (fun n : S => t n) (ht.comp Subtype.val_injective)
      (fun n => ht0 n) (fun n => hn n) (by simpa using hS)
end D706
open scoped ComplexConjugate
namespace D706
open Set Function Module
open scoped ENNReal ComplexConjugate BigOperators
set_option maxHeartbeats 1500000 in
theorem finite_good_unit_bases {J : Type} [Fintype J] (q : J → ComplexAlg)
    (hq : ∀ j, ‖(q j:ℂ)‖=1) (P : ComplexAlg → Prop)
    (hp : ∀ v : ComplexAlg, ‖(v:ℂ)‖=1 → ∃ j, P (q j*v)) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Type) (_ : ∀ i, Fintype (K i))
      (b : ∀ i, K i → ComplexAlg) (e f : ∀ i, K i → ℚ),
      (∀ i, ∑ k, (e i k:ℂ)*(b i k:ℂ)=1) ∧
      (∀ i, ∑ k, (f i k:ℂ)*(b i k:ℂ)=Complex.I) ∧
      (∀ i k, ‖(b i k:ℂ)‖=1) ∧
      (∀ v : ComplexAlg, ‖(v:ℂ)‖=1 → ∃ i, ∀ k, P (b i k*v)) := by
  classical
  let a (j : J × Bool) : ℂ := if j.2 then (ri (reAlg (q j.1)):ℂ) else (ri (imAlg (q j.1)):ℂ)
  have haR (j : J × Bool) : (a j).im=0 := by
    dsimp only [a]
    split <;> rw [coe_ri,Complex.ofReal_im]
  have haInt (j : J × Bool) : IsIntegral ℚ (a j) := by
    by_cases h : j.2=true
    · dsimp only [a]
      rw [if_pos h]
      exact (ri (reAlg (q j.1))).2
    · dsimp only [a]
      rw [if_neg h]
      exact (ri (imAlg (q j.1))).2
  let N := IntermediateField.adjoin ℚ (insert Complex.I (Set.range a))
  have hi : Complex.I ∈ N := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  let cI : N := ⟨Complex.I,hi⟩
  have hqN (j : J) : (q j:ℂ)∈N := by
    have H1 : a (j,true)∈N := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (mem_range_self _))
    have H2 : a (j,false)∈N := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (mem_range_self _))
    have H := N.add_mem H1 (N.mul_mem H2 hi)
    change ((ri (reAlg (q j)):ℂ)+(ri (imAlg (q j)):ℂ)*Complex.I)∈N at H
    rw [coe_ri,coe_ri] at H
    change ((↑((q j:ℂ).re):ℂ)+(↑((q j:ℂ).im):ℂ)*Complex.I)∈N at H
    rwa [Complex.re_add_im] at H
  let q' (j : J) : N := ⟨q j,hqN j⟩
  have hq' (j : J) : q' j ≠ 0 := by
    intro he
    have H := hq j
    have hn : (q j:ℂ)=0 := congrArg Subtype.val he
    rw [hn,norm_zero] at H
    exact zero_ne_one H
  have hAlg : N ≤ algebraicClosure ℚ ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases hz with rfl | ⟨j,rfl⟩
    · exact Complex.isIntegral_rat_I
    · exact haInt j
  obtain ⟨u,hu,hspan⟩ := number_field_many_unit_directions a haR haInt
  change ∀ S : Finset ℕ, S.card=finrank ℚ N+1 →
    Submodule.span ℚ (Set.range (fun n : S => u n))=⊤ at hspan
  let D := finrank ℚ N
  let L := Fintype.card J * D + 1
  let S := {M : Finset (Fin L) // M.card = D+1}
  let I := J × S
  let K (i : I) := (i.2.val : Type)
  let b₀ (i : I) (k : K i) : N := q' i.1 * u k.val
  let b (i : I) (k : K i) : ComplexAlg := ⟨b₀ i k,hAlg (b₀ i k).2⟩
  have hSU (M : S) : Submodule.span ℚ (Set.range (fun k : (M.val : Type) => u k.val))=⊤ := by
    let e : Fin L ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    let V := M.val.map e
    have hV : V.card=D+1 := by rw [Finset.card_map]; exact M.property
    have H := hspan V hV
    convert H using 2
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.1,Finset.mem_map.mpr ⟨j.1,j.2,rfl⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨k,hk,hkn⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨k,hk⟩,congrArg u hkn⟩
  have hE (i : I) : ∃ e : K i → ℚ, ∑ k, (e k:ℂ)*(b i k:ℂ)=1 := by
    have H : (q' i.1)⁻¹ ∈ Submodule.span ℚ (Set.range (fun k : K i => u k.val)) :=
      (hSU i.2).symm ▸ Submodule.mem_top
    obtain ⟨e,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp H
    refine ⟨e,?_⟩
    have H' := congrArg (fun z : N => (q' i.1 * z : N)) he
    rw [mul_inv_cancel₀ (hq' i.1),Finset.mul_sum] at H'
    have h' := congrArg (fun z : N => (z:ℂ)) H'
    simpa [b,b₀,mul_smul_comm,Algebra.smul_def,mul_left_comm,mul_comm,mul_assoc] using h'
  have hF (i : I) : ∃ f : K i → ℚ, ∑ k, (f k:ℂ)*(b i k:ℂ)=Complex.I := by
    have H : (q' i.1)⁻¹*cI ∈ Submodule.span ℚ (Set.range (fun k : K i => u k.val)) :=
      (hSU i.2).symm ▸ Submodule.mem_top
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp H
    refine ⟨f,?_⟩
    have H' := congrArg (fun z : N => (q' i.1 * z : N)) hf
    rw [← mul_assoc,mul_inv_cancel₀ (hq' i.1),one_mul,Finset.mul_sum] at H'
    have h' := congrArg (fun z : N => (z:ℂ)) H'
    simpa [b,b₀,cI,mul_smul_comm,Algebra.smul_def,mul_left_comm,mul_comm,mul_assoc] using h'
  choose e he using hE
  choose f hf using hF
  have hB (i : I) (k : K i) : ‖(b i k:ℂ)‖=1 := by
    change ‖(q i.1:ℂ)*(u k.val:ℂ)‖=1
    rw [norm_mul,hq,hu,one_mul]
  refine ⟨I,inferInstance,K,(fun _ => inferInstance),b,e,f,he,hf,hB,?_⟩
  intro v hv
  have H (k : Fin L) : ∃ j, P ((⟨u k, hAlg (u k).2⟩ : ComplexAlg) * v * q j) := by
    have hN : ‖(((⟨u k,hAlg (u k).2⟩ : ComplexAlg)*v : ComplexAlg):ℂ)‖=1 := by
      change ‖(u k:ℂ)*(v:ℂ)‖=1
      rw [norm_mul,hu,hv,one_mul]
    obtain ⟨j,hj⟩ := hp _ hN
    exact ⟨j,by simpa only [mul_comm _ (q j)] using hj⟩
  choose j hj using H
  obtain ⟨i,hi'⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=j) (n:=D) (by simp [L])
  let W : Finset (Fin L) := Finset.univ.filter (fun k => j k=i)
  have hW : D+1≤W.card := Nat.succ_le_iff.mpr hi'
  obtain ⟨M,hMW,hM⟩ := Finset.exists_subset_card_eq hW
  refine ⟨(i,⟨M,hM⟩),fun k => ?_⟩
  have hk : j k.val=i := (Finset.mem_filter.mp (hMW k.property)).2
  have Hk := hj k.val
  rw [hk] at Hk
  have heK :
      (⟨u k.val,hAlg (u k.val).2⟩ : ComplexAlg)*v*q i = b (i,⟨M,hM⟩) k*v := by
    apply Subtype.ext
    change (u k.val:ℂ)*(v:ℂ)*(q i:ℂ) = ((q i:ℂ)*(u k.val:ℂ))*(v:ℂ)
    ring
  exact heK ▸ Hk
end D706
namespace D706
section Capped
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable (w : F → ℝ≥0∞)
variable (hw : ∀ a b, 0 ≤ a → 0 ≤ b → w |a-b| ≤ w a + w b)
include hw in
theorem capped_add (p r x : F) (hp : 0 < p) (hr : 0 ≤ r) (hrp : r < p)
    (hx : |x| ≤ p) {H : ℝ≥0∞} (hwp : w p ≤ H) (hwx : w |x| ≤ H) :
    ∃ r' : F, 0 ≤ r' ∧ r' < p ∧ (∃ j : ℤ, r+x = r'+j • p) ∧
      w r' ≤ w r + (H+H+H) := by
  have hxrange := abs_le.mp hx
  by_cases h0 : 0 ≤ x
  · have hwx' : w x ≤ H := by simpa [abs_of_nonneg h0] using hwx
    have hu : w (p-x) ≤ w p+w x := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hxrange.2)] using hw p x hp.le h0
    by_cases hcap : r+x < p
    · refine ⟨r+x, by positivity, hcap, ⟨0, by simp⟩, ?_⟩
      have ha : w (r+x) ≤ w p + w ((p-x)-r) := by
        have h := hw p ((p-x)-r) hp.le (by linarith)
        rw [show p-(p-x-r)=r+x by ring, abs_of_nonneg (by positivity)] at h
        exact h
      have hb : w (p-x-r) ≤ w (p-x)+w r := by
        simpa [abs_of_nonneg (show 0 ≤ p-x-r by linarith)] using
          hw (p-x) r (by linarith) hr
      calc
        _ ≤ w p + (w p + w x + w r) := ha.trans (by gcongr; exact hb.trans (by gcongr))
        _ ≤ _ := by
          calc
            _ ≤ H + (H + H + w r) := by gcongr
            _ = _ := by ac_rfl
    · refine ⟨r+x-p, by linarith, by linarith, ⟨1,by simp⟩, ?_⟩
      have hb : w (r+x-p) ≤ w r + w (p-x) := by
        have h := hw r (p-x) hr (by linarith)
        rw [show r-(p-x)=r+x-p by ring, abs_of_nonneg (by linarith)] at h
        exact h
      calc
        _ ≤ w r + (w p + w x) := hb.trans (by gcongr)
        _ ≤ w r + (H+H) := by gcongr
        _ ≤ _ := by gcongr; exact le_self_add
  · have hnx : 0 ≤ -x := by linarith
    have hwn : w (-x) ≤ H := by simpa [abs_of_nonpos (show x ≤ 0 by linarith)] using hwx
    by_cases hl : 0 ≤ r+x
    · refine ⟨r+x, hl, by linarith, ⟨0,by simp⟩, ?_⟩
      have hh : w (r+x) ≤ w r + w (-x) := by simpa [abs_of_nonneg hl] using hw r (-x) hr hnx
      calc
        _ ≤ w r + H := hh.trans (by gcongr)
        _ ≤ _ := by gcongr; exact le_self_add.trans le_self_add
    · refine ⟨r+x+p, by linarith, by linarith, ⟨-1,by simp⟩, ?_⟩
      have hh : w (-x-r) ≤ w (-x)+w r := by
        simpa [abs_of_nonneg (show 0 ≤ -x-r by linarith)] using hw (-x) r hnx hr
      have hh' : w (r+x+p) ≤ w p+w (-x-r) := by
        have h := hw p (-x-r) hp.le (by linarith)
        rw [show p-(-x-r)=r+x+p by ring, abs_of_nonneg (by linarith)] at h
        exact h
      calc
        _ ≤ w p + (w (-x)+w r) := hh'.trans (by gcongr)
        _ ≤ H + (H+w r) := by gcongr
        _ = w r + (H+H) := by ac_rfl
        _ ≤ _ := by gcongr; exact le_self_add
include hw in
theorem capped_list (p : F) (hp : 0 < p) {H : ℝ≥0∞}
    (hw0 : w 0 = 0) (hwp : w p ≤ H)
    (l : List F) (hl : ∀ x ∈ l, |x| ≤ p ∧ w |x| ≤ H) :
    ∃ r : F, 0 ≤ r ∧ r < p ∧ (∃ j : ℤ, l.sum = r+j • p) ∧
      w r ≤ l.length • (H+H+H) := by
  induction l with
  | nil => exact ⟨0,le_rfl,hp,⟨0,by simp⟩,by simp [hw0]⟩
  | cons x l ih =>
    obtain ⟨r,hr,hrp,⟨j,hj⟩,hb⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨r',hr',hrp',⟨j',hj'⟩,hb'⟩ := capped_add w hw p r x hp hr hrp
      (hl x List.mem_cons_self).1 hwp (hl x List.mem_cons_self).2
    refine ⟨r',hr',hrp',⟨j'+j,?_⟩,hb'.trans ?_⟩
    · simp only [List.sum_cons,hj,add_zsmul]
      calc
        x + (r+j • p) = (r+x)+j • p := by abel
        _ = r'+(j' • p+j • p) := by rw [hj']; abel
    · rw [List.length_cons, succ_nsmul]
      gcongr
include hw in
theorem capped_integer_sum (p : F) (hp : 0 < p) {H : ℝ≥0∞}
    (hw0 : w 0 = 0) (hwp : w p ≤ H)
    (l : List F) (hl : ∀ x ∈ l, |x| ≤ p ∧ w |x| ≤ H)
    (h₁ : 0 ≤ l.sum) (h₂ : l.sum < p) :
    w l.sum ≤ l.length • (H+H+H) := by
  obtain ⟨r,hr,hrp,⟨j,hj⟩,hw⟩ := capped_list w hw p hp hw0 hwp l hl
  have hjz : j = 0 := by
    rw [zsmul_eq_mul] at hj
    by_contra hn
    obtain hrj | hrj := lt_or_gt_of_ne hn
    · have hJ : (j : F) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_right hJ hp.le
      linarith
    · have hJ : (1:F) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have := mul_le_mul_of_nonneg_right hJ hp.le
      linarith
  simpa [hj,hjz] using hw
end Capped
end D706
namespace D706
open scoped ENNReal BigOperators
theorem finite_rat_integer_multiple {I : Type*} [Fintype I] (q : I → ℚ) :
    ∃ D : ℕ, 0<D ∧ ∃ c : I → ℤ, ∀ i, (c i:ℚ)=(D:ℚ)*q i := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0<D := Finset.prod_pos (fun i _ => (q i).den_pos)
  have he (i : I) : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose d hd using he
  refine ⟨D,hD,fun i => (d i:ℤ)*(q i).num,fun i => ?_⟩
  rw [Int.cast_mul,Int.cast_natCast,hd i,Nat.cast_mul]
  have H := Rat.num_div_den (q i)
  have hd0 : ((q i).den:ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have H' := (div_eq_iff hd0).mp H
  rw [H']
  ring
theorem absolute_integer_packet {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype I] (x : F) (z : I → F) (a : I → ℤ) (h : x=∑ i, (a i:F)*z i) :
    ∃ b : I → ℤ, (∀ i, (b i).natAbs=(a i).natAbs) ∧ |x|=∑ i, (b i:F)*|z i| := by
  let c (i : I) := if z i < 0 then -(a i) else a i
  have he (i : I) : (a i:F)*z i=(c i:F)*|z i| := by
    by_cases hz : z i<0
    · simp [c,hz,abs_of_neg hz]
    · simp [c,hz,abs_of_nonneg (le_of_not_gt hz)]
  have hc (i : I) : (c i).natAbs=(a i).natAbs := by
    by_cases hz : z i<0 <;> simp [c,hz]
  simp_rw [he] at h
  by_cases hx : x<0
  · refine ⟨fun i=>-c i,(fun i=>by simpa using hc i),?_⟩
    rw [abs_of_neg hx,h,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp
  · exact ⟨c,hc,(abs_of_nonneg (le_of_not_gt hx)).trans h⟩
end D706
namespace D706
open scoped ENNReal BigOperators
theorem capped_finite_integer_packet {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] [Fintype I] (w : F → ℝ≥0∞)
    (hw : ∀ a b : F, 0 ≤ a → 0 ≤ b → w |a-b| ≤ w a+w b)
    {p : F} (hp : 0 < p) (hw0 : w 0 = 0) {H : ℝ≥0∞} (hwp : w p ≤ H)
    (z : I → F) (a : I → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ p ∧ w (z i) ≤ H)
    (h₁ : 0 ≤ ∑ i, (a i:F)*z i) (h₂ : (∑ i, (a i:F)*z i) < p) :
    w (∑ i, (a i:F)*z i) ≤ (∑ i, (a i).natAbs) • (H+H+H) := by
  classical
  let v (i : I) := if a i < 0 then -z i else z i
  let L : List I := Finset.univ.toList
  let l := L.flatMap (fun i => List.replicate (a i).natAbs (v i))
  have hsum (i : I) : (List.replicate (a i).natAbs (v i)).sum=(a i:F)*z i := by
    rw [List.sum_replicate,nsmul_eq_mul]
    by_cases h : a i<0
    · have he : ((a i).natAbs:ℤ) = -a i := by omega
      rw [← Int.cast_natCast,he,Int.cast_neg]
      simp [v,h]
    · have he : ((a i).natAbs:ℤ) = a i := Int.natAbs_of_nonneg (le_of_not_gt h)
      rw [← Int.cast_natCast,he]
      simp [v,h]
  have hl : ∀ x∈l, |x|≤p ∧ w |x|≤H := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := List.mem_flatMap.mp hx
    have Hx := List.eq_of_mem_replicate hx'
    have hV : |v i|=z i := by
      by_cases h : a i<0 <;> simp [v,h,abs_of_nonneg (hz i).1]
    rw [Hx,hV]
    exact (hz i).2
  have Hs (T : List I) : (T.flatMap (fun i => List.replicate (a i).natAbs (v i))).sum =
      (T.map (fun i => (a i:F)*z i)).sum := by
    induction T with
    | nil => simp
    | cons i T ih => simp [List.flatMap_cons,List.sum_append,hsum,ih]
  have he : l.sum=∑ i, (a i:F)*z i := by
    simpa [l,L,Finset.sum_toList] using Hs L
  have heL : l.length=∑ i, (a i).natAbs := by
    simp [l,List.length_flatMap,L,Finset.sum_toList]
  have H' := capped_integer_sum w hw p hp hw0 hwp l hl (he.symm ▸ h₁) (he.symm ▸ h₂)
  rwa [he,heL] at H'
end D706
namespace D706
theorem real_proj_uniform_lower {I : Type*} [Fintype I] (b : I → ℂ) (a c : I → ℚ)
    (ha : ∑ i, ((a i:ℚ):ℂ)*b i = 1) (hc : ∑ i, ((c i:ℚ):ℂ)*b i = Complex.I)
    (v : ℂ) (hv : ‖v‖=1) :
    ∃ i, 1/(1+(∑ i, (|(a i:ℝ)|+|(c i:ℝ)|))) ≤ |(b i*v).re| := by
  let L : ℝ := ∑ i, (|(a i:ℝ)|+|(c i:ℝ)|)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  let C := 1/(1+L)
  have hc' : 0<C := by dsimp [C]; positivity
  by_contra! h
  have H (e : I → ℚ) (u : ℂ) (he : ∑ i, ((e i:ℚ):ℂ)*b i = u) :
      |(u*v).re| ≤ C *∑ i, |(e i:ℝ)| := by
    rw [← he,Finset.sum_mul,Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h i).le (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hA := H a 1 ha
  have hB := H c Complex.I hc
  rw [one_mul] at hA
  rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,abs_neg] at hB
  have hV : 1 ≤ |v.re|+|v.im| := by
    have H := norm_add_le (v.re:ℂ) ((v.im:ℂ)*Complex.I)
    rw [Complex.re_add_im,hv,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  have HL : C*L<1 := by
    dsimp [C]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<1+L)]
    linarith
  have HU : |v.re|+|v.im| ≤ C*L := (add_le_add hA hB).trans_eq (by simp [L,Finset.sum_add_distrib,mul_add])
  exact (not_lt.mpr hV) (HU.trans_lt HL)
end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate BigOperators
noncomputable def algUnitWithRe (t : RealAlg) : ℂ :=
  Complex.mk (t:ℝ) (Real.sqrt (1-(t:ℝ)^2))
theorem alg_unit_given_re (t : RealAlg) (ht : |(t:ℝ)|≤1) :
    ∃ z : ComplexAlg, ‖(z:ℂ)‖=1 ∧ reAlg z=t := by
  let z := algUnitWithRe t
  have he : 0 ≤ 1 - (t:ℝ)^2 := by
    rcases abs_le.mp ht with ⟨hl,hu⟩
    nlinarith [mul_nonneg (show 0≤1+(t:ℝ) by linarith) (show 0≤1-(t:ℝ) by linarith)]
  have hs : IsIntegral ℚ (Real.sqrt (1-(t:ℝ)^2)) := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt he]
    exact isIntegral_one.sub ((show IsIntegral ℚ (t:ℝ) from t.2).pow 2)
  have hz : IsIntegral ℚ z := by
    have hR : IsIntegral ℚ ((t:ℝ):ℂ) := IsIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) t.2
    have hI : IsIntegral ℚ ((Real.sqrt (1-(t:ℝ)^2):ℝ):ℂ) := IsIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) hs
    have H := hR.add (hI.mul Complex.isIntegral_rat_I)
    have hz' := Complex.re_add_im z
    change ((↑(t:ℝ):ℂ)+(↑(Real.sqrt (1-(t:ℝ)^2)):ℂ)*Complex.I = z) at hz'
    exact hz' ▸ H
  refine ⟨⟨z,hz⟩,?_,rfl⟩
  rw [Complex.norm_def,Complex.normSq_apply]
  change Real.sqrt ((t:ℝ)*(t:ℝ)+Real.sqrt (1-(t:ℝ)^2)*Real.sqrt (1-(t:ℝ)^2))=1
  rw [← pow_two,← pow_two,Real.sq_sqrt he]
  ring_nf
  exact Real.sqrt_one
theorem bounded_radial_by_good_bases {I : Type} [Fintype I] (K : I → Type) [∀ i,Fintype (K i)]
    (b : ∀ i, K i → ComplexAlg) (e f : ∀ i, K i → ℚ)
    (he : ∀ i, ∑ k, (e i k:ℂ)*(b i k:ℂ)=1)
    (hf : ∀ i, ∑ k, (f i k:ℂ)*(b i k:ℂ)=Complex.I)
    (w : RealAlg → ℝ≥0∞) (hw0 : w 0=0)
    (hw : ∀ a b : RealAlg, 0≤a → 0≤b → w |a-b|≤w a+w b)
    {r : RealAlg} (hr : 0 < r) (H : ℝ≥0∞) (hH : H≠⊤)
    (hgood : ∀ v : ComplexAlg, ‖(v:ℂ)‖=1 → ∃ i, ∀ k, w (2*r*|reAlg (b i k*v)|)≤H) :
    ∃ δ : RealAlg, 0<δ ∧ ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ s : RealAlg, 0 < s → s<δ → w s≤M := by
  classical
  obtain ⟨D,hD,c,hc⟩ := finite_rat_integer_multiple (I:=Sigma K) (fun u => e u.1 u.2)
  let N := ∑ u : Sigma K, (c u).natAbs
  let L : ℝ := ∑ u : Sigma K, (|(e u.1 u.2:ℝ)|+|(f u.1 u.2:ℝ)|)
  have hL : 0≤L := Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  let η₀ := 1/(1+L)
  have hη₀ : 0<η₀ := by dsimp [η₀]; positivity
  obtain ⟨ηq,hηq,ηle⟩ := exists_rat_btwn (lt_min zero_lt_one hη₀)
  let η : RealAlg := (ηq:RealAlg)
  have hη : 0<η := by
    change (0:ℝ)<(ηq:ℝ)
    exact_mod_cast hηq
  have hη1 : η≤1 := by
    change (ηq:ℝ)≤1
    exact (lt_min_iff.mp ηle).1.le
  let δ : RealAlg := 2*r*η
  refine ⟨δ,mul_pos (mul_pos (by norm_num) hr) hη,N • (H+H+H),?_,?_⟩
  · rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hH,hH⟩,hH⟩)
  intro s hs hsδ
  let t := s/(2*r*D)
  have hDR : (0:RealAlg)<D := by exact_mod_cast hD
  have hD1 : (1:RealAlg)≤D := by exact_mod_cast (show 1≤D by omega)
  have ht0 : 0<t := div_pos hs (by positivity)
  have ht1 : t ≤ 1 := by
    refine (div_le_iff₀ (by positivity : 0<(2:RealAlg)*r*D)).mpr ?_
    have Hx : δ ≤ 2*r*D := mul_le_mul_of_nonneg_left (hη1.trans hD1) (by positivity)
    simpa using hsδ.le.trans Hx
  obtain ⟨v,hv,hvRe⟩ := alg_unit_given_re t (by
    have ht0' : 0≤(t:ℝ) := by exact_mod_cast ht0.le
    rw [abs_of_nonneg ht0']; exact_mod_cast ht1)
  obtain ⟨i,hi⟩ := hgood v hv
  obtain ⟨k₀,hk₀⟩ := real_proj_uniform_lower (fun k : K i => (b i k:ℂ)) (e i) (f i) (he i) (hf i) (v:ℂ) hv
  let pK (k : K i) := 2*r*|reAlg (b i k*v)|
  have hP (k : K i) : 0≤pK k := mul_nonneg (mul_nonneg (by norm_num) hr.le) (abs_nonneg _)
  letI : Nonempty (K i) := ⟨k₀⟩
  let T : Finset RealAlg := Finset.univ.image pK
  have hT : T.Nonempty := ⟨pK k₀,Finset.mem_image_of_mem pK (Finset.mem_univ _)⟩
  let p := T.max' hT
  have hmax (k : K i) : pK k≤p := Finset.le_max' _ _ (Finset.mem_image_of_mem pK (Finset.mem_univ k))
  obtain ⟨k₁,_,hk₁⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  have hpW : w p≤H := by
    change pK k₁=p at hk₁
    rw [← hk₁]
    exact hi k₁
  have hηL : (η:ℝ) ≤ 1/(1+(∑ k : K i, (|(e i k:ℝ)|+|(f i k:ℝ)|))) := by
    have hL' : (∑ k : K i, (|(e i k:ℝ)|+|(f i k:ℝ)|))≤L := by
      dsimp only [L]
      rw [Fintype.sum_sigma]
      exact Finset.single_le_sum (f:=fun i => ∑ k : K i, (|(e i k:ℝ)|+|(f i k:ℝ)|))
        (fun j _ => Finset.sum_nonneg (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) (Finset.mem_univ i)
    exact (lt_min_iff.mp ηle).2.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hPη : η≤|reAlg (b i k₀*v)| := by
    have hR := hηL.trans hk₀
    exact_mod_cast hR
  have hsP : s < p := (hsδ.trans_le (mul_le_mul_of_nonneg_left hPη (by positivity))).trans_le (hmax _)
  have hDsum : ∑ k : K i, (c ⟨i,k⟩:ℂ)*(b i k:ℂ)=(D:ℂ) := by
    have hcc (k : K i) : (c ⟨i,k⟩:ℂ)=(D:ℂ)*(e i k:ℂ) := by exact_mod_cast hc ⟨i,k⟩
    simp_rw [hcc,mul_assoc,← Finset.mul_sum,he,mul_one]
  have hSigned : s=∑ k : K i, (c ⟨i,k⟩:RealAlg)*(2*r*reAlg (b i k*v)) := by
    have hEq := congrArg (fun z : ℂ => (z*(v:ℂ)).re) hDsum
    rw [Finset.sum_mul,Complex.re_sum] at hEq
    simp only [mul_assoc,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero] at hEq
    have hvt : (v:ℂ).re=(t:ℝ) := congrArg Subtype.val hvRe
    have hEq' : (∑ k : K i, (c ⟨i,k⟩:RealAlg)*reAlg (b i k*v)) = (D:RealAlg)*t := by
      apply Subtype.ext
      push_cast
      simpa only [reAlg,(algebraicClosure ℚ ℂ).coe_mul,Complex.mul_re,hvt] using hEq
    calc
      s = 2*r*((D:RealAlg)*t) := by dsimp [t]; field_simp [hr.ne',hDR.ne']
      _ = _ := by rw [← hEq',Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  obtain ⟨d,hd,hd'⟩ := absolute_integer_packet s (fun k => 2*r*reAlg (b i k*v)) (fun k => c ⟨i,k⟩) hSigned
  have hEq : s=∑ k : K i, (d k:RealAlg)*pK k := by
    calc
      s = |s| := (abs_of_nonneg hs.le).symm
      _ = _ := hd'
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:RealAlg)≤2) hr.le)]
  have hBound : (∑ k : K i, (d k).natAbs)≤N := by
    simp_rw [hd,N,Fintype.sum_sigma]
    exact Finset.single_le_sum (f:=fun i => ∑ k : K i, (c ⟨i,k⟩).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have H' := capped_finite_integer_packet w hw (hs.trans hsP) hw0 hpW pK d
    (fun k => ⟨hP k,hmax k,hi k⟩) (hEq ▸ hs.le) (hEq ▸ hsP)
  rw [← hEq] at H'
  refine H'.trans ?_
  simp only [nsmul_eq_mul]
  gcongr
end D706
namespace D706
open Filter Set Function
open scoped Topology
theorem finite_cover_of_translated_means {G : Type*} [Mul G] (m : ℕ → ℕ)
    (u : ∀ n : ℕ, Fin (m n+1) → G) (f : G → ℝ) (c t : ℝ) (hc : t < c)
    (h : ∀ v : ℕ → G, Tendsto (fun n => hAvg (fun i => f (u n i*v n))) atTop (𝓝 c)) :
    ∃ n, ∀ v : G, ∃ i : Fin (m n+1), t≤f (u n i*v) := by
  by_contra! hbad
  choose v hv using hbad
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (h v)).1 t hc).exists
  have H : hAvg (fun i => f (u n i*v n)) ≤ hAvg (fun _ : Fin (m n+1) => t) := by
    simp only [hAvg,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hv n i).le)) (by positivity)
  exact (not_le_of_gt hn) (by rwa [hAvg_const] at H)
end D706
namespace D706
noncomputable def logDefect (x : ℝ) : ℝ≥0∞ :=
  if 0<x then ENNReal.ofReal (-Real.log x) else ⊤
theorem logDefect_one : logDefect 1=0 := by simp [logDefect]
theorem logDefect_le_of_mul_le {a b c : ℝ} (ha : a≤1) (hb : b≤1)
    (hc : a*b ≤ c) : logDefect c ≤ logDefect a+logDefect b := by
  by_cases ha' : 0<a
  · by_cases hb' : 0<b
    · have hc' : 0 < c := (mul_pos ha' hb').trans_le hc
      simp only [logDefect,if_pos ha',if_pos hb',if_pos hc']
      rw [← ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos ha'.le ha))
        (neg_nonneg.mpr (Real.log_nonpos hb'.le hb)),← neg_add,← Real.log_mul ha'.ne' hb'.ne']
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (mul_pos ha' hb') hc))
    · simp [logDefect,hb']
  · simp [logDefect,ha']
theorem logDefect_level_nonzero {a : ℝ} (ha : 0<a) :
    logDefect a≠⊤ := by simp [logDefect,ha]
theorem logDefect_antitone_pos {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    logDefect b≤logDefect a := by
  simpa only [logDefect,if_pos ha,if_pos (ha.trans_le hab)] using
    (ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log ha hab)))
theorem exp_lower_of_logDefect {a : ℝ} (ha : a≤1) {M : ℝ≥0∞} (hM : M≠⊤)
    (h : logDefect a≤M) : Real.exp (-M.toReal)≤a := by
  have ha' : 0<a := by
    by_contra hn
    simp [logDefect,hn,hM] at h
  have hC : -Real.log a≤M.toReal := by
    rw [logDefect,if_pos ha'] at h
    have H := ENNReal.toReal_mono hM h
    simpa [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ha'.le ha))] using H
  exact (Real.exp_le_exp.mpr (by linarith : -M.toReal≤Real.log a)).trans_eq (Real.exp_log ha')
end D706
namespace D706
theorem radial_norm_equal (A B L : ℝ) (hL : L^2=A*B) (u : Circle) :
    ‖(A : ℂ)-(B : ℂ)*(u : ℂ)^2‖ =
      ‖(-(L : ℂ))+(↑(A-B) : ℂ)*(u : ℂ)+(L : ℂ)*(u : ℂ)^2‖ := by
  let v : ℂ := u
  have hn : ‖v‖ = 1 := Circle.norm_coe u
  have hnorm : v.re * v.re + v.im * v.im = 1 := Circle.normSq_coe u
  have hvc : v * conj v = 1 := by
    have H := Complex.mul_conj v
    simpa [show Complex.normSq v = 1 from hnorm] using H
  have hEq₁ : ((A:ℂ)-(B:ℂ)*v^2) * conj v = (A:ℂ)*conj v - (B:ℂ)*v := by
    calc
      _ = (A:ℂ)*conj v - (B:ℂ)*v*(v*conj v) := by ring
      _ = _ := by rw [hvc, mul_one]
  have hEq₂ : (-(L:ℂ)+(↑(A-B):ℂ)*v+(L:ℂ)*v^2) * conj v =
      (↑(A-B):ℂ)+(L:ℂ)*(v-conj v) := by
    calc
      _ = -(L:ℂ)*conj v + (↑(A-B):ℂ)*(v*conj v)+(L:ℂ)*v*(v*conj v) := by ring
      _ = _ := by rw [hvc]; ring
  change ‖(A:ℂ)-(B:ℂ)*v^2‖ = ‖-(L:ℂ)+(↑(A-B):ℂ)*v+(L:ℂ)*v^2‖
  have hn' : ‖conj v‖=1 := (Complex.norm_conj v).trans hn
  rw [← mul_one ‖(A:ℂ)-(B:ℂ)*v^2‖, ← mul_one ‖-(L:ℂ)+(↑(A-B):ℂ)*v+(L:ℂ)*v^2‖,
    ← hn', ← norm_mul, ← norm_mul, hEq₁,hEq₂]
  rw [Complex.norm_def,Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  have h1 : (A-B)^2 * (v.re*v.re + v.im*v.im -1) = 0 := by rw [hnorm]; ring
  have h2 : (L^2-A*B)*(4*v.im^2) = 0 := by rw [hL]; ring
  nlinarith only [h1,h2]
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
abbrev RotAdd := Additive Rot
noncomputable def actT (g : RotAdd) : DAlg ≃ᵐ DAlg :=
  @MeasurableEquiv.smul Rot DAlg _ _ _ rotMeasurableConst g.toMul
noncomputable def actR (g : RotAdd) : ComplexAlg := rotCoe g.toMul
theorem actT_apply (g : RotAdd) (d : DAlg) : actT g d=actR g • d := rfl
theorem cv_actT (g : RotAdd) (d : DAlg) (z : ComplexAlg) :
    cv (actT g d) z=cv d (actR g*z) := rfl
theorem actT_acts (g h : RotAdd) : (actT (g+h) : DAlg→DAlg)=actT h ∘ actT g := by
  funext d
  change rotCoe (g.toMul*h.toMul) • d=rotCoe h.toMul • (rotCoe g.toMul • d)
  rw [rotCoe.map_mul,mul_comm (rotCoe g.toMul),mul_smul]
theorem actR_add (g h : RotAdd) : actR (g+h)=actR g*actR h := by
  exact rotCoe.map_mul _ _
theorem actR_neg (g : RotAdd) : actR (-g)=(actR g)⁻¹ := by
  change (↑((g.toMul : ComplexAlgˣ)⁻¹):ComplexAlg)=(↑(g.toMul : ComplexAlgˣ):ComplexAlg)⁻¹
  exact Units.val_inv_eq_inv_val _
theorem actR_norm (g : RotAdd) : ‖(actR g:ℂ)‖=1 := rotCoe_norm _
noncomputable def actTwice : RotAdd →+ RotAdd where
  toFun g := g+g
  map_zero' := by simp
  map_add' g h := by abel
theorem actTwice_surj : Surjective actTwice := by
  intro g
  obtain ⟨h,hh⟩ := rot_pow_surjective (n:=2) (by decide) g.toMul
  refine ⟨Additive.ofMul h,?_⟩
  change Additive.ofMul (h*h)=g
  change h^2=g.toMul at hh
  rw [← pow_two,hh]
  rfl
theorem actMinusTwice_surj : Surjective (-actTwice : RotAdd→+RotAdd) := by
  intro g
  obtain ⟨h,hh⟩ := actTwice_surj (-g)
  exact ⟨h,by simp [hh]⟩
theorem actR_twice (g : RotAdd) : actR (actTwice g) = (actR g)^2 := by
  change actR (g+g)=(actR g)^2
  rw [actR_add,pow_two]
structure RotFactorLaw (μ : Measure DAlg) [IsProbabilityMeasure μ] (A : FactorTag DAlg) : Prop where
  pres : ∀ a : RotAdd, MeasurePreserving (actT a) μ μ
  meas : ∀ a : RotAdd, @Measurable DAlg DAlg A.σ A.σ (actT a)
  cov : ∀ a : RotAdd, ∀ᵐ d ∂μ, factorKernel μ A (actT a d) =
      (factorKernel μ A d).map (actT a)
  erg : ∀ f : DAlg → ℂ, Measurable f → (∀ a : RotAdd, ∀ᵐ d ∂μ, f (actT a d)=f d) →
      ∃ c, f =ᵐ[μ] Function.const DAlg c
  relerg : ∀ f : DAlg×DAlg → ℂ, Measurable f →
      (∀ a : RotAdd, ∀ᵐ d ∂(μ ⊗ₘ factorKernel μ A),
        f (Prod.map (actT a) (actT a) d)=f d) →
      ∃ c, f =ᵐ[μ ⊗ₘ factorKernel μ A] Function.const (DAlg×DAlg) c
structure RotMeanBox where
  m : ℕ → ℕ
  u : ∀ n : ℕ, Fin (m n+1) → RotAdd
  approx : ∀ g : RotAdd, ∀ᶠ n in atTop,
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (f : RotAdd→H) (C : ℝ), (∀ x, ‖f x‖≤C) →
        ‖hAvg (fun i => f (g+u n i))-hAvg (fun i => f (u n i))‖ ≤ 2*C/(n+1)
theorem rot_mean_box : Nonempty RotMeanBox := by
  letI : Countable Rot := rot_countable
  haveI : Countable RotAdd := ‹Countable Rot›
  obtain ⟨m,u,hu⟩ := exists_uniform_bounded_box_error (G:=RotAdd)
  exact ⟨⟨m,u,hu⟩⟩
theorem rot_pair_radial_mean {μ : Measure DAlg} [IsProbabilityMeasure μ]
    {A : FactorTag DAlg} (h : RotFactorLaw μ A)
    (F : RotMeanBox) (v : ℕ→RotAdd) (a : RotAdd→+RotAdd) (ha : Surjective a)
    (y z : ComplexAlg) :
    Tendsto (fun n => hAvg (fun i => factorSpectrum μ A (y + actR (a (F.u n i+v n))*z)))
      atTop (𝓝 (factorSpectrum μ A y*factorSpectrum μ A z)) := by
  let w (n : ℕ) (i : Fin (F.m n+1)) := F.u n i+v n
  let hu := (fun (g : RotAdd → (DAlg×DAlg) →₂[μ ⊗ₘ factorKernel μ A] ℂ) C hg x =>
    asymptotic_after_shift_pow F.m F.u F.approx v (AddMonoidHom.id RotAdd) Function.surjective_id g C hg x)
  let hu' := (fun (g : RotAdd → DAlg →₂[μ] ℂ) C hg x =>
    asymptotic_after_shift_pow F.m F.u F.approx v (AddMonoidHom.id RotAdd) Function.surjective_id g C hg x)
  have H := factor_two_energy_limit μ A actT h.pres actT_acts h.meas h.cov h.erg h.relerg F.m w hu hu' a ha
    (cv_cont y).measurable (cv_cont z).measurable
    (fun d => (Circle.norm_coe (d y)).le) (fun d => (Circle.norm_coe (d z)).le)
  simpa only [w,factorSpectrum,cv_add,cv_actT] using H
theorem rot_triple_radial_upper {μ : Measure DAlg} [IsProbabilityMeasure μ]
    {A : FactorTag DAlg} (h : RotFactorLaw μ A)
    (F : RotMeanBox) (v : ℕ→RotAdd)
    (a b : RotAdd→+RotAdd) (ha : Surjective a) (hab : Surjective (b-a)) (x y z : ComplexAlg) :
    ∀ η>0, ∀ᶠ n in atTop,
      hAvg (fun i => factorSpectrum μ A ((x+actR (a (F.u n i+v n))*y)+actR (b (F.u n i+v n))*z)) ≤
      factorSpectrum μ A y + η := by
  let w (n : ℕ) (i : Fin (F.m n+1)) := F.u n i+v n
  let hu := (fun (g : RotAdd → (DAlg×DAlg) →₂[μ ⊗ₘ factorKernel μ A] ℂ) C hg x =>
    asymptotic_after_shift_pow F.m F.u F.approx v (AddMonoidHom.id RotAdd) Function.surjective_id g C hg x)
  have H := factor_three_energy_upper μ A actT h.pres actT_acts h.meas h.cov h.relerg F.m w hu a b ha hab
    (cv_cont x).measurable (cv_cont y).measurable (cv_cont z).measurable
    (fun d => (Circle.norm_coe (d x)).le) (fun d => (Circle.norm_coe (d y)).le)
    (fun d => (Circle.norm_coe (d z)).le)
  simpa only [w,factorSpectrum,cv_add,cv_actT] using H
end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
noncomputable def sqrtRealAlg (x : RealAlg) : RealAlg :=
  ⟨Real.sqrt (x:ℝ), by
    by_cases h : 0≤(x:ℝ)
    · apply IsIntegral.of_pow (n:=2) (by decide)
      rw [Real.sq_sqrt h]
      exact x.2
    · simpa [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)] using (isIntegral_zero : IsIntegral ℚ (0:ℝ))⟩
theorem sqrtRealAlg_sq {x : RealAlg} (hx : 0≤x) : (sqrtRealAlg x)^2=x := by
  apply Subtype.ext
  exact Real.sq_sqrt hx
theorem norm_ri_abs (x : RealAlg) : ‖(ri |x|:ℂ)‖=‖(ri x:ℂ)‖ := by
  rw [coe_ri,coe_ri,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact abs_abs (x:ℝ)
theorem unit_two_norm_geom (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) (r : RealAlg) :
    ‖(ri (2*r*|reAlg u|):ℂ)‖=‖((ri r+(u⁻¹)^2*ri r : ComplexAlg):ℂ)‖ := by
  have hn : (u:ℂ)≠0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hc : (u:ℂ)⁻¹=conj (u:ℂ) := by
    have H := Complex.mul_conj (u:ℂ)
    rw [← Complex.sq_norm,hu,one_pow] at H
    exact (inv_eq_of_mul_eq_one_right H)
  have hmul : (u:ℂ)*((r:ℝ):ℂ)+(u:ℂ)*(((u:ℂ)⁻¹)^2 * ((r:ℝ):ℂ)) =
      (((2*(r:ℝ)*(u:ℂ).re):ℝ):ℂ) := by
    have H : (u:ℂ)*((u:ℂ)⁻¹)^2=(u:ℂ)⁻¹ := by field_simp
    calc
      _ = ((r:ℝ):ℂ)*((u:ℂ)+(u:ℂ)⁻¹) := by rw [← mul_assoc,H]; ring
      _ = _ := by rw [hc,Complex.add_conj]; push_cast; ring
  have hR : (u:ℂ) * ((ri r+(u⁻¹)^2*ri r : ComplexAlg):ℂ) =
      (((2*(r:ℝ)*(u:ℂ).re):ℝ):ℂ) := by
    simp only [(algebraicClosure ℚ ℂ).coe_add,(algebraicClosure ℚ ℂ).coe_mul,
      (algebraicClosure ℚ ℂ).coe_pow,(algebraicClosure ℚ ℂ).coe_inv,coe_ri]
    rw [mul_add]
    exact hmul
  have hn' := congrArg norm hR
  rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs] at hn'
  rw [hn',coe_ri,Complex.norm_real,Real.norm_eq_abs]
  change abs (2*(r:ℝ)*abs (u:ℂ).re) = abs (2*(r:ℝ)*(u:ℂ).re)
  simp only [abs_mul,abs_abs]
theorem rot_factor_radial {μ : Measure DAlg} [IsProbabilityMeasure μ] {A : FactorTag DAlg}
    (h : RotFactorLaw μ A) {x y : ComplexAlg} (he : ‖(x:ℂ)‖=‖(y:ℂ)‖) :
    factorSpectrum μ A x=factorSpectrum μ A y := by
  apply factorSpectrum_radial μ A _ _ he
  · intro u hu
    obtain ⟨v,rfl⟩ := rotCoe_surj_unit u hu
    exact h.pres (Additive.ofMul v)
  · intro u hu
    obtain ⟨v,rfl⟩ := rotCoe_surj_unit u hu
    exact h.cov (Additive.ofMul v)
theorem rot_radius_inequality {μ : Measure DAlg} [IsProbabilityMeasure μ] {A : FactorTag DAlg}
    (h : RotFactorLaw μ A) (F : RotMeanBox) (r s : RealAlg) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    factorSpectrum μ A (ri r)*factorSpectrum μ A (ri s) ≤ factorSpectrum μ A (ri |r-s|) := by
  let M := factorSpectrum μ A
  let l := sqrtRealAlg (r*s)
  have hl : (l:ℝ)^2=(r:ℝ)*(s:ℝ) := congrArg Subtype.val (sqrtRealAlg_sq (mul_nonneg hr hs))
  have he (v : RotAdd) :
      ‖((ri r+actR (actTwice v)*ri (-s):ComplexAlg):ℂ)‖ =
      ‖((ri (-l)+actR v*ri (r-s)+actR (actTwice v)*ri l:ComplexAlg):ℂ)‖ := by
    let u : Circle := ⟨(actR v:ℂ), Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact actR_norm v)⟩
    have H := radial_norm_equal (r:ℝ) (s:ℝ) (l:ℝ) hl u
    convert H using 1 <;> simp only [u,actR_twice,
      (algebraicClosure ℚ ℂ).coe_add,(algebraicClosure ℚ ℂ).coe_mul,(algebraicClosure ℚ ℂ).coe_pow,coe_ri] <;> push_cast <;> ring
  have hs' : M (ri (-s))=M (ri s) :=
    rot_factor_radial h (by simp [coe_ri])
  have hr' : M (ri (r-s))=M (ri |r-s|) := rot_factor_radial h (norm_ri_abs _).symm
  have hA := rot_pair_radial_mean h F (fun _=>0) actTwice actTwice_surj (ri r) (ri (-s))
  simp only [add_zero] at hA
  rw [show factorSpectrum μ A (ri (-s))=factorSpectrum μ A (ri s) from hs'] at hA
  have hb : actTwice-(AddMonoidHom.id RotAdd)=AddMonoidHom.id RotAdd := by
    apply DFunLike.ext
    intro x
    change x+x-x=x
    abel
  have hB := rot_triple_radial_upper h F (fun _=>0) (AddMonoidHom.id RotAdd) actTwice
    Function.surjective_id (hb.symm ▸ Function.surjective_id) (ri (-l)) (ri (r-s)) (ri l)
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  have H := hB η hη
  simp only [AddMonoidHom.id_apply,add_zero] at H
  rw [show factorSpectrum μ A (ri (r-s))=factorSpectrum μ A (ri |r-s|) from hr'] at H
  have HE (n : ℕ) (i : Fin (F.m n+1)) : M (ri r+actR (actTwice (F.u n i))*ri (-s)) =
      M (ri (-l)+actR (F.u n i)*ri (r-s)+actR (actTwice (F.u n i))*ri l) :=
    rot_factor_radial h (he (F.u n i))
  have HB : ∀ᶠ n in atTop,
      hAvg (fun i => M (ri r+actR (actTwice (F.u n i))*ri (-s))) ≤ M (ri |r-s|)+η := H.mono (fun n hn => by
    have he := funext (HE n)
    rw [he]
    exact hn)
  exact le_of_tendsto_of_tendsto hA tendsto_const_nhds HB
theorem rot_radius_translated_mean {μ : Measure DAlg} [IsProbabilityMeasure μ] {A : FactorTag DAlg}
    (h : RotFactorLaw μ A) (F : RotMeanBox) (r : RealAlg) (v : ℕ→RotAdd) :
    Tendsto (fun n => hAvg (fun i => factorSpectrum μ A (ri (2*r*|reAlg (actR (F.u n i+v n))|)))) atTop
      (𝓝 ((factorSpectrum μ A (ri r))^2)) := by
  have HA := rot_pair_radial_mean h F v (-actTwice) actMinusTwice_surj (ri r) (ri r)
  have HE (u : RotAdd) :
      factorSpectrum μ A (ri (2*r*|reAlg (actR u)|)) =
      factorSpectrum μ A (ri r+actR ((-actTwice) u)*ri r) := by
    apply rot_factor_radial h
    change ‖(ri (2*r*|reAlg (actR u)|):ℂ)‖=‖((ri r+actR (-(actTwice u))*ri r : ComplexAlg):ℂ)‖
    rw [actR_neg,actR_twice,← inv_pow]
    exact unit_two_norm_geom (actR u) (actR_norm u) r
  simpa only [pow_two,HE] using HA
end D706
namespace D706
open ProbabilityTheory MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
set_option maxHeartbeats 700000 in
theorem rot_collect_factor (μ : Measure DAlg) [hProb : IsProbabilityMeasure μ] [hErg : ErgodicSMul Rot DAlg μ]
    (hWild : μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0) :
    ∃ A : FactorTag DAlg, RotFactorLaw μ A ∧
      ((conditionalDifference (factorKernel μ A)) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0 := by
  letI : Countable ComplexAlg := complexAlg_countable
  letI : MeasurableConstSMul Rot DAlg := rotMeasurableConst
  obtain ⟨A,hGood,hAm,hAc,hErgR⟩ :=
    @maximal_relative_wild DAlg Rot _ _ _ rotAction rotMeasurableConst μ hProb hErg
      (fun a => rotCoe a) rotCoe_norm rotCoe_surj_unit algebraic_real_sum_two_rotations
  have H (f : DAlg→ℂ) (hf : Measurable f) (hI : ∀ a : RotAdd, ∀ᵐ d ∂μ, f (actT a d)=f d) :
      ∃ c, f =ᵐ[μ] Function.const DAlg c := by
    refine measures_const_of_null_invariants μ (fun a : Rot => fun d : DAlg => a • d) ?_ hf (fun a => hI (Additive.ofMul a))
    intro E hE hInv
    have H := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G:=Rot) (μ:=μ) hE hInv
    rcases eventuallyConst_set'.mp H with H|H
    · exact Or.inl (ae_eq_empty.mp H)
    · exact Or.inr (ae_eq_univ.mp H)
  let law : RotFactorLaw μ A := ⟨fun g => measurePreserving_smul g.toMul μ,
    fun g => hAm g.toMul,fun g => hAc g.toMul,H,fun f hf hI => hErgR f hf (fun g => hI (Additive.ofMul g))⟩
  have hD : ((conditionalDifference (factorKernel μ A)) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0 := by
    have H := hGood id measurable_id (fun _ => ae_of_all _ (fun _ => rfl)) (by simpa using hWild)
    simpa [relativeCharKernel] using H
  exact ⟨A,law,hD⟩

set_option maxHeartbeats 700000 in
theorem rot_wild_radius_zero {μ : Measure DAlg} [IsProbabilityMeasure μ] {A : FactorTag DAlg}
    (law : RotFactorLaw μ A)
    (hD : ((conditionalDifference (factorKernel μ A)) ∘ₘ μ) (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0)
    (r : RealAlg) (hr : 0 < r) : factorSpectrum μ A (ri r)=0 := by
  have hT (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) :
      MeasurePreserving (fun d : DAlg => u • d) μ μ := by
    obtain ⟨a,rfl⟩ := rotCoe_surj_unit u hu
    exact law.pres (Additive.ofMul a)
  have hk (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) :
      ∀ᵐ x ∂μ, factorKernel μ A (u • x) = (factorKernel μ A x).map (fun d : DAlg => u • d) := by
    obtain ⟨a,rfl⟩ := rotCoe_surj_unit u hu
    exact law.cov (Additive.ofMul a)
  let M (r : RealAlg) := factorSpectrum μ A (ri r)
  have hM (r) : 0≤M r ∧ M r≤1 := factorSpectrum_bounds μ A _
  have hM0 : M 0=1 := by
    change factorSpectrum μ A (ri 0)=1
    rw [map_zero,factorSpectrum_zero]
  obtain ⟨F⟩ := rot_mean_box
  let w (r : RealAlg) := logDefect (M r)
  have hw0 : w 0=0 := by dsimp only [w]; rw [hM0]; exact logDefect_one
  have hw (r s : RealAlg) (hr : 0 ≤ r) (hs : 0 ≤ s) : w |r-s|≤w r+w s :=
    logDefect_le_of_mul_le (hM r).2 (hM s).2 (rot_radius_inequality law F r s hr hs)
  change M r=0
  by_contra hn
  have hm : 0<M r := lt_of_le_of_ne (hM r).1 (Ne.symm hn)
  let t := (M r)^2/2
  have ht0 : 0<t := by dsimp [t]; positivity
  have ht : t<(M r)^2 := by dsimp [t]; nlinarith
  let H := logDefect t
  have hH : H≠⊤ := logDefect_level_nonzero ht0
  let u (n : ℕ) (i : Fin (F.m n+1)) : Rot := (F.u n i).toMul
  let g (a : Rot) : ℝ := M (2*r*|reAlg (rotCoe a)|)
  have hG (v : ℕ→Rot) : Tendsto (fun n => hAvg (fun i => g (u n i*v n))) atTop (𝓝 ((M r)^2)) :=
    rot_radius_translated_mean law F r (fun n => Additive.ofMul (v n))
  obtain ⟨n,hn⟩ := finite_cover_of_translated_means F.m u g _ t ht hG
  let q (j : Fin (F.m n+1)) : ComplexAlg := rotCoe (u n j)
  let P (v : ComplexAlg) : Prop := w (2*r*|reAlg v|)≤H
  have hP (v : ComplexAlg) (hv : ‖(v:ℂ)‖=1) : ∃ j, P (q j*v) := by
    obtain ⟨a,rfl⟩ := rotCoe_surj_unit v hv
    obtain ⟨i,hi⟩ := hn a
    refine ⟨i,logDefect_antitone_pos ht0 ?_⟩
    simpa only [g,rotCoe.map_mul,q] using hi
  obtain ⟨I,hI,K,hK,b,e,f,he,hf,hb,hgood⟩ := finite_good_unit_bases q (fun _ => rotCoe_norm _) P hP
  letI : Fintype I := hI
  letI : ∀ i,Fintype (K i) := hK
  obtain ⟨δ,hδ,B,hB,hbounded⟩ := bounded_radial_by_good_bases K b e f he hf w hw0 hw hr H hH hgood
  obtain ⟨s,hs,hsδ,hsm⟩ := factorSpectrum_small_positive μ A hT hk hD δ hδ (Real.exp (-B.toReal)) (Real.exp_pos _)
  exact (not_lt.mpr (exp_lower_of_logDefect (hM s).2 hB (hbounded s hs hsδ))) hsm

theorem factorSpectrum_mean_zero {μ : Measure DAlg} [IsProbabilityMeasure μ]
    (A : FactorTag DAlg) (z : ComplexAlg) (hZz : factorSpectrum μ A z=0) :
    (∫ χ, cv χ z ∂μ)=0 := by
  let f (χ : DAlg) := cv χ z
  let p := factorMean μ A f
  have hf : Continuous f := cv_cont z
  have hp : Measurable p := (factorMean_measurable μ A hf.measurable).mono A.le le_rfl
  have bound (x : DAlg) : ‖p x‖≤1 :=
    factorMean_norm_le μ A (f:=f) (C:=1) (fun d => (Circle.norm_coe (d z)).le) x
  have hI : Integrable (fun x => Complex.normSq (p x)) μ := by
    refine bounded_measurable_integrable μ (Complex.continuous_normSq.measurable.comp hp) (b:=1) (fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (bound x) 2).trans_eq (one_pow _)
  have he : (∫ x, Complex.normSq (p x) ∂μ)=0 := hZz
  have hS : (fun x => Complex.normSq (p x)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) hI).mp he
  have hP : p =ᵐ[μ] 0 := hS.mono (fun x hx => Complex.normSq_eq_zero.mp hx)
  have hfI : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ χ, cv χ z ∂μ) = ∫ x, p x ∂μ := (integral_factorKernel_comp μ A hfI).symm
    _ = 0 := (integral_congr_ae hP).trans (integral_zero _ _)

theorem ergodic_wild_fourier (μ : Measure DAlg) [hProb : IsProbabilityMeasure μ] [hErg : ErgodicSMul Rot DAlg μ]
    (hWild : μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0)
    {z : ComplexAlg} (hz : z≠0) :
    (∫ χ, cv χ z ∂μ)=0 := by
  obtain ⟨A,law,hD⟩ := rot_collect_factor μ hWild
  have hn : (0:ℝ)<‖(z:ℂ)‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  have hZz : factorSpectrum μ A z=0 := by
    have hM := rot_wild_radius_zero law hD (normAlg z) hn
    apply (rot_factor_radial law ?_).trans hM
    rw [coe_ri,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_of_nonneg (norm_nonneg (z:ℂ))).symm
  exact factorSpectrum_mean_zero A z hZz

end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate BigOperators
section
variable {G : Type*} [Field G]
noncomputable def weightedFourierEnergy (s : Finset G) {k : ℕ} (f : G → Fin k) (p : G → ℝ)
    (χ : AddChar G Circle) : ℝ :=
  ∑ r : Fin k, Complex.normSq (∑ x ∈ s, if f x=r then ((Real.sqrt (p x)):ℂ)*cv χ x else 0)
theorem weightedFourierEnergy_continuous (s : Finset G) {k : ℕ} (f : G → Fin k) (p : G → ℝ) :
    Continuous (weightedFourierEnergy s f p) := by
  classical
  apply continuous_finset_sum
  intro r _
  refine Complex.continuous_normSq.comp (continuous_finset_sum s (fun x _ => ?_))
  by_cases hx : f x=r
  · simp only [if_pos hx]
    exact Continuous.mul continuous_const (cv_cont x)
  · simpa only [if_neg hx] using (continuous_const : Continuous (fun _ : AddChar G Circle => (0:ℂ)))
theorem weightedFourierEnergy_coeff {G : Type*} [Field G] [Countable G] [DecidableEq G]
    (μ : Measure (AddChar G Circle)) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (hsep : ∀ t : G, t≠0 → ∃ χ : AddChar G Circle, (χ t:ℂ)≠1)
    (s : Finset G) {k : ℕ} (f : G → Fin k) (p : G → ℝ) (z : G) :
    (∫ χ, cv χ z * (weightedFourierEnergy s f p χ:ℂ) ∂μ) =
      ∑ x ∈ s, ∑ y ∈ s, if x+z=y ∧ f x=f y then ((Real.sqrt (p x)*Real.sqrt (p y):ℝ):ℂ) else 0 := by
  classical
  let c (r : Fin k) (x : G) : ℂ := if f x=r then ((Real.sqrt (p x)):ℂ) else 0
  have hc (r : Fin k) (x : G) : conj (c r x)=c r x := by
    by_cases h : f x=r <;> simp [c,h]
  have hE (χ : AddChar G Circle) :
      cv χ z*(weightedFourierEnergy s f p χ:ℂ) =
        ∑ r : Fin k, ∑ x ∈ s, ∑ y ∈ s, c r x*c r y*cv χ (x+z-y) := by
    simp only [weightedFourierEnergy,Complex.ofReal_sum,Finset.mul_sum,← Complex.mul_conj]
    apply Finset.sum_congr rfl
    intro r _
    have H (x : G) : (if f x=r then ((Real.sqrt (p x)):ℂ)*cv χ x else 0)=c r x*cv χ x := by
      by_cases h : f x=r <;> simp [c,h]
    simp only [H,_root_.map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,hc,cv_conj,
      sub_eq_add_neg,cv_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hI (r : Fin k) (x y : G) : Integrable (fun χ => c r x*c r y*cv χ (x+z-y)) μ :=
    ((cv_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hcoef (t : G) : (∫ χ, cv χ t ∂μ) = if t=0 then (1:ℂ) else 0 := by
    by_cases h : t=0
    · simp [h,cv]
    · obtain ⟨χ,hχ⟩ := hsep t h
      simpa [h,cv] using integral_eval_zero μ χ hχ
  simp_rw [hE,integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hI r x y))),
    integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hI _ x y)),
    integral_finsetSum _ (fun y _ => hI _ _ y),integral_const_mul,hcoef]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hz : x+z=y
  · simp only [sub_eq_zero.mpr hz,if_true,mul_one,true_and]
    by_cases hxy : f x=f y
    · rw [if_pos (And.intro hz hxy),Finset.sum_eq_single (f x)]
      · simp [c,hxy]
      · intro r hr hr'
        simp [c,Ne.symm hr']
      · simp
    · rw [if_neg (fun h => hxy h.2)]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : f x=r
      · simp [c,hr,show f y≠r from fun h => hxy (hr.trans h.symm)]
      · simp [c,hr]
  · simp [sub_ne_zero.mpr hz,hz]
end
end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate BigOperators
theorem weighted_color_measure {G : Type*} [Field G] [Countable G] [DecidableEq G]
    (lam : Measure (AddChar G Circle)) [IsMulLeftInvariant lam] [IsProbabilityMeasure lam]
    (hsep : ∀ t : G, t≠0 → ∃ χ : AddChar G Circle, (χ t:ℂ)≠1)
    (s : Finset G) {k : ℕ} (f : G → Fin k) (p : G → ℝ)
    (hp : ∀ x, 0≤p x) (hps : ∀ x ∉ s, p x=0) (hn : ∑ x∈s, p x=1) :
    ∃ ν : ProbabilityMeasure (AddChar G Circle), ∀ z : G,
      (∫ χ, cv χ z ∂(ν : Measure (AddChar G Circle))) =
        (↑(∑ x∈s, if f x=f (x+z) then Real.sqrt (p x)*Real.sqrt (p (x+z)) else 0):ℂ) := by
  let D (χ : AddChar G Circle) := weightedFourierEnergy s f p χ
  have hD (χ : AddChar G Circle) : 0≤D χ := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  let ν := lam.withDensity (fun χ => ENNReal.ofReal (D χ))
  have hm : Measurable D := (weightedFourierEnergy_continuous s f p).measurable
  have he (z : G) : (∫ χ, cv χ z ∂ν) = ∑ x∈s, ∑ y∈s,
      if x+z=y ∧ f x=f y then ((Real.sqrt (p x)*Real.sqrt (p y):ℝ):ℂ) else 0 := by
    change (∫ χ, cv χ z ∂lam.withDensity (fun χ => ENNReal.ofReal (D χ)))=_
    have hh := integral_withDensity_eq_integral_toReal_smul (μ:=lam)
      (f:=fun χ => ENNReal.ofReal (D χ)) (ENNReal.measurable_ofReal.comp hm)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun χ => cv χ z)
    rw [hh]
    have h := weightedFourierEnergy_coeff lam hsep s f p z
    refine (integral_congr_ae (ae_of_all _ (fun χ => ?_))).trans h
    rw [ENNReal.toReal_ofReal (hD χ),Complex.real_smul]
    exact mul_comm _ _
  have hx (z : G) :
      (∑ x∈s, ∑ y∈s, if x+z=y ∧ f x=f y then ((Real.sqrt (p x)*Real.sqrt (p y):ℝ):ℂ) else 0) =
      (↑(∑ x∈s, if f x=f (x+z) then Real.sqrt (p x)*Real.sqrt (p (x+z)) else 0):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hxs
    rw [Finset.sum_eq_single (x+z)]
    · by_cases hf : f x=f (x+z) <;> simp [hf]
    · intro y hy hyn
      simp [Ne.symm hyn]
    · intro hy
      simp [hps _ hy]
  have hνtwo : ν univ = ENNReal.ofReal (∫ χ, D χ ∂lam) := by
    change lam.withDensity (fun χ => ENNReal.ofReal (D χ)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [ofReal_integral_eq_lintegral_ofReal ((weightedFourierEnergy_continuous s f p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ hD)]
  have heD : (∫ χ, D χ ∂lam) = 1 := by
    have H := weightedFourierEnergy_coeff lam hsep s f p 0
    rw [hx] at H
    have H' : (∫ χ, (D χ:ℂ) ∂lam) = ((∑ x∈s, p x:ℝ):ℂ) := by
      simpa only [D,cv,AddChar.map_zero_eq_one,Circle.coe_one,one_mul,add_zero,if_pos rfl,if_true,
        ← pow_two,Real.sq_sqrt (hp _)] using H
    have h := congrArg Complex.re H'
    simpa [integral_complex_ofReal,hn] using h
  have hν : IsProbabilityMeasure ν := ⟨by rw [hνtwo,heD,ENNReal.ofReal_one]⟩
  exact ⟨⟨ν,hν⟩,fun z => (he z).trans (hx z)⟩
end D706
namespace D706
theorem hellinger_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ |a-b| := by
  have H (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y) :
    (x-y)^2 ≤ y^2-x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rcases le_total a b with hab|hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
    simpa [Real.sq_sqrt ha,Real.sq_sqrt hb] using
      H (Real.sqrt a) (Real.sqrt b) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hab)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab),← neg_sub,neg_sq]
    simpa [Real.sq_sqrt ha,Real.sq_sqrt hb] using
      H (Real.sqrt b) (Real.sqrt a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hab)
theorem weighted_covariance_hellinger {I : Type*} [Fintype I] (p q f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, p i=1)
    (hf : ∀ i, |f i| ≤ 1) :
    |(∑ i, f i * Real.sqrt (p i) * Real.sqrt (q i)) - ∑ i, f i * p i|^2 ≤
      ∑ i, |p i-q i| := by
  have he (i : I) : f i * Real.sqrt (p i) * Real.sqrt (q i)-f i*p i =
      (f i*Real.sqrt (p i))*(Real.sqrt (q i)-Real.sqrt (p i)) := by
    conv_lhs => arg 2; rw [← Real.sq_sqrt (hp i)]
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [he, sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => f i*Real.sqrt (p i)) (fun i => Real.sqrt (q i)-Real.sqrt (p i))).trans ?_
  have h1 : (∑ i, (f i*Real.sqrt (p i))^2) ≤ 1 := by
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow,Real.sq_sqrt (hp i)]
    have h' : (f i)^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    simpa using mul_le_mul_of_nonneg_right h' (hp i)
  have h2 : (∑ i, (Real.sqrt (q i)-Real.sqrt (p i))^2) ≤ ∑ i, |p i-q i| := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_sub_comm]
    exact hellinger_pointwise (hq i) (hp i)
  simpa using mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (show (0:ℝ)≤1 by norm_num)
end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate BigOperators Topology
theorem finite_empirical_color_measure {G I : Type*} [Field G] [Countable G] [DecidableEq G]
    [Fintype I] [Nonempty I]
    (lam : Measure (AddChar G Circle)) [IsMulLeftInvariant lam] [IsProbabilityMeasure lam]
    (hsep : ∀ t : G, t≠0 → ∃ χ : AddChar G Circle, (χ t:ℂ)≠1)
    {k : ℕ} (f : G → Fin k) (u : I→G) :
    ∃ ν : ProbabilityMeasure (AddChar G Circle), 
      (∀ z : G, (∀ x, f x≠f (x+z)) → (∫ χ, cv χ z ∂(ν : Measure (AddChar G Circle)))=0) ∧
      (∀ (z : G) (R : ℝ), (∀ g : G→ℝ, (∀ x, ‖g x‖≤1) →
        ‖hAvg (fun i => g (-z+u i)) - hAvg (fun i => g (u i))‖≤R) →
        ‖(∫ χ, cv χ z ∂(ν : Measure (AddChar G Circle))) -
          (↑(hAvg (fun i => if f (u i)=f (u i+z) then (1:ℝ) else 0)):ℂ)‖^2≤R) := by
  let s := Finset.univ.image u
  let p := empWeight u
  have hp := emp_nonneg u
  have hU (i : I) : u i∈s := Finset.mem_image_of_mem u (Finset.mem_univ _)
  have hps (x : G) (hx : x∉s) : p x=0 := by
    have H (i : I) : u i≠x := fun h => hx (h ▸ hU i)
    simp [p,empWeight,H,hAvg]
  have hpn : ∑ x∈s, p x=1 := by
    simpa [p,hAvg_const] using emp_weighted_sum u s hU (fun _ => (1:ℝ))
  obtain ⟨ν,hν⟩ := weighted_color_measure lam hsep s f p hp hps hpn
  refine ⟨ν,?_,?_⟩
  · intro z hz
    simp [hν z,hz]
  · intro z R h
    let B (x : G) : ℝ := if f x=f (x+z) then 1 else 0
    let v := s ∪ (s.image (fun x => x-z))
    have hz (i : I) : u i∈v ∧ u i-z∈v :=
      ⟨Finset.mem_union_left _ (hU i),Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hU i))⟩
    have hBs (x) : |B x|≤1 := by dsimp [B]; split <;> norm_num
    have H := weighted_covariance_hellinger (I:=s) (fun x => p x) (fun x => p (x+z)) (fun x => B x)
      (fun x => hp x) (fun x => hp (x+z)) (by simpa only [Finset.sum_coe_sort] using hpn) (fun x=>hBs x)
    have hCov : hAvg (fun i => B (u i)) = ∑ x∈s, B x*p x := by
      simpa only [p,mul_comm] using (emp_weighted_sum u s hU B).symm
    rw [hν z,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    change |(∑ x∈s, (if f x=f (x+z) then Real.sqrt (p x)*Real.sqrt (p (x+z)) else 0)) -
          hAvg (fun i => B (u i))|^2≤R
    rw [hCov]
    have hE (x : G) : (if f x=f (x+z) then Real.sqrt (p x)*Real.sqrt (p (x+z)) else 0) =
        B x*Real.sqrt (p x)*Real.sqrt (p (x+z)) := by
      by_cases h : f x=f (x+z) <;> simp [B,h]
    simp_rw [hE]
    have H' : |(∑ x∈s, B x*Real.sqrt (p x)*Real.sqrt (p (x+z))) -
        ∑ x∈s, B x*p x|^2 ≤ ∑ x∈s, |p x-p (x+z)| := by
      rw [← Finset.sum_coe_sort s (fun x => B x*Real.sqrt (p x)*Real.sqrt (p (x+z))),
        ← Finset.sum_coe_sort s (fun x => B x*p x),
        ← Finset.sum_coe_sort s (fun x => |p x-p (x+z)|)]
      exact H
    exact H'.trans ((Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => abs_nonneg _)).trans
      ((by simpa [p,abs_sub_comm] using emp_variation_of_uniform u z v hz R h) :
        (∑ x∈v, |p x-p (x+z)|)≤R))
end D706
namespace D706
theorem weak_cluster_probability {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    ∃ (ρ : ProbabilityMeasure X) (F : Ultrafilter ℕ), (↑F : Filter ℕ) ≤ atTop ∧
      ∀ f : C(X,ℂ), Tendsto (fun n => ∫ x, f x ∂(μ n : Measure X)) F (𝓝 (∫ x, f x ∂(ρ : Measure X))) := by
  obtain ⟨ρ,hρ⟩ := exists_clusterPt_of_compactSpace (Filter.map μ atTop)
  obtain ⟨F,hF,h⟩ := mapClusterPt_iff_ultrafilter.mp hρ
  refine ⟨ρ,F,hF,?_⟩
  intro f
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact f)
end D706
namespace D706
theorem finite_colors_collision {I : Type*} [Fintype I] [Nonempty I] {k : ℕ} (hk : 0<k)
    (c : I → Fin k) :
    (1:ℝ)/k ≤ ((∑ i : I, ∑ j : I, if c i=c j then (1:ℝ) else 0)/(Fintype.card I:ℝ)^2) := by
  classical
  let C (r : Fin k) := Finset.univ.filter (fun i : I => c i=r)
  have hc : ∑ r : Fin k, (C r).card = Fintype.card I := by
    simpa [C] using (Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin k))) (f:=c) (by simp)).symm
  have hcR : ∑ r : Fin k, ((C r).card:ℝ) = Fintype.card I := by exact_mod_cast hc
  have HH := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun r : Fin k => ((C r).card:ℝ))
  rw [hcR,Finset.card_univ,Fintype.card_fin] at HH
  let P (p : I×I) := c p.1=c p.2
  let D := Finset.univ.filter P
  have HD (r : Fin k) : D.filter (fun p => c p.1=r) = C r ×ˢ C r := by
    ext p
    simp only [D,C,P,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
    exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩
  have hD : D.card = ∑ r : Fin k, (C r).card^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s:=D) (t:=Finset.univ) (f:=fun p => c p.1) (by simp)]
    simp_rw [HD,Finset.card_product,pow_two]
  have hDR : (D.card:ℝ) = ∑ r : Fin k, ((C r).card:ℝ)^2 := by exact_mod_cast hD
  have he : (D.card:ℝ) = ∑ i : I, ∑ j : I, if c i=c j then (1:ℝ) else 0 := by
    simp only [D,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,P]
    rw [Fintype.sum_prod_type]
  rw [← hDR] at HH
  rw [← he]
  have hI : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  apply (le_div_iff₀ (sq_pos_of_pos hI)).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hk').mpr (by simpa [mul_comm] using HH)
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal ComplexConjugate BigOperators Topology
theorem finite_character_energy_test {G I : Type*} [Field G] [Fintype I] [Nonempty I]
    (μ : Measure (AddChar G Circle)) [IsFiniteMeasure μ] (a : I→G) :
    (∫ χ, ‖hAvg (fun i => cv χ (a i))‖^2 ∂μ) =
      hAvg (fun i => hAvg (fun j => (∫ χ, cv χ (a i-a j) ∂μ).re)) := by
  let c : ℝ := ((Fintype.card I:ℝ)⁻¹)
  have he (χ : AddChar G Circle) :
      ‖hAvg (fun i => cv χ (a i))‖^2 =
        c*(c*(∑ i, ∑ j, (cv χ (a i-a j)).re)) := by
    have H : (∑ i, ∑ j, cv χ (a i-a j)) =
        (∑ i, cv χ (a i)) * conj (∑ j, cv χ (a j)) := by
      simp only [_root_.map_sum, Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg,cv_add,cv_conj]
      rw [Finset.sum_comm]
    have HH := congrArg Complex.re H
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at HH
    simp only [Complex.re_sum] at HH
    rw [HH,hAvg,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
    dsimp only [c]
    ring
  simp_rw [he,integral_const_mul]
  have hi (i j : I) : Integrable (fun χ => (cv χ (a i-a j)).re) μ :=
    (Complex.continuous_re.comp (cv_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  have H (i j : I) : (∫ χ, (cv χ (a i-a j)).re ∂μ)=(∫ χ, cv χ (a i-a j) ∂μ).re :=
    integral_re ((cv_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [H]
  simp only [hAvg,smul_eq_mul,← Finset.mul_sum,c]
theorem finite_shift_collision_at_least {G I J : Type*} [AddCommGroup G]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {k : ℕ} (hk : 0<k)
    (f : G→Fin k) (s : I→G) (a : J→G) :
    (1:ℝ)/k ≤ hAvg (fun i => hAvg (fun j => hAvg (fun z =>
      if f (s z+a i)=f (s z+a j) then (1:ℝ) else 0))) := by
  have H (z : I) : (1:ℝ)/k ≤ hAvg (fun i => hAvg (fun j =>
      if f (s z+a i)=f (s z+a j) then (1:ℝ) else 0)) := by
    have H := finite_colors_collision hk (fun i : J => f (s z+a i))
    simpa [hAvg,smul_eq_mul,← Finset.mul_sum,div_eq_mul_inv,pow_two, mul_assoc,mul_left_comm,mul_comm,
      mul_inv_rev] using H
  have h := hAvg_real_mono H
  rw [hAvg_const] at h
  let B (i j : J) (z : I) : ℝ := if f (s z+a i)=f (s z+a j) then 1 else 0
  change _ ≤ hAvg (fun i => hAvg (fun j => hAvg (B i j)))
  have he (i : J) : hAvg (fun j => hAvg (B i j)) = hAvg (fun z => hAvg (fun j => B i j z)) :=
    hAvg_comm (B i)
  simp_rw [he]
  rw [hAvg_comm (fun i z => hAvg (fun j => B i j z))]
  exact h
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal ComplexConjugate BigOperators Topology
theorem finite_average_atom_law {G : Type} [Field G]
    (m : ℕ → ℕ) (u : ∀ n : ℕ, Fin (m n+1) → G)
    (hu : ∀ (f : G→ℂ) (C : ℝ), (∀ x, ‖f x‖≤C) → ∀ g : G,
      Tendsto (fun n => hAvg (fun i => f (g+u n i))-hAvg (fun i => f (u n i))) atTop (𝓝 0))
    (μ : Measure (AddChar G Circle)) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ χ, ‖hAvg (fun i => cv χ (u n i))‖^2 ∂μ) atTop (𝓝 (μ.real {0})) := by
  let f (n : ℕ) (χ : AddChar G Circle) := ‖hAvg (fun i => cv χ (u n i))‖^2
  let D := AddChar G Circle
  let g := ({0} : Set D).indicator (fun _ => (1:ℝ))
  have hg : ∫ χ, g χ ∂μ = μ.real {0} := by
    rw [integral_indicator (measurableSet_singleton _)]
    simp [measureReal_def]
  rw [← hg]
  apply tendsto_integral_of_dominated_convergence (bound:=fun _ => (1:ℝ))
  · intro n
    exact (((continuous_finset_sum _ (fun i _ => cv_cont (u n i))).const_smul
      ((Fintype.card (Fin (m n+1)):ℝ)⁻¹)).norm.pow _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun χ => by
      change ‖f n χ‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hAvg_norm_le (fun i => (Circle.norm_coe _).le)) 2).trans_eq ?_
      norm_num)
  · refine ae_of_all _ (fun χ => ?_)
    change Tendsto (fun n => f n χ) atTop (𝓝 (g χ))
    by_cases h : χ=0
    · subst χ
      simp only [f,g,cv,AddChar.zero_apply,Circle.coe_one,hAvg_const,norm_one,one_pow,Set.indicator_of_mem (by simp : (0:D)∈({0}:Set D))]
      exact tendsto_const_nhds
    · have hnc : χ ∉ ({0}:Set D) := by simpa using h
      rw [show g χ=0 from Set.indicator_of_notMem hnc _]
      have he : ∃ q : G, cv χ q≠1 := by
        by_contra! hχ
        apply h
        apply DFunLike.ext
        intro q
        apply Subtype.ext
        exact hχ q
      obtain ⟨q,hq⟩ := he
      have H := hu (cv χ) 1 (fun _ => (Circle.norm_coe _).le) q
      have hEq (n : ℕ) :
          hAvg (fun i => cv χ (q+u n i))-hAvg (fun i => cv χ (u n i)) =
          (cv χ q-1)*hAvg (fun i => cv χ (u n i)) := by
        simp_rw [cv_add]
        simp only [hAvg,← Finset.mul_sum,Complex.real_smul]
        ring
      simp_rw [hEq] at H
      have T := H.const_mul (cv χ q-1)⁻¹
      simp only [← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hq),one_mul,mul_zero] at T
      simpa [f] using T.norm.pow 2
end D706
namespace D706
theorem measure_restrict_inv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T : X → X} (hT : MeasurePreserving T μ μ) {S : Set X} (hS : MeasurableSet S)
    (hpre : T ⁻¹' S =ᵐ[μ] S) :
    (μ.restrict S).map T=μ.restrict S := by
  calc
    (μ.restrict S).map T = (μ.restrict (T ⁻¹' S)).map T := congrArg (Measure.map T) (Measure.restrict_congr_set hpre).symm
    _ = _ := by rw [← Measure.restrict_map hT.measurable hS,hT.map_eq]
noncomputable def restrict_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : Set X) (hS : MeasurableSet S) (hpos : μ S ≠ 0) :
    ProbabilityMeasure X :=
  ⟨(μ S)⁻¹ • μ.restrict S, ⟨by
    simp [Measure.smul_apply,Measure.restrict_apply,ENNReal.inv_mul_cancel hpos (measure_ne_top μ S)]⟩⟩
noncomputable def prob_tests {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : BoundedContinuousFunction X ℝ) : ℝ := ∫ x, f x ∂(μ : Measure X)
theorem prob_tests_injective {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] : Function.Injective (prob_tests (X:=X)) := by
  intro μ ν h
  apply Subtype.ext
  exact congrArg FiniteMeasure.toMeasure (FiniteMeasure.ext_of_forall_integral_eq (μ:=μ.toFiniteMeasure) (ν:=ν.toFiniteMeasure) (fun f => congrFun h f))
theorem invariant_ergodic_min_test {X G : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [SMul G X] (hT : ∀ g : G, Continuous (fun x : X => g • x))
    (ν : ProbabilityMeasure X) (hν : ∀ g : G, (ν : Measure X).map (fun x => g • x)=ν)
    (f : BoundedContinuousFunction X ℝ) :
    ∃ μ : ProbabilityMeasure X, ErgodicSMul G X (μ : Measure X) ∧ prob_tests μ f ≤ prob_tests ν f := by
  let K := {μ : ProbabilityMeasure X | ∀ g : G, (μ : Measure X).map (fun x => g • x)=μ}
  have hK : IsClosed K := by
    have HE : K = ⋂ g : G, {μ : ProbabilityMeasure X | ProbabilityMeasure.map μ (hT g).measurable.aemeasurable=μ} := by
      ext μ
      simp only [K,Set.mem_iInter,Set.mem_setOf_eq]
      apply forall_congr'
      intro g
      exact ⟨fun hg => Subtype.ext hg,fun hg => congrArg (fun t : ProbabilityMeasure X => (t : Measure X)) hg⟩
    rw [HE]
    exact isClosed_iInter (fun g : G => isClosed_eq (ProbabilityMeasure.continuous_map (hT g)) continuous_id)
  have hc : Continuous (prob_tests (X:=X)) := continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  let A := prob_tests '' K
  have hA : IsCompact A := hK.isCompact.image hc
  have hνA : prob_tests ν ∈ A := ⟨ν,hν,rfl⟩
  let L : ((BoundedContinuousFunction X ℝ) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj f
  obtain ⟨y,hy,hym⟩ := hA.exists_isMinOn ⟨_,hνA⟩ L.continuous.continuousOn
  let S := {x ∈ A | L x = L y}
  have hS : IsCompact S := hA.inter_right (isClosed_eq L.continuous continuous_const)
  obtain ⟨p,hp⟩ := hS.extremePoints_nonempty ⟨y,hy,rfl⟩
  have hp' := (mem_extremePoints_iff_left.mp hp)
  obtain ⟨μ,hμ,rfl⟩ := hp'.1.1
  let M := (μ : Measure X)
  letI : SMulInvariantMeasure G X M :=
    ⟨fun g E hE => by rw [← Measure.map_apply (hT g).measurable hE, hμ g]⟩
  refine ⟨μ,⟨fun {E} hE hInv => ?_⟩,?_⟩
  · have h0or : M E = 0 ∨ M Eᶜ = 0 := by
      by_contra! hne
      let p := restrict_prob M E hE hne.1
      let q := restrict_prob M Eᶜ hE.compl hne.2
      have hpK : p ∈ K := by
        intro g
        have hPres : MeasurePreserving (fun x : X => g • x) M M := ⟨(hT g).measurable,hμ g⟩
        change (((M E)⁻¹ • M.restrict E).map _) = ((M E)⁻¹ • M.restrict E)
        rw [Measure.map_smul,measure_restrict_inv M hPres hE (hInv g)]
      have hqK : q ∈ K := by
        intro g
        have hPres : MeasurePreserving (fun x : X => g • x) M M := ⟨(hT g).measurable,hμ g⟩
        change (((M Eᶜ)⁻¹ • M.restrict Eᶜ).map _) = ((M Eᶜ)⁻¹ • M.restrict Eᶜ)
        rw [Measure.map_smul,measure_restrict_inv M hPres hE.compl ((hInv g).mono (fun x hx => propext ((Iff.not (Iff.of_eq hx)))))]
      have hM : M = M E • (p : Measure X) + M Eᶜ • (q : Measure X) := by
        change M = M E • ((M E)⁻¹ • M.restrict E) + M Eᶜ • ((M Eᶜ)⁻¹ • M.restrict Eᶜ)
        rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hne.1 (measure_ne_top _ _),
          ENNReal.mul_inv_cancel hne.2 (measure_ne_top _ _),one_smul,one_smul,Measure.restrict_add_restrict_compl hE]
      let a := (M E).toReal
      let b := (M Eᶜ).toReal
      have ha : 0<a := ENNReal.toReal_pos hne.1 (measure_ne_top _ _)
      have hb : 0<b := ENNReal.toReal_pos hne.2 (measure_ne_top _ _)
      have hab : a+b=1 := by
        dsimp [a,b]
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hE,measure_univ]
        rfl
      have he : a • prob_tests p + b • prob_tests q = prob_tests μ := by
        funext g
        change a * (∫ x, g x ∂(p : Measure X)) + b * (∫ x, g x ∂(q : Measure X)) = ∫ x, g x ∂M
        conv_rhs => rw [hM]
        rw [integral_add_measure ((g.integrable (μ:=(p : Measure X))).smul_measure (measure_ne_top M E))
          ((g.integrable (μ:=(q : Measure X))).smul_measure (measure_ne_top M Eᶜ)),integral_smul_measure,integral_smul_measure]
        rfl
      have hpA : prob_tests p ∈ A := ⟨p,hpK,rfl⟩
      have hqA : prob_tests q ∈ A := ⟨q,hqK,rfl⟩
      have hpmin : L y ≤ L (prob_tests p) := hym hpA
      have hqmin : L y ≤ L (prob_tests q) := hym hqA
      have hxy : L (prob_tests μ) = L y := hp'.1.2
      have hxy' : a * L (prob_tests p) + b * L (prob_tests q) = L y := by
        rw [← hxy,← he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      have hbal : a*(L (prob_tests p)-L y)+b*(L (prob_tests q)-L y)=0 := by
        rw [mul_sub,mul_sub]
        calc
          _ = a*L (prob_tests p) + b*L (prob_tests q) - (a+b)*L y := by ring
          _ = 0 := by rw [hab,hxy']; ring
      have hsep := (add_eq_zero_iff_of_nonneg
        (mul_nonneg ha.le (sub_nonneg.mpr hpmin)) (mul_nonneg hb.le (sub_nonneg.mpr hqmin))).mp hbal
      have hpS : prob_tests p ∈ S := ⟨hpA,sub_eq_zero.mp ((mul_eq_zero.mp hsep.1).resolve_left ha.ne')⟩
      have hqS : prob_tests q ∈ S := ⟨hqA,sub_eq_zero.mp ((mul_eq_zero.mp hsep.2).resolve_left hb.ne')⟩
      have hep : p = μ := prob_tests_injective (hp'.2 _ hpS _ hqS ⟨a,b,ha,hb,hab,he⟩)
      have hz : (p : Measure X) Eᶜ=0 := by
        change ((M E)⁻¹ • M.restrict E) Eᶜ=0
        rw [Measure.smul_apply,Measure.restrict_apply hE.compl,Set.compl_inter_self,measure_empty,smul_zero]
      exact hne.2 (by simpa [hep] using hz)
    rcases h0or with h0 | h0
    · exact eventuallyConst_set'.2 (Or.inl (ae_eq_empty.mpr h0))
    · exact eventuallyConst_set'.2 (Or.inr (ae_eq_univ.mpr h0))
  · change L (prob_tests μ) ≤ L (prob_tests ν)
    rw [hp'.1.2]
    exact hym hνA
end D706
namespace D706
open MeasureTheory Set Filter
open scoped ENNReal Topology
theorem invariant_test_atom_bound {X G : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [SMul G X] (hT : ∀ g : G, Continuous (fun x : X => g • x))
    (ν : ProbabilityMeasure X) (hν : ∀ g : G, (ν : Measure X).map (fun x => g • x)=ν)
    (x₀ : X) (hFix : ∀ g : G, (fun x : X => g • x) ⁻¹' {x₀}={x₀})
    (f : BoundedContinuousFunction X ℝ)
    (hErg : ∀ μ : ProbabilityMeasure X, ErgodicSMul G X (μ : Measure X) → 0≤prob_tests μ f) :
    (ν : Measure X).real {x₀} * f x₀ ≤ prob_tests ν f := by
  let μ : Measure X := ν
  let S : Set X := {x₀}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hC : 0 ≤ ∫ x in Sᶜ, f x ∂μ := by
    by_cases h : μ Sᶜ=0
    · have h' : μ.restrict Sᶜ=0 := Measure.restrict_eq_zero.mpr h
      rw [h',integral_zero_measure]
    · let q := restrict_prob μ Sᶜ hS.compl h
      have hq (g : G) : (q : Measure X).map (fun x => g • x)=q := by
        have hPres : MeasurePreserving (fun x : X => g • x) μ μ := ⟨(hT g).measurable,hν g⟩
        have hSg : (fun x : X => g • x) ⁻¹' Sᶜ = Sᶜ := by
          rw [preimage_compl,hFix g]
        change (((μ Sᶜ)⁻¹ • μ.restrict Sᶜ).map _) = ((μ Sᶜ)⁻¹ • μ.restrict Sᶜ)
        rw [Measure.map_smul,measure_restrict_inv μ hPres hS.compl (by rw [hSg]; exact Filter.EventuallyEq.rfl)]
      obtain ⟨p,hp,hpq⟩ := invariant_ergodic_min_test hT q hq f
      have h0 := (hErg p hp).trans hpq
      change 0 ≤ ∫ x, f x ∂((μ Sᶜ)⁻¹ • μ.restrict Sᶜ) at h0
      rw [integral_smul_measure,smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_right h0 (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
        (ENNReal.inv_ne_top.mpr h))
  change μ.real S * f x₀ ≤ ∫ x, f x ∂μ
  have he := integral_add_measure (f.integrable (μ:=μ.restrict S))
    (f.integrable (μ:=μ.restrict Sᶜ))
  rw [Measure.restrict_add_restrict_compl hS] at he
  rw [he,show (∫ x in S, f x ∂μ) = μ.real S * f x₀ by simp [S,measureReal_def]]
  exact le_add_of_nonneg_right hC
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal ComplexConjugate BigOperators Topology
theorem finite_color_weak_spectrum {G : Type} [Field G] [Countable G] [DecidableEq G]
    (lam : Measure (AddChar G Circle)) [IsMulLeftInvariant lam] [IsProbabilityMeasure lam]
    (hsep : ∀ t : G, t≠0 → ∃ χ : AddChar G Circle, (χ t:ℂ)≠1)
    {k : ℕ} (hk : 0<k) (c : G→Fin k) :
    ∃ ν : ProbabilityMeasure (AddChar G Circle),
      (∀ z, (∀ x, c x≠c (x+z)) → (∫ χ, cv χ z ∂(ν : Measure (AddChar G Circle)))=0) ∧
      (1:ℝ)/k ≤ (ν : Measure (AddChar G Circle)).real {0} := by
  obtain ⟨m,u,hu⟩ := exists_uniform_bounded_box_error (G:=G)
  have H (n : ℕ) := finite_empirical_color_measure lam hsep c (u n)
  choose ν hν hApp using H
  obtain ⟨μ,F,hF,hμ⟩ := weak_cluster_probability ν
  let D := AddChar G Circle
  refine ⟨μ,?_,?_⟩
  · intro z hz
    have H := hμ (⟨fun χ : D => cv χ z,cv_cont z⟩ : C(D,ℂ))
    simp only [ContinuousMap.coe_mk,hν _ _ hz] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  · have hU (f : G→ℂ) (C : ℝ) (hf : ∀ x, ‖f x‖≤C) (g : G) :
        Tendsto (fun n => hAvg (fun i => f (g+u n i))-hAvg (fun i => f (u n i))) atTop (𝓝 0) :=
      by simpa only [add_zero,AddMonoidHom.id_apply] using
        asymptotic_after_shift_pow m u hu (fun _=>0) (AddMonoidHom.id G) Function.surjective_id f C hf g
    have hAtom := finite_average_atom_law m u hU (μ : Measure D)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hAtom
    refine Filter.Eventually.of_forall (fun n => ?_)
    let a := u n
    let T (χ : D) : ℝ := ‖hAvg (fun i => cv χ (a i))‖^2
    have hTc : Continuous (fun χ => (T χ:ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_finset_sum _ (fun i _ => cv_cont (a i))).const_smul
        ((Fintype.card (Fin (m n+1)):ℝ)⁻¹)).norm.pow _)
    have hWeak := hμ (⟨fun χ => (T χ:ℂ), hTc⟩ : C(D,ℂ))
    have hWr := Complex.continuous_re.continuousAt.tendsto.comp hWeak
    change Tendsto (fun l => (∫ χ, (T χ:ℂ) ∂(ν l : Measure D)).re) F
      (𝓝 ((∫ χ, (T χ:ℂ) ∂(μ : Measure D)).re)) at hWr
    simp_rw [integral_complex_ofReal,Complex.ofReal_re] at hWr
    change (1:ℝ)/k ≤ ∫ χ, T χ ∂(μ : Measure D)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let δ := ε/2
    have hd : 0<δ := by dsimp [δ]; positivity
    have hRate : Tendsto (fun l : ℕ => (2:ℝ)/(l+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def,Nat.cast_succ] using
        (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
    let I := Fin (m n+1)
    let g (i j : I) (x : G) : ℝ := if c x=c (x+(a i-a j)) then 1 else 0
    have he (i j : I) : ∀ᶠ l in atTop,
        hAvg (fun z => if c (u l z+a i)=c (u l z+a j) then (1:ℝ) else 0)-ε ≤
          (∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)).re := by
      filter_upwards [hu (-(a i-a j)),hu (a j),
        (tendsto_order.mp hRate).2 (δ^2) (by positivity),
        (tendsto_order.mp hRate).2 δ hd] with l hA hB hR hR'
      have hU' := hApp l (a i-a j) (2/(l+1)) (fun f hf => by simpa only [mul_one] using hA f 1 hf)
      have hCmp := (lt_of_le_of_lt hU' hR)
      have hN : ‖(∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)) -
          (↑(hAvg (fun z => g i j (u l z))):ℂ)‖<δ := by
        exact lt_of_not_ge (fun h => (not_le_of_gt hCmp) (pow_le_pow_left₀ hd.le h _))
      have hNr : |(∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)).re-
          hAvg (fun z => g i j (u l z))|≤δ := by
        have H := (Complex.abs_re_le_norm ((∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)) -
          (↑(hAvg (fun z => g i j (u l z))):ℂ))).trans hN.le
        simpa [Complex.sub_re,Complex.ofReal_re] using H
      have hS := hB (g i j) 1 (fun x => by dsimp [g]; split <;> norm_num)
      have hShift : |hAvg (fun z => if c (u l z+a i)=c (u l z+a j) then (1:ℝ) else 0) -
          hAvg (fun z => g i j (u l z))|≤δ := by
        have hf (z : Fin (m l+1)) : g i j (a j+u l z) =
            if c (u l z+a i)=c (u l z+a j) then (1:ℝ) else 0 := by
          have H : a j+u l z+(a i-a j)=u l z+a i := by abel
          simp [g,H,eq_comm,add_comm]
        simp only [mul_one,Real.norm_eq_abs,hf] at hS
        exact hS.trans hR'.le
      have H₁ := (abs_le.mp hNr).1
      have H₂ := (abs_le.mp hShift).2
      dsimp [δ] at H₁ H₂
      linarith
    have hall : ∀ᶠ l in atTop, ∀ i j : I,
        hAvg (fun z => if c (u l z+a i)=c (u l z+a j) then (1:ℝ) else 0)-ε ≤
          (∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)).re :=
      Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
    have hE : ∀ᶠ l in atTop, (1:ℝ)/k - ε ≤ ∫ χ, T χ ∂(ν l : Measure D) := by
      filter_upwards [hall] with l hl
      rw [show (∫ χ, T χ ∂(ν l : Measure D)) =
          hAvg (fun i => hAvg (fun j => (∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)).re)) from
            finite_character_energy_test _ _]
      let B (i j : I) : ℝ := hAvg (fun z => if c (u l z+a i)=c (u l z+a j) then (1:ℝ) else 0)
      let C (i j : I) : ℝ := (∫ χ, cv χ (a i-a j) ∂(ν l : Measure D)).re
      have hconst {J : Type} [Fintype J] [Nonempty J] (v : J→ℝ) :
          hAvg (fun j => v j-ε)=hAvg v-ε := by
        simpa only [one_mul,sub_eq_add_neg] using (hAvg_real_affine 1 (-ε) v)
      have h₁ (i : I) : hAvg (B i)-ε≤hAvg (C i) := by
        rw [← hconst]
        exact hAvg_real_mono (hl i)
      have h₂ : hAvg (fun i => hAvg (B i))-ε≤hAvg (fun i => hAvg (C i)) := by
        rw [← hconst]
        exact hAvg_real_mono h₁
      exact (sub_le_sub_right (finite_shift_collision_at_least hk c (u l) a) _).trans h₂
    have hu := le_of_tendsto_of_tendsto tendsto_const_nhds hWr (hF hE)
    linarith
end D706
namespace D706
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology ComplexConjugate
theorem invariant_group_average {X G : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] [AddCommGroup G] [Countable G]
    (T : G→X→X) (hT : ∀ a, Continuous (T a)) (hTa : ∀ a b, T (a+b)=T a ∘ T b)
    (ν : ProbabilityMeasure X) {S : Set X} (hS : IsClosed S)
    (hST : ∀ a, T a ⁻¹' S=S)
    {I : Type} (f : I→C(X,ℂ)) (hν : ∀ a i, ∫ x, f i (T a x) ∂(ν : Measure X)=0) :
    ∃ μ : ProbabilityMeasure X,
      (∀ a, (μ : Measure X).map (T a)=μ) ∧
      (ν : Measure X).real S ≤ (μ : Measure X).real S ∧
      (∀ i, ∫ x, f i x ∂(μ : Measure X)=0) := by
  obtain ⟨m,u,hu⟩ := exists_uniform_asymptotic_average (G:=G)
  let c (n : ℕ) : ℝ≥0∞ := (Fintype.card (Fin (m n+1)):ℝ≥0∞)⁻¹
  let P (n : ℕ) (i : Fin (m n+1)) := (ν : Measure X).map (T (u n i))
  have hP (n : ℕ) (i : Fin (m n+1)) : IsProbabilityMeasure (P n i) :=
    isProbabilityMeasure_map ((hT _).measurable.aemeasurable)
  let q (n : ℕ) : Measure X := c n • ∑ i, P n i
  have hq (n : ℕ) : IsProbabilityMeasure (q n) := ⟨by
    simp only [q,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    have H (i : Fin (m n+1)) : P n i univ=1 := (hP n i).measure_univ
    simp_rw [H,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,c]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩
  let Q (n : ℕ) : ProbabilityMeasure X := ⟨q n,hq n⟩
  obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map Q atTop)
  obtain ⟨F,hF,hμ⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have wt (g : C(X,ℂ)) :
      Tendsto (fun n => ∫ x, g x ∂q n) F (𝓝 (∫ x, g x ∂(μ : Measure X))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
      (BoundedContinuousFunction.mkOfCompact g)
  have he (g : C(X,ℂ)) (n : ℕ) : (∫ x, g x ∂q n) =
      hAvg (fun i => ∫ x, g (T (u n i) x) ∂(ν : Measure X)) := by
    change (∫ x, g x ∂(c n • ∑ i, P n i))=_
    have hI (i : Fin (m n+1)) : Integrable g (P n i) := by
      letI := hP n i
      exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => hI i)]
    have hi (i : Fin (m n+1)) : (∫ x, g x ∂P n i) = ∫ x, g (T (u n i) x) ∂(ν : Measure X) :=
      integral_map (hT _).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
    simp only [hAvg,c,ENNReal.toReal_inv,ENNReal.toReal_natCast,hi]
  refine ⟨μ,?_,?_,?_⟩
  · intro a
    have H (g : C(X,ℂ)) : (∫ x, g (T a x) ∂(μ : Measure X))=∫ x, g x ∂(μ : Measure X) := by
      let g' : C(X,ℂ) := g.comp ⟨T a,hT a⟩
      have h := (wt g').sub (wt g)
      let w (a : G) := ∫ x, g (T a x) ∂(ν : Measure X)
      obtain ⟨C,hC⟩ := (isCompact_range g.continuous).isBounded.exists_norm_le
      have hB (a : G) : ‖w a‖≤C := (norm_integral_le_integral_norm _).trans (by
        have hI := integral_mono_of_nonneg (μ:=(ν : Measure X)) (ae_of_all _ (fun x => norm_nonneg _))
          (integrable_const C) (ae_of_all _ (fun x => hC _ ⟨T a x,rfl⟩))
        simpa [w] using hI)
      have H' := (hu w C hB a).mono_left hF
      have hEq (n : ℕ) (i : Fin (m n+1)) :
          (∫ x, g' (T (u n i) x) ∂(ν : Measure X))=w (a+u n i) := by
        dsimp only [g',w,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
        rw [hTa,Function.comp_def]
      simp_rw [he,hEq] at h
      have E := tendsto_nhds_unique h H'
      exact sub_eq_zero.mp E
    let V : ProbabilityMeasure X := ProbabilityMeasure.map μ (hT a).measurable.aemeasurable
    have H' (g : BoundedContinuousFunction X ℝ) : prob_tests V g=prob_tests μ g := by
      let g' : C(X,ℂ) := ⟨fun x => (g x:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
      have hEg := congrArg Complex.re (H g')
      change (∫ x, (g (T a x):ℂ) ∂(μ : Measure X)).re=(∫ x, (g x:ℂ) ∂(μ : Measure X)).re at hEg
      simp only [integral_complex_ofReal,Complex.ofReal_re] at hEg
      change ∫ x, g x ∂(Measure.map (T a) (μ : Measure X)) = _
      rw [integral_map (hT a).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
      exact hEg
    exact congrArg (fun P : ProbabilityMeasure X => (P : Measure X)) (prob_tests_injective (funext H'))
  · have hqS (n : ℕ) : q n S=(ν : Measure X) S := by
      have hE (i : Fin (m n+1)) : P n i S=(ν : Measure X) S := by
        change ((ν : Measure X).map (T (u n i))) S=_
        rw [Measure.map_apply (hT _).measurable hS.measurableSet,hST]
      simp only [q,Measure.smul_apply,Measure.finsetSum_apply,hE,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,c,smul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel (by positivity : (Fintype.card (Fin (m n+1)):ℝ≥0∞)≠0)
          (by simp),one_mul]
    have H := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hS
    change ((F : Filter ℕ).limsup fun n => q n S)≤(μ : Measure X) S at H
    simp only [hqS,limsup_const] at H
    exact ENNReal.toReal_mono (measure_ne_top (μ : Measure X) S) H
  · intro i
    have H := wt (f i)
    simp only [he,hν,hAvg_const] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
end D706
namespace D706
open Filter MeasureTheory
open scoped ENat Classical
abbrev E := EuclideanSpace ℝ (Fin 2)
def Legal (A : Finset ℝ) {k : ℕ} (c : E → Fin k) :=
  ∀ x y, dist x y ∈ A → c x ≠ c y
def Col (A : Finset ℝ) (k : ℕ) :=
  ∀ P : Finset E, (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set E)).chromaticNumber ≤ (k : ℕ∞)
lemma compact {k : ℕ} (hk : 0 < k) {A : Finset ℝ} (ha : ∀ a ∈ A, 0 < a) (hc : Col A k) :
    ∃ c : E → Fin k, Legal A c := by
  let F : Finset E → Set (E → Fin k) := fun P =>
    {c | ∀ x ∈ P, ∀ y ∈ P, dist x y ∈ A → c x ≠ c y}
  have cl (P : Finset E) : IsClosed (F P) := by
    simp only [F,Set.ofPred_forall]
    refine isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      isClosed_iInter (fun y => isClosed_iInter (fun _ =>
        isClosed_iInter (fun _ => ?_)))))
    have hu : Continuous (fun c : E → Fin k => (c x,c y)) := (continuous_apply x).prodMk (continuous_apply y)
    exact (isClosed_discrete (s := {p : Fin k × Fin k | p.1 ≠ p.2})).preimage
      hu
  have ne (P : Finset E) : (F P).Nonempty := by
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp (hc P)
    refine ⟨fun x => if hx : x ∈ P then c ⟨x,hx⟩ else ⟨0,hk⟩,?_⟩
    intro x hx y hy hd
    simp only [dif_pos hx,dif_pos hy]
    apply c.valid
    refine ⟨?_,hd⟩
    intro hxy
    have := ha _ hd
    rw [show x = y from congrArg Subtype.val hxy,dist_self] at this
    exact lt_irrefl _ this
  have dir : Directed (· ⊇ ·) F := by
    intro P Q
    refine ⟨P ∪ Q,?_,?_⟩
    · exact fun _ hc x hx y hy => hc x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
    · exact fun _ hc x hx y hy => hc x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  obtain ⟨c,hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F dir ne (fun P => (cl P).isCompact) cl
  refine ⟨c,fun x y => ?_⟩
  exact Set.mem_iInter.mp hm ({x,y} : Finset E) x (by simp) y (by simp)
lemma growth (C : ℕ) : ∀ᶠ r : ℕ in atTop, r ^ C < 2 ^ r := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (show (1:ℝ) < 2 by norm_num)
  filter_upwards [h.bound (show (0:ℝ) < 1 / 2 by norm_num)] with r hr
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^C),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^r)] at hr
  have h' : (r:ℝ)^C < (2:ℝ)^r := by linarith [show (0:ℝ) < 2^r by positivity]
  exact_mod_cast h'
lemma gap {J : ℝ → ℝ} (h0 : J 0 = 1) (hc : ContinuousAt J 0) (hd : Tendsto J atTop (𝓝 0)) 
    (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, 1 < q ∧ ∃ R : ℝ, 0 < R ∧
      (∀ x : ℝ, R ≤ x → 0 ≤ J x + ε) ∧
      (∀ x : ℝ, (q:ℝ) * x ≤ R → 0 ≤ x → 1 ≤ J x + ε) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hd.eventually (Ioi_mem_nhds (show -ε < (0:ℝ) by linarith)))
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc ε he
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1:ℝ) ((max R 1)/δ))
  have hq1 : (1:ℝ)<q := lt_of_le_of_lt (le_max_left ..) hq
  have hq2 := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right ..) hq)
  refine ⟨q,by exact_mod_cast hq1,max R 1,by positivity,?_,?_⟩
  · intro x hx
    have h : -ε < J x := hR x ((le_max_left _ _).trans hx)
    linarith
  · intro x hx hx0
    have hl : x < δ := lt_of_mul_lt_mul_left (hx.trans_lt hq2) (by linarith)
    have hz := hh (show dist x 0 < δ by simpa [Real.dist_eq,abs_of_nonneg hx0] using hl)
    rw [h0,Real.dist_eq,abs_lt] at hz
    linarith
end D706
namespace D706
open scoped Real FourierTransform
noncomputable def arcWeight (y : ℝ) : ℝ := 1 / Real.sqrt (1-y^2)
theorem sqrt_one_sub_sinSq {x : ℝ} (hx : x ∈ Set.Ioo (-(π/2)) (π/2)) :
    Real.sqrt (1-Real.sin x^2) = Real.cos x := by
  rw [show 1-Real.sin x^2 = Real.cos x^2 by linarith [Real.sin_sq_add_cos_sq x],
    Real.sqrt_sq_eq_abs, abs_of_pos (Real.cos_pos_of_mem_Ioo hx)]
theorem sin_trunc_substitution {a b : ℝ} (hab : a ≤ b) (ha : -(π/2) < a)
    (hb : b < π/2) (t : ℝ) :
    (∫ x in a..b, Real.cos (t*Real.sin x)) =
      ∫ y in Real.sin a..Real.sin b, Real.cos (t*y)*arcWeight y := by
  let g (y : ℝ) := Real.cos (t*y) * arcWeight y
  have hspan (x : ℝ) (hx : x ∈ uIcc a b) : x ∈ Set.Ioo (-(π/2)) (π/2) := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hc : ContinuousOn g (Real.sin '' uIcc a b) := by
    apply ContinuousOn.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    apply ContinuousOn.div continuous_const.continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    · rintro y ⟨x,hx,rfl⟩
      rw [sqrt_one_sub_sinSq (hspan x hx)]
      exact (Real.cos_pos_of_mem_Ioo (hspan x hx)).ne'
  have he := intervalIntegral.integral_comp_mul_deriv' (f:=Real.sin) (f':=Real.cos) (g:=g)
    (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn hc
  rw [← he]
  apply intervalIntegral.integral_congr
  intro x hx
  change Real.cos (t*Real.sin x) = Real.cos (t*Real.sin x)*arcWeight (Real.sin x)*Real.cos x
  have hh := hspan x hx
  rw [arcWeight,sqrt_one_sub_sinSq hh,mul_assoc, one_div, inv_mul_cancel₀ (Real.cos_pos_of_mem_Ioo hh).ne',mul_one]
theorem arcWeight_continuousOn : ContinuousOn arcWeight (Set.Ioo (-1) 1) := by
  refine ContinuousOn.div continuous_const.continuousOn
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn ?_
  intro x hx
  exact (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2,(mul_pos (show 0 < 1+x by linarith [hx.1])
    (show 0 < 1-x by linarith [hx.2]))])).ne'
theorem truncated_angular_decay (a b : ℝ) (hab : a ≤ b) (ha : -(π/2) < a)
    (hb : b < π/2) :
    Tendsto (fun t : ℝ => ∫ x in a..b, Real.cos (t*Real.sin x)) atTop (𝓝 0) := by
  let l := Real.sin a
  let r := Real.sin b
  have ha' : a ∈ Icc (-(π/2)) (π/2) := ⟨ha.le,hab.trans hb.le⟩
  have hb' : b ∈ Icc (-(π/2)) (π/2) := ⟨ha.le.trans hab,hb.le⟩
  have hlr : l ≤ r := Real.strictMonoOn_sin.monotoneOn ha' hb' hab
  have hbnd : Icc l r ⊆ Set.Ioo (-1) 1 := by
    intro x hx
    have hl := Real.strictMonoOn_sin (left_mem_Icc.mpr (by linarith [Real.pi_pos])) ha' ha
    have hr := Real.strictMonoOn_sin hb' (right_mem_Icc.mpr (by linarith [Real.pi_pos])) hb
    simp only [Real.sin_neg,Real.sin_pi_div_two] at hl hr
    exact ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  let W : ℝ → ℂ := (Ioc l r).indicator (fun y => (arcWeight y : ℂ))
  have hFour : Tendsto (fun t : ℝ => (𝓕 W) (-t/(2*π))) atTop (𝓝 0) := by
    have hpos : (0:ℝ) < (2*π)⁻¹ := by positivity
    have hh : Tendsto (fun t : ℝ => (2*π)⁻¹*t) atTop atTop := tendsto_id.const_mul_atTop hpos
    have hl : Tendsto (fun t : ℝ => -t/(2*π)) atTop atBot := by
      convert (tendsto_neg_atTop_atBot.comp hh) using 1
      funext t
      simp only [Function.comp_def]
      ring
    exact (Real.zero_at_infty_fourier W).comp (hl.mono_right atBot_le_cocompact)
  have hRe : Tendsto (fun t : ℝ => ((𝓕 W) (-t/(2*π))).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re] using
      (Complex.continuous_re.continuousAt (x:=(0:ℂ))).tendsto.comp hFour
  convert hRe using 1
  funext t
  rw [sin_trunc_substitution hab ha hb, Real.fourier_real_eq_integral_exp_smul]
  let F (y : ℝ) := Complex.exp ((↑(t*y):ℂ)*Complex.I)* (arcWeight y : ℂ)
  have he (y : ℝ) :
      Complex.exp (↑(-2*π*y*(-t/(2*π))) * Complex.I) • W y = (Ioc l r).indicator F y := by
    by_cases hy : y ∈ Ioc l r
    · simp only [W,F,Set.indicator_of_mem hy,smul_eq_mul]
      rw [show -2*π*y*(-t/(2*π))=t*y by field_simp [Real.pi_ne_zero]]
    · simp [W,F,Set.indicator_of_notMem hy]
  simp_rw [he]
  have hc : ContinuousOn F (Icc l r) := by
    apply ContinuousOn.mul
    · have hcont : Continuous (fun y : ℝ => Complex.exp ((↑(t*y):ℂ)*Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      exact hcont.continuousOn
    · exact Complex.continuous_ofReal.comp_continuousOn (arcWeight_continuousOn.mono hbnd)
  have hi : IntervalIntegrable F volume l r :=
    hc.intervalIntegrable_of_Icc hlr
  have hi' : Integrable ((Ioc l r).indicator F) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp hi).integrable_indicator measurableSet_Ioc
  have hir := integral_re hi'
  change (∫ x, ((Ioc l r).indicator F x).re) = (∫ x, (Ioc l r).indicator F x).re at hir
  rw [← hir]
  have hrw (x : ℝ) : ((Ioc l r).indicator F x).re =
      (Ioc l r).indicator (fun y => Real.cos (t*y)*arcWeight y) x := by
    by_cases hx : x ∈ Ioc l r
    · simp only [F,Set.indicator_of_mem hx,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
    · simp [Set.indicator_of_notMem hx]
  simp_rw [hrw]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hlr]
noncomputable def angularKernel (t : ℝ) : ℝ :=
  (∫ x in -(π/2)..π/2, Real.cos (t*Real.sin x))/π
theorem angularKernel_zero : angularKernel 0 = 1 := by
  rw [angularKernel]
  simp only [zero_mul,Real.cos_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  rw [show (π/2:ℝ)-(-(π/2))=π by ring, div_self Real.pi_ne_zero]
theorem angularRaw_bound (a b t : ℝ) (hab : a ≤ b) :
    ‖∫ x in a..b, Real.cos (t*Real.sin x)‖ ≤ b-a := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=fun x => Real.cos (t*Real.sin x))
    (C:=1) (fun x _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using H
theorem angularKernel_lower (t : ℝ) : -1 ≤ angularKernel t := by
  have h := angularRaw_bound (-(π/2)) (π/2) t (by linarith [Real.pi_pos])
  have hl := neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using h)
  rw [angularKernel, le_div_iff₀ Real.pi_pos]
  linarith
theorem angularKernel_continuous : Continuous angularKernel := by
  suffices h : LipschitzWith 1 angularKernel from h.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr (fun s t => ?_)
  rw [Real.dist_eq]
  simp only [angularKernel, ← sub_div, abs_div, abs_of_pos Real.pi_pos, NNReal.coe_one, one_mul]
  rw [div_le_iff₀ Real.pi_pos]
  let f (s x : ℝ) := Real.cos (s*Real.sin x)
  have hc (s : ℝ) : Continuous (f s) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)
  change |(∫ x in -(π/2)..π/2, f s x) - (∫ x in -(π/2)..π/2, f t x)| ≤ |s-t| * π
  rw [← intervalIntegral.integral_sub ((hc s).intervalIntegrable _ _)
    ((hc t).intervalIntegrable _ _)]
  have hBound (x : ℝ) : ‖f s x-f t x‖ ≤ |s-t| := by
    rw [Real.norm_eq_abs]
    have he := (Real.abs_cos_sub_cos_le (s*Real.sin x) (t*Real.sin x))
    rw [← sub_mul,abs_mul] at he
    exact he.trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=-(π/2)) (b:=π/2) (f:=fun x => f s x-f t x) (fun x _ => hBound x)
  simpa only [Real.norm_eq_abs, show |(π/2:ℝ)-(-(π/2))|=π by
    rw [show (π/2:ℝ)-(-(π/2))=π by ring,abs_of_pos Real.pi_pos]] using H
theorem angularRaw_decay :
    Tendsto (fun t : ℝ => ∫ x in -(π/2)..π/2, Real.cos (t*Real.sin x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (π/4) (ε/8)
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hdπ : d ≤ π/4 := min_le_left _ _
  have hdε : d ≤ ε/8 := min_le_right _ _
  let a := -(π/2)+d
  let b := π/2-d
  have hab : a ≤ b := by dsimp [a,b]; linarith [Real.pi_pos]
  have ha : -(π/2)<a := by dsimp [a]; linarith
  have hb : b<π/2 := by dsimp [b]; linarith
  have hc := Metric.tendsto_nhds.mp (truncated_angular_decay a b hab ha hb) (ε/2) (by linarith)
  filter_upwards [hc] with t ht
  let f (x : ℝ) := Real.cos (t*Real.sin x)
  let u := ∫ x in -(π/2)..a, f x
  let v := ∫ x in a..b, f x
  let w := ∫ x in b..π/2, f x
  have hf : Continuous f := Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)
  have hsplit : (∫ x in -(π/2)..π/2, f x) = u+v+w := by
    rw [show u+v = ∫ x in -(π/2)..b, f x from
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hu : ‖u‖ ≤ d := by
    change ‖∫ x in -(π/2)..a, Real.cos (t*Real.sin x)‖ ≤ d
    exact (angularRaw_bound _ _ _ ha.le).trans_eq (by dsimp [a]; ring)
  have hw : ‖w‖ ≤ d := by
    change ‖∫ x in b..π/2, Real.cos (t*Real.sin x)‖ ≤ d
    exact (angularRaw_bound _ _ _ hb.le).trans_eq (by dsimp [b]; ring)
  have hv : ‖v‖ < ε/2 := by simpa [v,f,dist_zero_right] using ht
  change dist (∫ x in -(π/2)..π/2, f x) 0 < ε
  rw [dist_zero_right, hsplit]
  have H := (norm_add_le (u+v) w).trans (add_le_add_left (norm_add_le u v) ‖w‖)
  exact H.trans_lt (by linarith)
theorem angularKernel_decay : Tendsto angularKernel atTop (𝓝 0) := by
  change Tendsto (fun t => (∫ x in -(π/2)..π/2, Real.cos (t*Real.sin x))/π) atTop (𝓝 0)
  simpa using angularRaw_decay.div_const π
end D706
namespace D706
open Set
open scoped Real
theorem angular_radial_period (w : ℂ) (t : ℝ) :
    (∫ θ in (0:ℝ)..2*π, Real.cos (t*(w.re*Real.cos θ+w.im*Real.sin θ)))/(2*π) =
      angularKernel (t*‖w‖) := by
  let f (θ : ℝ) := Real.cos ((t*‖w‖)*Real.sin θ)
  have hp : Function.Periodic f π := by
    intro θ
    dsimp [f]
    rw [Real.sin_add_pi,mul_neg,Real.cos_neg]
  have hcp : Continuous f := Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)
  have hg (θ : ℝ) : Real.cos (t*(w.re*Real.cos θ+w.im*Real.sin θ)) =
      f (θ+(π/2 - w.arg)) := by
    dsimp [f]
    congr 1
    have H : θ + (π/2-w.arg) = (θ-w.arg)+π/2 := by ring
    rw [H,Real.sin_add_pi_div_two,Real.cos_sub,← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    ring
  simp_rw [hg]
  rw [intervalIntegral.integral_comp_add_right]
  let s := π/2-w.arg
  have H (a : ℝ) : (∫ θ in a..a+π, f θ) = ∫ θ in -(π/2)..π/2, f θ := by
    have h := hp.intervalIntegral_add_eq a (-(π/2))
    simpa only [show -(π/2)+π = π/2 by ring] using h
  change (∫ θ in 0+s..2*π+s, f θ)/(2*π) = _
  rw [zero_add,show 2*π+s = (s+π)+π by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcp.intervalIntegrable s (s+π)) (hcp.intervalIntegrable (s+π) ((s+π)+π)),
    H s,H (s+π)]
  unfold angularKernel f
  field_simp [Real.pi_ne_zero]
  ring
end D706
namespace D706
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ComplexConjugate Topology Real
noncomputable def realFrequencyTest (t : ℝ) (u : ℂ) (χ : DAlg) : ℝ :=
  Real.cos (t*((frequency χ).re*u.re+(frequency χ).im*u.im))
theorem ordinary_radial_eval (μ : Measure DAlg) [IsProbabilityMeasure μ]
    (hOrd : ∀ᵐ χ ∂μ, χ ∈ ordinary)
    (hInv : ∀ u : ComplexAlg, ‖(u:ℂ)‖=1 → μ.map (fun d => u • d)=μ)
    (t : RealAlg) :
    (∫ χ, ((χ (ri t):Circle):ℂ).re ∂μ) =
      ∫ χ, angularKernel ((t:ℝ)*‖frequency χ‖) ∂μ := by
  let F (u : ℂ) := ∫ χ, realFrequencyTest t u χ ∂μ
  have hF (u : ℂ) : Measurable (realFrequencyTest t u) :=
    Real.continuous_cos.measurable.comp (measurable_const.mul
      (((Complex.continuous_re.measurable.comp frequency_measurable).mul measurable_const).add
       ((Complex.continuous_im.measurable.comp frequency_measurable).mul measurable_const)))
  have hb (u : ℂ) (χ : DAlg) : ‖realFrequencyTest t u χ‖≤1 :=
    Real.abs_cos_le_one _
  have hFc : Continuous F := continuous_of_dominated (bound:=fun _ => 1)
    (fun u => (hF u).aestronglyMeasurable) (fun u => ae_of_all _ (hb u)) (integrable_const 1)
    (ae_of_all _ (fun χ => Real.continuous_cos.comp (continuous_const.mul
      ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))))
  have hχ (χ : DAlg) (hχ : χ ∈ ordinary) :
      ((χ (ri t):Circle):ℂ).re = realFrequencyTest t 1 χ := by
    conv_lhs => rw [← phase_frequency χ hχ]
    change ((Circle.exp ((frequency χ).re * (((ri t:ComplexAlg):ℂ).re) +
      (frequency χ).im * (((ri t:ComplexAlg):ℂ).im)) : Circle):ℂ).re = _
    rw [coe_ri]
    simp only [realFrequencyTest,Circle.coe_exp,Complex.exp_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero,zero_add,one_mul,mul_one,Real.exp_zero]
    rw [mul_comm (frequency χ).re]
  have hRot (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) : F u = F 1 := by
    let T (χ : DAlg) := u • χ
    have hT : Measurable T := (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) u).measurable
    have he : (realFrequencyTest t 1) ∘ T =ᵐ[μ] realFrequencyTest t u := by
      filter_upwards [hOrd] with χ hχ
      simp only [Function.comp_apply,T,realFrequencyTest,frequency_scale u χ hχ,Complex.mul_re,
        Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero]
      congr 2
      ring
    have H := integral_map (μ:=μ) hT.aemeasurable (f:=realFrequencyTest t 1) (hF 1).aestronglyMeasurable
    rw [hInv u hu] at H
    change F 1 = ∫ χ, ((realFrequencyTest t 1) ∘ T) χ ∂μ at H
    rw [integral_congr_ae he] at H
    exact H.symm
  have horb (u : ℂ) (hu : ‖u‖=1) : F u=F 1 := by
    obtain ⟨a,ha,hal⟩ := alg_unit_sequence hu
    have H := hFc.continuousAt.tendsto.comp hal
    have H' : Tendsto (fun n => F (a n)) atTop (𝓝 (F 1)) := by
      simp_rw [hRot (a _) (ha _)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique H H'
  let u (θ : ℝ) := Complex.mk (Real.cos θ) (Real.sin θ)
  have hU (θ : ℝ) : ‖u θ‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ)=1
    rw [← pow_two,← pow_two,add_comm,Real.sin_sq_add_cos_sq,Real.sqrt_one]
  rw [integral_congr_ae (hOrd.mono hχ)]
  have he : (∫ θ in (0:ℝ)..2*π, F (u θ))/(2*π)=F 1 := by
    simp_rw [horb (u _) (hU _)]
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  letI : IsFiniteMeasure ν := ⟨by dsimp only [ν]; rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]; exact ENNReal.ofReal_lt_top⟩
  let H (p : ℝ × DAlg) := realFrequencyTest t (u p.1) p.2
  have hHm : Measurable H := by
    apply Real.continuous_cos.measurable.comp
    exact measurable_const.mul
      ((((Complex.continuous_re.measurable.comp frequency_measurable).comp measurable_snd).mul
          (Real.continuous_cos.measurable.comp measurable_fst)).add
        (((Complex.continuous_im.measurable.comp frequency_measurable).comp measurable_snd).mul
          (Real.continuous_sin.measurable.comp measurable_fst)))
  have hHi : Integrable H (ν.prod μ) :=
    (integrable_const (1:ℝ)).mono' hHm.aestronglyMeasurable (ae_of_all _ (fun p => hb _ _))
  have hs : (∫ θ in (0:ℝ)..2*π, F (u θ)) =
      ∫ χ, (∫ θ in (0:ℝ)..2*π, realFrequencyTest t (u θ) χ) ∂μ := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : 0≤2*π)]
    exact integral_integral_swap (μ:=ν) (ν:=μ) hHi
  rw [hs,← integral_div] at he
  change F 1 = _
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ (fun χ => angular_radial_period (frequency χ) (t:ℝ))
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
def cert (J : ℝ → ℝ) (ε q : ℝ) (r : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range r, (2:ℝ)^i * (J (q^i*t)+ε)
lemma twos (r : ℕ) : ∑ i ∈ Finset.range r, (2:ℝ)^i = 2^r-1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ];ring
lemma pointwise {J : ℝ → ℝ} (hJ : ∀ t, -1 ≤ J t) {q R ε : ℝ} (hq : 1 < q)
    (he : 0 < ε) (far : ∀ x : ℝ, R ≤ x → 0 ≤ J x + ε)
    (near : ∀ x : ℝ, q * x ≤ R → 0 ≤ x → 1 ≤ J x + ε)
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : -1 ≤ cert J ε q r t := by
  unfold cert
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    by_cases h : R ≤ q^r*t
    · exact le_add_of_le_of_nonneg ih (mul_nonneg (by positivity) (far _ h))
    have q0 : 0 < q := by linarith
    have low : 2^r-1 ≤ ∑ i ∈ Finset.range r, (2:ℝ)^i * (J (q^i*t)+ε) := by
      rw [← twos]
      apply Finset.sum_le_sum
      intro i hi
      have hh : q * (q^i * t) ≤ R := by
        rw [← mul_assoc,← pow_succ']
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hq.le (Finset.mem_range.mp hi : i+1 ≤ r)) ht).trans (not_le.mp h).le
      exact le_mul_of_one_le_right (by positivity) (near _ hh (by positivity))
    have bound := mul_le_mul_of_nonneg_left (show -1 ≤ J (q^r*t)+ε by linarith [hJ (q^r*t)])
      (show 0 ≤ (2:ℝ)^r by positivity)
    linarith
open scoped Real in
theorem angularKernel_norm_le (x : ℝ) : ‖angularKernel x‖≤1 := by
  have H := angularRaw_bound (-(π/2)) (π/2) x (by linarith [Real.pi_pos])
  rw [angularKernel,norm_div,Real.norm_eq_abs π,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos,one_mul]
  exact H.trans_eq (by ring)
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
def RotSpectralStatement : Prop :=
  ∀ r q k : ℕ, 1<q → 0<k →
    ∀ c : E → Fin k, Legal ((Finset.range r).image fun i => (q:ℝ)^i) c →
    ∃ ν : ProbabilityMeasure DAlg, (∀ a : Rot, (ν : Measure DAlg).map (fun d => a • d)=ν) ∧
      (1:ℝ)/k ≤ (ν : Measure DAlg).real {0} ∧
      ∀ i < r, (∫ χ, cv χ (ri ((q:RealAlg)^i)) ∂(ν : Measure DAlg))=0

theorem score_integral (μ : Measure DAlg) [IsProbabilityMeasure μ] (r : ℕ) (ε : ℝ)
    (g : ℕ→DAlg→ℝ) (hg : ∀ i, Integrable (g i) μ) :
    (∫ χ, 1+∑ i∈Finset.range r, (2:ℝ)^i*(g i χ+ε) ∂μ) =
      1+∑ i∈Finset.range r, (2:ℝ)^i*((∫ χ, g i χ ∂μ)+ε) := by
  let f (i : ℕ) (χ : DAlg) := (2:ℝ)^i*(g i χ+ε)
  have hc : Integrable (fun _ : DAlg => (1:ℝ)) μ := integrable_const _
  have h (i : ℕ) : Integrable (f i) μ := ((hg i).add (integrable_const ε)).const_mul _
  calc
    _ = (∫ χ, (1:ℝ) ∂μ) + ∫ χ, ∑ i∈Finset.range r, f i χ ∂μ := by
      exact integral_add hc (integrable_finsetSum (Finset.range r) (fun i _ => h i))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => h i)]
      simp only [integral_const,probReal_univ,one_smul]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change (∫ χ, (2:ℝ)^i*(g i χ+ε) ∂μ) = _
      rw [integral_const_mul]
      have hI : (∫ χ, g i χ+ε ∂μ)=(∫ χ,g i χ ∂μ)+∫ _ : DAlg, ε ∂μ :=
        integral_add (hg i) (integrable_const ε)
      rw [hI,integral_const,probReal_univ,one_smul]

theorem cv_re_integral (μ : Measure DAlg) [IsFiniteMeasure μ] [Countable ComplexAlg] (z : ComplexAlg) :
    (∫ χ, (cv χ z).re ∂μ) = (∫ χ, cv χ z ∂μ).re :=
  integral_re ((cv_cont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem spectral_count_via_extreme (hWild : ∀ μ : Measure DAlg, ∀ [IsProbabilityMeasure μ]
    [ErgodicSMul Rot DAlg μ], μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0 →
      ∀ z≠0, (∫ χ, cv χ z ∂μ)=0)
    {r q k : ℕ} (hq : 1<q) (hk : 0<k) (ε R : ℝ) (he : 0<ε)
    (herr : (2:ℝ)^r*ε=1)
    (far : ∀ x : ℝ, R≤x → 0≤angularKernel x+ε)
    (near : ∀ x : ℝ, (q:ℝ)*x≤R → 0≤x → 1≤angularKernel x+ε)
    (ν : ProbabilityMeasure DAlg) (hν : ∀ a : Rot, (ν : Measure DAlg).map (fun d => a • d)=ν)
    (hνA : (1:ℝ)/k ≤ (ν : Measure DAlg).real {0})
    (hνF : ∀ i < r, ∫ χ, cv χ (ri ((q:RealAlg)^i)) ∂(ν : Measure DAlg)=0) :
    2^r ≤ 2*k := by
  letI : Countable ComplexAlg := complexAlg_countable
  let L (χ : DAlg) : ℝ := 1+∑ i∈Finset.range r, (2:ℝ)^i*((cv χ (ri ((q:RealAlg)^i))).re+ε)
  have hL : Continuous L := continuous_const.add (continuous_finset_sum _ (fun i _ =>
    continuous_const.mul ((Complex.continuous_re.comp (cv_cont _)).add continuous_const)))
  let f := BoundedContinuousFunction.mkOfCompact (⟨L,hL⟩ : C(DAlg,ℝ))
  have hN (i : ℕ) : ri ((q:RealAlg)^i)≠0 := by
    exact fun h => (pow_ne_zero _ (by exact_mod_cast (show q≠0 by omega))) (ri.injective (h.trans ri.map_zero.symm))
  have hTest (μ : ProbabilityMeasure DAlg) (hμ : ErgodicSMul Rot DAlg (μ : Measure DAlg)) :
      0≤prob_tests μ f := by
    letI := hμ
    rcases rot_ordinary_split (μ : Measure DAlg) with heOrd | heWild
    · have hInv (u : ComplexAlg) (hu : ‖(u:ℂ)‖=1) :
          (μ : Measure DAlg).map (fun χ => u • χ)=μ := by
        obtain ⟨a,rfl⟩ := rotCoe_surj_unit u hu
        exact (measurePreserving_smul a (μ : Measure DAlg)).map_eq
      have hR (i : ℕ) := ordinary_radial_eval (μ : Measure DAlg) heOrd hInv ((q:RealAlg)^i)
      have hEq : prob_tests μ f =
          ∫ χ, 1 + cert angularKernel ε (q:ℝ) r ‖frequency χ‖ ∂(μ : Measure DAlg) := by
        unfold prob_tests
        change (∫ χ, L χ ∂(μ : Measure DAlg)) = _
        have hi (i : ℕ) : Integrable (fun χ : DAlg => (cv χ (ri ((q:RealAlg)^i))).re) (μ : Measure DAlg) :=
          ((Complex.continuous_re.comp (cv_cont _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hj (i : ℕ) : Integrable (fun χ : DAlg => angularKernel ((q:ℝ)^i*‖frequency χ‖)) (μ : Measure DAlg) := by
          refine (integrable_const (1:ℝ)).mono' (angularKernel_continuous.measurable.comp
            (measurable_const.mul frequency_measurable.norm)).aestronglyMeasurable ?_
          exact ae_of_all _ (fun χ => by
            exact angularKernel_norm_le _)
        have hR' (i : ℕ) : (∫ χ, (cv χ (ri ((q:RealAlg)^i))).re ∂(μ : Measure DAlg)) =
            ∫ χ, angularKernel ((q:ℝ)^i*‖frequency χ‖) ∂(μ : Measure DAlg) := by
          have hPow (i : ℕ) : ((↑((q:RealAlg)^i)):ℝ) = (q:ℝ)^i := by push_cast <;> rfl
          simpa only [cv,hPow] using hR i
        unfold L cert
        rw [score_integral (μ : Measure DAlg) r ε (fun i χ => (cv χ (ri ((q:RealAlg)^i))).re) hi,
          score_integral (μ : Measure DAlg) r ε (fun i χ => angularKernel ((q:ℝ)^i*‖frequency χ‖)) hj]
        simp_rw [hR']
      rw [hEq]
      exact integral_nonneg (fun χ => by
        change 0 ≤ 1 + cert angularKernel ε (q:ℝ) r ‖frequency χ‖
        have H := pointwise angularKernel_lower (by exact_mod_cast hq) he far near r (norm_nonneg (frequency χ))
        linarith)
    · have hf0 (i : ℕ) :
          (∫ χ, (cv χ (ri ((q:RealAlg)^i))).re ∂(μ : Measure DAlg))=0 := by
        rw [cv_re_integral,hWild (μ : Measure DAlg) heWild _ (hN i),Complex.zero_re]
      change 0 ≤ ∫ χ, L χ ∂(μ : Measure DAlg)
      have hi (i : ℕ) : Integrable (fun χ : DAlg => (cv χ (ri ((q:RealAlg)^i))).re) (μ : Measure DAlg) :=
        (Complex.continuous_re.comp (cv_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      unfold L
      rw [score_integral (μ : Measure DAlg) r ε (fun i χ => (cv χ (ri ((q:RealAlg)^i))).re) hi]
      simp_rw [hf0,zero_add]
      exact add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) he.le))
  have HA := invariant_test_atom_bound (G:=Rot)
    (fun a => (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) (rotCoe a))) ν hν (0:DAlg) rot_preimage_zero f hTest
  have h0 : (2:ℝ)^r≤ f 0 := by
    change (2:ℝ)^r≤L 0
    simp only [L,cv,AddChar.zero_apply,Circle.coe_one,Complex.one_re,← Finset.sum_mul,twos]
    nlinarith [show 1≤(2:ℝ)^r from one_le_pow₀ (by norm_num)]
  have hTop : prob_tests ν f≤2 := by
    change (∫ χ, L χ ∂(ν:Measure DAlg))≤2
    have hi (i : ℕ) : Integrable (fun χ : DAlg => (cv χ (ri ((q:RealAlg)^i))).re) (ν : Measure DAlg) :=
      (Complex.continuous_re.comp (cv_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hν' (i : ℕ) (hi' : i∈Finset.range r) :
        (∫ χ, (cv χ (ri ((q:RealAlg)^i))).re ∂(ν : Measure DAlg))=0 := by
      rw [cv_re_integral,hνF _ (Finset.mem_range.mp hi'),Complex.zero_re]
    unfold L
    rw [score_integral (ν : Measure DAlg) r ε (fun i χ => (cv χ (ri ((q:RealAlg)^i))).re) hi]
    have he' : (∑ i ∈ Finset.range r, (2:ℝ)^i * ((∫ χ, (cv χ (ri ((q:RealAlg)^i))).re ∂(ν : Measure DAlg))+ε)) =
        ∑ i ∈ Finset.range r, (2:ℝ)^i*ε := by
      exact Finset.sum_congr rfl (fun i hi => by rw [hν' i hi,zero_add])
    rw [he',← Finset.sum_mul,twos]
    nlinarith
  have hA' : (ν : Measure DAlg).real {0} * (2:ℝ)^r ≤ 2 :=
    ((mul_le_mul_of_nonneg_left h0 measureReal_nonneg).trans HA).trans hTop
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have h := (div_le_iff₀ hk').mp hνA
  have h' : (2:ℝ)^r≤2*k := by
    nlinarith [mul_le_mul_of_nonneg_left hA' hk'.le,
      mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^r by positivity)]
  exact_mod_cast h'

end D706
namespace D706
open MeasureTheory Set Filter Function Finset TopologicalSpace
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem alg_character_separates (z : ComplexAlg) (hz : z≠0) :
    ∃ χ : DAlg, (χ z:ℂ)≠1 := by
  by_cases h : (z:ℂ).re=0
  · have hi : (z:ℂ).im≠0 := by
      intro hi
      exact hz (Subtype.ext (Complex.ext (by simpa using h) (by simpa using hi)))
    let χ := phaseChar (0,Real.pi/(z:ℂ).im)
    refine ⟨χ,fun he => Circle.exp_pi_ne_one ?_⟩
    have H : χ z=Circle.exp Real.pi := by
      change Circle.exp (0*(z:ℂ).re+(Real.pi/(z:ℂ).im)*(z:ℂ).im)=Circle.exp Real.pi
      rw [zero_mul,zero_add,div_mul_cancel₀ _ hi]
    apply Subtype.ext
    simpa [← H] using he
  · let χ := phaseChar (Real.pi/(z:ℂ).re,0)
    refine ⟨χ,fun he => Circle.exp_pi_ne_one ?_⟩
    have H : χ z=Circle.exp Real.pi := by
      change Circle.exp ((Real.pi/(z:ℂ).re)*(z:ℂ).re+0*(z:ℂ).im)=Circle.exp Real.pi
      rw [zero_mul,add_zero,div_mul_cancel₀ _ h]
    apply Subtype.ext
    simpa [← H] using he
theorem rotated_spectrum_from_coloring : RotSpectralStatement := by
  letI : Countable ComplexAlg := complexAlg_countable
  letI : Countable Rot := rot_countable
  letI : Countable RotAdd := ‹Countable Rot›
  intro r q k hq hk c hc
  let e : ℂ ≃ₗᵢ[ℝ] E := Complex.orthonormalBasisOneI.repr
  let c' (z : ComplexAlg) := c (e (z:ℂ))
  have hs (z : ComplexAlg) (hz : ‖(z:ℂ)‖ ∈ (Finset.range r).image (fun i => (q:ℝ)^i)) (x : ComplexAlg) :
      c' x≠c' (x+z) := by
    apply hc
    change dist (e (x:ℂ)) (e ((x+z:ComplexAlg):ℂ)) ∈ _
    rw [e.isometry.dist_eq, (algebraicClosure ℚ ℂ).coe_add,dist_eq_norm]
    have H : (x:ℂ) - ((x:ℂ)+(z:ℂ)) = -(z:ℂ) := by abel
    simpa only [H,norm_neg] using hz
  let U : PositiveCompacts DAlg := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let lam := Measure.haarMeasure U
  haveI : IsProbabilityMeasure lam := ⟨Measure.haarMeasure_self (K₀:=U)⟩
  obtain ⟨ν,hν,hνA⟩ := finite_color_weak_spectrum lam alg_character_separates hk c'
  let I := Fin r
  let f (i : I) : C(DAlg,ℂ) := ⟨fun χ => cv χ (ri ((q:RealAlg)^(i:ℕ))),cv_cont _⟩
  have hF (a : RotAdd) (i : I) : (∫ χ, f i (actT a χ) ∂(ν : Measure DAlg))=0 := by
    change (∫ χ, cv (actT a χ) (ri ((q:RealAlg)^(i:ℕ))) ∂(ν : Measure DAlg))=0
    rw [show (fun χ => cv (actT a χ) (ri ((q:RealAlg)^(i:ℕ)))) = (fun χ => cv χ (actR a*ri ((q:RealAlg)^(i:ℕ)))) from funext (fun z => cv_actT _ _ _)]
    apply hν (actR a*ri ((q:RealAlg)^(i:ℕ)))
    refine hs _ ?_
    have hj : ‖((actR a*ri ((q:RealAlg)^(i:ℕ)):ComplexAlg):ℂ)‖ = (q:ℝ)^(i:ℕ) := by
      rw [(algebraicClosure ℚ ℂ).coe_mul,norm_mul,actR_norm,one_mul,coe_ri,Complex.norm_real,Real.norm_eq_abs]
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [hj]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)
  obtain ⟨μ,hμ,hμA,hμF⟩ := invariant_group_average (T:=fun a : RotAdd => ⇑(actT a))
    (fun a => (continuous_eval_scalar (F:=ComplexAlg) (T:=Circle) (actR a)))
    (fun a b => by rw [add_comm]; exact actT_acts b a) ν isClosed_singleton
    (fun a => rot_preimage_zero a.toMul) f hF
  exact ⟨μ,fun a => hμ (Additive.ofMul a),hνA.trans hμA,fun i hi => hμF ⟨i,hi⟩⟩
end D706
namespace D706
open MeasureTheory Set Filter Function Finset
open scoped ENNReal InnerProductSpace Topology ComplexConjugate BigOperators
theorem exact_from_rot_spectrum (h : RotSpectralStatement)
    (hW : ∀ μ : Measure DAlg, ∀ [IsProbabilityMeasure μ] [ErgodicSMul Rot DAlg μ],
        μ (↑(ordinary (F:=ComplexAlg) (T:=Circle)):Set DAlg)=0 →
        ∀ z≠0, (∫ χ, cv χ z ∂μ)=0) :
    ¬ (type_of% @Erdos706.erdos_706) := by
  rintro ⟨C,hC⟩
  obtain ⟨r,hr,hlt,hpos⟩ := (hC.and ((growth (C+1)).and (eventually_ge_atTop 2))).exists
  let ε := ((2:ℝ)^r)⁻¹
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨q,hq,R,_,far,near⟩ := gap angularKernel_zero angularKernel_continuous.continuousAt angularKernel_decay ε he
  have hqr : (1:ℝ)<q := by exact_mod_cast hq
  let A := (Finset.range r).image fun i => (q:ℝ)^i
  have hcard : A.card=r := by
    unfold A
    rw [Finset.card_image_of_injective _ (pow_right_strictMono₀ hqr).injective,Finset.card_range]
  have hA (a) (ha : a∈A) : 0<a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    positivity
  have hk : 0 < r^C := pow_pos (by omega) _
  obtain ⟨c,hc⟩ := compact hk hA (fun P => hr P A hcard hA)
  obtain ⟨ν,hν,hA,hF⟩ := h r q (r^C) hq hk c hc
  have hc' := spectral_count_via_extreme hW hq hk ε R he (by dsimp [ε]; field_simp) far near ν hν hA hF
  rw [pow_succ'] at hlt
  exact (not_le_of_gt hlt) (hc'.trans (Nat.mul_le_mul_right _ hpos))
end D706
theorem OMA.disproof : ¬ (type_of% @Erdos706.erdos_706) :=
  D706.exact_from_rot_spectrum D706.rotated_spectrum_from_coloring (fun μ [p : IsProbabilityMeasure μ] [e : ErgodicSMul D706.Rot D706.DAlg μ] h z hz =>
    @D706.ergodic_wild_fourier μ p e h z hz)

