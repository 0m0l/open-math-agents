import Mathlib

/-!
# Convolution of two distributions of arbitrary Sobolev orders

Source: Zorgoth, https://mathoverflow.net/questions/171714 (CC BY-SA 3.0).
Willie Wong's comment identifies the weighted Fourier-L¹ endpoint.
Christian Remling points out the obstruction to a global Sobolev bound.
The weighted product estimate is a special case of Martin Friesen,
Regular Occupation Measures of Volterra Processes (2026), equation (2.1).
The convolution is characterized by its weighted Fourier density. The result
includes agreement on Schwartz functions, regularity after every Schwartz
cutoff, decay at infinity at nonnegative total order, and a single pair
lying in every Sobolev space whose convolution lies in none globally.
Formalization: @thomasharvey94.
-/

namespace OMA.S_mo_171714
open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped SchwartzMap ENNReal BoundedContinuousFunction
abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin n)
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
noncomputable def weightedFourier (r:ℝ) (f:𝓢'(V,ℂ)) : 𝓢'(V,ℂ) :=
  smulLeftCLM ℂ (fun x:V=>((1+‖x‖^2)^(r/2):ℝ)) (𝓕 f)
noncomputable def productDensity (u v:Lp ℂ 2 (volume:Measure V)) : Lp ℂ 1 (volume:Measure V) :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 1 u v
def HasConvolution (s t:ℝ) (f g h:𝓢'(V,ℂ)) : Prop :=
  ∃ u v:Lp ℂ 2 (volume:Measure V),weightedFourier s f=u ∧ weightedFourier t g=v ∧
    weightedFourier (s+t) h=(productDensity u v:𝓢'(V,ℂ))

theorem main : ∀ (n:ℕ) (s t:ℝ),
    (∀ f g:𝓢'(E n,ℂ), MemSobolev s 2 f → MemSobolev t 2 g →
      ∃! h:𝓢'(E n,ℂ),HasConvolution s t f g h) ∧
    (∀ f g:𝓢(E n,ℂ), HasConvolution s t (f:𝓢'(E n,ℂ)) (g:𝓢'(E n,ℂ))
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g:𝓢'(E n,ℂ))) ∧
    (∀ f g h:𝓢'(E n,ℂ), HasConvolution s t f g h →
      (∃ (u v:Lp ℂ 2 (volume:Measure (E n))) (w:Lp ℂ 1 (volume:Measure (E n))),
        weightedFourier s f=u ∧ weightedFourier t g=v ∧ weightedFourier (s+t) h=w ∧
        (⇑w=ᵐ[volume] fun x=>u x*v x) ∧ ‖w‖≤‖u‖*‖v‖) ∧
      (∀ φ:𝓢(E n,ℂ),MemSobolev (s+t) 2 (smulLeftCLM ℂ (φ:E n→ℂ) h)) ∧
      (0 ≤ s+t → ∃ k:E n →ᵇ ℂ, Tendsto k (cocompact (E n)) (𝓝 0) ∧
        ∀ φ:𝓢(E n,ℂ),h φ=∫ x,φ x*k x)) ∧
    (∃ f h:𝓢'(ℝ,ℂ), (∀ a:ℝ,MemSobolev a 2 f) ∧ (∀ a b:ℝ,HasConvolution a b f f h) ∧
      ∀ a:ℝ,¬MemSobolev a 2 h) := by
  sorry

end OMA.S_mo_171714
