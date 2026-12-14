import Mathlib

/-!
For the polynomial field (−y,x), the planar derivation fails to be bounded from
the ordinary inhomogeneous H² norm to H¹. On the round sphere the same rotation
is differentiation in longitude. We use the standard spherical harmonic
realization of the Sobolev spaces: a degree l, order m Fourier coefficient c has
normalized H^s coordinate (1+l(l+1))^(s/2) c. Thus each Sobolev space is
represented by square-summable normalized coefficients. The theorem derives
the normalized first-derivative symbol, with the Sobolev weight depending on the degree.

Two unitary identifications from H¹ to H², applied to this very same rotation,
give the real interval [0,1] and that interval together with infinitely many
isolated negative points, respectively. The coefficients and all orbits of the
vector field are unchanged across the comparison. More generally the spectrum
of any bounded diagonal identification composed with this derivative is the
closure of its diagonal entries. The arbitrary identification is essential
information in this spectral question.

Source: https://mathoverflow.net/questions/215010
Spherical harmonics: https://doi.org/10.1111/j.1365-246X.2008.03854.x
Credit: @dzako.
-/

namespace OMA.S_mo_215010
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

abbrev Plane := ℝ × ℝ
def partialD (v : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x v
def dx := partialD (1,0)
def dy := partialD (0,1)
def ltwo (f : Plane → ℝ) : ℝ := (eLpNorm f 2 volume).toReal
def sob1 (f : Plane → ℝ) := ltwo f + ltwo (dx f) + ltwo (dy f)
def sob2 (f : Plane → ℝ) := sob1 f + ltwo (dx (dx f)) + ltwo (dx (dy f)) + ltwo (dy (dy f))
def rotation (f : Plane → ℝ) (x : Plane) : ℝ := -x.2*dx f x + x.1*dy f x

structure Mode where
  degree : ℕ
  order : ℤ
  valid : order.natAbs ≤ degree
deriving DecidableEq

abbrev H := lp (fun _ : Mode => ℂ) 2
def weight (l : ℕ) : ℝ := Real.sqrt (1+(l:ℝ)*(l+1))
def ratio (i : Mode) : ℝ := (i.order:ℝ)/weight i.degree
def symbol (i : Mode) : ℂ := Complex.I * (ratio i : ℂ)
def segment01 : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
def spike (n : ℕ) : ℂ := ((-(1/weight (n+1)) : ℝ) : ℂ)
def harmonic (A : ℂ) (i : Mode) (longitude : ℝ) : ℂ :=
  A * Complex.exp (Complex.I*(i.order:ℂ)*(longitude:ℂ))

def sphereAnswer : Prop :=
  (∀ A i x, HasDerivAt (harmonic A i) (Complex.I*(i.order:ℂ)*harmonic A i x) x) ∧
  (∀ (c : ℂ) i, (weight i.degree : ℂ)*(Complex.I*(i.order:ℂ)*c) =
    symbol i * ((weight i.degree:ℂ)^2*c)) ∧
  ∃ (D : H →L[ℂ] H) (U V : H ≃ₗᵢ[ℂ] H),
    (∀ x i, D x i = symbol i * x i) ∧
    spectrum ℂ (U.toContinuousLinearEquiv.toContinuousLinearMap.comp D) = segment01 ∧
    spectrum ℂ (V.toContinuousLinearEquiv.toContinuousLinearMap.comp D) = segment01 ∪ range spike ∧
    (∀ n, connectedComponentIn (spectrum ℂ (V.toContinuousLinearEquiv.toContinuousLinearMap.comp D))
      (spike n) = {spike n}) ∧ Function.Injective spike ∧
    (∀ (T : H →L[ℂ] H) (d : Mode → ℂ), (∀ x i, T x i = d i*x i) →
      spectrum ℂ (T.comp D) = closure (range fun i => d i*symbol i))

def planeAnswer : Prop := ∀ C : ℝ, 0 ≤ C → ∃ f : Plane → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
  HasCompactSupport f ∧ C*sob2 f < sob1 (rotation f)

def spherePoint (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ)

def angularGeometry : Prop := ∀ θ φ : ℝ,
  let p := spherePoint θ φ
  p.1^2+p.2.1^2+p.2.2^2 = 1 ∧
  HasDerivAt (fun t => spherePoint θ (φ+t)) (-p.2.1,p.1,0) 0 ∧
  (∀ t, spherePoint θ (φ+(t+2*Real.pi)) = spherePoint θ (φ+t))

theorem main : planeAnswer ∧ sphereAnswer ∧ angularGeometry ∧ IsConnected segment01 ∧
    ∀ n, ∃ U : Set ℂ, IsOpen U ∧ spike n ∈ U ∧
      U ∩ (segment01 ∪ range spike) = {spike n} := by
  sorry

end
end OMA.S_mo_215010
