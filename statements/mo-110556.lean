import Mathlib

/-!
# Characters of the zero-area q-deformed cylinder

Source: https://mathoverflow.net/questions/110556
Normalization: https://arxiv.org/abs/1207.3497, equations (2.2), (2.3), (2.7), and (2.8).
The weighted character formula also appears in https://arxiv.org/abs/1110.3740,
equations (6.4) and (6.5).

The question asks which functions give the character resolution of the identity
at zero cylinder area. Write `m` for normalized Haar measure, `χ_R` for the
ordinary irreducible characters, and `w(x) = μ(q,x)` for the exponential of the
adjoint-character series in the question. We take real `q` with `|q| < 1`, so
the positive real weight and its square root define a weighted inner product.

The full cylinder uses `w^(-1/2) χ_R`. Its weighted inner products for `w dm`
are the ordinary character inner products for `dm`, and its kernel resolves
the identity for `w dm`. Equations (6.4) and (6.5) in the reference give the
inverse square root normalization of the proportionality in the posted answer.
For the displayed kernel `w(x) δ(x=y)`, when `δ` is the Haar delta, the
functions giving that kernel are `w^(1/2) χ_R`. This kernel acts as the identity
when integrated against `w^(-1) dm`. The bare sum in Tachikawa's equation (2.7)
uses `χ_R`.

The kernel identities are weak identities tested against pairs of continuous
class functions on the group. This implements conjugacy classes directly.
The undeformed character resolution, taken as known in the question, is
the Peter–Weyl identity on class functions and is the input to the normalization
argument. The real trace of the adjoint representation on the Lie algebra is
passed as the continuous class function `adj`. The character labels need no
choice of a lattice or a maximal torus. In the series, Lean index `n` represents
the positive integer `n + 1`.
-/

namespace OMA.S_mo_110556

open MeasureTheory

def IsClassTest {G A : Type} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    (f : G → A) : Prop :=
  Continuous f ∧ ∀ g x, f (g * x * g⁻¹) = f x

noncomputable def logWeightTerm {G : Type} [Group G] (adj : G → ℝ) (q : ℝ) (n : ℕ) (x : G) : ℝ :=
  (-2 * q ^ (n + 1) / (1 - q ^ (n + 1))) * adj (x ^ (n + 1))

noncomputable def weight {G : Type} [Group G] (adj : G → ℝ) (q : ℝ) (x : G) : ℝ :=
  Real.exp (∑' n : ℕ, logWeightTerm adj q n x)

def scale {G : Type} (w : G → ℝ) (f : G → ℂ) (x : G) : ℂ :=
  (w x : ℂ) * f x

noncomputable def pair {G : Type} [MeasurableSpace G] (m : Measure G)
    (f g : G → ℂ) : ℂ :=
  ∫ x, star (f x) * g x ∂m

noncomputable def kernelTerm {G ι : Type} [MeasurableSpace G] (m : Measure G)
    (χ : ι → G → ℂ) (f g : G → ℂ) (i : ι) : ℂ :=
  pair m f (χ i) * pair m (χ i) g

theorem main : ∀ (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    (adj : G → ℝ), IsClassTest adj →
    ∀ (χ : ι → G → ℂ) (q : ℝ), |q| < 1 →
    (∀ f g : G → ℂ, IsClassTest f → IsClassTest g →
      HasSum (kernelTerm m χ f g) (pair m f g)) →
    (∀ x, Summable (fun n => logWeightTerm adj q n x)) ∧
    let w := weight adj q
    let m_q := m.withDensity (fun x => ENNReal.ofReal (w x))
    let χPlus := fun i => scale (fun x => Real.sqrt (w x)) (χ i)
    let χMinus := fun i => scale (fun x => (Real.sqrt (w x))⁻¹) (χ i)
    (∀ i j, pair m_q (χMinus i) (χMinus j) = pair m (χ i) (χ j)) ∧
    (∀ f g : G → ℂ, IsClassTest f → IsClassTest g →
      HasSum (kernelTerm m_q χMinus f g) (pair m_q f g) ∧
      HasSum (kernelTerm m χPlus f g) (pair m f (scale w g))) := by
  sorry

end OMA.S_mo_110556
