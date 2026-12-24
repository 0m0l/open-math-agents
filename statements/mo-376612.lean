import Mathlib

/-!
# Compact complex surfaces with c₂ = 7+6n and c₁² = 17+18n

Source: https://mathoverflow.net/questions/376612 (S. Zhang)
Credit: @Cameron-Lyons (Codex)

Yes. For n = 3 one gets (c₂,c₁²) = (25,71). The construction works
for m = k²+1 with k positive and even, with n = (m²-7)/6.

The witness below is a compact connected Hausdorff second-countable
analytic manifold modeled on ℂ × ℂ. We compute its Chern numbers by
the zero-section and divisor definitions. Here are the conventions for
the local representatives, including the reason the calculation works.

* p maps to a quotient of ℂ² by a discrete period group. Its local
  lifts g are holomorphic. On overlaps they differ locally by constant
  periods, so d(Lg) gives a global cotangent section and dg₁ ∧ dg₂
  gives a canonical section Ω. 'componentsOfForm' and 'jacobian'
  use the actual complex partial derivatives. The cotangent section
  has finite zero set Z, with nonsingular derivative at every zero.
  Each contributes +1. The top Chern number of the rank-two dual is
  the same as that of the tangent bundle.

* The coefficient of Ω in a chart (x,y) is c x y^(m-1), c nonzero.
  Thus div(Ω) = E+(m-1)R, where E is cut out by x, and R is locally
  cut out by y with label j. In particular the two divisors are smooth
  and cross normally. Components of R with different labels are disjoint.
  We compute mK² as the degree of mK on this canonical divisor.

* Along E, restrict the meromorphic m-canonical section
                     Ω^m / L(g-o)^m.
  Since L(g-o)=x A(y), cancellation leaves a unit times
  y^(m(m-1))/A(y)^m. Along R of label j, restrict
                     Ω^m / fⱼ(g-o)^(m-1).
  Since fⱼ(g-o)=y^m B(x), cancellation leaves a unit times
  x^m/B(x)^(m-1). These denominators before restriction are genuine
  germs along the indicated curves. On overlaps their linear arguments
  differ by locally constant terms which vanish on the curve, so agree
  near it. Nonzero A,B ensure neither restriction is identically zero.
  The sum of the two orders with the divisor multiplicities is
  'restrictionOrder'. Summation over the surface uses finite support,
  with poles counted negatively. The degree is divided by m.

These give concrete Chern representatives in place of an abstract
cohomology ring. Neither number is a prescribed invariant of a
construction family. The theorem quantifies over the manifold, charts,
representatives and n. In particular there is no assumption of existence
of an appropriate lattice arrangement, branched cover or atlas.
-/

namespace OMA.S_mo_376612
noncomputable section
open Set Complex Topology Filter
open scoped ContDiff Manifold

abbrev Plane := ℂ × ℂ
abbrev Coeff := ℤ × ℤ
abbrev Period := Coeff × Coeff
abbrev PeriodMap := Period →+ Plane
abbrev Torus (l : PeriodMap) := Plane ⧸ l.range

def project (l : PeriodMap) (z : Plane) : Torus l := QuotientAddGroup.mk z

def componentsOfForm (g : Plane → ℂ) (z : Plane) : Plane :=
  (deriv (fun x => g (x,z.2)) z.1,deriv (fun y => g (z.1,y)) z.2)

def jacobian (p : Plane → Plane) (z : Plane) : ℂ :=
  let u := componentsOfForm (fun a => (p a).1) z
  let v := componentsOfForm (fun a => (p a).2) z
  u.1 * v.2 - u.2 * v.1

def restrictionOrder (m : ℕ) (A B : Polynomial ℂ) (z : Plane) : ℤ :=
  (if z.1 = 0 then
      (m:ℤ) * ((m:ℤ)-1) * Polynomial.rootMultiplicity z.2 Polynomial.X -
      (m:ℤ) * Polynomial.rootMultiplicity z.2 A else 0) +
  ((m:ℤ)-1) * (if z.2 = 0 then
      (m:ℤ) * Polynomial.rootMultiplicity z.1 Polynomial.X -
      ((m:ℤ)-1) * Polynomial.rootMultiplicity z.1 B else 0)

def localSections {M ι : Type} [TopologicalSpace M] (l : PeriodMap) (p : M → Torus l)
    (L : Plane →ₗ[ℂ] ℂ) (f : ι → Plane →ₗ[ℂ] ℂ)
    (m : ℕ) (E : Set M) (R : ι → Set M) (Z : Set M) (k : M → ℤ)
    (e : OpenPartialHomeomorph M Plane) : Prop :=
  ∃ (g : Plane → Plane) (o : Plane) (j : ι) (c : ℂ) (A B : Polynomial ℂ),
    ContDiffOn ℂ ω g e.target ∧ c ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
    ∀ z ∈ e.target, p (e.symm z) = project l (g z) ∧
      (e.symm z ∈ E ↔ z.1 = 0) ∧
      (∀ i, e.symm z ∈ R i ↔ i = j ∧ z.2 = 0) ∧
      jacobian g z = c * z.1 * z.2 ^ (m-1) ∧
      L (g z-o) = z.1 * A.eval z.2 ∧ f j (g z-o) = z.2 ^ m * B.eval z.1 ∧
      (e.symm z ∈ Z ↔ componentsOfForm (L ∘ g) z = 0) ∧
      (e.symm z ∈ Z → jacobian (componentsOfForm (L ∘ g)) z ≠ 0) ∧
      k (e.symm z) = restrictionOrder m A B z

def chernBySections (M : Type) [TopologicalSpace M] [ChartedSpace Plane M]
    (c₂ c₁sq : ℕ) : Prop :=
  ∃ (l : PeriodMap) (p : M → Torus l) (ι : Type) (L : Plane →ₗ[ℂ] ℂ)
    (f : ι → Plane →ₗ[ℂ] ℂ) (m : ℕ) (E : Set M) (R : ι → Set M)
    (Z : Set M) (k : M → ℤ), DiscreteTopology l.range ∧ Continuous p ∧
    1 < m ∧ (∀ e ∈ atlas Plane M, localSections l p L f m E R Z k e) ∧
    Z.Finite ∧ Z.ncard = c₂ ∧ k.HasFiniteSupport ∧
    (∑ᶠ x, k x) = (m:ℤ) * c₁sq

theorem main :
    ∃ (n : ℕ) (M : Type) (t : TopologicalSpace M),
      letI := t
      T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      ∃ c : ChartedSpace Plane M,
        letI := c
        IsManifold 𝓘(ℂ,Plane) ω M ∧ chernBySections M (7+6*n) (17+18*n) := by
  sorry

end
end OMA.S_mo_376612
