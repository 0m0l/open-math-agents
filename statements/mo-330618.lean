import Mathlib
open Real MeasureTheory Set Filter
open scoped Topology
namespace OMA.S_mo_330618
noncomputable section
namespace BesselQuad

/-- Integer-order Bessel J via the classical cosine integral on [0,π]
folded about π/2 by pairing π/2 ± t. -/
def kernel (k : ℤ) (x t : ℝ) : ℝ :=
  cos ((k : ℝ) * t) * cos (x * cos t - (k : ℝ) * (π / 2))

def J (k : ℤ) (x : ℝ) : ℝ :=
  (2 / π) * ∫ t in (0:ℝ)..π / 2, kernel k x t

def quad (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((b - a) / (n : ℝ)) * f (a + (i : ℝ) * ((b - a) / (n : ℝ)))

def sampleJ (m : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (2 / π) * quad (kernel k x) 0 (π / 2) m

def integrand {N : ℕ} (k : Fin N → ℤ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∏ i, J (k i) x) * w x

def approx {N : ℕ} (k : Fin N → ℤ) (w : ℝ → ℝ) (R : ℝ) (n m : ℕ) : ℝ :=
  quad (fun x => (∏ i, sampleJ m (k i) x) * w x) (1/R) R n

def Slow (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ContinuousOn w (Ioi 0) ∧ 0 ≤ C ∧
  (∀ x : ℝ, 0 < x → x ≤ 1 → |w x| ≤ C * x ^ (-(1/2 : ℝ))) ∧
  (∀ x : ℝ, 1 ≤ x → |w x| ≤ C * sqrt x)

def coeff {N : ℕ} (k : Fin N → ℤ) : ℝ :=
  ∏ i, (5 * (1 + |(k i : ℝ)|))

/-- Explicit absolute error including both grids, given a bound W on
the weight and a Lipschitz constant D on [1/R,R]. -/
def Mesh {N : ℕ} (k : Fin N → ℤ) (w : ℝ → ℝ) (C R W D : ℝ) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    let d := (R - 1/R) / (n : ℝ)
    |(∫ x in Ioi (0:ℝ), integrand k w x) - approx k w R n m| ≤
      2 * (C + coeff k * C) / sqrt R +
      (W * (∑ i, (d + (|(k i : ℝ)| + R) * ((π/2) / (m : ℝ)))) + D * d) * (R - 1/R)

def Certified {N : ℕ} (k : Fin N → ℤ) (w : ℝ → ℝ) (C : ℝ) : Prop :=
  IntegrableOn (integrand k w) (Ioi 0) ∧
  (∀ R : ℝ, 1 ≤ R → ∀ W D : ℝ, 0 ≤ W → 0 ≤ D →
    (∀ x ∈ Icc (1/R) R, |w x| ≤ W) →
    (∀ x ∈ Icc (1/R) R, ∀ y ∈ Icc (1/R) R, |w x - w y| ≤ D * |x-y|) →
    Mesh k w C R W D) ∧
  ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      |(∫ x in Ioi (0:ℝ), integrand k w x) - approx k w R n m| <
        2 * (C + coeff k * C) / sqrt R + ε

end BesselQuad
open BesselQuad

/-- Finite cosine sums with truncation control for the example and general
products. For any even count (including two), the rule also handles
conditionally convergent improper integrals. -/
theorem main :
    (∀ R : ℝ, 1 ≤ R → Mesh (N := 4) (fun _ => 0) Real.log 2 R R R) ∧
    Certified (N := 4) (fun _ => 0) Real.log 2 ∧
    (∀ (N : ℕ), Even N → 4 ≤ N → ∀ (k : Fin N → ℤ) (w : ℝ → ℝ) (C : ℝ),
      Slow w C → Certified k w C) ∧
    (∀ (N : ℕ), Even N → ∀ (k : Fin N → ℤ) (w : ℝ → ℝ) (L : ℝ),
      ContinuousOn w (Ioi 0) →
      Tendsto (fun R : ℝ => ∫ x in (1/R)..R, integrand k w x) atTop (𝓝 L) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ᶠ m in atTop,
        |L - approx k w R n m| < ε) := by sorry

end
end OMA.S_mo_330618
