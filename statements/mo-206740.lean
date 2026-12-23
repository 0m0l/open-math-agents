import Mathlib

/-!
# Recovering a distribution from its moments under Carleman's condition

Source: https://mathoverflow.net/questions/206740
Question by Jeff (CC BY-SA).
Credit: @asieke

The question asks for an explicit recovery method, allowing integrals
and limits. We use the standard Hamburger Carleman condition named in
the question. The displayed series in the post has a typo in both the
exponent and the direction of the test. It is the sum of reciprocal
(2n)-th roots of the even moments that must diverge. Here M n is the
square root of moment 2n, so the summands are reciprocal n-th roots of
M n. We include a point mass at zero separately. As in the question,
the moments come from a distribution. The problem is to recover it.

The recursion uses only moments through degree 2(k+l) for l steps
starting at k. Given t and precision k, increase l until the sum of
the l radii reaches |t|. The first two conclusions prove this stops and
certify error at most 2^(-k) for the characteristic function. The third
conclusion is an explicit formula for the entire distribution function,
including at atoms. No moment generating function is assumed.
-/

namespace OMA.S_mo_206740
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

def M (m : ℕ → ℝ) (j : ℕ) := Real.sqrt (m (2*j))

def Carleman (m : ℕ → ℝ) : Prop :=
  m 2 = 0 ∨ ((∀ j, 0 < m (2*j)) ∧ ¬ Summable fun j : ℕ =>
    (M m (j+1))⁻¹ ^ (((j+1 : ℕ) : ℝ)⁻¹))

def radius (m : ℕ → ℝ) (k : ℕ) := M m k / (4 * M m (k+1))

def reach (m : ℕ → ℝ) (k l : ℕ) :=
  ∑ i ∈ Finset.range l, radius m (k+i)

/-- Translate a Taylor polynomial and keep the derivatives of orders below n. -/
def shiftJet (n : ℕ) (h : ℝ) (a : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n-j), (h : ℂ) ^ i / (i.factorial : ℂ) * a (j+i)

/-- Evaluate the longer Taylor jets first. The recursion itself uses no integrals. -/
def walk (m : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℕ → ℕ → ℂ
  | 0 => fun j => Complex.I ^ j * m j
  | l+1 =>
    let h := max (-(radius m k)) (min (radius m k) t)
    shiftJet (k+1) h (walk m (k+1) (t-h) l)

def ready (m : ℕ → ℝ) (t : ℝ) (k l : ℕ) : Prop :=
  m 2 = 0 ∨ |t| ≤ reach m k l

def approx (m : ℕ → ℝ) (t : ℝ) (k l : ℕ) : ℂ :=
  if m 2 = 0 then 1 else walk m k t l 0

def recovered (m : ℕ → ℝ) (t : ℝ) : ℂ :=
  limUnder atTop (fun k : ℕ => approx m t k (sInf {l | ready m t k l}))

/-- Exponentially damped inversion. Scale x by R = (n+1)² and integrate
up to R a + n so that an atom at a is captured in full. -/
def cumulative (m : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  let R := ((n : ℝ)+1)^2
  (∫ y in Iic (R*a+n), (∫ t in Ioi (0 : ℝ),
    Complex.exp ((-1 - (y : ℂ) * Complex.I) * (t : ℂ)) * recovered m (R*t)).re) / Real.pi

theorem main :
    ∀ (m : ℕ → ℝ), Carleman m → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∀ j : ℕ, MemLp id j μ) → (∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) →
      (∀ t k, ∃ l, ready m t k l) ∧
      (∀ t k l, ready m t k l →
        ‖approx m t k l - charFun μ t‖ ≤ (1 / 2 : ℝ)^k) ∧
      recovered m = charFun μ ∧
      (∀ a, Tendsto (cumulative m a) atTop (𝓝 (μ.real (Iic a)))) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ j : ℕ, MemLp id j ν) →
        (∀ j : ℕ, m j = ∫ x, x ^ j ∂ν) → μ = ν := by
  sorry

end
end OMA.S_mo_206740
