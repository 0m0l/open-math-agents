import Mathlib

/-!
For the mixed Poisson problem on the unit square, the gradient is represented by
its two real components in the complex plane. The energy space is the completion
of polynomial tests with zero bottom trace in the gradient norm. The volume force
and the pressure on the left edge enter the load, with zero flux on the other two
free edges. The unknown gradient never enters the formula for the bound.

For each dyadic square, two pairs of energy optimizations over rational
polynomials recover the average gradient. The tail suprema of their lengths
are finite upper bounds that decrease to the actual gradient length almost
everywhere. Each energy supremum is a limit of finite maxima of explicit
polynomial moments of the given data. The energy gap gives a certified error
for every individual polynomial and probe.

Source: https://mathoverflow.net/questions/265362
Credit: @dzako.
-/

namespace OMA.S_mo_265362
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Field := Lp ℂ 2 (volume : Measure Plane)
abbrev Poly := (ℕ × ℕ) →₀ ℚ

def square : Set Plane := Icc (0,0) (1,1)
def mon (k : ℕ × ℕ) (z : Plane) : ℝ := z.1^k.1*z.2^(k.2+1)
def gradMon (k : ℕ × ℕ) (z : Plane) : ℂ :=
  ((k.1*z.1^(k.1-1)*z.2^(k.2+1) : ℝ) : ℂ) +
    (((k.2+1:ℕ)*z.1^k.1*z.2^k.2 : ℝ) : ℂ)*Complex.I

def monField (k : ℕ × ℕ) : Field :=
  let f := square.indicator (gradMon k)
  have hc : Continuous (gradMon k) := by
    unfold gradMon
    fun_prop
  have hs : IsCompact square := isCompact_Icc
  have hm : MeasurableSet square := hs.measurableSet
  have hcpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hs support_indicator_subset
  have hL : MemLp f 2 volume := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
    apply hcpt.memLp_of_bound (hc.measurable.indicator hm).aestronglyMeasurable (max C 0)
    filter_upwards with z
    by_cases hz : z ∈ square
    · simpa [f,hz] using (hC z hz).trans (le_max_left C 0)
    · simp [f,hz]
  hL.toLp f

def grad : Poly →ₗ[ℚ] Field := Finsupp.linearCombination ℚ monField
def value (q : Poly) (z : Plane) : ℝ := q.sum (fun k a => (a:ℝ)*mon k z)
def load (F : Plane → ℝ) (P : ℝ → ℝ) (q : Poly) : ℝ :=
  (∫ z in square, F z * value q z) + ∫ y in Icc (0:ℝ) 1, P y * value q (0,y)

def weak (F : Plane → ℝ) (P : ℝ → ℝ) (G : Field) : Prop :=
  G ∈ closure (range grad) ∧ ∀ q, inner ℝ G (grad q) = load F P q

def score (F : Plane → ℝ) (P : ℝ → ℝ) (h : Field) (q : Poly) : ℝ :=
  2*(load F P q + inner ℝ h (grad q)) - ‖grad q‖^2

def optimum (F : Plane → ℝ) (P : ℝ → ℝ) (h : Field) : ℝ :=
  sSup (range (score F P h))

def response (F : Plane → ℝ) (P : ℝ → ℝ) (h : Field) : ℝ :=
  (optimum F P h - optimum F P (-h))/4

def radius (n : ℕ) : ℝ := (1/2:ℝ)^n
def box (z : Plane) (n : ℕ) := closedBall z (radius n)
def probe (z : Plane) (n : ℕ) (c : ℂ) : Field :=
  indicatorConstLp 2 measurableSet_closedBall (isCompact_closedBall z (radius n)).measure_ne_top c

def dataAverage (F : Plane → ℝ) (P : ℝ → ℝ) (z : Plane) (n : ℕ) : ℂ :=
  (volume.real (box z n))⁻¹ •
    (⟨response F P (probe z n 1), response F P (probe z n Complex.I)⟩ : ℂ)

def bound (F : Plane → ℝ) (P : ℝ → ℝ) (z : Plane) (m : ℕ) : ℝ :=
  sSup (range fun n : ℕ => ‖dataAverage F P z (m+n)‖)

def best (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => s 0
  | n+1 => max (best s n) (s (n+1))

theorem main : ∀ (F : Plane → ℝ) (P : ℝ → ℝ) (G : Field), weak F P G →
    (∀ h, BddAbove (range (score F P h)) ∧ response F P h = inner ℝ h G) ∧
    (optimum F P 0 = ‖G‖^2 ∧ ∀ q h, |response F P h - inner ℝ h (grad q)| ≤
      ‖h‖ * Real.sqrt (optimum F P 0 - score F P 0 q)) ∧
    (load F P (Finsupp.single (0,0) 1) =
      (∫ z in square, F z * z.2) + ∫ y in Icc (0:ℝ) 1, P y * y) ∧
    (∃ e : ℕ → Poly, Function.Surjective e ∧ ∀ h,
      Tendsto (best (fun i => score F P h (e i))) atTop (𝓝 (optimum F P h))) ∧
    (∀ z n, dataAverage F P z n = ⨍ y in box z n, G y) ∧
    (∀ᵐ z ∂(volume : Measure Plane),
      Tendsto (dataAverage F P z) atTop (𝓝 (G z)) ∧
      (∀ m, BddAbove (range fun n : ℕ => ‖dataAverage F P z (m+n)‖) ∧
        ‖G z‖ ≤ bound F P z m) ∧
      Antitone (bound F P z) ∧ Tendsto (bound F P z) atTop (𝓝 ‖G z‖)) := by
  sorry

end
end OMA.S_mo_265362
