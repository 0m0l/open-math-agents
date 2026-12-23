import Mathlib

/-!
https://mathoverflow.net/questions/453969

The question asks for the pointwise limits of the two marginal CDFs
of the maximum and minimum of the individually standardized uniform
order statistics. The product of Lebesgue measures restricted to
[0,1] is the law of the independent uniform sample. The event that the
kth order statistic is at most a threshold is written as the event
that at least k sample values are at most that threshold. The sample
size is n and the ranks are 1 through n. The formulas for the means and
standard deviations are the ones in the question. At each fixed real
threshold the upper CDF tends to zero and the lower CDF tends to one.
So the limits the asker asked for in the comments are degenerate: Y_n tends
to +∞ and Z_n tends to -∞ in probability. Non-degenerate limits would need
further centering and scaling, which is not formalized here.
Not settled on MathOverflow: a comment by Matt F. conjectured these limits,
and the posted answers do not prove them.
Credit: @mjkang-estrella
-/

open Filter Topology Set MeasureTheory

namespace OMA.S_mo_453969

noncomputable def uniformSample (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 1))

noncomputable def countLE {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => x i ≤ a)).card

noncomputable def mean (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ) + 1)

noncomputable def deviation (n k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) /
    (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)))

noncomputable def threshold (n k : ℕ) (t : ℝ) : ℝ :=
  mean n k + t * deviation n k

noncomputable def upperCDF (n : ℕ) (t : ℝ) : ℝ :=
  (uniformSample n).real {x | ∀ k : Fin n, k.val + 1 ≤ countLE x (threshold n (k.val + 1) t)}

noncomputable def lowerCDF (n : ℕ) (t : ℝ) : ℝ :=
  (uniformSample n).real {x | ∃ k : Fin n, k.val + 1 ≤ countLE x (threshold n (k.val + 1) t)}

theorem main : ∀ y z : ℝ,
    Tendsto (fun n : ℕ => upperCDF n y) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => lowerCDF n z) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_453969
