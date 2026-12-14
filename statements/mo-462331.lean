import Mathlib

/-!
# Can any right-continuous martingale be approximated by continuous ones?

Source: https://mathoverflow.net/questions/462331
Credit: @jaredwilder

READING CHOICES:
- The asker explicitly sharpens the main problem in a follow-up comment, asking for a proof, from the definition of Skorokhod J1 convergence, that a limit path with a jump forces the approximating paths to have jumps at times converging to that jump time.
- We formalize that precise follow-up request, the pathwise topological obstruction underlying the negative answer, not an independent theorem about existence of martingale couplings or the Skorokhod representation theorem for laws.
- The time domain is an arbitrary nondegenerate closed real interval from zero to T, not merely a fixed numerical T.
- Path regularity is cadlag: continuity from the right and existence of a finite limit from the left. For cadlag real-valued paths, a jump at t is equivalent to failure of continuity at t.
- J1 convergence is given by its standard increasing-homeomorphism time-change characterization, with both uniform convergence of the time changes to identity and uniform convergence of the time-changed paths to the limit path.
- The conclusion proves that, from some index onward, every approximating path has a discontinuity at the changed time, and these times tend to t. In the cadlag setting these discontinuities are jumps, as asked in the comment.
- Jump-size convergence, included in an answer, is a separate strengthening and is not asserted here; the asker's follow-up asks only for the existence of nearby jumps.
-/

namespace OMA.S_mo_462331

/-- A path on the closed time interval is right-continuous and has finite left limits. -/
def Cadlag (T : ℝ) (f : Set.Icc (0 : ℝ) T → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
  (∀ t, ∃ a : ℝ, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds a))

/-- For a cadlag path, failure of continuity at t is a jump at t. -/
def HasJump (T : ℝ) (f : Set.Icc (0 : ℝ) T → ℝ)
    (t : Set.Icc (0 : ℝ) T) : Prop :=
  ¬ ContinuousAt f t

/-- J1 convergence cannot erase a jump: time-changed cadlag approximants
must have jumps at times tending to the limit path's jump time. -/
theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (f : Set.Icc (0 : ℝ) T → ℝ)
      (fs : ℕ → Set.Icc (0 : ℝ) T → ℝ),
      Cadlag T f → (∀ n, Cadlag T (fs n)) →
      ∀ (lam : ℕ → (Set.Icc (0 : ℝ) T) ≃ₜ (Set.Icc (0 : ℝ) T)),
        (∀ n, StrictMono (lam n)) →
        TendstoUniformly (fun n s => fs n (lam n s)) f Filter.atTop →
        TendstoUniformly
          (fun n (s : Set.Icc (0 : ℝ) T) => ((lam n s : Set.Icc (0 : ℝ) T) : ℝ))
          (fun s => (s : ℝ)) Filter.atTop →
        ∀ t : Set.Icc (0 : ℝ) T, HasJump T f t →
          ∃ ts : ℕ → Set.Icc (0 : ℝ) T,
            Filter.Tendsto ts Filter.atTop (nhds t) ∧
            ∀ᶠ n : ℕ in Filter.atTop, HasJump T (fs n) (ts n) := by
  sorry

end OMA.S_mo_462331
