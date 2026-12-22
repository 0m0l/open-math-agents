import Mathlib

/- Source: https://mathoverflow.net/questions/402576
   The centered normal of variance 1/2 in each coordinate gives the
   kernel in the question after dividing by its positive integral.
   Connected positive regions can split under convolution. Along a
   smooth injective path, even an affine function can exhibit arbitrarily
   many sign alternations. For affine data the sign along a path is
   controlled by its projection on the gradient, in particular when
   that projection is monotone. On any straight line, the transverse
   Gaussian average gives a one-variable function to which Gaussian
   variation diminution applies. -/

namespace OMA.S_mo_402576

open MeasureTheory ProbabilityTheory

noncomputable def polynomial (z : ℝ × ℝ) : ℝ := z.1^2 + 1/10 - z.2^4

noncomputable def gaussian : Measure ℝ := gaussianReal 0 (1/2)

noncomputable def heat (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t : ℝ × ℝ, f (z + t) ∂(gaussian.prod gaussian)

noncomputable def point (b : ℝ × ℝ) (θ x y : ℝ) : ℝ × ℝ :=
  b + (x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ)

noncomputable def transverse (f : ℝ × ℝ → ℝ) (b : ℝ × ℝ) (θ x : ℝ) : ℝ :=
  ∫ y : ℝ, f (point b θ x y) ∂gaussian

def alternates (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ u : Fin (n + 1) → ℝ, StrictMono u ∧
    ∀ i : Fin n, f (u i.castSucc) * f (u i.succ) < 0

def affine (a b c : ℝ) (z : ℝ × ℝ) : ℝ := a * z.1 + b * z.2 + c

noncomputable def path (u : ℝ) : ℝ × ℝ := (Real.sin u, u)

theorem main :
    (∀ z, heat polynomial z = z.1^2 - z.2^4 - 3*z.2^2 - 3/20) ∧
    IsConnected {z | 0 < polynomial z} ∧
    ¬ IsConnected {z | 0 < heat polynomial z} ∧
    (∀ a b c z, heat (affine a b c) z = affine a b c z) ∧
    Function.Injective path ∧ ContDiff ℝ ⊤ path ∧
    (∃ u : ℕ → ℝ, StrictMono u ∧
      ∀ n, heat Prod.fst (path (u n)) * heat Prod.fst (path (u (n + 1))) < 0) ∧
    (∀ (a b c : ℝ) (r : ℝ → ℝ × ℝ),
      Monotone (fun u => a * (r u).1 + b * (r u).2) →
        Monotone (fun u => heat (affine a b c) (r u))) ∧
    (∀ (f : ℝ × ℝ → ℝ) (b : ℝ × ℝ) (θ : ℝ),
      (∀ u : ℝ, Integrable
        (fun t : ℝ × ℝ => f (point b θ (u + t.1) t.2)) (gaussian.prod gaussian)) →
      Continuous (transverse f b θ) →
      (∀ u : ℝ, heat f (point b θ u 0) =
        ∫ x : ℝ, transverse f b θ (u + x) ∂gaussian) ∧
      (∀ n, alternates (fun u => heat f (point b θ u 0)) n →
        alternates (transverse f b θ) n)) := by
  sorry

end OMA.S_mo_402576
