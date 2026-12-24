import OMAStatements.S_arxiv_2303_13398
import Mathlib

open Complex

 theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  let T := OMA.S_arxiv_2303_13398.magneticTranslate
  have hlin : ∀ (u v : ℤ) (x y : ℝ → ℝ → ℂ) (s t : ℝ),
      T r u v (-(x + y)) s t = -(T r u v x s t + T r u v y s t) := by
    intro u v x y s t
    simp [T, OMA.S_arxiv_2303_13398.magneticTranslate]
    ring
  have hcomp : ∀ (u v x y : ℤ) (ψ : ℝ → ℝ → ℂ) (s t : ℝ),
      T r u v (T r x y ψ) s t =
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          (((x * v - y * u : ℤ) : ℂ) / (2 * (r : ℂ) + 1))) *
          T r (u + x) (v + y) ψ s t := by
    intro u v x y ψ s t
    simp [T, OMA.S_arxiv_2303_13398.magneticTranslate]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · ring_nf
    · congr 1 <;> ring
  simp only [OMA.S_arxiv_2303_13398.curve]
  change -(T r c d (-(T r a b φ + T r (-a) (-b) φ)) p q +
    T r (-c) (-d) (-(T r a b φ + T r (-a) (-b) φ)) p q) = _
  rw [hlin, hlin]
  rw [hcomp c d a b φ p q, hcomp c d (-a) (-b) φ p q,
    hcomp (-c) (-d) a b φ p q, hcomp (-c) (-d) (-a) (-b) φ p q]
  dsimp [T, OMA.S_arxiv_2303_13398.magneticTranslate,
    OMA.S_arxiv_2303_13398.phase]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  ring_nf
