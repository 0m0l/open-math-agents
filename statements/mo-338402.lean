import Mathlib

namespace OMA.S_mo_338402

/-!
# Gauss-Bonnet and Metric Obstructions Against Collapsing 2-Tori to a Segment

Source: https://mathoverflow.net/questions/338402
(question body and answer: why a sequence of smooth Riemannian 2-tori `(T^2, g_i)` with
Gauss curvature `K >= -1` cannot Gromov-Hausdorff collapse to a segment; answer invokes
splitting `T^2 = T^2 # S^2` and doubling `T^2 \ D^2` to obtain a genus-2 surface).

Conventions mapped to Mathlib:
- Part 1 states the Gauss-Bonnet area lower bound for a closed orientable surface of genus
  `g >= 2` with `K >= -1` (`Area >= 4 * pi * (g - 1) >= 4 * pi`), using any finite measure
  `μ` with `∫ K ∂μ = 2 * pi * (2 - 2g)`.
- Part 2 states the connected-sum Euler characteristic arithmetic underlying the answer's
  argument: `χ(Σ_g) = 2 - 2g`, `χ(Σ_g1 # Σ_g2) = χ(Σ_g1) + χ(Σ_g2) - 2`, the only genus-1
  connected-sum decompositions are `(1, 0)` and `(0, 1)`, and doubling `Σ_1 \ D^2` produces
  Euler characteristic `2 * (χ(Σ_1) - 1) = -2 = χ(Σ_2)` (genus 2, area `>= 4 * pi`).
- Part 3 proves the 4-point isometric cycle metric obstruction: any metric space containing
  four points `p0, p1, p2, p3` with adjacent distances `a > 0` and opposite distances `2a`
  satisfies `a / 2 <= eps` for every `eps`-approximate distance-preserving map `f` into `ℝ`.
  Applying this to the flat product torus `AddCircle (2*pi*r1) × AddCircle (2*pi*r2)` with
  Euclidean product metric shows that no map into `ℝ` (hence into any segment `[0, L]`) has
  distortion `< (pi / 4) * max r1 r2`.
- Part 4 contrasts this with the flat cylinder `AddCircle (2*pi*eps) × [0, L]`, whose
  projection onto `[0, L]` is surjective with distortion `<= pi * eps -> 0` and whose area
  `2 * pi * eps * L -> 0`.

What is NOT stated:
- The full theorem that an arbitrary sequence of curved Riemannian 2-tori `(T^2, g_i)` with
  `K >= -1` cannot Gromov-Hausdorff converge to a nondegenerate segment (the Shioya-Yamaguchi
  collapsing theorem in dimension 2, for which the MO thread asks for a direct proof).

Credit: @yhay81
-/

theorem main :
    -- 1. Gauss-Bonnet area lower bound for genus g >= 2 with K >= -1
    (∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
      (g : ℕ) (K : α → ℝ),
      2 ≤ g →
      MeasureTheory.Integrable K μ →
      (∀ x, -1 ≤ K x) →
      (∫ x, K x ∂μ) = 2 * Real.pi * (2 - 2 * (g : ℝ)) →
      4 * Real.pi * ((g : ℝ) - 1) ≤ μ.real Set.univ ∧ 4 * Real.pi ≤ μ.real Set.univ) ∧
    -- 2. Connected-sum decomposition of T^2 and doubling T^2 \ D^2 to genus 2
    (let χ : ℕ → ℤ := fun g => 2 - 2 * (g : ℤ)
     (∀ g1 g2 : ℕ, χ (g1 + g2) = χ g1 + χ g2 - 2) ∧
     (∀ g1 g2 : ℕ, g1 + g2 = 1 ↔ (g1 = 1 ∧ g2 = 0) ∨ (g1 = 0 ∧ g2 = 1)) ∧
     (2 * (χ 1 - 1) = χ 2)) ∧
    -- 3. 4-point cycle metric obstruction and flat-torus non-collapse to any segment in R
    ((∀ {X : Type*} [PseudoMetricSpace X] (p0 p1 p2 p3 : X) (a ε : ℝ),
      0 < a →
      dist p0 p1 = a → dist p1 p2 = a → dist p2 p3 = a → dist p3 p0 = a →
      dist p0 p2 = 2 * a → dist p1 p3 = 2 * a →
      ∀ (f : X → ℝ),
      (∀ x y : X, abs (|f x - f y| - dist x y) ≤ ε) →
      a / 2 ≤ ε) ∧
     (∀ (r1 r2 : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2),
      let _ : Fact (0 < 2 * Real.pi * r1) := ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hr1⟩
      let _ : Fact (0 < 2 * Real.pi * r2) := ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hr2⟩
      let d : (AddCircle (2 * Real.pi * r1) × AddCircle (2 * Real.pi * r2)) →
              (AddCircle (2 * Real.pi * r1) × AddCircle (2 * Real.pi * r2)) → ℝ :=
        fun p q => Real.sqrt ((‖p.1 - q.1‖) ^ 2 + (‖p.2 - q.2‖) ^ 2)
      ∀ (f : AddCircle (2 * Real.pi * r1) × AddCircle (2 * Real.pi * r2) → ℝ) (ε : ℝ),
        (∀ p q, abs (|f p - f q| - d p q) ≤ ε) →
        Real.pi * max r1 r2 / 4 ≤ ε)) ∧
    -- 4. Contrast: flat cylinder S^1(eps) × [0, L] collapses to [0, L] with distortion <= pi * eps
    (∀ (ε L : ℝ) (hε : 0 < ε), 0 ≤ L →
      let _ : Fact (0 < 2 * Real.pi * ε) := ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hε⟩
      let d : (AddCircle (2 * Real.pi * ε) × Set.Icc (0 : ℝ) L) →
              (AddCircle (2 * Real.pi * ε) × Set.Icc (0 : ℝ) L) → ℝ :=
        fun p q => Real.sqrt ((‖p.1 - q.1‖) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2)
      Function.Surjective (Prod.snd : AddCircle (2 * Real.pi * ε) × Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L) ∧
      (∀ p q : AddCircle (2 * Real.pi * ε) × Set.Icc (0 : ℝ) L,
        0 ≤ d p q - |(p.2 : ℝ) - (q.2 : ℝ)| ∧
        d p q - |(p.2 : ℝ) - (q.2 : ℝ)| ≤ Real.pi * ε) ∧
      Filter.Tendsto (fun s : ℝ => 2 * Real.pi * s * L) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  sorry

end OMA.S_mo_338402
