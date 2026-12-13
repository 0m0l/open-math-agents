import OMAStatements.S_mo_334845

/-!
Visibilité dans un verger de Poisson, question Q1 de Joseph O'Rourke.
Énoncé formalisé par @journeyseeker29-dotcom. La densité limite vient de
l'heuristique d'Anders Kaseorg, qui reprend la constante proposée par fedja.
Lauge Gregers Hedegaard a traité le plan complet dans son mémoire de 2019.
Le modèle ici est celui du premier quadrant. Le paramètre t vaut d*r*s,
où s est la distance au centre de l'arbre inséré. L'angle est moyenné dans
le quadrant. Les deux étapes séparent l'identité de Mecke et sa majoration
intégrable de la limite ponctuelle issue des ombres angulaires.
Source: https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard
-/
namespace OMA.R_mo_334845_R1

open OMA.S_mo_334845 MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

def H1 : Prop := ∀ d : ℝ≥0, 0 < d →
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r ^ 2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
        ENNReal.ofReal ((Real.pi / (2 * (d : ℝ))) * ∫ t in Ioi 0, F r t)) ∧
    AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F r t‖ ≤ 3 * (t * Real.exp (-(1/18 : ℝ)*t))

def H2 : Prop := ∀ d : ℝ≥0, 0 < d →
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}
  ∀ t : ℝ, 0 < t → Tendsto (fun r => F r t) (𝓝[>] 0)
    (𝓝 (t * (1+t) * Real.exp (-2*t)))

theorem integrable_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^n * Real.exp (-b*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hb
  simpa only [Real.rpow_natCast, Real.rpow_one] using h

theorem expected_radial_integral :
    (∫ t : ℝ in Ioi 0, t * (1 + t) * Real.exp (-2*t)) = 1/2 := by
  have h₁ := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have g₂ : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have g₃ : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  norm_num [Real.rpow_one, Real.rpow_two, g₂, g₃] at h₁ h₂
  have he : (fun t : ℝ => t*(1+t)*Real.exp (-2*t)) =
      fun t => t^1*Real.exp (-2*t) + t^2*Real.exp (-2*t) := by
    funext t
    ring
  rw [he, integral_add (integrable_moment 1 (by norm_num : (0:ℝ)<2))
                        (integrable_moment 2 (by norm_num : (0:ℝ)<2))]
  simp only [pow_one, neg_mul]
  linarith


theorem main : H1 → H2 → type_of% @OMA.S_mo_334845.main := by
  intro hmecke hshadow d hd
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}

  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r ^ 2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
        ENNReal.ofReal ((Real.pi / (2 * (d : ℝ))) * ∫ t in Ioi 0, F r t)) ∧
    AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F r t‖ ≤ 3 * (t * Real.exp (-(1/18 : ℝ)*t)) := hmecke d hd
  have h₂ : ∀ t : ℝ, 0 < t → Tendsto (fun r => F r t) (𝓝[>] 0)
    (𝓝 (t * (1+t) * Real.exp (-2*t))) := hshadow d hd
  have hb : IntegrableOn (fun t : ℝ => 3 * (t * Real.exp (-(1/18:ℝ)*t))) (Ioi 0) := by
    simpa only [IntegrableOn, pow_one, Pi.mul_apply, Pi.ofNat_apply] using
      ((integrable_moment 1 (by norm_num : 0 < (1/18:ℝ))).const_mul (3:ℝ))
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun t : ℝ => 3 * (t * Real.exp (-(1/18:ℝ)*t)))
    (h₁.mono fun _ hr => hr.2.1) (h₁.mono fun _ hr => hr.2.2) hb
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => h₂ t ht)
  rw [expected_radial_integral] at h
  have hscale : (Real.pi / (2 * (d:ℝ))) * (1 / 2) = Real.pi / (4*d) := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  have hs := (ENNReal.continuous_ofReal.tendsto _).comp
       (tendsto_const_nhds.mul h : Tendsto (fun r => (Real.pi / (2 * (d:ℝ))) *
         ∫ t in Ioi 0, F r t) _ _)
  rw [hscale] at hs
  exact hs.congr' (h₁.mono fun _ hr => hr.1.symm)

end OMA.R_mo_334845_R1
