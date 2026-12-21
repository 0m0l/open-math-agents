import OMAReductions.R_mo_387490_R1

/-!
# Moment matching and an explicit one-variable profile

For a compact finite log-affine envelope, match the first three moments with a
two-sided exponential law whose mode is `b` and whose two tail scales are
`s/(1+a)` and `s/(1-a)`. Its known moment generating function removes the
optimization over tilts. The second step tests a fixed explicit function
against the envelope. It is a linear integral inequality once the three
moments have been fixed.
-/

noncomputable section

namespace Mo387490ThreeMoments

open MeasureTheory Real Set OMA.S_mo_387490
open scoped ENNReal

theorem optimizer_spec (z : ℝ) :
    let p := z/(1+sqrt (1+z^2));
    (-1 : ℝ) < p ∧ p < 1 ∧
    (1-(p)^2)*(1+sqrt (1+z^2))=2 ∧
    p*z=sqrt (1+z^2)-1 := by
  dsimp only
  let D := sqrt (1+z^2)
  have h : D^2=1+z^2 := Real.sq_sqrt (by positivity)
  have hD : 0≤D := Real.sqrt_nonneg _
  have hd : 0<1+D := by linarith
  change -1<z/(1+D) ∧ z/(1+D)<1 ∧ (1-(z/(1+D))^2)*(1+D)=2 ∧ z/(1+D)*z=D-1
  refine ⟨(lt_div_iff₀ hd).mpr ?_,(div_lt_iff₀ hd).mpr ?_,?_,?_⟩
  · nlinarith [sq_nonneg (z+D)]
  · nlinarith [sq_nonneg (z-D)]
  · field_simp [hd.ne'];nlinarith
  · field_simp [hd.ne'];nlinarith

theorem moment_at_optimizer {a b s x : ℝ} (hs : 0<s) :
    let z := (x-b)/s
    let p := z/(1+sqrt (1+z^2))
    let c := (p-a)/s
    exp (-(c*x))*(exp (c*b)*((1-a^2)/(1-(a+s*c)^2))) = (1-a^2)*exp (a*z)*((1+sqrt (1+z^2))/2*exp (1-sqrt (1+z^2))) := by
  dsimp only
  let z := (x-b)/s
  let p := z/(1+sqrt (1+z^2))
  have hp := optimizer_spec z
  have hpos : 0<1-p^2 := by
    have h₁ : 0<1+p := by dsimp [p];linarith [hp.1]
    have h₂ : 0<1-p := by dsimp [p];linarith [hp.2.1]
    nlinarith [mul_pos h₁ h₂]
  have harg : a+s*((p-a)/s)=p := by field_simp [hs.ne'];ring
  change exp (-((p-a)/s*x))*(exp ((p-a)/s*b)*((1-a^2)/(1-(a+s*((p-a)/s))^2)))= (1-a^2)*exp (a*z)*((1+sqrt (1+z^2))/2*exp (1-sqrt (1+z^2)))
  rw [harg,←mul_assoc,←exp_add]
  have hex : -((p-a)/s*x)+(p-a)/s*b=a*z+(1-sqrt (1+z^2)) := by
    rw [show -((p-a)/s*x)+(p-a)/s*b=a*z-p*z by dsimp [z];ring,hp.2.2.2]
    ring
  rw [hex,exp_add]
  have hrec : 1/(1-p^2)=(1+sqrt (1+z^2))/2 := by
    apply (div_eq_div_iff hpos.ne' (by norm_num)).mpr
    nlinarith [hp.2.2.1]
  rw [show (1-a^2)/(1-p^2)=(1-a^2)*(1/(1-p^2)) by ring,hrec]
  ring

end Mo387490ThreeMoments

namespace OMA.R_mo_387490_R1_H1_R1

open MeasureTheory Real Set OMA.S_mo_387490 Mo387490ThreeMoments
open scoped ENNReal

/-- A three-moment matching two-sided exponential dominates every finite tilt
of the compact log-affine envelope. -/
def H1 : Prop :=
  ∀ (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m d : ι → ℝ), l<u →
    let g := fun x : ℝ => if x ∈ Icc l u then exp (⨅ i, m i*x+d i) else 0
    ∃ a b s : ℝ, -1<a ∧ a<1 ∧ 0<s ∧ (let L := s/(1+a)
        let R := s/(1-a)
        let μ := b+R-L
        let mass := ∫ x, g x
        (∫ x, x*g x) = mass*μ ∧
        (∫ x, (x-μ)^2*g x) = mass*(L^2+R^2) ∧
        (∫ x, (x-μ)^3*g x) = mass*(2*(R^3-L^3))) ∧
      ∀ c : ℝ, -1<a+s*c → a+s*c<1 →
        (∫⁻ y, ENNReal.ofReal (exp (c*y)*g y)) ≤
          (∫⁻ y, ENNReal.ofReal (g y)) *
            ENNReal.ofReal (exp (c*b)*((1-a^2)/(1-(a+s*c)^2)))

/-- With the moments fixed, integrate the explicitly optimized profile of the
matching law against the compact log-affine envelope. -/
def H2 : Prop :=
  ∀ (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m d : ι → ℝ), l<u →
    let g := fun x : ℝ => if x ∈ Icc l u then exp (⨅ i, m i*x+d i) else 0
    let T := fun (a z : ℝ) => (1-a^2)*exp (a*z)*((1+sqrt (1+z^2))/2*exp (1-sqrt (1+z^2)))
    ∀ a b s : ℝ, -1<a → a<1 → 0<s → (let L := s/(1+a)
        let R := s/(1-a)
        let μ := b+R-L
        let mass := ∫ x, g x
        (∫ x, x*g x) = mass*μ ∧
        (∫ x, (x-μ)^2*g x) = mass*(L^2+R^2) ∧
        (∫ x, (x-μ)^3*g x) = mass*(2*(R^3-L^3))) →
      (∫⁻ x, ENNReal.ofReal (T a ((x-b)/s)) * ENNReal.ofReal (g x)) ≤
        (∫⁻ y, ENNReal.ofReal (g y)) * bConst laplace

theorem main : H1 → H2 → OMA.R_mo_387490_R1.H1 := by
  intro hm ht l u ι _ _ m d hlu
  let g := fun x : ℝ => if x ∈ Icc l u then exp (⨅ i, m i*x+d i) else 0
  let T := fun (a z : ℝ) => (1-a^2)*exp (a*z)*((1+sqrt (1+z^2))/2*exp (1-sqrt (1+z^2)))
  let M := ∫⁻ y, ENNReal.ofReal (g y)
  obtain ⟨a,b,s,hal,har,hs,hmom,hmgf⟩ := hm l u ι m d hlu
  have hpoint (x : ℝ) : phi g x ≤ M * ENNReal.ofReal (T a ((x-b)/s)) := by
    let z := (x-b)/s
    let p := z/(1+sqrt (1+z^2))
    let c := (p-a)/s
    have hac : a+s*c=p := by dsimp [c];field_simp [hs.ne'];ring
    have hp := optimizer_spec z
    have hg := hmgf c (hac ▸ hp.1) (hac ▸ hp.2.1)
    unfold phi
    refine iInf_le_of_le c ?_
    rw [Mo387490DensityBridge.densityTilt_factor]
    simp only [sub_zero]
    calc
      _ ≤ ENNReal.ofReal (exp (-(c*x))) * (M * ENNReal.ofReal
          (exp (c*b)*((1-a^2)/(1-(a+s*c)^2)))) := mul_le_mul_right hg _
      _ = M * ENNReal.ofReal (exp (-(c*x))*(exp (c*b)*((1-a^2)/(1-(a+s*c)^2)))) := by
        rw [mul_left_comm,←ENNReal.ofReal_mul (exp_nonneg _)]
      _ = _ := by rw [moment_at_optimizer hs]
  have hg : Measurable g := by
    have hf : Measurable (fun x : ℝ => ⨅ i, m i*x+d i) := Measurable.iInf (fun i => by fun_prop)
    exact hf.exp.ite measurableSet_Icc measurable_const
  have htest : Measurable (fun x : ℝ => ENNReal.ofReal (T a ((x-b)/s))*ENNReal.ofReal (g x)) :=
    Measurable.mul (by dsimp [T]; fun_prop) hg.ennreal_ofReal
  change bConst g ≤ M^2 * bConst laplace
  calc
    bConst g ≤ ∫⁻ x, M*(ENNReal.ofReal (T a ((x-b)/s))*ENNReal.ofReal (g x)) := by
      apply lintegral_mono;intro x
      dsimp only
      rw [←mul_assoc]
      exact mul_le_mul_left (hpoint x) _
    _ = M*(∫⁻ x, ENNReal.ofReal (T a ((x-b)/s))*ENNReal.ofReal (g x)) :=
      lintegral_const_mul M htest
    _ ≤ M*(M*bConst laplace) := mul_le_mul_right (ht l u ι m d hlu a b s hal har hs hmom) _
    _ = _ := by rw [pow_two,mul_assoc]

end OMA.R_mo_387490_R1_H1_R1

