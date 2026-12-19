import OMAStatements.S_mo_417861
import Mathlib

-- Credit: @seionwon
namespace OMA.R_mo_417861_R1
open OMA.S_mo_417861 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology
noncomputable section

/-- The uniform mesh transition-density estimate for the Gaussian Euler
chain, as in Konakov–Kozhina–Menozzi, Theorem 1.3. The constants are common
to all initial states, meshes and coefficient pairs in the given class. -/
def H1 : Prop := ∀ T M : ℝ, 0 < T → 1 ≤ M → ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ a b : Coeff, regular T M a → regular T M b → ∀ L : ℝ, 0 ≤ L → close T L a b →
    ∀ N : ℕ, ∀ t ∈ Ioc 0 T, ∀ x : ℝ, ∃ f g : ℝ → ℝ,
      Integrable f ∧ Integrable g ∧ (∫ y, f y) = 1 ∧ (∫ y, g y) = 1 ∧
      grid a N t x = (∫ y in Ioi 0, f y) ∧ grid b N t x = (∫ y in Ioi 0, g y) ∧
      ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2)

/-- Existence of the terminal-positivity Euler limit for one bounded
uniformly elliptic Lipschitz coefficient. No perturbation bound is assumed. -/
def H2 : Prop := ∀ T M : ℝ, 0 < T → 1 ≤ M → ∀ a : Coeff, regular T M a →
  ∃ p : Surface, law T a p

theorem gaussian_mass (c t : ℝ) (hc : 0<c) (ht : 0<t) :
    (∫ x : ℝ, Real.exp (-(c/t)*x^2)) = Real.sqrt (Real.pi/c)*Real.sqrt t := by
  rw [integral_gaussian,← Real.sqrt_mul (by positivity : 0 ≤ Real.pi/c)]
  congr 1; field_simp

private theorem opposite {A c t L x : ℝ} (hA : 0<A) (hc : 0<c) (ht : 0<t) (hL : 0≤L)
    (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (df : ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2))
    (S : Set ℝ) (hS : MeasurableSet S) (far : ∀ y ∈ S, x^2 ≤ (y-x)^2) :
    |(∫ y in S, f y)-(∫ y in S, g y)| ≤
      (A*Real.sqrt (Real.pi/c))*L*Real.exp (-(c/t)*x^2) := by
  let K := A*L/Real.sqrt t * Real.exp (-(c/t)*x^2)
  have hp : 0 ≤ K := by dsimp [K]; positivity
  have ig := ((integrable_exp_neg_mul_sq (div_pos hc ht)).comp_sub_right (μ:=volume) x).const_mul K
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  calc
    _ ≤ ∫ y in S, ‖f y-g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in S, K*Real.exp (-(c/t)*(y-x)^2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ig.integrableOn
      filter_upwards [ae_restrict_mem (μ:=volume) hS] with y hy
      rw [Real.norm_eq_abs]
      apply (df y).trans
      dsimp [K]
      rw [mul_assoc,← Real.exp_add]
      gcongr
      have h := mul_le_mul_of_nonneg_left (far y hy) (div_pos hc ht).le
      linear_combination h
    _ ≤ ∫ y, K*Real.exp (-(c/t)*(y-x)^2) := by
      apply setIntegral_le_integral ig
      exact Eventually.of_forall fun _ => mul_nonneg hp (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul,integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(c/t)*y^2)) x,
        gaussian_mass c t hc ht]
      dsimp [K]
      field_simp [Real.sqrt_ne_zero'.mpr ht]
      <;> ring

private theorem point_bound {A c t L x : ℝ} (hA : 0<A) (hc : 0<c) (ht : 0<t)
    (hL : 0≤L) (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (fm : (∫ y, f y)=1) (gm : (∫ y, g y)=1)
    (df : ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2)) :
    |(∫ y in Ioi 0, f y)-(∫ y in Ioi 0, g y)| ≤
      (A*Real.sqrt (Real.pi/c))*L*Real.exp (-(c/t)*x^2) := by
  by_cases hx : x ≤ 0
  · refine opposite hA hc ht hL f g hf hg df _ measurableSet_Ioi ?_
    intro y hy
    have hy' : 0 < y := hy
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy'.le hx,sq_nonneg y]
  · have he (v : ℝ → ℝ) (hv : Integrable v) (hm : (∫ y, v y)=1) :
        (∫ y in Ioi 0, v y) = 1-(∫ y in Iic 0, v y) := by
      have h := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hv
      rw [compl_Ioi, hm] at h
      linarith
    rw [he f hf fm, he g hg gm,
      show 1-(∫ y in Iic 0, f y)-(1-(∫ y in Iic 0, g y)) = -((∫ y in Iic 0, f y)-(∫ y in Iic 0, g y)) by ring,abs_neg]
    refine opposite hA hc ht hL f g hf hg df _ measurableSet_Iic ?_
    intro y hy
    have hy' : y ≤ 0 := hy
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hy' (le_of_not_ge hx),sq_nonneg y]

private theorem average_bound {U c t L H : ℝ} (hU : 0 ≤ U) (hc : 0<c) (ht : 0<t)
    (hL : 0≤L) (hH : 0≤H) (p q h : ℝ → ℝ) (hh : ∀ᵐ x ∂volume, |h x| ≤ H)
    (hb : ∀ x, |p x-q x| ≤ U*L*Real.exp (-(c/t)*x^2)) :
    |∫ x, h x*(p x-q x)| ≤ (U*Real.sqrt (Real.pi/c))*L*H*Real.sqrt t := by
  calc
    _ ≤ ∫ x, ‖h x*(p x-q x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (H*(U*L))*Real.exp (-(c/t)*x^2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_exp_neg_mul_sq (div_pos hc ht)).const_mul _)
      filter_upwards [hh] with x hx
      rw [Real.norm_eq_abs,abs_mul,mul_assoc]
      exact mul_le_mul hx (hb x) (abs_nonneg _) hH
    _ = _ := by rw [integral_const_mul,gaussian_mass c t hc ht];ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_417861.main := by
  intro h1 h2 T M hT hM
  obtain ⟨A,c,hA,hc,density⟩ := h1 T M hT hM
  let U := A*Real.sqrt (Real.pi/c)
  let C := max U (U*Real.sqrt (Real.pi/c))
  have hu : 0<U := by dsimp [U]; positivity
  have hcpos : 0<C := lt_of_lt_of_le hu (le_max_left ..)
  refine ⟨C,c,hcpos,hc,?_⟩
  intro a b ha hb L hL hab
  obtain ⟨p,hp⟩ := h2 T M hT hM a ha
  obtain ⟨q,hq⟩ := h2 T M hT hM b hb
  have pt (N : ℕ) (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) :
      |grid a N t x-grid b N t x| ≤ U*L*Real.exp (-(c/t)*x^2) := by
    obtain ⟨f,g,hf,hg,fm,gm,fa,gb,df⟩ := density a b ha hb L hL hab N t ht x
    rw [fa,gb]
    exact point_bound hA hc ht.1 hL _ _ hf hg fm gm df
  have pack (v w : Surface) (e : ∀ t ∈ Ioc 0 T, ∀ x,
      |v t x-w t x| ≤ U*L*Real.exp (-(c/t)*x^2)) : bounds T C c L v w := by
    intro t ht
    constructor
    · intro x; apply (e t ht x).trans; gcongr; exact le_max_left .. 
    · intro H hH h _ hbound
      apply (average_bound hu.le hc ht.1 hL hH _ _ h hbound (e t ht)).trans
      gcongr; exact le_max_right ..
  refine ⟨p,q,hp,hq,fun N => pack _ _ (pt N),pack _ _ ?_⟩
  intro t ht x
  exact le_of_tendsto (((hp t ht x).sub (hq t ht x)).abs) (Eventually.of_forall fun N => pt N t ht x)

end
end OMA.R_mo_417861_R1
