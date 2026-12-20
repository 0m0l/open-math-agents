import OMAReductions.R_mo_203935_R1

/-! Fourth-dimensional spherical local limit with its first central correction.

Source: https://mathoverflow.net/questions/203935

Credit: @seionwon

-/

namespace OMA.Polyakov

open MeasureTheory

open scoped BigOperators Topology Real

noncomputable def diskSeries (v : ℂ) : ℂ :=
  ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))



end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def energy (t : Fin 4 → ℝ) : ℝ := ∑ i, (t i)^2
noncomputable def phase (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (I*(2*(R : ℂ))*(t 0 : ℂ))
noncomputable def heat (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-s*(energy t : ℂ) + I*(2*(R : ℂ))*(t 0 : ℂ))

theorem heat_factor (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    heat s R t = phase R t * Complex.exp (-s*(energy t : ℂ)) := by
  simp [heat,phase,Complex.exp_add,mul_comm]

private theorem heat_form (s : ℂ) (R : ℝ) :
    heat s R = fun t : Fin 4 → ℝ =>
      Complex.exp (-s*∑ i, (t i : ℂ)^2 +
        ∑ i : Fin 4, (if i=0 then I*(2*(R : ℂ)) else 0)*(t i : ℂ)) := by
  funext t
  simp [heat,energy,ite_mul]

theorem heat_integrable {s : ℂ} (hs : 0<s.re) (R : ℝ) : Integrable (heat s R) := by
  rw [heat_form]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add hs _

theorem heat_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, heat s R t) = (Real.pi : ℂ)^2*phi R s := by
  rw [heat_form, GaussianFourier.integral_cexp_neg_mul_sum_add hs]
  have hsq : (I*(2*(R : ℂ)))^2 = -4*(R : ℂ)^2 := by
    rw [mul_pow,Complex.I_sq]; ring
  simp only [Fintype.card_fin, Nat.cast_ofNat, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_ite_eq', Finset.mem_univ, if_true,hsq]
  rw [show (4 : ℂ)/2=2 by norm_num,Complex.cpow_ofNat,div_pow]
  have hh : -4*(R : ℂ)^2/(4*s) = -((R : ℂ)^2)/s := by ring
  rw [hh,phi]; ring

theorem heat_norm (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    ‖heat s R t‖=Real.exp (-s.re*energy t) := by
  simp [heat,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem heat_norm_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, ‖heat s R t‖) = Real.pi^2*(s.re⁻¹)^2 := by
  simp only [heat_norm]
  have eq : (fun t : Fin 4 → ℝ => Real.exp (-s.re*energy t)) =
      fun t => ∏ i, Real.exp (-s.re*(t i)^2) := by
    funext t; rw [energy, Finset.mul_sum, Real.exp_sum]
  rw [eq,integral_fintype_prod_volume_eq_pow (ι:=Fin 4) (fun u : ℝ => Real.exp (-s.re*u^2)),
    Fintype.card_fin, integral_gaussian, show (4:ℕ)=2*2 by decide, pow_mul,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hs.le)]
  ring

end OMA.Polyakov

namespace OMA.Polyakov

open MeasureTheory

open scoped BigOperators

noncomputable def profile (N : ℕ) (a : ℝ) : ℂ :=
  (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, phase a t * diskSeries (-(energy t : ℂ)/(N : ℂ))^N



end OMA.Polyakov

/-! The positive one-dimensional angular integral of the spherical multiplier. -/
namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped BigOperators Topology Real

noncomputable def cosMoment (k : ℕ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, Real.cos θ ^ k
noncomputable def angMoment (k : ℕ) : ℝ :=
  (2/Real.pi)*∫ θ in (0:ℝ)..Real.pi, (Real.sin θ)^2 * (Real.cos θ)^k

theorem cosMoment_step (k : ℕ) : cosMoment (k+2)=((k : ℝ)+1)/((k : ℝ)+2)*cosMoment k := by
  simp [cosMoment, integral_cos_pow]

theorem cosMoment_even (k : ℕ) :
    cosMoment (2*k) = Real.pi*((2*k).factorial : ℝ) / (4^k*(k.factorial : ℝ)^2) := by
  induction k with
  | zero => simp [cosMoment]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,cosMoment_step,ih,
      Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k,pow_succ (4 : ℝ)]
    push_cast
    field_simp <;> ring

theorem cosMoment_odd (k : ℕ) : cosMoment (2*k+1)=0 := by
  induction k with
  | zero => simp [cosMoment]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,cosMoment_step,ih,mul_zero]

theorem angMoment_cos (k : ℕ) : angMoment k =
    (2/Real.pi)*(cosMoment k-cosMoment (k+2)) := by
  unfold angMoment cosMoment
  have hi (m : ℕ) : IntervalIntegrable (fun θ : ℝ => Real.cos θ^m) volume 0 Real.pi :=
    (show Continuous (fun θ : ℝ => Real.cos θ^m) by fun_prop).intervalIntegrable ..
  rw [← intervalIntegral.integral_sub (hi k) (hi (k+2))]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Real.sin_sq, pow_add]; ring

theorem angMoment_even (k : ℕ) :
    angMoment (2*k) = ((2*k).factorial : ℝ)/(4^k*(k.factorial : ℝ)*((k+1).factorial : ℝ)) := by
  rw [angMoment_cos,cosMoment_step,cosMoment_even,Nat.factorial_succ k]
  push_cast
  have hf : (k.factorial : ℝ)≠0 := by positivity
  have h₁ : (k : ℝ)+1≠0 := by positivity
  have h₂ : 2*(k : ℝ)+2≠0 := by positivity
  field_simp [Real.pi_ne_zero,hf,h₁,h₂] <;> ring

theorem angMoment_odd (k : ℕ) : angMoment (2*k+1)=0 := by
  rw [angMoment_cos,cosMoment_step,cosMoment_odd]; ring

noncomputable def angTransform (z : ℂ) : ℂ :=
  (2/(Real.pi : ℂ)) * ∫ θ in (0:ℝ)..Real.pi,
    ((Real.sin θ : ℂ)^2)*Complex.exp (z*(Real.cos θ : ℂ))

theorem angTransform_series (z : ℂ) : angTransform z = diskSeries (z^2/4) := by
  let F (k : ℕ) (θ : ℝ) : ℂ := ((Real.sin θ : ℂ)^2)*((z*(Real.cos θ : ℂ))^k/(k.factorial : ℂ))
  let a (k : ℕ) := (2/(Real.pi : ℂ))*∫ θ in (0:ℝ)..Real.pi, F k θ
  let C (k : ℕ) := ‖z‖^k/(k.factorial : ℝ)
  have hC := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hs : HasSum (fun k => ∫ θ in (0:ℝ)..Real.pi, F k θ)
      (∫ θ in (0:ℝ)..Real.pi, ((Real.sin θ : ℂ)^2)*Complex.exp (z*(Real.cos θ : ℂ))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => C k)
    · intro k; dsimp [F]; fun_prop
    · intro k; filter_upwards with θ
      intro _
      have s := Real.abs_sin_le_one θ
      have c := Real.abs_cos_le_one θ
      have c' : ‖z‖*|Real.cos θ|≤‖z‖ := mul_le_of_le_one_right (norm_nonneg _) c
      simp only [F,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) s)).trans
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) c' k) (by positivity)
    · exact Eventually.of_forall fun _ _ => hC.summable
    · exact intervalIntegrable_const
    · filter_upwards with θ
      intro _
      simpa only [F,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z*(Real.cos θ : ℂ))).mul_left ((Real.sin θ : ℂ)^2)
  have has : HasSum a (angTransform z) := hs.mul_left _
  have value (k : ℕ) : a k = (angMoment k : ℂ)*z^k/(k.factorial : ℂ) := by
    have ee : F k = fun θ : ℝ => (z^k/(k.factorial : ℂ))*
        (((Real.sin θ)^2*(Real.cos θ)^k : ℝ) : ℂ) := by
      funext θ; simp only [F, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]; ring
    dsimp only [a]
    rw [ee,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
    simp only [angMoment,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have hev (k : ℕ) : a (2*k) = (z^2/4)^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ)) := by
    rw [value,angMoment_even]
    push_cast
    rw [pow_mul,div_pow]
    have hf : (((2*k).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf] <;> ring
  have hod (k : ℕ) : a (2*k+1)=0 := by rw [value,angMoment_odd]; simp
  have se := has.summable.comp_injective (i:=fun k : ℕ => 2*k) (by intro a b h; dsimp only at h; omega)
  have so := has.summable.comp_injective (i:=fun k : ℕ => 2*k+1) (by intro a b h; dsimp only at h; omega)
  rw [← has.tsum_eq, ← tsum_even_add_odd se so]
  simp only [hev,hod,tsum_zero,add_zero,diskSeries]

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Finset
open scoped BigOperators Topology Real

noncomputable def radTerm (v : ℝ) (k : ℕ) : ℝ :=
  v^k / ((k.factorial : ℝ)*((k+1).factorial : ℝ))
noncomputable def radial (v : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * radTerm v k

theorem radial_cast (v : ℝ) : diskSeries (-(v : ℂ)) = (radial v : ℂ) := by
  rw [radial,Complex.ofReal_tsum,diskSeries]
  apply tsum_congr; intro k
  simp only [radTerm, Complex.ofReal_mul, Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_neg,Complex.ofReal_one]
  rw [show -(v : ℂ)=(-1)*(v : ℂ) by ring,mul_pow]; ring

theorem radTerm_summable {v : ℝ} (hv : 0≤v) : Summable (radTerm v) := by
  apply Summable.of_nonneg_of_le (g:=radTerm v)
    (fun k => by unfold radTerm; positivity) _ (NormedSpace.expSeries_div_hasSum_exp v).summable
  intro k
  have h : (1 : ℝ)≤(k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  unfold radTerm
  rw [← div_div]
  exact div_le_self (by positivity) h

theorem radTerm_antitone {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) : Antitone (radTerm v) := by
  apply antitone_nat_of_succ_le
  intro k
  have e : radTerm v (k+1) = radTerm v k * (v/(((k : ℝ)+1)*((k : ℝ)+2))) := by
    unfold radTerm
    rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_succ]
    push_cast
    have hf : (k.factorial : ℝ)≠0 := by positivity
    have h₁ : (k : ℝ)+1≠0 := by positivity
    have h₂ : (k : ℝ)+1+1≠0 := by positivity
    have h₃ : (k : ℝ)+2≠0 := by positivity
    field_simp [hf,h₁,h₂,h₃] <;> ring
  rw [e]
  apply mul_le_of_le_one_right (by unfold radTerm; positivity)
  apply (div_le_one (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k : ℝ)]

theorem radial_interval {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    1-v/2 ≤ radial v ∧ radial v ≤ 1-v/2+v^2/12 ∧
    |radial v-(1-v/2+v^2/12)|≤v^3/144 := by
  have hs := radTerm_summable h₀
  have ha := radTerm_antitone h₀ h₂
  have h := hs.tendsto_alternating_series_tsum
  have lower := ha.alternating_series_le_tendsto h 1
  have upper := ha.tendsto_le_alternating_series h 1
  have err := alternating_series_error_bound _ ha hs 3
  change _ ≤ radial v at lower
  change radial v ≤ _ at upper
  change |radial v-_| ≤ _ at err
  norm_num [Finset.sum_range_succ,radTerm,Nat.factorial] at lower upper err
  constructor
  · linarith
  constructor
  · linarith
  · convert err using 2 <;> ring

theorem radial_local {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    0≤radial v ∧ radial v ≤ Real.exp (-v/3) := by
  obtain ⟨lo,hi,_⟩ := radial_interval h₀ h₂
  constructor
  · linarith
  · have h := Real.add_one_le_exp (-v/3)
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₂)]

theorem radial_exp_error {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    |radial v-Real.exp (-v/2)+v^2/24| ≤ v^3 := by
  have er := (radial_interval h₀ h₂).2.2
  have hv : |-v/2|≤1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have ex := Real.exp_bound (x:=-v/2) hv (n:=3) (by decide)
  rw [abs_of_nonpos (by linarith : -v/2 ≤ 0)] at ex
  norm_num [Finset.sum_range_succ,Nat.factorial] at ex
  rw [abs_le] at er ex ⊢
  constructor <;> nlinarith [pow_nonneg h₀ 3]

theorem radial_zero : radial 0 = 1 := by
  have := radial_interval (v:=0) (by norm_num) (by norm_num)
  norm_num at this
  exact le_antisymm this.2.1 this.1

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped BigOperators Topology Real

/-- A one-dimensional integration by parts, also valid at complex frequency. -/
theorem angular_parts (z : ℂ) :
    z*angTransform z = (2/(Real.pi : ℂ))*∫ θ in (0:ℝ)..Real.pi,
      (Real.cos θ : ℂ)*Complex.exp (z*(Real.cos θ : ℂ)) := by
  let A (θ : ℝ) : ℂ := Real.sin θ
  let E (θ : ℝ) := Complex.exp (z*(Real.cos θ : ℂ))
  have ha (x : ℝ) : HasDerivAt A (Real.cos x : ℂ) x := (Real.hasDerivAt_sin x).ofReal_comp
  have he (x : ℝ) : HasDerivAt E (E x*(z*(-(Real.sin x : ℂ)))) x := by
    simpa only [E,Complex.ofReal_neg] using (((Real.hasDerivAt_cos x).ofReal_comp.const_mul z).cexp)
  have d (x : ℝ) : HasDerivAt (fun θ => A θ * E θ)
      ((Real.cos x : ℂ)*E x-z*((Real.sin x : ℂ)^2*E x)) x := by
    have h := (ha x).mul (he x)
    convert h using 1 <;> first | rfl | (dsimp only [A]; ring) | ring
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=Real.pi) (fun x _ => d x)
    ((show Continuous (fun x : ℝ => (Real.cos x : ℂ)*E x-z*((Real.sin x : ℂ)^2*E x)) by dsimp [E]; fun_prop).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at int
  · simp only [A, Real.sin_pi, Real.sin_zero,Complex.ofReal_zero,zero_mul,sub_zero] at int
    rw [angTransform]
    calc
      _ = (2/(Real.pi : ℂ))*(z*∫ θ in (0:ℝ)..Real.pi, (Real.sin θ : ℂ)^2*E θ) := by dsimp [E]; ring
      _ = _ := by rw [← sub_eq_zero.mp int]
  all_goals apply Continuous.intervalIntegrable; dsimp [E]; fun_prop

theorem angular_decay (z : ℂ) :
    ‖z‖*‖angTransform z‖ ≤ 2*Real.exp |z.re| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi)
    (C:=Real.exp |z.re|) (f:=fun θ : ℝ => (Real.cos θ : ℂ)*Complex.exp (z*(Real.cos θ : ℂ))) (by
      intro θ _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      apply (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one θ)).trans
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |z.re * Real.cos θ| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
  rw [← norm_mul,angular_parts,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num at h ⊢
  have e : 0 ≤ 2/Real.pi := by positivity
  calc
    _ ≤ 2/Real.pi*(Real.exp |z.re| * Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ e
      simpa [abs_of_pos Real.pi_pos, mul_comm] using h
    _ = _ := by field_simp [Real.pi_ne_zero]

theorem radial_decay {v : ℝ} (hv : 0<v) : |radial v| ≤ (Real.sqrt v)⁻¹ := by
  let z := I*(2*(Real.sqrt v : ℂ))
  have hs : 0<Real.sqrt v := Real.sqrt_pos.mpr hv
  have eq : z^2/4 = -(v : ℂ) := by
    dsimp [z]; rw [mul_pow,Complex.I_sq, mul_pow]
    have hc : (Real.sqrt v : ℂ)^2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv.le
    rw [hc]; ring
  have h := angular_decay z
  rw [angTransform_series,eq,radial_cast] at h
  have hre : z.re=0 := by simp [z,Complex.mul_re,Complex.mul_im]
  have hn : ‖z‖=2*Real.sqrt v := by simp [z,abs_of_pos hs]
  rw [hn,hre,abs_zero,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  rw [← one_div,le_div_iff₀ hs]; nlinarith

theorem radial_tail {v : ℝ} (hv : 1≤v) : |radial v| ≤ 3/4 := by
  by_cases h : v≤2
  · obtain ⟨hz,he⟩ := radial_local (by linarith) h
    rw [abs_of_nonneg hz]
    have h₁ := Real.add_one_le_exp (1/3 : ℝ)
    have h₂ : Real.exp (-v/3) ≤ (Real.exp (1/3))⁻¹ := by
      rw [← Real.exp_neg,Real.exp_le_exp]; linarith
    apply he.trans (h₂.trans _)
    rw [← one_div,div_le_iff₀ (Real.exp_pos _)]; linarith
  · have hs := Real.sq_sqrt (by linarith : 0≤v)
    have hz := Real.sqrt_pos.mpr (by linarith : 0<v)
    apply (radial_decay (by linarith)).trans
    rw [← one_div,div_le_iff₀ hz]
    have hr : (4:ℝ)/3 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    linarith

end OMA.Polyakov

namespace OMA.Polyakov
open Filter Real
open scoped Topology

private theorem unit_power_diff {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (n : ℕ) :
    |a^n-b^n| ≤ |a-b| *n := by
  have h := abs_pow_sub_pow_le a b n
  exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀
    (le_trans (abs_nonneg a) (le_max_left ..)) (max_le ha hb)))

theorem unit_power_linear {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (n : ℕ) :
    |a^n-b^n-(n:ℝ)*b^(n-1)*(a-b)| ≤ (n:ℝ)^2*|a-b|^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have id : a^(n+1)-b^(n+1)-((n+1:ℕ):ℝ)*b^((n+1)-1)*(a-b) =
        b*(a^n-b^n-(n:ℝ)*b^(n-1)*(a-b))+(a-b)*(a^n-b^n) := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring
    rw [id]
    calc
      _ ≤ |b*(a^n-b^n-(n:ℝ)*b^(n-1)*(a-b))|+|(a-b)*(a^n-b^n)| := abs_add_le ..
      _ ≤ (n:ℝ)^2*|a-b|^2+|a-b| *(|a-b| *n) := by
        rw [abs_mul,abs_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hb).trans ih)
          (mul_le_mul_of_nonneg_left (unit_power_diff ha hb n) (abs_nonneg _))
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg |a-b|)]

theorem radial_first_bound {v : ℝ} (hv : 0≤v) (hu : v≤1) :
    |radial v-Real.exp (-v/2)| ≤ 2*v^2 := by
  have h:=radial_exp_error hv (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [sq_nonneg v,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hu)]

theorem radial_power_central {u : ℝ} (hu : 0≤u) :
    Tendsto (fun n : ℕ => (n:ℝ)*(radial (u/n)^n - Real.exp (-u/2))) atTop
      (𝓝 (-(u^2)/24*Real.exp (-u/2))) := by
  let a (n : ℕ) := radial (u/n)
  let b (n : ℕ) := Real.exp (-(u/n)/2)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv : Tendsto (fun n : ℕ => u/(n:ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hi.const_mul u
  have he := (tendsto_order.mp hv).2 1 (by norm_num)
  have hp {n : ℕ} (hn : 1≤n) : b n^n=Real.exp (-u/2) := by
    dsimp only [b]
    rw [← Real.exp_nat_mul]
    congr 1
    have hz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp
  have hbp : Tendsto (fun n : ℕ => b n^(n-1)) atTop (𝓝 (Real.exp (-u/2))) := by
    have hb : Tendsto b atTop (𝓝 1) := by
      have hh := (hv.neg.div_const 2).rexp
      simpa [b] using hh
    apply (show Tendsto (fun n : ℕ => Real.exp (-u/2)/b n) atTop (𝓝 (Real.exp (-u/2))) by
      simpa [Pi.div_def] using (tendsto_const_nhds.div hb (by norm_num : (1 : ℝ)≠0))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_eq_iff (Real.exp_ne_zero _), ← hp hn, ← pow_succ]
    congr 1; omega
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^2*(a n-b n)) atTop (𝓝 (-(u^2)/24)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun n : ℕ => -(u^2)/24-u^3/(n:ℝ)) (h:=fun n : ℕ => -(u^2)/24+u^3/(n:ℝ))
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub (hi.const_mul (u^3)))
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds.add (hi.const_mul (u^3)))
    all_goals
      filter_upwards [eventually_ge_atTop 1,he] with n hn hsmall
      have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have err:=radial_exp_error (div_nonneg hu hn'.le) (by linarith : u/(n:ℝ)≤2)
      rw [abs_le] at err
      dsimp [a,b]
      field_simp [hn'.ne'] at err ⊢ <;> nlinarith
  have herr : Tendsto (fun n : ℕ => (n:ℝ)*(a n^n-b n^n-(n:ℝ)*b n^(n-1)*(a n-b n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g:=fun n : ℕ => 4*u^4/(n:ℝ))
    · filter_upwards [eventually_ge_atTop 1,he] with n hn hsmall
      have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have hz:=div_nonneg hu hn'.le
      have hr:=radial_local hz (by linarith : u/(n:ℝ)≤2)
      have ha : |a n|≤1 := by rw [abs_of_nonneg hr.1]; exact hr.2.trans (Real.exp_le_one_iff.mpr (by linarith))
      have hb : |b n|≤1 := by rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_one_iff.mpr; linarith
      have hdiff:=radial_first_bound hz hsmall.le
      change |a n-b n|≤2*(u/(n:ℝ))^2 at hdiff
      rw [abs_mul,abs_of_pos hn']
      calc
        _ ≤ n*((n:ℝ)^2*|a n-b n|^2) := mul_le_mul_of_nonneg_left (unit_power_linear ha hb n) hn'.le
        _ ≤ n*((n:ℝ)^2*(2*(u/(n:ℝ))^2)^2) := by gcongr
        _ = _ := by field_simp; ring
    · simpa [div_eq_mul_inv] using hi.const_mul (4*u^4)
  have hsum := herr.add (hd.mul hbp)
  apply (show Tendsto _ atTop (𝓝 (-(u^2)/24*Real.exp (-u/2))) by simpa only [zero_add] using hsum).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change _ + _ = _
  rw [← hp hn]
  dsimp only [a]; ring

end OMA.Polyakov

namespace OMA.Polyakov
open Filter Real
open scoped Topology

private theorem poly_exp (u : ℝ) (h : 0≤u) :
    (1+u)^5*Real.exp (-u/6) ≤ (120*6^5)*Real.exp (1/6) := by
  have a:=Real.pow_div_factorial_le_exp _ (show 0≤(1+u)/6 by positivity) 5
  norm_num [Nat.factorial] at a
  have b : (1+u)^5 ≤ (120*6^5)*Real.exp ((1+u)/6) := by
    nlinarith
  apply (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]; congr 2; ring

private theorem geometric_tail (n : ℕ) (hn : 6≤n) :
    (n:ℝ)^4*(3/4 : ℝ)^(n-6) ≤ (24*4^4)*Real.exp (6/4) := by
  have hn' : 0≤(n:ℝ) := Nat.cast_nonneg n
  have l : (3/4 : ℝ) ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4 : ℝ)]
  have a:=Real.pow_div_factorial_le_exp _ (show 0≤(n:ℝ)/4 by positivity) 4
  norm_num [Nat.factorial] at a
  have m : (n:ℝ)^4 ≤ (24*4^4)*Real.exp (n/4) := by nlinarith
  calc
    _ ≤ ((24*4^4)*Real.exp (n/4))*(Real.exp (-1/4))^(n-6) := by
      apply mul_le_mul m (pow_le_pow_left₀ (by norm_num) l _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,Nat.cast_sub hn]
      push_cast; congr 2; ring

private theorem central_dominant {n : ℕ} (hn : 2≤n) {u : ℝ} (hu : 0≤u)
    (hs : u/(n:ℝ)≤1) :
    |(n:ℝ)*(radial (u/n)^n-Real.exp (-u/2))| ≤ 2*u^2*Real.exp (-u/6) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let v:=u/(n:ℝ)
  have hv : 0≤v := div_nonneg hu hp.le
  have hc:=radial_local hv (by dsimp only [v]; linarith : v≤2)
  have he : |Real.exp (-v/2)|≤Real.exp (-v/3) := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]; linarith
  have ha := max_le (show |radial v|≤_ by rw [abs_of_nonneg hc.1]; exact hc.2) he
  have m:=abs_pow_sub_pow_le (radial v) (Real.exp (-v/2)) n
  have ee : Real.exp (-u/2) = Real.exp (-v/2)^n := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [v]; field_simp
  have ep : Real.exp (-v/3)^(n-1)≤Real.exp (-u/6) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_sub (by omega : 1≤n)]
    dsimp [v]; push_cast
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hu' := mul_nonneg hu (sub_nonneg.mpr hn')
    field_simp; nlinarith
  rw [abs_mul,abs_of_pos hp,ee]
  change (n:ℝ)*|radial v^n-Real.exp (-v/2)^n| ≤ _
  calc
    _ ≤ n*((|radial v-Real.exp (-v/2)| *n)*max |radial v| |Real.exp (-v/2)|^(n-1)) :=
      mul_le_mul_of_nonneg_left m hp.le
    _ ≤ n*((2*v^2*n)*Real.exp (-u/6)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply mul_le_mul (mul_le_mul_of_nonneg_right (radial_first_bound hv hs) hp.le) _ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left ..)) ha _).trans ep
    _ = _ := by dsimp [v]; field_simp <;> ring

private theorem outer_dominant {n : ℕ} (hn : 6≤n) {u : ℝ} (hs : 1≤u/(n:ℝ)) :
    (1+u)^3 *((n:ℝ)*|radial (u/n)|^n) ≤ 8*((24*4^4)*Real.exp (6/4)) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hun : (n:ℝ)≤u := by simpa using (le_div_iff₀ hp).mp hs
  have hu : 0<u := lt_of_lt_of_le hp hun
  let v:=u/(n:ℝ)
  have hv : 0<v := div_pos hu hp
  have hz := (radial_decay hv)
  have h6 : |radial v|^6 ≤ (n:ℝ)^3/u^3 := by
    have hsq:=Real.sq_sqrt hv.le
    calc
      _ ≤ (Real.sqrt v)⁻¹^6 := pow_le_pow_left₀ (abs_nonneg _) hz _
      _ = _ := by rw [inv_pow,show (6:ℕ)=2*3 by decide,pow_mul,hsq]; dsimp [v]; rw [div_pow,inv_div]
  have p : |radial v|^n ≤ ((n:ℝ)^3/u^3)*(3/4 : ℝ)^(n-6) := by
    calc
      _ = |radial v|^6*|radial v|^(n-6) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul h6 (pow_le_pow_left₀ (abs_nonneg _) (radial_tail hs) _) (by positivity) (by positivity)
  have h₃ : (1+u)^3 ≤ 8*u^3 := by
    calc
      _ ≤ (2*u)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ ≤ (8*u^3)*((n:ℝ)*(((n:ℝ)^3/u^3)*(3/4 : ℝ)^(n-6))) :=
      mul_le_mul h₃ (mul_le_mul_of_nonneg_left p hp.le) (by positivity) (by positivity)
    _ = 8*((n:ℝ)^4*(3/4 : ℝ)^(n-6)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_tail n hn) (by norm_num)

theorem uniform_power : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 6≤n → ∀ u : ℝ, 0≤u →
    |(n:ℝ)*(radial (u/n)^n-Real.exp (-u/2))| ≤ C/(1+u)^3 := by
  let B:ℝ:=(120*6^5)*Real.exp (1/6)
  let D:ℝ:=8*((24*4^4)*Real.exp (6/4))
  have hB : 0≤B := by dsimp [B]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨2*B+D,by positivity,?_⟩
  intro n hn u hu
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h1 : 1≤1+u := by linarith
  have h3 : (1+u)^3≤(1+u)^4 := pow_le_pow_right₀ h1 (by norm_num)
  have h4 : (1+u)^4≤(1+u)^5 := pow_le_pow_right₀ h1 (by norm_num)
  have E := poly_exp u hu
  rw [le_div_iff₀ (by positivity)]
  by_cases h : u/(n:ℝ)≤1
  · have hu2 : u^2≤(1+u)^2 := pow_le_pow_left₀ hu (by linarith) _
    calc
      _ ≤ (2*u^2*Real.exp (-u/6))*(1+u)^3 :=
        mul_le_mul_of_nonneg_right (central_dominant (by omega) hu h) (by positivity)
      _ ≤ 2*((1+u)^5*Real.exp (-u/6)) := by
        calc
          _ ≤ (2*(1+u)^2*Real.exp (-u/6))*(1+u)^3 := by gcongr
          _ = _ := by ring
      _ ≤ _ := by change _≤2*B+D; change _≤B at E; linarith
  · have hs := (lt_of_not_ge h).le
    have hun : (n:ℝ)≤u := by simpa using (le_div_iff₀ hp).mp hs
    have a:=outer_dominant hn hs
    have expbound : Real.exp (-u/2)≤Real.exp (-u/6) := by rw [Real.exp_le_exp]; linarith
    have b : (1+u)^3*((n:ℝ)*Real.exp (-u/2))≤B := by
      calc
        _ ≤ (1+u)^3*((1+u)*Real.exp (-u/6)) := by gcongr <;> linarith
        _ = (1+u)^4*Real.exp (-u/6) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans E
    have ab:=abs_sub (radial (u/n)^n) (Real.exp (-u/2))
    rw [abs_pow,abs_of_pos (Real.exp_pos _)] at ab
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ ((n:ℝ)*(|radial (u/n)|^n+Real.exp (-u/2)))*(1+u)^3 := by gcongr
      _ = (1+u)^3*((n:ℝ)*|radial (u/n)|^n)+(1+u)^3*((n:ℝ)*Real.exp (-u/2)) := by ring
      _ ≤ _ := by change _≤D at a; linarith

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set
open scoped Topology BigOperators Real

theorem energy_nn (t : Fin 4 → ℝ) : 0≤energy t := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sup (t : Fin 4 → ℝ) : ‖t‖^2≤energy t := by
  have h : ‖t‖≤Real.sqrt (energy t) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f:=fun i : Fin 4 => (t i)^2) (fun i _ => sq_nonneg (t i)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt (energy_nn t)] using pow_le_pow_left₀ (norm_nonneg t) h 2

theorem envelope_integrable (C : ℝ) : Integrable (fun t : Fin 4 → ℝ => C/(1+‖t‖^2)^3) := by
  have h:=integrable_rpow_neg_one_add_norm_sq (E:=Fin 4 → ℝ) (μ:=volume) (r:=6) (by norm_num)
  apply (h.const_mul C).congr
  filter_upwards with t
  rw [show (-(6:ℝ)/2)=-(3:ℝ) by norm_num, Real.rpow_neg (by positivity)]
  norm_num [div_eq_mul_inv]

theorem radial_meas : Measurable radial := by
  change Measurable (fun v : ℝ => ∑' k : ℕ, (-1:ℝ)^k*radTerm v k)
  apply Measurable.tsum
  intro k; unfold radTerm; fun_prop

noncomputable def errorIntegrand (a : ℝ) (n : ℕ) (t : Fin 4 → ℝ) : ℂ :=
  phase a t * (((n:ℝ)*(radial (energy t/n)^n-Real.exp (-(energy t)/2)) : ℝ) : ℂ)
noncomputable def errorLimit (a : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  phase a t * ((-(energy t)^2/24*Real.exp (-(energy t)/2) : ℝ) : ℂ)

theorem error_meas (a : ℝ) (n : ℕ) : Measurable (errorIntegrand a n) := by
  have em : Measurable energy := by unfold energy; fun_prop
  have hm : Measurable (fun t : Fin 4 → ℝ => radial (energy t/n)) :=
    radial_meas.comp (by unfold energy; fun_prop)
  unfold errorIntegrand phase
  fun_prop (disch := first | assumption | unfold energy; fun_prop)

theorem phase_size (a : ℝ) (t : Fin 4 → ℝ) : ‖phase a t‖=1 := by
  simp [phase, Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem error_majorant : ∃ C : ℝ, ∀ n : ℕ, 6≤n → ∀ a t,
    ‖errorIntegrand a n t‖ ≤ C/(1+‖t‖^2)^3 := by
  obtain ⟨C,hC,h⟩:=uniform_power
  refine ⟨C,?_⟩
  intro n hn a t
  simp only [errorIntegrand,norm_mul,phase_size,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [← abs_mul]
  apply (h n hn (energy t) (energy_nn t)).trans
  apply div_le_div_of_nonneg_left hC (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith [energy_sup t] : 1+‖t‖^2 ≤ 1+energy t) 3

theorem error_integrable {n : ℕ} (hn : 6≤n) (a : ℝ) : Integrable (errorIntegrand a n) := by
  obtain ⟨C,h⟩:=error_majorant
  exact (envelope_integrable C).mono' (error_meas a n).aestronglyMeasurable
    (Eventually.of_forall (h n hn a))

theorem error_convergence (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ t, errorIntegrand a n t) atTop (𝓝 (∫ t, errorLimit a t)) := by
  obtain ⟨C,h⟩:=error_majorant
  refine tendsto_integral_filter_of_dominated_convergence (fun t : Fin 4 → ℝ => C/(1+‖t‖^2)^3)
    (Eventually.of_forall fun n => (error_meas a n).aestronglyMeasurable) ?_ (envelope_integrable C) ?_
  · filter_upwards [eventually_ge_atTop 6] with n hn
    exact Eventually.of_forall (h n hn a)
  · filter_upwards with t
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (radial_power_central (energy_nn t))).const_mul (phase a t)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set
open scoped Topology BigOperators Real

private abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem radial_measure (f : ℝ → ℝ) :
    (∫ t : Fin 4 → ℝ, f (energy t)) =
      (4:ℝ)*volume.real (Metric.ball (0:E) 1) *
        ∫ r in Ioi (0:ℝ), r^3*f (r^2) := by
  have en (x : E) : energy (WithLp.ofLp x)=‖x‖^2 := by
    simp only [energy,PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,sq_abs]
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding (fun t => f (energy t))
  calc
    _ = ∫ x : E, f (energy (WithLp.ofLp x)) := h.symm
    _ = ∫ x : E, f (‖x‖^2) := by simp only [en]
    _ = _ := by
      have q := integral_fun_norm_addHaar (volume : Measure E) (fun r : ℝ => f (r^2))
      simpa [smul_eq_mul,mul_assoc] using q

private theorem moment_zero :
    (∫ r in Ioi (0:ℝ), r^3*Real.exp (-(r^2)/2)) = 2 := by
  have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=3) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_one,Real.Gamma_two] at h
  calc
    _ = ∫ x in Ioi (0:ℝ), x^3*Real.exp (-(1/2*x^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro x hx; dsimp only; congr 2; ring
    _ = _ := h

private theorem moment_four :
    (∫ r in Ioi (0:ℝ), r^3*((r^2)^2*Real.exp (-(r^2)/2))) = 48 := by
  have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=7) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_one,Real.Gamma_two] at h
  calc
    _ = ∫ r in Ioi (0:ℝ), r^7*Real.exp (-(1/2)*r^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
      dsimp only
      rw [show -(x^2)/2=-(1/2)*x^2 by ring]; ring
    _ = _ := by simpa using h

theorem energy_moment :
    (∫ t : Fin 4 → ℝ, (energy t)^2*Real.exp (-(energy t)/2)) = 96*Real.pi^2 := by
  have con:=radial_measure (fun u => Real.exp (-u/2))
  have mom:=radial_measure (fun u => u^2*Real.exp (-u/2))
  simp only [moment_zero] at con
  simp only [moment_four] at mom
  have hz:=heat_norm_integral (s:=(1/2 : ℂ)) (by norm_num) 0
  simp only [heat_norm] at hz
  have integral : (∫ t : Fin 4 → ℝ,Real.exp (-(energy t)/2))=4*Real.pi^2 := by
    convert hz using 1
    · apply integral_congr_ae; filter_upwards with t; congr 1; norm_num; ring
    · norm_num; ring
  linarith

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped Topology BigOperators Real

private theorem central_heat (a : ℝ) (t : Fin 4 → ℝ) :
    heat (1/2) a t=phase a t*(Real.exp (-(energy t)/2) : ℝ) := by
  rw [heat_factor,Complex.ofReal_exp]
  push_cast; congr 2; ring

private theorem heat_central_integral (a : ℝ) :
    (∫ t, heat (1/2) a t) = (4*(Real.pi : ℂ)^2)*((Real.exp (-2*a^2) : ℝ) : ℂ) := by
  rw [heat_integral (by norm_num),phi,Complex.ofReal_exp]
  push_cast
  have eq : -((a : ℂ)^2)/(1/2) = -2*(a:ℂ)^2 := by ring
  rw [eq]; norm_num; ring

theorem central_difference {n : ℕ} (hn : 6≤n) (a : ℝ) :
    (n:ℂ)*(profile n a-((Real.exp (-2*a^2) : ℝ):ℂ)) =
      (4*(Real.pi : ℂ)^2)⁻¹ * ∫ t,errorIntegrand a n t := by
  have hnc : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hπ : (4*(Real.pi : ℂ)^2)≠0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))
  have eq (t : Fin 4 → ℝ) :
      phase a t*diskSeries (-(energy t : ℂ)/(n:ℂ))^n =
        (n:ℂ)⁻¹*errorIntegrand a n t + heat (1/2) a t := by
    rw [show -(energy t : ℂ)/(n:ℂ) = -((energy t/(n:ℝ) : ℝ):ℂ) by push_cast; ring,
      radial_cast,central_heat,errorIntegrand]
    push_cast
    field_simp; ring
  rw [profile]
  simp_rw [eq]
  rw [integral_add ((error_integrable hn a).const_mul _) (heat_integrable (by norm_num) a),
    integral_const_mul,heat_central_integral]
  field_simp <;> ring

theorem normalized_error_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(profile n a-((Real.exp (-2*a^2) : ℝ):ℂ))) atTop
      (𝓝 ((4*(Real.pi : ℂ)^2)⁻¹*∫ t,errorLimit a t)) := by
  apply ((error_convergence a).const_mul ((4*(Real.pi : ℂ)^2)⁻¹)).congr'
  filter_upwards [eventually_ge_atTop 6] with n hn; exact (central_difference hn a).symm

theorem central_limit (a : ℝ) :
    Tendsto (fun n : ℕ => profile n a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ):ℂ)) := by
  have inv : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using hh
  let g:ℂ:=Real.exp (-2*a^2)
  have cv := (inv.mul (normalized_error_limit a)).add_const g
  apply (show Tendsto _ atTop (𝓝 g) by simpa only [zero_mul,zero_add] using cv).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnc : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  change (n:ℂ)⁻¹*((n:ℂ)*(profile n a-g))+g=profile n a
  field_simp <;> ring

theorem central_first_correction :
    Tendsto (fun n : ℕ => (n:ℂ)*(profile n 0-1)) atTop (𝓝 (-1)) := by
  have id : errorLimit 0=fun t : Fin 4 → ℝ =>
      ((-(1/24:ℝ)*(energy t^2*Real.exp (-(energy t)/2)) : ℝ):ℂ) := by
    funext t; simp only [errorLimit,phase,Complex.ofReal_zero,mul_zero,zero_mul,
      Complex.exp_zero,one_mul]; congr 1; ring
  have cv:=normalized_error_limit 0
  rw [id,integral_complex_ofReal,integral_const_mul,energy_moment] at cv
  have hp : (Real.pi : ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  norm_num at cv
  convert cv using 1
  congr 1; push_cast; field_simp; ring

end OMA.Polyakov



open OMA.Polyakov

theorem OMA.solution : OMA.R_mo_203935_R1.H2 := ⟨central_limit,central_first_correction⟩
