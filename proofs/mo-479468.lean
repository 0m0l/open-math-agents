import OMAStatements.S_mo_479468

open OMA.S_mo_479468
open Mo479468Flat
open scoped Bundle Manifold ContDiff

namespace OMA.P_mo_479468

def a (s t : ℝ) : ℝ := (1 + s^2) * t

lemma vel (c : ℝ → ℝ) (s : ℝ) :
    @Eq ℝ (curveVelocity c s) (deriv c s) := by
  unfold curveVelocity
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ c s) 1 = deriv c s
  rfl

lemma ht (s t : ℝ) : @Eq ℝ (tangentT a s t) (1 + s^2) := by
  unfold tangentT
  rw [vel]
  exact deriv_const_mul_id (1 + s^2)

lemma hv (s t : ℝ) : @Eq ℝ (tangentV a s t) (2 * s * t) := by
  unfold tangentV
  rw [vel]
  unfold a
  rw [deriv_mul_const_field, deriv_const_add]
  simp [deriv_pow_field]

lemma hat (s t : ℝ) : @Eq ℝ (alongT a s t) 0 := by
  unfold alongT alongCurve
  change deriv (fun r : ℝ => coord (tangentT a s r)) t = 0
  rw [show (fun r : ℝ => (coord (tangentT a s r))) = (fun _ => 1+s^2) from funext (ht s)]
  exact deriv_const (x := t) (c := (1+s^2 : ℝ))

lemma hav (s t : ℝ) : @Eq ℝ (alongVofT a s t) (2*s) := by
  unfold alongVofT alongCurve
  change deriv (fun r : ℝ => coord (tangentT a r t)) s = _
  rw [show (fun r : ℝ => coord (tangentT a r t)) = (fun r => 1+r^2) from funext (fun r => ht r t)]
  rw [deriv_const_add, deriv_pow_field]
  norm_num

lemma ha (t : ℝ) :
    @Eq ℝ (alongCurve (fun r => a r t) (fun r => tangentV a r t) 0) (2*t) := by
  unfold alongCurve
  change deriv (fun r : ℝ => coord (tangentV a r t)) 0 = _
  rw [show (fun r : ℝ => coord (tangentV a r t)) = (fun r => 2*r*t) from funext (fun r => hv r t)]
  rw [deriv_mul_const_field, deriv_const_mul_id]

lemma inn (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) :
    inner ℝ u v = coord u * coord v := Real.inner_apply (coord u) (coord v)

lemma htc (s t : ℝ) : coord (tangentT a s t) = 1+s^2 := ht s t
lemma hvc (s t : ℝ) : coord (tangentV a s t) = 2*s*t := hv s t
lemma havc (s t : ℝ) : coord (alongVofT a s t) = 2*s := hav s t
lemma hac (t : ℝ) : coord (alongCurve (fun r => a r t) (fun r => tangentV a r t) 0) = 2*t := ha t

lemma he : tangentEnergy a = fun s => (1 + s^2)^2 / 2 := by
  funext s
  unfold tangentEnergy
  simp only [inn, htc, intervalIntegral.integral_const, sub_zero, one_smul, pow_two]

lemma hd (s : ℝ) :
    deriv (fun r : ℝ => (1+r^2)^2 / 2) s = 2*s*(1+s^2) := by
  rw [deriv_div_const, deriv_fun_pow (by fun_prop)]
  rw [deriv_const_add, deriv_pow_field]
  push_cast
  norm_num
  <;> ring

lemma hdd : deriv (fun s : ℝ => 2*s*(1+s^2)) 0 = 2 := by
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  simp [deriv_const_mul_id, deriv_const_add, deriv_pow_field]

lemma hm (u : ℝ) :
    deriv (mixedEnergy a u) 0 = 2*u*(1+u^2) := by
  unfold mixedEnergy
  rw [he, deriv_div_const, deriv_fun_pow (by fun_prop)]
  rw [deriv_const_add, deriv_fun_pow (by fun_prop)]
  simp [deriv_const_add_id] <;> ring

lemma hc (t : ℝ) :
    deriv (fun s => inner ℝ (tangentV a s t) (tangentT a s t)) 0 = 2*t := by
  simp only [inn, hvc, htc]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  simp [deriv_mul_const_field, deriv_const_mul_id, deriv_const_add, deriv_pow_field]

end OMA.P_mo_479468

open OMA.P_mo_479468

theorem OMA.solution : type_of% @OMA.S_mo_479468.main := by
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    unfold a
    fun_prop
  · exact hat
  · intro s t
    change ¬ @Eq ℝ (tangentT a s t) (0 : ℝ)
    rw [ht]
    positivity
  · rw [he, hd]
    norm_num
  · rw [he, show deriv (fun r : ℝ => (1+r^2)^2 / 2) =
      (fun s => 2*s*(1+s^2)) from funext hd, hdd]
  · rw [show (fun u => deriv (mixedEnergy a u) 0) =
      (fun s => 2*s*(1+s^2)) from funext hm, hdd]
  · unfold quotedBoundary boundary
    simp [inn, hvc, havc]
  · unfold accelerationBoundary boundary
    simp [inn, hac, htc]
  · rw [he, show deriv (fun r : ℝ => (1+r^2)^2 / 2) =
      (fun s => 2*s*(1+s^2)) from funext hd, hdd]
    unfold correctedBoundary boundary
    norm_num [hc]
