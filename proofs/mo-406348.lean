import OMAStatements.S_mo_406348
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source: https://mathoverflow.net/questions/406348
-- Credit: @PianothShaveck
-- Crux. Use one quadratic and one affine squared warp factor.
-- Constant volume leaves a linear scalar curvature. The two endpoint
-- regularity conditions can be met with different circle sizes.

noncomputable section
namespace HopfLaw
open OMA.S_mo_406348 MeasureTheory Set

def a (t : ℝ) := 2+14*t
def b (_ : ℝ) : ℝ := 1/4
def c (t : ℝ) := -(105+392*t)/(16*(1+7*t))
def A (t : ℝ) := t*a t
def B (t : ℝ) := (1-t)*b t
def F (t : ℝ) := 4*A t*B t

lemma cert {t : ℝ} (ht : 0 ≤ t) :
    a t*(1-t) + b t*t + 4*t*(1-t)*c t = 2/(1+7*t) := by
  have hn : 0 < 1+7*t := by linarith
  unfold a b c
  field_simp
  ring

lemma pos : Positive a b c := by
  rintro t ⟨hl,hr⟩ U V d hu hv huv h₁ h₂
  have ha : 0 < a t := by unfold a; linarith
  have hb : 0 < b t := by unfold b; norm_num
  by_cases hd : d = 0
  · rw [hd]
    have h : 0 < a t*U + b t*V := by
      rcases lt_or_eq_of_le hu with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hv)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hu) (mul_pos hb (by linarith))
    linarith
  have hk : 0 < a t*(1-t) + b t*t + 4*t*(1-t)*c t := by
    rw [cert hl]
    exact div_pos (by norm_num) (by linarith)
  have he : 0 < t*(1-t)*(a t*U + b t*V + c t*(2*d)^2) := by
    have e1 := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hr)) (sub_nonneg.mpr h₁)
    have e2 := mul_nonneg (mul_nonneg hb.le hl) (sub_nonneg.mpr h₂)
    have e3 := mul_pos hk (sq_pos_of_ne_zero hd)
    linarith only [e1,e2,e3]
  exact pos_of_mul_pos_right he (mul_nonneg hl (sub_nonneg.mpr hr))

lemma charts {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) :
    0 < A t ∧ 0 < B t ∧ (a t / (4*t) + b t / (4*(1-t)) + c t) * F t = 1 ∧
    (a t / (4*t) + b t / (4*(1-t)) + c t) * A t * B t = 1/4 := by
  obtain ⟨hl,hr⟩ := h
  have hn : 0 < 1+7*t := by linarith
  have hx : 0 < 1-t := by linarith
  have he : (a t / (4*t) + b t / (4*(1-t)) + c t) * F t = 1 := by
    unfold F A B a b c
    field_simp
    ring
  exact ⟨mul_pos hl (by unfold a; linarith),mul_pos hx (by unfold b; norm_num),he,
    by unfold F at he; linarith⟩

lemma derivatives (t : ℝ) :
    HasDerivAt A (2+28*t) t ∧ HasDerivAt B (-1/4) t := by
  constructor
  · have h := (hasDerivAt_id' t).mul
      (((hasDerivAt_id' t).const_mul (14:ℝ)).const_add (2:ℝ))
    convert h using 1 <;> first | rfl | ring
  · have h := ((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const (1/4:ℝ)
    convert h using 1 <;> first | rfl | ring

lemma law {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : scalar F A B t = 70*t - 25 := by
  have ha := (charts ht).1
  have hb := (charts ht).2.1
  have da : deriv A = fun u => 2+28*u := funext fun u => (derivatives u).1.deriv
  have db : deriv B = fun _ => -1/4 := funext fun u => (derivatives u).2.deriv
  have dda : deriv (deriv A) t = 28 := by
    rw [da]
    simpa using (((hasDerivAt_id' t).const_mul (28:ℝ)).const_add (2:ℝ)).deriv
  have ddb : deriv (deriv B) t = 0 := by rw [db]; simp
  have df : deriv F t = 4*(2+28*t)*B t + 4*A t*(-1/4) :=
    (((derivatives t).1.const_mul 4).mul (derivatives t).2).deriv
  have h : scalar F A B t = -4*28*B t - 6*(2+28*t)*(-1/4) := by
    unfold scalar
    rw [df,dda,ddb,da,db]
    unfold F
    field_simp
    ring
  rw [h]
  unfold B b
  ring

lemma cdf (r : ℝ) : volume.real {t ∈ Ioo (0:ℝ) 1 | scalar F A B t ≤ r} =
    max 0 (min 1 ((r + 25) / 70)) := by
  by_cases hr : 45 ≤ r
  · have e : {t ∈ Ioo (0:ℝ) 1 | scalar F A B t ≤ r} = Ioo (0:ℝ) 1 := by
      ext t
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      rw [law h]
      linarith [h.2]
    rw [e,Real.volume_real_Ioo_of_le zero_le_one,min_eq_left (by linarith),
      max_eq_right zero_le_one,sub_zero]
  · have e : {t ∈ Ioo (0:ℝ) 1 | scalar F A B t ≤ r} = Ioc 0 ((r+25)/70) := by
      ext t
      constructor
      · rintro ⟨h,hs⟩
        rw [law h] at hs
        exact ⟨h.1,by linarith⟩
      · rintro ⟨h1,h2⟩
        have h : t ∈ Ioo (0:ℝ) 1 := ⟨h1, by linarith⟩
        exact ⟨h,by rw [law h]; linarith⟩
    rw [e,Real.volume_real_Ioc,sub_zero,min_eq_right (by linarith),max_comm]

end HopfLaw

open HopfLaw in
theorem OMA.solution : type_of% @OMA.S_mo_406348.main := by
  refine ⟨a,b,c,F,?_,pos,?_,cdf⟩
  · intro t h
    have ht := h.1
    unfold a b c
    refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := nlinarith)
  · intro t ht
    obtain ⟨h1,h2,h3,h4⟩ := charts ht
    exact ⟨h1,h2,h3,h4,law ht⟩
