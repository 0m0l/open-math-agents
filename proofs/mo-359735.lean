import OMAStatements.S_mo_359735
import Mathlib

/-!
# Vertical sections of the intersection of three focal ellipses
Credit: @Oceanswave

For focal distances r and s, the square of their difference is bounded by the
squared distance between the foci. Thus squaring the focal-sum condition
introduces no extra branch. Completing the resulting quadratic in the
vertical coordinate gives the stated endpoints. Tonelli then applies to the
closed intersection of the three filled ellipses.
-/

namespace FocalArea
open OMA.S_mo_359735 MeasureTheory Set

private lemma focal_product (r s T : ℝ) :
    ((r+s)^2-T)*(T-(r-s)^2) = 2*T*(r^2+s^2)-T^2-(r^2-s^2)^2 := by ring

private lemma focal_quadratic (X Y h k L r s : ℝ) (hL : 0 < L) (hK : h^2+k^2 < L^2)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r^2 = (X+h/2)^2+(Y+k/2)^2) (hs : s^2 = (X-h/2)^2+(Y-k/2)^2) :
    r+s ≤ L ↔ ((L^2-k^2)*Y-h*k*X)^2 ≤ L^2*(L^2-h^2-k^2)*((L^2-k^2)/4-X^2) := by
  have rev : (r-s)^2 ≤ h^2+k^2 := by
    have eqn : ((r+s)^2-(h^2+k^2)) * ((h^2+k^2)-(r-s)^2) = 4*(X*k-Y*h)^2 := by
      rw [focal_product,hr,hs]; ring
    by_contra! bad
    have hu : h^2+k^2 < (r+s)^2 := by nlinarith [mul_nonneg hr0 hs0]
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hu) (sub_neg.mpr bad),sq_nonneg (X*k-Y*h)]
  have hA : 0 < L^2-k^2 := by nlinarith [sq_nonneg h]
  have hv : 0 < L^2-(r-s)^2 := by linarith
  have eqn : ((L^2-k^2)*Y-h*k*X)^2 - L^2*(L^2-h^2-k^2)*((L^2-k^2)/4-X^2) =
      (L^2-k^2)/4 * (((r+s)^2-L^2)*(L^2-(r-s)^2)) := by
    rw [focal_product,hr,hs]; ring
  conv_rhs => rw [← sub_nonpos,eqn]
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hv.le)
  · intro h
    have hsquare := nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_right h (div_pos hA (by norm_num))) hv
    nlinarith


private lemma interval_test (A B D Y : ℝ) (hA : 0 < A) (hD : 0 ≤ D) :
    (A*Y-B)^2 ≤ D ↔ (B-Real.sqrt D)/A ≤ Y ∧ Y ≤ (B+Real.sqrt D)/A := by
  rw [div_le_iff₀ hA,le_div_iff₀ hA]
  have root := Real.sq_sqrt hD
  have pos := Real.sqrt_nonneg D
  constructor
  · intro h
    have h' : |A*Y-B| ≤ Real.sqrt D := by
      have : |A*Y-B|^2 ≤ (Real.sqrt D)^2 := by simpa only [sq_abs,root] using h
      nlinarith [abs_nonneg (A*Y-B)]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h'
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    have a : 0 ≤ Real.sqrt D-(A*Y-B) := by linarith
    have b : 0 ≤ Real.sqrt D+(A*Y-B) := by linarith
    nlinarith [mul_nonneg a b]

private def Proper (e : Oval) : Prop := 0 < e.major ∧ e.hx^2+e.hy^2 < e.major^2

private lemma slice (e : Oval) (he : Proper e) (x y : ℝ) :
    filled e (x,y) ↔ (bounds e x).1 ≤ y ∧ y ≤ (bounds e x).2 := by
  let X := x-e.mx
  let Y := y-e.my
  let A := e.major^2-e.hy^2
  let B := e.hx*e.hy*X
  let D := e.major^2*(e.major^2-e.hx^2-e.hy^2)*(A/4-X^2)
  have hA : 0 < A := by dsimp [A]; nlinarith [he.2,sq_nonneg e.hx]
  have Q : filled e (x,y) ↔ (A*Y-B)^2 ≤ D := by
    apply focal_quadratic X Y e.hx e.hy e.major _ _ he.1 he.2 <;> first | positivity | apply Real.sq_sqrt; positivity
  rw [Q]
  by_cases hD : D < 0
  · change (A*Y-B)^2 ≤ D ↔ ((if D<0 then (1,0) else _) : ℝ×ℝ).1 ≤ y ∧ y ≤ ((if D<0 then (1,0) else _) : ℝ×ℝ).2
    rw [if_pos hD]
    dsimp
    constructor <;> intro h <;> nlinarith [sq_nonneg (A*Y-B)]
  · change (A*Y-B)^2 ≤ D ↔ ((if D<0 then (1,0) else _) : ℝ×ℝ).1 ≤ y ∧ y ≤ ((if D<0 then (1,0) else _) : ℝ×ℝ).2
    rw [if_neg hD,interval_test A B D Y hA (le_of_not_gt hD)]
    change _ ↔ e.my+(B-Real.sqrt D)/A ≤ y ∧ y ≤ e.my+(B+Real.sqrt D)/A
    dsimp only [Y]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private lemma proper_sides {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hc' : c<a+b) (ha' : a<b+c) (hb' : b<c+a) :
    Proper (abOval a b c) ∧ Proper (bcOval a b c) ∧ Proper (caOval a b c) := by
  have hx : 2*c*apexX a b c = b^2+c^2-a^2 := by
    unfold apexX; field_simp
  have idn : 4*c^2*(b^2-(apexX a b c)^2) = (a+b+c)*(a+b-c)*(a+c-b)*(b+c-a) := by
    unfold apexX; field_simp; ring
  have disc : 0 ≤ b^2-(apexX a b c)^2 := by
    have h : 0 < (a+b+c)*(a+b-c)*(a+c-b)*(b+c-a) := by
      apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    rw [← idn] at h
    exact le_of_lt (pos_of_mul_pos_right h (by positivity))
  have hy : (apexY a b c)^2=b^2-(apexX a b c)^2 := Real.sq_sqrt disc
  have distA : (apexX a b c-c)^2 + (apexY a b c)^2 = a^2 := by nlinarith
  have distB : (apexX a b c)^2 + (apexY a b c)^2 = b^2 := by linarith
  simp only [Proper,abOval,bcOval,caOval,oval,sub_zero,zero_sub,neg_sq,zero_pow,
    add_zero,distA,distB]
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩ <;> nlinarith

private lemma measurable_filled (e : Oval) : MeasurableSet {p | filled e p} := by
  apply isClosed_le _ continuous_const |>.measurableSet
  fun_prop

private lemma area (e f g : Oval) (he : Proper e) (hf : Proper f) (hg : Proper g) :
    volume (common e f g) = ∫⁻ x : ℝ, width e f g x := by
  have meas : MeasurableSet (common e f g) :=
    (measurable_filled e).inter ((measurable_filled f).inter (measurable_filled g))
  rw [Measure.volume_eq_prod,Measure.prod_apply meas]
  apply lintegral_congr
  intro x
  have secn : Prod.mk x ⁻¹' common e f g =
      Icc (max (bounds e x).1 (max (bounds f x).1 (bounds g x).1))
          (min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)) := by
    ext y
    change (filled e (x,y) ∧ filled f (x,y) ∧ filled g (x,y)) ↔ _
    rw [slice e he,slice f hf,slice g hg]
    simp only [mem_Icc,max_le_iff,le_min_iff]
    tauto
  rw [secn,Real.volume_Icc]
  rfl

end FocalArea

theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc hc' ha' hb'
  obtain ⟨he,hf,hg⟩ := FocalArea.proper_sides ha hb hc hc' ha' hb'
  exact FocalArea.area _ _ _ he hf hg
