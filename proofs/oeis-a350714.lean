import OMAStatements.S_oeis_a350714

-- Credit: @damred
/-!
# A350714: Sun's 4-3-2 conjecture

The equivalent rational formulation is Zhi-Wei Sun's MathOverflow
question 415268. PR #283999 proves it using a polynomial identity by
@vavo and credits @wtho704 for the positive interval and scaling idea.
Here we give a different, independently derived Laurent-polynomial identity X(t)^4 + Y(t)^3 + Z(t)^2 = A t + B
with Y positive on (1,2). Every positive rational can be scaled into
the image of that interval by a rational twelfth power.

To find the identity, write w = g/t. Try
  X = t + b - w,
  -Y = t² + 2rt + u + 2sw + w²,
  Z = t³ + ht² + jt + k + lw + pw² + w³.
Canceling the coefficients of t^5, t^4, w^5, w^4 and t³ determines
h, j, p, l, k. Put d = r-s. A branch of the remaining equations is
  u = 2g + s² + d²/4 + ds + 1,    b = d(24-d²)/32.
The t² coefficient determines g, and writing s = d(d²H/16 - 1)/2
reduces the condition at w to
  (9H-3)d⁴ + (16H³-144H²+8)d² + 384H² = 0.
Taking H = 1/3 and d = -12/5 gives the functions below.
Only the resulting identity and sign check are needed in the proof.
-/

namespace Laurent432

def X (t : ℚ) : ℚ := (31250*t^2 - 42750*t + 3263) / (31250*t)

def Y (t : ℚ) : ℚ :=
  (-976562500*t^4 + 2625000000*t^3 - 792875000*t^2 + 215358000*t - 10647169) /
    (976562500*t^2)

def Z (t : ℚ) : ℚ :=
  (30517578125000*t^6 - 123046875000000*t^5 + 104594726562500*t^4 -
    1029375000000*t^3 - 7617575468750*t^2 + 1054069731000*t - 34741712447) /
    (30517578125000*t^3)

set_option maxHeartbeats 1000000 in
lemma identity (t : ℚ) (ht : 0 < t) :
    X t ^ 4 + Y t ^ 3 + Z t ^ 2 = 46656 * (6500*t + 333) / 244140625 := by
  unfold X Y Z
  field_simp
  ring

lemma Y_pos {t : ℚ} (h1 : 1 < t) (h2 : t < 2) : 0 < Y t := by
  have ht : 0 < t := by linarith
  unfold Y
  apply div_pos _ (by positivity)
  have h : t^2 ≤ 3*t-2 := by nlinarith
  nlinarith only [h1,sq_nonneg t,mul_le_mul_of_nonneg_right h (sq_nonneg t),
    mul_le_mul_of_nonneg_right h2.le (sq_nonneg t)]

private lemma scale (n : ℚ) (hn : 0 < n) :
    ∃ q : ℚ, 0 < q ∧ 3/2 < n*q^12 ∧ n*q^12 < 2 := by
  let f : ℝ → ℝ := fun x => (n:ℝ)*x^12
  have hf : Continuous f := by unfold f;fun_prop
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let r : ℝ := (7/(4*(n:ℝ)))^((12:ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have hv : f r = 7/4 := by
    have hp := Real.rpow_inv_natCast_pow (show 0 ≤ 7/(4*(n:ℝ)) by positivity)
      (show (12:ℕ) ≠ 0 by decide)
    norm_num at hp
    unfold f r
    rw [← one_div (12:ℝ),hp]
    field_simp
  have ho : IsOpen (Set.Ioi 0 ∩ f ⁻¹' Set.Ioo (3/2) 2) :=
    isOpen_Ioi.inter (isOpen_Ioo.preimage hf)
  obtain ⟨q,hq,hq'⟩ := Rat.denseRange_cast.exists_mem_open ho
    ⟨r,hr,show 3/2 < f r ∧ f r < 2 by rw [hv];norm_num⟩
  change 0 < (q:ℝ) at hq
  change 3/2 < (n:ℝ)*(q:ℝ)^12 ∧ (n:ℝ)*(q:ℝ)^12 < 2 at hq'
  refine ⟨q,by exact_mod_cast hq,?_,by exact_mod_cast hq'.2⟩
  rw [div_lt_iff₀ (by norm_num : (0:ℚ)<2)]
  exact_mod_cast (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp hq'.1

/-- Every nonnegative rational is a fourth power plus a cube plus a square,
with all three bases nonnegative rational numbers. -/
theorem rational (n : ℚ) (hn : 0 ≤ n) :
    ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ n = x^4+y^3+z^2 := by
  rcases hn.eq_or_lt with he|hn
  · exact ⟨0,0,0,by norm_num [←he]⟩
  obtain ⟨q,hq,hl,hu⟩ := scale n hn
  let t := (244140625*n*q^12/46656 - 333)/6500
  have ht : 1 < t := by unfold t;linarith
  have ht' : t < 2 := by unfold t;linarith
  have hy := Y_pos ht ht'
  have hid : X t ^ 4 + Y t ^ 3 + Z t ^ 2 = n*q^12 := by
    rw [identity _ (by linarith : 0 < t)]
    unfold t
    ring
  refine ⟨|X t|/q^3,Y t/q^4,|Z t|/q^6,by positivity,by positivity,by positivity,?_⟩
  rw [div_pow,div_pow,div_pow,(by decide : Even 4).pow_abs,sq_abs]
  field_simp
  linear_combination -hid

private lemma fraction {x : ℚ} (h : 0 ≤ x) :
    ∃ a b : ℕ, 0 < b ∧ x = (a:ℚ)/b := by
  refine ⟨x.num.natAbs,x.den,x.den_pos,?_⟩
  have he : (x.num.natAbs:ℚ) = (x.num:ℚ) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
  rw [he,x.num_div_den]

theorem natural (n : ℕ) :
    ∃ m x y z : ℕ, 0 < m ∧ m^12*n = x^4+y^3+z^2 := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := rational n (by positivity)
  obtain ⟨a,b,hb,rfl⟩ := fraction hx
  obtain ⟨c,d,hd,rfl⟩ := fraction hy
  obtain ⟨e,f,hf,rfl⟩ := fraction hz
  refine ⟨b*d*f,a*b^2*d^3*f^3,c*b^4*d^3*f^4,e*b^6*d^6*f^5,by positivity,?_⟩
  have he : ((b:ℚ)*d*f)^12*n =
      ((a:ℚ)*b^2*d^3*f^3)^4 + ((c:ℚ)*b^4*d^3*f^4)^3 + ((e:ℚ)*b^6*d^6*f^5)^2 := by
    rw [h]
    field_simp
  exact_mod_cast he

end Laurent432

theorem OMA.solution : type_of% @OMA.S_oeis_a350714.main := by
  exact Laurent432.natural
