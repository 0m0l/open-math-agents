import OMAStatements.S_mo_247396

/-!
# A half-integral weight eigenform invisible at the primes

The questioner's comment at https://mathoverflow.net/questions/247396
asks for M(s) = Δ(s) R_f(s). We disprove this with the classical unary
theta series of weight 3/2 attached to the character modulo four. See
S. Purkait, On Shimura's decomposition, §2, https://arxiv.org/abs/1205.7086
for the family and Hecke eigenform property.

We give a direct proof from the two-variable theta transformation. We
track the weight-1/2 multiplier by even Euclidean reduction, and prove
vanishing at all cusps by ordinary reduction and a Gaussian bound. After
identifying the Fourier coefficients and proving the Hecke equalities we
sum both Dirichlet series. The prime series vanishes identically. The
full series equals (1 - 1/2^(2s-1)) ζ(2s-1) for Re s > 1, with real
part at least one on the real interval (1,∞).
-/

open OMA.S_mo_247396 Complex Filter
open scoped Topology Real

noncomputable section
namespace Unary

/-! ## Theta functions with characteristics -/

section

/-- Symmetrically normalized theta function with characteristics. -/
def H (x y t : ℂ) := exp (π * I * x * (x*t+y)) * jacobiTheta₂ (x*t+y) t

/-- Normalized first moment of the shifted Gaussian. -/
def W (x y t : ℂ) := exp (π * I * x * (x*t+y)) *
  (jacobiTheta₂' (x*t+y) t + 2*π*I*x * jacobiTheta₂ (x*t+y) t)

def root (t : ℂ) := (-I*t) ^ (1/2 : ℂ)

lemma root_sq (t : ℂ) : root t ^ 2 = -I*t := by
  simp [root, one_div]

lemma root_ne {t : ℂ} (ht : t ≠ 0) : root t ≠ 0 := by
  intro h
  have hh := root_sq t
  simp [h, I_ne_zero, ht] at hh

lemma invert_pair (x y t : ℂ) (ht : t ≠ 0) :
    H x y (-1/t) = root t * H y (-x) t ∧
    W x y (-1/t) = root t * t * W y (-x) t := by
  let z := y*t + -x
  have hs : x*(-1/t) + y = z/t := by unfold z; field_simp; ring
  have hf : exp (π*I*y*z) * exp (-π*I*z^2/t) = exp (π*I*x*(z/t)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold z
    field_simp
    ring
  have h₀ : jacobiTheta₂ z t = 1/root t * exp (-π*I*z^2/t) * jacobiTheta₂ (z/t) (-1/t) :=
    jacobiTheta₂_functional_equation z t
  have h₁ : jacobiTheta₂' z t = 1/root t * exp (-π*I*z^2/t) / t *
      (jacobiTheta₂' (z/t) (-1/t) - 2*π*I*z * jacobiTheta₂ (z/t) (-1/t)) :=
    jacobiTheta₂'_functional_equation z t
  have hr := root_ne ht
  unfold H W
  rw [hs, ← hf]
  change _ = root t * (exp (π * I * y * z) * jacobiTheta₂ z t) ∧
    _ = root t * t * (exp (π * I * y * z) *
      (jacobiTheta₂' z t + 2*π*I*y * jacobiTheta₂ z t))
  rw [h₀,h₁]
  constructor
  · field_simp
  · field_simp
    dsimp [z]
    ring

lemma periodic2 (k : ℤ) (x y t : ℂ) :
    H x y (t + 2*k) = H x (2*k*x+y) t ∧
    W x y (t + 2*k) = W x (2*k*x+y) t := by
  have hh (z : ℂ) : jacobiTheta₂ z (t+2*k) = jacobiTheta₂ z t := by
    simpa [zsmul_eq_mul,mul_comm] using
      (Function.Periodic.zsmul (f := jacobiTheta₂ z) (jacobiTheta₂_add_right z) k t)
  have hw (z : ℂ) : jacobiTheta₂' z (t+2*k) = jacobiTheta₂' z t := by
    simpa [zsmul_eq_mul,mul_comm] using
      (Function.Periodic.zsmul (f := jacobiTheta₂' z) (jacobiTheta₂'_add_right z) k t)
  have he : x*(t+2*k)+y = x*t+(2*k*x+y) := by ring
  simp only [H,W,he,hh,hw,and_self]

lemma parity (x y t : ℂ) :
    H (-x) (-y) t = H x y t ∧ W (-x) (-y) t = -W x y t := by
  have he : -x*t + -y = -(x*t+y) := by ring
  simp only [H,W,he,jacobiTheta₂_neg_left,jacobiTheta₂'_neg_left]
  constructor <;> ring

end

/-! ## Two forms of Euclidean reduction -/

section

lemma linear_ne {a b c d : ℤ} {t : ℂ} (ht : 0 < t.im) (hd : 0 < a*d-b*c) :
    (c:ℂ)*t+d ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  have hc : c = 0 := hi.resolve_right ht.ne'
  simp [hc] at h
  simp [hc,h] at hd

lemma step_det (a b c d k : ℤ) :
    c*(k*d-b) - d*(k*c-a) = a*d-b*c := by ring

lemma step_act {a b c d : ℤ} {t : ℂ} (ht : 0 < t.im) (hd : 0 < a*d-b*c) (k : ℤ) :
    let u := act c d (k*c-a) (k*d-b) t
    u ≠ 0 ∧ u * ((↑(k*c-a) : ℂ)*t+↑(k*d-b)) = (c:ℂ)*t+d ∧
      act a b c d t = -1/u+k := by
  have hd' : 0 < c*(k*d-b) - d*(k*c-a) := by rw [step_det]; exact hd
  have h₁ := linear_ne ht hd
  have h₂ := linear_ne ht hd'
  dsimp only [act]
  refine ⟨div_ne_zero h₁ h₂, div_mul_cancel₀ _ h₂, ?_⟩
  rw [div_div_eq_mul_div]
  push_cast
  rw [div_eq_iff h₁,add_mul,div_mul_cancel₀ _ h₁]
  ring

lemma closer {a c : ℤ} (hc : c ≠ 0) : ∃ k : ℤ, (k*c-a).natAbs < c.natAbs := by
  use a/c
  have h : a % c = a - a/c * c := by rw [Int.emod_def,mul_comm]
  have := Int.emod_nonneg a hc
  have := Int.emod_lt a hc
  omega

lemma closer_even {a c : ℤ} (hc : c ≠ 0) (hp : a%2 ≠ c%2) :
    ∃ n : ℤ, (2*n*c-a).natAbs < c.natAbs := by
  let C : ℤ := c.natAbs
  have hC : 0 < 2*C := by unfold C; omega
  let K := (a+C)/(2*C)
  have hK : (a+C) % (2*C) = a+C - 2*K*C := by rw [Int.emod_def]; dsimp [K]; ring
  have h₁ := Int.emod_nonneg (a+C) hC.ne'
  have h₂ := Int.emod_lt_of_pos (a+C) hC
  have he : 2*K*C = 2*(K*C) := by ring
  have hC' : C = ↑c.natAbs := rfl
  have hlt : (2*K*C - a).natAbs < c.natAbs := by omega
  by_cases hc' : 0 ≤ c
  · use K
    rwa [show C = c from Int.natAbs_of_nonneg hc'] at hlt
  · use -K
    rwa [show 2 * -K * c = 2*K*C by rw [show C = -c by omega]; ring]

end

/-! ## The theta subgroup -/

section

/-- The square of the weight-one-half factor divided by the denominator. -/
def rho (b d : ℤ) : ℂ := if d % 2 = 0 then I * sign4 b else sign4 d

lemma rho_step (b d n : ℤ) (h : b%2 ≠ d%2) : rho b d = -I * rho d (2*n*d-b) := by
  have hm : 2*n*d = 2*(n*d) := by ring
  by_cases hd : d%2 = 0
  · have he : (2*n*d-b)%2 ≠ 0 := by omega
    have h' : sign4 (2*n*d-b) = -sign4 b := by
      obtain ⟨r,hr⟩ := Int.even_iff.mpr hd
      rw [hr, show 2*n*(r+r)-b = 4*(n*r)-b by ring]
      unfold sign4
      split_ifs <;> first | omega | ring
    rw [rho, rho, if_pos hd, if_neg he,h',neg_mul_neg]
  · have he : (2*n*d-b)%2 = 0 := by omega
    rw [rho, rho, if_neg hd, if_pos he, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

def pairLaw (a b c d : ℤ) (t : ℂ) : Prop :=
  ∃ J : ℂ, J^2 = rho b d * (↑c * t + ↑d) ∧
    ∀ x y : ℂ, H x y (act a b c d t) = J * H (a*x+c*y) (b*x+d*y) t ∧
      W x y (act a b c d t) = J * (↑c*t+↑d) * W (a*x+c*y) (b*x+d*y) t

lemma pairLaw_base (a b d : ℤ) (t : ℂ) (h : a*d = 1) (hb : b%2 = 0) :
    pairLaw a b 0 d t := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, b = 2*n := ⟨b/2,by omega⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨1, by norm_num [rho, sign4], fun x y => ?_⟩
    simpa [act] using periodic2 n x y t
  · refine ⟨1, by norm_num [rho, sign4], fun x y => ?_⟩
    have hA : act (-1) (2*n) 0 (-1) t = t + 2*↑(-n) := by simp [act]; ring
    rw [hA, (periodic2 (-n) x y t).1, (periodic2 (-n) x y t).2]
    have hn : (↑(2*n):ℂ)*x+↑(-1:ℤ)*y = -(2*↑(-n)*x+y) := by push_cast; ring
    rw [hn, show (↑(-1:ℤ):ℂ)*x+↑(0:ℤ)*y = -x by simp, (parity ..).1, (parity ..).2]
    simp

lemma pairLaw_step (a b c d n : ℤ) (t : ℂ) (ht : 0 < t.im)
    (hdet : a*d-b*c=1) (hb : b%2 ≠ d%2)
    (ih : pairLaw c d (2*n*c-a) (2*n*d-b) t) : pairLaw a b c d t := by
  let u := act c d (2*n*c-a) (2*n*d-b) t
  let E := (↑(2*n*c-a):ℂ)*t+↑(2*n*d-b)
  obtain ⟨hu,hD,ha⟩ := step_act (a:=a) (b:=b) (c:=c) (d:=d) ht (by omega) (2*n)
  change u*E = (c:ℂ)*t+↑d at hD
  change act a b c d t = -1/u+↑(2*n) at ha
  rw [Int.cast_mul,Int.cast_ofNat] at ha
  obtain ⟨J,hJ,hpair⟩ := ih
  refine ⟨root u * J, ?_, fun x y => ?_⟩
  · rw [mul_pow,root_sq,hJ,rho_step b d n hb,← hD]
    change -I*u*(rho d (2*n*d-b)*E) = _
    ring
  · let v := 2*(n:ℂ)*x+y
    have h₁ : (c:ℂ)*v + ↑(2*n*c-a)*(-x) = a*x+c*y := by unfold v; push_cast; ring
    have h₂ : (d:ℂ)*v + ↑(2*n*d-b)*(-x) = b*x+d*y := by unfold v; push_cast; ring
    have hi := invert_pair x v u hu
    have hj := hpair v (-x)
    rw [h₁,h₂] at hj
    rw [ha,(periodic2 n x y _).1,(periodic2 n x y _).2,hi.1,hi.2,hj.1,hj.2,← hD]
    change _ ∧ root u * u * (J * E * _) = _
    constructor <;> ring

/-- Reduction in the theta subgroup, keeping track of the square of the multiplier. -/
lemma theta_law (a b c d : ℤ) (t : ℂ) (ht : 0 < t.im) (hd : a*d-b*c = 1)
    (ha : a%2 = d%2) (hc : b%2 = c%2) (hp : b%2 ≠ d%2) : pairLaw a b c d t := by
  by_cases hz : c = 0
  · subst c
    exact pairLaw_base a b d t (by simpa using hd) hc
  obtain ⟨n, hn⟩ := closer_even (a:=a) hz (by omega)
  have h₁ : (2*n*c-a)%2 = a%2 := by rw [mul_assoc]; omega
  have h₂ : (2*n*d-b)%2 = b%2 := by rw [mul_assoc]; omega
  apply pairLaw_step a b c d n t ht hd hp
  exact theta_law c d (2*n*c-a) (2*n*d-b) t ht
    ((step_det ..).trans hd) (by omega) (by omega) (by omega)
termination_by c.natAbs

end

/-! ## Shifts in the characteristics -/

section

lemma W_zero (y t : ℂ) : W 0 y t = jacobiTheta₂' y t := by simp [W]

lemma shift_x (y t : ℂ) : Function.Periodic (fun x : ℂ => exp (π*I*x*y) * W x y t) 1 := by
  intro x
  simp only [W, show (x+1)*t+y = x*t+y+t by ring,
    jacobiTheta₂'_add_left', jacobiTheta₂_add_left']
  have he : exp (π*I*(x+1)*y) * exp (π*I*(x+1)*(x*t+y+t)) * exp (-π*I*(t+2*(x*t+y))) =
      exp (π*I*x*y) * exp (π*I*x*(x*t+y)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [← mul_assoc, ← mul_assoc (exp (π*I*x*y)), ← he]
  ring

lemma shift_char (k d : ℤ) (hd : d%2 = 1) (t : ℂ) :
    W (8*k) (d/4) t = sign4 d * W 0 (1/4) t := by
  have hh := (shift_x (d/4) t).zsmul (8*k) 0
  simp only [zsmul_eq_mul,mul_one,zero_add,Int.cast_mul,Int.cast_ofNat,
    mul_zero,zero_mul,Complex.exp_zero,one_mul] at hh
  have he : exp (π*I*(8*k)*(d/4)) = 1 := by
    rw [show (π:ℂ)*I*(8*k)*(d/4) = ↑(k*d)*(2*π*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [he,one_mul] at hh
  rw [hh, W_zero, W_zero]
  have hp : Function.Periodic (fun y => jacobiTheta₂' y t) 1 :=
    fun z => jacobiTheta₂'_add_left z t
  have hp' (z : ℂ) (m : ℤ) : jacobiTheta₂' (z+m) t = jacobiTheta₂' z t := by
    simpa [zsmul_eq_mul] using hp.zsmul m z
  unfold sign4
  split
  · rename_i h
    have hd' : (d:ℂ)/4 = 1/4+↑(d/4) := by
      have h' : (d:ℂ) = 1+4*↑(d/4) := by exact_mod_cast (show d = 1+4*(d/4) by omega)
      linear_combination h'/4
    rw [hd',hp',one_mul]
  · have hd' : (d:ℂ)/4 = -(1/4)+↑(d/4+1) := by
      have h' : (d:ℂ) = -1+4*↑(d/4+1) := by
        exact_mod_cast (show d = -1+4*(d/4+1) by omega)
      linear_combination h'/4
    rw [hd',hp',jacobiTheta₂'_neg_left,neg_one_mul]

end

/-! ## The transformation law at level 64 -/

section

def F (z : ℂ) : ℂ := -(W 0 (1/4) (2*z))/(4*π)

lemma even_arg {z : ℂ} (h : 0 < z.im) : 0 < (2*z).im := by
  rw [two_mul,add_im]
  exact add_pos h h

lemma level (a b c d : ℤ) (hdet : a*d-b*c = 1) (hc : (4 * (16:ℤ)) ∣ c)
    (z : ℂ) (hz : 0 < z.im) :
    ∃ j : ℂ, thetaMultiplier a b c d z j ∧
      F (act a b c d z) = (1 : DirichletCharacter ℂ (4*16)) d * j^(2*1+1:ℕ) * F z := by
  obtain ⟨m,rfl⟩ := hc
  have hc' : IsCoprime d (↑(4*16:ℕ) : ℤ) := by
    refine ⟨a,-b*m,?_⟩
    push_cast
    linear_combination hdet
  have hχ : (1 : DirichletCharacter ℂ (4*16)) d = 1 :=
    MulChar.one_apply ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr hc'.symm)
  have h : a*d-(2*b)*(32*m)=1 := by linear_combination hdet
  have hodd : a%2=1 ∧ d%2=1 := by
    have h' : a*d = 2*(32*b*m)+1 := by linear_combination hdet
    have he := congrArg (·%2) h'
    rw [Int.mul_emod a] at he
    by_cases ha : a%2 = 0
    · rw [ha,zero_mul] at he; omega
    by_cases hd : d%2 = 0
    · rw [hd,mul_zero] at he; omega
    omega
  obtain ⟨j,hj,hθ⟩ := theta_law a (2*b) (32*m) d (2*z) (even_arg hz) h
    (by omega) (by omega) (by omega)
  have hD : (↑(32*m):ℂ)*(2*z)+↑d = ↑(4*16*m)*z+↑d := by push_cast; ring
  have ha : act a (2*b) (32*m) d (2*z) = 2*act a b (4*16*m) d z := by
    unfold act
    rw [hD,← mul_div_assoc]
    congr 1
    push_cast
    ring
  rw [rho, if_neg (by omega), hD] at hj
  refine ⟨j, ⟨hj, ?_⟩, ?_⟩
  · have h₀ := (hθ 0 0).1
    rw [ha] at h₀
    simpa [H] using h₀
  · have h₁ := (hθ 0 (1/4)).2
    rw [ha,hD, mul_zero, zero_add, mul_zero, zero_add,
      show (↑(32*m):ℂ)*(1/4) = 8*m by push_cast; ring,
      ← div_eq_mul_one_div, shift_char m d hodd.2] at h₁
    unfold F
    rw [hχ,h₁,show (2*1+1:ℕ) = 2+1 by rfl,pow_succ,hj]
    ring

end

/-! ## Local uniform convergence and decay at infinity -/

section

def wt (x y : ℂ) (n : ℤ) (t : ℂ) : ℂ :=
  2*π*I*(n+x)*exp (π*I*(n+x)^2*t + π*I*(2*n+x)*y)

lemma W_sum (x y : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n : ℤ => wt x y n t) (W x y t) := by
  have h := ((hasSum_jacobiTheta₂'_term (x*t+y) ht).add
    ((hasSum_jacobiTheta₂_term (x*t+y) ht).mul_left (2*π*I*x))).mul_left
      (exp (π*I*x*(x*t+y)))
  refine h.congr_fun fun n => ?_
  unfold wt jacobiTheta₂'_term jacobiTheta₂_term
  rw [show (π:ℂ)*I*(n+x)^2*t + π*I*(2*n+x)*y =
    π*I*x*(x*t+y) + (2*π*I*n*(x*t+y)+π*I*n^2*t) by ring, Complex.exp_add]
  ring

lemma wt_norm (x y : ℝ) (n : ℤ) (t : ℂ) :
    ‖wt x y n t‖ = 2*π*(|n+x| * Real.exp (-π*(n+x)^2*t.im)) := by
  have h : ((π:ℂ)*I*(n+(x:ℂ))^2*t + π*I*(2*n+(x:ℂ))*(y:ℂ)).re =
      -π*((n:ℝ)+x)^2*t.im := by
    simp [pow_two,mul_re,mul_im]
  simp only [wt,norm_mul,norm_exp,h]
  simp only [Complex.norm_I,mul_one,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat,← Complex.ofReal_intCast,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs]
  ring

lemma majorant (x : ℝ) {T : ℝ} (h : 0 < T) :
    Summable (fun n : ℤ => 2*π*(|n+x| * Real.exp (-π*(n+x)^2*T))) := by
  simpa only [HurwitzKernelBounds.f_int,pow_one] using
    (HurwitzKernelBounds.summable_f_int 1 x h).mul_left (2*π)

lemma wt_le (x y : ℝ) (n : ℤ) (t : ℂ) {T : ℝ} (h : T ≤ t.im) :
    ‖wt x y n t‖ ≤ 2*π*(|n+x| * Real.exp (-π*(n+x)^2*T)) := by
  rw [wt_norm]
  have ha : -π*((n:ℝ)+x)^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h ha)) (abs_nonneg _)) (by positivity)

lemma W_holo (x y : ℝ) (t : ℂ) (ht : 0 < t.im) :
    DifferentiableAt ℂ (W x y) t := by
  obtain ⟨T, hp, hT⟩ := exists_between ht
  let U := {z : ℂ | T < z.im}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ (fun z => ∑' n, wt x y n z) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := wt x y) (majorant x hp)
    · intro n
      unfold wt
      fun_prop
    · exact ho
    · exact fun n z hz => wt_le x y n z (le_of_lt hz)
  have hW : DifferentiableOn ℂ (W x y) U :=
    hd.congr fun z hz => (W_sum x y (hp.trans hz)).tsum_eq.symm
  exact hW.differentiableAt (ho.mem_nhds hT)

lemma wt_decay (x y : ℝ) (n : ℤ) :
    Tendsto (wt x y n) (comap im atTop) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [wt_norm]
  by_cases hn : (n:ℝ)+x = 0
  · simp [hn,tendsto_const_nhds]
  have hneg : -π*((n:ℝ)+x)^2 < 0 := mul_neg_of_neg_of_pos
    (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_ne_zero hn)
  have he := Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg hneg (tendsto_comap (f:=im)))
  simpa only [mul_zero,Function.comp_def] using
    (he.const_mul |(n:ℝ)+x|).const_mul (2*π)

lemma W_decay (x y : ℝ) : Tendsto (W x y) (comap im atTop) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => ∑' n, wt x y n z) (comap im atTop) (𝓝 (∑' _n : ℤ, (0:ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (majorant x zero_lt_one) (wt_decay x y) ?_
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (1:ℝ))] with z hz
    exact fun n => wt_le x y n z hz
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  exact (W_sum x y hz).tsum_eq

end

/-! ## Translation by an arbitrary integer -/

section

lemma shift_theta (k : ℤ) (z t : ℂ) :
    jacobiTheta₂ z (t+k) = jacobiTheta₂ (z+k/2) t ∧
    jacobiTheta₂' z (t+k) = jacobiTheta₂' (z+k/2) t := by
  have he (n : ℤ) : jacobiTheta₂_term n z (t+k) = jacobiTheta₂_term n (z+k/2) t := by
    have hd : Even (n^2-n) := by
      rw [Int.even_iff,sq,Int.sub_emod, Int.mul_emod n n]
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h <;> rw [h] <;> decide
    obtain ⟨m,hm⟩ := hd
    have hm' : (n:ℂ)^2-n = m+m := by exact_mod_cast hm
    unfold jacobiTheta₂_term
    rw [show 2*(π:ℂ)*I*n*z+π*I*n^2*(t+k) =
      2*π*I*n*(z+k/2)+π*I*n^2*t + ↑(m*k)*(2*π*I) by
        push_cast
        linear_combination (π:ℂ)*I*k*hm', Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  exact ⟨tsum_congr he,tsum_congr (fun n => by simp only [jacobiTheta₂'_term,he])⟩

lemma norm_translate (k : ℤ) (x y : ℝ) (t : ℂ) :
    ‖W x y (t+k)‖ = ‖W x (↑((k:ℝ)*x+y+k/2)) t‖ := by
  have hz : (x:ℂ)*(t+k)+y+k/2 = x*t+↑((k:ℝ)*x+y+k/2) := by push_cast; ring
  have he : (π:ℂ)*I*x*((x:ℂ)*(t+k)+y) =
      -π*I*x*k/2 + π*I*x*(x*t+↑((k:ℝ)*x+y+k/2)) := by push_cast; ring
  have hn : ‖exp (-(π:ℂ)*I*x*k/2)‖ = 1 := by
    rw [norm_exp]
    simp [div_ofNat_re,mul_re,mul_im]
  unfold W
  rw [he,Complex.exp_add, (shift_theta k _ t).1,(shift_theta k _ t).2,hz,
    mul_assoc (exp (-(π:ℂ)*I*x*k/2)), norm_mul,hn,one_mul]

end

/-! ## Vanishing at every cusp and holomorphy -/

section

lemma W_step (a b c d k : ℤ) (x y : ℝ) (t : ℂ) (ht : 0 < t.im)
    (h : 0 < a*d-b*c) :
    ‖W x y (act a b c d t)‖ ^ 2 / ‖(c:ℂ)*t+d‖ ^ 3 =
    ‖W (↑((k:ℝ)*x+y+k/2)) (↑(-x)) (act c d (k*c-a) (k*d-b) t)‖ ^ 2 /
      ‖(↑(k*c-a):ℂ)*t+↑(k*d-b)‖ ^ 3 := by
  let u := act c d (k*c-a) (k*d-b) t
  let E := (↑(k*c-a):ℂ)*t+↑(k*d-b)
  obtain ⟨hu, hD, ha⟩ := step_act ht h k
  have hn : ‖root u‖ ^ 2 = ‖u‖ := by rw [← norm_pow,root_sq,norm_mul,norm_neg,norm_I,one_mul]
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [ha,norm_translate, (invert_pair _ _ _ hu).2,Complex.ofReal_neg,← hD,
    norm_mul, norm_mul, norm_mul, mul_pow,mul_pow,hn]
  change ‖u‖ * ‖u‖ ^ 2 * _ / (‖u‖ * ‖E‖) ^ 3 = _ / ‖E‖ ^ 3
  rw [mul_pow, ← pow_succ',mul_div_mul_left _ _ (pow_ne_zero _ hu')]

lemma W_all_cusps (a b c d : ℤ) (x y : ℝ) (h : 0 < a*d-b*c) :
    Tendsto (fun z : ℂ => ‖W x y (act a b c d z)‖ ^ 2 / ‖(c:ℂ)*z+d‖ ^ 3)
      (comap im atTop) (𝓝 0) := by
  by_cases hc : c = 0
  · subst c
    have hd : 0 < (a:ℝ)*d := by exact_mod_cast (show 0 < a*d by simpa using h)
    have hn : d ≠ 0 := by rintro rfl; simp at h
    have hq : 0 < (a:ℝ)/d := div_pos_iff.mpr (mul_pos_iff.mp hd)
    have ht : Tendsto (act a b 0 d) (comap im atTop) (comap im atTop) := by
      rw [tendsto_comap_iff]
      refine (tendsto_comap.const_mul_atTop hq).congr' (Eventually.of_forall fun z => ?_)
      simp [act,div_eq_mul_inv,mul_im, mul_re]
      have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp
    have hW := ((W_decay x y).comp ht).norm.pow 2
    simpa [Function.comp_def] using hW.div_const (‖(d:ℂ)‖^3)
  obtain ⟨k,hk⟩ := closer (a:=a) hc
  have ih := W_all_cusps c d (k*c-a) (k*d-b) ((k:ℝ)*x+y+k/2) (-x)
    (by rw [step_det]; exact h)
  refine ih.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  exact (W_step a b c d k x y z hz h).symm
termination_by c.natAbs

lemma F_cusp : cusp 1 F := by
  intro a b c d h
  have hd : 0 < 2*a*d - 2*b*c := by
    rw [mul_assoc,mul_assoc,← mul_sub,h]
    norm_num
  have hh := W_all_cusps (2*a) (2*b) c d 0 (1/4) hd
  have he (z : ℂ) : act (2*a) (2*b) c d z = 2*act a b c d z := by
    unfold act
    rw [← mul_div_assoc]
    congr 1
    push_cast
    ring
  simp only [he,Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat] at hh
  have hw := hh.div_const (‖(4:ℂ)*π‖^2)
  rw [zero_div] at hw
  refine hw.congr' (Eventually.of_forall fun z => ?_)
  simp only [F,norm_div,norm_neg,div_pow]
  exact div_right_comm _ _ _

lemma F_holo : DifferentiableOn ℂ F {z | 0 < z.im} := by
  intro z hz
  have hd := W_holo 0 (1/4) (2*z) (even_arg hz)
  simp only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hd
  exact ((hd.comp z (show DifferentiableAt ℂ (fun t : ℂ => 2*t) z by fun_prop)).neg.div_const
    _).differentiableWithinAt

end

/-! ## The coefficients and their Hecke relations -/

section

def eps (n : ℕ) : ℂ := ZMod.χ₄ n

def v (n : ℕ) : ℂ := if IsSquare n then n.sqrt * eps n.sqrt else 0

lemma v_sq (n : ℕ) : v (n^2) = n * eps n := by
  rw [v, if_pos (IsSquare.sq _), Nat.sqrt_eq']

lemma v_one : v 1 = 1 := by simp [v, eps]

lemma v_zero : v 0 = 0 := by simp [v]

lemma eps_mul (m n : ℕ) : eps (m*n) = eps m * eps n := by
  simp only [eps,Nat.cast_mul,map_mul,Int.cast_mul]

lemma v_prime (p : ℕ) (hp : p.Prime) : v p = 0 := by
  exact if_neg hp.prime.not_isSquare

lemma v_scale (p n : ℕ) (hp : p.Prime) :
    v (p^2*n) = p * eps p * v n := by
  by_cases h : IsSquare n
  · obtain ⟨m,hm⟩ := h
    rw [← sq] at hm
    rw [hm, ← mul_pow, v_sq, v_sq,eps_mul,Nat.cast_mul]
    ring
  · have h' : ¬IsSquare (p^2*n) := by
      rintro ⟨m,hm⟩
      rw [← sq] at hm
      have hd := hp.dvd_of_dvd_pow (n := 2) (show p ∣ m^2 by rw [← hm,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨r,rfl⟩ := hd
      rw [mul_pow] at hm
      exact h ⟨r, by rw [← sq]; exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hm⟩
    simp [v,h,h']

lemma v_mid (p n : ℕ) [Fact p.Prime] (ho : p ≠ 2) (h : ¬p^2 ∣ n) :
    (legendreSym p (-1*n) : ℂ) * v n = eps p * v n := by
  by_cases hs : IsSquare n
  · obtain ⟨m,hm⟩ := hs
    rw [← sq] at hm
    have hnd : ¬p ∣ m := fun he => h (hm.symm ▸ pow_dvd_pow_of_dvd he 2)
    have hne : ((↑m : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      exact hnd
    rw [hm,Nat.cast_pow,legendreSym.mul,legendreSym.at_neg_one ho,legendreSym.sq_one' p hne,mul_one]
    rfl
  · simp [v, hs]

lemma eigen : hecke 1 16 1 v := by
  intro p hp
  by_cases h : p ∣ 4*16
  · refine ⟨p * eps p, fun n _ => ?_⟩
    rw [if_pos h, add_zero, v_scale p n hp.out]
  have ho : p ≠ 2 := by intro he; rw [he] at h; exact h (by decide)
  have hχ : (1 : DirichletCharacter ℂ (4*16)) p = 1 :=
    MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp.out).mpr h)
  have hs : eps p ^ 2 = 1 := by
    have hn : ((-1:ℤ) : ZMod p) ≠ 0 := by simp
    unfold eps
    rw [← legendreSym.at_neg_one ho, ← Int.cast_pow,legendreSym.sq_one p hn,Int.cast_one]
  refine ⟨(p+1)*eps p, fun n _ => ?_⟩
  rw [if_neg h, hχ, v_scale p n hp.out]
  norm_num only [Nat.cast_one, pow_one, sub_self, zpow_zero, one_mul, mul_one,
    show (2:ℤ)*1-1=1 by rfl, zpow_one, one_pow]
  split
  · rename_i hd
    obtain ⟨m,rfl⟩ := hd
    have hz : legendreSym p (-1 * ↑(p^2*m)) = 0 := by
      rw [legendreSym.eq_zero_iff]
      simp
    rw [hz, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos 2), v_scale p m hp.out]
    push_cast
    linear_combination -(p:ℂ)*v m * hs
  · rename_i hd
    rw [v_mid p n ho hd]
    ring

end

/-! ## Fourier expansion by pairing opposite integers -/

section

lemma eps_formula (n : ℕ) :
    exp (n * ((π:ℂ)/2 * I)) - exp (-(n * ((π:ℂ)/2 * I))) = 2*I*eps n := by
  rw [Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I,
    Complex.I_pow_eq_pow_mod,eps,ZMod.χ₄_nat_mod_four]
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h | h | h | h <;>
    rw [h] <;> norm_num [ZMod.χ₄_nat_eq_if_mod_four,I_sq,I_pow_three,inv_I] <;> ring

lemma fourier_term (n : ℕ) (z : ℂ) :
    wt 0 (1/4) n (2*z) + wt 0 (1/4) (-↑n) (2*z) =
      -(4*π) * (v (n^2) * exp (2*π*I*↑(n^2)*z)) := by
  have hp : (π:ℂ)*I*(↑(n:ℤ)+(0:ℂ))^2*(2*z) + π*I*(2*↑(n:ℤ)+0)*(1/4) =
      2*π*I*↑(n^2)*z + n*(π/2*I) := by push_cast; ring
  have hn : (π:ℂ)*I*(↑(-(n:ℤ))+(0:ℂ))^2*(2*z) + π*I*(2*↑(-(n:ℤ))+0)*(1/4) =
      2*π*I*↑(n^2)*z + -(n*(π/2*I)) := by push_cast; ring
  unfold wt
  rw [hp,hn,Complex.exp_add,Complex.exp_add, v_sq]
  simp only [Int.cast_neg,Int.cast_natCast,add_zero]
  rw [show (4:ℂ)*π = -(2*π*I*(2*I)) by
    rw [mul_assoc (2*(π:ℂ)), mul_left_comm I, I_mul_I]; ring]
  linear_combination 2*(π:ℂ)*I*n*exp (2*π*I*↑(n^2)*z) * eps_formula n

lemma fourier (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun n : ℕ => v n * exp (2*π*I*n*z)) (F z) := by
  have hinj : Function.Injective (fun n : ℕ => n^2) :=
    fun _ _ h => by simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  have hout (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => m^2)) :
      v n * exp (2*π*I*n*z) = 0 := by
    have h : ¬IsSquare n := fun ⟨m,hm⟩ => hn ⟨m, by simp only [hm,sq]⟩
    simp [v,h]
  apply (hinj.hasSum_iff hout).mp
  have h := (W_sum 0 (1/4) (even_arg hz)).nat_add_neg
  simp only [fourier_term, show wt 0 (1/4) 0 (2*z) = 0 by simp [wt],add_zero] at h
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : -(4:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) hπ
  have h' := h.mul_left (-(4*π:ℂ))⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ (show -(4*π:ℂ) ≠ 0 by rwa [neg_mul] at hd),
    one_mul] at h'
  simpa only [Function.comp_def,F,div_eq_mul_inv,inv_neg,neg_mul,mul_neg,mul_comm] using h'

end

/-! ## Evaluation of the full Dirichlet series -/

section

lemma norm_sq_odd {n : ℕ} (h : n%2 ≠ 0) :
    ‖normalized 1 v (n^2)‖^2 = n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : ‖eps n‖ = 1 := by
    rw [eps,ZMod.χ₄_nat_eq_if_mod_four,if_neg h]
    split <;> simp
  have hq : 0 ≤ ((n:ℝ)^2)^(((1:ℝ)-1/2)/2) := by positivity
  rw [normalized, v_sq,Nat.cast_one,Nat.cast_pow,norm_div, norm_mul,
    Complex.norm_natCast,he,mul_one,Complex.norm_of_nonneg hq,div_pow,
    ← Real.rpow_mul_natCast (sq_nonneg _),← Real.rpow_natCast_mul hn.le]
  norm_num
  field_simp

lemma sq_term (s : ℂ) (n : ℕ) :
    term 1 v s (n^2) = if n%2=0 then 0 else 1/(n:ℂ)^(2*s-1) := by
  by_cases h : n%2=0
  · have he : eps n = 0 := by rw [eps,ZMod.χ₄_nat_eq_if_mod_four,if_pos h,Int.cast_zero]
    simp [term,normalized,v_sq,he,h]
  have hn : n ≠ 0 := by omega
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term,if_neg (pow_ne_zero _ hn),norm_sq_odd h,if_neg h,
    Complex.ofReal_natCast,Nat.cast_pow,Complex.cpow_sub _ _ hn',Complex.cpow_one,
    show (n:ℂ)^(2*s) = ((n:ℂ)^2)^s by
      simpa using Complex.natCast_cpow_natCast_mul n 2 s,div_div_eq_mul_div]
  simp

def whole (s : ℂ) := (1 - 1/(2:ℂ)^(2*s-1)) * riemannZeta (2*s-1)

lemma sum_odd (u : ℂ) (hu : 1 < u.re) :
    HasSum (fun n : ℕ => if n%2=0 then 0 else 1/(n:ℂ)^u)
      ((1 - 1/(2:ℂ)^u) * riemannZeta u) := by
  have hz : HasSum (fun n : ℕ => 1/(n:ℂ)^u) (riemannZeta u) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hu]
    exact (Complex.summable_one_div_nat_cpow.mpr hu).hasSum
  have he : HasSum (fun n : ℕ => if n%2=0 then 1/(n:ℂ)^u else 0)
      (1/(2:ℂ)^u * riemannZeta u) := by
    have hi : Function.Injective (fun n : ℕ => 2*n) := by intro n m h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
    refine (hi.hasSum_iff ?_).mp ?_
    · intro n hn
      have hq : n%2 ≠ 0 := fun h => hn ⟨n/2,show 2*(n/2) = n by omega⟩
      simp [hq]
    · refine (hz.mul_left (1/(2:ℂ)^u)).congr_fun ?_
      intro n
      simp only [Function.comp_apply,if_pos (show 2*n%2=0 by omega),
        Nat.cast_mul,div_mul_div_comm,one_mul]
      rw [Complex.natCast_mul_natCast_cpow,Nat.cast_ofNat]
  rw [sub_mul,one_mul]
  refine (hz.sub he).congr_fun fun n => ?_
  split <;> simp

lemma full_sum {s : ℂ} (hs : 1 < s.re) : HasSum (term 1 v s) (whole s) := by
  have hu : 1 < (2*s-1).re := by simp [two_mul]; linarith
  have hinj : Function.Injective (fun n : ℕ => n^2) :=
    fun _ _ h => by simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    have h : ¬IsSquare n := fun ⟨m,hm⟩ => hn ⟨m, by simp only [hm,sq]⟩
    simp [term,normalized,v,h]
  · simpa only [Function.comp_def, sq_term,whole] using sum_odd _ hu

end

/-! ## The prime series vanishes while the full series is positive -/

section

lemma full_lower (x : ℝ) (hx : 1 < x) : 1 ≤ (whole x).re := by
  have h := Complex.hasSum_re (full_sum (s:=x) hx)
  have h₁ : (term 1 v x 1).re = 1 := by simp [term,normalized,v_one]
  rw [← h.tsum_eq,← h₁]
  apply h.summable.le_tsum 1
  intro n _
  unfold term
  split
  · simp
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg _) x,
      ← Complex.ofReal_div,Complex.ofReal_re]
    positivity

lemma prime_zero (s : ℂ) :
    HasSum (fun n : ℕ => if n.Prime then term 1 v s n else 0) 0 := by
  refine hasSum_zero.congr_fun fun n => ?_
  by_cases hp : n.Prime
  · simp [hp,term,normalized,v_prime n hp]
  · simp [hp]

lemma obstruction : ¬ multiplierEquation 1 v := by
  rintro ⟨Δ,hΔ,σ,h⟩
  obtain ⟨x,hx,hne⟩ := hΔ (max σ 1)
  obtain ⟨hs,h₁⟩ := max_lt_iff.mp hx
  obtain ⟨w,hw,hm⟩ := h x hs
  have he := hm.unique (prime_zero x)
  rw [hw.unique (full_sum (s:=x) h₁)] at he
  have hl := full_lower x h₁
  rw [(mul_eq_zero.mp he).resolve_left hne,Complex.zero_re] at hl
  exact (not_le.mpr zero_lt_one) hl

lemma witness : eigenCusp 1 16 1 v :=
  ⟨v_zero,⟨1,by rw [v_one]; exact one_ne_zero⟩,eigen,
    F, F_holo, F_cusp, fourier, level⟩

end

end Unary

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247396.main) := by
  intro h
  exact Unary.obstruction (h 1 16 (by decide) 1 Unary.v Unary.witness)
