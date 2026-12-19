import OMAReductions.R_mo_203178_R1
noncomputable section
namespace TracePolynomial
open OMA.S_mo_203178 OMA.R_mo_203178_R1 MeasureTheory Set
def ext (x y : ℝ) (n : ℕ) (t : ℝ) := x*(1-t)^(n+1)+y*t^(n+1)
def weight (x y : ℝ) (n : ℕ) (t : ℝ) := x^2*(1-t)^(2*n)+y^2*t^(2*n)
theorem reg (x y : ℝ) (n : ℕ) : regular (ext x y n) := by
  unfold regular ext
  fun_prop
theorem derivExt (x y : ℝ) (n : ℕ) (t : ℝ) :
    deriv (ext x y n) t = -(n+1:ℕ)*x*(1-t)^n+(n+1:ℕ)*y*t^n := by
  have h := ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (n+1)).const_mul x).add
    (((hasDerivAt_id t).pow (n+1)).const_mul y)
  calc
    deriv (ext x y n) t = x*((↑(n+1:ℕ):ℝ)*(1-t)^(n+1-1)*(0-1))+y*((↑(n+1:ℕ):ℝ)*t^(n+1-1)*1) := h.deriv
    _ = _ := by simp; ring

theorem intWeight (x y : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, weight x y n t)=(x^2+y^2)/(2*(n:ℝ)+1) := by
  have right : (∫ t in (0:ℝ)..1, t^(2*n))=1/(2*(n:ℝ)+1) := by
    rw [integral_pow]; simp
  have left : (∫ t in (0:ℝ)..1, (1-t)^(2*n))=1/(2*(n:ℝ)+1) := by
    have e := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => t^(2*n)) 1
    simpa [right] using e
  unfold weight
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,left,right]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem estimates (a x y : ℝ) (n : ℕ) : bulk a (ext x y n) ≤
    2*(n+1:ℕ)^2*((x^2+y^2)/(2*(n:ℝ)+1))+2*a^2*((x^2+y^2)/(2*((n+1:ℕ):ℝ)+1)) := by
  let g (t : ℝ) := 2*((n+1:ℕ):ℝ)^2*weight x y n t+2*a^2*weight x y (n+1) t
  have eg : (∫ t in (0:ℝ)..1, g t)=
      2*((n+1:ℕ):ℝ)^2*((x^2+y^2)/(2*(n:ℝ)+1))+2*a^2*((x^2+y^2)/(2*((n+1:ℕ):ℝ)+1)) := by
    dsimp only [g]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intWeight,intWeight]
    all_goals apply Continuous.intervalIntegrable; unfold weight; fun_prop
  rw [←eg]
  unfold bulk
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable
    simp_rw [derivExt]
    unfold ext
    fun_prop
  · apply Continuous.intervalIntegrable
    unfold g weight
    fun_prop
  intro t _
  rw [derivExt]
  unfold ext g weight
  simp only [show 2*n=n*2 by omega, show 2*(n+1)=(n+1)*2 by omega, pow_mul, Nat.cast_add,Nat.cast_one]
  have sq (s t : ℝ) : (s+t)^2 ≤ 2*(s^2+t^2) := by nlinarith [sq_nonneg (s-t)]
  have he := sq (-((n:ℝ)+1)*x*(1-t)^n) (((n:ℝ)+1)*y*t^n)
  have hc := mul_le_mul_of_nonneg_left (sq (x*(1-t)^(n+1)) (y*t^(n+1))) (sq_nonneg a)
  convert add_le_add he hc using 1 <;> first | rfl | ring

theorem done : H2 := by
  refine ⟨6,by norm_num,?_⟩
  intro a ha x y
  let n := ⌊a⌋₊
  have an : (n:ℝ) ≤ a := Nat.floor_le (by linarith)
  have na : a<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨ext x y n,reg _ _ _,by simp [ext],by simp [ext],?_⟩
  apply (estimates a x y n).trans
  push_cast
  let b := x^2+y^2
  have bp : 0 ≤ b := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have h1 : ((n:ℝ)+1)^2/(2*n+1) ≤ n+1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (n:ℝ)]
  have h2 : a^2/(2*((n:ℝ)+1)+1) ≤ a := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ 2*((n:ℝ)+1)+1-a)]
  have e := add_le_add (mul_le_mul_of_nonneg_right h1 bp) (mul_le_mul_of_nonneg_right h2 bp)
  have e' : ((n:ℝ)+1+a)*b ≤ (3*a)*b := mul_le_mul_of_nonneg_right (by linarith) bp
  change _ ≤ 6*(a*b)
  change 2*((n:ℝ)+1)^2*(b/(2*n+1))+2*a^2*(b/(2*((n:ℝ)+1)+1)) ≤ _
  calc
    _ = 2*(((n:ℝ)+1)^2/(2*n+1)*b+a^2/(2*((n:ℝ)+1)+1)*b) := by ring
    _ ≤ 6*(a*b) := by nlinarith
end TracePolynomial
theorem OMA.solution : OMA.R_mo_203178_R1.H2 := TracePolynomial.done
