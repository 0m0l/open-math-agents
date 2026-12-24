import OMAStatements.S_oeis_a351312
import Mathlib

/-! A rational section for bounded representations by two fourth powers minus a square.

Problem A351312, posed by Zhi-Wei Sun. Credit: @i-qedaudit.

For a normalized target t set c=t-u^4, y=u+s*v, x=w/v, and z=c*v^2/2-x^2.
Matching the coefficients up to degree two in the auxiliary equation
c*w^2 = c^2*v^4/4 + t - y^4 leaves a rational fourth intersection.
Two explicit specializations at t=1 and t=-1 have z^2 < 2. Rational scales
near the positive real fourth root of |m| transfer that strict estimate to
the prescribed integer. The construction uses only algebra and continuity.
-/

/-! A rational section of the family of diagonal quartic double covers. -/
namespace QuarticSection
variable {K : Type*} [Field K] [CharZero K]

def c (t u : K) : K := t - u^4
def a (t u s : K) : K := -(2*u^3*s)/c t u
def b (t u s : K) : K := -(6*u^2*s^2/c t u + (a t u s)^2)/2
def k (t u s : K) : K := 2*c t u*a t u s*b t u s + 4*u*s^3
def j (t u s : K) : K := c t u*(b t u s)^2 - (c t u)^2/4 + s^4
def v (t u s : K) : K := -k t u s/j t u s
def w (t u s : K) : K := 1+a t u s*v t u s+b t u s*(v t u s)^2
def x (t u s : K) : K := w t u s/v t u s
def y (t u s : K) : K := u+s*v t u s
def z (t u s : K) : K := c t u*(v t u s)^2/2-(x t u s)^2

theorem identity (t u s : K) (hc : c t u ≠ 0) (hj : j t u s ≠ 0)
    (hv : v t u s ≠ 0) : t = (x t u s)^4 + (y t u s)^4 - (z t u s)^2 := by
  have h0 : c t u - t + u^4 = 0 := by unfold c; ring
  have h1 : 2*c t u*a t u s + 4*u^3*s=0 := by
    unfold a
    field_simp [hc]
    <;> ring
  have h2 : c t u*((a t u s)^2+2*b t u s)+6*u^2*s^2 = 0 := by
    unfold b
    field_simp [hc]
    <;> ring
  have h3 : k t u s + j t u s * v t u s=0 := by 
    unfold v
    field_simp [hj]
    <;> ring
  unfold k j at h3
  have h4 : c t u*(w t u s)^2=(c t u*(v t u s)^2/2)^2+t-(y t u s)^4 := by
    unfold w y
    linear_combination h0 + v t u s*h1 + (v t u s)^2*h2 + (v t u s)^3*h3
  have hx : x t u s * v t u s = w t u s := div_mul_cancel₀ _ hv
  rw [←hx] at h4
  unfold z
  linear_combination -h4

end QuarticSection

namespace QuarticSection

theorem positive_center :
    c (1:ℝ) (1/2) ≠ 0 ∧ j (1:ℝ) (1/2) 2 ≠ 0 ∧ v (1:ℝ) (1/2) 2 ≠ 0 ∧
      (z (1:ℝ) (1/2) 2)^2 < 2 := by
  norm_num [z,x,w,v,k,j,b,a,c]

theorem negative_center :
    c (-1:ℝ) 2 ≠ 0 ∧ j (-1:ℝ) 2 6 ≠ 0 ∧ v (-1:ℝ) 2 6 ≠ 0 ∧
      (z (-1:ℝ) 2 6)^2 < 2 := by
  norm_num [z,x,w,v,k,j,b,a,c]

end QuarticSection

namespace QuarticSection
open Filter Topology

@[simp] theorem cast_c (t u : ℚ) : ((c t u : ℚ):ℝ) = c (t:ℝ) (u:ℝ) := by simp [c]

@[simp] theorem cast_a (t u s : ℚ) : ((a t u s : ℚ):ℝ) = a (t:ℝ) (u:ℝ) (s:ℝ) := by simp [a]

@[simp] theorem cast_b (t u s : ℚ) : ((b t u s : ℚ):ℝ) = b (t:ℝ) (u:ℝ) (s:ℝ) := by simp [b]

@[simp] theorem cast_k (t u s : ℚ) : ((k t u s : ℚ):ℝ) = k (t:ℝ) (u:ℝ) (s:ℝ) := by simp [k]

@[simp] theorem cast_j (t u s : ℚ) : ((j t u s : ℚ):ℝ) = j (t:ℝ) (u:ℝ) (s:ℝ) := by simp [j]

@[simp] theorem cast_v (t u s : ℚ) : ((v t u s : ℚ):ℝ) = v (t:ℝ) (u:ℝ) (s:ℝ) := by simp [v]

@[simp] theorem cast_w (t u s : ℚ) : ((w t u s : ℚ):ℝ) = w (t:ℝ) (u:ℝ) (s:ℝ) := by simp [w]

@[simp] theorem cast_x (t u s : ℚ) : ((x t u s : ℚ):ℝ) = x (t:ℝ) (u:ℝ) (s:ℝ) := by simp [x]

@[simp] theorem cast_y (t u s : ℚ) : ((y t u s : ℚ):ℝ) = y (t:ℝ) (u:ℝ) (s:ℝ) := by simp [y]

@[simp] theorem cast_z (t u s : ℚ) : ((z t u s : ℚ):ℝ) = z (t:ℝ) (u:ℝ) (s:ℝ) := by simp [z]

theorem chart_continuous (t u s : ℝ) (hc : c t u ≠ 0) (hj : j t u s ≠ 0)
    (hv : v t u s ≠ 0) :
    ContinuousAt (fun τ => c τ u) t ∧ ContinuousAt (fun τ => j τ u s) t ∧
    ContinuousAt (fun τ => v τ u s) t ∧ ContinuousAt (fun τ => z τ u s) t := by
  have hC : ContinuousAt (fun τ => c τ u) t := by unfold c; fun_prop
  have hA : ContinuousAt (fun τ => a τ u s) t := by unfold a; fun_prop (disch := assumption)
  have hB : ContinuousAt (fun τ => b τ u s) t := by unfold b; fun_prop (disch := assumption)
  have hK : ContinuousAt (fun τ => k τ u s) t := by unfold k; fun_prop
  have hJ : ContinuousAt (fun τ => j τ u s) t := by unfold j; fun_prop
  have hV : ContinuousAt (fun τ => v τ u s) t := by unfold v; fun_prop (disch := assumption)
  have hW : ContinuousAt (fun τ => w τ u s) t := by unfold w; fun_prop
  have hX : ContinuousAt (fun τ => x τ u s) t := by unfold x; fun_prop (disch := assumption)
  refine ⟨hC,hJ,hV,?_⟩
  unfold z
  fun_prop

theorem scale_near (m u s : ℚ) (r : ℝ) (hr : r≠0)
    (hc : c ((m:ℝ)/r^4) u ≠ 0) (hj : j ((m:ℝ)/r^4) u s ≠ 0)
    (hv : v ((m:ℝ)/r^4) u s ≠ 0)
    (hb : |r^2*z ((m:ℝ)/r^4) u s| < |(m:ℝ)|) :
    ∃ X Y Z : ℚ, m = X^4 + Y^4 - Z^2 ∧ 0 ≤ Z ∧ Z ≤ |m| := by
  have changeScale : ContinuousAt (fun q : ℝ => (m:ℝ)/q^4) r := by fun_prop (disch := positivity)
  obtain ⟨hC,hJ,hV,hZ⟩ := chart_continuous _ _ _ hc hj hv
  have scaledZ : ContinuousAt (fun q : ℝ => |q^2*z ((m:ℝ)/q^4) u s|) r :=
    ((continuousAt_id.pow 2).mul (hZ.comp (f := fun q : ℝ => (m:ℝ)/q^4) changeScale)).abs
  have near : ∀ᶠ q : ℝ in 𝓝 r,
      q≠0 ∧ c ((m:ℝ)/q^4) u ≠ 0 ∧ j ((m:ℝ)/q^4) u s ≠ 0 ∧ v ((m:ℝ)/q^4) u s ≠ 0 ∧
        |q^2*z ((m:ℝ)/q^4) u s| < |(m:ℝ)| := by
    filter_upwards [continuousAt_id.eventually_ne hr, (hC.comp (f := fun q : ℝ => (m:ℝ)/q^4) changeScale).eventually_ne hc,
      (hJ.comp (f := fun q : ℝ => (m:ℝ)/q^4) changeScale).eventually_ne hj, (hV.comp (f := fun q : ℝ => (m:ℝ)/q^4) changeScale).eventually_ne hv,
      scaledZ.eventually_lt_const hb] with q h0 h1 h2 h3 h4
    exact ⟨h0,h1,h2,h3,h4⟩
  have often : ∃ᶠ q : ℝ in 𝓝 r, q ∈ Set.range ((↑) : ℚ → ℝ) :=
    mem_closure_iff_frequently.mp (Rat.isDenseEmbedding_coe_real.dense r)
  obtain ⟨_,⟨q,rfl⟩,h0,h1,h2,h3,h4⟩ := (often.and_eventually near).exists
  let t := m/q^4
  have good : q≠0 ∧ c t u≠0 ∧ j t u s≠0 ∧ v t u s≠0 ∧ |q^2*z t u s| < |m| := by
    exact_mod_cast (show (q:ℝ)≠0 ∧ ((c t u:ℚ):ℝ)≠0 ∧ ((j t u s:ℚ):ℝ)≠0 ∧
      ((v t u s:ℚ):ℝ)≠0 ∧ |(q:ℝ)^2*((z t u s:ℚ):ℝ)| < |(m:ℝ)| from by
      simpa only [t,cast_c,cast_j,cast_v,cast_z,Rat.cast_div,Rat.cast_pow] using
        And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 h4))))
  obtain ⟨q0,nc,nj,nv,small⟩ := good
  refine ⟨q*x t u s,q*y t u s,|q^2*z t u s|,?_,abs_nonneg _,small.le⟩
  have rescale : t*q^4=m := div_mul_cancel₀ m (pow_ne_zero 4 q0)
  rw [sq_abs]
  linear_combination q^4*(identity t u s nc nj nv) - rescale

end QuarticSection

namespace QuarticSection
open Real

theorem from_center (m u s : ℚ) (σ : ℝ) (hm : (2:ℝ) ≤ |(m:ℝ)|)
    (sgn : (m:ℝ)=σ*|(m:ℝ)|)
    (center : c σ (u:ℝ) ≠ 0 ∧ j σ u s ≠ 0 ∧ v σ u s ≠ 0 ∧ (z σ u s)^2 < 2) :
    ∃ X Y Z : ℚ, m=X^4+Y^4-Z^2 ∧ 0≤Z ∧ Z≤|m| := by
  let r := √(√|(m:ℝ)|)
  have pos : 0 < r := sqrt_pos.mpr (sqrt_pos.mpr (by linarith))
  have four : r^4=|(m:ℝ)| := by
    rw [show r^4 = (r^2)^2 by ring]
    dsimp only [r]
    rw [sq_sqrt (sqrt_nonneg _),sq_sqrt (abs_nonneg _)]
  have atCenter : (m:ℝ)/r^4 = σ := (div_eq_iff (pow_ne_zero 4 pos.ne')).mpr (four ▸ sgn)
  obtain ⟨hc,hj,hv,hz⟩ := center
  apply scale_near m u s r pos.ne'
  · simpa only [atCenter] using hc
  · simpa only [atCenter] using hj
  · simpa only [atCenter] using hv
  · rw [atCenter]
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    calc
      |r^2*z σ u s|^2 = r^4*(z σ u s)^2 := by rw [sq_abs]; ring
      _ < r^4*2 := mul_lt_mul_of_pos_left hz (pow_pos pos _)
      _ ≤ |(m:ℝ)|^2 := by
        rw [four,pow_two]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

theorem integer_representation (m : ℤ) :
    ∃ X Y Z : ℚ, (m:ℚ)=X^4+Y^4-Z^2 ∧ 0≤Z ∧ Z≤|(m:ℚ)| := by
  by_cases small : -1 ≤ m ∧ m ≤ 1
  · have h : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨0,0,0,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num⟩
  · rcases le_total 0 m with nonneg | nonpos
    · have big : (2:ℝ) ≤ m := by exact_mod_cast (show (2:ℤ) ≤ m by omega)
      apply from_center (m:ℚ) (1/2) 2 1
      · simpa [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ))] using big
      · simp [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ))]
      · simpa using positive_center
    · have big : (m:ℝ) ≤ -2 := by exact_mod_cast (show m ≤ (-2:ℤ) by omega)
      apply from_center (m:ℚ) 2 6 (-1)
      · push_cast
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simp [abs_of_nonpos (by linarith : (m:ℝ) ≤ 0)]
      · simpa using negative_center

end QuarticSection

theorem OMA.solution : type_of% @OMA.S_oeis_a351312.main :=
  QuarticSection.integer_representation
