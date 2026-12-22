import OMAStatements.S_oeis_a359061
import Mathlib

section
namespace OMA.CompassPi

private def prec : ℕ := 10^85
private def loNat : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.sqrt ((2*prec + loNat i)*prec)
private def hiNat : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.sqrt ((2*prec + hiNat i)*prec) + 1
private def lo (i : ℕ) : ℚ := (loNat i : ℚ) / (prec : ℚ)
private def hi (i : ℕ) : ℚ := (hiNat i : ℚ) / (prec : ℚ)

set_option maxHeartbeats 10000000 in
theorem pi_low : (3.141592653589793238462643383279 : ℝ) < Real.pi := by
  pi_lower_bound [hi 1, hi 2, hi 3, hi 4, hi 5, hi 6, hi 7, hi 8, hi 9, hi 10, hi 11, hi 12, hi 13, hi 14, hi 15, hi 16, hi 17, hi 18, hi 19, hi 20, hi 21, hi 22, hi 23, hi 24, hi 25, hi 26, hi 27, hi 28, hi 29, hi 30, hi 31, hi 32, hi 33, hi 34, hi 35, hi 36, hi 37, hi 38, hi 39, hi 40, hi 41, hi 42, hi 43, hi 44, hi 45, hi 46, hi 47, hi 48, hi 49, hi 50, hi 51, hi 52, hi 53, hi 54, hi 55]

set_option maxHeartbeats 10000000 in
theorem pi_high : Real.pi < (3.141592653589793238462643383280 : ℝ) := by
  pi_upper_bound [lo 1, lo 2, lo 3, lo 4, lo 5, lo 6, lo 7, lo 8, lo 9, lo 10, lo 11, lo 12, lo 13, lo 14, lo 15, lo 16, lo 17, lo 18, lo 19, lo 20, lo 21, lo 22, lo 23, lo 24, lo 25, lo 26, lo 27, lo 28, lo 29, lo 30, lo 31, lo 32, lo 33, lo 34, lo 35, lo 36, lo 37, lo 38, lo 39, lo 40, lo 41, lo 42, lo 43, lo 44, lo 45, lo 46, lo 47, lo 48, lo 49, lo 50, lo 51, lo 52, lo 53, lo 54, lo 55]


end OMA.CompassPi
end

section
namespace OMA.CompassGrid

open Finset

def S : ℤ := 10^32
def A : ℤ := 99999998744549641240485461014070
def B : ℤ := 15845821852329001382227701445

def step (p : ℤ × ℤ) : ℤ × ℤ :=
  ((A*p.1-B*p.2)/S, (B*p.1+A*p.2)/S)

def point : ℕ → ℤ × ℤ
  | 0 => (S,0)
  | k+1 => step (point k)

theorem iterate_point (k m : ℕ) : (step^[m]) (point k) = point (k+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

noncomputable def unscale (p : ℤ×ℤ) : ℂ := ⟨(p.1:ℝ)/S, (p.2:ℝ)/S⟩
noncomputable def eta : ℂ := Complex.exp (((Real.pi/19826 : ℝ) : ℂ) * Complex.I)
noncomputable def w : ℂ := unscale (A,B)

private noncomputable def t₀ : ℝ := 0.00015845821918641144146386781919094
private noncomputable def z₀ : ℂ := (t₀:ℂ)*Complex.I
private noncomputable def T₆ : ℂ := ∑ k ∈ range 7, z₀^k / k.factorial

private theorem angle_error : |Real.pi/19826-t₀| ≤ 1 / 10^33 := by
  rw [abs_le]
  constructor <;> dsimp [t₀] <;> linarith [OMA.CompassPi.pi_low, OMA.CompassPi.pi_high]

private theorem exp_angle_error : ‖eta - Complex.exp z₀‖ ≤ 2/10^33 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [eta, z₀, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith [Real.abs_sin_sub_sin_le (Real.pi/19826) t₀, Real.abs_cos_sub_cos_le (Real.pi/19826) t₀,
    angle_error]

private theorem norm_z₀ : ‖z₀‖ = t₀ := by
  simp [z₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t₀ by norm_num [t₀])]

private theorem taylor_error : ‖Complex.exp z₀ - T₆‖ ≤ 1 / 10^29 := by
  have h := Complex.exp_bound (x := z₀) (by rw [norm_z₀]; norm_num [t₀]) (n:=7) (by decide)
  rw [norm_z₀] at h
  exact h.trans (by norm_num [t₀, Nat.factorial])

set_option maxHeartbeats 3000000 in
private theorem seed_round_error : ‖T₆-w‖ ≤ 1/10^30 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  norm_num [T₆,w,unscale,S,A,B,z₀,t₀,Finset.sum_range_succ,Nat.factorial, pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem seed_error : ‖eta-w‖ ≤ 2/10^29 := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub eta (Complex.exp z₀) w
  have h2 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp z₀) T₆ w
  linarith [exp_angle_error,taylor_error,seed_round_error]

@[simp] theorem norm_eta : ‖eta‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_w_le_one : ‖w‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm]
  norm_num [w,unscale,S,A,B,Complex.normSq_apply]

private theorem div_floor_residual (a : ℤ) :
    |(((a/S : ℤ):ℝ)/(S:ℝ)) - (a:ℝ)/((S:ℝ)^2)| ≤ 1/(S:ℝ) := by
  have hS : 0 < S := by norm_num [S]
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hdecomp := Int.emod_add_mul_ediv a S
  have hu : ((a % S : ℤ):ℝ) < S := by exact_mod_cast Int.emod_lt_of_pos a hS
  have hl : (0:ℝ) ≤ (a % S : ℤ) := by exact_mod_cast Int.emod_nonneg a hS.ne'
  have he : ((a/S : ℤ):ℝ)*(S:ℝ)+(a%S : ℤ) = (a:ℝ) := by
    exact_mod_cast (by linarith only [hdecomp] : (a/S)*S+a%S=a)
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

theorem step_error (p : ℤ×ℤ) : ‖unscale (step p) - w * unscale p‖ ≤ 2/(S:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hx := div_floor_residual (A*p.1-B*p.2)
  have hy := div_floor_residual (B*p.1+A*p.2)
  push_cast at hx hy
  simp only [unscale, step, w, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have hx' : (A:ℝ)/S*((p.1:ℝ)/S) - (B:ℝ)/S*((p.2:ℝ)/S) =
      ((A:ℝ)*p.1-(B:ℝ)*p.2)/(S:ℝ)^2 := by ring
  have hy' : (A:ℝ)/S*((p.2:ℝ)/S) + (B:ℝ)/S*((p.1:ℝ)/S) =
      ((B:ℝ)*p.1+(A:ℝ)*p.2)/(S:ℝ)^2 := by ring
  rw [hx',hy']
  calc
    _ ≤ 1/(S:ℝ) + 1/(S:ℝ) := add_le_add hx hy
    _ = _ := by ring

theorem point_error (k : ℕ) : ‖unscale (point k) - eta^k‖ ≤ (k:ℝ) * (3/10^29) := by
  induction k with
  | zero =>
    norm_num [point,unscale,S,Complex.ext_iff]
  | succ k ih =>
    have e1 := step_error (point k)
    have e2 : ‖w*unscale (point k)-w*eta^k‖ ≤ (k:ℝ)*(3/10^29) := by
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) norm_w_le_one).trans ih
    have e3 : ‖w*eta^k-eta^(k+1)‖ ≤ 2/10^29 := by
      rw [pow_succ', ← sub_mul, norm_mul, norm_pow, norm_eta, one_pow, mul_one, norm_sub_rev]
      exact seed_error
    have e4 := norm_sub_le_norm_sub_add_norm_sub (unscale (step (point k)))
      (w*unscale (point k)) (eta^(k+1))
    have e5 := norm_sub_le_norm_sub_add_norm_sub (w*unscale (point k)) (w*eta^k) (eta^(k+1))
    change ‖unscale (step (point k)) - eta^(k+1)‖ ≤ (k.succ:ℝ) * _
    rw [Nat.cast_succ]
    norm_num [S] at e1
    linarith

theorem coordinate_error {k : ℕ} (hk : k ≤ 40000) :
    |(unscale (point k)).re - (eta^k).re| ≤ 1/10^23 ∧
    |(unscale (point k)).im - (eta^k).im| ≤ 1/10^23 := by
  have hk' : (k:ℝ) ≤ 40000 := by exact_mod_cast hk
  have h := point_error k
  have h' : ‖unscale (point k)-eta^k‖ ≤ 1/10^23 := by linarith
  exact ⟨(Complex.abs_re_le_norm _).trans h', (Complex.abs_im_le_norm _).trans h'⟩


theorem coordinate_error_scaled {k : ℕ} (hk : k ≤ 40000) :
    |((point k).1:ℝ) - (S:ℝ)*(eta^k).re| ≤ 10^9 ∧
    |((point k).2:ℝ) - (S:ℝ)*(eta^k).im| ≤ 10^9 := by
  have transfer {a : ℤ} {x : ℝ} (h : |(a:ℝ)/(S:ℝ)-x| ≤ 1/10^23) :
      |(a:ℝ)-(S:ℝ)*x| ≤ 10^9 := by
    have hS : (0:ℝ) < S := by norm_num [S]
    rw [← show (a:ℝ)/(S:ℝ)*(S:ℝ)-x*(S:ℝ) = (a:ℝ)-(S:ℝ)*x by field_simp,
      ← sub_mul, abs_mul, abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_right h hS.le).trans (by norm_num [S])
  exact ⟨transfer (coordinate_error hk).1, transfer (coordinate_error hk).2⟩

end OMA.CompassGrid
end

section
open OMA.S_oeis_a359061
namespace OMA.DigonCoords

noncomputable section

def theta : ℝ := Real.pi/19826
def eta : ℂ := Complex.exp ((theta:ℂ)*Complex.I)
def radius (k : ℕ) : ℝ := 2 * Real.sin ((k:ℝ)*theta)
def center (j : ℕ) : ℂ := eta^(2*j+265)-eta^265

theorem eta_pow (j : ℕ) : eta^j = Complex.exp ((((j:ℝ)*theta:ℝ):ℂ)*Complex.I) := by
  rw [eta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem norm_eta : ‖eta‖ = 1 := by simp [eta, Complex.norm_exp_ofReal_mul_I]
theorem eta_ne : eta ≠ 0 := Complex.exp_ne_zero _

theorem source_vertex (j : ℕ) : vertex 19826 j = eta^(2*j) := by
  rw [vertex,eta_pow]
  congr 1
  unfold theta
  push_cast
  ring

def frame : ℂ ≃ᵢ ℂ where
  toFun z := eta^265*(z-1)
  invFun z := (eta^265)⁻¹*z+1
  left_inv z := by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ eta_ne),one_mul,sub_add_cancel]
  right_inv z := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ eta_ne),one_mul]
  isometry_toFun := Isometry.of_dist_eq (fun z w => by
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_pow,norm_eta,one_pow,one_mul]
    congr 1
    abel)

@[simp] theorem frame_vertex (j : ℕ) : frame (vertex 19826 j) = center j := by
  change eta^265*(vertex 19826 j-1)=_
  rw [source_vertex, mul_sub, mul_one, center, pow_add, mul_comm]

theorem radius_positive {k : ℕ} (hk : 0<k) (ht : k < 19826) : 0<radius k := by
  have hpi := Real.pi_pos
  have hkl : (0:ℝ)<k := by exact_mod_cast hk
  have hkt : (k:ℝ)<19826 := by exact_mod_cast ht
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by dsimp [theta]; positivity)
    (by dsimp [theta]; nlinarith [mul_pos (sub_pos.mpr hkt) hpi]))

private theorem radius_flip {k : ℕ} (hk : k≤19826) : radius (19826-k)=radius k := by
  unfold radius
  rw [Nat.cast_sub hk]
  rw [show ((19826:ℕ):ℝ)=19826 by norm_num,
    show (19826-(k:ℝ))*theta = Real.pi-k*theta by dsimp [theta]; ring,
    Real.sin_pi_sub]

private theorem chord_norm {k : ℕ} (hk : 0<k) (ht : k<19826) :
    ‖eta^(2*k)-1‖=radius k := by
  rw [eta_pow]
  have he : ((((2*k:ℕ):ℝ)*theta:ℝ):ℂ)*Complex.I =
      Complex.I*(((2*((k:ℝ)*theta):ℝ):ℂ)) := by push_cast; ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*((k:ℝ)*theta)/2=k*theta by ring,
    Real.norm_eq_abs]
  exact abs_of_pos (radius_positive hk ht)

theorem distance_forward (a k : ℕ) (hk : 0<k) (ht : k<19826) :
    dist (vertex 19826 a) (vertex 19826 (a+k))=radius k := by
  rw [dist_comm, dist_eq_norm,source_vertex,source_vertex,Nat.mul_add,pow_add,
    show eta^(2*a)*eta^(2*k)-eta^(2*a)=eta^(2*a)*(eta^(2*k)-1) by ring,
    norm_mul,norm_pow,norm_eta,one_pow,one_mul,chord_norm hk ht]

theorem radius_of_distance {i j : ℕ} (hi : i<19826) (hj : j<19826)
    (hne : vertex 19826 i ≠ vertex 19826 j) :
    ∃ k ∈ Set.Icc 1 9913, dist (vertex 19826 i) (vertex 19826 j)=radius k := by
  have ascending (u v : ℕ) (uv : u<v) (hu : v<19826) :
      ∃ k ∈ Set.Icc 1 9913, dist (vertex 19826 u) (vertex 19826 v)=radius k := by
    let t := v-u
    have ht : 0<t := by dsimp [t]; omega
    have hlt : t<19826 := by dsimp [t]; omega
    have he := distance_forward u t ht hlt
    rw [show u+t=v by dsimp [t]; omega] at he
    by_cases half : t≤9913
    · exact ⟨t,⟨ht,half⟩,he⟩
    · exact ⟨19826-t, ⟨by omega,by omega⟩, he.trans (radius_flip hlt.le).symm⟩
  rcases lt_trichotomy i j with h|h|h
  · exact ascending _ _ h hj
  · exact False.elim (hne (h ▸ rfl))
  · rw [dist_comm]; exact ascending _ _ h hi

theorem realize_radius {j k : ℕ} (hj : j<19826) (hk : k∈Set.Icc 1 9913) :
    ∃ l<19826, vertex 19826 j ≠ vertex 19826 l ∧
      dist (vertex 19826 j) (vertex 19826 l)=radius k := by
  obtain ⟨hk,hk'⟩ := hk
  have hlt : k<19826 := by omega
  have hpos := radius_positive hk hlt
  by_cases hh : j+k<19826
  · have hd := distance_forward j k hk hlt
    exact ⟨j+k,hh,dist_pos.mp (hd.trans_gt hpos),hd⟩
  · have hjk : j-k+k=j := by omega
    have hd := distance_forward (j-k) k hk hlt
    rw [hjk,dist_comm] at hd
    exact ⟨j-k,by omega,dist_pos.mp (hd.trans_gt hpos),hd⟩

def layout : Set (Set ℂ) :=
  {C | ∃ j < 19826, ∃ k ∈ Set.Icc 1 9913, C = Metric.sphere (center j) (radius k)}

theorem frame_image_circles : (Set.image frame) '' circles 19826 = layout := by
  ext C
  constructor
  · rintro ⟨_,⟨c,p,⟨j,hj,rfl⟩,⟨l,hl,rfl⟩,hjl,rfl⟩,rfl⟩
    obtain ⟨k,hk,hr⟩ := radius_of_distance hj hl hjl
    exact ⟨j,hj,k,hk,by rw [frame.image_sphere,frame_vertex,hr]⟩
  · rintro ⟨j,hj,k,hk,rfl⟩
    obtain ⟨l,hl,hn,hd⟩ := realize_radius hj hk
    refine ⟨Metric.sphere (vertex 19826 j) (dist (vertex 19826 j) (vertex 19826 l)),
      ⟨_,_,⟨j,hj,rfl⟩,⟨l,hl,rfl⟩,hn,rfl⟩,?_⟩
    rw [frame.image_sphere,frame_vertex,hd]

theorem frame_image_figure : frame '' figure 19826 = ⋃ C ∈ layout, C := by
  rw [figure,Set.image_iUnion₂,← frame_image_circles]
  ext z
  simp

@[simp] theorem center_zero : center 0 = 0 := by simp [center]

theorem center_second : center 9648 = -((radius 9648 : ℝ):ℂ) := by
  have h₁ : (19561:ℝ)*theta = Real.pi-265*theta := by unfold theta; ring
  have h₂ : (9648:ℝ)*theta = Real.pi/2-265*theta := by unfold theta; ring
  unfold center
  norm_num1
  rw [eta_pow,eta_pow]
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.exp_ofReal_mul_I_re,Complex.neg_re,
      Complex.ofReal_re,radius,Nat.cast_ofNat,h₁,h₂,Real.cos_pi_sub,Real.sin_pi_div_two_sub]
    ring
  · simp only [Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.neg_im,
      Complex.ofReal_im,Nat.cast_ofNat,h₁,Real.sin_pi_sub,sub_self,neg_zero]

theorem source_circle_iff (C : Set ℂ) :
    C ∈ circles 19826 ↔ ∃ j < 19826, ∃ k ∈ Set.Icc 1 9913,
      C = frame ⁻¹' Metric.sphere (center j) (radius k) := by
  constructor
  · intro hC
    have h : frame '' C ∈ layout := by
      rw [← frame_image_circles]
      exact ⟨C,hC,rfl⟩
    obtain ⟨j,hj,k,hk,he⟩ := h
    refine ⟨j,hj,k,hk,?_⟩
    rw [← he,Set.preimage_image_eq _ frame.injective]
  · rintro ⟨j,hj,k,hk,rfl⟩
    have h : Metric.sphere (center j) (radius k) ∈ layout := ⟨j,hj,k,hk,rfl⟩
    rw [← frame_image_circles] at h
    obtain ⟨C,hC,he⟩ := h
    rwa [← he,Set.preimage_image_eq _ frame.injective]

theorem mem_source_figure_iff (z : ℂ) :
    z ∈ figure 19826 ↔ ∃ j < 19826, ∃ k ∈ Set.Icc 1 9913,
      dist (frame z) (center j) = radius k := by
  change z ∈ ⋃ C ∈ circles 19826, C ↔ _
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨C,hC,hz⟩
    obtain ⟨j,hj,k,hk,rfl⟩ := (source_circle_iff C).mp hC
    exact ⟨j,hj,k,hk,hz⟩
  · rintro ⟨j,hj,k,hk,hz⟩
    exact ⟨_,(source_circle_iff _).mpr ⟨j,hj,k,hk,rfl⟩,hz⟩

theorem source_selected_first :
    frame ⁻¹' Metric.sphere (0:ℂ) (radius 1) ∈ circles 19826 := by
  apply (source_circle_iff _).mpr
  exact ⟨0,by norm_num,1,⟨by norm_num,by norm_num⟩,by rw [center_zero]⟩

theorem source_selected_second :
    frame ⁻¹' Metric.sphere (-((radius 9648 : ℝ):ℂ)) (radius 9673) ∈ circles 19826 := by
  apply (source_circle_iff _).mpr
  exact ⟨9648,by norm_num,9673,⟨by norm_num,by norm_num⟩,by rw [center_second]⟩



end
end OMA.DigonCoords
end

section
namespace OMA.CompassBox

/-- Every point in the closed small disk but outside the open big disk
lies in a thin rectangle at the rightmost point of the small circle. -/
theorem in_rectangle {x y r d s depth height : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (hH : 0 ≤ height) (hw : 0 ≤ depth)
    (hwidth : (d+r-s)*(d+r+s) ≤ 2*d*depth)
    (hheight : 2*r*depth ≤ height^2)
    (hsmall : x^2+y^2 ≤ r^2) (hbig : s^2 ≤ (x+d)^2+y^2) :
    |x-r| ≤ depth ∧ |y| ≤ height := by
  have hx : |x| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hr
  have hx' := abs_le.mp hx
  have hmul : 0 ≤ 2*d*(x-r+depth) := by nlinarith
  have hxlo : 0 ≤ x-r+depth := nonneg_of_mul_nonneg_right hmul (by positivity)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le_of_sq_le_sq ?_ hH⟩
  nlinarith [mul_nonneg (show 0 ≤ r-x by linarith) (show 0 ≤ r-x by linarith),
    mul_nonneg hr hxlo]

/-- The integer interval represented by a center coordinate and an error bound
also bounds the square of any coordinate in that interval. -/
theorem coordinate_square {a v e : ℝ} (h : |v-a| ≤ e) :
    (max 0 (|a|-e))^2 ≤ v^2 ∧ v^2 ≤ (|a|+e)^2 := by
  have he : 0 ≤ e := (abs_nonneg _).trans h
  have ha : |a| ≤ |v| + e := by
    calc |a| = |v + (a-v)| := by rw [show v+(a-v)=a by ring]
         _ ≤ |v| + |a-v| := abs_add_le _ _
         _ ≤ |v| + e := by rw [abs_sub_comm]; linarith
  have hv : |v| ≤ |a| + e := by
    calc |v| = |a+(v-a)| := by rw [show a+(v-a)=v by ring]
         _ ≤ |a|+|v-a| := abs_add_le _ _
         _ ≤ |a|+e := by linarith
  constructor
  · simpa only [sq_abs] using (sq_le_sq₀ (le_max_left 0 _) (abs_nonneg v)).mpr
      (max_le (abs_nonneg v) (by linarith))
  · simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) (add_nonneg (abs_nonneg a) he)).mpr hv

/-- A gap in a monotone list of circle radii excludes every circle except
possibly a single designated index. The two extreme gaps include an empty side. -/
theorem sparse_radius {last lo hi k : ℕ} {q : ℕ → ℝ} {z : ℝ}
    (mono : ∀ a b, a ≤ b → b ≤ last → q a ≤ q b)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ last) (hk : k ≤ lo ∨ hi ≤ k)
    (hlo : lo = 0 ∨ (lo ≤ last ∧ q lo < z))
    (hhi : last < hi ∨ z < q hi) : z ≠ q k := by
  intro e
  rcases hk with h | h
  · rcases hlo with h₀ | ⟨hl, hz⟩
    · omega
    · linarith [mono k lo h hl]
  · rcases hhi with hb | hz
    · omega
    · linarith [mono hi k h hk₂]

end OMA.CompassBox
end

section
namespace OMA.CompassCheck

abbrev ZPoint := ℤ × ℤ

def scale : ℤ := 10^32
def error : ℤ := 10^9
def depth : ℤ := 15 * 10^18
def height : ℤ := 10^24

def rad (p : ℕ → ZPoint) (k : ℕ) : ℤ := 2 * (p k).2
def vx (p : ℕ → ZPoint) (j : ℕ) : ℤ :=
  rad p 1 - (p (2*j+265)).1 + (p 265).1
def vy (p : ℕ → ZPoint) (j : ℕ) : ℤ := (p 265).2 - (p (2*j+265)).2
def dx : ℤ := depth + 4*error
def dy : ℤ := height + 2*error
def lower (p : ℕ → ZPoint) (j : ℕ) : ℤ :=
  (max 0 (|vx p j| - dx))^2 + (max 0 (|vy p j| - dy))^2
def upper (p : ℕ → ZPoint) (j : ℕ) : ℤ :=
  (|vx p j| + dx)^2 + (|vy p j| + dy)^2
def upperIndex (j l : ℕ) : ℕ :=
  if j = 0 ∨ j = 9648 then l+2 else l+1

def check (p : ℕ → ZPoint) (l j : ℕ) : Bool := decide (
  l ≤ 9913 ∧
  (j = 0 → l = 0) ∧ (j = 9648 → l = 9672) ∧
  (l = 0 ∨ (rad p l + 2*error)^2 < lower p j) ∧
  (9913 < upperIndex j l ∨
    (2*error ≤ rad p (upperIndex j l) ∧
     upper p j < (rad p (upperIndex j l) - 2*error)^2)))

/-- The integer tests are sufficient for every radius, including the two
exceptional centers and gaps at either end of the list. -/
theorem excludes {p : ℕ → ZPoint} {q : ℕ → ℝ} {j l k : ℕ} {z : ℝ}
    (pass : check p l j = true)
    (hlo : (lower p j : ℝ) ≤ z) (hhi : z ≤ (upper p j : ℝ))
    (mono : ∀ a b, a ≤ b → b ≤ 9913 → q a ≤ q b)
    (qapprox : ∀ i ≤ 9913, |q i - (rad p i : ℝ)| ≤ 2*(error:ℝ))
    (qpos : ∀ i ≤ 9913, 0 ≤ q i)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 9913)
    (h₀ : j = 0 → k ≠ 1) (hc : j = 9648 → k ≠ 9673) : z ≠ (q k)^2 := by
  simp only [check, decide_eq_true_eq] at pass
  obtain ⟨hl, h1, h2, hlow, hhigh⟩ := pass
  by_cases hk : k ≤ l
  · rcases hlow with hl0 | h
    · omega
    have ht : q k ≤ (rad p l : ℝ) + 2 * (error:ℝ) := by
      have hb := (abs_le.mp (qapprox l hl)).2
      linarith [mono k l hk hl]
    have hs := (sq_le_sq₀ (qpos k hk₂) ((qpos k hk₂).trans ht)).mpr ht
    have hz : ((rad p l:ℝ)+2*(error:ℝ))^2 < (lower p j:ℝ) := by exact_mod_cast h
    linarith
  · have hu : upperIndex j l ≤ k := by
      unfold upperIndex
      split_ifs with e
      · rcases e with e | e
        · specialize h1 e
          specialize h₀ e
          omega
        · specialize h2 e
          specialize hc e
          omega
      · omega
    rcases hhigh with big | ⟨he, h⟩
    · omega
    have hu' := hu.trans hk₂
    have he' : 0 ≤ (rad p (upperIndex j l):ℝ)-2*(error:ℝ) := by
      have : (2:ℝ)*(error:ℝ) ≤ (rad p (upperIndex j l):ℝ) := by exact_mod_cast he
      linarith
    have ht : (rad p (upperIndex j l):ℝ)-2*(error:ℝ) ≤ q k := by
      have hb := (abs_le.mp (qapprox _ hu')).1
      linarith [mono _ k hu hk₂]
    have hs := (sq_le_sq₀ he' (qpos k hk₂)).mpr ht
    have hz : (upper p j:ℝ) < ((rad p (upperIndex j l):ℝ)-2*(error:ℝ))^2 := by exact_mod_cast h
    linarith

end OMA.CompassCheck
end

section
open Set

namespace OMA.CompassFace

abbrev Figure (F : Set (Set ℂ)) : Set ℂ := ⋃ C ∈ F, C
abbrev Vertices (F : Set (Set ℂ)) : Set ℂ :=
  {z | ∃ A B, A ∈ F ∧ B ∈ F ∧ A ≠ B ∧ z ∈ A ∧ z ∈ B}
abbrev IsEdge (F : Set (Set ℂ)) (e : Set ℂ) : Prop :=
  ∃ C, C ∈ F ∧ ∃ z, z ∈ C \ Vertices F ∧ e = connectedComponentIn (C \ Vertices F) z
abbrev Sides (F : Set (Set ℂ)) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge F e ∧ e ⊆ frontier R}

abbrev Zero (f : ℂ → ℝ) : Set ℂ := {z | f z = 0}
abbrev Face (f g : ℂ → ℝ) : Set ℂ := {z | f z < 0 ∧ g z < 0}
abbrev Arc (f g : ℂ → ℝ) : Set ℂ := {z | f z = 0 ∧ g z < 0}

private theorem sign_on_component {S : Set ℂ} (f : ℂ → ℝ) (hf : Continuous f)
    {x : ℂ} (hx : x ∈ S) (hx' : f x < 0) (hzero : ∀ y ∈ S, f y ≠ 0)
    {y : ℂ} (hy : y ∈ connectedComponentIn S x) : f y < 0 := by
  by_contra! h
  obtain ⟨v, hv, heq⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hx) hy hf.continuousOn (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx'.le, h⟩)
  exact hzero v (connectedComponentIn_subset S x hv) heq

private theorem inside_figure {F : Set (Set ℂ)} {C : Set ℂ} (hC : C ∈ F) :
    C ⊆ Figure F := Set.subset_iUnion₂_of_subset C hC Subset.rfl

private theorem arc_component {F : Set (Set ℂ)} {f g : ℂ → ℝ}
    (hA : Zero f ∈ F) (hB : Zero g ∈ F) (hne : Zero f ≠ Zero g) (hg : Continuous g)
    (hpre : IsPreconnected (Arc f g)) (hclean : ∀ z ∈ Arc f g, z ∉ Vertices F)
    {x : ℂ} (hx : x ∈ Arc f g) :
    Arc f g = connectedComponentIn (Zero f \ Vertices F) x := by
  have hsub : Arc f g ⊆ Zero f \ Vertices F := fun z hz => ⟨hz.1,hclean z hz⟩
  apply Set.Subset.antisymm (hpre.subset_connectedComponentIn hx hsub)
  intro z hz
  have hA' := connectedComponentIn_subset (Zero f \ Vertices F) x hz
  refine ⟨hA'.1, sign_on_component g hg (hsub hx) hx.2 ?_ hz⟩
  intro v hv hv'
  exact hv.2 ⟨Zero f,Zero g,hA,hB,hne,hv.1,hv'⟩

/-- If the two signed curves cut out connected arcs and a connected open face,
and no third curve meets their closed wedge, the
bounded component has precisely two sides in the arrangement. -/
theorem two_sides (F : Set (Set ℂ)) (f g : ℂ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hA : Zero f ∈ F) (hB : Zero g ∈ F)
    (hne : Zero f ≠ Zero g)
    (hface : IsConnected (Face f g)) (hleft : IsConnected (Arc f g))
    (hright : IsConnected (Arc g f))
    (hclean : ∀ C ∈ F, ∀ z ∈ C, f z ≤ 0 → g z ≤ 0 → C = Zero f ∨ C = Zero g)
    (hcl : Arc f g ⊆ closure (Face f g)) (hcr : Arc g f ⊆ closure (Face f g)) :
    (∃ z, z ∉ Figure F ∧ Face f g = connectedComponentIn (Figure F)ᶜ z) ∧
    Sides F (Face f g) = {Arc f g, Arc g f} ∧ (Sides F (Face f g)).encard = 2 := by
  have houtside : Face f g ⊆ (Figure F)ᶜ := by
    intro z hz h
    obtain ⟨C,hC,hzC⟩ := Set.mem_iUnion₂.mp h
    rcases hclean C hC z hzC hz.1.le hz.2.le with h' | h'
    · exact hz.1.ne (show z ∈ Zero f from h' ▸ hzC)
    · exact hz.2.ne (show z ∈ Zero g from h' ▸ hzC)
  have clearA : ∀ z ∈ Arc f g, z ∉ Vertices F := by
    intro z hz h
    obtain ⟨C,D,hC,hD,hCD,hzC,hzD⟩ := h
    have hu : ∀ Q ∈ F, z ∈ Q → Q = Zero f := by
      intro Q hQ hzQ
      rcases hclean Q hQ z hzQ hz.1.le hz.2.le with hh | hh
      · exact hh
      · exact False.elim (hz.2.ne (show z ∈ Zero g from hh ▸ hzQ))
    exact hCD ((hu C hC hzC).trans (hu D hD hzD).symm)
  have clearB : ∀ z ∈ Arc g f, z ∉ Vertices F := by
    intro z hz h
    obtain ⟨C,D,hC,hD,hCD,hzC,hzD⟩ := h
    have hu : ∀ Q ∈ F, z ∈ Q → Q = Zero g := by
      intro Q hQ hzQ
      rcases hclean Q hQ z hzQ hz.2.le hz.1.le with hh | hh
      · exact False.elim (hz.2.ne (show z ∈ Zero f from hh ▸ hzQ))
      · exact hh
    exact hCD ((hu C hC hzC).trans (hu D hD hzD).symm)
  have compA := @arc_component F f g hA hB hne hg hleft.2 clearA
  have compB := @arc_component F g f hB hA hne.symm hf hright.2 clearB
  have hopen : IsOpen (Face f g) :=
    (isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const)
  have front : frontier (Face f g) = closure (Face f g) \ Face f g := by
    rw [frontier, hopen.interior_eq]
  have inA : Arc f g ⊆ frontier (Face f g) := by
    rw [front]
    exact fun z h => ⟨hcl h,fun hz => hz.1.ne h.1⟩
  have inB : Arc g f ⊆ frontier (Face f g) := by
    rw [front]
    exact fun z h => ⟨hcr h,fun hz => hz.2.ne h.1⟩
  have nonpos : closure (Face f g) ⊆ {z | f z ≤ 0 ∧ g z ≤ 0} :=
    closure_minimal (fun z hz => ⟨hz.1.le,hz.2.le⟩)
      ((isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const))
  have hreg : ∃ z, z ∉ Figure F ∧ Face f g = connectedComponentIn (Figure F)ᶜ z := by
    obtain ⟨x,hx⟩ := hface.nonempty
    refine ⟨x,houtside hx,Set.Subset.antisymm (hface.2.subset_connectedComponentIn hx houtside) ?_⟩
    intro z hz
    refine ⟨sign_on_component f hf (houtside hx) hx.1 ?_ hz,
      sign_on_component g hg (houtside hx) hx.2 ?_ hz⟩
    · exact fun v hv h0 => hv (inside_figure hA h0)
    · exact fun v hv h0 => hv (inside_figure hB h0)
  have hs : Sides F (Face f g) = {Arc f g, Arc g f} := by
    ext e
    constructor
    · rintro ⟨⟨C,hC,x,hx,rfl⟩, hsub⟩
      have hxfront := hsub (mem_connectedComponentIn hx)
      rw [front] at hxfront
      have hp := nonpos hxfront.1
      rcases hclean C hC x hx.1 hp.1 hp.2 with rfl | rfl
      · left
        exact (compA (x:=x) ⟨hx.1,lt_of_le_of_ne hp.2 (fun he => hx.2 ⟨_,_,hA,hB,hne,hx.1,he⟩)⟩).symm
      · right
        exact (compB (x:=x) ⟨hx.1,lt_of_le_of_ne hp.1 (fun he => hx.2 ⟨_,_,hA,hB,hne,he,hx.1⟩)⟩).symm
    · rintro (rfl | h)
      · obtain ⟨x,hx⟩ := hleft.nonempty
        exact ⟨⟨_,hA,x,⟨hx.1,clearA x hx⟩,compA hx⟩,inA⟩
      · obtain rfl : e = Arc g f := h
        obtain ⟨x,hx⟩ := hright.nonempty
        exact ⟨⟨_,hB,x,⟨hx.1,clearB x hx⟩,compB hx⟩,inB⟩
  refine ⟨hreg,hs,?_⟩
  have hdiff : Arc f g ≠ Arc g f := by
    obtain ⟨x,hx⟩ := hleft.nonempty
    intro he
    exact hx.2.ne ((he ▸ hx : x ∈ Arc g f).1)
  rw [hs, encard_insert_of_notMem (show Arc f g ∉ ({Arc g f} : Set (Set ℂ)) from hdiff),
    encard_singleton]
  rfl


/-- Canonical Euclidean coordinates in a frame whose first axis goes from
the small circle center to the large circle center. -/
def xy (x y : ℝ) : ℂ := ⟨x,y⟩

def mix (L U : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  xy ((1-p.2)*L p.1 + p.2*U p.1) p.1

def frameBand (T : ℂ → ℂ) (H : ℝ) (L U : ℝ → ℝ) : Set ℂ :=
  (fun p => T (mix L U p)) '' ((Ioo (-H) H) ×ˢ Ioo (0:ℝ) 1)

def frameArc (T : ℂ → ℂ) (H : ℝ) (L : ℝ → ℝ) : Set ℂ :=
  (fun y => T (xy (L y) y)) '' Ioo (-H) H

private theorem continuous_xy {X : Type*} [TopologicalSpace X]
    {x y : X → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => xy (x t) (y t)) := by
  exact Complex.continuous_ofReal.comp hx |>.add ((Complex.continuous_ofReal.comp hy).mul_const Complex.I) |>.congr
    (fun t => by apply Complex.ext <;> simp [xy])

/-- An open graph strip and its two bounding open arcs are connected;
both arcs are in its closure. This does not use a Jordan curve theorem. -/
theorem frame_geometry (T : ℂ → ℂ) (hT : Continuous T) {H : ℝ} (hH : 0 < H)
    (L U : ℝ → ℝ) (hL : Continuous L) (hU : Continuous U) :
    IsConnected (frameBand T H L U) ∧ IsConnected (frameArc T H L) ∧
    IsConnected (frameArc T H U) ∧ frameArc T H L ⊆ closure (frameBand T H L U) ∧
    frameArc T H U ⊆ closure (frameBand T H L U) := by
  have hI : IsConnected (Ioo (-H) H) := isConnected_Ioo (by linarith)
  have hJ : IsConnected (Ioo (0:ℝ) 1) := isConnected_Ioo zero_lt_one
  have hm : Continuous (mix L U) := by
    apply continuous_xy _ continuous_fst
    fun_prop
  have harc (V : ℝ → ℝ) (hV : Continuous V) :
      IsConnected (frameArc T H V) := hI.image _ (hT.comp (continuous_xy hV continuous_id)).continuousOn
  refine ⟨(hI.prod hJ).image _ (hT.comp hm).continuousOn,harc L hL,harc U hU,?_,?_⟩
  · rintro z ⟨y,hy,rfl⟩
    let k : ℝ → ℂ := fun t => T (mix L U (y,t))
    have hk : Continuous k := hT.comp (hm.comp (continuous_const.prodMk continuous_id))
    have sub : k '' Ioo 0 1 ⊆ frameBand T H L U := by
      rintro v ⟨t,ht,rfl⟩
      exact ⟨(y,t),⟨hy,ht⟩,rfl⟩
    have h0 : (0:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; simp
    have h := image_closure_subset_closure_image hk (mem_image_of_mem k h0)
    simpa [k,mix] using (closure_mono sub h)
  · rintro z ⟨y,hy,rfl⟩
    let k : ℝ → ℂ := fun t => T (mix L U (y,t))
    have hk : Continuous k := hT.comp (hm.comp (continuous_const.prodMk continuous_id))
    have sub : k '' Ioo 0 1 ⊆ frameBand T H L U := by
      rintro v ⟨t,ht,rfl⟩
      exact ⟨(y,t),⟨hy,ht⟩,rfl⟩
    have h1 : (1:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; simp
    have h := image_closure_subset_closure_image hk (mem_image_of_mem k h1)
    simpa [k,mix] using (closure_mono sub h)


/-- Equations for the small inside circle centered at zero and the large
outside circle centered at d. The intersection coordinate c is negative. -/
def smallF (a x y : ℝ) := x^2 + y^2 - a^2
def largeF (b d x y : ℝ) := b^2 - ((x-d)^2 + y^2)
noncomputable def lowerX (a y : ℝ) := -Real.sqrt (a^2-y^2)
noncomputable def upperX (b d y : ℝ) := d-Real.sqrt (b^2-y^2)

theorem circle_branches {a b d c H : ℝ} (hd : 0 < d) (hc : c < 0) (hH : 0 < H)
    (ha : a^2 = c^2+H^2) (hb : b^2 = (c-d)^2+H^2) (x y : ℝ) :
    ((smallF a x y < 0 ∧ largeF b d x y < 0) ↔
      y ∈ Ioo (-H) H ∧ lowerX a y < x ∧ x < upperX b d y) ∧
    ((smallF a x y = 0 ∧ largeF b d x y < 0) ↔ y ∈ Ioo (-H) H ∧ x = lowerX a y) ∧
    ((largeF b d x y = 0 ∧ smallF a x y < 0) ↔ y ∈ Ioo (-H) H ∧ x = upperX b d y) := by
  have hsum (w : ℝ) : smallF a w y + largeF b d w y = 2*d*(w-c) := by
    unfold smallF largeF
    nlinarith
  have hxy (w : ℝ) (hf : smallF a w y ≤ 0) (hfg : smallF a w y + largeF b d w y < 0) :
      w < c ∧ y ∈ Ioo (-H) H := by
    rw [hsum] at hfg
    have hw : w < c := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (by positivity) (sub_nonneg.mpr hn))) hfg
    have hysq : y^2 < H^2 := by
      unfold smallF at hf
      nlinarith [mul_pos (sub_pos.mpr hw) (show 0 < -c-w by linarith)]
    exact ⟨hw,abs_lt.mp ((sq_lt_sq.mp hysq).trans_eq (abs_of_pos hH))⟩
  have desc (hy : y ∈ Ioo (-H) H) :
      lowerX a y < upperX b d y ∧ upperX b d y < c ∧
      ∀ w < c, (smallF a w y < 0 ↔ lowerX a y < w) ∧
        (smallF a w y = 0 ↔ w = lowerX a y) ∧
        (largeF b d w y < 0 ↔ w < upperX b d y) ∧
        (largeF b d w y = 0 ↔ w = upperX b d y) := by
    have hysq : y^2 < H^2 := sq_lt_sq.mpr ((abs_lt.mpr hy).trans_eq (abs_of_pos hH).symm)
    have hradA : 0 < a^2-y^2 := by nlinarith [sq_nonneg c]
    have hradB : 0 < b^2-y^2 := by nlinarith [sq_nonneg (c-d)]
    have hl : lowerX a y < c := by
      unfold lowerX
      nlinarith [Real.sq_sqrt hradA.le, Real.sqrt_nonneg (a^2-y^2),
        Real.lt_sqrt_of_sq_lt (show (-c)^2 < a^2-y^2 by nlinarith)]
    have hu : upperX b d y < c := by
      unfold upperX
      linarith [Real.lt_sqrt_of_sq_lt (show (d-c)^2 < b^2-y^2 by nlinarith)]
    have sf (w : ℝ) : smallF a w y = (w-lowerX a y)*(w+lowerX a y) := by
      unfold smallF lowerX
      nlinarith [Real.sq_sqrt hradA.le]
    have lf (w : ℝ) : largeF b d w y = (upperX b d y-w)*(upperX b d y+w-2*d) := by
      unfold largeF upperX
      nlinarith [Real.sq_sqrt hradB.le]
    have signs (w : ℝ) (hw : w < c) :
        (smallF a w y < 0 ↔ lowerX a y < w) ∧ (smallF a w y = 0 ↔ w = lowerX a y) ∧
        (largeF b d w y < 0 ↔ w < upperX b d y) ∧ (largeF b d w y = 0 ↔ w = upperX b d y) := by
      have h1 : w+lowerX a y < 0 := by linarith
      have h2 : upperX b d y+w-2*d < 0 := by linarith
      rw [sf,lf]
      simp [mul_neg_iff, h1.not_gt,h2.not_gt,h1,h2,
        ne_of_lt h1, ne_of_lt h2,sub_pos, eq_comm]
      constructor <;> constructor <;> intro he <;> linarith
    have hzero : smallF a (lowerX a y) y = 0 := ((signs _ hl).2.1).mpr rfl
    have hlt : largeF b d (lowerX a y) y < 0 := by
      linarith [hsum (lowerX a y), mul_neg_of_pos_of_neg (show 0 < 2*d by positivity) (sub_neg.mpr hl)]
    exact ⟨((signs _ hl).2.2.1).mp hlt,hu,signs⟩
  constructor
  · constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨hx,hy⟩ := hxy x h1.le (add_neg h1 h2)
      exact ⟨hy,((desc hy).2.2 x hx).1.mp h1,((desc hy).2.2 x hx).2.2.1.mp h2⟩
    · rintro ⟨hy,hl,hu⟩
      have p := (desc hy).2.2 x (hu.trans (desc hy).2.1)
      exact ⟨p.1.mpr hl,p.2.2.1.mpr hu⟩
  constructor
  · constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨hx,hy⟩ := hxy x h1.le (by linarith)
      exact ⟨hy,((desc hy).2.2 x hx).2.1.mp h1⟩
    · rintro ⟨hy,rfl⟩
      have dsc := desc hy
      have p := dsc.2.2 _ (dsc.1.trans dsc.2.1)
      exact ⟨p.2.1.mpr rfl,p.2.2.1.mpr dsc.1⟩
  · constructor
    · rintro ⟨h2,h1⟩
      obtain ⟨hx,hy⟩ := hxy x h1.le (by linarith)
      exact ⟨hy,((desc hy).2.2 x hx).2.2.2.mp h2⟩
    · rintro ⟨hy,rfl⟩
      have dsc := desc hy
      have p := dsc.2.2 _ dsc.2.1
      exact ⟨p.2.2.2.mpr rfl,p.1.mpr dsc.1⟩


/-- Circle equations identify an almost internally tangent crescent with
the open strip parametrization used above, including the two arcs. -/
theorem circle_geometry {f g : ℂ → ℝ} (T : ℂ ≃ ℂ) (hT : Continuous T)
    {a b d c H : ℝ} (hd : 0 < d) (hc : c < 0) (hH : 0 < H)
    (ha : a^2 = c^2+H^2) (hb : b^2 = (c-d)^2+H^2)
    (hfT : ∀ x y, f (T (xy x y)) = smallF a x y)
    (hgT : ∀ x y, g (T (xy x y)) = largeF b d x y) :
    IsConnected (Face f g) ∧ IsConnected (Arc f g) ∧ IsConnected (Arc g f) ∧
    Arc f g ⊆ closure (Face f g) ∧ Arc g f ⊆ closure (Face f g) := by
  let L := lowerX a
  let U := upperX b d
  have br := circle_branches hd hc hH ha hb
  have lu (y : ℝ) (hy : y ∈ Ioo (-H) H) : L y < U y := by
    have hu := ((br (U y) y).2.2.mpr ⟨hy,rfl⟩).2
    change (U y)^2+y^2-a^2 < 0 at hu
    have ht : -(U y) < Real.sqrt (a^2-y^2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    change -Real.sqrt (a^2-y^2) < U y
    linarith
  have descR : Face f g = frameBand T H L U := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := T.surjective z
    change (f (T (xy x y)) < 0 ∧ g (T (xy x y)) < 0) ↔ _
    rw [hfT,hgT,(br x y).1]
    constructor
    · rintro ⟨hy,hxL,hxU⟩
      have hd' : 0 < U y-L y := sub_pos.mpr (lu y hy)
      refine ⟨(y,(x-L y)/(U y-L y)),⟨hy,div_pos (sub_pos.mpr hxL) hd',
          (div_lt_one hd').mpr (by linarith)⟩,?_⟩
      apply congrArg T
      apply Complex.ext
      · change (1-(x-L y)/(U y-L y))*(L y)+((x-L y)/(U y-L y))*(U y)=x
        field_simp
        ring
      · rfl
    · rintro ⟨⟨s,t⟩,⟨hs,ht⟩,hp⟩
      have he := T.injective hp
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      change (1-t)*L s+t*U s=x at hre
      change s=y at him
      subst s
      refine ⟨hs,?_,?_⟩
      · nlinarith [mul_pos ht.1 (sub_pos.mpr (lu y hs))]
      · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (lu y hs))]
  have descA : Arc f g = frameArc T H L := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := T.surjective z
    change (f (T (xy x y)) = 0 ∧ g (T (xy x y)) < 0) ↔ _
    rw [hfT,hgT,(br x y).2.1]
    constructor
    · rintro ⟨hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨s,hs,hp⟩
      have he := T.injective hp
      have hh : s = y := congrArg Complex.im he
      subst s
      exact ⟨hs,(congrArg Complex.re he).symm⟩
  have descB : Arc g f = frameArc T H U := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := T.surjective z
    change (g (T (xy x y)) = 0 ∧ f (T (xy x y)) < 0) ↔ _
    rw [hfT,hgT,(br x y).2.2]
    constructor
    · rintro ⟨hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨s,hs,hp⟩
      have he := T.injective hp
      have hh : s = y := congrArg Complex.im he
      subst s
      exact ⟨hs,(congrArg Complex.re he).symm⟩
  rw [descR,descA,descB]
  apply frame_geometry T hT hH L U
  · change Continuous (fun y : ℝ => -Real.sqrt (a^2-y^2))
    fun_prop
  · change Continuous (fun y : ℝ => d-Real.sqrt (b^2-y^2))
    fun_prop


/-- A compact interface for an arrangement of finitely or infinitely many circles.
The two input zero sets are the bounding circles, and every other member avoids
the closed crescent. Boundedness is equivalently inherited from the small disk. -/
theorem crescent_has_two_edges (F : Set (Set ℂ)) (f g : ℂ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hA : Zero f ∈ F) (hB : Zero g ∈ F)
    (hne : Zero f ≠ Zero g)
    (T : ℂ ≃ ℂ) (hT : Continuous T) {a b d c H : ℝ}
    (hd : 0 < d) (hc : c < 0) (hH : 0 < H)
    (ha : a^2 = c^2+H^2) (hb : b^2 = (c-d)^2+H^2)
    (hfT : ∀ x y, f (T (xy x y)) = smallF a x y)
    (hgT : ∀ x y, g (T (xy x y)) = largeF b d x y)
    (hclean : ∀ C ∈ F, ∀ z ∈ C, f z ≤ 0 → g z ≤ 0 → C = Zero f ∨ C = Zero g) :
    (∃ z, z ∉ Figure F ∧ Face f g = connectedComponentIn (Figure F)ᶜ z) ∧
    Bornology.IsBounded (Face f g) ∧ (Sides F (Face f g)).encard = 2 := by
  obtain ⟨hface,hleft,hright,hcl,hcr⟩ := circle_geometry T hT hd hc hH ha hb hfT hgT
  obtain ⟨hr,_,hc'⟩ := two_sides F f g hf hg hA hB hne hface hleft hright hclean hcl hcr
  refine ⟨hr,((isCompact_closedBall (0:ℂ) |a|).image hT).isBounded.subset ?_,hc'⟩
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := T.surjective z
  refine ⟨xy x y,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have hx := (hfT x y).symm.trans_lt hz.1
  change x^2+y^2-a^2 < 0 at hx
  have hnorm : ‖xy x y‖^2 = x^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x*x+y*y=x^2+y^2
    ring
  exact ((sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [sq_abs,hnorm]; linarith))


/-- The necessary strict circle inequalities produce the two transverse
intersection points and all data used by the almost-tangent crescent. -/
theorem crossing_coordinates {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d)
    (houter : d^2+a^2 < b^2) (hcross : b < d+a) :
    ∃ c H : ℝ, c < 0 ∧ 0 < H ∧ a^2 = c^2+H^2 ∧ b^2 = (c-d)^2+H^2 := by
  let c := (d^2+a^2-b^2)/(2*d)
  have hce : 2*d*c = d^2+a^2-b^2 := by
    dsimp [c]
    field_simp
  have hc : c < 0 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 2*d by positivity) h]
  have hh : 0 < 2*d*(c+a) := by
    nlinarith [mul_pos (sub_pos.mpr hcross) (show 0 < d+a+b by linarith)]
  have hg : 0 < c+a := pos_of_mul_pos_right hh (by positivity)
  have hs : 0 < a^2-c^2 := by
    nlinarith [mul_pos hg (show 0 < a-c by linarith)]
  refine ⟨c,Real.sqrt (a^2-c^2),hc,Real.sqrt_pos.mpr hs,?_,?_⟩ <;>
    rw [Real.sq_sqrt hs.le] <;> nlinarith

end OMA.CompassFace
end

section
namespace OMA.CompassExclusion

open OMA.CompassCheck OMA.CompassGrid OMA.DigonCoords

private abbrev P := OMA.CompassGrid.point
private noncomputable abbrev u := OMA.DigonCoords.eta

private theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

private theorem vertex_err (i : ℕ) (hi : i ≤ 40000) :
    |((P i).1:ℝ) - (scale:ℝ)*(u^i).re| ≤ (error:ℝ) ∧
      |((P i).2:ℝ) - (scale:ℝ)*(u^i).im| ≤ (error:ℝ) := by
  have h := OMA.CompassGrid.coordinate_error_scaled hi
  norm_num [error, scale, S] at h ⊢
  exact h

private theorem radius_im (i : ℕ) : radius i = 2*(u^i).im := by
  rw [OMA.DigonCoords.eta_pow]
  exact congrArg (2 * ·) (Complex.exp_ofReal_mul_I_im _).symm

theorem radius_error (i : ℕ) (hi : i ≤ 9913) :
    |(scale:ℝ) * radius i - (rad P i:ℝ)| ≤ 2*(error:ℝ) := by
  have h := abs_le.mp (vertex_err i (by omega)).2
  rw [radius_im]
  unfold rad
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem radius_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 9913) : radius a ≤ radius b := by
  have hb' : (b:ℝ) ≤ 9913 := by exact_mod_cast hb
  have htheta : 0 ≤ theta := by unfold theta; positivity
  unfold radius
  gcongr
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have : 0 ≤ (a:ℝ)*theta := by positivity
    linarith [Real.pi_pos]
  · calc
      _ ≤ 9913*theta := mul_le_mul_of_nonneg_right hb' htheta
      _ = _ := by unfold theta; ring
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) htheta

private theorem bounded_coordinate {x a b : ℝ} (hx : |x-a| ≤ b/(scale:ℝ)) :
    |(scale:ℝ)*x-(scale:ℝ)*a| ≤ b := by
  rw [← mul_sub, abs_mul, abs_of_pos scale_pos, mul_comm]
  exact (le_div_iff₀ scale_pos).mp hx

private theorem x_error {j : ℕ} (hj : j < 19826) {x : ℝ}
    (hx : |x-radius 1| ≤ (depth:ℝ)/scale) :
    |(scale:ℝ)*(x-(center j).re)-(vx P j:ℝ)| ≤ (dx : ℝ) := by
  have h0 := abs_le.mp (bounded_coordinate hx)
  have h1 := abs_le.mp (radius_error 1 (by decide))
  have h2 := abs_le.mp (vertex_err (2*j+265) (by omega)).1
  have h3 := abs_le.mp (vertex_err 265 (by decide)).1
  simp only [center, Complex.sub_re, vx, dx, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith

private theorem y_error {j : ℕ} (hj : j < 19826) {y : ℝ}
    (hy : |y| ≤ (height:ℝ)/scale) :
    |(scale:ℝ)*(y-(center j).im)-(vy P j:ℝ)| ≤ (dy : ℝ) := by
  have h0 : |(scale:ℝ)*y| ≤ (height:ℝ) := by
    rw [abs_mul, abs_of_pos scale_pos, mul_comm]
    exact (le_div_iff₀ scale_pos).mp hy
  have h1 := abs_le.mp h0
  have h2 := abs_le.mp (vertex_err (2*j+265) (by omega)).2
  have h3 := abs_le.mp (vertex_err 265 (by decide)).2
  simp only [center, Complex.sub_im, vy, dy, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith

/-- Within the certified rectangle, every indexed circle other than the two boundary circles
misses the query point. The checker may choose a different permanent gap for each center. -/
theorem other_spheres_miss
    (table : ∀ j < 19826, ∃ l, check OMA.CompassGrid.point l j = true)
    (z : ℂ) (hx : |z.re-radius 1| ≤ (depth:ℝ)/scale) (hy : |z.im| ≤ (height:ℝ)/scale)
    {j k : ℕ} (hj : j < 19826) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 9913)
    (h₀ : j = 0 → k ≠ 1) (hc : j = 9648 → k ≠ 9673) :
    z ∉ Metric.sphere (center j) (radius k) := by
  obtain ⟨l,hl⟩ := table j hj
  let X := (scale:ℝ)*(z.re-(center j).re)
  let Y := (scale:ℝ)*(z.im-(center j).im)
  have hX := OMA.CompassBox.coordinate_square (x_error hj hx)
  have hY := OMA.CompassBox.coordinate_square (y_error hj hy)
  have hlo : (lower P j:ℝ) ≤ X^2+Y^2 := by
    unfold lower
    push_cast
    exact add_le_add hX.1 hY.1
  have hhi : X^2+Y^2 ≤ (upper P j:ℝ) := by
    unfold upper
    push_cast
    exact add_le_add hX.2 hY.2
  have hn := OMA.CompassCheck.excludes (q := fun i => (scale:ℝ)*radius i) hl hlo hhi
    (fun a b hab hb => mul_le_mul_of_nonneg_left (radius_mono a b hab hb) scale_pos.le)
    radius_error (fun i hi => by
      cases i with
      | zero => simp [radius]
      | succ i => exact mul_nonneg scale_pos.le (radius_positive (by omega) (by omega)).le)
    hk₁ hk₂ h₀ hc
  intro hmem
  rw [Metric.mem_sphere, dist_eq_norm] at hmem
  apply hn
  have he := congrArg (fun t : ℝ => t^2) hmem
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at he
  dsimp [X,Y]
  linear_combination (scale:ℝ)^2 * he


end OMA.CompassExclusion
end

section
namespace OMA.CompassDimensions

abbrev den : ℝ := 10^32
abbrev tol : ℝ := 2*10^9
abbrev smallNum : ℝ := 31691643704658002764455402890
abbrev centerNum : ℝ := 199823697904857734591810804574504
abbrev largeNum : ℝ := 199855389548548087644387611085440
noncomputable abbrev thickness : ℝ := (15*10^18)/den
noncomputable abbrev halfHeight : ℝ := 10^24/den

def InRange (x num : ℝ) : Prop := (num-tol)/den ≤ x ∧ x ≤ (num+tol)/den

structure Dimensions (r d s : ℝ) : Prop where
  small_pos : 0<r
  center_pos : 0<d
  large_pos : 0<s
  small_lt_center : r<d
  center_lt_large : d<s
  transverse : s<d+r
  left_chord : d^2+r^2 < s^2
  thin : (d+r-s)*(d+r+s) ≤ 2*d*thickness
  short : 2*r*thickness ≤ halfHeight^2

theorem dimensions_of_ranges {r d s : ℝ}
    (hr : InRange r smallNum) (hd : InRange d centerNum) (hs : InRange s largeNum) :
    Dimensions r d s := by
  obtain ⟨rl,ru⟩ := hr
  obtain ⟨dl,du⟩ := hd
  obtain ⟨sl,su⟩ := hs
  have rp : 0<r := lt_of_lt_of_le (by norm_num) rl
  have dp : 0<d := lt_of_lt_of_le (by norm_num) dl
  have sp : 0<s := lt_of_lt_of_le (by norm_num) sl
  have drs : s<d+r := lt_of_le_of_lt su (lt_of_lt_of_le (by norm_num) (add_le_add dl rl))
  refine ⟨rp,dp,sp, lt_of_le_of_lt ru (lt_of_lt_of_le (by norm_num) dl),
    lt_of_le_of_lt du (lt_of_lt_of_le (by norm_num) sl),drs,?_,?_,?_⟩
  · calc
      d^2+r^2 ≤ ((centerNum+tol)/den)^2+((smallNum+tol)/den)^2 := by gcongr
      _ < ((largeNum-tol)/den)^2 := by norm_num
      _ ≤ s^2 := by gcongr
  · have h₁ := sub_le_sub (add_le_add du ru) sl
    have h₂ := add_le_add (add_le_add du ru) su
    have h₃ : 0 ≤ d+r+s := by linarith
    have h₄ : 0 ≤ (centerNum+tol)/den+(smallNum+tol)/den-(largeNum-tol)/den := by norm_num
    calc
      _ ≤ _ := mul_le_mul h₁ h₂ h₃ h₄
      _ ≤ 2*((centerNum-tol)/den)*thickness := by norm_num
      _ ≤ 2*d*thickness := by gcongr
  · calc
      2*r*thickness ≤ 2*((smallNum+tol)/den)*thickness := by gcongr
      _ ≤ halfHeight^2 := by norm_num

theorem radius_range {k : ℕ} {num : ℝ} (hk : k≤40000)
    (hp : (2:ℝ)*((CompassGrid.point k).2:ℝ)=num) : InRange (DigonCoords.radius k) num := by
  have hc := (CompassGrid.coordinate_error_scaled hk).2
  change |((CompassGrid.point k).2:ℝ) - (CompassGrid.S:ℝ)*(DigonCoords.eta^k).im| ≤ _ at hc
  rw [DigonCoords.eta_pow,Complex.exp_ofReal_mul_I_im,abs_le] at hc
  rcases hc with ⟨lo,hi⟩
  change (_-tol)/den ≤ 2*Real.sin ((k:ℝ)*DigonCoords.theta) ∧
    2*Real.sin ((k:ℝ)*DigonCoords.theta) ≤ (_+tol)/den
  rw [le_div_iff₀ (by norm_num : 0<den),div_le_iff₀ (by norm_num : 0<den)]
  norm_num [CompassGrid.S] at lo hi
  constructor <;> linarith only [lo,hi,hp]

theorem actual_of_points
    (h₁ : (CompassGrid.point 1).2 = 15845821852329001382227701445)
    (h₂ : (CompassGrid.point 9648).2 = 99911848952428867295905402287252)
    (h₃ : (CompassGrid.point 9673).2 = 99927694774274043822193805542720) :
    Dimensions (DigonCoords.radius 1) (DigonCoords.radius 9648) (DigonCoords.radius 9673) := by
  apply dimensions_of_ranges
  · exact radius_range (by decide) (by rw [h₁]; norm_num)
  · exact radius_range (by decide) (by rw [h₂]; norm_num)
  · exact radius_range (by decide) (by rw [h₃]; norm_num)


end OMA.CompassDimensions
end

section
open OMA.S_oeis_a359061 OMA.DigonCoords OMA.CompassFace OMA.CompassDimensions
namespace OMA.CompassWitness

noncomputable section

def f (z : ℂ) : ℝ := (frame z).re^2+(frame z).im^2-(radius 1)^2
def g (z : ℂ) : ℝ := (radius 9673)^2-(((frame z).re+radius 9648)^2+(frame z).im^2)

def param : ℂ ≃ ℂ where
  toFun z := frame.symm (-z)
  invFun z := -(frame z)
  left_inv z := by simp
  right_inv z := by simp

private theorem sqdist (z c : ℂ) :
    dist z c ^ 2=(z.re-c.re)^2+(z.im-c.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem f_zero : Zero f = frame ⁻¹' Metric.sphere (0:ℂ) (radius 1) := by
  ext z
  change (frame z).re^2+(frame z).im^2-(radius 1)^2=0 ↔ dist (frame z) 0=radius 1
  have hs := sqdist (frame z) 0
  simp only [Complex.zero_re, Complex.zero_im,sub_zero] at hs
  have hp := radius_positive (k:=1) (by decide) (by decide)
  have hd := dist_nonneg (x:=frame z) (y:=(0:ℂ))
  constructor <;> intro h <;> nlinarith

theorem g_zero : Zero g = frame ⁻¹' Metric.sphere (-((radius 9648:ℝ):ℂ)) (radius 9673) := by
  ext z
  change (radius 9673)^2-(((frame z).re+radius 9648)^2+(frame z).im^2)=0 ↔
    dist (frame z) (-((radius 9648:ℝ):ℂ))=radius 9673
  have hs := sqdist (frame z) (-((radius 9648:ℝ):ℂ))
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,
    sub_zero,sub_neg_eq_add] at hs
  have hp := radius_positive (k:=9673) (by decide) (by decide)
  have hd := dist_nonneg (x:=frame z) (y:= -((radius 9648:ℝ):ℂ))
  constructor <;> intro h <;> nlinarith

theorem distinct (h : Dimensions (radius 1) (radius 9648) (radius 9673)) : Zero f ≠ Zero g := by
  let z := frame.symm (-((radius 1:ℝ):ℂ))
  have hz : frame z = -((radius 1:ℝ):ℂ) := frame.apply_symm_apply _
  have small : z ∈ Zero f := by change f z=0; simp [f,hz]
  intro eq
  rw [eq] at small
  have big : g z=0 := small
  simp [g,hz] at big
  have hp := h.small_pos
  have hd := h.small_lt_center
  have hb := h.center_lt_large
  nlinarith [mul_pos (show 0 < radius 9673-(radius 9648-radius 1) by linarith)
    (show 0 < radius 9673+(radius 9648-radius 1) by linarith)]

theorem counterexample
    (table : ∀ j<19826, ∃ l, CompassCheck.check CompassGrid.point l j=true)
    (h : Dimensions (radius 1) (radius 9648) (radius 9673)) :
    ∃ R, IsBoundedKGon 19826 2 R := by
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hT : Continuous param := frame.symm.continuous.comp continuous_neg
  have hfT (x y : ℝ) : f (param (xy x y)) = smallF (radius 1) x y := by
    change f (frame.symm (-(xy x y)))=_
    simp [f,smallF,xy]
  have hgT (x y : ℝ) : g (param (xy x y)) = largeF (radius 9673) (radius 9648) x y := by
    change g (frame.symm (-(xy x y)))=_
    simp [g,largeF,xy]
    ring
  obtain ⟨c,H,hc,hH,ha,hb⟩ := crossing_coordinates h.small_pos h.large_pos.le h.center_pos
    h.left_chord h.transverse
  have clean : ∀ C ∈ circles 19826, ∀ z ∈ C, f z ≤ 0 → g z ≤ 0 → C=Zero f ∨ C=Zero g := by
    intro C hC z hz hf' hg'
    obtain ⟨j,hj,k,hk,rfl⟩ := (source_circle_iff C).mp hC
    by_cases h₀ : j=0 ∧ k=1
    · obtain ⟨rfl,rfl⟩ := h₀
      exact Or.inl (by rw [center_zero,f_zero])
    by_cases h₁ : j=9648 ∧ k=9673
    · obtain ⟨rfl,rfl⟩ := h₁
      exact Or.inr (by rw [center_second,g_zero])
    have hr := CompassBox.in_rectangle h.center_pos h.small_pos.le (show 0≤halfHeight by norm_num)
      (show 0≤thickness by norm_num) h.thin h.short (sub_nonpos.mp hf') (sub_nonpos.mp hg')
    have hws : (CompassCheck.depth:ℝ)/CompassCheck.scale=thickness := by
      norm_num [CompassCheck.depth,CompassCheck.scale]
    have hhs : (CompassCheck.height:ℝ)/CompassCheck.scale=halfHeight := by
      norm_num [CompassCheck.height,CompassCheck.scale]
    exact False.elim ((CompassExclusion.other_spheres_miss table (frame z) (hws ▸ hr.1)
      (hhs ▸ hr.2) hj hk.1 hk.2 (fun e e' => h₀ ⟨e,e'⟩) (fun e e' => h₁ ⟨e,e'⟩)) hz)
  exact ⟨Face f g, crescent_has_two_edges (circles 19826) f g hf hg
    (f_zero ▸ source_selected_first) (g_zero ▸ source_selected_second) (distinct h)
    param hT h.center_pos hc hH ha hb hfT hgT clean⟩

theorem refutes_conjecture
    (witness : ∃ R, IsBoundedKGon 19826 2 R) :
    ¬ (∀ n : ℕ, 2≤n → ((∃ R, IsBoundedKGon n 2 R) ↔ n=2)) := by
  intro claim
  have eq := (claim 19826 (by decide)).mp witness
  omega


end
end OMA.CompassWitness
end

section
namespace OMA.CompassFast

open OMA.CompassGrid OMA.CompassCheck

def iter : ℕ → ZPoint → ZPoint
  | 0, p => p
  | k+1, p => step (iter k p)

theorem iter_point (n m : ℕ) : iter m (point n) = point (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => change step (iter m (point n)) = step (point (n+m)); rw [ih]

def allFrom (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allFrom f s n && f (s+n)

def Holds (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → f k = true

theorem checked {f : ℕ → Bool} {s n : ℕ} (h : allFrom f s n = true) :
    Holds f s (s+n) := by
  intro k ha hb
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases h₁ : k < s+n
    · exact ih h.1 h₁
    · have he : k = s+n := by omega
      exact he ▸ h.2

theorem join {f : ℕ → Bool} {a b c : ℕ} (h₁ : Holds f a b) (h₂ : Holds f b c) :
    Holds f a c := by
  intro k h hk
  by_cases e : k < b
  · exact h₁ k h e
  · exact h₂ k (by omega) hk
private def seedBlock0 (i : ℕ) : ZPoint :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (100000000000000000000000000000000, 0) else (99998714421584469498778735765171, 507064128483013247296288234387)) else (if i < 3 then (99994857719392115244673224333925, 1014115219552049143659290415004) else (99988429992584799110079312397606, 1521140236128342698228080943071))) else (if i < 6 then (if i < 5 then (99979431406429457983245072684262, 2028126141803545021450960568498) else (99967862192293854496133516492601, 2535059901174909828872936938562)) else (if i < 7 then (99953722647640628196388808969673, 3041928480180454089303130875194) else (99937013136019647316359685490936, 3548718846434084199856207996305)))) else (if i < 12 then (if i < 10 then (if i < 9 then (99917734087058661335828082352487, 4055417969560679071248293429910) else (99895885996452254578780253707432, 4562012821531121507835732305184)) else (if i < 11 then (99871469425949101128240725952332, 5068490376997269268214481955888) else (99844485003337521386865217435067, 5574837613626857193748829157456))) else (if i < 14 then (if i < 13 then (99814933422429340654656002439432, 6081041512438321794170477362870) else (99782815443042050138821001148238, 6587089058135539681382799234730)) else (if i < 15 then (99748131890979270854445009185298, 7092967239442471244820147528872) else (99710883658009520918276819150768, 7598663049437700964148505614991))))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (99671071701843286781558410361457, 8104163485888865757751374978658) else (99628697046108398991430770186370, 8609455551586962768323572605364)) else (if i < 19 then (99583760780323713114044139688589, 9114526254680527989995472182856) else (99536264059871096496077426896490, 9619362609009677144731089871008))) else (if i < 22 then (if i < 21 then (99486208105965721584931082499394, 10123951634440000219285202593765) else (99433594205624666571398765109926, 10628280357196301077767303340740)) else (if i < 23 then (99378423711633824162144516949772, 11132335810196173568843547083778) else (99320698042513119332812806893948, 11636105033383405550811820198307)))) else (if i < 28 then (if i < 26 then (if i < 25 then (99260418682480036956077557781138, 12139575074061202262209567639475) else (99197587181411460242392040857571, 12642732987225220470258921798210)) else (if i < 27 then (99132205154803820974633174852853, 13145565835896404834318875524425) else (99064274283731562561240193792726, 13648060691453617926599604161804))) else (if i < 30 then (if i < 29 then (98993796314803916975827730187980, 14150204633966055357699436838251) else (98920773060119996694605983331440, 14651984752525437460050269288161)) else (if i < 31 then (98845206397222202786264691421433, 15153388145577968988102257083220) else (98767098269047950352271987181874, 15654401921256058300043281603399))))))

private def seedBlock1 (i : ℕ) : ZPoint :=
  (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then (98686450683879712558802776399505, 16155013197709787492032788028399) else (98603265715293384544742924974464, 16655209103438124962332996069202)) else (if i < 35 then (98517545502104968533414161127464, 17154976777619871889343015447726) else (98429292248315581518829084621290, 17654303370444334114382888994678))) else (if i < 38 then (if i < 37 then (98338508223054786940414914409482, 18153176043441710927134860765653) else (98245195760522251803237491100377, 18651581969813192258928043242787)) else (if i < 39 then (98149357259927730743812473034824, 19149508334760755796549949342642) else (98050995185429378584607517598063, 19646942335816655536983868823091)))) else (if i < 44 then (if i < 42 then (if i < 41 then (97950112066070392963316416589970, 20143871183172593311404606394951) else (97846710495713988665922551052371, 20640282100008564814916456414368)) else (if i < 43 then (97740793132976705335463542935394, 21136162322821371686886256875084) else (97632362701160050271260505491613, 21631499101752791195310728356731))) else (if i < 46 then (if i < 45 then (97521421988180478076182729537187, 22126279700917395087460840846872) else (97407973846497708952280888067032, 22620491398730009178066436588616)) else (if i < 47 then (97292021193041387487837797671853, 23114121488232805255541538380541) else (97173567009136083821554343484336, 23607157277422016896204452569344))))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then (97052614340424639112208257904348, 24099586089574270786116691258393) else (96929166296789857284693946289220, 24591395263572525160050640379142)) else (if i < 51 then (96803226052274545065871380590637, 25082572154231606977197535054551) else (96674796844999902366120141323332, 25573104132623339463544411395875))) else (if i < 54 then (if i < 53 then (96543881977082265104909887341599, 26062978586401251661381019247079) else (96410484814548202621059781116874, 26552182920124861637144932622462)) else (if i < 55 then (96274608787247971850665605378882, 27040704555583525009775007344192) else (96136257388767330497923387345196, 27528530932119840472919626829303)))) else (if i < 60 then (if i < 58 then (if i < 57 then (95995434176337711466271213003646, 28015649506952603995736559740349) else (95852142770744760859405481184285, 28502047755499303398625434435655)) else (if i < 59 then (95706386856235241903803032116407, 28987713171698145012051516472528) else (95558170180422307186395305992755, 29472633268329604138650352978295))) else (if i < 62 then (if i < 61 then (95407496554189141642993863493014, 29956795577337491051046612177431) else (95254369851590978774957153570098, 30440187650149524270276782941481)) else (if i < 63 then (95098794009755492613415267003573, 30922797057997402882373987640361) else (94940773028781567992131491841224, 31404611392236369663553676089420))))))

private def seedBlock2 (i : ℕ) : ZPoint :=
  (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then (94780310971636451731775715113257, 31885618264664256797531077828215) else (94617411964051287380014022038920, 32365805307840005981804657715852)) else (if i < 67 then (94452080194415036193380158997443, 32845160175401654733254103832959) else (94284319913666787088386781197607, 33323670542383780717126229469176))) else (if i < 70 then (if i < 69 then (94114135435186458330756533422061, 33801324105534395937417239659340) else (93941531134683893773003947415692, 34278108583631282640804739019312)) else (if i < 71 then (93766511450086356491877819234795, 34754011717797762800637277834972) else (93589080881424422718379092835616, 35229021271817893062052778401190)))) else (if i < 76 then (if i < 74 then (if i < 73 then (93409243990716278994200262902655, 35703125032451077044069479039292) else (93227005401850425529487862856921, 36176310809746086909473699223497)) else (if i < 75 then (93042369800466788777808667539044, 36648566437354486128517380642015) else (92855341933836246285101760596313, 37119879772843445377834605283304))) else (if i < 78 then (if i < 77 then (92665926610738566910221542473560, 37590238698007943531589736910550) else (92474128701338769555420036494389, 38059631119182345717680075378804)) else (if i < 79 then (92279953137061903585779440247449, 38528044967551350427832547653092) else (92083404910466254157186721863638, 38995468199460297686656573289678))))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then (91884489075114975712940132386839, 39461888796724830301143418437404) else (91683210745446156949491755033956, 39927294766939900228735668707616)) else (if i < 83 then (91479575096641320592159600596156, 40391674143788112118928479880903) else (91273587364492361361886248620348, 40855014987347396100406573434683))) else (if i < 86 then (if i < 85 then (91065252845266925554277591604707, 41317305384398001902967093103009) else (90854576895572235692223831756692, 41778533448728806420927985693268)) else (if i < 87 then (90641564932217363753384476669838, 42238687321442926842374065528781) else (90426222432073956513708653638685, 42697755171262631486447913287718)))) else (if i < 92 then (if i < 90 then (if i < 89 then (90208554931935416587960586626053, 43155725194833540508949787588157) else (89988568028374542787926531840860, 43612585617028108654769327151371)) else (if i < 91 then (89766267377599633458592826562870, 44068324691248382254131523303662) else (89541658695309056492103952741313, 44522930699728022678299772323348))) else (if i < 94 then (if i < 93 then (89314747756544289758733635895710, 44976391953833588489239294917353) else (89085540395541435733429977303307, 45428696794365068536804350988981)) else (if i < 95 then (88854042505581214135726442184377, 45879833591855658276271991768536) else (88620260038837436439943189908307, 46329790746870771598503083134694))))))

private def seedBlock3 (i : ℕ) : ZPoint :=
  (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then (88384199006223966151636727977599, 46778556690306280484667503260874) else (88145865477240168785189196091390, 47226119883685974817324259186990)) else (if i < 99 then (87905265579814855516260738907906, 47672468819458234699698270068961) else (87662405500148724521558407781010, 48117592021291907655243214153937))) else (if i < 102 then (if i < 101 then (87417291482555304057001846930869, 48561478044371383100023611369024) else (87169929829300401363888675067074, 49004115475690856501088688154438)) else (if i < 103 then (86920326900440061531079978936205, 49445492934347775654845015147273) else (86668489113657040479537702840441, 49885599071835461540463885843535)))) else (if i < 108 then (if i < 106 then (if i < 105 then (86414422944095796273749962824324, 50324422572334896224582374745584) else (86158134924196003002676453661908, 50761952153005670314973431064037)) else (if i < 107 then (85899631643524591510833171484800, 51198176564276082482469678137389) else (85638919748606321298012668166340, 51633084590132383592227243750336))) else (if i < 110 then (if i < 109 then (85376005942752887943902011541543, 52066665048407158007409381917732) else (85110896985890570451514577174124, 52498906791066834650554296969983)) else (if i < 111 then (84843599694386422940892774539272, 52929798704498320430266875525091) else (84574120940873015161965847935886, 53359329709794748663439395858616))))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then (84302467654071726332759027867472, 53787488763040335145961137094780) else (84028646818614596846346582682762, 54214264855594334547820567476634)) else (if i < 115 then (83752665474864742427020776571265, 54639647014374089831635861810792) else (83474530718735335353110425194136, 55063624302137167416969288260891))) else (if i < 118 then (if i < 117 then (83194249701507157400725703954133, 55486185817762570836287914395247) else (82911829629644729199429158879773, 55907320696531025652126507378614)) else (if i < 119 then (82627277764611020727435552104347, 56327018110404328428887834240476) else (82340601422680747710424301848072, 56745267268303752576780191277759)))) else (if i < 124 then (if i < 122 then (if i < 121 then (82051807974752258724406912674229, 57162057416387503909641288119175) else (81760904846158017839327000750129, 57577377838327218782830958303974)) else (if i < 123 then (81467899516473687676181369236998, 57991217855583497701991936190193) else (81172799519325817786436152293226, 58403566827680467318277496670811))) else (if i < 126 then (if i < 125 then (80875612442198143298371397256770, 58814414152479363750626461904962) else (80576345926236498810719671375710, 59223749266451130200829295746730)) else (if i < 127 then (80275007666052352549568443248802, 59631561644948021852473084790267) else (79971605409524965839971184482068, 60037840802474211070377493311016))))))

private def seedBlock4 (i : ℕ) : ZPoint :=
  (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then (79666146957602182979057451839760, 60442576292955385942837621599238) else (79358640164099856632646735585094, 60845757710007335234872432367710)) else (if i < 131 then (79049092935499913912453690347320, 61247374687203512846738372584671) else (78737513230747068325922598682286, 61647416898341574898206338167655))) else (if i < 134 then (if i < 133 then (78423909061044182825545655888403, 62045874057708882585515531840217) else (78108288489646289219202012405852, 62442735920346963984509370920292)) else (if i < 135 then (77790659631653269237601575526502, 62837992282314928000225728164205) else (77471030653801202589328466915951, 63231632980951823690155746809300)))) else (if i < 140 then (if i < 138 then (if i < 137 then (77149409774252387368252871839519, 63623647895137938215501567920690) else (76825805262384038212215918756444, 64014026945555026702052846856648)) else (if i < 139 then (76500225438575667645889316413716, 64402760094945467319764214465578) else (76172678673995156074568875614154, 64789837348370334917750151417050))) else (if i < 142 then (if i < 141 then (75843173390383515929377883925793, 65175248753466386579219380328738) else (75511718059838355497931716828600, 65558984400701952488847125153687)) else (if i < 143 then (75178321204596048007948194883131, 65941034423631725533229721324719) else (74842991396812611564578173836264, 66321388999150443083381359734314))))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then (74505737258343305575376827213659, 66700038347745454436716484727556) else (74166567460520949329837196652485, 67076972733748167424612808541739)) else (if i < 147 then (73825490723932968433262995490597, 67452182465584367720468315364984) else (73482515818197174827466511185678, 67825657896023404412150266441612))) else (if i < 150 then (if i < 149 then (73137651561736286163338920993793, 68197389422426235431884338183204) else (72790906821551190322753575784915, 68567367486992326465946878556129)) else (if i < 151 then (72442290512992960919526985517920, 68935582577005396996002099377969) else (72091811599533629641276527176922, 69302025225078007153568075619628)))) else (if i < 156 then (if i < 154 then (if i < 153 then (71739479092535721325977466175634, 69666686009394979098899935233349) else (71385302051020557698833913533393, 70029555553955646665544828088612)) else (if i < 155 then (71029289581435335726738015578345, 70390624528814927041950389819834) else (70671450837418986579098176520000, 70749883650323208291795691156236))) else (if i < 158 then (if i < 157 then (70311795019566821215169636873521, 71107323681365046545160306881805) else (69950331375193968649218466289129, 71462935431596666723252368131091)) else (if i < 159 then (69587069198097612975892175698990, 71816709757682260690179490356168) else (69222017828318035269055912698940, 72168637563529076756166506035605))))))

private def seedBlock5 (i : ℕ) : ZPoint :=
  (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then (68855186651898466498081781611887, 72518709800521294487700181035380) else (68486585100643757636149435653803, 72866917467752678811312757454856)) else (if i < 163 then (68116222651877873165527937023765, 73213251612258007429102440783580) else (67744108828200214215061189630061, 73557703329243265595629028265900))) else (if i < 166 then (if i < 165 then (67370253197240777595171240710827, 73900263762314602337515947575841) else (66994665371414157025624648097467, 74240924103706042228935225365427)) else (if i < 167 then (66617355007672392881076149732115, 74579675594505946868148515174308) else (66238331807256676809010285877733, 74916509524882220232424460894536)))) else (if i < 172 then (if i < 170 then (if i < 169 then (65857605515447917604144651023825, 75251417234306252120949528917452) else (65475185921316174752637334765858, 75584390111775593927795178847643)) else (if i < 171 then (65091082857468966088555096116198, 75915419596035361019598025020739) else (64705306199798456034007155222654, 76244497175798356025350630969961))) else (if i < 174 then (if i < 173 then (64317865867227530923131436020142, 76571614389963907378587934629341) else (63928771821454767938734912892728, 76896762827835417485287177852937)) else (if i < 175 then (63538034066698304218836668245309, 77219934129336614923976760442981) else (63145662649438612718640624560651, 77541119985226505117870803268459))))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then (62751667658160191441573946967694, 77860312137313013952310530474738) else (62356059223092172680966097843424, 78177502378665318844400006814335)) else (if i < 179 then (61958847515947858941711745158237, 78492682553824861805471428694648) else (61560042749663192238857467189009, 78805844559015039070903198935308))) else (if i < 182 then (if i < 181 then (61159655178134163497476748309587, 79116980342349561905841544141217) else (60757695095953168805449418696777, 79426081904039483229542585126111)) else (if i < 183 then (60354172838144319297839754278526, 79733141296598884735355666500556) else (59949098779897711478471225880018, 80038150625049219217809509360332)))) else (if i < 188 then (if i < 186 then (if i < 185 then (59542483336302664811024676554931, 80341102047122302852839485450577) else (59134336962079933438539826284023, 80641987773461952211906133215636)) else (if i < 187 then (58724670151312898916576770858831, 80940800067824260825601053278960) else (58313493437177750871493878657020, 81237531247276510147315637185845))) else (if i < 190 then (if i < 189 then (57900817391672662521320521521082, 81532173682394709802659799311196) else (57486652625345968022546735006488, 81824719797459762045561094907665)) else (if i < 191 then (57071009787023348631816524388279, 82115162070652245377348411188049) else (56653899563534034696996456128298, 82403493034245812320627903583746))))))

private def seedBlock6 (i : ℕ) : ZPoint :=
  (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then (56235332679436030517395744752055, 82689705274799196375391103048243) else (55815319896740369138037611643846, 82973791433346823220555226319737)) else (if i < 195 then (55393872014634404167823609175273, 83255744205588021260022759971720) else (54970999869204145736192229539921, 83535556342074826648360438152766))) else (if i < 198 then (if i < 197 then (54546714333155647727449816066479, 83813220648398377967335867194536) else (54121026315535453456344933719076, 84088729985373895760812338582588)) else (if i < 199 then (53693946761450106972666307780898, 84362077269224242171887882777102) else (53265486651784737206668582904988, 84633255471762055962672414511940)))) else (if i < 204 then (if i < 202 then (if i < 201 then (52835657002920722190968871106605, 84902257620570458233725966817698) else (52404468866452440618209733933200, 85169076799182324196930564314637)) else (if i < 203 then (51971933328903118017250272834206, 85433706147258116392437301416164) else (51538061511439774853925779314416, 85696138860762274777317720012538))) else (if i < 206 then (if i < 205 then (51102864569587283885507324258332, 85956368192138159150653672960324) else (50666353692941544120895150154334, 86214387450481539417021560255829)) else (if i < 207 then (50228540104881778761293181967998, 86470190001712629227664177091822) else (49789435062281964518635808115032, 86723769268746658576095457084594))))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then (49349049855221399731371723242981, 86975118731662980962449166861944) else (48907395806694418719352495113982, 87224231927872710778561144047104)) else (if i < 211 then (48464484272319259841525049460685, 87471102452284886603565000684565) else (48020326640046094741886894855572, 87715723957471156137682366682791))) else (if i < 214 then (if i < 213 then (47574934329864226290730074916256, 87958090153828978539899748397715) else (47128318793508462749573983040131, 88198194809743339973343948727216)) else (if i < 215 then (46680491514164675709367755758190, 88436031751746978200395756908881) else (46231464006174549372529430134066, 88671594864679112107916285715613)))) else (if i < 220 then (if i < 218 then (if i < 217 then (45781247814739528770180868815135, 88904878091842672081400925281416) else (45329854515623974526534088777788, 89135875435160027185421407995182)) else (if i < 219 then (44877295714857531802785546926921, 89364580955327205146365946707651) else (44423583048436721073079612970710, 89590988771966601172239825167387))) else (if i < 222 then (if i < 221 then (43968728182025758405110377901964, 89815093063778171683143188750222) else (43512742810656612937741590541814, 90036888068689109064998106166537)) else (if i < 223 then (43055638658428309267637375577405, 90256368084001993598152247319261) else (42597427478205482476310960075282, 90473527466541418751640744670513))))))

private def seedBlock7 (i : ℕ) : ZPoint :=
  (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then (42138121051316193548214422397143, 90688360632799086073139968639768) else (41677731187249012949508983716504, 90900862059077365943996042466572)) else (if i < 227 then (41216269723349380155972098989430, 91111026281631320508155936899418) else (40753748524515246937114087462066, 91318847896809185123368905826020))) else (if i < 230 then (if i < 229 then (40290179482892012221992793943138, 91524321561191304722659833905648) else (39825574517566756390429317633163, 91727441991727521513802747353935)) else (if i < 231 then (39359945574261782851340716959272, 91928203965873010484341267829420) else (38893304625027474787716333476010, 92126602321722559219612143082238)))) else (if i < 236 then (if i < 234 then (if i < 233 then (38425663667934474965372517516506, 92322631958143288581227140516623) else (37957034726765196520025630181893, 92516287834905810833556512649553)) else (if i < 235 then (37487429850704672654424792927827, 92707564972813821845932905894262) else (37016861114030753194283515165206, 92896458453832124038556953180419))) else (if i < 238 then (if i < 237 then (36545340615803655968542614901269, 93082963421213076780433831433838) else (36072880479554880996085325725606, 93267075079621470988102739466065)) else (if i < 239 then (35599492852975495477408728877260, 93448788695257824714437520780845) else (35125189907603797605933240475310, 93628099595980096557395477453439))))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then (34649983838512367229603405304580, 93805003171423813759271751720362) else (34173886863994511409198289167935, 93979494873120611907777445276867)) else (if i < 243 then (33696911225250112935327916402653, 94151570214615183191099854492753) else (33219069186070889881443067686423, 94321224771580630200021772758638))) else (if i < 246 then (if i < 245 then (32740373032525074285328941033514, 94488454181932222311172696883664) else (32260835072641518066488296548448, 94653254145939551726556918813304)) else (if i < 247 then (31780467636093234301546369057924, 94815620426337086285650830893262) else (31299283073880381994327663536143, 94975548848433116207583264509564)))) else (if i < 252 then (if i < 250 then (if i < 249 then (30817293758012702491563372997723, 95133035300217091962207258316661) else (30334512081191415709287209359098, 95288075732465350510238251676288)) else (if i < 251 then (29850950456490584348866552154837, 95440666158845227194071257770009) else (29366621317037954295294640828751, 95590802656017550602397023692884))) else (if i < 254 then (if i < 253 then (28881537115695279403837711897222, 95738481363737517773313464463158) else (28395710324738138894388166315664, 95883698484953947142272695301661)) else (if i < 255 then (27909153435535255585920704005808, 96026450285906906682914711011384) else (27421878958227323216282546291911, 96166733096223714730615100374231))))))

private def seedBlock8 (i : ℕ) : ZPoint :=
  (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then (26933899421405351105171052961307, 96304543309013311020415063043071) else (26445227371788534430561904272579, 96439877380958995512906340648276)) else (if i < 259 then (25955875373901658401048240406095, 96572731832409532623610405332574) else (25465856009752044618535417976854, 96703103247468618513419288645744))) else (if i < 262 then (if i < 261 then (24975181878506047937507047174513, 96830988274082709139753701064580) else (24483865596165112138635411208718, 96956383624127206810241505198373)) else (if i < 263 then (23991919795241392745852944860000, 97079286073491003022925080319805) else (23499357124432955327130869406171, 97199692462159375419268567056623)))) else (if i < 268 then (if i < 266 then (if i < 265 then (23006190248298557630126060856564, 97317599694295236718554322256837) else (22512431846932023914557486640328, 97433004738318733544631057128812)) else (if i < 267 then (22018094615636219853658807540086, 97545904626985193098402987277003) else (21523191264596636387323737145667, 97656296457461415671928800343844))) else (if i < 270 then (if i < 269 then (21027734518554590919615216367218, 97764177391400311042530253414013) else (20531737116480054263148137075991, 97869544655013876827891654600233)) else (if i < 271 then (20035211811244111742477983767521, 97972395539144516925762266474352) else (19538171369291066878034107851900, 98072727399334698204552697129233))))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then (19040628570310196081326163918201, 98170537655894943653842520311302) else (18542596206907162801125284809686, 98265823793970160246588590693517)) else (if i < 275 then (18044087084275099569077621872743, 98358583363604299807640694222906) else (17545114019865366401746703173042, 98448813979803351226032195679173))) else (if i < 278 then (if i < 277 then (17045689843057994024402446261253, 98536513322596662391417114096929) else (16545827394831820389978389261532, 98621679137096590277970468410799)) else (if i < 279 then (16045539527434328974504566289556, 98704309233556477642054686386064) else (15544839104051197337991247725184, 98784401487426954842980254361346)))) else (if i < 284 then (if i < 282 then (if i < 281 then (15043738998475564447188295516791, 98861953839410565339252497304223) else (14542252094777025263875956941127, 98936964295514713455797310929634)) else (if i < 283 then (14040391286970361109355351161506, 99009430927102933060795711962490) else (13538169478684014322600511218048, 99079351870944475833929119918265))) else (if i < 286 then (if i < 285 then (13035599582828315736108455072141, 99146725329262217851043224008205) else (12532694521263473499839203969497, 99211549569778883253477011056114)) else (if i < 287 then (12029467224467331789773781273982, 99273822925761583813573922906337) else (11525930631202907943534852288563, 99333543796064673251193062157970))))))

private def seedBlock9 (i : ℕ) : ZPoint :=
  (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then (11022097688185716571211653294339, 99390710645170915199368759842885) else (10517981349750889195008059625446, 99445322003230963760625543782781)) else (if i < 291 then (10013594577520097976589917228985, 99497376466101155638841486992040) else (9508950340068292096044974662443, 99546872695379612874964956118343))) else (if i < 294 then (if i < 293 then (9004061612590255351185773341580, 99593809418440655258326804339967) else (8498941376566993550522559216304, 99638185428467521528750944533481)) else (if i < 295 then (7993602619431960277609550732208, 99679999584483398528149879440603) else (7488058334237129608623623410365, 99719250811380757503797037965445)))) else (if i < 300 then (if i < 298 then (if i < 297 then (6982321519318924368969543797385, 99755938099948996808993552034679) else (6476405177964008518420203724846, 99790060506900390290392287537105)) else (if i < 299 then (5970322318074952257793774271025, 99821617154894340694805396110564) else (5464085951835778453442227715782, 99850607232559937471902261878872))) else (if i < 302 then (if i < 301 then (4957709095377398978877180979742, 99877029994516818392801358133201) else (4451204768442949575689417082513, 99900884761394334448171082463555)) else (if i < 303 then (3944585994053031838527669267412, 99922170919849017533079983654768) else (3437865798170870931290238534993, 99940887922580350469474808092259))))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then (2931057209367397643849698005191, 99957035288344838960814355473376) else (2424173258486263400576261079917, 99970612601968385117047120992162)) else (if i < 307 then (1917226978308796833649304786604, 99981619514356962231789991291825) else (1410231403218910535649000624346, 99990055742505590537242731554342))) else (if i < 310 then (if i < 309 then (903199568867966607200974077072, 99995921069505613706057528104095) else (396144511839609616506357766950, 99999215344550275913073311644490)) else (if i < 311 then (-110920730685424411572505243937, 99999938482938599313519857373003) else (-617983121264514358584133778266, 99998090466077561837995616257041)))) else (if i < 316 then (if i < 314 then (if i < 313 then (-1125029622528367109036454215777, 99993671341482575248224753131655) else (-1632047197516228761567388994149, 99986681222776263441301828365662)) else (if i < 315 then (-2139022810011085335931533443561, 99977120289685541033835836963861) else (-2645943424874844357267045502187, 99964988788036992301107788449596))) else (if i < 318 then (if i < 317 then (-3152796008383488699598547976028, 99950287029750550590056549045016) else (-3659567528562194071245101554713, 99933015392831478368605150926707)) else (if i < 319 then (-4166244955520401525737130436279, 99913174321360648117533078151020) else (-4672815261786836383002547112794, 99890764325483124314788041793031))))))

private def seedBlock10 (i : ℕ) : ZPoint :=
  (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then (-5179265422644464946960198892928, 99865785981395046805812334638527) else (-5685582416465380407258110659792, 99838239931328815897132885287935)) else (if i < 323 then (-6191753225045609314714785061059, 99808126883536579554129489846805) else (-6697764833939830022063995987733, 99775447612272023127551263784554))) else (if i < 326 then (if i < 325 then (-7203604232795994483867021310976, 99740202957770462076996004588632) else (-7709258415689844811941048214327, 99702393826227238203199765352616)) else (if i < 327 then (-8214714381459315985358485193912, 99662021189774419944603388551502) else (-8719959134038816116999059326200, 99619086086455807337267916450633)))) else (if i < 332 then (if i < 330 then (if i < 329 then (-9224979682793375681784790460156, 99573589620200242280800558709685) else (-9729763042852657115097134632625, 99525532960793224796526138018169)) else (if i < 331 then (-10234296235444816193465690605123, 99474917343846836007694530698071) else (-10738566288230206613428773669793, 99421744070767968615051451249576))) else (if i < 334 then (if i < 333 then (-11242560235634919188497781787545, 99366014508724865684616878397258) else (-11746265119184147088409507043045, 99307730090611968608011366427530)) else (if i < 335 then (-12249667987835368549323270997918, 99246892315013075139144311144681) else (-12752755898311338488312870794295, 99183502746162808454528826832180))))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then (-13255515915432880460416693138770, 99117563013906398227914122005204) else (-13757935112451470401642859251108, 99049074813657774753327020923463)) else (if i < 339 then (-14260000571381603606679773502589, 98978039906355977193988448898207) else (-14761699383332936395635824148206, 98904460118419877077917167156335))) else (if i < 342 then (if i < 341 then (-15263018648842193929925082975021, 98828337341701218204350692911827) else (-15763945478204835643428522896159, 98749673533435974168401058575613)) else (if i < 343 then (-16264466991806469761292363920842, 98668470716194024754619737714525) else (-16764570320454008385176508288871, 98584730977827152493370582250969)))) else (if i < 348 then (if i < 346 then (if i < 345 then (-17264242605706554630436468998493, 98498456471415360717100864107506) else (-17763471000206013307611560972333, 98409649415211514496757384529815)) else (if i < 347 then (-18262242668007416647700233560447, 98318312092584305881715996036557) else (-18760544784908956578030094211928, 98224446851959544909677666627587))) else (if i < 350 then (if i < 349 then (-19258364538781715063075217576913, 98128056106759777896031295754748) else (-19755689129899084032336558034000, 98029142335342234555191759814653)) else (if i < 351 then (-20252505771265866425382487069628, 97927708080935105549390015750373) else (-20748801688947049892345454856477, 97823755951572152103319419964727))))))

private def seedBlock11 (i : ℕ) : ZPoint :=
  (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then (-21244564122396244696587316978964, 97717288620025649365927622423498) else (-21739780324783777374879756132792, 97608308823737665243485369916128)) else (if i < 355 then (-22234437563324431719297242791530, 97496819364749676470861196410219) else (-22728523119604828654087890713027, 97382823109630523730683191889715))) else (if i < 358 then (if i < 357 then (-23222024289910436590072139601503, 97266322989402707672774724778729) else (-23714928385552203848620199526836, 97147321999467027728909048993299)) else (if i < 359 then (-24207222733192804756976375544806, 97025823199525565660537058026537) else (-24698894675172491026631506517184, 96901829713503015819701959705849)))) else (if i < 364 then (if i < 362 then (if i < 361 then (-25189931569834540036593544002224, 96775344729466364145863242092449) else (-25680320791850291653770504333326, 96646371499542917963808890460463)) else (if i < 363 then (-26170049732543765233259383146140, 96514913339836688690238305770211) else (-26659105800215848452128854640322, 96380973630343129598947676277237))) else (if i < 366 then (if i < 365 then (-27147476420468049641292410235118, 96244555814862230836843577028692) else (-27635149036525805291291739943260, 96105663400909973925248229545894)) else (if i < 367 then (-28122111109561334419247336180813, 95964299959628148023140059979879) else (-28608350119016031495884209783789, 95820469125692530271094863936437))))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then (-29093853562922389643404952152311, 95674174597219432576754936984062) else (-29578608958225445827059850639034, 95525420135670617244654880101380)) else (if i < 371 then (-30062603841103739775554056009728, 95374209565756583895172359069195) else (-30545825767289778377934595027447, 95220546775338230159248807734223))) else (if i < 374 then (if i < 373 then (-31028262312389997317314996481430, 95064435715326888677337840451154) else (-31509901072204211714722128375641, 94905880399582742972786903774461)) else (if i < 375 then (-31990729663044547569488195140626, 94744884904811624811539378221283) else (-32470735722053845795960378828587, 94581453370460195701658865960147)))) else (if i < 380 then (if i < 378 then (if i < 377 then (-32949906907523530669860984057808, 94415589998609515227723699622464) else (-33428230899210934511401814330007, 94247299053866998956616712864432)) else (if i < 379 then (-33905695398656070446237513182724, 94076584863256768692641958386994) else (-34382288129497845099533387984313, 93903451816108397901235279221328))) else (if i < 382 then (if i < 381 then (-34857996837789703092823432164708, 93727904363944055161798371413500) else (-35332809292314695227943503048752, 93549947020364048551375159864839)) else (if i < 383 then (-35806713284899962257142521594363, 93369584360930773902003884965892) else (-36279696630730626153500756243264, 93186821023051069915617208681096))))))

private def seedBlock12 (i : ℕ) : ZPoint :=
  (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then (-36751747168663080811018349420359, 93001661705856983161324839723970) else (-37222852761537674119178850276821, 92814111170084946020797595206371)) else (if i < 387 then (-37693001296490773372441234033323, 92624174237953370688277409447792) else (-38162180685266205990969314390887, 92431855793038662372463520315852))) else (if i < 390 then (if i < 389 then (-38630378864526067544969183269446, 92237160780149654888169862415158) else (-39097583796160889091272928636280, 92040094205200471866211529606764)) else (if i < 391 then (-39563783467599155847279968132100, 91840661135081816850457993790769) else (-40028965892116169244045470042770, 91638866697530695591386541820227)))) else (if i < 396 then (if i < 394 then (if i < 393 then (-40493119109142244417188085078419, 91434716080998573885780079196758) else (-40956231184570235211376148327250, 91228214534517974352438011376158)) else (if i < 395 then (-41418290211062378791442191316361, 91019367367567515573906316849352) else (-41879284308356451970669584766260, 90808179949935397074282138664461))) else (if i < 398 then (if i < 397 then (-42339201623571231384491963571489, 90594657711581333643108212991642) else (-42798030331511249655745311763823, 90378806142496942555242197269709)) else (if i < 399 then (-43255758634970839715713746499461, 90160630792564587276364431298446) else (-43712374765037459463512671048518, 89940137271414681283473839586402))))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then (-44167866981394288964856596764368, 89717331248281455669314541936870) else (-44622223572622092409963087314699, 89492218451857194239174263660148)) else (if i < 403 then (-45075432856500337069248474152590, 89264804670144939847898811369234) else (-45527483180307561504574744237627, 89035095750309675764273691931229))) else (if i < 406 then (if i < 405 then (-45978362921120985313109818196975, 88803097598527985889133390168215) else (-46428060486115352700364823138498, 88568816179836197692669877193172)) else (if i < 407 then (-46876564312861002198671417781298, 88332257517977011775423590221754) else (-47323862869621154867259241949633, 88093427695244621996351403268641)))) else (if i < 412 then (if i < 410 then (if i < 409 then (-47769944655648413330187626200589, 87852332852328330150175995847349) else (-48214798201480464028676293774163, 87608979188154659214928525781997)) else (if i < 411 then (-48658412069234975084866394463704, 87363372959727969229200627277959) else (-49100774852903682194725301661926, 87115520481969579897121493913360))) else (if i < 414 then (if i < 413 then (-49541875178645654988685647974024, 86865428127555404057470178316062) else (-49981701705079736319680534623350, 86613102326752096191621258802075)) else (if i < 415 then (-50420243123576146959502183626246, 86358549567251720183202703725747) else (-50857488158547248205869962615776, 86101776394004940580417125044745))))))

private def seedBlock13 (i : ℕ) : ZPoint :=
  (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then (-51293425567737454924245148513809, 85842789409052741649940674733538) else (-51728044142512291570273451294470, 85581595271356678549166625097996)) else (if i < 419 then (-52161332708146583760771631214690, 85318200696627664981302213496280) else (-52593280124111777983400945547492, 85052612457153301735456653063209))) else (if i < 422 then (if i < 421 then (-53023875284362382057587082564532, 84784837381623750551374346257953) else (-53453107117621518981853104902398, 84514882354956157785869322809612)) else (if i < 423 then (-53880964587665586825528150254159, 84242754318117632395303796258016) else (-54307436693608017345779638427087, 83968460267946782785624535074405)))) else (if i < 428 then (if i < 426 then (if i < 425 then (-54732512470182126034089919218718, 83692007256973817118524519578429) else (-55156180988023046319659069467708, 83413402393239211699233151833858)) else (if i < 427 then (-55578431353948740680763309391018, 83132652840110952108255152728111) else (-55999252711240081438832652475093, 82849765816100351776075271900674))) else (if i < 430 then (if i < 429 then (-56418634239919994033931319503665, 82564748594676452736422108545810) else (-56836565157031655604429520760004, 82277608504079013330138753944580)) else (if i < 431 then (-57253034716915741717944821257980, 81988352927130087668039682580198) else (-57668032211486714125104827509673, 81696989301044201697341403713577))))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then (-58081546970508142432339741575201, 81403525117237130752337908376081) else (-58493568361867052614752784997620, 81107967921133283505949980109883)) else (if i < 435 then (-58904085791847295315137963040677, 80810325311971697274609056915606) else (-59313088705401926900417475078958, 80510604942610649664640615464893))) else (if i < 438 then (if i < 437 then (-59720566586424596272154632033773, 80208814519330891583888078689154) else (-60126508958019930453361763753338, 79904961801637506677765109649399)) else (if i < 439 then (-60530905382772911999565630921431, 79599054602060402284240936731378) else (-60933745463017241308014635550768, 79291100785953437037449149645462)))) else (if i < 444 then (if i < 442 then (if i < 441 then (-61335018841102676925011984887021, 78981108271292190284664307759569) else (-61734715199661346977636234547228, 78669085028470378516311810665632)) else (if i < 443 then (-62132824261873024882564642313564, 78355039080094924043463897698619) else (-62529335791729362511344824025274, 78038978500779681191927473953405))) else (if i < 446 then (if i < 445 then (-62924239594297074018265632757929, 77720911416937825316546814199869) else (-63317525515980063563958292740008, 77400846006572909973725185485303)) else (if i < 447 then (-63709183444780490195012916531588, 77078790499068597624413170146444) else (-64099203310558763167222919703874, 76754753174977069273917082970847))))))

private def seedBlock14 (i : ℕ) : ZPoint :=
  (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then (-64487575085292461027569818981626, 76428742365806118488847482440004) else (-64874288783334167797732750475987, 76100766453804935265354503020183)) else (if i < 451 then (-65259334461668219629750062755655, 75770833871748585256482713602870) else (-65642702220166355332473809192778, 75438953102721189900022570315805))) else (if i < 454 then (if i < 453 then (-66024382201842264195641165005391, 75105132679897813021637417549743) else (-66404364593105024566739002067061, 74769381186325059521303540360223)) else (if i < 455 then (-66782639624011426664358339886433, 74431707254700391784215129278535) else (-67159197568517173140423420868381, 74092119567150169490275333579442)))) else (if i < 460 then (if i < 458 then (if i < 457 then (-67534028744726950932534994440296, 73750626855006418529118003512488) else (-67907123515143367976688295958316, 73407237898582334760281411966920)) else (if i < 459 then (-68278472286914748379812426326543, 73061961526946528390684361338725) else (-68648065512081779680928626543548, 72714806617696014773935785627097))) else (if i < 462 then (if i < 461 then (-69015893687823005859239543280333, 72365782096727957468240418448503) else (-69381947356699159777139238225465, 72014896938010169421744485997735)) else (if i < 463 then (-69746217106896328775973642247277, 71662160163350378186095875144166) else (-70108693572467947172382628188048, 71307580842164261090771999844976))))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then (-70469367433575609433217101935921, 70951168091242256342354826803164) else (-70828229416728697837346714798876, 70592931074515156044405410636573)) else (if i < 467 then (-71185270295022818463155201499998, 70232879002818487164909020537624) else (-71540480888377039371160163599916, 69871021133655686509425709238235))) else (if i < 470 then (if i < 469 then (-71893852063769924881991560032877, 69507366770960075789089179781119) else (-72245374735474359880917442866966, 69141925264855642903448248872922)) else (if i < 471 then (-72595039865291158111215791483530, 68774706011416635588839294217390) else (-72942838462781448449956852220876, 68405718452425973613514018004928)))) else (if i < 476 then (if i < 474 then (if i < 473 then (-73288761585497833191180379256347, 68034972075132485731123874541392) else (-73632800339214312393025788251801, 67662476412006977634379815793034)) else (if i < 475 then (-73974945878154968377099665253167, 67288241040497137180762827471999) else (-74315189405221404500243503778689, 66912275582781283192056287379365))) else (if i < 478 then (if i < 477 then (-74653522172218932350894153308453, 66534589705520964159204708399312) else (-74989935480081501554409428968156, 66155193119612413213574166302221)) else (if i < 479 then (-75324420679095366404060827685513, 65774095579936865755096897056711) else (-75656969169121483566873489246027, 65391306885109746157025423565967))))))

private def seedBlock15 (i : ℕ) : ZPoint :=
  (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then (-75987572399816635146119596421092, 65006836877228729996099385751817) else (-76316221870853271415044487817963, 64620695441620688285840253074852)) else (if i < 483 then (-76642909132138067569324017661532, 64232892506587520219434551527395) else (-76967625784029188878816291955271, 63843438043150880957244398777582))) else (if i < 486 then (if i < 485 then (-77290363477552258652379990241668, 63452342064795811022394276688019) else (-77611113914615023462884192632346, 63059614627213273896124349412080)) else (if i < 487 then (-77929868848220710113030115355269, 62665265828041608432672531554917) else (-78246620082680068856242553549003, 62269305806606902741349202702154)))) else (if i < 492 then (if i < 490 then (if i < 489 then (-78561359473822097420667272551910, 61871744743662296211199234570762) else (-78874078929203440418229209990714, 61472592861126216381205132122070)) else (if i < 491 then (-79184770408316458754764278467155, 61071860421819557386371881608012) else (-79493425922795963691433916890481, 60669557729201806737247842540624))) else (if i < 494 then (if i < 493 then (-79800037536624610241965448265742, 60265695127106127217476017274107) else (-80104597366336944624731880244180, 59860282999473400710835586027135)) else (if i < 495 then (-80407097581222100523291145679908, 59453331770085240795924015995434) else (-80707530403525138943746034033132, 59044851902295980973144654458029))))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then (-81005888108647026492161317461423, 58634853898763645415002815733484) else (-81302163025343246930282931150544, 58223348301179909156874293300348)) else (if i < 499 then (-81596347535921040902944625734620, 57810345689999054671393298721369) else (-81888434076435268765819367023331, 57395856684165931795411380137725))) else (if i < 502 then (if i < 501 then (-82178415136882891477575007796873, 56979891940842928004104241552352) else (-82466283261396064556025487899638, 56562462155135956052248911032034)) else (if i < 503 then (-82752031048433840133529118685186, 56143578059819466027958737081746) else (-83035651150972472182673459155123, 55723250425060488889247578178193)))) else (if i < 508 then (if i < 506 then (if i < 505 then (-83317136276694320019200973729144, 55301490058141718578696645846807) else (-83596479188175345225170152059689, 54878307803183639836217126455279)) else (if i < 507 then (-83873672703071197171512143004837, 54453714540865708854438305496154) else (-84148709694301882355432277929054, 54027721188146593945603819666207))) else (if i < 510 then (if i < 509 then (-84421583090235012804518199857345, 53600338697983483413027240370319) else (-84692285874867628835950738446457, 53171578059050467844141825970186)) else (if i < 511 then (-84960811088006591495869236899093, 52741450295456004065977352506456) else (-85227151825447540040718803361930, 52309966466459468027508831861384))))))

private def seedBlock16 (i : ℕ) : ZPoint :=
  (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then (-85491301239152409859301980452926, 51877137666186803896747045298378) else (-85753252537425506271270653728810, 51442975023345276683678556718883)) else (if i < 515 then (-86012998985088129674924701459518, 51007489700937335723212626336750) else (-86270533903651747554430969334160, 50570692895973596375153629140586))) else (if i < 518 then (if i < 517 then (-86525850671489708893938677002470, 50132595839184947320889605698361) else (-86778942724007496583544368007026, 49693209794733790858969852622818)) else (if i < 519 then (-87029803553811513439650037092734, 49252546059924423624036418306040) else (-87278426710876397499961142579605, 48810615964912565175675433185727)))) else (if i < 524 then (if i < 522 then (if i < 521 then (-87524805802710862291185867047522, 48367430872414041925663804571581) else (-87768934494522057805422254733611, 47923002177412633893804380606956)) else (if i < 523 then (-88010806509378447959254753665778, 47477341306867091804067677876345) else (-88250415628371200347725246713097, 47030459719417332054090119051554))) else (if i < 526 then (if i < 525 then (-88487755690774084143594887694309, 46582368905089817112216892323461) else (-88722820594201872030670982950688, 46133080385002128917221479696707)) else (if i < 527 then (-88955604294767242098436789116504, 45682605711066742876583068029946) else (-89186100807236175663790445248871, 45230956465694010079756921490884))))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then (-89414304205181847024371330356421, 44778144261494355363230828391100) else (-89640208621137001186726941373260, 44324180740979698884322415733719)) else (if i < 531 then (-89863808246744815651449924799953, 43869077576264108880636932858637) else (-90085097332908242376392168000141, 43412846468763693311872527979169))) else (if i < 534 then (if i < 533 then (-90304070189937826078139861333138, 42955499148895738100229569918757) else (-90520721187697995071109175188040, 42497047375777099705051698813769)) else (if i < 535 then (-90735044755751820882895649294422, 42037502936921859786498525886265) else (-90947035383504242923880555636154, 41576877647938249732022750660424)))) else (if i < 540 then (if i < 538 then (if i < 537 then (-91156687620343754528563358619777, 41115183352224852838197436376794) else (-91363996075782546725649942118020, 40652431920666091959011798166541)) else (if i < 539 then (-91568955419595106133580485458497, 40188635251327010450125636253165) else (-91771560381955263417927729785906, 39723805269147354256743015683621))) else (if i < 542 then (if i < 541 then (-91971805753571688786934860538400, 39257953925634963010734487663966) else (-92169686385821831041391316735942, 38791093198558478020403603482736)) else (if i < 543 then (-92365197190884296735063496740596, 38323235091639375053857233444970) else (-92558333141869666042004534173391, 37854391634243329834299818619424))))))

private def seedBlock17 (i : ℕ) : ZPoint :=
  (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then (-92749089272949741967262035540823, 37384574881070924182728706152028) else (-92937460679485229577783869366531, 36913796911847700760460708286617)) else (if i < 547 then (-93123442518151841970688739547840, 36442069831013574380668545170888) else (-93307030007064829736519325372620, 35969405767411607874649451381110))) else (if i < 550 then (if i < 549 then (-93488218425901930715630187079876, 35495816873976160514886520510757) else (-93667003116024736886479376823464, 35021315327420417013095911052744)) else (if i < 551 then (-93843379480598475265290716083038, 34545913327923305127379425369303) else (-94017342984710199737331955549296, 34069623098815809928321792295190)))) else (if i < 556 then (if i < 554 then (if i < 553 then (-94188889155485390780911473818958, 33592456886266692789384828677800) else (-94358013582202960086131746360127, 33114426958967623182256127062184)) else (if i < 555 then (-94524711916408657111450473632535, 32635545607817731372907622252316) else (-94688979872026874662188942470182, 32155825145607590129008940436548))) else (if i < 558 then (if i < 557 then (-94850813225470850616290851401338, 31675277906702633564021448121252) else (-95010207815751262963872400110793, 31193916246726021257771016800442)) else (if i < 559 then (-95167159544583215368414865458791, 30711752542240955807560331000041) else (-95321664376491610498833099204835, 30228799190432461977934725354642))))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then (-95473718338914908423106321840525, 29745068608788635631058679372801) else (-95623317522307267395680186894146, 29260573234781370633292870595634)) else (if i < 563 then (-95770458080239064412440283119375, 28775325525546571946983737432606) else (-95915136229495792948715958746364, 28289337957563863129688486965932))) else (if i < 566 then (if i < 565 then (-96057348250175335337498521345180, 27802623026335796476058060775911) else (-96197090485783607286848416008772, 27315193246066574050388409114238)) else (if i < 567 then (-96334359343328572077320839005529, 26827061149340287870426191745437) else (-96469151293412622022157327625559, 26338239286798687515378399145476)))) else (if i < 572 then (if i < 570 then (if i < 569 then (-96601462870323324814971101870722, 25848740226818483443226052609463) else (-96731290672122532431695240538425, 25358576555188194314379783764451)) else (if i < 571 then (-96858631360733850295664072175137, 24867760874784546630439406073377) else (-96983481662028464456858367837483, 24376305805248435008330271701499))) else (if i < 574 then (if i < 573 then (-97105838365909324578562953591113, 23884223982660451421385960639758) else (-97225698326393680566960130709002, 23391528059215991750029384782903)) else (if i < 575 then (-97343058461693970721512713650446, 22898230702899947995572422795005) else (-97457915754297059326375481728361, 22404344597160994521307452626265))))))

private def seedBlock18 (i : ℕ) : ZPoint :=
  (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then (-97570267251041821645512300121132, 21909882440585476695502343561791) else (-97680110063195074326687008396833, 21414856946570910321133340302340)) else (if i < 579 then (-97787441366525849262038307485852, 20919280842999100247197554953076) else (-97892258401378008995541205238020, 20423166871908886566238221626321))) else (if i < 582 then (if i < 581 then (-97994558472741201810299011216452, 19926527789168526812291210894529) else (-98094338950320154671299306834729, 19429376364147722582820301363675)) else (if i < 583 then (-98191597268602302242003659724086, 18931725379389299017351122539744) else (-98286330926923750235923002504768, 18433587630280545574439281866904)))) else (if i < 588 then (if i < 586 then (if i < 585 then (-98378537489533571407157455934472, 17934975924724226557316739833312) else (-98468214585656432526749843570812, 17435903082809269847051776459479)) else (if i < 587 then (-98555359909553550734615117347482, 16936381936481142310331681980267) else (-98639971220581977699762287465129, 16436425329211920357033391372781))) else (if i < 590 then (if i < 589 then (-98722046343252210064520121313598, 15936046115670064130585459434347) else (-98801583167284124691511739311930, 15435257161389903821744838845072)) else (if i < 591 then (-98878579647661237275195184107928, 14934071342440846603813682134949) else (-98953033804683282922895966073116, 14432501545096312694504649404711))))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then (-99024943724017117353402384063217, 13930560665502409056627782330153) else (-99094307556745937404373976668625, 13428261609346349256517722341020)) else (if i < 595 then (-99161123519416819583026665439607, 12925617291524628005646733464705) else (-99225389894086575437803896757794, 12422640635810958917176470351097))) else (if i < 598 then (if i < 597 then (-99287105028365922572020261222908, 11919344574523984015289547272153) else (-99346267335461970163771555908034, 11415742048194763541010557883681)) else (if i < 599 then (-99402875294219017899741942103975, 10911846005234054603875117356415) else (-99456927449157667273903624970001, 10407669401599387234234602886072)))) else (if i < 604 then (if i < 602 then (if i < 601 then (-99508422410512244245496226857404, 9903225200461946396193415986983) else (-99557358854266532294090627304687, 9398526371873268526164646425845)) else (if i < 603 then (-99603735522187814952984383483636, 8893585892431761166798854884329) else (-99647551221859226945641808233711, 8388416744949054270589186837986))) else (if i < 606 then (if i < 605 then (-99688804826710413093380251179814, 7883031918116191751784066754478) else (-99727495276046494206013983628955, 7377444406169671869346188266631)) else (if i < 607 then (-99763621575075339210697211277867, 6871667208557345027583306855422) else (-99797182794933142817757011008741, 6365713329604177584742356849300))))))

private def seedBlock19 (i : ℕ) : ZPoint :=
  (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then (-99828178072708308065874289483523, 5859595778177890263303559950342) else (-99856606611463633132555071685375, 5353327567354479758935379454419)) else (if i < 611 then (-99882467680256801839434426380161, 4846921714083632148074319943021) else (-99905760614159177325570001657184, 4340391238854036696875599272928))) else (if i < 614 then (if i < 613 then (-99926484814272898405510355855153, 3833749165358608676841556646442) else (-99944639747746278172563905536822, 3327008520159629794774241565985)) else (if i < 615 then (-99960224947787504451346250674780, 2820182332353814846816893408673) else (-99973240013676641747345755491558, 2313283633237313208245915734432)))) else (if i < 620 then (if i < 618 then (if i < 617 then (-99983684610775934384918438838141, 1806325455970653772350424493991) else (-99991558470538410568802337741577, 1299320835243641953190461950807)) else (if i < 619 then (-99996861390514787147927428746501, 792282806940217368257480989302) else (-99999593234358674903988800683099, 285224407803280818071685860498))) else (if i < 622 then (if i < 621 then (-99999753931830084230946946135956, -221841324900500819459760678505) else (-99997343478797231115318653666947, -728901353715903161531807740070)) else (if i < 623 then (-99992361937236643370823915175284, -1235942641334357741039754341814) else (-99984809435231567124657389013792, -1742952150929161656423892757781))))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then (-99974686166968673596356155946592, -2249916846490674831994746828792) else (-99961992392733066253937648051829, -2756823693161496270291648850272)) else (if i < 627 then (-99946728438901588475681596593305, -3263659657571610678567546425722) else (-99928894697934431889626510112132, -3770411708173496852254658351284))) else (if i < 630 then (if i < 629 then (-99908491628365045606543435014228, -4277066815577189199248886595990) else (-99885519754788346605836444355189, -4783611952885283790055714482031)) else (if i < 631 then (-99859979667847231577499323097875, -5290034096027880320266648271022) else (-99831872024217390566930146757744, -5796320224097451373483053853556)))) else (if i < 636 then (if i < 634 then (if i < 633 then (-99801197546590422813068762175000, -6302457319683630374673459752122) else (-99767957023655255213975451509205, -6808432369207909626040994121802)) else (if i < 635 then (-99732151310077863897611171046400, -7314232363258239819789543116134) else (-99693781326479299419209582934557, -7819844296923522424710401434206))) else (if i < 638 then (if i < 637 then (-99652848059412016150247518728527, -8325255170127986346265567947382) else (-99609352561334506467622407184266, -8830451987965440262819349200328)) else (if i < 639 then (-99563295950584240395231444020958, -9335421761033392043866494786507) else (-99514679411348911393716757697748, -9840151505767026659522618924150))))))

private def seedBlock20 (i : ℕ) : ZPoint :=
  (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then (-99463504193635989037692412389951, -10344628244773033994181074135002) else (-99409771613240579363301667517805, -10848839007163277981099642205520)) else (if i < 643 then (-99353483051711593712465363088576, -11352770828888298478760295362732) else (-99294639956316226943673502986539, -11856410753070637314145751924078))) else (if i < 646 then (if i < 645 then (-99233243840002745922640945958110, -12359745830337979922597495010796) else (-99169296281361589249593468739270, -12862763119156104018661224006665)) else (if i < 647 then (-99102798924584779223371220510998, -13365449686161626737287244392572) else (-99033753479423647085931626230247, -13867792606494541689934944822807)))) else (if i < 652 then (if i < 650 then (if i < 649 then (-98962161721144872634202002614396, -14369778964130537385532127603685) else (-98888025490484839329572409591593, -14871395852213088471861411204615)) else (if i < 651 then (-98811346693602306078630457521814, -15372630373385311258787066539862) else (-98732127302029396902020812845225, -15873469640121574990796332320926))) else (if i < 654 then (if i < 653 then (-98650369352620909751561879202224, -16373900775058860342609322965238) else (-98566074947501945778969465475300, -16873910911327856618110933886027)) else (if i < 655 then (-98479246254013860402721075440681, -17373487192883789139576496374021) else (-98389885504658537562743655464181, -17872616774836968321100164974847))))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then (-98297994997040988595721107496930, -18371286823783051927290955899231) else (-98203577093810277206894506007622, -18869484518133012025675811586490)) else (if i < 659 then (-98106634222598772057266641861285, -19367197048442798148841854466089) else (-98007168875959728528122146927775, -19864411617742688190160917005024))) else (if i < 662 then (if i < 661 then (-97905183611303201267733924788472, -20361115441866318564968294459157) else (-97800681050830289168044820751912, -20857295749779385177314254929966)) else (if i < 663 then (-97693663881465714461989304993291, -21352939783908006740870946331749) else (-97584134854788737674952313594386, -21848034800466742011258744072527)))) else (if i < 668 then (if i < 666 then (if i < 665 then (-97472096786962410206650192291745, -22342568069786252495954563432563) else (-97357552558661166362460816700484, -22836526876640602217059987993287)) else (if i < 667 then (-97240505114996756695925321701875, -23329898520574186111539005657491) else (-97120957465442524566791363800038, -23822670316228278663083456869730))) else (if i < 670 then (if i < 669 then (-96998912683756027861566367032935, -24314829593667194369528740092251) else (-96874373907900007866097670190304, -24806363698704051659722636357052)) else (if i < 671 then (-96747344339961707322193806658661, -25297259993226131883946051189331) else (-96617827246070539742746215508076, -25787505855519825012395766228422))))))

private def seedBlock21 (i : ℕ) : ZPoint :=
  (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then (-96485825956314112102202412128140, -26277088680595153686865676767967) else (-96351343864652603061578948853484, -26765995880509867281604191977269)) else (if i < 675 then (-96214384428831498929484282033744, -27254214884693097640381213005815) else (-96074951170292689602846844768297, -27741733140268568168068096252482))) else (if i < 678 then (if i < 677 then (-95933047674083926773211118366421, -28228538112377347966517965030999) else (-95788677588766646726573216316630, -28714617284500142716231357413141)) else (if i < 679 then (-95641844626322160106776359473298, -29199958158779114017203190416600) else (-95492552562056211054474549152365, -29684548256339218914471074675319)))) else (if i < 684 then (if i < 682 then (if i < 681 then (-95340805234501908175598656294982, -30168375117609061346221817557804) else (-95186606545321029835121961828135, -30651426302641247264862189184885)) else (if i < 683 then (-95029960459203706313720829465009, -31133689391432235194221372282192) else (-94870871003766481406659592737377, -31615151984241673999025645169888))) else (if i < 686 then (if i < 685 then (-94709342269448756085895820005580, -32095801701911219655970423883496) else (-94545378409407616888001813223157, -32575626186182822829110475438900)) else (if i < 687 then (-94378983639411051732029428749527, -33054613100016479065895565177592) else (-94210162237729555912907013671992, -33532750127907433443995667111941))))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then (-94038918545026131057348362872444, -34010024976202831513086791981097) else (-93865256964244679870573056224050, -34486425373417808390005112672257)) else (if i < 691 then (-93689181960496799543384269440914, -34961939070551007880123024713093) else (-93510698060946976730323105710976, -35436553841399523512455699271059))) else (if i < 694 then (if i < 693 then (-93329809854696187050716609698164, -35910257482873253390870190703253) else (-93146521992663902105458844106829, -36383037815308660778840868022208)) else (if i < 695 then (-92960839187468507043309677014523, -36854882682781932350474462161363) else (-92772766213306131751363192830833, -37325779953421526056014965778584)))) else (if i < 700 then (if i < 698 then (if i < 697 then (-92582307905827898785125850268954, -37795717519720100565732591333140) else (-92389469162015591194352618394356, -38264683298845818272001582794571)) else (if i < 699 then (-92194254940055743441416279971239, -38732665232953013845478477761826) else (-91996670259212158649529855380726, -39199651289492220357605015856734))) else (if i < 702 then (if i < 701 then (-91796720199696855458603627864423, -39665629461519544998177866584677) else (-91594409902539447806895501424470, -40130587768005386433450280724418)) else (if i < 703 then (-91389744569454960996905358223670, -40594514254142485867158223745469) else (-91182729462710087444169666808143, -41057396991653303883995092523606))))))

private def seedBlock22 (i : ℕ) : ZPoint :=
  (if i < 720 then (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then (-90973369904987885547730792171300, -41519224079096715172394307254697) else (-90761671279250925161085242090153, -41979983642174013241017463238657)) else (if i < 707 then (-90547639028602883182355422064526, -42439663834034217261086871179479) else (-90331278656148592822279336647713, -42898252835578673184644753671699))) else (if i < 710 then (if i < 709 then (-90112595724852550148371043371294, -43355738855764941306966638263642) else (-89891595857395881543270514586849, -43812110131909962459703127360824)) else (if i < 711 then (-89668284736031775754873872502281, -44267354929992495039871760537253) else (-89442668102439384255312716014082, -44721461544954815098568638672419)))) else (if i < 716 then (if i < 714 then (if i < 713 then (-89214751757576193665233439594130, -45174418301003671732217369687967) else (-88984541561528874039113041903103, -45626213551910490038320235340376)) else (if i < 715 then (-88752043433362606846535924877713, -46076835681310813917022775226544) else (-88517263350968896523445585190818, -46526273103002981019347740453962))) else (if i < 718 then (if i < 717 then (-88280207350911869506374894162378, -46974514261246022162697082790325) else (-88040881528273064701547846916077, -47421547631056777554160807922361)) else (if i < 719 then (-87799292036494719379533236929784, -47867361718506222182308621027822) else (-87555445087221554524815680827995, -48311945061014992758473811441492))))) else (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then (-87309346950141063708230785660168, -48755286227648108609068237968959) else (-87061003952822309588688025012681, -49197373819408878941192059527460)) else (if i < 723 then (-86810422480553232188976081815978, -49638196469531988924721474404609) else (-86557608976176473128710038048795, -50077742843775757055171647647057))) else (if i < 726 then (if i < 725 then (-86302569939923720035636860864571, -50516001640713556282939677050153) else (-86045311929248575394564169893336, -50952961592024391416033326063017)) else (if i < 727 then (-85785841558657954131116293318002, -51388611462782625325084783829533) else (-85524165499542014265350155315108, -51822940051746846501334340780171)))) else (if i < 732 then (if i < 730 then (if i < 729 then (-85260290480002625007980611955903, -52255936191647870540346029958285) else (-84994223284680376709569496919078, -52687588749475868146485411969112)) else (if i < 731 then (-84725970754580137110523885496849, -53117886626766612275648202531767) else (-84455539786895158377125971423026, -53546818759886837056376778650183))) else (if i < 734 then (if i < 733 then (-84182937334829739446078514996572, -53974374120318701152339170073998) else (-83908170407420448237195104763748, -54400541714943348252171359804953)) else (if i < 735 then (-83631246069355908330892523592931, -54825310586323557395897988878448) else (-83352171440795154744052371279097, -55248669812985475870548289638113))))))

private def seedBlock23 (i : ℕ) : ZPoint :=
  (if i < 752 then (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then (-83070953697184563474609820839654, -55670608509699427431172656528326) else (-82787600069073359521898028462262, -56091115827759788627240097556270)) else (if i < 739 then (-82502117841927708126326334779055, -56510180955263926038357281732851) else (-82214514355943394008398048021989, -56927793117390187247395391929466))) else (if i < 742 then (if i < 741 then (-81924797005857093423378351049057, -57343941576674938403440887866585) else (-81632973240756243884103790768561, -57758615633288641251499954820671)) else (if i < 743 then (-81339050563887516440480959860447, -58171804625310962530583229813231) else (-81043036532463895440152439839795, -58583497929004908666676723535683)))) else (if i < 748 then (if i < 746 then (if i < 745 then (-80744938757470370730611917599278, -58993684959089978712166053380155) else (-80444764903468247298726694032009, -59402355169014328508523526326050)) else (if i < 747 then (-80142522688398077379173655879688, -59809498051225939074490611053537) else (-79838219883381220098713266582412, -60215103137442782247591262852268))) else (if i < 750 then (if i < 749 then (-79531864312520033758514337961243, -60619159998921976632593754375692) else (-79223463852696705891899364727186, -61021658246727926936499457157631)) else (if i < 751 then (-78913026433370726269905134138962, -61422587531999439795775745565423) else (-78600560036375008061945263080400, -61821937546215809227866184445805))))) else (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then (-78286072695710662393619367270603, -62219698021461864865503737499777) else (-77969572497340431578336838571525, -62615858730691976159021214235841)) else (if i < 755 then (-77651067578980786333910806200186, -63010409487993005758696873508461) else (-77330566129892692329628899355854, -63403340148846205316191330956762))) else (if i < 758 then (if i < 757 then (-77008076390671051443521029117089, -63794640610388046971323981436524) else (-76683606653032823143619686764222, -64184300811669983817802346635444)) else (if i < 759 then (-76357165259603831440944337810816, -64572310733917132669055388875723) else (-76028760603704262895737503432975, -64958660400785872473031186603153)))) else (if i < 764 then (if i < 762 then (if i < 761 then (-75698401129132861192135194719492, -65343339878620351752699732787471) else (-75366095329949823829967634904272, -65726339276707898477052277566456)) else (if i < 763 then (-75031851750258406515756808806148, -66107648747533325795608869730177) else (-74695678983985240868204459079862, -66487258487032127097834832474788))) else (if i < 766 then (if i < 765 then (-74357585674659371086546851255195, -66865158734842553887424107330266) else (-74017580515190015263090103300631, -67241339774556569990131982032473)) else (if i < 767 then (-73675672247643057054031273719768, -67615791933969675642730944813372) else (-73331869663016273455314881854383, -67988505585329595039720536285008))))))

private def seedBlock24 (i : ℕ) : ZPoint :=
  (if i < 784 then (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then (-72986181601013304462771255786960, -68359471145583820943644353688896) else (-72638616949816370428131231465961, -68728679076626009994254049421809)) else (if i < 771 then (-72289184645857742954710429697966, -69096119885541222381310500853946) else (-71937893673589975208604787582899, -69461784124849999575525551740551))) else (if i < 774 then (if i < 773 then (-71584753065254897553136393796060, -69825662392751273842023073019703) else (-71229771900651384446034152711995, -70187745333364103290734794345172)) else (if i < 775 then (-70872959306901898570426564494470, -70548023636968226248343645033157) else (-70514324458217818202163144644525, -70906488040243428766744437785813)))) else (if i < 780 then (if i < 778 then (if i < 777 then (-70153876575663553847265908752607, -71263129326507719113507850064148) else (-69791624926919460214442111957325, -71617938325954303120508021700933)) else (if i < 779 then (-69427578826043549618563257477345, -71970905915887354297705904584495) else (-69061747633232012941832478168597, -72322023020956572650068978272517))) else (if i < 782 then (if i < 781 then (-68694140754578554310021957010968, -72671280613390526166752287448709) else (-68324767641832545671663298441094, -73018669713228768982965162444604)) else (if i < 783 then (-67953637792156007498415908286213, -73364181388552730246401647857097) else (-67580760747879421855020705574139, -73707806755715367751719777876433))))) else (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then (-67206146096256384117268098662606, -74049536979569580438314587630897) else (-66829803469217099646269339045202, -74389363273695373878541321060335)) else (if i < 787 then (-66451742543120731757018351098520, -74727276900625772915607867054478) else (-66071973038506607348766161354393, -75063269172071475642568202454526))) else (if i < 790 then (if i < 789 then (-65690504719844286594101357220201, -75397331449144242946210714777769) else (-65307347395282503112836837247112, -75729455142579017872145887104624)) else (if i < 791 then (-64922510916396981085844722106866, -76059631712954769100056116566745) else (-64536005177937135792856930677617, -76387852670914052850875566597943)))) else (if i < 796 then (if i < 794 then (if i < 793 then (-64147840117571664086957846620131, -76714109577381287580619078085410) else (-63758025715633031347036969395987, -77038394043779735848675438561623)) else (if i < 795 then (-63366571994860861477842725993594, -77360697732247187781620880650809) else (-62973489020144236555482986164105, -77681012355850340586992696460203))) else (if i < 798 then (if i < 797 then (-62578786898262912744252549549123, -77999329678797868604989455130427) else (-62182475777627459138532236888870, -78315641516652178419732634309680)) else (if i < 799 then (-61784565848018326211197503096547, -78629939736539843585533657227454) else (-61385067340323850577495985334315, -78942216257360713557559496028291))))))

private def seedBlock25 (i : ℕ) : ZPoint :=
  (if i < 816 then (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then (-60983990526277202810702396707702, -79252463049995691450378286198389) else (-60581345718192285073034972622833, -79560672137513175282092919814000)) else (if i < 803 then (-60177143268698585352319573492214, -79866835595374157396134466943395) else (-59771393570474995121714850068806, -80170945551635976787287631294313))) else (if i < 806 then (if i < 805 then (-59364107055982597266463896462901, -80472994187154719093156391057581) else (-58955294197196431148113865586313, -80772973735786259047048618311325)) else (if i < 807 then (-58544965505336241702944421633429, -81070876484585940223162916310180) else (-58133131530596219497467978049243, -81366694774006886939998266042968)))) else (if i < 812 then (if i < 810 then (if i < 809 then (-57719802861873738689808745611678, -81660420998096943223076430734658) else (-57304990126497099871533026706185, -81952047604694233763367525234739)) else (if i < 811 then (-56888703989952284790089276125488, -82241567095621341843239808844693) else (-56470955155608729977422547928536, -82528972026878099237314694113833))) else (if i < 814 then (if i < 813 then (-56051754364444126335553408808943, -82814255008832983131296266174264) else (-55631112394768251754955572468930, -83097408706413115137660359689469)) else (if i < 815 then (-55209040061945843866428752744517, -83378425839292857523030522578152) else (-54785548218118520051842906434454, -83657299182081001798136083212899))))) else (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then (-54360647751925751863626505396023, -83934021564506544857440103420098) else (-53934349588224901027184111642597, -84208585871603047891841312755497)) else (if i < 819 then (-53506664687810324224556703794955, -84480985043891573334293246449890) else (-53077604047131553881581297927423, -84751212077562195134744813204074))) else (if i < 822 then (if i < 821 then (-52647178698010562204563804996630, -85019260024654077697488459621094) else (-52215399707358115736050159804804, -85285121993234118850804032346353)) else (if i < 823 then (-51782278176889227722664936781555, -85548791147574152255707420707226) else (-51347825242837715611183334523955, -85810260708326704697652142506771)))) else (if i < 828 then (if i < 826 then (if i < 825 then (-50912052075669871012010967591578, -86069523952699303742188261298449) else (-50474969879797249492065758925361, -86326574214627331272855439605267)) else (if i < 827 then (-50036589893288587581686792711927, -86581404884945418466974580815523) else (-49596923387580854402635683681433, -86834009411557377802504431592981))) else (if i < 830 then (if i < 829 then (-49155981667189445346506267721215, -87084381299604667726744742348911) else (-48713776069417525254917648221194, -87332514111633385655395148490336)) else (if i < 831 then (-48270317964064528574733275562104, -87578401467759785008317869748538) else (-47825618753133823983224231363469, -87822037045834312026301656005392))))))

private def seedBlock26 (i : ℕ) : ZPoint :=
  (if i < 848 then (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then (-47379689870539550999577677213287, -88063414581604158151183159936365) else (-46932542781812636120440957249864, -88302527868874323789849110927240)) else (if i < 835 then (-46484188983805996038287567770728, -88539370759667189320917319758722) else (-46034640004398935522292582599980, -88773937164380589241275675387450))) else (if i < 838 then (if i < 837 then (-45583907402200747562111612846639, -89006221051944385388144916944614) else (-45132002766253523395468451536297, -89236216449975535210922086272916)) else (if i < 839 then (-44678937715734180060771680024615, -89463917444931651105756196690699) else (-44224723899655713136099171770467, -89689318182263046864604797309096)))) else (if i < 844 then (if i < 842 then (if i < 841 then (-43769372996567682345811102676311, -89912412866563267329418771598693) else (-43312896714255937735776253576266, -90133195761718097381101883860730)) else (if i < 843 then (-42855306789441594137722562428980, -90351661191053046431990275074516) else (-42396614987479261662550549304051, -90567803537479304629794304978892))) else (if i < 846 then (if i < 845 then (-41936833102054539981576899392947, -90781617243638167020239832379686) else (-41475972954880784173604656200226, -90993096812043921955037210229275)) else (if i < 847 then (-41014046395395149934445662079755, -91202236805225200071292933189108) else (-40551065300453925964049604816846, -91409031845864780208059997897585))))) else (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then (-40087041574027161364721810618344, -91613476616937848665397602331294) else (-39621987146892595902038294422557, -91815565861848708251077800371792)) else (if i < 851 then (-39155913976328900997991071822337, -92015294384565933599935118501400) else (-38688834045808239343618892240476, -92212657049755969290803908628072))) else (if i < 854 then (if i < 853 then (-38220759364688151035897914642764, -92407648782915167326026327235656) else (-37751701967902774160982964570013, -92600264570500260578640266929444)) else (if i < 855 then (-37281673915653407763002439391823, -92790499460057268852570290283680) else (-36810687293098425154518227444219, -92978348560348834241444593740273)))) else (if i < 860 then (if i < 858 then (if i < 857 then (-36338754210042545541465741371884, -93163807041479982512046224980240) else (-35865886800625471951887907074180, -93346870135022307278876152325179)) else (if i < 859 then (-35392097223009903474070272944010, -93527533134136573776858298793594) else (-34917397659068929825771890663009, -93705791393693739079851263768152))) else (if i < 862 then (if i < 861 then (-34441800314072816292127855040938, -93881640330394385653347117044784) else (-33965317416375187085473967930082, -94055075422886565170533316469685)) else (if i < 863 then (-33487961217098615195811507088950, -94226092211882049561768422505325) else (-33009743989819626815890137319464, -94394686300270986308474809950510))))))

private def seedBlock27 (i : ℕ) : ZPoint :=
  (if i < 880 then (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then (-32530678030253128439939205898257, -94560853353234955033480955718933) else (-32050775655936264749921630249785, -94724589098358422480951057125873)) else (if i < 867 then (-31570049205911715417819931305012, -94885889325738593020219650664981) else (-31088511040410438966890314757025, -95044749888093651849102497976395))) else (if i < 870 then (if i < 869 then (-30606173540533871849037683539581, -95201166700869398113581222919133) else (-30123049107935590909471712775889, -95355135742344265202156958802750)) else (if i < 871 then (-29639150164502447423601273024153, -95506653053732725514636533504045) else (-29154489152035180904711194137377, -95655714739287077046652416180067)))) else (if i < 876 then (if i < 874 then (if i < 873 then (-28669078531928520894341271121977, -95802316966397609172823704589028) else (-28182930784850784960452181107183, -95946455965691145053138776889751)) else (if i < 875 then (-27696058410422981141416268438526, -96088128031127958128879794720123) else (-27208473926897423086612629934071, -96227329520097060216213952166770))) else (if i < 878 then (if i < 877 then (-26720189870835866156935266888701, -96364056853509858747445143066764) else (-26231218796787172760839942330441, -96498306515892180751851490415822)) else (if i < 879 then (-25741573276964515213659474637508, -96630075055474661210027868364584) else (-25251265900922124419808200700586, -96759359084281493457707069641609))))) else (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then (-24760309275231592689173947624938, -96886155278217539357147547960887) else (-24268716023157739010459761262267, -97010460377153796996348613229054)) else (if i < 883 then (-23776498784334045115487557887348, -97132271185011223718584492830031) else (-23283670214437670679511502836601, -97251584569842912327035709119915))) else (if i < 886 then (if i < 885 then (-22790242984864056013409993161005, -97368397463914618351638674245697) else (-22296229782401120614231352087828, -97482706863783636307671179817761)) else (if i < 887 then (-21801643308903065950959458631323, -97594509830376022918041470730026) else (-21306496280963790872541268870060, -97703803489062165313750748076755)))) else (if i < 892 then (if i < 890 then (if i < 889 then (-20810801429589928035178274584017, -97810585029730692269552152864542) else (-20314571499873509755628134028164, -97914851706860726574432445951882)) else (if i < 891 then (-19817819250664271706790748072936, -98016600839592476679194624973163) else (-19320557454241602881164697784645, -98115829811796165806119509268054))) else (if i < 894 then (if i < 893 then (-18822798895986150256854967333737, -98212536072139296748430781162992) else (-18324556374051086609691015058935, -98306717134152250630079997259785)) else (if i < 895 then (-17825842699033049923675297309766, -98398370576292217939204576427809) else (-17326670693642762860426071649877, -98487494042005460191491630576758))))))

private def seedBlock28 (i : ℕ) : ZPoint :=
  (if i < 912 then (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then (-16827053192375340756504491027445, -98574085239787900622602627498684) else (-16327003041180296625524437098942, -98658141943244042351777158515399)) else (if i < 899 then (-15826533097131251649734023118896, -98739661991144212501737422697264) else (-15325656228095359653330024375615, -98818643287480130803057328348526))) else (if i < 902 then (if i < 901 then (-14824385312402454057120472364802, -98895083801518801254240244597707) else (-14322733238513925821286088667131, -98968981567854725451866303631825)) else (if i < 903 then (-13820712904691340889907952368871, -99040334686460436248322648767633) else (-13318337218664805657626612996987, -99109141322735350437817035643584)))) else (if i < 908 then (if i < 906 then (if i < 905 then (-12815619097301088985276607120201, -99175399707552939214595612937087) else (-12312571466271509297599844416677, -99239108137306215190538423897775)) else (if i < 907 then (-11809207259719595302181437185615, -99300264973951534802590068544111) else (-11305539419928528874572100683135, -99358868645050714983796935700744))) else (if i < 910 then (if i < 909 then (-10801580896988378660162100637294, -99414917643811463015065340487280) else (-10297344648463132948752724835842, -99468410529126118518125671991305)) else (if i < 911 then (-9792843639057540382932269429815, -99519345925608706593585152538798) else (-9288090840283767066304424858217, -99567722523630301151374918395955))))) else (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then (-8783099230127878642337594035951, -99613539079352697524344735421611) else (-8277881792716155919103955283367, -99656794414760393499229645033001)) else (if i < 915 then (-7772451517981252619456878702283, -99697487417690877942706078142149) else (-7266821401328203840254507279552, -99735617041863226243769359186636))) else (if i < 918 then (if i < 917 then (-6761004443300293808075818556963, -99771182306905001837198930193410) else (-6255013649244791522493190551399, -99804182298377463116430936640062)) else (if i < 919 then (-5748862028978562881362313724782, -99834616167799075087728912890483) else (-5242562596453567885766131851950, -99862483132667325161131064899885)))) else (if i < 924 then (if i < 922 then (if i < 921 then (-4736128369422251525204276960314, -99887782476478842517255950998146) else (-4229572369102836946353111145873, -99910513548747820532666086760954)) else (if i < 923 then (-3722907619844529511233930719621, -99930675765022741790120025785388) else (-3216147148792640352918061207575, -99948268606901405243686672777821))) else (if i < 926 then (if i < 925 then (-2709303985553638038967416307046, -99963291622044255152349846602738) else (-2202391161860136954657556772458, -99975744424186011439395306411127)) else (if i < 927 then (-1695421711235831019657318838900, -99985626693145601178545460991971) else (-1188408668660381353244644357402, -99992938174834390951487677168405))))))

private def seedBlock29 (i : ℕ) : ZPoint :=
  (if i < 944 then (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then (-681365070234266504322300173094, -99997678681262719865129364292065) else (-174303952843603863459691982332, -99999848090544733060605715407120)) else (if i < 931 then (332761646175049125072066790483, -99999446346901515589763008051520) else (839818689369905332785296702398, -99996473460662526578540585418037))) else (if i < 934 then (if i < 933 then (1346854139509161279196791145649, -99990929508265333640376928110723) else (1853854959916204807924262317236, -99982814632253647546468464348955)) else (if i < 935 then (2360808114804808487943132109655, -99972129041273657203412828512561) else (2867700569614300121655634243172, -99958873010068665032470040713259)))) else (if i < 940 then (if i < 938 then (if i < 937 then (3374519291344701742012813718981, -99943046879472022888374419979109) else (3881251248891828481740205541662, -99924651056398368699325837071223)) else (if i < 939 then (4387883413382338698749725806716, -99903686013833164053480036428044) else (4894402758508726743073588146873, -99880152290820533000943086885139))) else (if i < 942 then (if i < 941 then (5400796260864249752130834955530, -99854050492449402383953434429077) else (5907050900277779862833307838209, -99825381289837944051605404271996)) else (if i < 943 then (6413153660148573230955531770467, -99794145420116319359129211145385) else (6919091527780947250332003157583, -99760343686407726395393463308827))))) else (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then (7424851494718857366805698399952, -99723976957807750425935665018564) else (7930420557080364884433195980792, -99685046169362018082453212060935)) else (if i < 947 then (8435785715891987164254565133373, -99643552322042155873300713708903) else (8940933977422921618960045749655, -99599496482720053633138040738589))) else (if i < 950 then (if i < 949 then (9445852353519134910030449613104, -99552879784140433573456171959481) else (9950527861937308757394068843342, -99503703424891725639273570487926)) else (if i < 951 then (10454947526678633775329594517103, -99451968669375249920843345587157) else (10959098378322442752252031987016, -99397676847772706912739726633407)))) else (if i < 956 then (if i < 954 then (if i < 953 then (11462967454359674796146748989809, -99340829356011976456200273466506) else (11966541799526161771765502077213, -99281427655731226244086653388308)) else (if i < 955 then (12469808466135728460267444404043, -99219473274241330811290611279849) else (12972754514413097876777605988675, -99154967804486601976851828195817))) else (if i < 958 then (if i < 957 then (13475367012826593186345033075630, -99087912905003831747469588450513) else (13977633038420627664012547371820, -99018310299879648735479439359265)) else (if i < 959 then (14479539677147974150159804230753, -98946161778706189187728215837535) else (14981074024201805457950851202538, -98871469196535083765114799076595))))))

private def seedBlock30 (i : ℕ) : ZPoint :=
  (if i < 976 then (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then (15482223184347497195606568978989, -98794234473829761255868670324689) else (15982974272254184472331064222735, -98714459596416070448912593974597)) else (if i < 963 then (16483314412826063963049121013080, -98632146615431221436898506042945) else (16983230741533432813659041965472, -98547297647271047661715782884717))) else (if i < 966 then (if i < 965 then (17482710404743455875271453146594, -98459914873535590058447409618990) else (17981740560050652762889734742513, -98370000540973004696891048117179)) else (if i < 967 then (18480308376607096241191492445377, -98277556961421795362867511288070) else (18978401035452313447492717485255, -98182586511751372564607575474424)))) else (if i < 972 then (if i < 970 then (if i < 969 then (19476005729842881469616805310257, -98085091633800940492538298697159) else (19973109665581708804249217660734, -97985074834316713503780952870241)) else (if i < 971 then (20469700061346994229435078134350, -97882538684887463745623217597951) else (20965764149020854633171179638837, -97777485821878401575137317430357))) else (if i < 974 then (if i < 973 then (21461289174017613348555540121620, -97669918946363390474982210234169) else (21956262395611740554686551802035, -97559840824055498208250649471390)) else (if i < 975 then (22450671087265437311449704378856, -97447254285235885997999846628577) else (22944502536955854805492594329019, -97332162224681037559836451917552))))) else (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then (23437744047501940394068224864841, -97214567601588329858611552968056) else (23930382936890902043022213220011, -97094473439499947502918265055847)) else (if i < 979 then (24422406538604282765011206971423, -96971882826225142733672156195626) else (24913802201943636674067316800239, -96846798913760843005592121180771))) else (if i < 982 then (if i < 981 then (25404557292355798282866441628775, -96719224918210608202885296668922) else (25894659191757736679516730074623, -96589164119701939572873102312777)) else (if i < 983 then (26384095298860986231356820738407, -96456619862301942503675409687302) else (26872853029495645474141658557514, -96321595553931345314395091713995)))) else (if i < 988 then (if i < 986 then (if i < 985 then (27360919816933935856096315362853, -96184094666276876268514702180980) else (27848283112213312017635064403681, -96044120734702001063429690989975)) else (if i < 987 then (28334930384459115299073679983204, -95901677358156023091197290573306) else (28820849121206762180407258002182, -95756768199081548807675928652690))) else (if i < 990 then (if i < 989 then (29306026828723459369183479174321, -95609396983320320589265649808827) else (29790451032329437264671856506020, -95459567500017419498434482395449)) else (if i < 991 then (30274109276718693538912809399096, -95307283601523840421127888934197) else (30756989126279238587826070043432, -95152549203297442081007309638964))))))

private def seedBlock31 (i : ℕ) : ZPoint :=
  (if i < 1008 then (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then (31239078165412834618365629763703, -94995368283802274477248274140476) else (31720363998854220150727844363649, -94835744884406286334347541468948)) else (if i < 995 then (32200834251989811727850103523729, -94673683109277415194041160245136) else (32680476571175874637879289768909, -94509187125278062821020148877762))) else (if i < 998 then (if i < 997 then (33159278624056154468941761822685, -94342261161857958635646610158007) else (33637228099878961329409444273631, -94172909510945413928319448534956)) else (if i < 999 then (34114312709813698580929433966355, -94001136526836969651514385898827) else (34590520187266827945766981555378, -93826946626085440626826609061723)))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then (35065838288197262864503407003564, -93650344287386359045575067327444) else (35540254791431181994831087862510, -93471334051462820182684111476659)) else (if i < 1003 then (36013757498976254757096740965416, -93289920520948733284639767959244) else (36486334236335270847361418357613, -93106108360270480633323417809062))) else (if i < 1006 then (if i < 1005 then (36957972852819165654070568199376, -92919902295526987828453944463155) else (37428661221859433529959776971495, -92731307114368208372219475946156)) else (if i < 1007 then (37898387241319920886561011237997, -92540327665872025680450624453107) else (38367138833807991094619910792265, -92346968860419575685377571948583))))) else (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then (38834903946985053189886540243170, -92151235669568993235622417782401) else (39301670553876446400099567696975, -91953133125927585539604849379115)) else (if i < 1011 then (39767426653180672525546686580223, -91752666323022435938982377786438) else (40232160269577968222351803971786, -91549840415169441339105056409138))) else (if i < 1014 then (if i < 1013 then (40695859454038209254611654944599, -91344660617340786663737735924952) else (41158512284128138798680630979255, -91137132205030859741489465692072)) else (if i < 1015 then (41620106864317911900282289877169, -90927260514120610071488598654562) else (42080631326286948202708797911920, -90715050940740354955852461825729)))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then (42540073829229085082154990132330, -90500508941131036526421089152255) else (42998422560157023344221364478745, -90283640031503933233054451511895)) else (if i < 1019 then (43455665734206057653809687204619, -90064449787898829400530835684315) else (43911791594937083889025513331490, -89842943846040646500729498626478))) else (if i < 1022 then (if i < 1021 then (44366788414638875628293343655588, -89619127901194539826332435933534) else (44820644494629621998681871153431, -89393007708019464291737037036780)) else (if i < 1023 then (45273348165557719132428331337515, -89164589080420213126232539982478) else (45724887787701807497841874888339, -88933877891397933263757533512171))))))

private def seedBlock32 (i : ℕ) : ZPoint :=
  (if i < 1040 then (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then (46175251751270047390155633307615, -88700880072899121272722274079454) else (46624428476698624887485250858454, -88465601615663103708447283356841)) else (if i < 1027 then (47072406414949480596837605040717, -88228048569068005809737563217837) else (47519174047807253535096724566146, -87988227040975212499978808198680))) else (if i < 1030 then (if i < 1029 then (47964719888175432510094024446105, -87746143197572325691907210718288) else (48409032480371707387246393523155, -87501803263214621933866845149960)) else (if i < 1031 then (48852100400422512647817866656011, -87255213520265014473927189122919) else (49293912256356755665628062862820, -87006380308932523856687102785158)))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then (49734456688498722149992738075918, -86755310027109261205939550474071) else (50173722369760151223838147792637, -86502009130205928384612528332324)) else (if i < 1035 then (50611698005931472627280896857899, -86246484130985839261535072632221) else (51048372335972198558508021944286, -85988741599397466352601886462870))) else (if i < 1038 then (if i < 1037 then (51483734132300462685527653097527, -85728788162405517141825059316917) else (51917772201081698884288175133801, -85466630503820544425565590135140)) else (if i < 1039 then (52350475382516452280782793917260, -85202275364127095060929987521403) else (52781832551127315197066237898398, -84935729540310401536897141992656))))) else (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then (53211832616044980623610418135358, -84666999885681620824206978039847) else (53640464521293405863115651838383, -84396093309701624997394135128487)) else (if i < 1043 then (54067717246074079013772941882693, -84123016777803348159586136189959) else (54493579805049380983040209474802, -83847777311212694237805222245397))) else (if i < 1046 then (if i < 1045 then (54918041248625035746250706132661, -83570381986768010253515308156800) else (55341090663231641587814486419960, -83290837936738129710039395728295)) else (if i < 1047 then (55762717171605276086403201712100, -83009152348638990775237318141957) else (56182909933067167629323970117309, -82725332465048833974477938733207)))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then (56601658143802426265289076197379, -82439385583421984145462945209336) else (57018951037137826728974139225284, -82151319055901221442860228527540)) else (if i < 1051 then (57434777883818636495127538524544, -81861140289128746216982577852400) else (57849127992284481744547672362499, -81568856744055742626901126550009))) else (if i < 1054 then (if i < 1053 then (58261990708944244148981421600858, -81274475935750545884411719478175) else (58673355418449981406916354819580, -80978005433205418061175212543985)) else (if i < 1055 then (59083211543969864487340107213897, -80679452859141937427128738503453) else (59491548547460124563822345835597, -80378825889815006323913258414949))))))

private def seedBlock33 (i : ℕ) : ZPoint :=
  (if i < 1072 then (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then (59898355929936002646737148669155, -80076132254815482612582349455690) else (60303623231741694947085819922360, -79771379736871439770247243702980)) else (if i < 1059 then (60707340032819287031201479468610, -79464576171648060745572719035333) else (61109495952976669851616536697731, -79155729447546170718166645943649))) else (if i < 1062 then (if i < 1061 then (61510080652154430765551719618668, -78844847505499413941901909558272) else (61909083830691712678840005845181, -78531938338770079887072154793815)) else (if i < 1063 then (62306495229591034479629915464025, -78217009992743583931011447815177) else (62702304630782065952919494578085, -77900070564721607881401616106665)))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then (63096501857384350393854255858567, -77581128203713905650948832824573) else (63489076773968968164778657554319, -77260191110228779436432062867674)) else (if i < 1067 then (63880019286819134468260699431933, -76937267536062231789309405761416) else (64269319344189724635712192931922, -76612365784085798999113275111596))) else (if i < 1070 then (if i < 1069 then (64656966936565720258802518850076, -76285494208033071244770870693342) else (65042952096919569518610510086308, -75956661212284905002751655437754)) else (if i < 1071 then (65427264900967455095376776031237, -75625875251653333234567677503797) else (65809895467424463069806601176407, -75293144831164178909634712747826))))) else (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then (66190833958258646255130781355331, -74958478505838377452841484349327) else (66570070578943975427557680112029, -74621884880472013739369786913926)) else (if i < 1075 then (66947595578712171951343664176041, -74283372609415079292359348543038) else (67323399250803415323470175705307, -73942950396348955371916856340956))) else (if i < 1078 then (if i < 1077 then (67697471932715919191843280346931, -73600626994062627676727902569628) else (68069804006454369430024850488207, -73256411204227638412142837865910)) else (if i < 1079 then (68440385898777217880762854290565, -72910311877171781511071806093373) else (68809208081442825410010770940992, -72562337911651546826339747803429)))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then (69176261071454447942712184518518, -72212498254623319145318065046224) else (69541535431304059181375362254669, -71860801901013337909665112364088)) else (if i < 1083 then (69905021769215003738373332878946, -71507257893486423554871894051771) else (70266710739383474442976878132379, -71151875322213476416021486899134))) else (if i < 1086 then (if i < 1085 then (70626593042218807614360162208245, -70794663324637754177729955274452) else (70984659424582590122210672519043, -70435631085239933877642070122473)) else (if i < 1087 then (71340900680026572087125949368027, -70074787835301964504106177754881) else (71695307649029379103688456313119, -69712142852669716259748284688952))))))

private def seedBlock34 (i : ℕ) : ZPoint :=
  (if i < 1104 then (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then (72047871219232017899976097677296, -69347705461514432593605031722838) else (72398582325672169378288531165500, -68981485032092991135257928417788)) else (if i < 1091 then (72747431951017263013047754253010, -68613490980506979695036216716687) else (73094411125796326613164661269945, -68243732768460593524822242148504))) else (if i < 1094 then (if i < 1093 then (73439510928630605487650568295566, -67872219903017360064300449607029) else (73782722486462945084893275505716, -67498961936355697427638308803896)) else (if i < 1095 then (74124036974785931207810267958909, -67123968465523312915573837048163) else (74463445617868781939036328512261, -66747249132190447867709153001557)))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then (74800939688982985442398329280196, -66368813622401975199471897658331) else (75136510510626677839175455560883, -65988671666328355997705635334679)) else (if i < 1099 then (75470149454747755390037769376107, -65606833038015461578185739451939) else (75801847942965715246099005781932, -65223307555133267437528021101780))) else (if i < 1102 then (if i < 1101 then (76131597446792219065209977179150, -64838105078723425560962722764123) else (76459389487850373822456098460461, -64451235512945721576285729336374)) else (if i < 1103 then (76785215638092724176805494681349, -64062708804823423272971202323933) else (77109067520017950788982064990294, -63672534943987527033934583425416))))) else (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then (77430936806886269018909900030725, -63280723962419908755771307920474) else (77750815222933522464490729456187, -62887285934195385861463887659758)) else (if i < 1107 then (78068694543583965837033752422110, -62492230975222697037547543840225) else (78384566595661731702356414112107, -62095569242984406355551571263697))) else (if i < 1110 then (if i < 1109 then (78698423257600975650414569064063, -61697310936275738465189382947197) else (79010256459654694490300147205381, -61297466294942351574254005706541)) else (if i < 1111 then (79320058184102212101563037416549, -60896045599617054957486967017762) else (79627820465455327607070548875441, -60493059171455477763826328861662)))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then (79933535390663120567011621598754, -60088517371870695918403387618639) else (80237195099315407928183050173664, -59682430602266823942446577123852)) else (if i < 1115 then (80538791783844847497360470838614, -59274809303771578540864695928824) else (80838317689727682742356850523543, -58865663956967820833719045367849))) else (if i < 1118 then (if i < 1117 then (81135765115683123759304812434394, -58455005081624084134054732447162) else (81431126413871359279765438066896, -58042843236424094200644585659320)) else (if i < 1119 then (81724393990090194626464298550649, -57629189018695288920104181934069) else (82015560303970310561784483957840, -57214053064136344398562723011317))))))

private def seedBlock35 (i : ℕ) : ZPoint :=
  (if i < 1136 then (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then (82304617869169138008605409297000, -56797446046543714468621268099388) else (82591559253563343658664268644404, -56379378677537190642696469915026)) else (if i < 1123 then (82876377079439921519333269218265, -55959861706284489569033820874722) else (83159064023685885485549286852716, -55538905919224875071678847751616))) else (if i < 1126 then (if i < 1125 then (83439612817976558059602421686958, -55116522139791821880517053625727) else (83718016248962450377585173108797, -54692721228134728182133057215243)) else (if i < 1127 then (83994267158454728737523668016021, -54267514080839684146695688159569) else (84268358443609262860555635017853, -53840911630649303610348133720282)))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then (84540283057109251152985684849989, -53412924846181626116669973594398) else (84810034007346418273635996425853, -52983564731648096544680465761864)) else (if i < 1131 then (85077604358600780347618777870519, -52552842326570629574569142944462) else (85342987231218973204484928755261, -52120768705497766265870036542819))) else (if i < 1134 then (if i < 1133 then (85606175801791139055650226662677, -51687354977719930046139057842276) else (85867163303326367063065148202126, -51252612286983789431349634646237)) else (if i < 1135 then (86125943025426683288276158669154, -50816551811205734822189029941389) else (86382508314459585548324009699940, -50379184762184476743216267196846))))) else (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then (86636852573729118742337311530481, -49940522385312772914431668777836) else (86888969263645486250206433889929, -49500575959288291567207098913281)) else (if i < 1139 then (87138851901893193042362672265963, -49059356795823618438734514780178) else (87386494063597716177439626496810, -48616876239355414901167797539913))) else (if i < 1142 then (if i < 1141 then (87631889381490698402456905705944, -48173145666752734703458493481953) else (87875031546073660608139623980577, -47728176487024506825519482626573)) else (if i < 1143 then (88115914305780228930069708549029, -47281980141026191965791151982110) else (88354531467136872324555827372870, -46834568101165620204531831873356)))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then (88590876894922146486406774092326, -46385951871108017406207510057733) else (88824944512324440014197440445403, -45936142985480227945214628412472)) else (if i < 1147 then (89056728301098218767126072187913, -45485153009574141359833554497169) else (89286222301718764396175354031696, -45032993539049330559778573973223))) else (if i < 1150 then (if i < 1149 then (89513420613535403071007009369379, -44579676199634909232982443423948) else (89738317394923220462839036087390, -44125212646830616117329155336759)) else (if i < 1151 then (89960906863433259082475432476051, -43669614565607133822927081706181) else (90181183295941194111679296413788, -43212893670105649910195568785826))))))

private def seedBlock36 (i : ℕ) : ZPoint :=
  (if i < 1168 then (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then (90399141028794483905200503339192, -42755061703336667948520846931869) else (90614774457957991379987778185772, -42296130436878076299521295306937)) else (if i < 1155 then (90828078039158072547430865067272, -41836111670572482388047165625125) else (91039046288025128483890655193468, -41375017232223820242925331409356))) else (if i < 1158 then (if i < 1157 then (91247673780234617074282544919000, -40912858977293239108145003826412) else (91453955151646520903079946183511, -40449648788594280943665161632612)) else (if i < 1159 then (91657885098443267706799742669585, -39985398575987354653308205830728) else (91859458377266099841818556168488, -39520120276073514895286599202364)))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then (92058669805349889261246935914207, -39053825851887553348789522016310) else (92255514260656394534556983691752, -38586527292590410327734408192906)) else (if i < 1163 then (92449986682005956483716451695779, -38118236613160914650263166502084) else (92642082069207629049727968468400, -37648965854086859689834489680563))) else (if i < 1166 then (if i < 1165 then (92831795483187742043704728573967, -37178727081055423550831466591676) else (93019122046116892476932689528380, -36707532384642941328467299879388)) else (if i < 1167 then (93204056941535361204773018233413, -36235393880004037429430860396806) else (93386595414476951659746179930920, -35762323706560125946167651691805))))) else (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then (93566732771591247489709624485933, -35288334027687287093940089954253) else (93744464381264285957693454499254, -34813437030403527735853409300381)) else (if i < 1171 then (93919785673737644000691712101169, -34337644925055434036869566615081) else (94092692141225933885519948972833, -33860969945004224303460837221968))) else (if i < 1174 then (if i < 1173 then (94263179338032705440741497813447, -33383424346311210080976960549815) else (94431242880664751884634291728771, -32905020407422673596014317184290)) else (if i < 1175 then (94596878447944816310216127471229, -32425770428854169646082304044102) else (94760081781122695929467883755815, -31945686732874260053660437054980)))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then (94920848683984741220090329707819, -31464781663187688816329370124716) else (95079175022961747159399731651203, -30983067584618006099039600324307)) else (if i < 1179 then (95235056727235233771309427814690, -30500556882789649228752762207104) else (95388489788842113253757827149830, -30017261963809488865651734787509))) else (if i < 1182 then (if i < 1181 then (95539470262777740995426835520748, -29533195253947848538866933885880) else (95687994267097347832147453431916, -29048369199319005748206786763151)) else (if i < 1183 then (95834057983015850935010155822094, -28562796265561182846710137066730) else (95977657655006040763885586131826, -28076488937516035931956863359547))))))

private def seedBlock37 (i : ℕ) : ZPoint :=
  (if i < 1200 then (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then (96118789590895141561815001986386, -27589459718907649986979976608618) else (96257450161959742907548724868029, -27101721132021048524317559109510)) else (if i < 1187 then (96393635803019099885393495852875, -26613285717380225999225793007546) else (96527343012526799473475046990683, -26124166033425711270344679891323))) else (if i < 1190 then (if i < 1189 then (96658568352660790793529284727431, -25634374656191670398165558388496) else (96787308449411776907403167843487, -25143924178982557083493874271123)) else (if i < 1191 then (96913559992669965887573566077447, -24652827212049319059731542740828) else (97037319736310178931178023771504, -24161096382265168764220366264708)))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then (97158584498275313329294340849127, -23668744332800926625091040018907) else (97277351160658158145505135086832, -23175783722799945311051002619784)) else (if i < 1195 then (97393616669781560500137977388309, -22682227227052623302318489845166) else (97507378036276940398980206612952, -22188087535670516151469346451258))) else (if i < 1198 then (if i < 1197 then (97618632335161152087729042061951, -21693377353760053813307174481015) else (97727376705911689955951028231869, -21198109401095872432995979675855)) else (if i < 1199 then (97833608352540237056889074821292, -20702296411793768991607360323054) else (97937324543664554352069300827540, -20205951133983287217931210219873))))) else (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then (98038522612578708832322459226470, -19709086329479943184879630089723) else (98137199957321638709544811267173, -19211714773457099018078015980550)) else (if i < 1203 then (98233354040744053916279838691809, -18713849254117493153284880712880) else (98326982390573670193004028871413, -18215502572364435588112632696241))) else (if i < 1206 then (if i < 1205 then (98418082599478775085846041428938, -17716687541472676582135058348111) else (98506652325130124220357763761097, -17217416986758957267863408461704)) else (if i < 1207 then (98592689290261166259886984222274, -16717703745252250643251559299706) else (98676191282726595000073551767897, -16217560665363701424351495656493)))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then (98757156155559227094002844689939, -15717000606556273244483140947326) else (98835581827025203945601032809075, -15216036439014111693807139470840)) else (if i < 1211 then (98911466280677516351944880216160, -14714681043311631700495384881714) else (98984807565407850518283591513589, -14212947310082337761781698750253))) else (if i < 1214 then (if i < 1213 then (99055603795496754112730344689418, -13710848139687385540043911641497) else (99123853150662121070775568549108, -13208396441883893345718509808929)) else (if i < 1215 then (99189553876105993903001601435183, -12705605135493012035279812387809) else (99252704282559682302637999335144, -12202487148067761858727171544262))))))

private def seedBlock38 (i : ℕ) : ZPoint :=
  (if i < 1232 then (if i < 1224 then (if i < 1220 then (if i < 1218 then (if i < 1217 then (99313302746327196892887333139758, -11699055415560644797015781680547) else (99371347709326996997271713698706, -11195322881991040935639189448286)) else (if i < 1219 then (99426837679132051359599395593231, -10691302499112397426124365559503) else (99479771229008210783527521632256, -10187007226079218592533089440046))) else (if i < 1222 then (if i < 1221 then (99530146997950891705100264696039, -9682450029113865745176271523987) else (99577963690720069755070185735711, -9177643881173175268640563981199)) else (if i < 1223 then (99623220077873582411263439871518, -8672601761614903555899063103678) else (99665914995798739884725409377277, -8167336655864007364729965313318)))) else (if i < 1228 then (if i < 1226 then (if i < 1225 then (99706047346742243426881305058677, -7661861555078768176898589325301) else (99743616098838410288465137727810, -7156189455816769144569110607210)) else (if i < 1227 then (99778620286135704604509100207520, -6650333359700733212202567787145) else (99811059008621573523242698120146, -6144306273084231005767096631954))) else (if i < 1230 then (if i < 1229 then (99840931432245587940325804699532, -5638121206717267084434833864695) else (99868236788940887243431070635454, -5131791175411753153067424323512)) else (if i < 1231 then (99892974376643927515797673716228, -4625329197706876836698480369731) else (99915143559312532690999123585455, -4118748295534374620906607302599))))) else (if i < 1240 then (if i < 1236 then (if i < 1234 then (if i < 1233 then (99934743766942248194801622715097, -3612061493883717564436653789202) else (99951774495580996653635203826346, -3105281820467218392669608616560)) else (if i < 1235 then (99966235307342035292856394262330, -2598422305385068582562986753344) else (99978125830415214691647376754292, -2091495980790314051483576797560))) else (if i < 1238 then (if i < 1237 then (99987445759076538605071400899100, -1584515880553778063933012102071) else (99994194853696024607486427533115, -1077495039928939971523738624103)) else (if i < 1239 then (99998372940743865355207535907114, -570446495216778402698548944313) else (99999979912794890310002367838183, -63383283430587519600904747810)))) else (if i < 1244 then (if i < 1242 then (if i < 1241 then (99999015728531327808701700402470, 443681558039225039804244148218) else (99995480412743867407908005697802, 950734991760349915788535202661)) else (if i < 1243 then (99989374056331022476487449132678, 1457763980593788858277250010776) else (99980696816296793052234072925334, 1964755488029060016777739044012))) else (if i < 1246 then (if i < 1245 then (99969448915746629022797785343360, 2471696478519387070165504196784) else (99955630643881693734669105011490, 2978573917816863578089731671435)) else (if i < 1247 then (99939242355991428177712269732653, 3485374773307583936397158756713) else (99920284473444415936433187144379, 3992086014346732319831821119009))))))

private def seedBlock39 (i : ℕ) : ZPoint :=
  (if i < 1249 then (99898757483677549142858656705356, 4498694612593620996348440251737) else (if i < 1250 then (99874661940183495709587205638431, 5005187542346669398678945942498) else (99847998462496468165248632364429, 5511551780878315340314852550772)))

def seed (i : ℕ) : ZPoint :=
  (if i/32 < 20 then (if i/32 < 10 then (if i/32 < 5 then (if i/32 < 2 then (if i/32 < 1 then seedBlock0 i else seedBlock1 i) else (if i/32 < 3 then seedBlock2 i else (if i/32 < 4 then seedBlock3 i else seedBlock4 i))) else (if i/32 < 7 then (if i/32 < 6 then seedBlock5 i else seedBlock6 i) else (if i/32 < 8 then seedBlock7 i else (if i/32 < 9 then seedBlock8 i else seedBlock9 i)))) else (if i/32 < 15 then (if i/32 < 12 then (if i/32 < 11 then seedBlock10 i else seedBlock11 i) else (if i/32 < 13 then seedBlock12 i else (if i/32 < 14 then seedBlock13 i else seedBlock14 i))) else (if i/32 < 17 then (if i/32 < 16 then seedBlock15 i else seedBlock16 i) else (if i/32 < 18 then seedBlock17 i else (if i/32 < 19 then seedBlock18 i else seedBlock19 i))))) else (if i/32 < 30 then (if i/32 < 25 then (if i/32 < 22 then (if i/32 < 21 then seedBlock20 i else seedBlock21 i) else (if i/32 < 23 then seedBlock22 i else (if i/32 < 24 then seedBlock23 i else seedBlock24 i))) else (if i/32 < 27 then (if i/32 < 26 then seedBlock25 i else seedBlock26 i) else (if i/32 < 28 then seedBlock27 i else (if i/32 < 29 then seedBlock28 i else seedBlock29 i)))) else (if i/32 < 35 then (if i/32 < 32 then (if i/32 < 31 then seedBlock30 i else seedBlock31 i) else (if i/32 < 33 then seedBlock32 i else (if i/32 < 34 then seedBlock33 i else seedBlock34 i))) else (if i/32 < 37 then (if i/32 < 36 then seedBlock35 i else seedBlock36 i) else (if i/32 < 38 then seedBlock37 i else (if i/32 < 39 then seedBlock38 i else seedBlock39 i))))))
def fast (k : ℕ) : ZPoint := iter (k%32) (seed (k/32))

def chain (b : ℕ) : Bool := decide (iter 32 (seed b) = seed (b+1))
private theorem chains0 : Holds chain 0 16 :=
  checked (s := 0) (n := 16) (by decide +kernel)

private theorem chains16 : Holds chain 16 32 :=
  checked (s := 16) (n := 16) (by decide +kernel)

private theorem chains32 : Holds chain 32 48 :=
  checked (s := 32) (n := 16) (by decide +kernel)

private theorem chains48 : Holds chain 48 64 :=
  checked (s := 48) (n := 16) (by decide +kernel)

private theorem chains64 : Holds chain 64 80 :=
  checked (s := 64) (n := 16) (by decide +kernel)

private theorem chains80 : Holds chain 80 96 :=
  checked (s := 80) (n := 16) (by decide +kernel)

private theorem chains96 : Holds chain 96 112 :=
  checked (s := 96) (n := 16) (by decide +kernel)

private theorem chains112 : Holds chain 112 128 :=
  checked (s := 112) (n := 16) (by decide +kernel)

private theorem chains128 : Holds chain 128 144 :=
  checked (s := 128) (n := 16) (by decide +kernel)

private theorem chains144 : Holds chain 144 160 :=
  checked (s := 144) (n := 16) (by decide +kernel)

private theorem chains160 : Holds chain 160 176 :=
  checked (s := 160) (n := 16) (by decide +kernel)

private theorem chains176 : Holds chain 176 192 :=
  checked (s := 176) (n := 16) (by decide +kernel)

private theorem chains192 : Holds chain 192 208 :=
  checked (s := 192) (n := 16) (by decide +kernel)

private theorem chains208 : Holds chain 208 224 :=
  checked (s := 208) (n := 16) (by decide +kernel)

private theorem chains224 : Holds chain 224 240 :=
  checked (s := 224) (n := 16) (by decide +kernel)

private theorem chains240 : Holds chain 240 256 :=
  checked (s := 240) (n := 16) (by decide +kernel)

private theorem chains256 : Holds chain 256 272 :=
  checked (s := 256) (n := 16) (by decide +kernel)

private theorem chains272 : Holds chain 272 288 :=
  checked (s := 272) (n := 16) (by decide +kernel)

private theorem chains288 : Holds chain 288 304 :=
  checked (s := 288) (n := 16) (by decide +kernel)

private theorem chains304 : Holds chain 304 320 :=
  checked (s := 304) (n := 16) (by decide +kernel)

private theorem chains320 : Holds chain 320 336 :=
  checked (s := 320) (n := 16) (by decide +kernel)

private theorem chains336 : Holds chain 336 352 :=
  checked (s := 336) (n := 16) (by decide +kernel)

private theorem chains352 : Holds chain 352 368 :=
  checked (s := 352) (n := 16) (by decide +kernel)

private theorem chains368 : Holds chain 368 384 :=
  checked (s := 368) (n := 16) (by decide +kernel)

private theorem chains384 : Holds chain 384 400 :=
  checked (s := 384) (n := 16) (by decide +kernel)

private theorem chains400 : Holds chain 400 416 :=
  checked (s := 400) (n := 16) (by decide +kernel)

private theorem chains416 : Holds chain 416 432 :=
  checked (s := 416) (n := 16) (by decide +kernel)

private theorem chains432 : Holds chain 432 448 :=
  checked (s := 432) (n := 16) (by decide +kernel)

private theorem chains448 : Holds chain 448 464 :=
  checked (s := 448) (n := 16) (by decide +kernel)

private theorem chains464 : Holds chain 464 480 :=
  checked (s := 464) (n := 16) (by decide +kernel)

private theorem chains480 : Holds chain 480 496 :=
  checked (s := 480) (n := 16) (by decide +kernel)

private theorem chains496 : Holds chain 496 512 :=
  checked (s := 496) (n := 16) (by decide +kernel)

private theorem chains512 : Holds chain 512 528 :=
  checked (s := 512) (n := 16) (by decide +kernel)

private theorem chains528 : Holds chain 528 544 :=
  checked (s := 528) (n := 16) (by decide +kernel)

private theorem chains544 : Holds chain 544 560 :=
  checked (s := 544) (n := 16) (by decide +kernel)

private theorem chains560 : Holds chain 560 576 :=
  checked (s := 560) (n := 16) (by decide +kernel)

private theorem chains576 : Holds chain 576 592 :=
  checked (s := 576) (n := 16) (by decide +kernel)

private theorem chains592 : Holds chain 592 608 :=
  checked (s := 592) (n := 16) (by decide +kernel)

private theorem chains608 : Holds chain 608 624 :=
  checked (s := 608) (n := 16) (by decide +kernel)

private theorem chains624 : Holds chain 624 640 :=
  checked (s := 624) (n := 16) (by decide +kernel)

private theorem chains640 : Holds chain 640 656 :=
  checked (s := 640) (n := 16) (by decide +kernel)

private theorem chains656 : Holds chain 656 672 :=
  checked (s := 656) (n := 16) (by decide +kernel)

private theorem chains672 : Holds chain 672 688 :=
  checked (s := 672) (n := 16) (by decide +kernel)

private theorem chains688 : Holds chain 688 704 :=
  checked (s := 688) (n := 16) (by decide +kernel)

private theorem chains704 : Holds chain 704 720 :=
  checked (s := 704) (n := 16) (by decide +kernel)

private theorem chains720 : Holds chain 720 736 :=
  checked (s := 720) (n := 16) (by decide +kernel)

private theorem chains736 : Holds chain 736 752 :=
  checked (s := 736) (n := 16) (by decide +kernel)

private theorem chains752 : Holds chain 752 768 :=
  checked (s := 752) (n := 16) (by decide +kernel)

private theorem chains768 : Holds chain 768 784 :=
  checked (s := 768) (n := 16) (by decide +kernel)

private theorem chains784 : Holds chain 784 800 :=
  checked (s := 784) (n := 16) (by decide +kernel)

private theorem chains800 : Holds chain 800 816 :=
  checked (s := 800) (n := 16) (by decide +kernel)

private theorem chains816 : Holds chain 816 832 :=
  checked (s := 816) (n := 16) (by decide +kernel)

private theorem chains832 : Holds chain 832 848 :=
  checked (s := 832) (n := 16) (by decide +kernel)

private theorem chains848 : Holds chain 848 864 :=
  checked (s := 848) (n := 16) (by decide +kernel)

private theorem chains864 : Holds chain 864 880 :=
  checked (s := 864) (n := 16) (by decide +kernel)

private theorem chains880 : Holds chain 880 896 :=
  checked (s := 880) (n := 16) (by decide +kernel)

private theorem chains896 : Holds chain 896 912 :=
  checked (s := 896) (n := 16) (by decide +kernel)

private theorem chains912 : Holds chain 912 928 :=
  checked (s := 912) (n := 16) (by decide +kernel)

private theorem chains928 : Holds chain 928 944 :=
  checked (s := 928) (n := 16) (by decide +kernel)

private theorem chains944 : Holds chain 944 960 :=
  checked (s := 944) (n := 16) (by decide +kernel)

private theorem chains960 : Holds chain 960 976 :=
  checked (s := 960) (n := 16) (by decide +kernel)

private theorem chains976 : Holds chain 976 992 :=
  checked (s := 976) (n := 16) (by decide +kernel)

private theorem chains992 : Holds chain 992 1008 :=
  checked (s := 992) (n := 16) (by decide +kernel)

private theorem chains1008 : Holds chain 1008 1024 :=
  checked (s := 1008) (n := 16) (by decide +kernel)

private theorem chains1024 : Holds chain 1024 1040 :=
  checked (s := 1024) (n := 16) (by decide +kernel)

private theorem chains1040 : Holds chain 1040 1056 :=
  checked (s := 1040) (n := 16) (by decide +kernel)

private theorem chains1056 : Holds chain 1056 1072 :=
  checked (s := 1056) (n := 16) (by decide +kernel)

private theorem chains1072 : Holds chain 1072 1088 :=
  checked (s := 1072) (n := 16) (by decide +kernel)

private theorem chains1088 : Holds chain 1088 1104 :=
  checked (s := 1088) (n := 16) (by decide +kernel)

private theorem chains1104 : Holds chain 1104 1120 :=
  checked (s := 1104) (n := 16) (by decide +kernel)

private theorem chains1120 : Holds chain 1120 1136 :=
  checked (s := 1120) (n := 16) (by decide +kernel)

private theorem chains1136 : Holds chain 1136 1152 :=
  checked (s := 1136) (n := 16) (by decide +kernel)

private theorem chains1152 : Holds chain 1152 1168 :=
  checked (s := 1152) (n := 16) (by decide +kernel)

private theorem chains1168 : Holds chain 1168 1184 :=
  checked (s := 1168) (n := 16) (by decide +kernel)

private theorem chains1184 : Holds chain 1184 1200 :=
  checked (s := 1184) (n := 16) (by decide +kernel)

private theorem chains1200 : Holds chain 1200 1216 :=
  checked (s := 1200) (n := 16) (by decide +kernel)

private theorem chains1216 : Holds chain 1216 1232 :=
  checked (s := 1216) (n := 16) (by decide +kernel)

private theorem chains1232 : Holds chain 1232 1248 :=
  checked (s := 1232) (n := 16) (by decide +kernel)

private theorem chains1248 : Holds chain 1248 1250 :=
  checked (s := 1248) (n := 2) (by decide +kernel)

theorem chains_all : Holds chain 0 1250 :=
  (join (join (join (join (join (join chains0 chains16) (join chains32 chains48)) (join (join chains64 chains80) (join chains96 (join chains112 chains128)))) (join (join (join chains144 chains160) (join chains176 (join chains192 chains208))) (join (join chains224 chains240) (join chains256 (join chains272 chains288))))) (join (join (join (join chains304 chains320) (join chains336 (join chains352 chains368))) (join (join chains384 chains400) (join chains416 (join chains432 chains448)))) (join (join (join chains464 chains480) (join chains496 (join chains512 chains528))) (join (join chains544 chains560) (join chains576 (join chains592 chains608)))))) (join (join (join (join (join chains624 chains640) (join chains656 (join chains672 chains688))) (join (join chains704 chains720) (join chains736 (join chains752 chains768)))) (join (join (join chains784 chains800) (join chains816 (join chains832 chains848))) (join (join chains864 chains880) (join chains896 (join chains912 chains928))))) (join (join (join (join chains944 chains960) (join chains976 (join chains992 chains1008))) (join (join chains1024 chains1040) (join chains1056 (join chains1072 chains1088)))) (join (join (join chains1104 chains1120) (join chains1136 (join chains1152 chains1168))) (join (join chains1184 chains1200) (join chains1216 (join chains1232 chains1248)))))))

theorem seed_eq {b : ℕ} (hb : b ≤ 1250) : seed b = point (b*32) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h := chains_all b (Nat.zero_le _) (by omega)
    simp only [chain, decide_eq_true_eq] at h
    rw [← h, ih (by omega), iter_point, Nat.succ_mul]

theorem fast_eq {k : ℕ} (hk : k ≤ 40000) : fast k = point k := by
  rw [fast, seed_eq (by omega), iter_point]
  congr 1
  omega

end OMA.CompassFast
end

section
namespace OMA.CompassFast

open OMA.CompassGrid OMA.CompassCheck

private def packedBlock0 (i : ℕ) : ℕ :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 24683974510301075358081270771264710094846651923717539371583291392 else 51013654463570332314357425406698641046332601429952609853037101072) else (if i < 3 then 77343334416839589270633580042132571997818550936187680334490910752 else 103673014370108846226909734677566502949304500442422750815944720432)) else (if i < 6 then (if i < 5 then 130002694323378103183185889313000433900790449948657821297398530112 else 156332374276647360139462043948434364852276399454892891778852339792) else (if i < 7 then 182662054229916617095738198583868295803762348961127962260306149472 else 208991734183185874052014353219302226755248298467363032741759959152))) else (if i < 12 then (if i < 10 then (if i < 9 then 235321414136455131008290507854736157706734247973598103223213768832 else 261651094089724387964566662490170088658220197479833173704667578512) else (if i < 11 then 287980774042993644920842817125604019609706146986068244186121388192 else 314310453996262901877118971761037950561192096492303314667575197872)) else (if i < 14 then (if i < 13 then 340640133949532158833395126396471881512678045998538385149029007552 else 366969813902801415789671281031905812464163995504773455630482817232) else (if i < 15 then 393299493856070672745947435667339743415649945011008526111936626912 else 419629173809339929702223590302773674367135894517243596593390436592)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 445958853762609186658499744938207605318621844023478667074844246272 else 472288533715878443614775899573641536270107793529713737556298055952) else (if i < 19 then 498618213669147700571052054209075467221593743035948808037751865632 else 524947893622416957527328208844509398173079692542183878519205675312)) else (if i < 22 then (if i < 21 then 551277573575686214483604363479943329124565642048418949000659484992 else 577607253528955471439880518115377260076051591554654019482113294672) else (if i < 23 then 603936933482224728396156672750811191027537541060889089963567104352 else 630266613435493985352432827386245121979023490567124160445020914032))) else (if i < 28 then (if i < 26 then (if i < 25 then 656596293388763242308708982021679052930509440073359230926474723712 else 682925973342032499264985136657112983881995389579594301407928533392) else (if i < 27 then 709255653295301756221261291292546914833481339085829371889382343072 else 735585333248571013177537445927980845784967288592064442370836152752)) else (if i < 30 then (if i < 29 then 761915013201840270133813600563414776736453238098299512852289962432 else 788244693155109527090089755198848707687939187604534583333743772112) else (if i < 31 then 814574373108378784046365909834282638639425137110769653815197581792 else 840904053061648041002642064469716569590911086617004724296651391472)))))

private def packedBlock1 (i : ℕ) : ℕ :=
  (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 867233733014917297958918219105150500542397036123239794778105201152 else 893563412968186554915194373740584431493882985629474865259559010832) else (if i < 35 then 919893092921455811871470528376018362445368935135709935741012820512 else 946222772874725068827746683011452293396854884641945006222466630192)) else (if i < 38 then (if i < 37 then 972552452827994325784022837646886224348340834148180076703920439872 else 998882132781263582740298992282320155299826783654415147185374249552) else (if i < 39 then 1025211812734532839696575146917754086251312733160650217666828059232 else 1051541492687802096652851301553188017202798682666885288148281868912))) else (if i < 44 then (if i < 42 then (if i < 41 then 1077871172641071353609127456188621948154284632173120358629735678592 else 1104200852594340610565403610824055879105770581679355429111189488272) else (if i < 43 then 1130530532547609867521679765459489810057256531185590499592643297952 else 1156860212500879124477955920094923741008742480691825570074097107632)) else (if i < 46 then (if i < 45 then 1183189892454148381434232074730357671960228430198060640555550917312 else 1209519572407417638390508229365791602911714379704295711037004726992) else (if i < 47 then 1235849252360686895346784384001225533863200329210530781518458536672 else 1262178932313956152303060538636659464814686278716765851999912346352)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 1288508612267225409259336693272093395766172228223000922481366156032 else 1314838292220494666215612847907527326717658177729235992962819965712) else (if i < 51 then 1341167972173763923171889002542961257669144127235471063444273775392 else 1367497652127033180128165157178395188620630076741706133925727585072)) else (if i < 54 then (if i < 53 then 1393827332080302437084441311813829119572116026247941204407181394752 else 1420157012033571694040717466449263050523601975754176274888635204432) else (if i < 55 then 1446486691986840950996993621084696981475087925260411345370089014112 else 1472816371940110207953269775720130912426573874766646415851542823792))) else (if i < 60 then (if i < 58 then (if i < 57 then 1499146051893379464909545930355564843378059824272881486332996633472 else 1525475731846648721865822084990998774329545773779116556814450443152) else (if i < 59 then 1551805411799917978822098239626432705281031723285351627295904252832 else 1578135091753187235778374394261866636232517672791586697777358062512)) else (if i < 62 then (if i < 61 then 1604464771706456492734650548897300567184003622297821768258811872192 else 1630794451659725749690926703532734498135489571804056838740265681872) else (if i < 63 then 1657124131612995006647202858168168429086975521310291909221719491552 else 1683453811566264263603479012803602360038461470816526979703173301232)))))

private def packedBlock2 (i : ℕ) : ℕ :=
  (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 1709783491519533520559755167439036290989947420322762050184627110912 else 1736113171472802777516031322074470221941433369828997120666080920592) else (if i < 67 then 1762442851426072034472307476709904152892919319335232191147534730272 else 1788772531379341291428583631345338083844405268841467261628988539952)) else (if i < 70 then (if i < 69 then 1815102211332610548384859785980772014795891218347702332110442349632 else 1841431891285879805341135940616205945747377167853937402591896159312) else (if i < 71 then 1867761571239149062297412095251639876698863117360172473073349968992 else 1894091251192418319253688249887073807650349066866407543554803778672))) else (if i < 76 then (if i < 74 then (if i < 73 then 1920420931145687576209964404522507738601835016372642614036257588352 else 1946750611098956833166240559157941669553320965878877684517711398032) else (if i < 75 then 1973080291052226090122516713793375600504806915385112754999165207712 else 1999409971005495347078792868428809531456292864891347825480619017392)) else (if i < 78 then (if i < 77 then 2025739650958764604035069023064243462407778814397582895962072827072 else 2052069330912033860991345177699677393359264763903817966443526636752) else (if i < 79 then 2078399010865303117947621332335111324310750713410053036924980446432 else 2104728690818572374903897486970545255262236662916288107406434256112)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 2131058370771841631860173641605979186213722612422523177887888065792 else 2157388050725110888816449796241413117165208561928758248369341875472) else (if i < 83 then 2183717730678380145772725950876847048116694511434993318850795685152 else 2210047410631649402729002105512280979068180460941228389332249494832)) else (if i < 86 then (if i < 85 then 2236377090584918659685278260147714910019666410447463459813703304512 else 2262706770538187916641554414783148840971152359953698530295157114192) else (if i < 87 then 2289036450491457173597830569418582771922638309459933600776610923872 else 2315366130444726430554106724054016702874124258966168671258064733552))) else (if i < 92 then (if i < 90 then (if i < 89 then 2341695810397995687510382878689450633825610208472403741739518543232 else 2368025490351264944466659033324884564777096157978638812220972352912) else (if i < 91 then 2394355170304534201422935187960318495728582107484873882702426162592 else 2420684850257803458379211342595752426680068056991108953183879972272)) else (if i < 94 then (if i < 93 then 2447014530211072715335487497231186357631554006497344023665333781952 else 2473344210164341972291763651866620288583039956003579094146787591632) else (if i < 95 then 2499673890117611229248039806502054219534525905509814164628241401312 else 2526003570070880486204315961137488150486011855016049235109695210992)))))

private def packedBlock3 (i : ℕ) : ℕ :=
  (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 2552333250024149743160592115772922081437497804522284305591149020672 else 2578662929977419000116868270408356012388983754028519376072602830352) else (if i < 99 then 2604992609930688257073144425043789943340469703534754446554056640032 else 2631322289883957514029420579679223874291955653040989517035510449712)) else (if i < 102 then (if i < 101 then 2657651969837226770985696734314657805243441602547224587516964259392 else 2683981649790496027941972888950091736194927552053459657998418069072) else (if i < 103 then 2710311329743765284898249043585525667146413501559694728479871878752 else 2736641009697034541854525198220959598097899451065929798961325688432))) else (if i < 108 then (if i < 106 then (if i < 105 then 2762970689650303798810801352856393529049385400572164869442779498112 else 2789300369603573055767077507491827460000871350078399939924233307792) else (if i < 107 then 2815630049556842312723353662127261390952357299584635010405687117472 else 2841959729510111569679629816762695321903843249090870080887140927152)) else (if i < 110 then (if i < 109 then 2868289409463380826635905971398129252855329198597105151368594736832 else 2894619089416650083592182126033563183806815148103340221850048546512) else (if i < 111 then 2920948769369919340548458280668997114758301097609575292331502356192 else 2947278449323188597504734435304431045709787047115810362812956165872)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 2973608129276457854461010589939864976661272996622045433294409975552 else 2999937809229727111417286744575298907612758946128280503775863785232) else (if i < 115 then 3026267489182996368373562899210732838564244895634515574257317594912 else 3052597169136265625329839053846166769515730845140750644738771404592)) else (if i < 118 then (if i < 117 then 3078926849089534882286115208481600700467216794646985715220225214272 else 3105256529042804139242391363117034631418702744153220785701679023952) else (if i < 119 then 3131586208996073396198667517752468562370188693659455856183132833632 else 3157915888949342653154943672387902493321674643165690926664586643312))) else (if i < 124 then (if i < 122 then (if i < 121 then 3184245568902611910111219827023336424273160592671925997146040452992 else 3210575248855881167067495981658770355224646542178161067627494262672) else (if i < 123 then 3236904928809150424023772136294204286176132491684396138108948072352 else 3263234608762419680980048290929638217127618441190631208590401882032)) else (if i < 126 then (if i < 125 then 3289564288715688937936324445565072148079104390696866279071855691712 else 3315893968668958194892600600200506079030590340203101349553309501392) else (if i < 127 then 3342223648622227451848876754835940009982076289709336420034763311072 else 3368553328575496708805152909471373940933562239215571490516217120752)))))

private def packedBlock4 (i : ℕ) : ℕ :=
  (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 3394883008528765965761429064106807871885048188721806560997670930432 else 3421212688482035222717705218742241802836534138228041631479124740112) else (if i < 131 then 3447542368435304479673981373377675733788020087734276701960578549792 else 3473872048388573736630257528013109664739506037240511772442032359472)) else (if i < 134 then (if i < 133 then 3500201728341842993586533682648543595690991986746746842923486169152 else 3526531408295112250542809837283977526642477936252981913404939978832) else (if i < 135 then 3552861088248381507499085991919411457593963885759216983886393788512 else 3579190768201650764455362146554845388545449835265452054367847598192))) else (if i < 140 then (if i < 138 then (if i < 137 then 3605520448154920021411638301190279319496935784771687124849301407872 else 3631850128108189278367914455825713250448421734277922195330755217552) else (if i < 139 then 3658179808061458535324190610461147181399907683784157265812209027232 else 3684509488014727792280466765096581112351393633290392336293662836912)) else (if i < 142 then (if i < 141 then 3710839167967997049236742919732015043302879582796627406775116646592 else 3737168847921266306193019074367448974254365532302862477256570456272) else (if i < 143 then 3763498527874535563149295229002882905205851481809097547738024265952 else 3789828207827804820105571383638316836157337431315332618219478075632)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 3816157887781074077061847538273750767108823380821567688700931885312 else 3842487567734343334018123692909184698060309330327802759182385694992) else (if i < 147 then 3868817247687612590974399847544618629011795279834037829663839504672 else 3895146927640881847930676002180052559963281229340272900145293314352)) else (if i < 150 then (if i < 149 then 3921476607594151104886952156815486490914767178846507970626747124032 else 3947806287547420361843228311450920421866253128352743041108200933712) else (if i < 151 then 3974135967500689618799504466086354352817739077858978111589654743392 else 4000465647453958875755780620721788283769225027365213182071108553072))) else (if i < 156 then (if i < 154 then (if i < 153 then 4026795327407228132712056775357222214720710976871448252552562362752 else 4053125007360497389668332929992656145672196926377683323034016172432) else (if i < 155 then 4079454687313766646624609084628090076623682875883918393515469982112 else 4105784367267035903580885239263524007575168825390153463996923791792)) else (if i < 158 then (if i < 157 then 4132114047220305160537161393898957938526654774896388534478377601472 else 4158443727173574417493437548534391869478140724402623604959831411152) else (if i < 159 then 4184773407126843674449713703169825800429626673908858675441285220832 else 4211103087080112931405989857805259731381112623415093745922739030512)))))

private def packedBlock5 (i : ℕ) : ℕ :=
  (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 4237432767033382188362266012440693662332598572921328816404192840192 else 4263762446986651445318542167076127593284084522427563886885646649872) else (if i < 163 then 4290092126939920702274818321711561524235570471933798957367100459552 else 4316421806893189959231094476346995455187056421440034027848554269232)) else (if i < 166 then (if i < 165 then 4342751486846459216187370630982429386138542370946269098330008078912 else 4369081166799728473143646785617863317090028320452504168811461888592) else (if i < 167 then 4395410846752997730099922940253297248041514269958739239292915698272 else 4421740526706266987056199094888731178993000219464974309774369507952))) else (if i < 172 then (if i < 170 then (if i < 169 then 4448070206659536244012475249524165109944486168971209380255823317632 else 4474399886612805500968751404159599040895972118477444450737277127312) else (if i < 171 then 4500729566566074757925027558795032971847458067983679521218730936992 else 4527059246519344014881303713430466902798944017489914591700184746672)) else (if i < 174 then (if i < 173 then 4553388926472613271837579868065900833750429966996149662181638556352 else 4579718606425882528793856022701334764701915916502384732663092366032) else (if i < 175 then 4606048286379151785750132177336768695653401866008619803144546175712 else 4632377966332421042706408331972202626604887815514854873625999985392)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 4658707646285690299662684486607636557556373765021089944107453795072 else 4685037326238959556618960641243070488507859714527325014588907604752) else (if i < 179 then 4711367006192228813575236795878504419459345664033560085070361414432 else 4737696686145498070531512950513938350410831613539795155551815224112)) else (if i < 182 then (if i < 181 then 4764026366098767327487789105149372281362317563046030226033269033792 else 4790356046052036584444065259784806212313803512552265296514722843472) else (if i < 183 then 4816685726005305841400341414420240143265289462058500366996176653152 else 4843015405958575098356617569055674074216775411564735437477630462832))) else (if i < 188 then (if i < 186 then (if i < 185 then 4869345085911844355312893723691108005168261361070970507959084272512 else 4895674765865113612269169878326541936119747310577205578440538082192) else (if i < 187 then 4922004445818382869225446032961975867071233260083440648921991891872 else 4948334125771652126181722187597409798022719209589675719403445701552)) else (if i < 190 then (if i < 189 then 4974663805724921383137998342232843728974205159095910789884899511232 else 5000993485678190640094274496868277659925691108602145860366353320912) else (if i < 191 then 5027323165631459897050550651503711590877177058108380930847807130592 else 5053652845584729154006826806139145521828663007614616001329260940272)))))

private def packedBlock6 (i : ℕ) : ℕ :=
  (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 5079982525537998410963102960774579452780148957120851071810714749952 else 5106312205491267667919379115410013383731634906627086142292168559632) else (if i < 195 then 5132641885444536924875655270045447314683120856133321212773622369312 else 5158971565397806181831931424680881245634606805639556283255076178992)) else (if i < 198 then (if i < 197 then 5185301245351075438788207579316315176586092755145791353736529988672 else 5211630925304344695744483733951749107537578704652026424217983798352) else (if i < 199 then 5237960605257613952700759888587183038489064654158261494699437608032 else 5264290285210883209657036043222616969440550603664496565180891417712))) else (if i < 204 then (if i < 202 then (if i < 201 then 5290619965164152466613312197858050900392036553170731635662345227392 else 5316949645117421723569588352493484831343522502676966706143799037072) else (if i < 203 then 5343279325070690980525864507128918762295008452183201776625252846752 else 5369609005023960237482140661764352693246494401689436847106706656432)) else (if i < 206 then (if i < 205 then 5395938684977229494438416816399786624197980351195671917588160466112 else 5422268364930498751394692971035220555149466300701906988069614275792) else (if i < 207 then 5448598044883768008350969125670654486100952250208142058551068085472 else 5474927724837037265307245280306088417052438199714377129032521895152)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 5501257404790306522263521434941522348003924149220612199513975704832 else 5527587084743575779219797589576956278955410098726847269995429514512) else (if i < 211 then 5553916764696845036176073744212390209906896048233082340476883324192 else 5580246444650114293132349898847824140858381997739317410958337133872)) else (if i < 214 then (if i < 213 then 5606576124603383550088626053483258071809867947245552481439790943552 else 5632905804556652807044902208118692002761353896751787551921244753232) else (if i < 215 then 5659235484509922064001178362754125933712839846258022622402698562912 else 5685565164463191320957454517389559864664325795764257692884152372592))) else (if i < 220 then (if i < 218 then (if i < 217 then 5711894844416460577913730672024993795615811745270492763365606182272 else 5738224524369729834870006826660427726567297694776727833847059991952) else (if i < 219 then 5764554204322999091826282981295861657518783644282962904328513801632 else 5790883884276268348782559135931295588470269593789197974809967611312)) else (if i < 222 then (if i < 221 then 5817213564229537605738835290566729519421755543295433045291421420992 else 5843543244182806862695111445202163450373241492801668115772875230672) else (if i < 223 then 5869872924136076119651387599837597381324727442307903186254329040352 else 5896202604089345376607663754473031312276213391814138256735782850032)))))

private def packedBlock7 (i : ℕ) : ℕ :=
  (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 5922532284042614633563939909108465243227699341320373327217236659712 else 5948861963995883890520216063743899174179185290826608397698690469392) else (if i < 227 then 5975191643949153147476492218379333105130671240332843468180144279072 else 6001521323902422404432768373014767036082157189839078538661598088752)) else (if i < 230 then (if i < 229 then 6027851003855691661389044527650200967033643139345313609143051898432 else 6054180683808960918345320682285634897985129088851548679624505708112) else (if i < 231 then 6080510363762230175301596836921068828936615038357783750105959517792 else 6106840043715499432257872991556502759888100987864018820587413327472))) else (if i < 236 then (if i < 234 then (if i < 233 then 6133169723668768689214149146191936690839586937370253891068867137152 else 6159499403622037946170425300827370621791072886876488961550320946832) else (if i < 235 then 6185829083575307203126701455462804552742558836382724032031774756512 else 6212158763528576460082977610098238483694044785888959102513228566192)) else (if i < 238 then (if i < 237 then 6238488443481845717039253764733672414645530735395194172994682375872 else 6264818123435114973995529919369106345597016684901429243476136185552) else (if i < 239 then 6291147803388384230951806074004540276548502634407664313957589995232 else 6317477483341653487908082228639974207499988583913899384439043804912)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 6343807163294922744864358383275408138451474533420134454920497614592 else 6370136843248192001820634537910842069402960482926369525401951424272) else (if i < 243 then 6396466523201461258776910692546276000354446432432604595883405233952 else 6422796203154730515733186847181709931305932381938839666364859043632)) else (if i < 246 then (if i < 245 then 6449125883107999772689463001817143862257418331445074736846312853312 else 6475455563061269029645739156452577793208904280951309807327766662992) else (if i < 247 then 6501785243014538286602015311088011724160390230457544877809220472672 else 6528114922967807543558291465723445655111876179963779948290674282352))) else (if i < 252 then (if i < 250 then (if i < 249 then 6554444602921076800514567620358879586063362129470015018772128092032 else 6580774282874346057470843774994313517014848078976250089253581901712) else (if i < 251 then 6607103962827615314427119929629747447966334028482485159735035711392 else 6633433642780884571383396084265181378917819977988720230216489521072)) else (if i < 254 then (if i < 253 then 6659763322734153828339672238900615309869305927494955300697943330752 else 6686093002687423085295948393536049240820791877001190371179397140432) else (if i < 255 then 6712422682640692342252224548171483171772277826507425441660850950112 else 6738752362593961599208500702806917102723763776013660512142304759792)))))

private def packedBlock8 (i : ℕ) : ℕ :=
  (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 6765082042547230856164776857442351033675249725519895582623758569472 else 6791411722500500113121053012077784964626735675026130653105212379152) else (if i < 259 then 6817741402453769370077329166713218895578221624532365723586666188832 else 6844071082407038627033605321348652826529707574038600794068119998512)) else (if i < 262 then (if i < 261 then 6870400762360307883989881475984086757481193523544835864549573808192 else 6896730442313577140946157630619520688432679473051070935031027617872) else (if i < 263 then 6923060122266846397902433785254954619384165422557306005512481427552 else 6949389802220115654858709939890388550335651372063541075993935237232))) else (if i < 268 then (if i < 266 then (if i < 265 then 6975719482173384911814986094525822481287137321569776146475389046912 else 7002049162126654168771262249161256412238623271076011216956842856592) else (if i < 267 then 7028378842079923425727538403796690343190109220582246287438296666272 else 7054708522033192682683814558432124274141595170088481357919750475952)) else (if i < 270 then (if i < 269 then 7081038201986461939640090713067558205093081119594716428401204285632 else 7107367881939731196596366867702992136044567069100951498882658095312) else (if i < 271 then 7133697561893000453552643022338426066996053018607186569364111904992 else 7160027241846269710508919176973859997947538968113421639845565714672)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 7186356921799538967465195331609293928899024917619656710327019524352 else 7212686601752808224421471486244727859850510867125891780808473334032) else (if i < 275 then 7239016281706077481377747640880161790801996816632126851289927143712 else 7265345961659346738334023795515595721753482766138361921771380953392)) else (if i < 278 then (if i < 277 then 7291675641612615995290299950151029652704968715644596992252834763072 else 7318005321565885252246576104786463583656454665150832062734288572752) else (if i < 279 then 7344335001519154509202852259421897514607940614657067133215742382432 else 7370664681472423766159128414057331445559426564163302203697196192112))) else (if i < 284 then (if i < 282 then (if i < 281 then 7396994361425693023115404568692765376510912513669537274178650001792 else 7423324041378962280071680723328199307462398463175772344660103811472) else (if i < 283 then 7449653721332231537027956877963633238413884412682007415141557621152 else 7475983401285500793984233032599067169365370362188242485623011430832)) else (if i < 286 then (if i < 285 then 7502313081238770050940509187234501100316856311694477556104465240512 else 7528642761192039307896785341869935031268342261200712626585919050192) else (if i < 287 then 7554972441145308564853061496505368962219828210706947697067372859872 else 7581302121098577821809337651140802893171314160213182767548826669552)))))

private def packedBlock9 (i : ℕ) : ℕ :=
  (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 7607631801051847078765613805776236824122800109719417838030280479232 else 7633961481005116335721889960411670755074286059225652908511734288912) else (if i < 291 then 7660291160958385592678166115047104686025772008731887978993188098592 else 7686620840911654849634442269682538616977257958238123049474641908272)) else (if i < 294 then (if i < 293 then 7712950520864924106590718424317972547928743907744358119956095717952 else 7739280200818193363546994578953406478880229857250593190437549527632) else (if i < 295 then 7765609880771462620503270733588840409831715806756828260919003337312 else 7791939560724731877459546888224274340783201756263063331400457146992))) else (if i < 300 then (if i < 298 then (if i < 297 then 7818269240678001134415823042859708271734687705769298401881910956672 else 7844598920631270391372099197495142202686173655275533472363364766352) else (if i < 299 then 7870928600584539648328375352130576133637659604781768542844818576032 else 7897258280537808905284651506766010064589145554288003613326272385712)) else (if i < 302 then (if i < 301 then 7923587960491078162240927661401443995540631503794238683807726195392 else 7951563245441426747756971075701592546859653331093778579043535573712) else (if i < 303 then 7977892925394696004713247230337026478128071274650848516675724677857 else 8004222605347965261669523384972460409079557224157083587157178487537)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 8030552285301234518625799539607894340031043173663318657638632297217 else 8056881965254503775582075694243328270982529123169553728120086106897) else (if i < 307 then 8083211645207773032538351848878762201934015072675788798601539916577 else 8109541325161042289494628003514196132885501022182023869082993726257)) else (if i < 310 then (if i < 309 then 8135871005114311546450904158149630063836986971688258939564447535937 else 8162200685067580803407180312785063994788472921194494010045901345617) else (if i < 311 then 8188530365020850060363456467420497925739958870700729080527355155297 else 8214860044974119317319732622055931856691444820206964151008808964977))) else (if i < 316 then (if i < 314 then (if i < 313 then 8241189724927388574276008776691365787642930769713199221490262774657 else 8267519404880657831232284931326799718594416719219434291971716584337) else (if i < 315 then 8293849084833927088188561085962233649545902668725669362453170394017 else 8320178764787196345144837240597667580497388618231904432934624203697)) else (if i < 318 then (if i < 317 then 8346508444740465602101113395233101511448874567738139503416078013377 else 8372838124693734859057389549868535442400360517244374573897531823057) else (if i < 319 then 8399167804647004116013665704503969373351846466750609644378985632737 else 8425497484600273372969941859139403304303332416256844714860439442417)))))

private def packedBlock10 (i : ℕ) : ℕ :=
  (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 8451827164553542629926218013774837235254818365763079785341893252097 else 8478156844506811886882494168410271166206304315269314855823347061777) else (if i < 323 then 8504486524460081143838770323045705097157790264775549926304800871457 else 8530816204413350400795046477681139028109276214281784996786254681137)) else (if i < 326 then (if i < 325 then 8557145884366619657751322632316572959060762163788020067267708490817 else 8583475564319888914707598786952006890012248113294255137749162300497) else (if i < 327 then 8609805244273158171663874941587440820963734062800490208230616110177 else 8636134924226427428620151096222874751915220012306725278712069919857))) else (if i < 332 then (if i < 330 then (if i < 329 then 8662464604179696685576427250858308682866705961812960349193523729537 else 8688794284132965942532703405493742613818191911319195419674977539217) else (if i < 331 then 8715123964086235199488979560129176544769677860825430490156431348897 else 8741453644039504456445255714764610475721163810331665560637885158577)) else (if i < 334 then (if i < 333 then 8767783323992773713401531869400044406672649759837900631119338968257 else 8794113003946042970357808024035478337624135709344135701600792777937) else (if i < 335 then 8820442683899312227314084178670912268575621658850370772082246587617 else 8846772363852581484270360333306346199527107608356605842563700397297)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 8873102043805850741226636487941780130478593557862840913045154206977 else 8899431723759119998182912642577214061430079507369075983526608016657) else (if i < 339 then 8925761403712389255139188797212647992381565456875311054008061826337 else 8952091083665658512095464951848081923333051406381546124489515636017)) else (if i < 342 then (if i < 341 then 8978420763618927769051741106483515854284537355887781194970969445697 else 9004750443572197026008017261118949785236023305394016265452423255377) else (if i < 343 then 9031080123525466282964293415754383716187509254900251335933877065057 else 9057409803478735539920569570389817647138995204406486406415330874737))) else (if i < 348 then (if i < 346 then (if i < 345 then 9083739483432004796876845725025251578090481153912721476896784684417 else 9110069163385274053833121879660685509041967103418956547378238494097) else (if i < 347 then 9136398843338543310789398034296119439993453052925191617859692303777 else 9162728523291812567745674188931553370944939002431426688341146113457)) else (if i < 350 then (if i < 349 then 9189058203245081824701950343566987301896424951937661758822599923137 else 9215387883198351081658226498202421232847910901443896829304053732817) else (if i < 351 then 9241717563151620338614502652837855163799396850950131899785507542497 else 9268047243104889595570778807473289094750882800456366970266961352177)))))

private def packedBlock11 (i : ℕ) : ℕ :=
  (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 9294376923058158852527054962108723025702368749962602040748415161857 else 9320706603011428109483331116744156956653854699468837111229868971537) else (if i < 355 then 9347036282964697366439607271379590887605340648975072181711322781217 else 9373365962917966623395883426015024818556826598481307252192776590897)) else (if i < 358 then (if i < 357 then 9399695642871235880352159580650458749508312547987542322674230400577 else 9426025322824505137308435735285892680459798497493777393155684210257) else (if i < 359 then 9452355002777774394264711889921326611411284447000012463637138019937 else 9478684682731043651220988044556760542362770396506247534118591829617))) else (if i < 364 then (if i < 362 then (if i < 361 then 9505014362684312908177264199192194473314256346012482604600045639297 else 9531344042637582165133540353827628404265742295518717675081499448977) else (if i < 363 then 9557673722590851422089816508463062335217228245024952745562953258657 else 9584003402544120679046092663098496266168714194531187816044407068337)) else (if i < 366 then (if i < 365 then 9610333082497389936002368817733930197120200144037422886525860878017 else 9636662762450659192958644972369364128071686093543657957007314687697) else (if i < 367 then 9662992442403928449914921127004798059023172043049893027488768497377 else 9689322122357197706871197281640231989974657992556128097970222307057)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 9715651802310466963827473436275665920926143942062363168451676116737 else 9741981482263736220783749590911099851877629891568598238933129926417) else (if i < 371 then 9768311162217005477740025745546533782829115841074833309414583736097 else 9794640842170274734696301900181967713780601790581068379896037545777)) else (if i < 374 then (if i < 373 then 9820970522123543991652578054817401644732087740087303450377491355457 else 9847300202076813248608854209452835575683573689593538520858945165137) else (if i < 375 then 9873629882030082505565130364088269506635059639099773591340398974817 else 9899959561983351762521406518723703437586545588606008661821852784497))) else (if i < 380 then (if i < 378 then (if i < 377 then 9926289241936621019477682673359137368538031538112243732303306594177 else 9952618921889890276433958827994571299489517487618478802784760403857) else (if i < 379 then 9978948601843159533390234982630005230441003437124713873266214213537 else 10005278281796428790346511137265439161392489386630948943747668023217)) else (if i < 382 then (if i < 381 then 10031607961749698047302787291900873092343975336137184014229121832897 else 10057937641702967304259063446536307023295461285643419084710575642577) else (if i < 383 then 10084267321656236561215339601171740954246947235149654155192029452257 else 10110597001609505818171615755807174885198433184655889225673483261937)))))

private def packedBlock12 (i : ℕ) : ℕ :=
  (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 10136926681562775075127891910442608816149919134162124296154937071617 else 10163256361516044332084168065078042747101405083668359366636390881297) else (if i < 387 then 10189586041469313589040444219713476678052891033174594437117844690977 else 10215915721422582845996720374348910609004376982680829507599298500657)) else (if i < 390 then (if i < 389 then 10242245401375852102952996528984344539955862932187064578080752310337 else 10268575081329121359909272683619778470907348881693299648562206120017) else (if i < 391 then 10294904761282390616865548838255212401858834831199534719043659929697 else 10321234441235659873821824992890646332810320780705769789525113739377))) else (if i < 396 then (if i < 394 then (if i < 393 then 10347564121188929130778101147526080263761806730212004860006567549057 else 10373893801142198387734377302161514194713292679718239930488021358737) else (if i < 395 then 10400223481095467644690653456796948125664778629224475000969475168417 else 10426553161048736901646929611432382056616264578730710071450928978097)) else (if i < 398 then (if i < 397 then 10452882841002006158603205766067815987567750528236945141932382787777 else 10479212520955275415559481920703249918519236477743180212413836597457) else (if i < 399 then 10505542200908544672515758075338683849470722427249415282895290407137 else 10531871880861813929472034229974117780422208376755650353376744216817)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 10558201560815083186428310384609551711373694326261885423858198026497 else 10584531240768352443384586539244985642325180275768120494339651836177) else (if i < 403 then 10610860920721621700340862693880419573276666225274355564821105645857 else 10637190600674890957297138848515853504228152174780590635302559455537)) else (if i < 406 then (if i < 405 then 10663520280628160214253415003151287435179638124286825705784013265217 else 10689849960581429471209691157786721366131124073793060776265467074897) else (if i < 407 then 10716179640534698728165967312422155297082610023299295846746920884577 else 10742509320487967985122243467057589228034095972805530917228374694257))) else (if i < 412 then (if i < 410 then (if i < 409 then 10768839000441237242078519621693023158985581922311765987709828503937 else 10795168680394506499034795776328457089937067871818001058191282313617) else (if i < 411 then 10821498360347775755991071930963891020888553821324236128672736123297 else 10847828040301045012947348085599324951840039770830471199154189932977)) else (if i < 414 then (if i < 413 then 10874157720254314269903624240234758882791525720336706269635643742657 else 10900487400207583526859900394870192813743011669842941340117097552337) else (if i < 415 then 10926817080160852783816176549505626744694497619349176410598551362017 else 10953146760114122040772452704141060675645983568855411481080005171697)))))

private def packedBlock13 (i : ℕ) : ℕ :=
  (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 10979476440067391297728728858776494606597469518361646551561458981377 else 11005806120020660554685005013411928537548955467867881622042912791057) else (if i < 419 then 11032135799973929811641281168047362468500441417374116692524366600737 else 11058465479927199068597557322682796399451927366880351763005820410417)) else (if i < 422 then (if i < 421 then 11084795159880468325553833477318230330403413316386586833487274220097 else 11111124839833737582510109631953664261354899265892821903968728029777) else (if i < 423 then 11137454519787006839466385786589098192306385215399056974450181839457 else 11163784199740276096422661941224532123257871164905292044931635649137))) else (if i < 428 then (if i < 426 then (if i < 425 then 11190113879693545353378938095859966054209357114411527115413089458817 else 11216443559646814610335214250495399985160843063917762185894543268497) else (if i < 427 then 11242773239600083867291490405130833916112329013423997256375997078177 else 11269102919553353124247766559766267847063814962930232326857450887857)) else (if i < 430 then (if i < 429 then 11295432599506622381204042714401701778015300912436467397338904697537 else 11321762279459891638160318869037135708966786861942702467820358507217) else (if i < 431 then 11348091959413160895116595023672569639918272811448937538301812316897 else 11374421639366430152072871178308003570869758760955172608783266126577)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 11400751319319699409029147332943437501821244710461407679264719936257 else 11428726604270047994545190747243586053457179187818004924874705115921) else (if i < 435 then 11455056284223317251501466901879019984408684481318017512132718418722 else 11481385964176586508457743056514453915360170430824252582614172228402)) else (if i < 438 then (if i < 437 then 11507715644129855765414019211149887846311656380330487653095626038082 else 11534045324083125022370295365785321777263142329836722723577079847762) else (if i < 439 then 11560375004036394279326571520420755708214628279342957794058533657442 else 11586704683989663536282847675056189639166114228849192864539987467122))) else (if i < 444 then (if i < 442 then (if i < 441 then 11613034363942932793239123829691623570117600178355427935021441276802 else 11639364043896202050195399984327057501069086127861663005502895086482) else (if i < 443 then 11665693723849471307151676138962491432020572077367898075984348896162 else 11692023403802740564107952293597925362972058026874133146465802705842)) else (if i < 446 then (if i < 445 then 11718353083756009821064228448233359293923543976380368216947256515522 else 11744682763709279078020504602868793224875029925886603287428710325202) else (if i < 447 then 11771012443662548334976780757504227155826515875392838357910164134882 else 11797342123615817591933056912139661086778001824899073428391617944562)))))

private def packedBlock14 (i : ℕ) : ℕ :=
  (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 11823671803569086848889333066775095017729487774405308498873071754242 else 11850001483522356105845609221410528948680973723911543569354525563922) else (if i < 451 then 11876331163475625362801885376045962879632459673417778639835979373602 else 11902660843428894619758161530681396810583945622924013710317433183282)) else (if i < 454 then (if i < 453 then 11928990523382163876714437685316830741535431572430248780798886992962 else 11955320203335433133670713839952264672486917521936483851280340802642) else (if i < 455 then 11981649883288702390626989994587698603438403471442718921761794612322 else 12007979563241971647583266149223132534389889420948953992243248422002))) else (if i < 460 then (if i < 458 then (if i < 457 then 12034309243195240904539542303858566465341375370455189062724702231682 else 12060638923148510161495818458494000396292861319961424133206156041362) else (if i < 459 then 12086968603101779418452094613129434327244347269467659203687609851042 else 12113298283055048675408370767764868258195833218973894274169063660722)) else (if i < 462 then (if i < 461 then 12139627963008317932364646922400302189147319168480129344650517470402 else 12165957642961587189320923077035736120098805117986364415131971280082) else (if i < 463 then 12192287322914856446277199231671170051050291067492599485613425089762 else 12218617002868125703233475386306603982001777016998834556094878899442)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 12244946682821394960189751540942037912953262966505069626576332709122 else 12271276362774664217146027695577471843904748916011304697057786518802) else (if i < 467 then 12297606042727933474102303850212905774856234865517539767539240328482 else 12323935722681202731058580004848339705807720815023774838020694138162)) else (if i < 470 then (if i < 469 then 12350265402634471988014856159483773636759206764530009908502147947842 else 12376595082587741244971132314119207567710692714036244978983601757522) else (if i < 471 then 12402924762541010501927408468754641498662178663542480049465055567202 else 12429254442494279758883684623390075429613664613048715119946509376882))) else (if i < 476 then (if i < 474 then (if i < 473 then 12455584122447549015839960778025509360565150562554950190427963186562 else 12481913802400818272796236932660943291516636512061185260909416996242) else (if i < 475 then 12508243482354087529752513087296377222468122461567420331390870805922 else 12534573162307356786708789241931811153419608411073655401872324615602)) else (if i < 478 then (if i < 477 then 12560902842260626043665065396567245084371094360579890472353778425282 else 12587232522213895300621341551202679015322580310086125542835232234962) else (if i < 479 then 12613562202167164557577617705838112946274066259592360613316686044642 else 12639891882120433814533893860473546877225552209098595683798139854322)))))

private def packedBlock15 (i : ℕ) : ℕ :=
  (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 12666221562073703071490170015108980808177038158604830754279593664002 else 12692551242026972328446446169744414739128524108111065824761047473682) else (if i < 483 then 12718880921980241585402722324379848670080010057617300895242501283362 else 12745210601933510842358998479015282601031496007123535965723955093042)) else (if i < 486 then (if i < 485 then 12771540281886780099315274633650716531982981956629771036205408902722 else 12797869961840049356271550788286150462934467906136006106686862712402) else (if i < 487 then 12824199641793318613227826942921584393885953855642241177168316522082 else 12850529321746587870184103097557018324837439805148476247649770331762))) else (if i < 492 then (if i < 490 then (if i < 489 then 12876859001699857127140379252192452255788925754654711318131224141442 else 12903188681653126384096655406827886186740411704160946388612677951122) else (if i < 491 then 12929518361606395641052931561463320117691897653667181459094131760802 else 12957493646556744226568974975763468669327851475017556221480676433587)) else (if i < 494 then (if i < 493 then 12983823326510013483525251130398902600279337424523791291962130243267 else 13010153006463282740481527285034336531230823374030026362443584052947) else (if i < 495 then 13036482686416551997437803439669770462182309323536261432925037862627 else 13062812366369821254394079594305204393133795273042496503406491672307)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 13089142046323090511350355748940638324085281222548731573887945481987 else 13115471726276359768306631903576072255036767172054966644369399291667) else (if i < 499 then 13141801406229629025262908058211506185988253121561201714850853101347 else 13168131086182898282219184212846940116939739071067436785332306911027)) else (if i < 502 then (if i < 501 then 13194460766136167539175460367482374047891225020573671855813760720707 else 13220790446089436796131736522117807978842710970079906926295214530387) else (if i < 503 then 13247120126042706053088012676753241909794196919586141996776668340067 else 13273449805995975310044288831388675840745682869092377067258122149747))) else (if i < 508 then (if i < 506 then (if i < 505 then 13299779485949244567000564986024109771697168818598612137739575959427 else 13326109165902513823956841140659543702648654768104847208221029769107) else (if i < 507 then 13352438845855783080913117295294977633600140717611082278702483578787 else 13378768525809052337869393449930411564551626667117317349183937388467)) else (if i < 510 then (if i < 509 then 13405098205762321594825669604565845495503112616623552419665391198147 else 13431427885715590851781945759201279426454598566129787490146845007827) else (if i < 511 then 13457757565668860108738221913836713357406084515636022560628298817507 else 13484087245622129365694498068472147288357570465142257631109752627187)))))

private def packedBlock16 (i : ℕ) : ℕ :=
  (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then 13510416925575398622650774223107581219309056414648492701591206436867 else 13536746605528667879607050377743015150260542364154727772072660246547) else (if i < 515 then 13563076285481937136563326532378449081212028313660962842554114056227 else 13589405965435206393519602687013883012163514263167197913035567865907)) else (if i < 518 then (if i < 517 then 13615735645388475650475878841649316943115000212673432983517021675587 else 13642065325341744907432154996284750874066486162179668053998475485267) else (if i < 519 then 13668395005295014164388431150920184805017972111685903124479929294947 else 13694724685248283421344707305555618735969458061192138194961383104627))) else (if i < 524 then (if i < 522 then (if i < 521 then 13721054365201552678300983460191052666920944010698373265442836914307 else 13749029549712143141299414584009043948377412696070241915787639333011) else (if i < 523 then 13775359330105170520773303029126635149508383781554983098310835396772 else 13801689010058439777729579183762069080459869731061218168792289206452)) else (if i < 526 then (if i < 525 then 13828018690011709034685855338397503011411355680567453239273743016132 else 13854348369964978291642131493032936942362841630073688309755196825812) else (if i < 527 then 13880678049918247548598407647668370873314327579579923380236650635492 else 13907007729871516805554683802303804804265813529086158450718104445172)))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then 13933337409824786062510959956939238735217299478592393521199558254852 else 13959667089778055319467236111574672666168785428098628591681012064532) else (if i < 531 then 13985996769731324576423512266210106597120271377604863662162465874212 else 14012326449684593833379788420845540528071757327111098732643919683892)) else (if i < 534 then (if i < 533 then 14038656129637863090336064575480974459023243276617333803125373493572 else 14064985809591132347292340730116408389974729226123568873606827303252) else (if i < 535 then 14091315489544401604248616884751842320926215175629803944088281112932 else 14117645169497670861204893039387276251877701125136039014569734922612))) else (if i < 540 then (if i < 538 then (if i < 537 then 14143974849450940118161169194022710182829187074642274085051188732292 else 14170304529404209375117445348658144113780673024148509155532642541972) else (if i < 539 then 14196634209357478632073721503293578044732158973654744226014096351652 else 14222963889310747889029997657929011975683644923160979296495550161332)) else (if i < 542 then (if i < 541 then 14249293569264017145986273812564445906635130872667214366977003971012 else 14277268854214365731502317226864594458271084694017589129363548643797) else (if i < 543 then 14303598534167634988458593381500028389222570643523824199845002453477 else 14329928214120904245414869536135462320174056593030059270326456263157)))))

private def packedBlock17 (i : ℕ) : ℕ :=
  (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then 14356257894074173502371145690770896251125542542536294340807910072837 else 14382587574027442759327421845406330182077028492042529411289363882517) else (if i < 547 then 14408917253980712016283698000041764113028514441548764481770817692197 else 14435246933933981273239974154677198043980000391054999552252271501877)) else (if i < 550 then (if i < 549 then 14461576613887250530196250309312631974931486340561234622733725311557 else 14487906293840519787152526463948065905882972290067469693215179121237) else (if i < 551 then 14514235973793789044108802618583499836834458239573704763696632930917 else 14540565653747058301065078773218933767785944189079939834178086740597))) else (if i < 556 then (if i < 554 then (if i < 553 then 14566895333700327558021354927854367698737430138586174904659540550277 else 14594870618644545787206678273044989751516561481595730666428895175317) else (if i < 555 then 14621200298603945400493674496789950181324869909442784737527539032742 else 14647529978557214657449950651425384112276355858949019808008992842422)) else (if i < 558 then (if i < 557 then 14673859658510483914406226806060818043227841808455254878490446652102 else 14700189338463753171362502960696251974179327757961489948971900461782) else (if i < 559 then 14726519018417022428318779115331685905130813707467725019453354271462 else 14752848698370291685275055269967119836082299656973960089934808081142)))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then 14779178378323560942231331424602553767033785606480195160416261890822 else 14805508058276830199187607579237987697985271555986430230897715700502) else (if i < 563 then 14831837738230099456143883733873421628936757505492665301379169510182 else 14859813023180448041659927148173570180572711326843040063765714166582)) else (if i < 566 then (if i < 565 then 14886142703133717298616203302809004111524197276349275134247167992647 else 14912472383086986555572479457444438042475683225855510204728621802327) else (if i < 567 then 14938802063040255812528755612079871973427169175361745275210075612007 else 14965131742993525069485031766715305904378655124867980345691529421687))) else (if i < 572 then (if i < 570 then (if i < 569 then 14991461422946794326441307921350739835330141074374215416172983231367 else 15017791102900063583397584075986173766281627023880450486654437041047) else (if i < 571 then 15045766387850412168913627490286322317917580845230825249040981713831 else 15072096067803681425869903644921756248869066794737060319522435523512)) else (if i < 574 then (if i < 573 then 15098425747756950682826179799557190179820552744243295390003889333192 else 15124755427710219939782455954192624110772038693749530460485343142872) else (if i < 575 then 15151085107663489196738732108828058041723524643255765530966796952552 else 15179060392613837782254775523128206593042546470555305426202606330872)))))

private def packedBlock18 (i : ℕ) : ℕ :=
  (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then 15205390072567107039211051677763640524310964414112375363834795435017 else 15231719752520376296167327832399074455262450363618610434316249244697) else (if i < 579 then 15258049432473645553123603987034508386213936313124845504797703054377 else 15286024717423993764472390887658563827101668892868876223055792088121)) else (if i < 582 then (if i < 581 then 15312354397377263395595923555970090868801376083981455337665701536842 else 15338684077330532652552199710605524799752862033487690408147155346522) else (if i < 583 then 15365013757283801909508475865240958730704347982993925478628609156202 else 15392989042234150495024519279541107282340301803163636558305389634682))) else (if i < 588 then (if i < 586 then (if i < 585 then 15419318722187419751980795434176541213291787753850535311496607638667 else 15445648402140689008937071588811975144243273703356770381978061448347) else (if i < 587 then 15473623687091037594453115003112123695879227524707073082372253230251 else 15499953367044306851409391157747557626830713474213380214846059930812)) else (if i < 590 then (if i < 589 then 15527928651994655062758178058371613067718446053957410933104148964556 else 15554258331947924693881710726683140109418153245069990047714058413277) else (if i < 591 then 15580588011901193950837986881318574040369639194576225118195512222957 else 15608563296851542536354030295618722592005593015926599880582056895742)))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then 15636538581801890747702817196242778032893325595670630598840145929486 else 15662868261755160378826349864554305074593032786783209713450055378207) else (if i < 595 then 15690843546705508964342393278854453626228967264139806959060040557871 else 15718818831649727193527716624045075679008117951143140237605954676032)) else (if i < 598 then (if i < 597 then 15745148511609126806814712847790036108816426378990194308704598533457 else 15773123796559475392330756262090184660452380200340569071091143189857) else (if i < 599 then 15801099081509823977846799676390333212088334021690943829079372916082 else 15829074366460172563362843090690481763724287843041318591465917588867))) else (if i < 604 then (if i < 602 then (if i < 601 then 15857049651410521148878886504990630315360241664391693358250777208212 else 15886670541357949062931859821990547437075759291348316800332688123302) else (if i < 603 then 15914645826308297648470740593255642039316617177755918892219193238967 else 15944266716255725562546551267135429427293013727386789979715586401736)) else (if i < 606 then (if i < 605 then 15973887606203153476622361941100292599613435420581304434007221921242 else 16005154101141530362927219805705419677788595657972611761941029561836) else (if i < 607 then 16036420495652409839375905517877290915443729414680106609960617518591 else 16067687091036675204506258385109155712050293200152848038343632807442)))))

private def packedBlock19 (i : ℕ) : ℕ :=
  (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then 16102244795969210747953486732041931605664228606050154489915474830886 else 16138448105904955976245530481582352710328711332288629742372461159994) else (if i < 611 then 16179588230831938816095291422522349882741972195193405233111518979665 else 16233892994856040413486711696563720531146823688744907841060606781034)) else (if i < 614 then (if i < 613 then 16312882336047384012972845056315967338932116032489067035413409146508 else 16312882336047384012972845056316034845130013590956765855165725959865) else (if i < 615 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865))) else (if i < 620 then (if i < 618 then (if i < 617 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865) else (if i < 619 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865)) else (if i < 622 then (if i < 621 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865) else (if i < 623 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865)))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then 16312882336047384012972845056316034845130013590956765855165725959865 else 16312882336047384012972845056316034845130013590956765855165725959865) else (if i < 627 then 16251995252499246145943232157581185568256937988655607076279217448633 else 16191107767155291405626923089526062114823733927147848019706640574097)) else (if i < 630 then (if i < 629 then 16148321936791470740532524690711302871899135567064998590540813117037 else 16110473122292273575700349389202699614510835854954671690712041694803) else (if i < 631 then 16075915316919979909735508751787761258420537434257381022231262324285 else 16043003317412021104727054386069524707572964316159711066192117098024))) else (if i < 636 then (if i < 634 then (if i < 633 then 16011736722033886095904584230982245551515177476436862478401447192084 else 15982115832080327825498053487992926472068167920767372675350563661313) else (if i < 635 then 15952494942132899911422242813942987515720653076879386034306341889519 else 15922874052185471997346432139978124343400231383684871580014706353628)) else (if i < 638 then (if i < 637 then 15893253162238044083293458822978207221367781762677413270782060176843 else 15865277877287695497754578051713112619126923876269811178895555044793) else (if i < 639 then 15835657087780025706196379668230406716985987317873139153935897585064 else 15807681702396049354493444032557627394027370838885077280124800689558)))))

private def packedBlock20 (i : ℕ) : ℕ :=
  (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then 15779706417445700768977400618257478842391417017534702517738256016773 else 15753376737486301155690404394512518412583108589687648446639612159348) else (if i < 643 then 15725401452535952570174360980212369860947154768337273684253067486563 else 15697426167585603984658317565912221309311200946986898926264837776723)) else (if i < 646 then (if i < 645 then 15669450882635255399142274151697148542019272270380831208984984708418 else 15643121202681986142185997996976638826723761176130289088998524331313) else (if i < 647 then 15615145917731637556669954582676490275087807354779914331010294621473 else 15588816237778368299713678428041056344136321405273679256130525848848))) else (if i < 652 then (if i < 650 then (if i < 649 then 15560840952828019714197635013740907792500367583923304493743981176064 else 15534511272874750457241358859105473861548881634417069423262527366383) else (if i < 651 then 15506535987924401871725315444805325309912927813066694660875982709983 else 15480206307971132614769039290169891378961441863560459590394528883918)) else (if i < 654 then (if i < 653 then 15452231023020784029252995875954818611669513186954391877512990778558 else 15425901343067514772296719721234308896374002092703849757526530401453) else (if i < 655 then 15399571663114245515340443566598874965422516143197614687045076591773 else 15371596378163896929824400152298726414103494315898074791809267213453)))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then 15345266698210627672868123997663292482835076372341004854177078109308 else 15318937018257358415911847843027858551883590422834769783695624299628) else (if i < 659 then 15292607338304089158955571688392424620932104473328534713214170489948 else 15264632053353740573439528274092276069296150651978159950827625817163)) else (if i < 662 then (if i < 661 then 15238302373400471316483252119456842138344664702471924880346172007483 else 15211972693447202059526975964821408207393178752965689809864718197803) else (if i < 663 then 15185643013493932802570699810185974276441692803459454739383264388123 else 15157667728543584217054656395885825724805738982109079981395034678283))) else (if i < 668 then (if i < 666 then (if i < 665 then 15131338048590314960098380241250391793854253032602844906515265905658 else 15105008368637045703142104086614957862902767083096609836033812095978) else (if i < 667 then 15078678688683776446185827931979523931951281133590374765552358286298 else 15052349008730507189229551777344090000999795184084139695070904476618)) else (if i < 670 then (if i < 669 then 15024373723780158603713508363043946641977631891612228330331424318394 else 14998044043826889346757232208408507518412355413227529862202905994153) else (if i < 671 then 14971714363873620089800956053773073587460869463721294791721452184473 else 14945384683920350832844679899137639656509383514215059721239998374793)))))

private def packedBlock21 (i : ℕ) : ℕ :=
  (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then 14919055003967081575888403744502205725557897564708824650758544565113 else 14892725324013812318932127589866771794606411615202589580277090755433) else (if i < 675 then 14866395644060543061975851435231337863654925665696354509795636945753 else 14838420359110194476459808020931189312018971845526643430118856467273)) else (if i < 678 then (if i < 677 then 14812090679156925219503531866295755381067485894839744676927638463288 else 14785760999203655962547255711660321450115999945333509606446184653608) else (if i < 679 then 14759431319250386705590979557024887519164513995827274535964730843928 else 14733101639297117448634703402389453588213028046321039465483277034248))) else (if i < 684 then (if i < 682 then (if i < 681 then 14706771959343848191678427247754019657261542096814804395001823224568 else 14680442279390578934722151093118585726310056147308569324520369414888) else (if i < 683 then 14654112599437309677765874938483151795358570197802334254038915605208 else 14627782919484040420809598783847717864407084248296099183557461795528)) else (if i < 686 then (if i < 685 then 14599807634533691835293555369547569312771149770939501937947476615864 else 14573477954580422578337279214912135381819644477439489350689463313063) else (if i < 687 then 14547148274627153321381003060276701450868158527933254280208009503383 else 14520818594673884064424726905641267519916672578427019209726555693703)))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then 14494488914720614807468450751005833588965186628920784139245101884023 else 14468159234767345550512174596370399658013700679414549068763648074343) else (if i < 691 then 14441829554814076293555898441734965727062214729908313998282194264663 else 14415499874860807036599622287099531796110728780402078927800740454983)) else (if i < 694 then (if i < 693 then 14389170194907537779643346132464097865159242830895843857319286645303 else 14362840514954268522687069977828663934207756881389608786837832835623) else (if i < 695 then 14336510835000999265730793823193230003256270931883373716356379025943 else 14310181155047730008774517668557796072304784982377138645874925216263))) else (if i < 700 then (if i < 698 then (if i < 697 then 14282205870103511779589194323367174019525653639367582884105570591223 else 14255876190144112166302198099622213589717345211520528813006926733798) else (if i < 699 then 14229546510190842909345921944986779658765859262014293742525472924118 else 14203216830237573652389645790351345727814373312508058672044019114438)) else (if i < 702 then (if i < 701 then 14176887150284304395433369635715911796862887363001823601562565304758 else 14150557470331035138477093481080477865911401413495588531081111495078) else (if i < 703 then 14124227790377765881520817326445043934959915463989353460599657685398 else 14097898110424496624564541171809610004008429514483118390118203875718)))))

private def packedBlock22 (i : ℕ) : ℕ :=
  (if i < 720 then (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then 14071568430471227367608265017174176073056943564976883319636750066038 else 14045238750517958110651988862538742142105457615470648249155296256358) else (if i < 707 then 14018909070564688853695712707903308211153971665964413178673842446678 else 13992579390611419596739436553267874280202485716458178108192388636998)) else (if i < 710 then (if i < 709 then 13966249710658150339783160398632440349250999766951943037710934827318 else 13939920030704881082826884243997006418299513817445707967229481017638) else (if i < 711 then 13913590350751611825870608089361572487348027867939472896748027207958 else 13887260670798342568914331934726138556396541918433237826266573398278))) else (if i < 716 then (if i < 714 then (if i < 713 then 13860930990845073311958055780090704625445055968927002755785119588598 else 13834601310891804055001779625455270694493570019420767685303665778918) else (if i < 715 then 13808271630938534798045503470819836763542084069914532614822211969238 else 13780296345988186212529460056519688211906130248564229914428020187334)) else (if i < 718 then (if i < 717 then 13753966666034916955573183901884254280954644299057922781954213486773 else 13727636986081647698616907747248820350003158349551687711472759677093) else (if i < 719 then 13701307306128378441660631592613386419051672400045452640991305867413 else 13674977626175109184704355437977952488100186450539217570509852057733)))) else (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then 13648647946221839927748079283342518557148700501032982500028398248053 else 13622318266268570670791803128707084626197214551526747429546944438373) else (if i < 723 then 13595988586315301413835526974071650695245728602020512359065490628693 else 13569658906362032156879250819436216764294242652514277288584036819013)) else (if i < 726 then (if i < 725 then 13543329226408762899922974664800782833342756703008042218102583009333 else 13516999546455493642966698510165348902391270753501807147621129199653) else (if i < 727 then 13490669866502224386010422355529914971439784803995572077139675389973 else 13464340186548955129054146200894481040488298854489337006658221580293))) else (if i < 732 then (if i < 730 then (if i < 729 then 13438010506595685872097870046259047109536812904983101936176767770613 else 13411680826642416615141593891623613178585326955476866865695313960933) else (if i < 731 then 13385351146689147358185317736988179247633841005970631795213860151253 else 13359021466735878101229041582352745316682355056464396724732406341573)) else (if i < 734 then (if i < 733 then 13332691786782608844272765427717311385730869106958161654250952531893 else 13306362106829339587316489273081877454779383157451926583769498722213) else (if i < 735 then 13280032426876070330360213118446443523827897207945691513288044912533 else 13253702746922801073403936963811009592876411258439456442806591102853)))))

private def packedBlock23 (i : ℕ) : ℕ :=
  (if i < 752 then (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then 13227373066969531816447660809175575661924925308933221372325137293173 else 13201043387016262559491384654540141730973439359426986301843683483493) else (if i < 739 then 13174713707062993302535108499904707800021953409920751231362229673813 else 13148384027109724045578832345269273869070467460414516160880775864133)) else (if i < 742 then (if i < 741 then 13122054347156454788622556190633839938118981510908281090399322054453 else 13095724667203185531666280035998406007167495561402046019917868244773) else (if i < 743 then 13069394987249916274710003881362972076216009611895810949436414435093 else 13043065307296647017753727726727538145264523662389575878954960625413))) else (if i < 748 then (if i < 746 then (if i < 745 then 13015090022352428788568404381536916092485392319380020117185606000373 else 12988760342393029175281408157791955662677083891532966046086962142948) else (if i < 747 then 12962430662439759918325132003156521731725597942026730975605508333268 else 12936100982486490661368855848521087800774111992520495905124054523588)) else (if i < 750 then (if i < 749 then 12909771302533221404412579693885653869822626043014260834642600713908 else 12883441622579952147456303539250219938871140093508025764161146904228) else (if i < 751 then 12857111942626682890500027384614786007919654144001790693679693094548 else 12830782262673413633543751229979352076968168194495555623198239284868)))) else (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then 12804452582720144376587475075343918146016682244989320552716785475188 else 12778122902766875119631198920708484215065196295483085482235331665508) else (if i < 755 then 12751793222813605862674922766073050284113710345976850411753877855828 else 12725463542860336605718646611437616353162224396470615341272424046148)) else (if i < 758 then (if i < 757 then 12699133862907067348762370456802182422210738446964380270790970236468 else 12672804182953798091806094302166748491259252497458145200309516426788) else (if i < 759 then 12646474503000528834849818147531314560307766547951910129828062617108 else 12620144823047259577893541992895880629356280598445675059346608807428))) else (if i < 764 then (if i < 762 then (if i < 761 then 12593815143093990320937265838260446698404794648939439988865154997748 else 12567485463140721063980989683625012767453308699433204918383701188068) else (if i < 763 then 12541155783187451807024713528989578836501822749926969847902247378388 else 12514826103234182550068437374354144905550336800420734777420793568708)) else (if i < 766 then (if i < 765 then 12488496423280913293112161219718710974598850850914499706939339759028 else 12462166743327644036155885065083277043647364901408264636457885949348) else (if i < 767 then 12435837063374374779199608910447843112695878951902029565976432139668 else 12409507383421105522243332755812409181744393002395794495494978329988)))))

private def packedBlock24 (i : ℕ) : ℕ :=
  (if i < 784 then (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then 12383177703467836265287056601176975250792907052889559425013524520308 else 12356848023514567008330780446541541319841421103383324354532070710628) else (if i < 771 then 12330518343561297751374504291906107388889935153877089284050616900948 else 12304188663608028494418228137270673457938449204370854213569163091268)) else (if i < 774 then (if i < 773 then 12277858983654759237461951982635239526986963254864619143087709281588 else 12251529303701489980505675827999805596035477305358384072606255471908) else (if i < 775 then 12225199623748220723549399673364371665083991355852149002124801662228 else 12198869943794951466593123518728937734132505406345913931643347852548))) else (if i < 780 then (if i < 778 then (if i < 777 then 12172540263841682209636847364093503803181019456839678861161894042868 else 12146210583888412952680571209458069872229533507333443790680440233188) else (if i < 779 then 12119880903935143695724295054822635941278047557827208720198986423508 else 12093551223981874438768018900187202010326561608320973649717532613828)) else (if i < 782 then (if i < 781 then 12067221544028605181811742745551768079375075658814738579236078804148 else 12040891864075335924855466590916334148423589709308503508754624994468) else (if i < 783 then 12014562184122066667899190436280900217472103759802268438273171184788 else 11988232504168797410942914281645466286520617810296033367791717375108)))) else (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then 11961902824215528153986638127010032355569131860789798297310263565428 else 11935573144262258897030361972374598424617645911283563226828809755748) else (if i < 787 then 11909243464308989640074085817739164493666159961777328156347355946068 else 11882913784355720383117809663103730562714674012271093085865902136388)) else (if i < 790 then (if i < 789 then 11856584104402451126161533508468296631763188062764858015384448326708 else 11830254424449181869205257353832862700811702113258622944902994517028) else (if i < 791 then 11803924744495912612248981199197428769860216163752387874421540707348 else 11777595064542643355292705044561994838908730214246152803940086897668))) else (if i < 796 then (if i < 794 then (if i < 793 then 11751265384589374098336428889926560907957244264739917733458633087988 else 11724935704636104841380152735291126977005758315233682662977179278308) else (if i < 795 then 11698606024682835584423876580655693046054272365727447592495725468628 else 11672276344729566327467600426020259115102786416221212522014271658948)) else (if i < 798 then (if i < 797 then 11645946664776297070511324271384825184151300466714977451532817849268 else 11619616984823027813555048116749391253199814517208742381051364039588) else (if i < 799 then 11593287304869758556598771962113957322248328567702507310569910229908 else 11565312019919409971082728547813808770612374746352132548183365573508)))))

private def packedBlock25 (i : ℕ) : ℕ :=
  (if i < 816 then (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then 11538982339966140714126452393178374839660888796845897477701911747443 else 11512652660012871457170176238542940908709402847339662407220457937763) else (if i < 803 then 11486322980059602200213900083907506977757916897833427336739004128083 else 11459993300106332943257623929272073046806430948327192266257550318403)) else (if i < 806 then (if i < 805 then 11433663620153063686301347774636639115854944998820957195776096508723 else 11407333940199794429345071620001205184903459049314722125294642699043) else (if i < 807 then 11381004260246525172388795465365771253951973099808487054813188889363 else 11354674580293255915432519310730337323000487150302251984331735079683))) else (if i < 812 then (if i < 810 then (if i < 809 then 11328344900339986658476243156094903392049001200796016913850281270003 else 11302015220386717401519967001459469461097515251289781843368827460323) else (if i < 811 then 11275685540433448144563690846824035530146029301783546772887373650643 else 11249355860480178887607414692188601599194543352277311702405919840963)) else (if i < 814 then (if i < 813 then 11223026180526909630651138537553167668243057402771076631924466031283 else 11196696500573640373694862382917733737291571453264841561443012221603) else (if i < 815 then 11170366820620371116738586228282299806340085503758606490961558411923 else 11144037140667101859782310073646865875388599554252371420480104602243)))) else (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then 11117707460713832602826033919011431944437113604746136349998650792563 else 11091377780760563345869757764375998013485627655239901279517196982883) else (if i < 819 then 11065048100807294088913481609740564082534141705733666209035743173203 else 11038718420854024831957205455105130151582655756227431138554289363523)) else (if i < 822 then (if i < 821 then 11012388740900755575000929300469696220631169806721196068072835553843 else 10986059060947486318044653145834262289679683857214960997591381744163) else (if i < 823 then 10959729380994217061088376991198828358728197907708725927109927934483 else 10933399701040947804132100836563394427776711958202490856628474124803))) else (if i < 828 then (if i < 826 then (if i < 825 then 10907070021087678547175824681927960496825226008696255786147020315123 else 10880740341134409290219548527292526565873740059190020715665566505443) else (if i < 827 then 10854410661181140033263272372657092634922254109683785645184112695763 else 10828080981227870776306996218021658703970768160177550574702658886083)) else (if i < 830 then (if i < 829 then 10801751301274601519350720063386224773019282210671315504221205076403 else 10775421621321332262394443908750790842067796261165080433739751266723) else (if i < 831 then 10749091941368063005438167754115356911116310311658845363258297457043 else 10722762261414793748481891599479922980164824362152610292776843647363)))))

private def packedBlock26 (i : ℕ) : ℕ :=
  (if i < 848 then (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then 10696432581461524491525615444844489049213338412646375222295389837683 else 10670102901508255234569339290209055118261852463140140151813936028003) else (if i < 835 then 10643773221554985977613063135573621187310366513633905081332482218323 else 10617443541601716720656786980938187256358880564127670010851028408643)) else (if i < 838 then (if i < 837 then 10591113861648447463700510826302753325407394614621434940369574598963 else 10564784181695178206744234671667319394455908665115199869888120789283) else (if i < 839 then 10538454501741908949787958517031885463504422715608964799406666979603 else 10512124821788639692831682362396451532552936766102729728925213169923))) else (if i < 844 then (if i < 842 then (if i < 841 then 10485795141835370435875406207761017601601450816596494658443759360243 else 10459465461882101178919130053125583670649964867090259587962305550563) else (if i < 843 then 10433135781928831921962853898490149739698478917584024517480851740883 else 10406806101975562665006577743854715808746992968077789446999397931203)) else (if i < 846 then (if i < 845 then 10380476422022293408050301589219281877795507018571554376517944121523 else 10354146742069024151094025434583847946844021069065319306036490311843) else (if i < 847 then 10327817062115754894137749279948414015892535119559084235555036502163 else 10301487382162485637181473125312980084941049170052849165073582692483)))) else (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then 10275157702209216380225196970677546153989563220546614094592128882803 else 10248828022255947123268920816042112223038077271040379024110675073123) else (if i < 851 then 10222498342302677866312644661406678292086591321534143953629221263443 else 10196168662349408609356368506771244361135105372027908883147767453763)) else (if i < 854 then (if i < 853 then 10169838982396139352400092352135810430183619422521673812666313644083 else 10143509302442870095443816197500376499232133473015438742184859834403) else (if i < 855 then 10117179622489600838487540042864942568280647523509203671703406024723 else 10090849942536331581531263888229508637329161574002968601221952215043))) else (if i < 860 then (if i < 858 then (if i < 857 then 10064520262583062324574987733594074706377675624496733530740498405363 else 10038190582629793067618711578958640775426189674990498460259044595683) else (if i < 859 then 10011860902676523810662435424323206844474703725484263389777590786003 else 9985531222723254553706159269687772913523217775978028319296136976323)) else (if i < 862 then (if i < 861 then 9959201542769985296749883115052338982571731826471793248814683166643 else 9932871862816716039793606960416905051620245876965558178333229356963) else (if i < 863 then 9906542182863446782837330805781471120668759927459323107851775547283 else 9880212502910177525881054651146037189717273977953088037370321737603)))))

private def packedBlock27 (i : ℕ) : ℕ :=
  (if i < 880 then (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then 9853882822956908268924778496510603258765788028446852966888867927923 else 9827553143003639011968502341875169327814302078940617896407414118243) else (if i < 867 then 9801223463050369755012226187239735396862816129434382825925960308563 else 9774893783097100498055950032604301465911330179928147755444506498883)) else (if i < 870 then (if i < 869 then 9748564103143831241099673877968867534959844230421912684963052689203 else 9722234423190561984143397723333433604008358280915677614481598879523) else (if i < 871 then 9695904743237292727187121568697999673056872331409442544000145069843 else 9669575063284023470230845414062565742105386381903207473518691260163))) else (if i < 876 then (if i < 874 then (if i < 873 then 9643245383330754213274569259427131811153900432396972403037237450483 else 9616915703377484956318293104791697880202414482890737332555783640803) else (if i < 875 then 9590586023424215699362016950156263949250928533384502262074329831123 else 9564256343470946442405740795520830018299442583878267191592876021443)) else (if i < 878 then (if i < 877 then 9537926663517677185449464640885396087347956634372032121111422211763 else 9511596983564407928493188486249962156396470684865797050629968402083) else (if i < 879 then 9485267303611138671536912331614528225444984735359561980148514592403 else 9458937623657869414580636176979094294493498785853326909667060782723)))) else (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then 9432607943704600157624360022343660363542012836347091839185606973043 else 9406278263751330900668083867708226432590526886840856768704153163363) else (if i < 883 then 9379948583798061643711807713072792501639040937334621698222699353683 else 9353618903844792386755531558437358570687554987828386627741245544003)) else (if i < 886 then (if i < 885 then 9327289223891523129799255403801924639736069038322151557259791734323 else 9300959543938253872842979249166490708784583088815916486778337924643) else (if i < 887 then 9274629863984984615886703094531056777833097139309681416296884114963 else 9248300184031715358930426939895622846881611189803446345815430305283))) else (if i < 892 then (if i < 890 then (if i < 889 then 9221970504078446101974150785260188915930125240297211275333976495603 else 9195640824125176845017874630624754984978639290790976204852522685923) else (if i < 891 then 9169311144171907588061598475989321054027153341284741134371068876243 else 9142981464218638331105322321353887123075667391778506063889615066563)) else (if i < 894 then (if i < 893 then 9116651784265369074149046166718453192124181442272270993408161256883 else 9090322104312099817192770012083019261172695492766035922926707447203) else (if i < 895 then 9063992424358830560236493857447585330221209543259800852445253637523 else 9037662744405561303280217702812151399269723593753565781963799827843)))))

private def packedBlock28 (i : ℕ) : ℕ :=
  (if i < 912 then (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then 9011333064452292046323941548176717468318237644247330711482346018163 else 8985003384499022789367665393541283537366751694741095641000892208483) else (if i < 899 then 8958673704545753532411389238905849606415265745234860570519438398803 else 8932344024592484275455113084270415675463779795728625500037984589123)) else (if i < 902 then (if i < 901 then 8906014344639215018498836929634981744512293846222390429556530779443 else 8879684664685945761542560774999547813560807896716155359075076969763) else (if i < 903 then 8853354984732676504586284620364113882609321947209920288593623160083 else 8827025304779407247630008465728679951657835997703685218112169350403))) else (if i < 908 then (if i < 906 then (if i < 905 then 8800695624826137990673732311093246020706350048197450147630715540723 else 8774365944872868733717456156457812089754864098691215077149261731043) else (if i < 907 then 8748036264919599476761180001822378158803378149184980006667807921363 else 8721706584966330219804903847186944227851892199678744936186354111683)) else (if i < 910 then (if i < 909 then 8695376905013060962848627692551510296900406250172509865704900302003 else 8669047225059791705892351537916076365948920300666274795223446492323) else (if i < 911 then 8642717545106522448936075383280642434997434351160039724741992682643 else 8616387865153253191979799228645208504045948401653804654260538872963)))) else (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then 8590058185199983935023523074009774573094462452147569583779085063283 else 8563728505246714678067246919374340642142976502641334513297631253603) else (if i < 915 then 8537398825293445421110970764738906711191490553135099442816177443923 else 8511069145340176164154694610103472780240004603628864372334723634243)) else (if i < 918 then (if i < 917 then 8484739465386906907198418455468038849288518654122629301853269824563 else 8458409785433637650242142300832604918337032704616394231371816014883) else (if i < 919 then 8432080105480368393285866146197170987385546755110159160890362205203 else 8405750425527099136329589991561737056434060805603924090408908395523))) else (if i < 924 then (if i < 922 then (if i < 921 then 8379420745573829879373313836926303125482574856097689019927454585843 else 8351445460623481293857270422626154573846621034747314257540909929443) else (if i < 923 then 8325115780670212036900994267990720642895135085241079187059456103378 else 8298786100716942779944718113355286711943649135734844116578002293698)) else (if i < 926 then (if i < 925 then 8272456420763673522988441958719852780992163186228609046096548484018 else 8246126740810404266032165804084418850040677236722373975615094674338) else (if i < 927 then 8219797060857135009075889649448984919089191287216138905133640864658 else 8193467380903865752119613494813550988137705337709903834652187054978)))))

private def packedBlock29 (i : ℕ) : ℕ :=
  (if i < 944 then (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then 8167137700950596495163337340178117057186219388203668764170733245298 else 8140808020997327238207061185542683126234733438697433693689279435618) else (if i < 931 then 8114478341044057981250785030907249195283247489191198623207825625938 else 8088148661090788724294508876271815264331761539684963552726371816258)) else (if i < 934 then (if i < 933 then 8061818981137519467338232721636381333380275590178728482244918006578 else 8035489301184250210381956567000947402428789640672493411763464196898) else (if i < 935 then 8009159621230980953425680412365513471477303691166258341282010387218 else 7982829941277711696469404257730079540525817741660023270800556577538))) else (if i < 940 then (if i < 938 then (if i < 937 then 7956500261324442439513128103094645609574331792153788200319102767858 else 7930170581371173182556851948459211678622845842647553129837648958178) else (if i < 939 then 7903840901417903925600575793823777747671359893141318059356195148498 else 7877511221464634668644299639188343816719873943635082988874741338818)) else (if i < 942 then (if i < 941 then 7851181541511365411688023484552909885768387994128847918393287529138 else 7824851861558096154731747329917475954816902044622612847911833719458) else (if i < 943 then 7798522181604826897775471175282042023865416095116377777430379909778 else 7772192501651557640819195020646608092913930145610142706948926100098)))) else (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then 7745862821698288383862918866011174161962444196103907636467472290418 else 7719533141745019126906642711375740231010958246597672565986018480738) else (if i < 947 then 7693203461791749869950366556740306300059472297091437495504564671058 else 7666873781838480612994090402104872369107986347585202425023110861378)) else (if i < 950 then (if i < 949 then 7640544101885211356037814247469438438156500398078967354541657051698 else 7614214421931942099081538092834004507205014448572732284060203242018) else (if i < 951 then 7587884741978672842125261938198570576253528499066497213578749432338 else 7561555062025403585168985783563136645302042549560262143097295622658))) else (if i < 956 then (if i < 954 then (if i < 953 then 7535225382072134328212709628927702714350556600054027072615841812978 else 7508895702118865071256433474292268783399070650547792002134388003298) else (if i < 955 then 7482566022165595814300157319656834852447584701041556931652934193618 else 7456236342212326557343881165021400921496098751535321861171480383938)) else (if i < 958 then (if i < 957 then 7429906662259057300387605010385966990544612802029086790690026574258 else 7403576982305788043431328855750533059593126852522851720208572764578) else (if i < 959 then 7377247302352518786475052701115099128641640903016616649727118954898 else 7350917622399249529518776546479665197690154953510381579245665145218)))))

private def packedBlock30 (i : ℕ) : ℕ :=
  (if i < 976 then (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then 7324587942445980272562500391844231266738669004004146508764211335538 else 7298258262492711015606224237208797335787183054497911438282757525858) else (if i < 963 then 7271928582539441758649948082573363404835697104991676367801303716178 else 7245598902586172501693671927937929473884211155485441297319849906498)) else (if i < 966 then (if i < 965 then 7219269222632903244737395773302495542932725205979206226838396096818 else 7192939542679633987781119618667061611981239256472971156356942287138) else (if i < 967 then 7166609862726364730824843464031627681029753306966736085875488477458 else 7140280182773095473868567309396193750078267357460501015394034667778))) else (if i < 972 then (if i < 970 then (if i < 969 then 7113950502819826216912291154760759819126781407954265944912580858098 else 7087620822866556959956015000125325888175295458448030874431127048418) else (if i < 971 then 7061291142913287702999738845489891957223809508941795803949673238738 else 7034961462960018446043462690854458026272323559435560733468219429058)) else (if i < 974 then (if i < 973 then 7008631783006749189087186536219024095320837609929325662986765619378 else 6982302103053479932130910381583590164369351660423090592505311809698) else (if i < 975 then 6955972423100210675174634226948156233417865710916855522023858000018 else 6929642743146941418218358072312722302466379761410620451542404190338)))) else (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then 6903313063193672161262081917677288371514893811904385381060950380658 else 6876983383240402904305805763041854440563407862398150310579496570978) else (if i < 979 then 6850653703287133647349529608406420509611921912891915240098042761298 else 6824324023333864390393253453770986578660435963385680169616588951618)) else (if i < 982 then (if i < 981 then 6797994343380595133436977299135552647708950013879445099135135141938 else 6771664663427325876480701144500118716757464064373210028653681332258) else (if i < 983 then 6745334983474056619524424989864684785805978114866974958172227522578 else 6719005303520787362568148835229250854854492165360739887690773712898))) else (if i < 988 then (if i < 986 then (if i < 985 then 6692675623567518105611872680593816923903006215854504817209319903218 else 6666345943614248848655596525958382992951520266348269746727866093538) else (if i < 987 then 6640016263660979591699320371322949062000034316842034676246412283858 else 6613686583707710334743044216687515131048548367335799605764958474178)) else (if i < 990 then (if i < 989 then 6587356903754441077786768062052081200097062417829564535283504664498 else 6561027223801171820830491907416647269145576468323329464802050854818) else (if i < 991 then 6534697543847902563874215752781213338194090518817094394320597045138 else 6508367863894633306917939598145779407242604569310859323839143235458)))))

private def packedBlock31 (i : ℕ) : ℕ :=
  (if i < 1008 then (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then 6482038183941364049961663443510345476291118619804624253357689425778 else 6455708503988094793005387288874911545339632670298389182876235616098) else (if i < 995 then 6429378824034825536049111134239477614388146720792154112394781806418 else 6403049144081556279092834979604043683436660771285919041913327996738)) else (if i < 998 then (if i < 997 then 6376719464128287022136558824968609752485174821779683971431874187058 else 6350389784175017765180282670333175821533688872273448900950420377378) else (if i < 999 then 6324060104221748508224006515697741890582202922767213830468966567698 else 6297730424268479251267730361062307959630716973260978759987512758018))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then 6271400744315209994311454206426874028679231023754743689506058948338 else 6245071064361940737355178051791440097727745074248508619024605138658) else (if i < 1003 then 6218741384408671480398901897156006166776259124742273548543151328978 else 6192411704455402223442625742520572235824773175236038478061697519298)) else (if i < 1006 then (if i < 1005 then 6166082024502132966486349587885138304873287225729803407580243709618 else 6139752344548863709530073433249704373921801276223568337098789899938) else (if i < 1007 then 6113422664595594452573797278614270442970315326717333266617336090258 else 6087092984642325195617521123978836512018829377211098196135882280578)))) else (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then 6060763304689055938661244969343402581067343427704863125654428470898 else 6034433624735786681704968814707968650115857478198628055172974661218) else (if i < 1011 then 6008103944782517424748692660072534719164371528692392984691520851538 else 5981774264829248167792416505437100788212885579186157914210067041858)) else (if i < 1014 then (if i < 1013 then 5955444584875978910836140350801666857261399629679922843728613232178 else 5929114904922709653879864196166232926309913680173687773247159422498) else (if i < 1015 then 5902785224969440396923588041530798995358427730667452702765705612818 else 5876455545016171139967311886895365064406941781161217632284251803138))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then 5850125865062901883011035732259931133455455831654982561802797993458 else 5823796185109632626054759577624497202503969882148747491321344183778) else (if i < 1019 then 5797466505156363369098483422989063271552483932642512420839890374098 else 5771136825203094112142207268353629340600997983136277350358436564418)) else (if i < 1022 then (if i < 1021 then 5744807145249824855185931113718195409649512033630042279876982754738 else 5718477465296555598229654959082761478698026084123807209395528945058) else (if i < 1023 then 5692147785343286341273378804447327547746540134617572138914075135378 else 5665818105390017084317102649811893616795054185111337068432621325698)))))

private def packedBlock32 (i : ℕ) : ℕ :=
  (if i < 1040 then (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then 5639488425436747827360826495176459685843568235605101997951167516018 else 5613158745483478570404550340541025754892082286098866927469713706338) else (if i < 1027 then 5586829065530209313448274185905591823940596336592631856988259896658 else 5560499385576940056491998031270157892989110387086396786506806086978)) else (if i < 1030 then (if i < 1029 then 5534169705623670799535721876634723962037624437580161716025352277298 else 5507840025670401542579445721999290031086138488073926645543898467618) else (if i < 1031 then 5481510345717132285623169567363856100134652538567691575062444657938 else 5455180665763863028666893412728422169183166589061456504580990848258))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then 5428850985810593771710617258092988238231680639555221434099537038578 else 5402521305857324514754341103457554307280194690048986363618083228898) else (if i < 1035 then 5376191625904055257798064948822120376328708740542751293136629419218 else 5349861945950786000841788794186686445377222791036516222655175609538)) else (if i < 1038 then (if i < 1037 then 5323532265997516743885512639551252514425736841530281152173721799858 else 5297202586044247486929236484915818583474250892024046081692267990178) else (if i < 1039 then 5270872906090978229972960330280384652522764942517811011210814180498 else 5244543226137708973016684175644950721571278993011575940729360370818)))) else (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then 5218213546184439716060408021009516790619793043505340870247906561138 else 5191883866231170459104131866374082859668307093999105799766452751458) else (if i < 1043 then 5165554186277901202147855711738648928716821144492870729284998941778 else 5139224506324631945191579557103214997765335194986635658803545132098)) else (if i < 1046 then (if i < 1045 then 5112894826371362688235303402467781066813849245480400588322091322418 else 5086565146418093431279027247832347135862363295974165517840637512738) else (if i < 1047 then 5060235466464824174322751093196913204910877346467930447359183703058 else 5033905786511554917366474938561479273959391396961695376877729893378))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then 5007576106558285660410198783926045343007905447455460306396276083698 else 4981246426605016403453922629290611412056419497949225235914822274018) else (if i < 1051 then 4954916746651747146497646474655177481104933548442990165433368464338 else 4928587066698477889541370320019743550153447598936755094951914654658)) else (if i < 1054 then (if i < 1053 then 4902257386745208632585094165384309619201961649430520024470460844978 else 4875927706791939375628818010748875688250475699924284953989007035298) else (if i < 1055 then 4849598026838670118672541856113441757298989750418049883507553225618 else 4823268346885400861716265701478007826347503800911814813026099415938)))))

private def packedBlock33 (i : ℕ) : ℕ :=
  (if i < 1072 then (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then 4796938666932131604759989546842573895396017851405579742544645606258 else 4770608986978862347803713392207139964444531901899344672063191796578) else (if i < 1059 then 4744279307025593090847437237571706033493045952393109601581737986898 else 4717949627072323833891161082936272102541560002886874531100284177218)) else (if i < 1062 then (if i < 1061 then 4691619947119054576934884928300838171590074053380639460618830367538 else 4665290267165785319978608773665404240638588103874404390137376557858) else (if i < 1063 then 4638960587212516063022332619029970309687102154368169319655922748178 else 4612630907259246806066056464394536378735616204861934249174468938498))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then 4586301227305977549109780309759102447784130255355699178693015128818 else 4559971547352708292153504155123668516832644305849464108211561319138) else (if i < 1067 then 4533641867399439035197228000488234585881158356343229037730107509458 else 4507312187446169778240951845852800654929672406836993967248653699778)) else (if i < 1070 then (if i < 1069 then 4480982507492900521284675691217366723978186457330758896767199890098 else 4454652827539631264328399536581932793026700507824523826285746080418) else (if i < 1071 then 4428323147586362007372123381946498862075214558318288755804292270738 else 4401993467633092750415847227311064931123728608812053685322838461058)))) else (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then 4375663787679823493459571072675631000172242659305818614841384651378 else 4349334107726554236503294918040197069220756709799583544359930841698) else (if i < 1075 then 4323004427773284979547018763404763138269270760293348473878477032018 else 4296674747820015722590742608769329207317784810787113403397023222338)) else (if i < 1078 then (if i < 1077 then 4270345067866746465634466454133895276366298861280878332915569412658 else 4244015387913477208678190299498461345414812911774643262434115602978) else (if i < 1079 then 4217685707960207951721914144863027414463326962268408191952661793298 else 4191356028006938694765637990227593483511841012762173121471207983618))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then 4165026348053669437809361835592159552560355063255938050989754173938 else 4138696668100400180853085680956725621608869113749702980508300364258) else (if i < 1083 then 4112366988147130923896809526321291690657383164243467910026846554578 else 4086037308193861666940533371685857759705897214737232839545392744898)) else (if i < 1086 then (if i < 1085 then 4059707628240592409984257217050423828754411265230997769063938935218 else 4033377948287323153027981062414989897802925315724762698582485125538) else (if i < 1087 then 4007048268334053896071704907779555966851439366218527628101031315858 else 3980718588380784639115428753144122035899953416712292557619577506178)))))

private def packedBlock34 (i : ℕ) : ℕ :=
  (if i < 1104 then (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then 3954388908427515382159152598508688104948467467206057487138123696498 else 3928059228474246125202876443873254173996981517699822416656669886818) else (if i < 1091 then 3901729548520976868246600289237820243045495568193587346175216077138 else 3875399868567707611290324134602386312094009618687352275693762267458)) else (if i < 1094 then (if i < 1093 then 3849070188614438354334047979966952381142523669181117205212308457778 else 3822740508661169097377771825331518450191037719674882134730854648098) else (if i < 1095 then 3796410828707899840421495670696084519239551770168647064249400838418 else 3770081148754630583465219516060650588288065820662411993767947028738))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then 3743751468801361326508943361425216657336579871156176923286493219058 else 3717421788848092069552667206789782726385093921649941852805039409378) else (if i < 1099 then 3691092108894822812596391052154348795433607972143706782323585599698 else 3664762428941553555640114897518914864482122022637471711842131790018)) else (if i < 1102 then (if i < 1101 then 3638432748988284298683838742883480933530636073131236641360677980338 else 3612103069035015041727562588248047002579150123625001570879224170658) else (if i < 1103 then 3585773389081745784771286433612613071627664174118766500397770360978 else 3559443709128476527815010278977179140676178224612531429916316551298)))) else (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then 3533114029175207270858734124341745209724692275106296359434862741618 else 3506784349221938013902457969706311278773206325600061288953408931938) else (if i < 1107 then 3480454669268668756946181815070877347821720376093826218471955122258 else 3454124989315399499989905660435443416870234426587591147990501312578)) else (if i < 1110 then (if i < 1109 then 3427795309362130243033629505800009485918748477081356077509047502898 else 3401465629408860986077353351164575554967262527575121007027593693218) else (if i < 1111 then 3375135949455591729121077196529141624015776578068885936546139883538 else 3348806269502322472164801041893707693064290628562650866064686073858))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then 3322476589549053215208524887258273762112804679056415795583232264178 else 3296146909595783958252248732622839831161318729550180725101778454498) else (if i < 1115 then 3269817229642514701295972577987405900209832780043945654620324644818 else 3243487549689245444339696423351971969258346830537710584138870835138)) else (if i < 1118 then (if i < 1117 then 3217157869735976187383420268716538038306860881031475513657417025458 else 3190828189782706930427144114081104107355374931525240443175963215778) else (if i < 1119 then 3164498509829437673470867959445670176403888982019005372694509406098 else 3138168829876168416514591804810236245452403032512770302213055596418)))))

private def packedBlock35 (i : ℕ) : ℕ :=
  (if i < 1136 then (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then 3111839149922899159558315650174802314500917083006535231731601786738 else 3085509469969629902602039495539368383549431133500300161250147977058) else (if i < 1123 then 3059179790016360645645763340903934452597945183994065090768694167378 else 3032850110063091388689487186268500521646459234487830020287240357698)) else (if i < 1126 then (if i < 1125 then 3006520430109822131733211031633066590694973284981594949805786548018 else 2980190750156552874776934876997632659743487335475359879324332738338) else (if i < 1127 then 2953861070203283617820658722362198728792001385969124808842878928658 else 2927531390250014360864382567726764797840515436462889738361425118978))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then 2901201710296745103908106413091330866889029486956654667879971309298 else 2874872030343475846951830258455896935937543537450419597398517499618) else (if i < 1131 then 2848542350390206589995554103820463004986057587944184526917063689938 else 2822212670436937333039277949185029074034571638437949456435609880258)) else (if i < 1134 then (if i < 1133 then 2795882990483668076083001794549595143083085688931714385954156070578 else 2769553310530398819126725639914161212131599739425479315472702260898) else (if i < 1135 then 2743223630577129562170449485278727281180113789919244244991248451218 else 2716893950623860305214173330643293350228627840413009174509794641538)))) else (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then 2690564270670591048257897176007859419277141890906774104028340831858 else 2664234590717321791301621021372425488325655941400539033546887022178) else (if i < 1139 then 2637904910764052534345344866736991557374169991894303963065433212498 else 2611575230810783277389068712101557626422684042388068892583979402818)) else (if i < 1142 then (if i < 1141 then 2585245550857514020432792557466123695471198092881833822102525593138 else 2558915870904244763476516402830689764519712143375598751621071783458) else (if i < 1143 then 2532586190950975506520240248195255833568226193869363681139617973778 else 2506256510997706249563964093559821902616740244363128610658164164098))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then 2479926831044436992607687938924387971665254294856893540176710354418 else 2453597151091167735651411784288954040713768345350658469695256544738) else (if i < 1147 then 2427267471137898478695135629653520109762282395844423399213802735058 else 2400937791184629221738859475018086178810796446338188328732348925378)) else (if i < 1150 then (if i < 1149 then 2374608111231359964782583320382652247859310496831953258250895115698 else 2348278431278090707826307165747218316907824547325718187769441306018) else (if i < 1151 then 2321948751324821450870031011111784385956338597819483117287987496338 else 2295619071371552193913754856476350455004852648313248046806533686658)))))

private def packedBlock36 (i : ℕ) : ℕ :=
  (if i < 1168 then (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then 2269289391418282936957478701840916524053366698807012976325079876978 else 2242959711465013680001202547205482593101880749300777905843626067298) else (if i < 1155 then 2216630031511744423044926392570048662150394799794542835362172257618 else 2190300351558475166088650237934614731198908850288307764880718447938)) else (if i < 1158 then (if i < 1157 then 2163970671605205909132374083299180800247422900782072694399264638258 else 2137640991651936652176097928663746869295936951275837623917810828578) else (if i < 1159 then 2111311311698667395219821774028312938344451001769602553436357018898 else 2084981631745398138263545619392879007392965052263367482954903209218))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then 2058651951792128881307269464757445076441479102757132412473449399538 else 2032322271838859624350993310122011145489993153250897341991995589858) else (if i < 1163 then 2005992591885590367394717155486577214538507203744662271510541780178 else 1979662911932321110438441000851143283587021254238427201029087970498)) else (if i < 1166 then (if i < 1165 then 1953333231979051853482164846215709352635535304732192130547634160818 else 1927003552025782596525888691580275421684049355225957060066180351138) else (if i < 1167 then 1900673872072513339569612536944841490732563405719721989584726541458 else 1874344192119244082613336382309407559781077456213486919103272731778)))) else (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then 1848014512165974825657060227673973628829591506707251848621818922098 else 1821684832212705568700784073038539697878105557201016778140365112418) else (if i < 1171 then 1795355152259436311744507918403105766926619607694781707658911302738 else 1769025472306167054788231763767671835975133658188546637177457493058)) else (if i < 1174 then (if i < 1173 then 1742695792352897797831955609132237905023647708682311566696003683378 else 1716366112399628540875679454496803974072161759176076496214549873698) else (if i < 1175 then 1690036432446359283919403299861370043120675809669841425733096064018 else 1663706752493090026963127145225936112169189860163606355251642254338))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then 1637377072539820770006850990590502181217703910657371284770188444658 else 1611047392586551513050574835955068250266217961151136214288734634978) else (if i < 1179 then 1584717712633282256094298681319634319314732011644901143807280825298 else 1558388032680012999138022526684200388363246062138666073325827015618)) else (if i < 1182 then (if i < 1181 then 1532058352726743742181746372048766457411760112632431002844373205938 else 1505728672773474485225470217413332526460274163126195932362919396258) else (if i < 1183 then 1479398992820205228269194062777898595508788213619960861881465586578 else 1453069312866935971312917908142464664557302264113725791400011776898)))))

private def packedBlock37 (i : ℕ) : ℕ :=
  (if i < 1200 then (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then 1426739632913666714356641753507030733605816314607490720918557967218 else 1400409952960397457400365598871596802654330365101255650437104157538) else (if i < 1187 then 1374080273007128200444089444236162871702844415595020579955650347858 else 1347750593053858943487813289600728940751358466088785509474196538178)) else (if i < 1190 then (if i < 1189 then 1321420913100589686531537134965295009799872516582550438992742728498 else 1295091233147320429575260980329861078848386567076315368511288918818) else (if i < 1191 then 1268761553194051172618984825694427147896900617570080298029835109138 else 1242431873240781915662708671058993216945414668063845227548381299458))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then 1216102193287512658706432516423559285993928718557610157066927489778 else 1189772513334243401750156361788125355042442769051375086585473680098) else (if i < 1195 then 1163442833380974144793880207152691424090956819545140016104019870418 else 1137113153427704887837604052517257493139470870038904945622566060738)) else (if i < 1198 then (if i < 1197 then 1110783473474435630881327897881823562187984920532669875141112251058 else 1084453793521166373925051743246389631236498971026434804659658441378) else (if i < 1199 then 1058124113567897116968775588610955700285013021520199734178204631698 else 1031794433614627860012499433975521769333527072013964663696750822018)))) else (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then 1005464753661358603056223279340087838382041122507729593215297012338 else 979135073708089346099947124704653907430555173001494522733843202658) else (if i < 1203 then 952805393754820089143670970069219976479069223495259452252389392978 else 926475713801550832187394815433786045527583273989024381770935583298)) else (if i < 1206 then (if i < 1205 then 900146033848281575231118660798352114576097324482789311289481773618 else 873816353895012318274842506162918183624611374976554240808027963938) else (if i < 1207 then 847486673941743061318566351527484252673125425470319170326574154258 else 821156993988473804362290196892050321721639475964084099845120344578))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then 794827314035204547406014042256616390770153526457849029363666534898 else 768497634081935290449737887621182459818667576951613958882212725218) else (if i < 1211 then 742167954128666033493461732985748528867181627445378888400758915538 else 715838274175396776537185578350314597915695677939143817919305105858)) else (if i < 1214 then (if i < 1213 then 689508594222127519580909423714880666964209728432908747437851296178 else 663178914268858262624633269079446736012723778926673676956397486498) else (if i < 1215 then 636849234315589005668357114444012805061237829420438606474943676818 else 610519554362319748712080959808578874109751879914203535993489867138)))))

private def packedBlock38 (i : ℕ) : ℕ :=
  (if i < 1228 then (if i < 1222 then (if i < 1219 then (if i < 1217 then 584189874409050491755804805173144943158265930407968465512036057458 else (if i < 1218 then 557860194455781234799528650537711012206779980901733395030582247778 else 531530514502511977843252495902277081255294031395498324549128438098)) else (if i < 1220 then 505200834549242720886976341266843150303808081889263254067674628418 else (if i < 1221 then 478871154595973463930700186631409219352322132383028183586220818738 else 452541474642704206974424031995975288400836182876793113104767009058))) else (if i < 1225 then (if i < 1223 then 426211794689434950018147877360541357449350233370558042623313199378 else (if i < 1224 then 398236509739086364502104463060392805813396413200846962946532720898 else 371906829785817107545828308424958874861910462513948209755314716913)) else (if i < 1226 then 345577149832547850589552153789524943910424513007713139273860907233 else (if i < 1227 then 319247469879278593633275999154091012958938563501478068792407097553 else 292917789926009336676999844518657082007452613995242998310953287873)))) else (if i < 1234 then (if i < 1231 then (if i < 1229 then 266588109972740079720723689883223151055966664489007927829499478193 else (if i < 1230 then 240258430019470822764447535247789220104480714982772857348045668513 else 213928750066201565808171380612355289152994765476537786866591858833)) else (if i < 1232 then 187599070112932308851895225976921358201508815970302716385138049153 else (if i < 1233 then 161269390159663051895619071341487427250022866464067645903684239473 else 134939710206393794939342916706053496298536916957832575422230429793))) else (if i < 1237 then (if i < 1235 then 108610030253124537983066762070619565347050967451597504940776620113 else (if i < 1236 then 82280350299855281026790607435185634395565017945362434459322810433 else 55950670346586024070514452799751703444079068439127363977869000753)) else (if i < 1238 then 29620990393316767114238298164317772492593118932892293496415191073 else (if i < 1239 then 4936915437126838717729403193598462225575040090133232210288050193 else 16386)))))

def packed (i : ℕ) : ℕ :=
  (if i/32 < 19 then (if i/32 < 9 then (if i/32 < 4 then (if i/32 < 2 then (if i/32 < 1 then packedBlock0 i else packedBlock1 i) else (if i/32 < 3 then packedBlock2 i else packedBlock3 i)) else (if i/32 < 6 then (if i/32 < 5 then packedBlock4 i else packedBlock5 i) else (if i/32 < 7 then packedBlock6 i else (if i/32 < 8 then packedBlock7 i else packedBlock8 i)))) else (if i/32 < 14 then (if i/32 < 11 then (if i/32 < 10 then packedBlock9 i else packedBlock10 i) else (if i/32 < 12 then packedBlock11 i else (if i/32 < 13 then packedBlock12 i else packedBlock13 i))) else (if i/32 < 16 then (if i/32 < 15 then packedBlock14 i else packedBlock15 i) else (if i/32 < 17 then packedBlock16 i else (if i/32 < 18 then packedBlock17 i else packedBlock18 i))))) else (if i/32 < 29 then (if i/32 < 24 then (if i/32 < 21 then (if i/32 < 20 then packedBlock19 i else packedBlock20 i) else (if i/32 < 22 then packedBlock21 i else (if i/32 < 23 then packedBlock22 i else packedBlock23 i))) else (if i/32 < 26 then (if i/32 < 25 then packedBlock24 i else packedBlock25 i) else (if i/32 < 27 then packedBlock26 i else (if i/32 < 28 then packedBlock27 i else packedBlock28 i)))) else (if i/32 < 34 then (if i/32 < 31 then (if i/32 < 30 then packedBlock29 i else packedBlock30 i) else (if i/32 < 32 then packedBlock31 i else (if i/32 < 33 then packedBlock32 i else packedBlock33 i))) else (if i/32 < 36 then (if i/32 < 35 then packedBlock34 i else packedBlock35 i) else (if i/32 < 37 then packedBlock36 i else (if i/32 < 38 then packedBlock37 i else packedBlock38 i))))))
def cut (j : ℕ) : ℕ := (packed (j/16) / 2^(14*(j%16))) % 16384
def row (j : ℕ) : Bool := check fast (cut j) j
private theorem rows0 : Holds row 0 64 :=
  checked (s := 0) (n := 64) (by decide +kernel)

private theorem rows64 : Holds row 64 128 :=
  checked (s := 64) (n := 64) (by decide +kernel)

private theorem rows128 : Holds row 128 192 :=
  checked (s := 128) (n := 64) (by decide +kernel)

private theorem rows192 : Holds row 192 256 :=
  checked (s := 192) (n := 64) (by decide +kernel)

private theorem rows256 : Holds row 256 320 :=
  checked (s := 256) (n := 64) (by decide +kernel)

private theorem rows320 : Holds row 320 384 :=
  checked (s := 320) (n := 64) (by decide +kernel)

private theorem rows384 : Holds row 384 448 :=
  checked (s := 384) (n := 64) (by decide +kernel)

private theorem rows448 : Holds row 448 512 :=
  checked (s := 448) (n := 64) (by decide +kernel)

private theorem rows512 : Holds row 512 576 :=
  checked (s := 512) (n := 64) (by decide +kernel)

private theorem rows576 : Holds row 576 640 :=
  checked (s := 576) (n := 64) (by decide +kernel)

private theorem rows640 : Holds row 640 704 :=
  checked (s := 640) (n := 64) (by decide +kernel)

private theorem rows704 : Holds row 704 768 :=
  checked (s := 704) (n := 64) (by decide +kernel)

private theorem rows768 : Holds row 768 832 :=
  checked (s := 768) (n := 64) (by decide +kernel)

private theorem rows832 : Holds row 832 896 :=
  checked (s := 832) (n := 64) (by decide +kernel)

private theorem rows896 : Holds row 896 960 :=
  checked (s := 896) (n := 64) (by decide +kernel)

private theorem rows960 : Holds row 960 1024 :=
  checked (s := 960) (n := 64) (by decide +kernel)

private theorem rows1024 : Holds row 1024 1088 :=
  checked (s := 1024) (n := 64) (by decide +kernel)

private theorem rows1088 : Holds row 1088 1152 :=
  checked (s := 1088) (n := 64) (by decide +kernel)

private theorem rows1152 : Holds row 1152 1216 :=
  checked (s := 1152) (n := 64) (by decide +kernel)

private theorem rows1216 : Holds row 1216 1280 :=
  checked (s := 1216) (n := 64) (by decide +kernel)

private theorem rows1280 : Holds row 1280 1344 :=
  checked (s := 1280) (n := 64) (by decide +kernel)

private theorem rows1344 : Holds row 1344 1408 :=
  checked (s := 1344) (n := 64) (by decide +kernel)

private theorem rows1408 : Holds row 1408 1472 :=
  checked (s := 1408) (n := 64) (by decide +kernel)

private theorem rows1472 : Holds row 1472 1536 :=
  checked (s := 1472) (n := 64) (by decide +kernel)

private theorem rows1536 : Holds row 1536 1600 :=
  checked (s := 1536) (n := 64) (by decide +kernel)

private theorem rows1600 : Holds row 1600 1664 :=
  checked (s := 1600) (n := 64) (by decide +kernel)

private theorem rows1664 : Holds row 1664 1728 :=
  checked (s := 1664) (n := 64) (by decide +kernel)

private theorem rows1728 : Holds row 1728 1792 :=
  checked (s := 1728) (n := 64) (by decide +kernel)

private theorem rows1792 : Holds row 1792 1856 :=
  checked (s := 1792) (n := 64) (by decide +kernel)

private theorem rows1856 : Holds row 1856 1920 :=
  checked (s := 1856) (n := 64) (by decide +kernel)

private theorem rows1920 : Holds row 1920 1984 :=
  checked (s := 1920) (n := 64) (by decide +kernel)

private theorem rows1984 : Holds row 1984 2048 :=
  checked (s := 1984) (n := 64) (by decide +kernel)

private theorem rows2048 : Holds row 2048 2112 :=
  checked (s := 2048) (n := 64) (by decide +kernel)

private theorem rows2112 : Holds row 2112 2176 :=
  checked (s := 2112) (n := 64) (by decide +kernel)

private theorem rows2176 : Holds row 2176 2240 :=
  checked (s := 2176) (n := 64) (by decide +kernel)

private theorem rows2240 : Holds row 2240 2304 :=
  checked (s := 2240) (n := 64) (by decide +kernel)

private theorem rows2304 : Holds row 2304 2368 :=
  checked (s := 2304) (n := 64) (by decide +kernel)

private theorem rows2368 : Holds row 2368 2432 :=
  checked (s := 2368) (n := 64) (by decide +kernel)

private theorem rows2432 : Holds row 2432 2496 :=
  checked (s := 2432) (n := 64) (by decide +kernel)

private theorem rows2496 : Holds row 2496 2560 :=
  checked (s := 2496) (n := 64) (by decide +kernel)

private theorem rows2560 : Holds row 2560 2624 :=
  checked (s := 2560) (n := 64) (by decide +kernel)

private theorem rows2624 : Holds row 2624 2688 :=
  checked (s := 2624) (n := 64) (by decide +kernel)

private theorem rows2688 : Holds row 2688 2752 :=
  checked (s := 2688) (n := 64) (by decide +kernel)

private theorem rows2752 : Holds row 2752 2816 :=
  checked (s := 2752) (n := 64) (by decide +kernel)

private theorem rows2816 : Holds row 2816 2880 :=
  checked (s := 2816) (n := 64) (by decide +kernel)

private theorem rows2880 : Holds row 2880 2944 :=
  checked (s := 2880) (n := 64) (by decide +kernel)

private theorem rows2944 : Holds row 2944 3008 :=
  checked (s := 2944) (n := 64) (by decide +kernel)

private theorem rows3008 : Holds row 3008 3072 :=
  checked (s := 3008) (n := 64) (by decide +kernel)

private theorem rows3072 : Holds row 3072 3136 :=
  checked (s := 3072) (n := 64) (by decide +kernel)

private theorem rows3136 : Holds row 3136 3200 :=
  checked (s := 3136) (n := 64) (by decide +kernel)

private theorem rows3200 : Holds row 3200 3264 :=
  checked (s := 3200) (n := 64) (by decide +kernel)

private theorem rows3264 : Holds row 3264 3328 :=
  checked (s := 3264) (n := 64) (by decide +kernel)

private theorem rows3328 : Holds row 3328 3392 :=
  checked (s := 3328) (n := 64) (by decide +kernel)

private theorem rows3392 : Holds row 3392 3456 :=
  checked (s := 3392) (n := 64) (by decide +kernel)

private theorem rows3456 : Holds row 3456 3520 :=
  checked (s := 3456) (n := 64) (by decide +kernel)

private theorem rows3520 : Holds row 3520 3584 :=
  checked (s := 3520) (n := 64) (by decide +kernel)

private theorem rows3584 : Holds row 3584 3648 :=
  checked (s := 3584) (n := 64) (by decide +kernel)

private theorem rows3648 : Holds row 3648 3712 :=
  checked (s := 3648) (n := 64) (by decide +kernel)

private theorem rows3712 : Holds row 3712 3776 :=
  checked (s := 3712) (n := 64) (by decide +kernel)

private theorem rows3776 : Holds row 3776 3840 :=
  checked (s := 3776) (n := 64) (by decide +kernel)

private theorem rows3840 : Holds row 3840 3904 :=
  checked (s := 3840) (n := 64) (by decide +kernel)

private theorem rows3904 : Holds row 3904 3968 :=
  checked (s := 3904) (n := 64) (by decide +kernel)

private theorem rows3968 : Holds row 3968 4032 :=
  checked (s := 3968) (n := 64) (by decide +kernel)

private theorem rows4032 : Holds row 4032 4096 :=
  checked (s := 4032) (n := 64) (by decide +kernel)

private theorem rows4096 : Holds row 4096 4160 :=
  checked (s := 4096) (n := 64) (by decide +kernel)

private theorem rows4160 : Holds row 4160 4224 :=
  checked (s := 4160) (n := 64) (by decide +kernel)

private theorem rows4224 : Holds row 4224 4288 :=
  checked (s := 4224) (n := 64) (by decide +kernel)

private theorem rows4288 : Holds row 4288 4352 :=
  checked (s := 4288) (n := 64) (by decide +kernel)

private theorem rows4352 : Holds row 4352 4416 :=
  checked (s := 4352) (n := 64) (by decide +kernel)

private theorem rows4416 : Holds row 4416 4480 :=
  checked (s := 4416) (n := 64) (by decide +kernel)

private theorem rows4480 : Holds row 4480 4544 :=
  checked (s := 4480) (n := 64) (by decide +kernel)

private theorem rows4544 : Holds row 4544 4608 :=
  checked (s := 4544) (n := 64) (by decide +kernel)

private theorem rows4608 : Holds row 4608 4672 :=
  checked (s := 4608) (n := 64) (by decide +kernel)

private theorem rows4672 : Holds row 4672 4736 :=
  checked (s := 4672) (n := 64) (by decide +kernel)

private theorem rows4736 : Holds row 4736 4800 :=
  checked (s := 4736) (n := 64) (by decide +kernel)

private theorem rows4800 : Holds row 4800 4864 :=
  checked (s := 4800) (n := 64) (by decide +kernel)

private theorem rows4864 : Holds row 4864 4928 :=
  checked (s := 4864) (n := 64) (by decide +kernel)

private theorem rows4928 : Holds row 4928 4992 :=
  checked (s := 4928) (n := 64) (by decide +kernel)

private theorem rows4992 : Holds row 4992 5056 :=
  checked (s := 4992) (n := 64) (by decide +kernel)

private theorem rows5056 : Holds row 5056 5120 :=
  checked (s := 5056) (n := 64) (by decide +kernel)

private theorem rows5120 : Holds row 5120 5184 :=
  checked (s := 5120) (n := 64) (by decide +kernel)

private theorem rows5184 : Holds row 5184 5248 :=
  checked (s := 5184) (n := 64) (by decide +kernel)

private theorem rows5248 : Holds row 5248 5312 :=
  checked (s := 5248) (n := 64) (by decide +kernel)

private theorem rows5312 : Holds row 5312 5376 :=
  checked (s := 5312) (n := 64) (by decide +kernel)

private theorem rows5376 : Holds row 5376 5440 :=
  checked (s := 5376) (n := 64) (by decide +kernel)

private theorem rows5440 : Holds row 5440 5504 :=
  checked (s := 5440) (n := 64) (by decide +kernel)

private theorem rows5504 : Holds row 5504 5568 :=
  checked (s := 5504) (n := 64) (by decide +kernel)

private theorem rows5568 : Holds row 5568 5632 :=
  checked (s := 5568) (n := 64) (by decide +kernel)

private theorem rows5632 : Holds row 5632 5696 :=
  checked (s := 5632) (n := 64) (by decide +kernel)

private theorem rows5696 : Holds row 5696 5760 :=
  checked (s := 5696) (n := 64) (by decide +kernel)

private theorem rows5760 : Holds row 5760 5824 :=
  checked (s := 5760) (n := 64) (by decide +kernel)

private theorem rows5824 : Holds row 5824 5888 :=
  checked (s := 5824) (n := 64) (by decide +kernel)

private theorem rows5888 : Holds row 5888 5952 :=
  checked (s := 5888) (n := 64) (by decide +kernel)

private theorem rows5952 : Holds row 5952 6016 :=
  checked (s := 5952) (n := 64) (by decide +kernel)

private theorem rows6016 : Holds row 6016 6080 :=
  checked (s := 6016) (n := 64) (by decide +kernel)

private theorem rows6080 : Holds row 6080 6144 :=
  checked (s := 6080) (n := 64) (by decide +kernel)

private theorem rows6144 : Holds row 6144 6208 :=
  checked (s := 6144) (n := 64) (by decide +kernel)

private theorem rows6208 : Holds row 6208 6272 :=
  checked (s := 6208) (n := 64) (by decide +kernel)

private theorem rows6272 : Holds row 6272 6336 :=
  checked (s := 6272) (n := 64) (by decide +kernel)

private theorem rows6336 : Holds row 6336 6400 :=
  checked (s := 6336) (n := 64) (by decide +kernel)

private theorem rows6400 : Holds row 6400 6464 :=
  checked (s := 6400) (n := 64) (by decide +kernel)

private theorem rows6464 : Holds row 6464 6528 :=
  checked (s := 6464) (n := 64) (by decide +kernel)

private theorem rows6528 : Holds row 6528 6592 :=
  checked (s := 6528) (n := 64) (by decide +kernel)

private theorem rows6592 : Holds row 6592 6656 :=
  checked (s := 6592) (n := 64) (by decide +kernel)

private theorem rows6656 : Holds row 6656 6720 :=
  checked (s := 6656) (n := 64) (by decide +kernel)

private theorem rows6720 : Holds row 6720 6784 :=
  checked (s := 6720) (n := 64) (by decide +kernel)

private theorem rows6784 : Holds row 6784 6848 :=
  checked (s := 6784) (n := 64) (by decide +kernel)

private theorem rows6848 : Holds row 6848 6912 :=
  checked (s := 6848) (n := 64) (by decide +kernel)

private theorem rows6912 : Holds row 6912 6976 :=
  checked (s := 6912) (n := 64) (by decide +kernel)

private theorem rows6976 : Holds row 6976 7040 :=
  checked (s := 6976) (n := 64) (by decide +kernel)

private theorem rows7040 : Holds row 7040 7104 :=
  checked (s := 7040) (n := 64) (by decide +kernel)

private theorem rows7104 : Holds row 7104 7168 :=
  checked (s := 7104) (n := 64) (by decide +kernel)

private theorem rows7168 : Holds row 7168 7232 :=
  checked (s := 7168) (n := 64) (by decide +kernel)

private theorem rows7232 : Holds row 7232 7296 :=
  checked (s := 7232) (n := 64) (by decide +kernel)

private theorem rows7296 : Holds row 7296 7360 :=
  checked (s := 7296) (n := 64) (by decide +kernel)

private theorem rows7360 : Holds row 7360 7424 :=
  checked (s := 7360) (n := 64) (by decide +kernel)

private theorem rows7424 : Holds row 7424 7488 :=
  checked (s := 7424) (n := 64) (by decide +kernel)

private theorem rows7488 : Holds row 7488 7552 :=
  checked (s := 7488) (n := 64) (by decide +kernel)

private theorem rows7552 : Holds row 7552 7616 :=
  checked (s := 7552) (n := 64) (by decide +kernel)

private theorem rows7616 : Holds row 7616 7680 :=
  checked (s := 7616) (n := 64) (by decide +kernel)

private theorem rows7680 : Holds row 7680 7744 :=
  checked (s := 7680) (n := 64) (by decide +kernel)

private theorem rows7744 : Holds row 7744 7808 :=
  checked (s := 7744) (n := 64) (by decide +kernel)

private theorem rows7808 : Holds row 7808 7872 :=
  checked (s := 7808) (n := 64) (by decide +kernel)

private theorem rows7872 : Holds row 7872 7936 :=
  checked (s := 7872) (n := 64) (by decide +kernel)

private theorem rows7936 : Holds row 7936 8000 :=
  checked (s := 7936) (n := 64) (by decide +kernel)

private theorem rows8000 : Holds row 8000 8064 :=
  checked (s := 8000) (n := 64) (by decide +kernel)

private theorem rows8064 : Holds row 8064 8128 :=
  checked (s := 8064) (n := 64) (by decide +kernel)

private theorem rows8128 : Holds row 8128 8192 :=
  checked (s := 8128) (n := 64) (by decide +kernel)

private theorem rows8192 : Holds row 8192 8256 :=
  checked (s := 8192) (n := 64) (by decide +kernel)

private theorem rows8256 : Holds row 8256 8320 :=
  checked (s := 8256) (n := 64) (by decide +kernel)

private theorem rows8320 : Holds row 8320 8384 :=
  checked (s := 8320) (n := 64) (by decide +kernel)

private theorem rows8384 : Holds row 8384 8448 :=
  checked (s := 8384) (n := 64) (by decide +kernel)

private theorem rows8448 : Holds row 8448 8512 :=
  checked (s := 8448) (n := 64) (by decide +kernel)

private theorem rows8512 : Holds row 8512 8576 :=
  checked (s := 8512) (n := 64) (by decide +kernel)

private theorem rows8576 : Holds row 8576 8640 :=
  checked (s := 8576) (n := 64) (by decide +kernel)

private theorem rows8640 : Holds row 8640 8704 :=
  checked (s := 8640) (n := 64) (by decide +kernel)

private theorem rows8704 : Holds row 8704 8768 :=
  checked (s := 8704) (n := 64) (by decide +kernel)

private theorem rows8768 : Holds row 8768 8832 :=
  checked (s := 8768) (n := 64) (by decide +kernel)

private theorem rows8832 : Holds row 8832 8896 :=
  checked (s := 8832) (n := 64) (by decide +kernel)

private theorem rows8896 : Holds row 8896 8960 :=
  checked (s := 8896) (n := 64) (by decide +kernel)

private theorem rows8960 : Holds row 8960 9024 :=
  checked (s := 8960) (n := 64) (by decide +kernel)

private theorem rows9024 : Holds row 9024 9088 :=
  checked (s := 9024) (n := 64) (by decide +kernel)

private theorem rows9088 : Holds row 9088 9152 :=
  checked (s := 9088) (n := 64) (by decide +kernel)

private theorem rows9152 : Holds row 9152 9216 :=
  checked (s := 9152) (n := 64) (by decide +kernel)

private theorem rows9216 : Holds row 9216 9280 :=
  checked (s := 9216) (n := 64) (by decide +kernel)

private theorem rows9280 : Holds row 9280 9344 :=
  checked (s := 9280) (n := 64) (by decide +kernel)

private theorem rows9344 : Holds row 9344 9408 :=
  checked (s := 9344) (n := 64) (by decide +kernel)

private theorem rows9408 : Holds row 9408 9472 :=
  checked (s := 9408) (n := 64) (by decide +kernel)

private theorem rows9472 : Holds row 9472 9536 :=
  checked (s := 9472) (n := 64) (by decide +kernel)

private theorem rows9536 : Holds row 9536 9600 :=
  checked (s := 9536) (n := 64) (by decide +kernel)

private theorem rows9600 : Holds row 9600 9664 :=
  checked (s := 9600) (n := 64) (by decide +kernel)

private theorem rows9664 : Holds row 9664 9728 :=
  checked (s := 9664) (n := 64) (by decide +kernel)

private theorem rows9728 : Holds row 9728 9792 :=
  checked (s := 9728) (n := 64) (by decide +kernel)

private theorem rows9792 : Holds row 9792 9856 :=
  checked (s := 9792) (n := 64) (by decide +kernel)

private theorem rows9856 : Holds row 9856 9920 :=
  checked (s := 9856) (n := 64) (by decide +kernel)

private theorem rows9920 : Holds row 9920 9984 :=
  checked (s := 9920) (n := 64) (by decide +kernel)

private theorem rows9984 : Holds row 9984 10048 :=
  checked (s := 9984) (n := 64) (by decide +kernel)

private theorem rows10048 : Holds row 10048 10112 :=
  checked (s := 10048) (n := 64) (by decide +kernel)

private theorem rows10112 : Holds row 10112 10176 :=
  checked (s := 10112) (n := 64) (by decide +kernel)

private theorem rows10176 : Holds row 10176 10240 :=
  checked (s := 10176) (n := 64) (by decide +kernel)

private theorem rows10240 : Holds row 10240 10304 :=
  checked (s := 10240) (n := 64) (by decide +kernel)

private theorem rows10304 : Holds row 10304 10368 :=
  checked (s := 10304) (n := 64) (by decide +kernel)

private theorem rows10368 : Holds row 10368 10432 :=
  checked (s := 10368) (n := 64) (by decide +kernel)

private theorem rows10432 : Holds row 10432 10496 :=
  checked (s := 10432) (n := 64) (by decide +kernel)

private theorem rows10496 : Holds row 10496 10560 :=
  checked (s := 10496) (n := 64) (by decide +kernel)

private theorem rows10560 : Holds row 10560 10624 :=
  checked (s := 10560) (n := 64) (by decide +kernel)

private theorem rows10624 : Holds row 10624 10688 :=
  checked (s := 10624) (n := 64) (by decide +kernel)

private theorem rows10688 : Holds row 10688 10752 :=
  checked (s := 10688) (n := 64) (by decide +kernel)

private theorem rows10752 : Holds row 10752 10816 :=
  checked (s := 10752) (n := 64) (by decide +kernel)

private theorem rows10816 : Holds row 10816 10880 :=
  checked (s := 10816) (n := 64) (by decide +kernel)

private theorem rows10880 : Holds row 10880 10944 :=
  checked (s := 10880) (n := 64) (by decide +kernel)

private theorem rows10944 : Holds row 10944 11008 :=
  checked (s := 10944) (n := 64) (by decide +kernel)

private theorem rows11008 : Holds row 11008 11072 :=
  checked (s := 11008) (n := 64) (by decide +kernel)

private theorem rows11072 : Holds row 11072 11136 :=
  checked (s := 11072) (n := 64) (by decide +kernel)

private theorem rows11136 : Holds row 11136 11200 :=
  checked (s := 11136) (n := 64) (by decide +kernel)

private theorem rows11200 : Holds row 11200 11264 :=
  checked (s := 11200) (n := 64) (by decide +kernel)

private theorem rows11264 : Holds row 11264 11328 :=
  checked (s := 11264) (n := 64) (by decide +kernel)

private theorem rows11328 : Holds row 11328 11392 :=
  checked (s := 11328) (n := 64) (by decide +kernel)

private theorem rows11392 : Holds row 11392 11456 :=
  checked (s := 11392) (n := 64) (by decide +kernel)

private theorem rows11456 : Holds row 11456 11520 :=
  checked (s := 11456) (n := 64) (by decide +kernel)

private theorem rows11520 : Holds row 11520 11584 :=
  checked (s := 11520) (n := 64) (by decide +kernel)

private theorem rows11584 : Holds row 11584 11648 :=
  checked (s := 11584) (n := 64) (by decide +kernel)

private theorem rows11648 : Holds row 11648 11712 :=
  checked (s := 11648) (n := 64) (by decide +kernel)

private theorem rows11712 : Holds row 11712 11776 :=
  checked (s := 11712) (n := 64) (by decide +kernel)

private theorem rows11776 : Holds row 11776 11840 :=
  checked (s := 11776) (n := 64) (by decide +kernel)

private theorem rows11840 : Holds row 11840 11904 :=
  checked (s := 11840) (n := 64) (by decide +kernel)

private theorem rows11904 : Holds row 11904 11968 :=
  checked (s := 11904) (n := 64) (by decide +kernel)

private theorem rows11968 : Holds row 11968 12032 :=
  checked (s := 11968) (n := 64) (by decide +kernel)

private theorem rows12032 : Holds row 12032 12096 :=
  checked (s := 12032) (n := 64) (by decide +kernel)

private theorem rows12096 : Holds row 12096 12160 :=
  checked (s := 12096) (n := 64) (by decide +kernel)

private theorem rows12160 : Holds row 12160 12224 :=
  checked (s := 12160) (n := 64) (by decide +kernel)

private theorem rows12224 : Holds row 12224 12288 :=
  checked (s := 12224) (n := 64) (by decide +kernel)

private theorem rows12288 : Holds row 12288 12352 :=
  checked (s := 12288) (n := 64) (by decide +kernel)

private theorem rows12352 : Holds row 12352 12416 :=
  checked (s := 12352) (n := 64) (by decide +kernel)

private theorem rows12416 : Holds row 12416 12480 :=
  checked (s := 12416) (n := 64) (by decide +kernel)

private theorem rows12480 : Holds row 12480 12544 :=
  checked (s := 12480) (n := 64) (by decide +kernel)

private theorem rows12544 : Holds row 12544 12608 :=
  checked (s := 12544) (n := 64) (by decide +kernel)

private theorem rows12608 : Holds row 12608 12672 :=
  checked (s := 12608) (n := 64) (by decide +kernel)

private theorem rows12672 : Holds row 12672 12736 :=
  checked (s := 12672) (n := 64) (by decide +kernel)

private theorem rows12736 : Holds row 12736 12800 :=
  checked (s := 12736) (n := 64) (by decide +kernel)

private theorem rows12800 : Holds row 12800 12864 :=
  checked (s := 12800) (n := 64) (by decide +kernel)

private theorem rows12864 : Holds row 12864 12928 :=
  checked (s := 12864) (n := 64) (by decide +kernel)

private theorem rows12928 : Holds row 12928 12992 :=
  checked (s := 12928) (n := 64) (by decide +kernel)

private theorem rows12992 : Holds row 12992 13056 :=
  checked (s := 12992) (n := 64) (by decide +kernel)

private theorem rows13056 : Holds row 13056 13120 :=
  checked (s := 13056) (n := 64) (by decide +kernel)

private theorem rows13120 : Holds row 13120 13184 :=
  checked (s := 13120) (n := 64) (by decide +kernel)

private theorem rows13184 : Holds row 13184 13248 :=
  checked (s := 13184) (n := 64) (by decide +kernel)

private theorem rows13248 : Holds row 13248 13312 :=
  checked (s := 13248) (n := 64) (by decide +kernel)

private theorem rows13312 : Holds row 13312 13376 :=
  checked (s := 13312) (n := 64) (by decide +kernel)

private theorem rows13376 : Holds row 13376 13440 :=
  checked (s := 13376) (n := 64) (by decide +kernel)

private theorem rows13440 : Holds row 13440 13504 :=
  checked (s := 13440) (n := 64) (by decide +kernel)

private theorem rows13504 : Holds row 13504 13568 :=
  checked (s := 13504) (n := 64) (by decide +kernel)

private theorem rows13568 : Holds row 13568 13632 :=
  checked (s := 13568) (n := 64) (by decide +kernel)

private theorem rows13632 : Holds row 13632 13696 :=
  checked (s := 13632) (n := 64) (by decide +kernel)

private theorem rows13696 : Holds row 13696 13760 :=
  checked (s := 13696) (n := 64) (by decide +kernel)

private theorem rows13760 : Holds row 13760 13824 :=
  checked (s := 13760) (n := 64) (by decide +kernel)

private theorem rows13824 : Holds row 13824 13888 :=
  checked (s := 13824) (n := 64) (by decide +kernel)

private theorem rows13888 : Holds row 13888 13952 :=
  checked (s := 13888) (n := 64) (by decide +kernel)

private theorem rows13952 : Holds row 13952 14016 :=
  checked (s := 13952) (n := 64) (by decide +kernel)

private theorem rows14016 : Holds row 14016 14080 :=
  checked (s := 14016) (n := 64) (by decide +kernel)

private theorem rows14080 : Holds row 14080 14144 :=
  checked (s := 14080) (n := 64) (by decide +kernel)

private theorem rows14144 : Holds row 14144 14208 :=
  checked (s := 14144) (n := 64) (by decide +kernel)

private theorem rows14208 : Holds row 14208 14272 :=
  checked (s := 14208) (n := 64) (by decide +kernel)

private theorem rows14272 : Holds row 14272 14336 :=
  checked (s := 14272) (n := 64) (by decide +kernel)

private theorem rows14336 : Holds row 14336 14400 :=
  checked (s := 14336) (n := 64) (by decide +kernel)

private theorem rows14400 : Holds row 14400 14464 :=
  checked (s := 14400) (n := 64) (by decide +kernel)

private theorem rows14464 : Holds row 14464 14528 :=
  checked (s := 14464) (n := 64) (by decide +kernel)

private theorem rows14528 : Holds row 14528 14592 :=
  checked (s := 14528) (n := 64) (by decide +kernel)

private theorem rows14592 : Holds row 14592 14656 :=
  checked (s := 14592) (n := 64) (by decide +kernel)

private theorem rows14656 : Holds row 14656 14720 :=
  checked (s := 14656) (n := 64) (by decide +kernel)

private theorem rows14720 : Holds row 14720 14784 :=
  checked (s := 14720) (n := 64) (by decide +kernel)

private theorem rows14784 : Holds row 14784 14848 :=
  checked (s := 14784) (n := 64) (by decide +kernel)

private theorem rows14848 : Holds row 14848 14912 :=
  checked (s := 14848) (n := 64) (by decide +kernel)

private theorem rows14912 : Holds row 14912 14976 :=
  checked (s := 14912) (n := 64) (by decide +kernel)

private theorem rows14976 : Holds row 14976 15040 :=
  checked (s := 14976) (n := 64) (by decide +kernel)

private theorem rows15040 : Holds row 15040 15104 :=
  checked (s := 15040) (n := 64) (by decide +kernel)

private theorem rows15104 : Holds row 15104 15168 :=
  checked (s := 15104) (n := 64) (by decide +kernel)

private theorem rows15168 : Holds row 15168 15232 :=
  checked (s := 15168) (n := 64) (by decide +kernel)

private theorem rows15232 : Holds row 15232 15296 :=
  checked (s := 15232) (n := 64) (by decide +kernel)

private theorem rows15296 : Holds row 15296 15360 :=
  checked (s := 15296) (n := 64) (by decide +kernel)

private theorem rows15360 : Holds row 15360 15424 :=
  checked (s := 15360) (n := 64) (by decide +kernel)

private theorem rows15424 : Holds row 15424 15488 :=
  checked (s := 15424) (n := 64) (by decide +kernel)

private theorem rows15488 : Holds row 15488 15552 :=
  checked (s := 15488) (n := 64) (by decide +kernel)

private theorem rows15552 : Holds row 15552 15616 :=
  checked (s := 15552) (n := 64) (by decide +kernel)

private theorem rows15616 : Holds row 15616 15680 :=
  checked (s := 15616) (n := 64) (by decide +kernel)

private theorem rows15680 : Holds row 15680 15744 :=
  checked (s := 15680) (n := 64) (by decide +kernel)

private theorem rows15744 : Holds row 15744 15808 :=
  checked (s := 15744) (n := 64) (by decide +kernel)

private theorem rows15808 : Holds row 15808 15872 :=
  checked (s := 15808) (n := 64) (by decide +kernel)

private theorem rows15872 : Holds row 15872 15936 :=
  checked (s := 15872) (n := 64) (by decide +kernel)

private theorem rows15936 : Holds row 15936 16000 :=
  checked (s := 15936) (n := 64) (by decide +kernel)

private theorem rows16000 : Holds row 16000 16064 :=
  checked (s := 16000) (n := 64) (by decide +kernel)

private theorem rows16064 : Holds row 16064 16128 :=
  checked (s := 16064) (n := 64) (by decide +kernel)

private theorem rows16128 : Holds row 16128 16192 :=
  checked (s := 16128) (n := 64) (by decide +kernel)

private theorem rows16192 : Holds row 16192 16256 :=
  checked (s := 16192) (n := 64) (by decide +kernel)

private theorem rows16256 : Holds row 16256 16320 :=
  checked (s := 16256) (n := 64) (by decide +kernel)

private theorem rows16320 : Holds row 16320 16384 :=
  checked (s := 16320) (n := 64) (by decide +kernel)

private theorem rows16384 : Holds row 16384 16448 :=
  checked (s := 16384) (n := 64) (by decide +kernel)

private theorem rows16448 : Holds row 16448 16512 :=
  checked (s := 16448) (n := 64) (by decide +kernel)

private theorem rows16512 : Holds row 16512 16576 :=
  checked (s := 16512) (n := 64) (by decide +kernel)

private theorem rows16576 : Holds row 16576 16640 :=
  checked (s := 16576) (n := 64) (by decide +kernel)

private theorem rows16640 : Holds row 16640 16704 :=
  checked (s := 16640) (n := 64) (by decide +kernel)

private theorem rows16704 : Holds row 16704 16768 :=
  checked (s := 16704) (n := 64) (by decide +kernel)

private theorem rows16768 : Holds row 16768 16832 :=
  checked (s := 16768) (n := 64) (by decide +kernel)

private theorem rows16832 : Holds row 16832 16896 :=
  checked (s := 16832) (n := 64) (by decide +kernel)

private theorem rows16896 : Holds row 16896 16960 :=
  checked (s := 16896) (n := 64) (by decide +kernel)

private theorem rows16960 : Holds row 16960 17024 :=
  checked (s := 16960) (n := 64) (by decide +kernel)

private theorem rows17024 : Holds row 17024 17088 :=
  checked (s := 17024) (n := 64) (by decide +kernel)

private theorem rows17088 : Holds row 17088 17152 :=
  checked (s := 17088) (n := 64) (by decide +kernel)

private theorem rows17152 : Holds row 17152 17216 :=
  checked (s := 17152) (n := 64) (by decide +kernel)

private theorem rows17216 : Holds row 17216 17280 :=
  checked (s := 17216) (n := 64) (by decide +kernel)

private theorem rows17280 : Holds row 17280 17344 :=
  checked (s := 17280) (n := 64) (by decide +kernel)

private theorem rows17344 : Holds row 17344 17408 :=
  checked (s := 17344) (n := 64) (by decide +kernel)

private theorem rows17408 : Holds row 17408 17472 :=
  checked (s := 17408) (n := 64) (by decide +kernel)

private theorem rows17472 : Holds row 17472 17536 :=
  checked (s := 17472) (n := 64) (by decide +kernel)

private theorem rows17536 : Holds row 17536 17600 :=
  checked (s := 17536) (n := 64) (by decide +kernel)

private theorem rows17600 : Holds row 17600 17664 :=
  checked (s := 17600) (n := 64) (by decide +kernel)

private theorem rows17664 : Holds row 17664 17728 :=
  checked (s := 17664) (n := 64) (by decide +kernel)

private theorem rows17728 : Holds row 17728 17792 :=
  checked (s := 17728) (n := 64) (by decide +kernel)

private theorem rows17792 : Holds row 17792 17856 :=
  checked (s := 17792) (n := 64) (by decide +kernel)

private theorem rows17856 : Holds row 17856 17920 :=
  checked (s := 17856) (n := 64) (by decide +kernel)

private theorem rows17920 : Holds row 17920 17984 :=
  checked (s := 17920) (n := 64) (by decide +kernel)

private theorem rows17984 : Holds row 17984 18048 :=
  checked (s := 17984) (n := 64) (by decide +kernel)

private theorem rows18048 : Holds row 18048 18112 :=
  checked (s := 18048) (n := 64) (by decide +kernel)

private theorem rows18112 : Holds row 18112 18176 :=
  checked (s := 18112) (n := 64) (by decide +kernel)

private theorem rows18176 : Holds row 18176 18240 :=
  checked (s := 18176) (n := 64) (by decide +kernel)

private theorem rows18240 : Holds row 18240 18304 :=
  checked (s := 18240) (n := 64) (by decide +kernel)

private theorem rows18304 : Holds row 18304 18368 :=
  checked (s := 18304) (n := 64) (by decide +kernel)

private theorem rows18368 : Holds row 18368 18432 :=
  checked (s := 18368) (n := 64) (by decide +kernel)

private theorem rows18432 : Holds row 18432 18496 :=
  checked (s := 18432) (n := 64) (by decide +kernel)

private theorem rows18496 : Holds row 18496 18560 :=
  checked (s := 18496) (n := 64) (by decide +kernel)

private theorem rows18560 : Holds row 18560 18624 :=
  checked (s := 18560) (n := 64) (by decide +kernel)

private theorem rows18624 : Holds row 18624 18688 :=
  checked (s := 18624) (n := 64) (by decide +kernel)

private theorem rows18688 : Holds row 18688 18752 :=
  checked (s := 18688) (n := 64) (by decide +kernel)

private theorem rows18752 : Holds row 18752 18816 :=
  checked (s := 18752) (n := 64) (by decide +kernel)

private theorem rows18816 : Holds row 18816 18880 :=
  checked (s := 18816) (n := 64) (by decide +kernel)

private theorem rows18880 : Holds row 18880 18944 :=
  checked (s := 18880) (n := 64) (by decide +kernel)

private theorem rows18944 : Holds row 18944 19008 :=
  checked (s := 18944) (n := 64) (by decide +kernel)

private theorem rows19008 : Holds row 19008 19072 :=
  checked (s := 19008) (n := 64) (by decide +kernel)

private theorem rows19072 : Holds row 19072 19136 :=
  checked (s := 19072) (n := 64) (by decide +kernel)

private theorem rows19136 : Holds row 19136 19200 :=
  checked (s := 19136) (n := 64) (by decide +kernel)

private theorem rows19200 : Holds row 19200 19264 :=
  checked (s := 19200) (n := 64) (by decide +kernel)

private theorem rows19264 : Holds row 19264 19328 :=
  checked (s := 19264) (n := 64) (by decide +kernel)

private theorem rows19328 : Holds row 19328 19392 :=
  checked (s := 19328) (n := 64) (by decide +kernel)

private theorem rows19392 : Holds row 19392 19456 :=
  checked (s := 19392) (n := 64) (by decide +kernel)

private theorem rows19456 : Holds row 19456 19520 :=
  checked (s := 19456) (n := 64) (by decide +kernel)

private theorem rows19520 : Holds row 19520 19584 :=
  checked (s := 19520) (n := 64) (by decide +kernel)

private theorem rows19584 : Holds row 19584 19648 :=
  checked (s := 19584) (n := 64) (by decide +kernel)

private theorem rows19648 : Holds row 19648 19712 :=
  checked (s := 19648) (n := 64) (by decide +kernel)

private theorem rows19712 : Holds row 19712 19776 :=
  checked (s := 19712) (n := 64) (by decide +kernel)

private theorem rows19776 : Holds row 19776 19826 :=
  checked (s := 19776) (n := 50) (by decide +kernel)

theorem rows_all : Holds row 0 19826 :=
  (join (join (join (join (join (join (join (join rows0 rows64) (join rows128 rows192)) (join (join rows256 rows320) (join rows384 (join rows448 rows512)))) (join (join (join rows576 rows640) (join rows704 (join rows768 rows832))) (join (join rows896 rows960) (join rows1024 (join rows1088 rows1152))))) (join (join (join (join rows1216 rows1280) (join rows1344 rows1408)) (join (join rows1472 rows1536) (join rows1600 (join rows1664 rows1728)))) (join (join (join rows1792 rows1856) (join rows1920 (join rows1984 rows2048))) (join (join rows2112 rows2176) (join rows2240 (join rows2304 rows2368)))))) (join (join (join (join (join rows2432 rows2496) (join rows2560 rows2624)) (join (join rows2688 rows2752) (join rows2816 (join rows2880 rows2944)))) (join (join (join rows3008 rows3072) (join rows3136 (join rows3200 rows3264))) (join (join rows3328 rows3392) (join rows3456 (join rows3520 rows3584))))) (join (join (join (join rows3648 rows3712) (join rows3776 (join rows3840 rows3904))) (join (join rows3968 rows4032) (join rows4096 (join rows4160 rows4224)))) (join (join (join rows4288 rows4352) (join rows4416 (join rows4480 rows4544))) (join (join rows4608 rows4672) (join rows4736 (join rows4800 rows4864))))))) (join (join (join (join (join (join rows4928 rows4992) (join rows5056 rows5120)) (join (join rows5184 rows5248) (join rows5312 (join rows5376 rows5440)))) (join (join (join rows5504 rows5568) (join rows5632 (join rows5696 rows5760))) (join (join rows5824 rows5888) (join rows5952 (join rows6016 rows6080))))) (join (join (join (join rows6144 rows6208) (join rows6272 (join rows6336 rows6400))) (join (join rows6464 rows6528) (join rows6592 (join rows6656 rows6720)))) (join (join (join rows6784 rows6848) (join rows6912 (join rows6976 rows7040))) (join (join rows7104 rows7168) (join rows7232 (join rows7296 rows7360)))))) (join (join (join (join (join rows7424 rows7488) (join rows7552 rows7616)) (join (join rows7680 rows7744) (join rows7808 (join rows7872 rows7936)))) (join (join (join rows8000 rows8064) (join rows8128 (join rows8192 rows8256))) (join (join rows8320 rows8384) (join rows8448 (join rows8512 rows8576))))) (join (join (join (join rows8640 rows8704) (join rows8768 (join rows8832 rows8896))) (join (join rows8960 rows9024) (join rows9088 (join rows9152 rows9216)))) (join (join (join rows9280 rows9344) (join rows9408 (join rows9472 rows9536))) (join (join rows9600 rows9664) (join rows9728 (join rows9792 rows9856)))))))) (join (join (join (join (join (join (join rows9920 rows9984) (join rows10048 rows10112)) (join (join rows10176 rows10240) (join rows10304 (join rows10368 rows10432)))) (join (join (join rows10496 rows10560) (join rows10624 (join rows10688 rows10752))) (join (join rows10816 rows10880) (join rows10944 (join rows11008 rows11072))))) (join (join (join (join rows11136 rows11200) (join rows11264 rows11328)) (join (join rows11392 rows11456) (join rows11520 (join rows11584 rows11648)))) (join (join (join rows11712 rows11776) (join rows11840 (join rows11904 rows11968))) (join (join rows12032 rows12096) (join rows12160 (join rows12224 rows12288)))))) (join (join (join (join (join rows12352 rows12416) (join rows12480 rows12544)) (join (join rows12608 rows12672) (join rows12736 (join rows12800 rows12864)))) (join (join (join rows12928 rows12992) (join rows13056 (join rows13120 rows13184))) (join (join rows13248 rows13312) (join rows13376 (join rows13440 rows13504))))) (join (join (join (join rows13568 rows13632) (join rows13696 (join rows13760 rows13824))) (join (join rows13888 rows13952) (join rows14016 (join rows14080 rows14144)))) (join (join (join rows14208 rows14272) (join rows14336 (join rows14400 rows14464))) (join (join rows14528 rows14592) (join rows14656 (join rows14720 rows14784))))))) (join (join (join (join (join (join rows14848 rows14912) (join rows14976 rows15040)) (join (join rows15104 rows15168) (join rows15232 (join rows15296 rows15360)))) (join (join (join rows15424 rows15488) (join rows15552 (join rows15616 rows15680))) (join (join rows15744 rows15808) (join rows15872 (join rows15936 rows16000))))) (join (join (join (join rows16064 rows16128) (join rows16192 (join rows16256 rows16320))) (join (join rows16384 rows16448) (join rows16512 (join rows16576 rows16640)))) (join (join (join rows16704 rows16768) (join rows16832 (join rows16896 rows16960))) (join (join rows17024 rows17088) (join rows17152 (join rows17216 rows17280)))))) (join (join (join (join (join rows17344 rows17408) (join rows17472 rows17536)) (join (join rows17600 rows17664) (join rows17728 (join rows17792 rows17856)))) (join (join (join rows17920 rows17984) (join rows18048 (join rows18112 rows18176))) (join (join rows18240 rows18304) (join rows18368 (join rows18432 rows18496))))) (join (join (join (join rows18560 rows18624) (join rows18688 (join rows18752 rows18816))) (join (join rows18880 rows18944) (join rows19008 (join rows19072 rows19136)))) (join (join (join rows19200 rows19264) (join rows19328 (join rows19392 rows19456))) (join (join rows19520 rows19584) (join rows19648 (join rows19712 rows19776)))))))))

end OMA.CompassFast
end

section
namespace OMA.CompassFast

open OMA.CompassGrid OMA.CompassCheck

theorem check_point_of_fast {l j : ℕ} (hl : l < 16384) (hj : j < 19826)
    (h : check fast l j = true) : check point l j = true := by
  have hu : upperIndex j l ≤ 40000 := by unfold upperIndex; split <;> omega
  unfold check at h ⊢
  apply decide_eq_true
  have hp := of_decide_eq_true h
  simp only [lower, upper, vx, vy, rad] at hp ⊢
  simpa only [fast_eq (k:=1) (by decide), fast_eq (k:=265) (by decide),
    fast_eq (k:=2*j+265) (by omega), fast_eq (k:=l) (by omega),
    fast_eq (k:=upperIndex j l) hu] using hp

end OMA.CompassFast
end

section
namespace OMA.CompassFast

open OMA.CompassGrid OMA.CompassDimensions OMA.DigonCoords

theorem actual_dimensions : Dimensions (radius 1) (radius 9648) (radius 9673) := by
  apply actual_of_points
  · rw [← fast_eq (k:=1) (by decide)]
    decide +kernel
  · rw [← fast_eq (k:=9648) (by decide)]
    decide +kernel
  · rw [← fast_eq (k:=9673) (by decide)]
    decide +kernel

end OMA.CompassFast
end

section
namespace OMA.CompassFast

open OMA.CompassGrid OMA.CompassCheck

theorem all_centers (j : ℕ) (hj : j < 19826) : ∃ l, check point l j = true := by
  refine ⟨cut j, check_point_of_fast ?_ hj ?_⟩
  · exact Nat.mod_lt _ (by decide)
  · exact rows_all j (Nat.zero_le _) hj

end OMA.CompassFast

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359061.main) :=
  OMA.CompassWitness.refutes_conjecture
    (OMA.CompassWitness.counterexample OMA.CompassFast.all_centers OMA.CompassFast.actual_dimensions)
end
