import OMAStatements.S_isospectral_two_point_planar_crystals_are_congruent

/-!
# Rigidity of two-point planar crystals

Wang and Torquato, Can one hear the shape of a crystal? (arXiv:2502.02819).
This proves the two-point rigidity assertion in the plane.

* TwoCore to MatchSolve. Use a reduced basis (a,0),(s,h) and translate
  with basis coefficients (-u,v). Work with squared radii. Orbit records
  the isometries allowed by the shape, including the hexagonal case.
* PSBasic to PS. Apply one-dimensional Gaussian summation twice. In two
  dimensions a rotated and rescaled reciprocal lattice is the original
  lattice. Each vector (m,n) acquires weight 1+cos(2π(mv+nu)).
  Isolate each shell by a bounded polynomial cutoff and a limit.
* ShellBasics to ShellSecond. Identify the relevant vectors on short
  shells and the possible contributions of the horizontal row.
* Edges to Identify. Nonnegative weights can vanish. Separate shifts
  of order two by comparing primal multiplicities and dual weights.
  For other shifts a mismatch of minima or shears forces a visible
  shell into a gap. Recover the shift up to the isometries of the basis.
* GeoBase to GeoFinish. Construct the charts, implement each symmetry,
  handle ordinary lattices and return an isometry of the entire plane.
-/

/-! ## TwoCore -/

section
noncomputable section
namespace Two
open Real
def Q (a s h u v : ℝ) (z : ℤ × ℤ) : ℝ :=
  (a * (z.1 - u) + s * (z.2 + v)) ^ 2 + (h * (z.2 + v)) ^ 2
def J (u v : ℝ) (z : ℤ × ℤ) : ℝ := 1 + cos (2 * π * (z.1 * v + z.2 * u))
def cnt (a s h u v d : ℝ) : ℝ := ∑' z : ℤ × ℤ, if Q a s h u v z = d then (1:ℝ) else 0
def wt (a s h u v d : ℝ) : ℝ := ∑' z : ℤ × ℤ, if Q a s h 0 0 z = d then J u v z else 0
structure Cell where
  a : ℝ
  s : ℝ
  h : ℝ
  u : ℝ
  v : ℝ
  ha : 0 < a
  hs : 0 ≤ s
  hs' : 2 * s ≤ a
  hh : 0 < h
  hp : a ^ 2 ≤ s ^ 2 + h ^ 2

namespace Cell
variable (c : Cell)
def A := c.a * c.h
def p := c.s ^ 2 + c.h ^ 2
def b := (c.s - c.a) ^ 2 + c.h ^ 2
def W := wt c.a c.s c.h c.u c.v
def T := cnt c.a c.s c.h c.u c.v
def L := cnt c.a c.s c.h 0 0
def P (d : ℝ) := c.L d + c.T d
def Half := (∃ m : ℤ, 2*c.u = m) ∧ (∃ n : ℤ, 2*c.v = n)
end Cell
end Two
end
end

/-! ## TwoOrbit -/

section
namespace Two
def Mod1 (x y : ℝ) : Prop := ∃ n : ℤ, x = y + n
inductive Orbit (a s h : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
| mod {u v x y : ℝ} (hu : Mod1 u x) (hv : Mod1 v y) : Orbit a s h u v x y
| neg (u v : ℝ) : Orbit a s h u v (-u) (-v)
| rect (hs : s = 0) (u v : ℝ) : Orbit a s h u v (-u) v
| shear (hs : 2*s=a) (u v : ℝ) : Orbit a s h u v (v-u) v
| swap (hp : s^2+h^2=a^2) (u v : ℝ) : Orbit a s h u v v u
| trans {u v x y m n : ℝ} : Orbit a s h u v x y → Orbit a s h x y m n → Orbit a s h u v m n

end Two
end

/-! ## Phases -/

section
noncomputable section
open Real
namespace Two
def C (x : ℝ) := cos (2*π*x)
theorem Cneg (x : ℝ) : C (-x) = C x := by simp [C]
theorem Csub (x y : ℝ) : C (x-y) = C (y-x) := by rw [← Cneg (x-y), neg_sub]
theorem Cadd (x y : ℝ) : C (x+y) + C (x-y) = 2*C x*C y := by
  unfold C
  rw [mul_add, mul_sub, cos_add, cos_sub]
  ring
theorem Cdouble (x : ℝ) : C (2*x) = 2*C x^2-1 := by
  unfold C
  rw [mul_left_comm, cos_two_mul]

theorem Cmod {x y : ℝ} (h : C x = C y) : Mod1 x y ∨ Mod1 x (-y) := by
  unfold C at h
  have hh := cos_sub_cos (2*π*x) (2*π*y)
  rw [h, sub_self] at hh
  rcases mul_eq_zero.mp hh.symm with h' | h'
  · rcases mul_eq_zero.mp h' with h' | h'
    · norm_num at h'
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h'
    right
    refine ⟨n, mul_right_cancel₀ pi_ne_zero ?_⟩
    linarith
  · obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h'
    left
    refine ⟨n, mul_right_cancel₀ pi_ne_zero ?_⟩
    linarith
theorem C_of_mod {x y : ℝ} (h : Mod1 x y) : C x = C y := by
  obtain ⟨n,rfl⟩ := h
  unfold C
  rw [mul_add, mul_comm (2*π) (n:ℝ), cos_add_int_mul_two_pi]
theorem C_half {x : ℝ} : (∃ n : ℤ, 2*x = n) ↔ C x = 1 ∨ C x = -1 := by
  unfold C
  rw [← sin_eq_zero_iff_cos_eq,sin_eq_zero_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,by rw [← h];ring⟩
  · rintro ⟨n,h⟩
    exact ⟨n,mul_right_cancel₀ pi_ne_zero (by linarith)⟩
theorem C_int {x : ℝ} : (∃ n : ℤ, x = n) ↔ C x = 1 := by
  unfold C
  rw [cos_eq_one_iff]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,mul_comm _ _⟩
  · rintro ⟨n,h⟩
    exact ⟨n,mul_left_cancel₀ (show 2*π ≠ 0 by positivity) (by linarith)⟩

namespace Orbit
variable {a s h u v x y : ℝ}
theorem back (o : Orbit a s h u v x y) : Orbit a s h x y u v := by
  induction o with
  | mod h₁ h₂ =>
    obtain ⟨i,rfl⟩ := h₁
    obtain ⟨j,rfl⟩ := h₂
    exact mod ⟨-i,by push_cast; ring⟩ ⟨-j,by push_cast; ring⟩
  | neg u v => simpa using neg (a:=a) (s:=s) (h:=h) (-u) (-v)
  | rect e u v => simpa using rect (h:=h) (a:=a) e (-u) v
  | shear e u v => simpa using shear (h:=h) e (v-u) v
  | swap e u v => exact swap e v u
  | trans _ _ i j => exact j.trans i
end Orbit
end Two
end
end

/-! ## MatchPh -/

section
noncomputable section
open Real
namespace Two
namespace Orbit
variable {a s h u v x y : ℝ}
theorem plusmod (hu : Mod1 u x) (hv : Mod1 v y) :
    Orbit a s h u v x y := mod hu hv
theorem minusmod (hu : Mod1 u (-x)) (hv : Mod1 v (-y)) :
    Orbit a s h u v x y := (mod hu hv).trans (neg x y).back
theorem agree₁ (hu : Mod1 u x) (hv : Mod1 v (-y))
    (hd : s = 0 ∨ C (u-v) = C (x-y)) : Orbit a s h u v x y := by
  rcases hd with hs | hd
  · exact (minusmod (x:=-x) (by simpa) hv).trans (rect hs x y).back
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  rcases Cmod hd with ⟨k,hk⟩|⟨k,hk⟩
  · exact mod ⟨i,hi⟩ ⟨i-k,by push_cast; linarith⟩
  · exact minusmod ⟨k+j,by push_cast; linarith⟩ ⟨j,hj⟩
theorem agree (hu : C u = C x) (hv : C v = C y)
    (hd : s = 0 ∨ C (u-v) = C (x-y)) : Orbit a s h u v x y := by
  rcases Cmod hu with hu | hu <;> rcases Cmod hv with hv | hv
  · exact mod hu hv
  · exact agree₁ hu hv hd
  · apply (neg u v).trans
    refine agree₁ ?_ ?_ ?_
    · obtain ⟨n,hn⟩ := hu
      exact ⟨-n,by push_cast; linarith⟩
    · obtain ⟨n,hn⟩ := hv
      exact ⟨-n,by push_cast; linarith⟩
    · rwa [show -u - -v = -(u-v) by ring, Cneg]
  · exact minusmod hu hv

theorem pair {w z i j : ℝ} (he : w+z=i+j) (hp : w*z=i*j) : w=i ∨ w=j := by
  have k : (w-i)*(w-j) = 0 := by linear_combination w * he - hp
  simpa only [mul_eq_zero, sub_eq_zero] using k
theorem skew (hs : 2*s=a) (h1 : C v = C y)
    (he : C u + C (u-v) = C x + C (x-y))
    (hp : C u * C (u-v) = C x * C (x-y)) : Orbit a s h u v x y := by
  rcases pair he hp with e|e
  · exact agree e h1 (.inr (by linarith))
  · apply (shear hs u v).trans
    exact agree (by rw [Csub]; linarith) h1 (.inr (by rw [show v-u-v= -u by ring, Cneg,e]))

def sm (u v : ℝ) := C u + C v + C (u-v)
def dbl (u v : ℝ) := C (u+v) + C (u-2*v) + C (2*u-v)
def pairs (u v : ℝ) := C u*C v + C u*C (u-v) + C v*C (u-v)
theorem dbl_id (u v : ℝ) : dbl u v = 2*pairs u v - sm u v := by
  have hv := Cadd v (u-v)
  have hu := Cadd u (u-v)
  rw [show v+(u-v)=u by ring,show v-(u-v)= -(u-2*v) by ring,Cneg] at hv
  rw [show u+(u-v)=2*u-v by ring,show u-(u-v)=v by ring] at hu
  unfold dbl pairs sm
  linarith [Cadd u v]
theorem third_id (u v : ℝ) :
    2*C u*C v*C (u-v) = (sm u v)^2-2*pairs u v -1 := by
  have e : C (u-v) - C u*C v = sin (2*π*u)*sin (2*π*v) := by
    unfold C; rw [mul_sub, cos_sub]; ring
  have k := congrArg (fun z : ℝ => z^2) e
  rw [mul_pow, show sin (2*π*u)^2 = 1-C u^2 by unfold C;linarith [sin_sq_add_cos_sq (2*π*u)],
    show sin (2*π*v)^2 = 1-C v^2 by unfold C;linarith [sin_sq_add_cos_sq (2*π*v)]] at k
  unfold sm pairs
  linarith
theorem hexfirst (e : sm u v = sm x y) (f : pairs u v = pairs x y) :
    C y = C v ∨ C y = C u ∨ C y = C (u-v) := by
  have g := third_id u v
  rw [e,f,← third_id] at g
  have k : (C y-C v)*((C y-C u)*(C y-C (u-v)))=0 := by
    unfold sm at e
    unfold pairs at f
    linear_combination -(C y)^2*e + (C y)*f - g/2
  simpa only [mul_eq_zero,sub_eq_zero] using k
theorem hexaux (hs : 2*s=a) (e : sm u v = sm x y) (f : pairs u v = pairs x y)
    (h1 : C v = C y) : Orbit a s h u v x y := by
  unfold sm at e
  unfold pairs at f
  rw [h1] at e f
  apply skew hs h1 (by linarith)
  linear_combination f - C y * e
theorem hex (hs : 2*s=a) (hp : s^2+h^2=a^2)
    (e : sm u v = sm x y) (f : dbl u v = dbl x y) : Orbit a s h u v x y := by
  rw [dbl_id,dbl_id, e] at f
  have g : pairs u v = pairs x y := by linarith
  rcases hexfirst e g with k|k|k
  · exact hexaux hs e g k.symm
  · apply (swap hp u v).trans
    apply hexaux hs _ _ k.symm
    · unfold sm at *;rw [Csub v u];linarith
    · unfold pairs at *;rw [Csub v u];linarith
  · apply (shear hs u v).trans
    apply (swap hp (v-u) v).trans
    apply hexaux hs _ _ (by rw [Csub];exact k.symm)
    · unfold sm at *;rw [show v-(v-u)=u by ring,Csub v u];linarith
    · unfold pairs at *;rw [show v-(v-u)=u by ring,Csub v u];linarith
end Orbit
end Two
end
end

/-! ## MatchSolve -/

section
noncomputable section
open Real
namespace Two
namespace Orbit

variable {a s h u v x y : ℝ}

theorem rho (hp : s^2+h^2=a^2)
    (hs : s = 0 ∨ C (u-v) = C (x-y))
    (he : C u + C v = C x + C y)
    (hb : C (u+v) + C (u-v) = C (x+y) + C (x-y)) :
    Orbit a s h u v x y := by
  rw [Cadd,Cadd] at hb
  rcases pair he (show C u * C v = C x * C y by linarith) with e|e
  · exact agree e (by linarith) hs
  · apply (swap hp u v).trans
    apply agree (by linarith) e
    rwa [Csub]

theorem skew_id (u v : ℝ) :
    (C u+C (u-v))^2 = (1+C v)*(1+C (2*u-v)) := by
  have e := Cadd u (u-v)
  rw [show u+(u-v)=2*u-v by ring, show u-(u-v)=v by ring] at e
  have f := Cadd v (2*u-v)
  rw [show v+(2*u-v)=2*u by ring, show v-(2*u-v)= -(2*(u-v)) by ring, Cneg, Cdouble,Cdouble] at f
  linarith

theorem skew_iff (hs : 2*s=a) (h1 : C v = C y)
    (he : C u + C (u-v) = C x + C (x-y))
    (h2 : C v = -1 → C (2*u-v) = C (2*x-y)) : Orbit a s h u v x y := by
  have h3 : C (2*u-v) = C (2*x-y) := by
    by_cases h0 : C v = -1
    · exact h2 h0
    have e := skew_id u v
    rw [he,skew_id,← h1] at e
    linarith [mul_left_cancel₀ (show 1+C v ≠ 0 by intro z;apply h0;linarith) e]
  apply skew hs h1 he
  have e := Cadd u (u-v)
  have f := Cadd x (x-y)
  rw [show u+(u-v)=2*u-v by ring, show u-(u-v)=v by ring,h3,h1] at e
  rw [show x+(x-y)=2*x-y by ring, show x-(x-y)=y by ring] at f
  linarith
end Orbit
theorem J1 (u v : ℝ) : J u v (1,0) = 1+C v := by simp [J,C]
theorem J2 (u v : ℝ) : J u v (0,1) = 1+C u := by simp [J,C]
theorem J3 (u v : ℝ) : J u v (-1,1) = 1+C (u-v) := by
  unfold J C; push_cast; congr 3; ring
theorem J4 (u v : ℝ) : J u v (1,1) = 1+C (u+v) := by
  simp [J,C,add_comm]
theorem J5 (u v : ℝ) : J u v (-1,2) = 1+C (2*u-v) := by
  unfold J C; push_cast; congr 3; ring
theorem J6 (u v : ℝ) : J u v (-2,1) = 1+C (u-2*v) := by
  unfold J C; push_cast; congr 3; ring
theorem J7 (u v : ℝ) : J u v (2,0) = 1+C (2*v) := by simp [J,C]

namespace Cell
variable (c : Cell)
theorem p_le_b : c.p ≤ c.b := by
  unfold p b
  nlinarith [c.ha,c.hs']
theorem b_eq_p : c.b = c.p ↔ 2*c.s=c.a := by
  unfold p b
  constructor
  · intro e
    apply mul_left_cancel₀ c.ha.ne'
    linarith
  · intro e
    rw [← e];ring
theorem p_pos : 0 < c.p := lt_of_lt_of_le (sq_pos_of_pos c.ha) c.hp
theorem b_pos : 0 < c.b := c.p_pos.trans_le c.p_le_b
theorem pn : c.a^2 ≤ c.p := c.hp
theorem p_lt_b (e : 2*c.s ≠ c.a) : c.p < c.b :=
  lt_of_le_of_ne c.p_le_b (Ne.symm (mt c.b_eq_p.mp e))
theorem b_bound : c.b ≤ c.p + c.a ^ 2 := by
  unfold p b; nlinarith [c.ha,c.hs]
theorem h_bound : 3*c.a^2 ≤ 4*c.h^2 := by
  nlinarith [c.hp, c.hs, c.hs', c.ha]
theorem a_bound : 3*c.a^2*c.a^2 ≤ 4*c.A^2 := by
  unfold A
  nlinarith only [mul_le_mul_of_nonneg_left c.h_bound (sq_nonneg c.a)]
theorem all_pos : c.a^2 > 0 := sq_pos_of_pos c.ha

end Cell
end Two
end
end

/-! ## PSBasic -/

section
noncomputable section
namespace Two
open Real Complex

lemma psTwist (r d x : ℝ) (hr : 0 < r) :
    (∑' m : ℤ, Complex.exp (-Real.pi * (r : ℂ)^2 * (m + (d : ℂ))^2 +
        2 * (Real.pi : ℂ) * I * x * (m + d))) =
    (1 / (r : ℂ)) * ∑' k : ℤ, Complex.exp
       (-Real.pi / (r : ℂ)^2 * (k - (x : ℂ))^2 + 2 * (Real.pi : ℂ) * I * k * d) := by
  let a := ((r ^ 2 : ℝ) : ℂ)
  let b := I * x - a * d
  let R := -Real.pi * a * (d : ℂ)^2 + 2 * (Real.pi : ℂ) * I * x * d
  have ha : 0 < a.re := by simp only [a, ofReal_re]; positivity
  have hs : a ^ (1 / 2 : ℂ) = (r : ℂ) := by
    have hr2 := Complex.ofReal_cpow (sq_nonneg r) (1 / 2 : ℝ)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le] at hr2
    simpa only [a, ofReal_div, ofReal_one, ofReal_ofNat] using hr2.symm
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have P := congrArg (fun y => Complex.exp R * y) (Complex.tsum_exp_neg_quadratic ha b)
  rw [hs, mul_left_comm _ (1 / (r : ℂ)), ← tsum_mul_left, ← tsum_mul_left] at P
  calc
    _ = ∑' m : ℤ, Complex.exp R *
         Complex.exp (-Real.pi * a * m^2 + 2 * (Real.pi : ℂ) * b * m) := by
      refine tsum_congr fun m => ?_
      rw [← Complex.exp_add]
      dsimp only [R,b,a]
      simp only [ofReal_pow]
      congr 1
      ring
    _ = _ := by
      rw [P]
      congr 1
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add]
      have hI : I * (I * (x : ℂ) - (r : ℂ) ^ 2 * d) = -x - I * (r : ℂ) ^ 2 * d := by ring_nf; rw [I_sq]; ring
      dsimp only [R,b,a]
      simp only [ofReal_pow]
      rw [hI]
      congr 1
      field_simp
      ring_nf
      rw [I_sq]
      ring

end Two
end
end

/-! ## PSSum -/

section
noncomputable section
namespace Two
open Real

lemma psGaussianInt (t d : ℝ) (ht : 0 < t) :
    Summable (fun m : ℤ => exp (-t * ((m : ℝ) + d)^2)) := by
  have g := (summable_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (by linarith : -t < 0))).mul_left (exp (t*(d^2+1)))
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ g
    intro n
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have h : (↑n : ℝ) ≤ ((↑n : ℝ) + d)^2 + d^2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ)+2*d), sq_nonneg ((n : ℝ)-1)]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  · apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ g
    intro n
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have h : (↑n : ℝ) ≤ (-(↑n : ℝ) + d)^2 + d^2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ)-2*d), sq_nonneg ((n : ℝ)-1)]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]

lemma psQBound (c : Cell) (u v : ℝ) (z : ℤ × ℤ) :
    c.a^2/2 * (((z.1 : ℝ) + -u)^2 + ((z.2 : ℝ) + v)^2) ≤ Q c.a c.s c.h u v z := by
  have hh : c.a^2/2 + c.s^2 ≤ c.h^2 := by nlinarith [c.hp,c.hs,c.hs']
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg ((z.2 : ℝ) + v))
  unfold Q
  linarith only [hh',sq_nonneg (c.a * (z.1 - u) + 2*c.s * (z.2 + v))]

lemma psQSum (c : Cell) (u v t : ℝ) (ht : 0 < t) :
    Summable (fun z => exp (-t * Q c.a c.s c.h u v z)) := by
  have h := c.ha
  have h' : 0 < t * (c.a^2/2) := by positivity
  have g := (psGaussianInt _ (-u) h').mul_of_nonneg (psGaussianInt _ v h')
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ g
  intro z
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (psQBound c u v z) ht.le]

lemma psQFinite (c : Cell) (u v r : ℝ) :
    Set.Finite {z | Q c.a c.s c.h u v z ≤ r} := by
  have t := (psQSum c u v 1 one_pos).tendsto_cofinite_zero
  have p := Filter.eventually_cofinite.mp (t.eventually_lt_const (exp_pos (-r)))
  simpa only [neg_one_mul, exp_lt_exp, neg_lt_neg_iff, not_lt] using p

end Two
end
end

/-! ## PSFourier -/

section
noncomputable section
namespace Two
open Real

def psE (t x : ℝ) : ℂ := Complex.exp (↑t + (↑(2 * π * x) : ℂ) * Complex.I)

lemma psE_mul (t w x y : ℝ) : psE t x * psE w y = psE (t+w) (x+y) := by
  unfold psE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma psE_zero (t : ℝ) : psE t 0 = ↑(exp t) := by simp [psE]

lemma psE_norm (t x : ℝ) : ‖psE t x‖ = exp t := by
  simp [psE, Complex.norm_exp]

lemma psE_re (t x : ℝ) : (psE t x).re = exp t * cos (2 * π * x) := by
  simp [psE, Complex.exp_re]

lemma psFourier (r d x : ℝ) (hr : 0 < r) :
    (∑' m : ℤ, psE (-π * r^2 * (m + d)^2) (x * (m + d))) =
    1 / (r : ℂ) * ∑' k : ℤ, psE (-π / r^2 * (k - x)^2) (k * d) := by
  unfold psE
  convert psTwist r d x hr using 1
  · refine tsum_congr fun m => ?_
    congr 1
    push_cast
    ring
  · congr 1
    refine tsum_congr fun k => ?_
    congr 1
    push_cast
    ring

lemma psTsumVert (f : ℤ × ℤ → ℂ) (h : Summable f) :
    ∑' z, f z = ∑' y, ∑' x, f (x,y) := by
  rw [h.tsum_prod]
  exact (Summable.tsum_comm (f := fun x y => f (x,y)) h).symm

def psMid (c : Cell) (w u v : ℝ) (k n : ℤ) : ℂ :=
  psE (-π / (w*c.a)^2 * (k : ℝ)^2 + -π * (w*c.h)^2 * (n + v)^2)
    (k*u + (-k*c.s/c.a) * (n+v))

lemma psMidSum (c : Cell) (w u v : ℝ) (hw : 0 < w) :
    Summable (Function.uncurry (psMid c w u v)) := by
  have ha := c.ha
  have hh := c.hh
  have h1 := psGaussianInt (π / (w*c.a)^2) 0 (by positivity)
  have h2 := psGaussianInt (π * (w*c.h)^2) v (by positivity)
  apply Summable.of_norm_bounded (h1.mul_of_nonneg h2
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))
  intro z
  simp only [Function.uncurry, psMid, psE_norm, ← exp_add, add_zero, exp_le_exp]
  exact le_of_eq (by ring)

lemma psMidLeft (c : Cell) (w u v : ℝ) (hw : 0 < w) (n : ℤ) :
    (∑' m : ℤ, (exp (- (π*w^2) * Q c.a c.s c.h u v (m,n)) : ℂ)) =
      1 / ((w*c.a : ℝ) : ℂ) * ∑' k : ℤ, psMid c w u v k n := by
  have ha := c.ha
  let d := -u + c.s/c.a*(n+v)
  let C := psE (-π * (w*c.h)^2 * (n+v)^2) 0
  have f := congrArg (fun x => C * x) (psFourier (w*c.a) d 0 (by positivity))
  rw [mul_left_comm _ (1 / ((w*c.a : ℝ) : ℂ)), ← tsum_mul_left, ← tsum_mul_left] at f
  refine Eq.trans ?_ (Eq.trans f ?_)
  · refine tsum_congr fun m => ?_
    rw [← psE_zero]
    unfold C
    rw [psE_mul]
    congr 1
    · simp only [Q, d]
      field_simp
      ring
    · ring
  · congr 1
    rw [← (Equiv.neg ℤ).tsum_eq (fun k => C * psE (-π / (w*c.a)^2 *
      (k - (0:ℝ))^2) (k * d))]
    refine tsum_congr fun k => ?_
    unfold C psMid
    rw [psE_mul]
    simp only [Equiv.neg_apply, Int.cast_neg, d]
    congr 1 <;> ring

lemma psMidRight (c : Cell) (w u v : ℝ) (hw : 0 < w) (k : ℤ) :
    (∑' n : ℤ, psMid c w u v k n) =
      1 / ((w*c.h : ℝ) : ℂ) * ∑' l : ℤ, psE (-(π / (w*c.A)^2) *
        Q c.a c.s c.h 0 0 (l,k)) (l*v + k*u) := by
  have ha := c.ha
  have hh := c.hh
  let C := psE (-π / (w*c.a)^2 * (k : ℝ)^2) (k*u)
  have f := congrArg (fun x => C * x) (psFourier (w*c.h) v (-k*c.s/c.a) (by positivity))
  rw [mul_left_comm _ (1 / ((w*c.h : ℝ) : ℂ)), ← tsum_mul_left, ← tsum_mul_left] at f
  refine Eq.trans ?_ (Eq.trans f ?_)
  · refine tsum_congr fun n => ?_
    unfold C psMid
    rw [psE_mul]
  · congr 1
    refine tsum_congr fun l => ?_
    unfold C
    rw [psE_mul]
    congr 1
    · simp only [Q, Cell.A]
      field_simp
      ring
    · ring

lemma psSingle (c : Cell) (w u v : ℝ) (hw : 0 < w) :
    (∑' z, exp (-(π*w^2) * Q c.a c.s c.h u v z)) =
      (1 / (w^2*c.A)) * ∑' z : ℤ × ℤ, exp (-(π/(w*c.A)^2) *
        Q c.a c.s c.h 0 0 z) * cos (2*π*(z.1*v+z.2*u)) := by
  have ha := c.ha
  have hh := c.hh
  have hA : 0 < c.A := mul_pos ha hh
  let F := fun z => (exp (-(π*w^2) * Q c.a c.s c.h u v z) : ℂ)
  let G := fun z : ℤ × ℤ => psE (-(π/(w*c.A)^2) * Q c.a c.s c.h 0 0 z) (z.1*v+z.2*u)
  have hf : Summable F := by
    apply Summable.of_norm_bounded (psQSum c u v (π*w^2) (by positivity))
    intro z
    simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), le_refl]
  have hg : Summable G := by
    apply Summable.of_norm_bounded (psQSum c 0 0 (π/(w*c.A)^2) (by positivity))
    intro z
    exact (psE_norm _ _).le
  have he : ∑' z, F z = ((1 / (w^2*c.A) : ℝ) : ℂ) * ∑' z, G z := by
    rw [psTsumVert F hf, psTsumVert G hg]
    unfold F G
    simp_rw [psMidLeft c w u v hw, tsum_mul_left]
    rw [(psMidSum c w u v hw).tsum_comm (f := psMid c w u v)]
    simp_rw [psMidRight c w u v hw, tsum_mul_left]
    rw [← mul_assoc]
    congr 1
    unfold Cell.A
    push_cast
    field_simp
  have he' := congrArg Complex.re he
  rw [Complex.re_tsum hf, Complex.mul_re, Complex.re_tsum hg] at he'
  simpa only [F, G, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, psE_re] using he'

lemma psWeightSum (c : Cell) (t : ℝ) (ht : 0 < t) :
    Summable (fun z => exp (-t * Q c.a c.s c.h 0 0 z) * J c.u c.v z) := by
  apply Summable.of_norm_bounded ((psQSum c 0 0 t ht).mul_right 2)
  intro z
  simp only [J, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [neg_one_le_cos (2*π*(z.1*c.v+z.2*c.u))],
      by linarith [cos_le_one (2*π*(z.1*c.v+z.2*c.u))]⟩) (exp_pos _).le

lemma psPair (c : Cell) (w : ℝ) (hw : 0 < w) :
    (∑' z, exp (-(π*w^2) * Q c.a c.s c.h 0 0 z)) +
    (∑' z, exp (-(π*w^2) * Q c.a c.s c.h c.u c.v z)) =
      (1 / (w^2*c.A)) * ∑' z, exp (-(π/(w*c.A)^2) * Q c.a c.s c.h 0 0 z) * J c.u c.v z := by
  have hA : 0 < c.A := mul_pos c.ha c.hh
  have ht : 0 < π / (w*c.A)^2 := by positivity
  have h1 := psQSum c 0 0 _ ht
  have h2 := psWeightSum c _ ht
  rw [psSingle c w 0 0 hw, psSingle c w c.u c.v hw]
  simp only [mul_zero, add_zero, cos_zero, mul_one]
  rw [← mul_add]
  congr 1
  rw [← eq_sub_iff_add_eq', ← h2.tsum_sub h1]
  refine tsum_congr fun z => ?_
  unfold J
  ring

end Two
end
end

/-! ## PSLink -/

section
noncomputable section
namespace Two
open Real Filter

lemma psFiber (c : Cell) (u v t : ℝ) (ht : 0 < t) :
    HasSum (fun d => exp (-t*d) * cnt c.a c.s c.h u v d)
      (∑' z, exp (-t * Q c.a c.s c.h u v z)) := by
  have h := (psQSum c u v t ht).hasSum.tsum_fiberwise (Q c.a c.s c.h u v)
  convert h using 1 <;> try rfl
  funext d
  unfold cnt
  rw [← tsum_mul_left, tsum_subtype _ (fun z => exp (-t * Q c.a c.s c.h u v z))]
  refine tsum_congr fun z => ?_
  by_cases hz : Q c.a c.s c.h u v z = d
  · rw [Set.indicator_of_mem (by exact hz), if_pos hz, hz, mul_one]
  · rw [Set.indicator_of_notMem (by exact hz), if_neg hz, mul_zero]

lemma psAll (c d : Cell) (hA : c.A = d.A) (hc : ∀ r, c.P r = d.P r)
    (t : ℝ) (ht : 0 < t) :
    (∑' z, exp (-t * Q c.a c.s c.h 0 0 z) * J c.u c.v z) =
      ∑' z, exp (-t * Q d.a d.s d.h 0 0 z) * J d.u d.v z := by
  have ha : 0 < c.A := mul_pos c.ha c.hh
  let w := √(π/t) / c.A
  have hw : 0 < w := by unfold w; positivity
  have hw' : π / (w*c.A)^2 = t := by
    unfold w
    rw [div_mul_cancel₀ _ ha.ne', Real.sq_sqrt (by positivity)]
    field_simp
  have hw2 : 0 < π*w^2 := by positivity
  have f := (psFiber c 0 0 _ hw2).add (psFiber c c.u c.v _ hw2)
  have g := (psFiber d 0 0 _ hw2).add (psFiber d d.u d.v _ hw2)
  rw [psPair c w hw,hw'] at f
  rw [psPair d w hw,← hA,hw'] at g
  apply mul_left_cancel₀ (by positivity : 1/(w^2*c.A) ≠ 0)
  apply f.unique
  convert g using 1
  funext r
  rw [← mul_add, ← mul_add]
  exact congrArg (fun b => exp (-(π*w^2)*r)*b) (hc r)

end Two
end
end

/-! ## PS -/

section
noncomputable section
namespace Two
open Real Filter Topology

/- The transform at positive parameter t gives all moments under multiplication
by exp(-Q). The powers of a quadratic peak isolate each individual shell. -/
def psPeak (r x : ℝ) := 1 - (exp (-x) - exp (-r))^2

lemma psPeak_range {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    0 ≤ psPeak r x ∧ psPeak r x ≤ 1 := by
  have h : |exp (-x) - exp (-r)| ≤ 1 := by
    have hx' := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hr' := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    exact abs_le.mpr ⟨by linarith [exp_pos (-x)], by linarith [exp_pos (-r)]⟩
  unfold psPeak
  constructor
  · nlinarith [sq_abs (exp (-x) - exp (-r)), abs_nonneg (exp (-x) - exp (-r))]
  · linarith [sq_nonneg (exp (-x) - exp (-r))]

def psTerm (c : Cell) (r t : ℝ) (n : ℕ) (z : ℤ × ℤ) :=
    exp (-t * Q c.a c.s c.h 0 0 z) * J c.u c.v z *
      psPeak r (Q c.a c.s c.h 0 0 z)^n

lemma psTerm_bound (c : Cell) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (n : ℕ) (z : ℤ × ℤ) :
    ‖psTerm c r t n z‖ ≤ exp (-t * Q c.a c.s c.h 0 0 z) * J c.u c.v z := by
  have hg : 0 ≤ exp (-t * Q c.a c.s c.h 0 0 z) * J c.u c.v z := by
    apply mul_nonneg (exp_pos _).le
    unfold J
    linarith [neg_one_le_cos (2*π*(z.1*c.v+z.2*c.u))]
  have hq : 0 ≤ Q c.a c.s c.h 0 0 z := by unfold Q; positivity
  obtain ⟨hi, hj⟩ := psPeak_range hr hq
  unfold psTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (pow_nonneg hi _))]
  exact mul_le_of_le_one_right hg (pow_le_one₀ hi hj)

lemma psTerm_sum (c : Cell) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (n : ℕ) :
    Summable (psTerm c r t n) :=
  (psWeightSum c t ht).of_norm_bounded (psTerm_bound c hr t n)

lemma psTerm_step (c : Cell) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (n : ℕ) :
    (∑' z, psTerm c r t (n+1) z) =
      (1-exp (-r)^2) * (∑' z, psTerm c r t n z) +
      (2*exp (-r)) * (∑' z, psTerm c r (t+1) n z) -
        ∑' z, psTerm c r (t+2) n z := by
  have h0 := (psTerm_sum c hr ht n).mul_left (1-exp (-r)^2)
  have h1 := (psTerm_sum c hr (by linarith : 0 < t+1) n).mul_left (2*exp (-r))
  have h2 := psTerm_sum c hr (by linarith : 0 < t+2) n
  rw [← tsum_mul_left, ← tsum_mul_left, ← h0.tsum_add h1, ← (h0.add h1).tsum_sub h2]
  refine tsum_congr fun z => ?_
  have hx (x : ℝ) : exp (-(t+1)*x) = exp (-t*x) * exp (-x) := by
    rw [← exp_add]
    congr 1
    ring
  have hy (x : ℝ) : exp (-(t+2)*x) = exp (-t*x) * exp (-x)^2 := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  unfold psTerm
  rw [hx, hy, pow_succ]
  unfold psPeak
  ring

lemma psTerm_equiv (c d : Cell) (hA : c.A = d.A) (hc : ∀ s, c.P s = d.P s)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑' z, psTerm c r t n z) = ∑' z, psTerm d r t n z := by
  induction n generalizing t with
  | zero => simpa only [psTerm, pow_zero, mul_one] using psAll c d hA hc t ht
  | succ n ih =>
    rw [psTerm_step c hr ht, psTerm_step d hr ht, ih _ ht,
      ih (t+1) (by linarith), ih (t+2) (by linarith)]

lemma psTerm_limit (c : Cell) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ∑' z, psTerm c r 1 n z) atTop (𝓝 (exp (-r) * c.W r)) := by
  unfold Cell.W wt
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (psWeightSum c 1 one_pos) ?_
    (Eventually.of_forall (psTerm_bound c hr 1))
  intro z
  let x := Q c.a c.s c.h 0 0 z
  by_cases he : x = r
  · change Q c.a c.s c.h 0 0 z = r at he
    simp only [psTerm, he, if_true, psPeak, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, one_pow, mul_one, neg_one_mul]
    exact tendsto_const_nhds
  · have hx : 0 ≤ x := by unfold x Q; positivity
    have hg : exp (-x) ≠ exp (-r) := fun h => he (neg_injective (exp_injective h))
    have hp : psPeak r x < 1 := by
      unfold psPeak
      exact sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hg))
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (psPeak_range hr hx).1 hp
    rw [if_neg he, mul_zero]
    simpa only [mul_zero] using! hh.const_mul (exp (-(1:ℝ)*x) * J c.u c.v z)

theorem poisson (c d : Cell) (hA : c.A = d.A) (hc : ∀ r, c.P r = d.P r) :
    ∀ r, c.W r = d.W r := by
  intro r
  by_cases hr : 0 ≤ r
  · have he : (fun n : ℕ => ∑' z, psTerm c r 1 n z) =
        (fun n : ℕ => ∑' z, psTerm d r 1 n z) :=
      funext fun n => psTerm_equiv c d hA hc hr n 1 one_pos
    have h := psTerm_limit c hr
    rw [he] at h
    exact mul_left_cancel₀ (exp_pos _).ne' (tendsto_nhds_unique h (psTerm_limit d hr))
  · have he (b : Cell) (z : ℤ × ℤ) : Q b.a b.s b.h 0 0 z ≠ r := by
      have hn : 0 ≤ Q b.a b.s b.h 0 0 z := by unfold Q; positivity
      exact ne_of_gt (lt_of_lt_of_le (lt_of_not_ge hr) hn)
    simp only [Cell.W, wt, if_neg (he c _), if_neg (he d _)]

end Two
end
end

/-! ## ShellBasics -/

section
noncomputable section
namespace Two.Cell
open Real

variable (c : Cell) {r : ℝ}

private lemma largeRow : (c.s + c.a) ^ 2 + c.h ^ 2 ≤ 4 * c.h ^ 2 := by
  nlinarith [c.hp, c.hs, c.ha, c.hs', mul_nonneg (show 0 ≤ c.a - 2*c.s by linarith [c.hs'])
    (show 0 ≤ c.a + c.s by linarith [c.ha, c.hs])]

private lemma upperRow {m n : ℤ} (hn : 0 < n)
    (hq : Q c.a c.s c.h 0 0 (m,n) ≤ (c.s + c.a)^2 + c.h^2) :
    (m = 0 ∧ n = 1) ∨ (m = -1 ∧ n = 1) ∨ (m = 1 ∧ n = 1) ∨
    (m = -2 ∧ n = 1) ∨ (m = -1 ∧ n = 2) := by
  simp only [Q, sub_zero, add_zero] at hq
  rcases lt_trichotomy n 2 with hn1 | hn2 | hn3
  · have h1 : n = 1 := by omega
    rw [h1, Int.cast_one, mul_one, mul_one] at hq
    have mh : m ≤ 1 := by
      by_contra! e
      have h : (1:ℝ) < m := by exact_mod_cast e
      have hl : c.s + c.a < c.a * m + c.s := by nlinarith [c.ha]
      nlinarith [c.hs, c.ha]
    have ml : -2 ≤ m := by
      by_contra! e
      have h : (m:ℝ) < -2 := by exact_mod_cast e
      have hl : c.a * m + c.s < -(c.s + c.a) := by nlinarith [c.ha,c.hs']
      nlinarith [c.hs, c.ha]
    omega
  · rw [hn2] at hq
    norm_num at hq
    have hz : c.a * m + c.s * 2 = 0 := by nlinarith [c.largeRow]
    have mh : m < 0 := by
      by_contra! e
      have h : (0:ℝ) ≤ m := by exact_mod_cast e
      have hs : c.s = 0 := by nlinarith [c.hs,mul_nonneg c.ha.le h]
      rw [hs] at hq
      have hp := c.hp
      rw [hs] at hp
      nlinarith [c.ha]
    have ml : -1 ≤ m := by
      by_contra! e
      have h : (m:ℝ) < -1 := by exact_mod_cast e
      nlinarith [c.hs', c.ha]
    omega
  · have h : (2:ℝ) < n := by exact_mod_cast hn3
    have hl : 2*c.h < c.h * n := by nlinarith [c.hh]
    nlinarith [c.largeRow, c.hh, sq_nonneg (c.a*m + c.s*n)]

private def offPts : Finset (ℤ × ℤ) :=
  {(0,1), (0,-1), (-1,1), (1,-1), (1,1), (-1,-1), (-2,1), (2,-1), (-1,2), (1,-2)}

private lemma offMem {z : ℤ × ℤ} (hn : z.2 ≠ 0)
    (hq : Q c.a c.s c.h 0 0 z ≤ (c.s + c.a)^2 + c.h^2) : z ∈ offPts := by
  rcases z with ⟨m,n⟩
  change n ≠ 0 at hn
  simp only [offPts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hn.lt_or_gt with h|h
  · have hl := c.upperRow (m := -m) (n := -n) (by omega) (by
      rw [show Q c.a c.s c.h 0 0 (-m,-n) = Q c.a c.s c.h 0 0 (m,n) by
        simp only [Q,Int.cast_neg]
        ring]
      exact hq)
    rcases hl with ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ <;>
      rw [← neg_neg m, ← neg_neg n, hm, hn] <;> simp
  · have hl := c.upperRow h hq
    rcases hl with ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ | ⟨hm,hn⟩ <;>
      rw [hm,hn] <;> simp

lemma sjneg (z : ℤ × ℤ) : J c.u c.v (-z) = J c.u c.v z := by
  simp only [J, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul,
    ← neg_add, mul_neg, cos_neg]

private lemma shellNeg (w : ℤ × ℤ → ℝ) (hw : ∀ z, w (-z) = w z) (z : ℤ × ℤ) :
    (if Q c.a c.s c.h 0 0 (-z) = r then w (-z) else 0) =
    (if Q c.a c.s c.h 0 0 z = r then w z else 0) := by
  have he : Q c.a c.s c.h 0 0 (-z) = Q c.a c.s c.h 0 0 z := by
    simp only [Q, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ring
  rw [he, hw]

def H0 (a r : ℝ) (w : ℤ × ℤ → ℝ) :=
  ∑' z : ℤ × ℤ, if z.2 = 0 ∧ r = (a * z.1)^2 then w z else 0

def H (a v r : ℝ) := H0 a r (J 0 v) / 2

private lemma cosI {x y : ℝ} (h : cos x = cos y) (n : ℕ) :
    cos (n*x) = cos (n*y) ∧ cos (((n:ℝ)+1)*x) = cos (((n:ℝ)+1)*y) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    push_cast
    refine ⟨ih.2, ?_⟩
    have h1 (s : ℝ) : cos (((n:ℝ)+1+1)*s) + cos ((n:ℝ)*s) =
        2*cos (((n:ℝ)+1)*s) * cos s := by
      rw [cos_add_cos]
      congr 3 <;> ring
    have hl := h1 x
    rw [ih.1, ih.2, h] at hl
    exact add_right_cancel (hl.trans (h1 y).symm)

lemma cosZ {x y : ℝ} (h : cos x = cos y) (n : ℤ) :
    cos (n*x) = cos (n*y) := by
  rcases n with n|n
  · exact_mod_cast (cosI h n).1
  · simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, cos_neg] using (cosI h n).2

lemma H_congr {a v w r : ℝ} (h : cos (2*π*v) = cos (2*π*w)) : H a v r = H a w r := by
  unfold H H0
  congr 1
  apply tsum_congr
  intro z
  have hl : J 0 v z = J 0 w z := by
    simp only [J,mul_zero,add_zero]
    rw [mul_left_comm, cosZ h z.1, mul_left_comm]
  rw [hl]

private lemma sumOff (f : ℤ × ℤ → ℝ) (hf : ∀ z, f (-z) = f z) :
    ∑ z ∈ offPts, f z = 2 * (f (0,1) + f (-1,1) + f (1,1) + f (-2,1) + f (-1,2)) := by
  unfold offPts
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have g (m n : ℤ) : f (-m, -n) = f (m,n) := hf (m,n)
  have h0 := g 0 1
  have h1 := g (-1) 1
  have h2 := g 1 1
  have h3 := g (-2) 1
  have h4 := g (-1) 2
  simp only [neg_zero, neg_neg] at h0 h1 h3 h4
  rw [h0,h1,h2,h3,h4]
  ring

lemma shellSummable (c : Cell) (u v r : ℝ) (w : ℤ × ℤ → ℝ) :
    Summable (fun z => if Q c.a c.s c.h u v z = r then w z else 0) := by
  apply summable_of_ne_finset_zero (s := (psQFinite c u v r).toFinset)
  intro z hz
  rw [if_neg]
  exact fun e => hz ((psQFinite c u v r).mem_toFinset.mpr (show Q c.a c.s c.h u v z ≤ r from e.le))

lemma shellFormula (w : ℤ × ℤ → ℝ) (hw : ∀ z, w (-z) = w z)
    (hr : r ≤ (c.s + c.a)^2 + c.h^2) :
    (∑' z, if Q c.a c.s c.h 0 0 z = r then w z else 0) = H0 c.a r w + 2 * (
      (if r = c.p then w (0,1) else 0) + (if r = c.b then w (-1,1) else 0) +
      (if r = (c.s + c.a)^2 + c.h^2 then w (1,1) else 0) +
      (if r = (c.s - 2*c.a)^2 + c.h^2 then w (-2,1) else 0) +
      (if r = (2*c.s - c.a)^2 + 4*c.h^2 then w (-1,2) else 0)) := by
  let f := fun z => if Q c.a c.s c.h 0 0 z = r then w z else 0
  let g := fun z : ℤ × ℤ => if z.2 = 0 then 0 else f z
  have hs : Summable g := by
    apply summable_of_ne_finset_zero (s := (psQFinite c 0 0 r).toFinset)
    intro z hz
    have e : Q c.a c.s c.h 0 0 z ≠ r := fun he => hz ((psQFinite c 0 0 r).mem_toFinset.mpr he.le)
    simp [g, f, e]
  have hs' := c.shellSummable 0 0 r w
  change (∑' z, f z) = _
  have ha : (∑' z, (f z - g z)) = H0 c.a r w := by
    apply tsum_congr
    intro z
    by_cases h : z.2 = 0
    · simp [f, g, Q, h, eq_comm]
    · simp [g, h]
  rw [hs'.tsum_sub hs] at ha
  have hsum : (∑' z, g z) = ∑ z ∈ offPts, f z := by
    rw [tsum_eq_sum (s := offPts)]
    · apply Finset.sum_congr rfl
      intro z hz
      have hn : z.2 ≠ 0 := by
        simp only [offPts, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
      simp [g,hn]
    · intro z hz
      by_cases h : z.2 = 0
      · simp [g,h]
      · have ne : Q c.a c.s c.h 0 0 z ≠ r := fun he => hz (c.offMem h (he.trans_le hr))
        simp [g,f,ne]
  rw [sub_eq_iff_eq_add.mp ha, hsum, sumOff f (c.shellNeg w hw)]
  have h1 : Q c.a c.s c.h 0 0 (0,1) = c.p := by simp [Q,p]
  have h2 : Q c.a c.s c.h 0 0 (-1,1) = c.b := by simp [Q,b]; ring
  have h3 : Q c.a c.s c.h 0 0 (1,1) = (c.s + c.a)^2 + c.h^2 := by simp [Q,add_comm]
  have h4 : Q c.a c.s c.h 0 0 (-2,1) = (c.s - 2*c.a)^2 + c.h^2 := by simp [Q]; ring
  have h5 : Q c.a c.s c.h 0 0 (-1,2) = (2*c.s - c.a)^2 + 4*c.h^2 := by simp [Q]; ring
  simp only [f, h1,h2,h3,h4,h5, eq_comm (b := r)]
end Two.Cell
end
end

/-! ## Shell -/

section
noncomputable section
namespace Two.Cell
open Real

variable (c : Cell) {r : ℝ}

private lemma h0_four (w : ℤ × ℤ → ℝ) (hw : ∀ z, w (-z) = w z)
    (hr : 0 < r) (h4 : r ≤ 4*c.a^2) :
    H0 c.a r w = 2 * ((if r = c.a^2 then w (1,0) else 0) +
      (if r = 4*c.a^2 then w (2,0) else 0)) := by
  unfold H0
  rw [tsum_eq_sum (s := {(1,0), (-1,0), (2,0), (-2,0)})]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h1 : w (-1,0) = w (1,0) := by simpa using hw (1,0)
    have h2 : w (-2,0) = w (2,0) := by simpa using hw (2,0)
    simp [h1,h2,show (c.a * 2)^2 = 4*c.a^2 by ring]
    ring
  · rintro ⟨m,n⟩ hz
    rw [if_neg]
    rintro ⟨hn, hm⟩
    change n = 0 at hn
    change r = (c.a * m)^2 at hm
    have hl : -2 ≤ m := by
      by_contra! e
      have h : (m:ℝ) < -2 := by exact_mod_cast e
      have t : c.a*m < -(2*c.a) := by nlinarith [c.ha]
      nlinarith [c.ha]
    have hh : m ≤ 2 := by
      by_contra! e
      have h : (2:ℝ) < m := by exact_mod_cast e
      have t : 2*c.a < c.a*m := by nlinarith [c.ha]
      nlinarith [c.ha]
    have he : m ≠ 0 := by
      intro e
      simp [e] at hm
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hz
    omega

lemma shell_b_core (w : ℤ × ℤ → ℝ) (hw : ∀ z, w (-z) = w z) (hb : r ≤ c.b) :
    (∑' z, if Q c.a c.s c.h 0 0 z = r then w z else 0) = H0 c.a r w + 2 * (
      (if r = c.p then w (0,1) else 0) + (if r = c.b then w (-1,1) else 0) +
      (if c.s = 0 ∧ r = c.b then w (1,1) else 0)) := by
  have hplus : c.b ≤ (c.s+c.a)^2 + c.h^2 := by unfold b; nlinarith [c.hs,c.ha]
  have h3 : (r = (c.s+c.a)^2+c.h^2) ↔ c.s = 0 ∧ r = c.b := by
    constructor
    · intro h
      have hrb : r = c.b := by linarith
      refine ⟨?_, hrb⟩
      unfold b at hrb
      by_contra hne
      have hp := lt_of_le_of_ne c.hs (Ne.symm hne)
      nlinarith [mul_pos hp c.ha]
    · rintro ⟨h, e⟩
      simp [e,b,h]
  have h4 : r ≠ (c.s - 2*c.a)^2 + c.h^2 := by
    unfold b at hb
    nlinarith [c.hs',c.ha]
  have h5 : r ≠ (2*c.s - c.a)^2 + 4*c.h^2 := by
    unfold b at hb
    nlinarith [c.hp, c.ha,c.hs, c.hs', sq_nonneg (2*c.s-c.a)]
  rw [c.shellFormula w hw (hb.trans hplus), if_neg h4, if_neg h5, add_zero, add_zero, if_congr h3 rfl rfl]

theorem W_b (_hr : 0 < r) (hb : r ≤ c.b) :
    c.W r = 2 * (H c.a c.v r + (if r = c.p then J c.u c.v (0,1) else 0) +
      (if r = c.b then J c.u c.v (-1,1) else 0) +
      (if c.s = 0 ∧ r = c.b then J c.u c.v (1,1) else 0)) := by
  have hh : H0 c.a r (J c.u c.v) = H0 c.a r (J 0 c.v) := by
    apply tsum_congr
    intro z
    by_cases hz : z.2 = 0 <;> simp [J,hz]
  unfold W wt H
  rw [c.shell_b_core _ c.sjneg hb, hh]
  ring

theorem W_small (hr : 0 < r) (hb : r ≤ c.b) (h4 : r < 4*c.a^2) :
    c.W r = 2 * ((if r = c.a^2 then J c.u c.v (1,0) else 0) +
      (if r = c.p then J c.u c.v (0,1) else 0) +
      (if r = c.b then J c.u c.v (-1,1) else 0) +
      (if c.s = 0 ∧ r = c.b then J c.u c.v (1,1) else 0)) := by
  unfold W wt
  rw [c.shell_b_core _ c.sjneg hb, c.h0_four _ c.sjneg hr h4.le, if_neg h4.ne]
  ring

theorem W_four (hb : 4*c.a^2 ≤ c.b) :
    c.W (4*c.a^2) = 2 * (J c.u c.v (2,0) +
      (if 4*c.a^2 = c.p then J c.u c.v (0,1) else 0) +
      (if 4*c.a^2 = c.b then J c.u c.v (-1,1) else 0) +
      (if c.s = 0 ∧ 4*c.a^2 = c.b then J c.u c.v (1,1) else 0)) := by
  have hh : 0 < c.a^2 := sq_pos_of_pos c.ha
  unfold W wt
  rw [c.shell_b_core _ c.sjneg hb, c.h0_four _ c.sjneg (by linarith) le_rfl,
    if_neg (show 4*c.a^2 ≠ c.a^2 by linarith), if_pos rfl]
  ring

theorem L_lt (hr : 0 < r) (ha : r < c.a^2) : c.L r = 0 := by
  have hp : r < c.p := ha.trans_le c.hp
  have hb : r < c.b := by unfold b; nlinarith [c.hp, c.hs',c.ha]
  unfold L cnt
  rw [c.shell_b_core (fun _ => 1) (fun _ => rfl) hb.le,
    c.h0_four _ (fun _ => rfl) hr (by linarith)]
  simp [ha.ne, hp.ne, hb.ne, show r ≠ 4*c.a^2 by linarith]

theorem L_a : 2 ≤ c.L (c.a^2) := by
  have hb : c.a^2 ≤ c.b := by unfold b; nlinarith [c.hp,c.hs',c.ha]
  have hh := sq_pos_of_pos c.ha
  unfold L cnt
  rw [c.shell_b_core (fun _ => 1) (fun _ => rfl) hb,
    c.h0_four _ (fun _ => rfl) hh (by linarith), if_pos rfl, if_neg (show c.a^2 ≠ 4*c.a^2 by linarith)]
  split_ifs <;> norm_num

theorem W_plus (hp : c.p = c.a^2) :
    c.W ((c.s+c.a)^2+c.h^2) = 2 * (J c.u c.v (1,1) +
      (if c.s = 0 then J c.u c.v (-1,1) else 0) +
      (if 2*c.s = c.a then J c.u c.v (-2,1) + J c.u c.v (-1,2) else 0)) := by
  have hr : c.a^2 < (c.s+c.a)^2+c.h^2 := by nlinarith [c.hh,c.ha,c.hs]
  have hs := sq_pos_of_pos c.ha
  have ht : (c.s+c.a)^2+c.h^2 < 4*c.a^2 := by
    unfold p at hp
    nlinarith [c.hs',c.ha]
  have h1 : (c.s+c.a)^2+c.h^2 = c.b ↔ c.s = 0 := by
    constructor
    · intro he
      unfold b at he
      by_contra h
      nlinarith [mul_pos (lt_of_le_of_ne c.hs (Ne.symm h)) c.ha]
    · intro h
      simp [h,b]
  have h2 : (c.s+c.a)^2+c.h^2 = (c.s - 2*c.a)^2 + c.h^2 ↔ 2*c.s = c.a := by
    constructor
    · intro he
      by_contra h
      nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne c.hs' h) c.ha]
    · intro h
      rw [← h]
      ring
  have h3 : (c.s+c.a)^2+c.h^2 = (2*c.s - c.a)^2 + 4*c.h^2 ↔ 2*c.s = c.a := by
    unfold p at hp
    constructor
    · intro he
      by_contra h
      nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne c.hs' h) c.ha]
    · intro h
      nlinarith [congrArg (· ^ 2) h,congrArg (· * c.a) h]
  unfold W wt
  rw [c.shellFormula _ c.sjneg le_rfl,
    c.h0_four _ c.sjneg (by linarith) ht.le,
    if_neg hr.ne', if_neg ht.ne, hp, if_neg hr.ne', if_pos rfl,
    if_congr h1 rfl rfl, if_congr h2 rfl rfl, if_congr h3 rfl rfl]
  split_ifs <;> ring

theorem W_hex_gap (hp : c.p = c.a^2) (hs : 2*c.s=c.a) (hlo : c.a^2 < r)
    (hhi : r < 3*c.a^2) : c.W r = 0 := by
  have hb : c.b = c.a^2 := by
    unfold b
    unfold p at hp
    rw [← hs] at hp ⊢
    linarith
  have hp1 : (c.s+c.a)^2+c.h^2 = 3*c.a^2 := by
    unfold p at hp
    rw [← hs] at hp ⊢
    linarith
  have hp2 : (c.s - 2*c.a)^2 + c.h^2 = 3*c.a^2 := by
    unfold p at hp
    rw [← hs] at hp ⊢
    linarith
  have hp3 : (2*c.s - c.a)^2 + 4*c.h^2 = 3*c.a^2 := by
    unfold p at hp
    rw [← hs] at hp ⊢
    linarith
  have h4 : r < 4*c.a^2 := by linarith [sq_nonneg c.a]
  unfold W wt
  rw [c.shellFormula _ c.sjneg (by linarith), c.h0_four _ c.sjneg (by linarith) h4.le]
  simp [hp,hb,hp1,hp2,hp3,hlo.ne',hhi.ne,h4.ne]

end Two.Cell
end
end

/-! ## ShellParity -/

section
noncomputable section
namespace Two.Cell
open Real Finset
variable (c : Cell) {r : ℝ}

private lemma pairSum (f : ℤ × ℤ → ℝ) (p : ℤ × ℤ → ℤ × ℤ) (u : ℝ)
    (hp : ∀ z, p (p z) = z) (hf : ∀ z, f (p z) = f z) (hu : ∀ z, ∃ j : ℤ, f z = u*j)
    (s : Finset (ℤ × ℤ)) (hs : ∀ z ∈ s, p z ∈ s ∧ p z ≠ z) :
    ∃ k : ℤ, ∑ z ∈ s, f z = 2*u*k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | ⟨z,hz⟩
    · exact ⟨0, by simp [he]⟩
    have hm := hs z hz
    have hq := Finset.mem_erase.mpr ⟨hm.2,hm.1⟩
    have ht : (s.erase z).erase (p z) ⊂ s := by
      refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun h => ?_⟩
      exact (notMem_erase z s) (Finset.erase_subset _ _ (h hz))
    obtain ⟨k,hk⟩ := ih _ ht (by
      intro v hv
      simp only [mem_erase] at hv ⊢
      have hv' := hs v hv.2.2
      refine ⟨⟨fun h => hv.2.1 ?_, fun h => hv.1 ?_, hv'.1⟩, hv'.2⟩
      · simpa only [hp] using congrArg p h
      · simpa only [hp] using congrArg p h)
    obtain ⟨j,hj⟩ := hu z
    refine ⟨k+j, ?_⟩
    rw [← sum_erase_add _ _ hz, ← sum_erase_add _ _ hq, hk, hf, hj, Int.cast_add]
    ring

private lemma sumPairs {u v : ℝ} {m n : ℤ} (hm : 2*u = m) (hn : 2*v = n)
    (hr : 0 < r) (f : ℤ × ℤ → ℝ) (a : ℝ)
    (hf : ∀ z, f (m - z.1, -n - z.2) = f z)
    (ha : ∀ z, ∃ j : ℤ, f z = a*j) :
    ∃ k : ℤ, (∑' z, if Q c.a c.s c.h u v z = r then f z else 0) = 2*a*k := by
  let p := fun z : ℤ × ℤ => (m - z.1, -n - z.2)
  have hp : ∀ z, p (p z) = z := fun z => by simp [p]
  have hq : ∀ z, Q c.a c.s c.h u v (p z) = Q c.a c.s c.h u v z := by
    intro z
    simp only [Q, p, Int.cast_sub, Int.cast_neg, ← hm, ← hn]
    ring
  have hs : Set.Finite {z | Q c.a c.s c.h u v z = r} :=
    (psQFinite c u v r).subset (fun _ he => le_of_eq he)
  have hmem (z : ℤ × ℤ) : z ∈ hs.toFinset ↔ Q c.a c.s c.h u v z = r := hs.mem_toFinset
  rw [tsum_eq_sum (s := hs.toFinset) (fun z hz => if_neg (mt (hmem z).mpr hz))]
  have he : (∑ z ∈ hs.toFinset, if Q c.a c.s c.h u v z = r then f z else 0) =
      ∑ z ∈ hs.toFinset, f z :=
    Finset.sum_congr rfl (fun z hz => if_pos ((hmem z).mp hz))
  rw [he]
  apply pairSum f p a hp hf ha
  intro z hz
  rw [hmem] at hz ⊢
  refine ⟨(hq z).trans hz, ?_⟩
  intro e
  have h1 : (m:ℝ) - z.1 = z.1 := by exact_mod_cast (show m-z.1 = z.1 from congrArg Prod.fst e)
  have h2 : -(n:ℝ) - z.2 = z.2 := by exact_mod_cast (show -n-z.2 = z.2 from congrArg Prod.snd e)
  simp [Q, show (z.1:ℝ) - u = 0 by linarith, show (z.2:ℝ) + v = 0 by linarith] at hz
  linarith

theorem T_even (hc : c.Half) (hr : 0 < r) : ∃ k : ℤ, c.T r = 2 * k := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hc
  simpa only [T,L,cnt,mul_one] using c.sumPairs hm hn hr (fun _ => 1) 1
    (fun _ => rfl) (fun _ => ⟨1, by norm_num⟩)

theorem L_even (hr : 0 < r) : ∃ k : ℤ, c.L r = 2 * k := by
  simpa only [T,L,cnt,mul_one] using c.sumPairs (m := 0) (n := 0) (u := 0) (v := 0)
    (by norm_num) (by norm_num) hr (fun _ => 1) 1 (fun _ => rfl) (fun _ => ⟨1, by norm_num⟩)

private lemma halfVal {m n : ℤ} (hm : 2*c.u = m) (hn : 2*c.v = n)
    (z : ℤ × ℤ) : J c.u c.v z = if (z.1*n + z.2*m) % 2 = 0 then 2 else 0 := by
  let j := z.1*n + z.2*m
  have he : 2*π*(z.1*c.v+z.2*c.u) = (j:ℝ) * π := by
    simp only [j, Int.cast_add, Int.cast_mul, ← hm, ← hn]
    ring
  unfold J
  rw [he]
  change (1:ℝ) + cos ((j:ℝ)*π) = if j % 2 = 0 then 2 else 0
  by_cases h : j % 2 = 0
  · rw [if_pos h]
    have hj : (j:ℝ) = 2 * ((j/2:ℤ) : ℝ) := by exact_mod_cast (show j = 2*(j/2) by omega)
    rw [show (j:ℝ)*π = ((j/2:ℤ):ℝ) * (2*π) by rw [hj]; ring, cos_int_mul_two_pi]
    norm_num
  · rw [if_neg h]
    have hj : (j:ℝ) = 1 + 2 * ((j/2:ℤ) : ℝ) := by exact_mod_cast (show j = 1+2*(j/2) by omega)
    rw [show (j:ℝ)*π = π + ((j/2:ℤ):ℝ) * (2*π) by rw [hj]; ring, cos_add_int_mul_two_pi, cos_pi]
    norm_num

theorem W_even (hc : c.Half) (hr : 0 < r) : ∃ k : ℤ, c.W r = 4 * k := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hc
  have hs : ∀ z, ∃ k : ℤ, J c.u c.v z = 2*k := by
    intro z
    rw [c.halfVal hm hn z]
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  simpa only [W,wt,show (2:ℝ)*2 = 4 by norm_num] using c.sumPairs (m := 0) (n := 0) (u := 0) (v := 0)
    (by norm_num) (by norm_num) hr (J c.u c.v) 2 (fun z => by simp only [neg_zero,zero_sub]; exact c.sjneg z) hs

theorem T_get (ht : c.T r ≠ 0) : ∃ z, Q c.a c.s c.h c.u c.v z = r := by
  by_contra! h
  exact ht (by simp [T,cnt,h])

theorem T_one (z : ℤ × ℤ) (h : ∀ w, Q c.a c.s c.h c.u c.v w = Q c.a c.s c.h c.u c.v z → w = z) :
    c.T (Q c.a c.s c.h c.u c.v z) = 1 := by
  unfold T cnt
  rw [tsum_eq_single z (fun w hw => if_neg (mt (h w) hw)), if_pos rfl]

private lemma cp_pos (u v : ℝ) (z : ℤ × ℤ) : 0 < cnt c.a c.s c.h u v (Q c.a c.s c.h u v z) := by
  have h := (c.shellSummable u v (Q c.a c.s c.h u v z) (fun _ => 1)).le_tsum z
    (fun _ _ => by split <;> norm_num)
  rw [if_pos rfl] at h
  exact lt_of_lt_of_le one_pos h

theorem T_pos (z : ℤ × ℤ) : 0 < c.T (Q c.a c.s c.h c.u c.v z) := c.cp_pos _ _ z

private lemma modTwoKernel {x y m n : ℤ} (h : (x*n+y*m)%2=0)
    (hn : ¬ (m%2=0 ∧ n%2=0)) :
    (x%2=0 ∧ y%2=0) ∨ ((x+m)%2=0 ∧ (y-n)%2=0) := by
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod y] at h
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm|hm <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hk|hk <;>
    simp only [hm,hk,mul_zero,mul_one] at h <;> omega

private lemma quarterQ {u v : ℝ} {x y : ℤ × ℤ} (hx : 2*((x.1:ℝ)-u)=y.1)
    (hy : 2*((x.2:ℝ)+v)=y.2) (he : Q c.a c.s c.h 0 0 y = r) :
    Q c.a c.s c.h u v x = r/4 := by
  rw [← he]
  simp only [Q, ← hx, ← hy]
  ring

theorem Half_visible (hc : c.Half)
    (hn : ¬ ((∃ m : ℤ, c.u = m) ∧ (∃ n : ℤ, c.v = n)))
    (_hr : 0 < r) (h : c.W r ≠ 0) : c.P (r/4) ≠ 0 := by
  obtain ⟨⟨m,hm⟩,⟨n,hk⟩⟩ := hc
  have hmn : ¬ (m%2=0 ∧ n%2=0) := by
    rintro ⟨hm',hn'⟩
    apply hn
    refine ⟨⟨m/2, ?_⟩, ⟨n/2, ?_⟩⟩
    · have h' : (m:ℝ) = 2 * ((m/2:ℤ):ℝ) := by exact_mod_cast (show m = 2*(m/2) by omega)
      linarith
    · have h' : (n:ℝ) = 2 * ((n/2:ℤ):ℝ) := by exact_mod_cast (show n = 2*(n/2) by omega)
      linarith
  obtain ⟨z,he,hj⟩ : ∃ z, Q c.a c.s c.h 0 0 z = r ∧ J c.u c.v z ≠ 0 := by
    by_contra! he
    apply h
    unfold W wt
    have hh : (fun z => if Q c.a c.s c.h 0 0 z = r then J c.u c.v z else 0) =
        fun _ => (0:ℝ) := by
      funext z
      split
      · exact he z ‹_›
      · rfl
    rw [hh,tsum_zero]
  have heven : (z.1*n+z.2*m)%2=0 := by
    by_contra hv
    rw [c.halfVal hm hk z, if_neg hv] at hj
    exact hj rfl
  have hnn (u v : ℝ) : 0 ≤ cnt c.a c.s c.h u v (r/4) :=
    tsum_nonneg (fun _ => by split <;> norm_num)
  rcases modTwoKernel heven hmn with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hx : 2*(((z.1/2:ℤ):ℝ) - 0)=z.1 := by
      rw [sub_zero]
      exact_mod_cast (show 2*(z.1/2)=z.1 by omega)
    have hy : 2*(((z.2/2:ℤ):ℝ) + 0)=z.2 := by
      rw [add_zero]
      exact_mod_cast (show 2*(z.2/2)=z.2 by omega)
    have hpos := c.cp_pos 0 0 (z.1/2,z.2/2)
    rw [c.quarterQ (x := (z.1/2,z.2/2)) hx hy he] at hpos
    exact (add_pos_of_pos_of_nonneg hpos (hnn c.u c.v)).ne'
  · have hx : 2*((((z.1+m)/2:ℤ):ℝ) - c.u)=z.1 := by
      have h' : 2*((((z.1+m)/2:ℤ):ℝ)) = z.1 + (m:ℝ) := by
        exact_mod_cast (show 2*((z.1+m)/2)=z.1+m by omega)
      linarith
    have hy : 2*((((z.2-n)/2:ℤ):ℝ) + c.v)=z.2 := by
      have h' : 2*((((z.2-n)/2:ℤ):ℝ)) = z.2 - (n:ℝ) := by
        exact_mod_cast (show 2*((z.2-n)/2)=z.2-n by omega)
      linarith
    have hpos := c.T_pos ((z.1+m)/2,(z.2-n)/2)
    rw [c.quarterQ (x := ((z.1+m)/2,(z.2-n)/2)) hx hy he] at hpos
    exact (add_pos_of_nonneg_of_pos (hnn 0 0) hpos).ne'

end Two.Cell
end
end

/-! ## ShellSecond -/

section
noncomputable section
namespace Two.Cell
open Real

private def flipS : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (-z.1-z.2,z.2)
  invFun z := (-z.1-z.2,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

private lemma refl_norm (c : Cell) (hs : 2*c.s=c.a) (z : ℤ × ℤ) :
    Q c.a c.s c.h 0 0 (flipS z) = Q c.a c.s c.h 0 0 z := by
  change Q c.a c.s c.h 0 0 (-z.1-z.2,z.2) = _
  simp only [Q, Int.cast_sub, Int.cast_neg, ← hs]
  ring

private lemma other_rows (c : Cell) (hs : 2*c.s=c.a) {z : ℤ × ℤ}
    (hq : Q c.a c.s c.h 0 0 z = 4*c.h^2)
    (h₁ : z ≠ (-1,2)) (h₂ : z ≠ (1,-2)) : z.2 = 0 ∨ z.2 = 1 ∨ z.2 = -1 := by
  rcases z with ⟨m,n⟩
  simp only [Q,sub_zero,add_zero] at hq
  change n = 0 ∨ n = 1 ∨ n = -1
  have hn : -2 ≤ n ∧ n ≤ 2 := by
    constructor
    · by_contra! he
      have he' : (n:ℝ) < -2 := by exact_mod_cast he
      have h : c.h * n < -(2*c.h) := by nlinarith [c.hh]
      nlinarith [c.hh, sq_nonneg (c.a*m+c.s*n)]
    · by_contra! he
      have he' : (2:ℝ) < n := by exact_mod_cast he
      have h : 2*c.h < c.h * n := by nlinarith [c.hh]
      nlinarith [c.hh, sq_nonneg (c.a*m+c.s*n)]
  have hm : n ≠ 2 := by
    intro e
    apply h₁
    refine Prod.ext ?_ e
    rw [e] at hq
    norm_num at hq
    have hx : c.a*m + c.s*2 = 0 := by nlinarith
    have hz : c.a * ((m:ℝ)+1) = 0 := by linarith
    have hm' : (m:ℝ) = -1 := by linarith [(mul_eq_zero.mp hz).resolve_left c.ha.ne']
    exact_mod_cast hm'
  have hm' : n ≠ -2 := by
    intro e
    apply h₂
    refine Prod.ext ?_ e
    rw [e] at hq
    norm_num at hq
    have hx : c.a*m + c.s*(-2) = 0 := by nlinarith
    have hz : c.a * ((m:ℝ)-1) = 0 := by linarith
    have hm'' : (m:ℝ) = 1 := by linarith [(mul_eq_zero.mp hz).resolve_left c.ha.ne']
    exact_mod_cast hm''
  omega

private lemma cos_outer {x y : ℝ} (h : cos (x-y) = -1) : cos x + cos y = 0 := by
  have hs := sin_eq_zero_iff_cos_eq.mpr (Or.inr h)
  rw [show cos x = cos ((x-y)+y) by rw [sub_add_cancel], cos_add, h, hs]
  ring

private lemma j_complement (c : Cell) (hv : cos (2*π*c.v) = -1)
    {z : ℤ × ℤ} (h : z.2 = 1 ∨ z.2 = -1) :
    J c.u c.v z + J c.u c.v (flipS z) = 2 := by
  have hk : cos (2*π*c.v) = cos π := hv.trans cos_pi.symm
  have ho : cos ((↑(2*z.1+z.2 : ℤ) : ℝ)*π) = -1 := by
    rcases h with h|h
    · rw [h,show (↑(2*z.1+1 : ℤ) : ℝ)*π = π + z.1*(2*π) by push_cast; ring,
        cos_add_int_mul_two_pi, cos_pi]
    · rw [h, show (↑(2*z.1+ -1 : ℤ) : ℝ)*π = -π + z.1*(2*π) by push_cast; ring,
        cos_add_int_mul_two_pi, cos_neg, cos_pi]
  have hl : cos (2*π*(z.1*c.v+z.2*c.u) - 2*π*((flipS z).1*c.v + (flipS z).2*c.u)) = -1 := by
    convert (cosZ hk (2*z.1+z.2)).trans ho using 2
    change 2*π*(z.1*c.v+z.2*c.u) - 2*π*((↑(-z.1-z.2:ℤ):ℝ)*c.v + z.2*c.u) = _
    push_cast
    ring
  unfold J
  linarith only [cos_outer hl]

theorem W_second {c d : Cell} (ha : c.a = d.a) (hs : c.s = d.s) (hh : c.h = d.h)
    (h : 2*c.s=c.a) (hv : cos (2*π*c.v) = -1) (hw : cos (2*π*d.v) = -1)
    (he : c.W (4*c.h^2) = d.W (4*c.h^2)) : J c.u c.v (-1,2) = J d.u d.v (-1,2) := by
  let fc := fun z => if Q c.a c.s c.h 0 0 z = 4*c.h^2 then J c.u c.v z else 0
  let fd := fun z => if Q c.a c.s c.h 0 0 z = 4*c.h^2 then J d.u d.v z else 0
  let g := fun z => fc z - fd z
  have hc : Summable fc := c.shellSummable _ _ _ _
  have hd : Summable fd := c.shellSummable _ _ _ _
  have hg : Summable g := hc.sub hd
  have hgf : Summable (fun z => g (flipS z)) := flipS.summable_iff.mpr hg
  have hz : (∑' z, g z) = 0 := by
    unfold W wt at he
    rw [← ha, ← hs, ← hh] at he
    exact (hc.tsum_sub hd).trans (sub_eq_zero.mpr he)
  have heq : (∑' z, (g z + g (flipS z))) = 0 := by
    rw [hg.tsum_add hgf, flipS.tsum_eq g, hz, add_zero]
  have ht (z : ℤ × ℤ) (hz' : z ∉ ({(-1,2),(1,-2)} : Finset (ℤ × ℤ))) :
      g z + g (flipS z) = 0 := by
    unfold g fc fd
    rw [refl_norm c h z]
    by_cases hq : Q c.a c.s c.h 0 0 z = 4*c.h^2
    · simp only [if_pos hq]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
      rcases other_rows c h hq hz'.1 hz'.2 with h0|h1
      · have eq (w : ℤ × ℤ) (h0 : w.2 = 0) : J c.u c.v w = J d.u d.v w := by
          simp only [J,h0,Int.cast_zero,zero_mul,add_zero]
          rw [mul_left_comm, cosZ (hv.trans hw.symm) w.1, mul_left_comm]
        rw [eq z h0, eq (flipS z) h0]
        ring
      · linarith only [j_complement c hv h1, j_complement d hw h1]
    · simp [hq]
  rw [tsum_eq_sum ht, Finset.sum_pair (by decide)] at heq
  have h1 : flipS (-1,2) = (-1,2) := by change ((-(-1:ℤ)-2), (2:ℤ)) = _; decide
  have h2 : flipS (1,-2) = (1,-2) := by change ((-(1:ℤ)- -2), (-2:ℤ)) = _; decide
  have h3 : Q c.a c.s c.h 0 0 (-1,2) = 4*c.h^2 := by simp [Q,← h]; ring
  have h4 : Q c.a c.s c.h 0 0 (1,-2) = 4*c.h^2 := by simp [Q,← h]; ring
  have h5 (a : Cell) : J a.u a.v (1,-2) = J a.u a.v (-1,2) := by simpa using a.sjneg (-1,2)
  simp only [h1,h2,g,fc,fd,h3,h4,if_true,h5 c,h5 d] at heq
  linarith only [heq]

end Two.Cell
end
end

/-! ## Edges -/

section
noncomputable section
namespace Two.Cell
def cross (c : Cell) := c.a*c.s
variable (c : Cell)
theorem cross0 : 0 ≤ c.cross := mul_nonneg c.ha.le c.hs
theorem cross2 : 2*c.cross ≤ c.a^2 := by
  unfold cross; nlinarith [c.ha,c.hs']
theorem cross2eq : 2*c.cross = c.a^2 ↔ 2*c.s = c.a := by
  unfold cross
  constructor
  · intro e
    apply mul_left_cancel₀ c.ha.ne'
    linarith
  · intro e
    rw [← e];ring
theorem edge : c.p*c.a^2 = c.A^2+c.cross^2 := by unfold p cross A;ring
theorem third : c.b = c.a^2 + c.p - 2*c.cross := by unfold b p cross;ring
theorem cross_strict {d : Cell} (hq : c.a^2 < d.a^2) (hA : c.A=d.A)
    (he : c.p = d.a^2) :
    2*c.s ≠ c.a ∧ c.b < 3*d.a^2 ∧ c.b < 4*c.a^2 ∧
    0 < d.s ∧ d.b < c.b := by
  have ed := c.edge
  rw [hA, he] at ed
  have hd := d.edge
  have dq := d.all_pos
  have eq : 3*d.a^2*d.a^2 ≤ 4*(d.a^2*c.a^2-c.cross^2) := by linarith [d.a_bound]
  have ec : 2*c.s ≠ c.a := by
    intro e
    have e' := c.cross2eq.mpr e
    have z := congrArg (fun x : ℝ => x^2) e'
    nlinarith only [eq, z, mul_pos (sub_pos.mpr hq) (show 0 < 3*d.a^2-c.a^2 by linarith)]
  have hct : c.cross < d.cross := by
    by_contra! ord
    nlinarith only [ed,hd,mul_pos (sub_pos.mpr hq) dq,
      mul_le_mul_of_nonneg_right d.pn dq.le, mul_self_le_mul_self d.cross0 ord]
  have hf : 3*d.a^2 ≤ 4*c.a^2 := by
    by_contra! h
    nlinarith only [eq,sq_nonneg c.cross,mul_pos (sub_pos.mpr h) dq]
  refine ⟨ec, by linarith [c.b_bound], by linarith [c.b_bound, c.all_pos], ?_, ?_⟩
  · by_contra! h
    have e := le_antisymm h d.hs
    have m : d.cross=0 := by simp [cross,e]
    linarith [c.cross0]
  · rw [d.third,c.third,he]
    have lt : d.p - c.a^2 < 2*(d.cross-c.cross) := by
      apply lt_of_mul_lt_mul_right _ dq.le
      nlinarith only [hd,ed, mul_pos (sub_pos.mpr hct)
        (show 0 < 2*d.a^2 - (d.cross+c.cross) by linarith [c.cross2,d.cross2])]
    linarith

theorem cross_same {d : Cell} (hq : c.a^2 < d.a^2) (hA : c.A=d.A)
    (he : c.p = d.p) : 0 < d.s ∧ d.b < c.b := by
  have e := c.edge
  rw [hA,he] at e
  have f := d.edge
  have hct : c.cross < d.cross := by
    by_contra! ord
    nlinarith only [e,f,mul_pos (sub_pos.mpr hq) d.p_pos,mul_self_le_mul_self d.cross0 ord]
  constructor
  · by_contra! h
    have k : d.cross = 0 := by simp [cross,le_antisymm h d.hs]
    linarith [c.cross0]
  · rw [d.third,c.third,he]
    have lt : d.a^2 - c.a^2 < 2*(d.cross-c.cross) := by
      apply lt_of_mul_lt_mul_right _ d.p_pos.le
      nlinarith only [e,f,mul_pos (sub_pos.mpr hct)
        (show 0 < 2*d.p - (d.cross+c.cross) by linarith [c.cross2,d.cross2,d.pn,d.p_pos])]
    linarith

theorem s_strict {d : Cell} (ha : c.a=d.a) (hh : c.h=d.h) (hs : c.s < d.s) :
    c.p < d.p ∧ d.b < c.b := by
  have t := d.hs'
  unfold p b; rw [ha,hh]
  constructor
  · nlinarith [c.hs]
  · nlinarith only [mul_pos (sub_pos.mpr hs) (show 0 < 2*d.a-(c.s+d.s) by linarith [d.ha])]

end Two.Cell
end
end

/-! ## Light -/

section
noncomputable section
namespace Two.Cell
open Real
variable (c : Cell) {r : ℝ}

theorem below (hr : 0 < r) (ha : r < c.a^2) : c.W r = 0 := by
  have hp := ha.trans_le c.pn
  have hb := hp.trans_le c.p_le_b
  rw [c.W_small hr hb.le (by linarith)]
  simp [ha.ne,hp.ne,hb.ne]

theorem no_first (hc : ¬ c.Half) (hw : c.W (c.a^2)=0) :
    C c.v = -1 ∧ c.a^2 < c.p := by
  rw [c.W_small c.all_pos (c.pn.trans c.p_le_b) (by linarith [c.all_pos]),J1,J2,J3,J4,if_pos rfl] at hw
  have e : 0 ≤ 1+C c.v := by linarith [show -1 ≤ C c.v from neg_one_le_cos _]
  have f (x : ℝ) : 0 ≤ 1+C x := by linarith [show -1 ≤ C x from neg_one_le_cos _]
  have g : C c.v = -1 := by
    split_ifs at hw <;> linarith [f c.u,f (c.u-c.v),f (c.u+c.v)]
  refine ⟨g, lt_of_le_of_ne c.pn ?_⟩
  intro k
  apply hc
  rw [Half,C_half,C_half]
  refine ⟨Or.inr ?_,Or.inr g⟩
  rw [if_pos k] at hw
  split_ifs at hw <;> linarith [f c.u,f (c.u-c.v),f (c.u+c.v)]

theorem dark_trig (hv : C c.v = -1) : C (c.u-c.v) = -C c.u ∧ C (c.u+c.v) = -C c.u := by
  have ht := sin_eq_zero_iff_cos_eq.mpr (Or.inr (show cos (2*π*c.v) = -1 from hv))
  unfold C at *
  rw [mul_sub,mul_add,cos_sub,cos_add,ht,hv]
  constructor <;> ring
theorem dark_range (hc : ¬ c.Half) (hv : C c.v = -1) :
    -1 < C c.u ∧ C c.u < 1 := by
  rw [Half,C_half,C_half] at hc
  exact ⟨lt_of_le_of_ne (neg_one_le_cos _) (fun e => hc ⟨Or.inr e.symm,Or.inr hv⟩),
    lt_of_le_of_ne (cos_le_one _) (fun e => hc ⟨Or.inl e,Or.inr hv⟩)⟩
theorem dark_below (hv : C c.v = -1) (hr : 0 < r) (hp : r < c.p)
    (h4 : r < 4*c.a^2) : c.W r = 0 := by
  have hb := hp.trans_le c.p_le_b
  rw [c.W_small hr hb.le h4,J1,hv]
  simp [hp.ne,hb.ne]
theorem dark_gap (hv : C c.v = -1) (hr : c.p < r) (hb : r < c.b)
    (h4 : r < 4*c.a^2) : c.W r = 0 := by
  rw [c.W_small (c.p_pos.trans hr) hb.le h4,J1,hv]
  simp [hr.ne', hb.ne]
theorem dark_p_formula (hv : C c.v = -1) (h4 : c.p ≤ 4*c.a^2) :
    c.W c.p = (if c.p=4*c.a^2 then 4 else 0) +
      (if c.p=c.b then 4 else 2*(1+C c.u)) := by
  have k : ¬ (c.s=0 ∧ c.p=c.b) := by
    rintro ⟨hs,hpb⟩
    have := c.b_eq_p.mp hpb.symm
    linarith [c.ha]
  have ht := (c.dark_trig hv).1
  rcases h4.eq_or_lt with he|he
  · have w := c.W_four (he ▸ c.p_le_b)
    rw [← he, J7,Cdouble,hv,J2,J3,ht,if_neg k] at w
    rw [w,if_pos he,if_pos rfl]
    split <;> ring
  · rw [c.W_small c.p_pos c.p_le_b he,J1,J2,J3,hv,ht,if_neg k,if_neg he.ne,if_pos rfl]
    split_ifs <;> ring
theorem dark_p (hc : ¬ c.Half) (hv : C c.v = -1) (h4 : c.p < 4*c.a^2) :
    0 < c.W c.p ∧ c.W c.p ≤ 4 ∧ (c.W c.p = 4 ↔ c.p=c.b) := by
  obtain ⟨a,b⟩ := c.dark_range hc hv
  rw [c.dark_p_formula hv h4.le,if_neg h4.ne]
  by_cases he : c.p=c.b
  · rw [if_pos he];exact ⟨by linarith,by linarith,fun _ => he,by intros;linarith⟩
  · rw [if_neg he]
    exact ⟨by linarith,by linarith,fun h => by linarith, fun h => (he h).elim⟩
theorem dark_four (hv : C c.v = -1) (h4 : 4*c.a^2 < c.p) : c.W (4*c.a^2) = 4 := by
  have hb := h4.trans_le c.p_le_b
  rw [c.W_four hb.le,J7,Cdouble,hv]
  norm_num [h4.ne,hb.ne]
theorem dark_b (hc : ¬ c.Half) (hv : C c.v = -1) (hp : c.p < c.b) (h4 : c.b < 4*c.a^2) :
    0 < c.W c.b ∧ (0 < c.s → c.W c.b < 4) := by
  obtain ⟨a,b⟩ := c.dark_range hc hv
  rw [c.W_small c.b_pos le_rfl h4,J1,hv,J3,J4,if_neg hp.ne',if_pos rfl,
     (c.dark_trig hv).1,(c.dark_trig hv).2]
  split_ifs <;> constructor <;> (first | linarith | intro; simp_all <;> linarith)

end Two.Cell
end
end

/-! ## Shape -/

section
noncomputable section
namespace Two.Cell
open Real
variable (c : Cell) {d : Cell} {r : ℝ}
theorem opposite {x y : ℝ} (e : C (x-y) = -1) : C x = -C y := by
  have f : sin (2*π*(x-y)) = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inr e)
  have w : C x = cos (2*π*(x-y)+2*π*y) := congrArg cos (by ring)
  unfold C at e
  rw [w, cos_add,e,f]
  unfold C; ring
theorem posJ (u : ℝ) : 0 ≤ 1 + C u := by linarith [show -1 ≤ C u from neg_one_le_cos _]
def extra (r : ℝ) : ℝ :=
    (if r = c.p then 1+C c.u else 0) +
    (if r = c.b then 1+C (c.u-c.v) else 0) +
    (if c.s=0 ∧ r=c.b then 1+C (c.u+c.v) else 0)
theorem decomp (hr : 0 < r) (hb : r ≤ c.b) :
    c.W r = 2*(H c.a c.v r + c.extra r) := by
  rw [c.W_b hr hb,J2,J3,J4]
  unfold extra;ring
theorem decomp_small (hr : 0 < r) (hb : r ≤ c.b) (h4 : r < 4*c.a^2) :
    c.W r = 2*((if r=c.a^2 then 1+C c.v else 0)+c.extra r) := by
  rw [c.W_small hr hb h4,J1,J2,J3,J4]
  unfold extra;ring
theorem singular (hp : c.extra c.p = 0) (hb : c.extra c.b = 0) : c.Half := by
  unfold extra at *
  rw [if_pos rfl] at hp hb
  have eu : C c.u = -1 := by
    split_ifs at hp <;> linarith [posJ c.u,posJ (c.u-c.v),posJ (c.u+c.v)]
  have ev : C (c.u-c.v) = -1 := by
    split_ifs at hb <;> linarith [posJ c.u,posJ (c.u-c.v),posJ (c.u+c.v)]
  exact ⟨C_half.mpr (.inr eu),C_half.mpr (.inl (by linarith [opposite ev]))⟩
theorem horizontal (hp : c.a^2 < c.p) :
    c.W (c.a^2) = 2*(1+C c.v) := by
  have hb := hp.trans_le c.p_le_b
  rw [c.decomp_small c.all_pos hb.le (by linarith [c.all_pos])]
  simp [extra,hp.ne,hb.ne]
theorem same_horiz (ha : c.a=d.a) (hp : c.a^2 < c.p) (hq : d.a^2 < d.p)
    (hw : ∀ r, c.W r = d.W r) : C c.v = C d.v := by
  have he := c.horizontal hp
  rw [hw,ha,d.horizontal hq] at he
  linarith
theorem extra_gap (hp : c.p < r) (hb : r < c.b) : c.extra r = 0 := by
  simp [extra,hp.ne',hb.ne]
theorem same_shape_aux (hd : ¬d.Half) (ha : c.a=d.a) (hh : c.h=d.h)
    (hw : ∀ r, c.W r = d.W r) (hs : c.s < d.s) : False := by
  obtain ⟨hp,hb⟩ := c.s_strict ha hh hs
  have gap (r : ℝ) (hr : d.p ≤ r) (hr' : r ≤ d.b) : d.extra r = 0 := by
    have lo := hp.trans_le hr
    have hi := hr'.trans_lt hb
    have ha0 := c.p_pos.trans lo
    have e := hw r
    rcases c.pn.eq_or_lt with h|h
    · have h4 : r < 4*c.a^2 := by linarith [c.all_pos,c.b_bound]
      rw [c.decomp_small ha0 hi.le h4,d.decomp_small ha0 hr' (by rwa [← ha]),
        ←ha,if_neg (show r ≠ c.a^2 by linarith), if_neg (show r ≠ c.a^2 by linarith), c.extra_gap lo hi] at e
      linarith
    · have eq := c.same_horiz ha h (by rw [← ha];exact h.trans hp) hw
      rw [c.decomp ha0 hi.le,d.decomp ha0 hr',ha,H_congr eq,c.extra_gap lo hi] at e
      linarith
  exact hd (d.singular (gap _ le_rfl d.p_le_b) (gap _ d.p_le_b le_rfl))

theorem same_shape (hc : ¬c.Half) (hd : ¬d.Half) (ha : c.a=d.a) (hA : c.A=d.A)
    (hw : ∀ r, c.W r = d.W r) : c.s = d.s ∧ c.h = d.h := by
  unfold A at hA
  rw [ha] at hA
  have hh := mul_left_cancel₀ d.ha.ne' hA
  refine ⟨le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_),hh⟩
  · exact d.same_shape_aux hc ha.symm hh.symm (fun r => (hw r).symm)
  · exact c.same_shape_aux hd ha hh hw
end Two.Cell
end
end

/-! ## ShiftBase -/

section
noncomputable section
namespace Two.Cell
open Real

variable (c : Cell) {r : ℝ}

lemma st_min {m n : ℤ} (hn : m ≠ 0 ∨ n ≠ 0) :
    c.a^2 ≤ (c.a * m + c.s * n)^2 + (c.h * n)^2 := by
  have pos (k : ℤ) (h : k ≠ 0) : 1 ≤ (k : ℝ)^2 := by
    have h' : (1:ℤ) ≤ k^2 := by have := sq_pos_of_ne_zero h; omega
    exact_mod_cast h'
  by_cases hn0 : n = 0
  · have hm := hn.resolve_right (not_not.mpr hn0)
    have he := mul_le_mul_of_nonneg_left (pos m hm) (sq_nonneg c.a)
    rw [hn0]
    push_cast
    linarith
  by_cases hm0 : m = 0
  · have he := mul_le_mul_of_nonneg_left (pos n hn0) (by positivity : 0 ≤ c.s^2+c.h^2)
    rw [hm0]
    push_cast
    linarith only [he,c.hp]
  have hh := psQBound c 0 0 (m,n)
  simp only [Q, sub_zero, add_zero, neg_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (pos m hm0) (sq_nonneg c.a),
    mul_le_mul_of_nonneg_left (pos n hn0) (sq_nonneg c.a)]

theorem T_short (ht : 2 ≤ c.T r) (hr : 4*r ≤ c.a^2) : c.Half := by
  obtain ⟨z,hz⟩ := c.T_get (show c.T r ≠ 0 by linarith)
  have hw : ∃ w, Q c.a c.s c.h c.u c.v w = r ∧ w ≠ z := by
    by_contra! e
    have ht' := c.T_one z (fun w hw => e w (hw.trans hz))
    rw [hz] at ht'
    linarith
  obtain ⟨w,hw,hne⟩ := hw
  have hm := c.st_min (m := w.1-z.1) (n := w.2-z.2)
    (by by_contra! e; exact hne (Prod.ext (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2)))
  push_cast at hm
  unfold Q at hz hw
  let X := c.a * ((w.1 : ℝ)+z.1-2*c.u) + c.s * ((w.2 : ℝ)+z.2+2*c.v)
  let Y := c.h * ((w.2 : ℝ)+z.2+2*c.v)
  have hh : X^2 + Y^2 ≤ 0 := by
    unfold X Y
    linarith only [hm,hz,hw,hr]
  have hy : Y = 0 := by nlinarith only [hh,sq_nonneg X,sq_nonneg Y]
  have hx : X = 0 := by nlinarith only [hh,sq_nonneg X,sq_nonneg Y]
  have hv := (mul_eq_zero.mp hy).resolve_left c.hh.ne'
  unfold X at hx
  rw [hv, mul_zero, add_zero] at hx
  have hu := (mul_eq_zero.mp hx).resolve_left c.ha.ne'
  exact ⟨⟨w.1+z.1,by push_cast; linarith⟩,⟨-(w.2+z.2),by push_cast; linarith⟩⟩

lemma st_half_row (hv : C c.v = -1) : ∃ n : ℤ, n + c.v = 1/2 := by
  have h : C c.v = C (1/2) := by rw [hv]; norm_num [C,show 2*π*(1/2)=π by ring]
  rcases Cmod h with ⟨n,hn⟩|⟨n,hn⟩
  · exact ⟨-n,by push_cast; linarith⟩
  · exact ⟨1-n,by push_cast; linarith⟩

lemma st_rows (hv : C c.v = -1) {z : ℤ × ℤ}
    (h : 4 * Q c.a c.s c.h c.u c.v z < 9*c.h^2) :
    (z.2 : ℝ) + c.v = 1/2 ∨ (z.2 : ℝ) + c.v = -(1/2) := by
  obtain ⟨n,hn⟩ := c.st_half_row hv
  have hh : (c.h * ((z.2 : ℝ) + c.v))^2 < (3*c.h/2)^2 := by
    unfold Q at h
    linarith [sq_nonneg (c.a*(z.1-c.u) + c.s*(z.2+c.v))]
  have he : -(3*c.h/2) < c.h * ((z.2 : ℝ) + c.v) ∧ c.h * ((z.2 : ℝ) + c.v) < 3*c.h/2 :=
    abs_lt.mp (by
      nlinarith [c.hh, abs_nonneg (c.h * ((z.2 : ℝ) + c.v)),
        sq_abs (c.h * ((z.2 : ℝ) + c.v))])
  have h1 : (-(2:ℝ) : ℝ) < (z.2:ℝ)-n := by
    apply lt_of_mul_lt_mul_left _ c.hh.le
    linarith only [he.1,congrArg (fun x => c.h*x) hn]
  have h2 : (z.2:ℝ)-n < 1 := by
    apply lt_of_mul_lt_mul_left _ c.hh.le
    linarith only [he.2,congrArg (fun x => c.h*x) hn]
  have h1' : -2 < z.2-n := by exact_mod_cast h1
  have h2' : z.2-n < 1 := by exact_mod_cast h2
  have he' : z.2 = n ∨ z.2 = n-1 := by omega
  rcases he' with e|e
  · exact .inl (by rwa [e])
  · exact .inr (by rw [e];push_cast; linarith)

theorem T_shear (hs : 2*c.s=c.a) (hv : C c.v = -1) (ht : c.T (c.p/4) ≠ 0) : c.Half := by
  obtain ⟨z,hz⟩ := c.T_get ht
  refine ⟨?_,C_half.mpr (.inr hv)⟩
  have h : 4 * Q c.a c.s c.h c.u c.v z < 9*c.h^2 := by
    rw [hz]
    unfold p
    nlinarith [c.h_bound,c.ha]
  let X := c.a*(z.1-c.u)+c.s*(z.2+c.v)
  have hx : X^2 = (c.a/4)^2 := by
    change X^2 + _ = _ at hz
    unfold p at hz
    rcases c.st_rows hv h with e|e <;> rw [e] at hz <;> rw [← hs] <;> linarith only [hz]
  have hu : ∀ {i : ℤ}, (i : ℝ) = 2*((z.1 : ℝ)-c.u) → ∃ k : ℤ, 2*c.u = k := by
    intro i hi
    exact ⟨2*z.1-i,by push_cast;linarith⟩
  have test : ∀ i : ℤ, ((i:ℝ)*c.a = 2*c.a*((z.1 : ℝ)-c.u)) → ∃ k : ℤ, 2*c.u = k := by
    intro i hi
    apply hu (i := i)
    apply mul_right_cancel₀ c.ha.ne'
    linarith
  unfold X at hx
  rcases c.st_rows hv h with e|e <;> rw [e] at hx <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h'|h'
  · apply test 0;push_cast;linarith
  · apply test (-1);push_cast;linarith
  · apply test 1;push_cast;linarith
  · apply test 0;push_cast;linarith

end Two.Cell
end
end

/-! ## ShiftRows -/

section
noncomputable section
namespace Two.Cell
open Real

variable (c : Cell)

private lemma nearInt {m : ℤ} (h : |c.a * m| < c.a) : m = 0 := by
  rw [abs_mul, abs_of_pos c.ha] at h
  have h' : |(m : ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_left _ c.ha.le
    rwa [mul_one]
  have hm : |m| < (1:ℤ) := by exact_mod_cast h'
  obtain ⟨h1,h2⟩ := abs_lt.mp hm
  omega

private lemma notShift (hs : 0 < c.s) (m : ℤ) : c.a * m ≠ c.s := by
  intro h
  have hm := c.nearInt (m := m) (by rw [h,abs_of_pos hs];linarith [c.hs'])
  rw [hm, Int.cast_zero, mul_zero] at h
  exact hs.ne h

private lemma centered (n : ℤ) :
    ∃ m : ℤ, -(c.a/2) < c.a*(m-c.u) + c.s*(n+c.v) ∧
      c.a*(m-c.u) + c.s*(n+c.v) ≤ c.a/2 := by
  let t := c.u - c.s*(n+c.v)/c.a + 1/2
  refine ⟨⌊t⌋, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) c.ha
    unfold t at h
    have h' : c.a * (c.s*(n+c.v)/c.a) = c.s*(n+c.v) := by
      field_simp [c.ha.ne']
    linarith
  · have h := mul_le_mul_of_nonneg_left (Int.floor_le t) c.ha.le
    unfold t at h
    have h' : c.a * (c.s*(n+c.v)/c.a) = c.s*(n+c.v) := by
      field_simp [c.ha.ne']
    linarith

private lemma inner_col (hv : C c.v = -1) (hs : 0 < c.s) :
    ∃ z : ℤ × ℤ, ((z.2 : ℝ)+c.v = 1/2 ∨ (z.2 : ℝ)+c.v = -(1/2)) ∧
      |c.a*(z.1-c.u) + c.s*(z.2+c.v)| < c.a/2 := by
  obtain ⟨n,hn⟩ := c.st_half_row hv
  have hn' : ((n-1:ℤ):ℝ)+c.v = -(1/2) := by push_cast; linarith
  obtain ⟨m,hm,hh⟩ := c.centered n
  obtain ⟨k,hk,hk'⟩ := c.centered (n-1)
  rcases lt_or_eq_of_le hh with h|h
  · exact ⟨(m,n),Or.inl hn, abs_lt.mpr ⟨hm,h⟩⟩
  rcases lt_or_eq_of_le hk' with f|f
  · exact ⟨(k,n-1),Or.inr hn', abs_lt.mpr ⟨hk,f⟩⟩
  exfalso
  apply c.notShift hs (k-m)
  push_cast at f ⊢
  linarith

private lemma st_row_unique (hv : C c.v = -1) (hs : 0 < c.s) (hn : ¬ c.Half)
    {z : ℤ × ℤ} (he : (z.2 : ℝ)+c.v = 1/2 ∨ (z.2 : ℝ)+c.v = -(1/2))
    (hx : |c.a*(z.1-c.u) + c.s*(z.2+c.v)| < c.a/2)
    (w : ℤ × ℤ) (hq : Q c.a c.s c.h c.u c.v w = Q c.a c.s c.h c.u c.v z) :
    w = z := by
  let X (q : ℤ × ℤ) := c.a*(q.1-c.u) + c.s*(q.2+c.v)
  let Y (q : ℤ × ℤ) := (q.2 : ℝ)+c.v
  change |X z| < c.a/2 at hx
  have hy : (c.h * Y z)^2 = c.h^2/4 := by
    unfold Y; rcases he with h|h <;> rw [h] <;> ring
  have hr : 4 * Q c.a c.s c.h c.u c.v w < 9*c.h^2 := by
    rw [hq]
    change 4 * (X z^2 + (c.h*Y z)^2) < _
    rw [hy]
    nlinarith [sq_abs (X z), abs_nonneg (X z), c.h_bound, c.ha]
  have hw := c.st_rows hv hr
  have hy' : (c.h * Y w)^2 = c.h^2/4 := by
    unfold Y; rcases hw with h|h <;> rw [h] <;> ring
  have hxx : X w^2 = X z^2 := by
    change X w^2 + (c.h*Y w)^2 = X z^2 + (c.h*Y z)^2 at hq
    linarith
  by_cases h : w.2 = z.2
  · apply Prod.ext _ h
    have he' : c.a * ((w.1-z.1 : ℤ) : ℝ) = X w-X z := by
      unfold X; rw [h];push_cast;ring
    have h' : |X w-X z| < c.a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxx with e|e
      · rw [e,sub_self,abs_zero];exact c.ha
      · rw [e]; apply abs_lt.mpr; constructor <;> linarith [abs_lt.mp hx]
    exact sub_eq_zero.mp (c.nearInt (by rw [he']; exact h'))
  have hne : (w.2:ℝ) ≠ z.2 := by exact_mod_cast h
  have hop : ((w.2:ℝ)+c.v = 1/2 ∧ (z.2:ℝ)+c.v = -(1/2)) ∨
      ((w.2:ℝ)+c.v = -(1/2) ∧ (z.2:ℝ)+c.v = 1/2) := by
    rcases he with e|e <;> rcases hw with f|f
    · exact False.elim (hne (by linarith))
    · exact Or.inr ⟨f,e⟩
    · exact Or.inl ⟨f,e⟩
    · exact False.elim (hne (by linarith))
  exfalso
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxx with e|e
  · unfold X at e
    rcases hop with ⟨hw',hz'⟩|⟨hw',hz'⟩
    · apply c.notShift hs (z.1-w.1)
      rw [hw',hz'] at e
      push_cast; linarith
    · apply c.notShift hs (w.1-z.1)
      rw [hw',hz'] at e
      push_cast; linarith
  · apply hn
    refine ⟨⟨w.1+z.1,?_⟩,C_half.mpr (.inr hv)⟩
    apply mul_right_cancel₀ c.ha.ne'
    unfold X at e
    rcases hop with ⟨hw',hz'⟩|⟨hw',hz'⟩ <;> rw [hw',hz'] at e <;> push_cast <;> linarith

lemma st_hidden_odd (hv : C c.v = -1) (hs : 0 < c.s) (hn : ¬ c.Half) :
    ∃ r : ℝ, 0 < r ∧ c.T r = 1 := by
  obtain ⟨z,he,hx⟩ := c.inner_col hv hs
  refine ⟨_, ?_, c.T_one z (c.st_row_unique hv hs hn he hx)⟩
  unfold Q
  have hy : 0 < (c.h*((z.2 : ℝ)+c.v))^2 := by
    rcases he with h|h <;> rw [h] <;> nlinarith [c.hh]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) hy

end Two.Cell
end
end

/-! ## ShiftTransfer -/

section
noncomputable section
namespace Two.Cell
open Real

variable (c : Cell)

lemma st_invisible (h : c.W (c.a^2) = 0) : C c.v = -1 := by
  have jt (z : ℤ × ℤ) : 0 ≤ J c.u c.v z := by
    unfold J
    linarith [neg_one_le_cos (2 * π * (z.1 * c.v + z.2 * c.u))]
  have hh := c.W_small c.all_pos (c.pn.trans c.p_le_b) (by linarith [c.all_pos])
  have h1 := jt (1,0)
  rw [J1] at h1
  rw [h, if_pos rfl, J1] at hh
  split_ifs at hh <;> linarith only [h1,hh,jt (0,1),jt (-1,1),jt (1,1)]

private lemma st_rect (hs : c.s = 0) (hv : C c.v = -1)
    (hw : ∃ m : ℤ, c.W c.p = 4*m) : c.Half := by
  have hv' := C_half.mpr (.inr hv)
  let e := {c with u := 0}
  have he : e.Half := ⟨⟨0, by simp [e]⟩,hv'⟩
  obtain ⟨k,hk⟩ := e.W_even he c.p_pos
  obtain ⟨m,hm⟩ := hw
  have hne : c.p ≠ c.b := (c.p_lt_b (by linarith [c.ha])).ne
  rw [c.W_b c.p_pos c.p_le_b, if_pos rfl, if_neg hne, if_neg (mt And.right hne), J2] at hm
  have hb : c.p ≠ e.b := hne
  rw [e.W_b c.p_pos c.p_le_b, if_pos (show c.p = e.p from rfl),
    if_neg hb, if_neg (mt And.right hb), J2] at hk
  change 2 * (H c.a c.v c.p + (1+C 0) + 0 + 0) = 4*k at hk
  rw [show C 0 = 1 by simp [C]] at hk
  have h : C c.u = 1 + 2*((m-k : ℤ):ℝ) := by push_cast; linarith only [hm,hk]
  have h1 : (-1:ℝ) ≤ C c.u := neg_one_le_cos _
  have h2 : C c.u ≤ 1 := cos_le_one _
  have hl : (-1:ℤ) ≤ m-k := by exact_mod_cast (show (-1:ℝ) ≤ ((m-k:ℤ):ℝ) by linarith)
  have hu : m-k ≤ 0 := by exact_mod_cast (show ((m-k:ℤ):ℝ) ≤ 0 by linarith)
  refine ⟨C_half.mpr ?_,hv'⟩
  rcases (show m-k=0 ∨ m-k=(-1:ℤ) by omega) with e'|e' <;> rw [e'] at h <;>
    norm_num at h <;> tauto

theorem transfer (d : Cell) (hd : d.Half)
    (hn : ¬ ((∃ m : ℤ, d.u = m) ∧ (∃ n : ℤ, d.v = n)))
    (hw : ∀ r, c.W r = d.W r) (ht : ∀ r, c.P r = d.P r) : c.Half := by
  have he {r : ℝ} (hr : 0 < r) : ∃ k : ℤ, c.T r = 2*k := by
    obtain ⟨l,hl⟩ := d.L_even hr
    obtain ⟨t,hs⟩ := d.T_even hd hr
    obtain ⟨m,hm⟩ := c.L_even hr
    have h := ht r
    unfold P at h
    exact ⟨l+t-m,by push_cast;linarith only [h,hl,hs,hm]⟩
  by_cases h : c.W (c.a^2) = 0
  · have hv := c.st_invisible h
    rcases lt_or_eq_of_le c.hs with hs|hs
    · by_contra h'
      obtain ⟨r,hr,ho⟩ := c.st_hidden_odd hv hs h'
      obtain ⟨k,hk⟩ := he hr
      have hzero : (1:ℤ) = 2*k := by exact_mod_cast ho.symm.trans hk
      omega
    · apply c.st_rect hs.symm hv
      rw [hw]
      exact d.W_even hd c.p_pos
  · rw [hw] at h
    have h' := d.Half_visible hd hn c.all_pos h
    have hr : 0 < c.a^2/4 := by linarith [c.all_pos]
    rw [← ht, P, c.L_lt hr (by linarith [c.all_pos]), zero_add] at h'
    obtain ⟨k,hk⟩ := he hr
    obtain ⟨z,hz⟩ := c.T_get h'
    have hp := c.T_pos z
    rw [hz,hk] at hp
    have hp' : (0:ℤ) < 2*k := by exact_mod_cast hp
    apply c.T_short (r := c.a^2/4) _ (by linarith)
    rw [hk]
    exact_mod_cast (show (2:ℤ) ≤ 2*k by omega)

end Two.Cell
end
end

/-! ## Bright -/

section
noncomputable section
namespace Two.Cell
variable {c d : Cell}
/-- For the larger minimum, the two first nonhorizontal directions both
fit into a gap on the first side, unless the second lattice is rhombic. -/
theorem bright_exclusion (hc : ¬ c.Half) (hd : ¬ d.Half)
    (hA : c.A=d.A) (hw : ∀ r, c.W r=d.W r) (hq : c.a^2 < d.a^2)
    (hv : C c.v= -1) (eq : c.p=d.a^2) : False := by
  obtain ⟨ht,hb3,hb4,hs,hb⟩ := c.cross_strict hq hA eq
  have hpb := c.p_lt_b ht
  have g (r : ℝ) (hr : d.a^2 < r) (hr' : r ≤ d.b) : d.extra r = 0 := by
    have hlo : c.p < r := by rwa [eq]
    have hhi := hr'.trans_lt hb
    have h4 : r < 4*d.a^2 := by linarith
    have e := hw r
    rw [c.dark_gap hv hlo hhi (by linarith), d.decomp_small (d.all_pos.trans hr) hr' h4,
        if_neg hr.ne'] at e
    linarith
  rcases d.pn.eq_or_lt with k|k
  · rcases d.p_le_b.eq_or_lt with w|w
    · have hs' := d.b_eq_p.mp w.symm
      have hh := (c.dark_b hc hv hpb hb4).1
      rw [hw,d.W_hex_gap k.symm hs' (by linarith) hb3] at hh
      exact lt_irrefl _ hh
    · have he := g _ (k.trans_lt w) le_rfl
      have e1 : C (d.u-d.v)= -1 := by
        simp [extra,hs.ne',w.ne'] at he
        linarith
      have e2 : d.W (d.a^2) = 4 := by
        rw [d.W_small d.all_pos (k.trans_le w.le) (by linarith [d.all_pos]),J1,J2,if_pos rfl,if_pos k]
        simp [hs.ne',(k.trans_lt w).ne]
        linarith [opposite e1]
      have e3 : c.W c.p = 4 := by rw [hw,eq,e2]
      exact hpb.ne ((c.dark_p hc hv (by linarith)).2.2.mp e3)
  · exact hd (d.singular (g _ k d.p_le_b) (g _ (k.trans_le d.p_le_b) le_rfl))

theorem upper_quarter (hd : ¬ d.Half) (hp : ∀ r, c.P r=d.P r)
    (hq : c.a^2 < d.a^2) : 2 ≤ d.T (c.a^2) ∧ d.a^2 < 4*c.a^2 := by
  have t : 0 ≤ c.T (c.a^2) := by
    unfold T cnt
    exact tsum_nonneg fun i => by split <;> norm_num
  have e := hp (c.a^2)
  unfold P at e
  rw [d.L_lt c.all_pos hq] at e
  have m : 2 ≤ d.T (c.a^2) := by linarith [c.L_a]
  exact ⟨m,lt_of_not_ge (fun hr => hd (d.T_short m hr))⟩

/-- For unequal lattice minima the shortest shells must BOTH be absent. -/
theorem hide_second (hc : ¬ c.Half) (hd : ¬ d.Half)
    (hA : c.A=d.A) (hw : ∀ r, c.W r=d.W r) (hq : c.a^2 < d.a^2)
    (hv : C c.v= -1) (h4 : d.a^2 < 4*c.a^2) : c.W (d.a^2)=0 := by
  rcases lt_trichotomy c.p (d.a^2) with k|k|k
  · have l := (c.dark_p hc hv (k.trans h4)).1
    rw [hw,d.below c.p_pos k] at l
    exact (lt_irrefl _ l).elim
  · exact (bright_exclusion hc hd hA hw hq hv k).elim
  · exact c.dark_below hv d.all_pos k h4
end Two.Cell
end
end

/-! ## Dark -/

section
noncomputable section
namespace Two.Cell
variable {c d : Cell}

theorem dark_hit (c : Cell) (hc : ¬ c.Half) (hv : C c.v = -1) :
    0 < c.W (min c.p (4*c.a^2)) := by
  rcases lt_trichotomy c.p (4*c.a^2) with h|h|h
  · rw [min_eq_left h.le]
    exact (c.dark_p hc hv h).1
  · rw [min_eq_left h.le, c.dark_p_formula hv h.le, if_pos h]
    split <;> linarith [(c.dark_range hc hv).1]
  · rw [min_eq_right h.le,c.dark_four hv h];norm_num

theorem dark_shared (hc : ¬ c.Half) (hd : ¬ d.Half)
    (hw : ∀ r, c.W r = d.W r) (hv : C c.v = -1) (hv' : C d.v = -1) :
    min c.p (4*c.a^2) = min d.p (4*d.a^2) := by
  rcases lt_trichotomy (min c.p (4*c.a^2)) (min d.p (4*d.a^2)) with h | h | h
  · obtain ⟨e,f⟩ := lt_min_iff.mp h
    have z := c.dark_hit hc hv
    rw [hw,d.dark_below hv' (lt_min c.p_pos (by linarith [c.all_pos])) e f] at z
    exact (lt_irrefl _ z).elim
  · exact h
  · obtain ⟨e,f⟩ := lt_min_iff.mp h
    have z := d.dark_hit hd hv'
    rw [←hw,c.dark_below hv (lt_min d.p_pos (by linarith [d.all_pos])) e f] at z
    exact (lt_irrefl _ z).elim

theorem dark_contra (hc : ¬ c.Half) (hd : ¬ d.Half)
    (hA : c.A=d.A) (hw : ∀ r, c.W r=d.W r) (hq : c.a^2 < d.a^2)
    (hv : C c.v= -1) (hv' : C d.v= -1) (ht : 2 ≤ d.T (c.a^2)) : False := by
  have e := dark_shared hc hd hw hv hv'
  have et : d.p < 4*d.a^2 := by
    by_contra! hh
    rw [min_eq_right hh] at e
    linarith [min_le_right c.p (4*c.a^2)]
  rw [min_eq_left et.le] at e
  obtain ⟨dp,du,de⟩ := d.dark_p hd hv' et
  rcases lt_trichotomy c.p (4*c.a^2) with z | z | z
  · rw [min_eq_left z.le] at e
    obtain ⟨ds,gap⟩ := c.cross_same hq hA e
    have hpb : c.p < c.b := by linarith [d.p_le_b]
    have db : d.p < d.b := by
      refine lt_of_le_of_ne d.p_le_b ?_
      intro eq
      apply hpb.ne
      apply (c.dark_p hc hv z).2.2.mp
      rw [hw,e]
      exact de.mpr eq
    rcases lt_trichotomy d.b (4*c.a^2) with h|h|h
    · have t := (d.dark_b hd hv' db (by linarith)).1
      rw [←hw,c.dark_gap hv (by linarith) gap h] at t
      exact lt_irrefl _ t
    · have t := (d.dark_b hd hv' db (by linarith)).2 ds
      rw [←hw,h,c.W_four (by linarith)] at t
      have f : 4*c.a^2 ≠ c.b := by linarith
      norm_num [J7,Cdouble,hv,z.ne',f] at t
    · have t := hw (4*c.a^2)
      have g : 4*c.a^2 < c.b := by linarith
      rw [d.dark_gap hv' (by linarith) h (by linarith),c.W_four g.le] at t
      norm_num [J7,Cdouble,hv,z.ne',g.ne] at t
  · rw [min_eq_left z.le] at e
    rw [← e,←hw,c.dark_p_formula hv z.le,if_pos z] at du
    split at du <;> linarith [(c.dark_range hc hv).1]
  · rw [min_eq_right z.le] at e
    have t : d.W d.p = 4 := by rw [←hw,←e,c.dark_four hv z]
    have hs := d.b_eq_p.mp (de.mp t).symm
    apply hd
    apply d.T_shear hs hv'
    rw [show d.p/4=c.a^2 by linarith]
    linarith

theorem minima_lt (hc : ¬ c.Half) (hd : ¬ d.Half) (hA : c.A=d.A)
    (ht : ∀ r, c.P r=d.P r) (hw : ∀ r, c.W r=d.W r)
    (hq : c.a^2 < d.a^2) : False := by
  have hv := (c.no_first hc ((hw _).trans (d.below c.all_pos hq))).1
  obtain ⟨ht',h4⟩ := upper_quarter hd ht hq
  have hv' := (d.no_first hd ((hw _).symm.trans (hide_second hc hd hA hw hq hv h4))).1
  exact dark_contra hc hd hA hw hq hv hv' ht'
theorem minima (hc : ¬ c.Half) (hd : ¬ d.Half) (hA : c.A=d.A)
    (ht : ∀ r, c.P r=d.P r) (hw : ∀ r, c.W r=d.W r) : c.a=d.a := by
  rcases lt_trichotomy c.a d.a with h|h|h
  · exact (minima_lt hc hd hA ht hw (by nlinarith [c.ha])).elim
  · exact h
  · exact (minima_lt hd hc hA.symm (fun r => (ht r).symm) (fun r => (hw r).symm)
      (by nlinarith [d.ha])).elim
end Two.Cell
end
end

/-! ## Identify -/

section
noncomputable section
namespace Two.Cell
variable {c d : Cell}
theorem recover (ha : c.a=d.a) (hs : c.s=d.s) (hh : c.h=d.h) (hw : ∀ r, c.W r=d.W r) :
    Orbit c.a c.s c.h c.u c.v d.u d.v := by
  have ep : c.p=d.p := by unfold p; rw [hs,hh]
  have eb : c.b=d.b := by unfold b; rw [hs,ha,hh]
  rcases c.pn.eq_or_lt with k|k
  · have k' : d.a^2=d.p := by rwa [← ha,← ep]
    have e := hw (c.a^2)
    rw [c.W_small c.all_pos (k.trans_le c.p_le_b) (by linarith [c.all_pos]),
        ha,d.W_small d.all_pos (k'.trans_le d.p_le_b) (by linarith [d.all_pos]),
        if_pos k',←ha,if_pos k,if_pos rfl,if_pos rfl,J1,J2,J1,J2] at e
    have f := hw ((c.s+c.a)^2+c.h^2)
    rw [c.W_plus k.symm,hs,ha,hh,d.W_plus k'.symm,
      ←hs,←ha,J3,J3,J4,J4,J5,J5,J6,J6] at f
    by_cases z : 2*c.s=c.a
    · have n : c.s ≠ 0 := by intro r;linarith [c.ha]
      have hb := c.b_eq_p.mpr z
      simp only [←eb,←hs,hb,←k,n,false_and,
        J3,↓reduceIte] at e
      simp only [n,z,↓reduceIte] at f
      apply Orbit.hex z k.symm
      · unfold Orbit.sm;linarith
      · unfold Orbit.dbl;linarith
    · have q := c.p_lt_b z
      have n := (k.trans_lt q).ne
      simp only [←eb,n,and_false,↓reduceIte] at e
      simp only [z,↓reduceIte] at f
      apply Orbit.rho k.symm _ (by linarith)
      · by_cases g : c.s=0
        · rw [if_pos g,if_pos g] at f;linarith
        · rw [if_neg g,if_neg g] at f
          have i := hw c.b
          have h4 : c.b < 4*c.a^2 := by linarith [c.b_bound,c.all_pos]
          rw [c.W_small c.b_pos le_rfl h4, eb, d.W_small d.b_pos le_rfl (by rwa [←ha,←eb])] at i
          simp only [←ep,←ha,←hs,←eb,n.symm,q.ne',g,false_and,↓reduceIte,J3] at i
          linarith
      · by_cases g : c.s=0
        · exact .inl g
        right
        have i := hw c.b
        have h4 : c.b < 4*c.a^2 := by linarith [c.b_bound,c.all_pos]
        rw [c.W_small c.b_pos le_rfl h4,eb,d.W_small d.b_pos le_rfl (by rwa [←ha,←eb])] at i
        simp only [←ep,←ha,←hs,←eb,n.symm,q.ne',g,false_and,↓reduceIte,J3] at i
        linarith
  · have hv := c.same_horiz ha k (by rwa [←ha,←ep]) hw
    have m (r : ℝ) (hr : 0 < r) (hb : r ≤ c.b) : c.extra r=d.extra r := by
      have f := hw r
      rw [c.decomp hr hb,d.decomp hr (by rwa [←eb]),ha,H_congr hv] at f
      linarith
    have u := m c.p c.p_pos c.p_le_b
    have v := m c.b c.b_pos le_rfl
    by_cases z : 2*c.s=c.a
    · have n : c.s ≠ 0 := by intro r;linarith [c.ha]
      have hb := c.b_eq_p.mpr z
      simp only [extra,←ep,←eb,←hs,hb,n,false_and,↓reduceIte] at u
      apply Orbit.skew_iff z hv (by linarith)
      intro h
      have l := W_second ha hs hh z h (hv ▸ h : C d.v = -1) (hw _)
      rw [J5,J5] at l
      linarith
    · have q := c.p_lt_b z
      simp only [extra,←ep,←eb,q.ne,and_false,↓reduceIte] at u
      apply Orbit.agree (by linarith) hv
      by_cases g : c.s=0
      · exact .inl g
      simp only [extra,←ep,←eb,←hs,q.ne',g,false_and,↓reduceIte] at v
      exact .inr (by linarith)

theorem proper (c d : Cell) (hc : ¬c.Half) (hd : ¬d.Half)
    (hA : c.A=d.A) (ht : ∀ r, c.P r=d.P r) (hw : ∀ r, c.W r=d.W r) :
    c.a=d.a ∧ c.s=d.s ∧ c.h=d.h ∧ Orbit c.a c.s c.h c.u c.v d.u d.v := by
  have ha := minima hc hd hA ht hw
  obtain ⟨hs,hh⟩ := c.same_shape hc hd ha hA hw
  exact ⟨ha,hs,hh,recover ha hs hh hw⟩

end Two.Cell
end
end

/-! ## GeoBase -/

section
noncomputable section
namespace Two
open OMA.S_isospectral_two_point_planar_crystals_are_congruent
open Metric

namespace Cell
variable (c : Cell)

def pt (x y : ℝ) : Plane := !₂[c.a*x+c.s*y,c.h*y]
def base : Set Plane := Set.range (fun z : ℤ × ℤ => c.pt z.1 z.2)
def pattern : Set Plane := c.base ∪ (fun z => z + c.pt (-c.u) c.v) '' c.base

end Cell

namespace Geo
abbrev Basis := Module.Basis (Fin 2) ℝ Plane
def D (e f : Plane) := e 0*f 1 - e 1*f 0
def B (e f : Plane) := e 0*f 0 + e 1*f 1
def pt (e f : Plane) (x y : ℝ) : Plane := x • e + y • f
def ip (e f : Plane) (z : ℤ × ℤ) := pt e f z.1 z.2
def span (e f : Plane) := Set.range (ip e f)

variable {e f : Plane}

lemma norm_sq (v : Plane) : ‖v‖^2 = B v v := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  unfold B
  ring

lemma lagrange (e f : Plane) : B e f ^2 + D e f ^2 = ‖e‖^2 * ‖f‖^2 := by
  rw [norm_sq,norm_sq]
  unfold D B
  ring

lemma det_pt (e f : Plane) (x y u v : ℝ) :
    D (pt e f x y) (pt e f u v) = (x*v-y*u)*D e f := by
  simp [pt,D]
  ring

lemma repr (b : Basis) (v : Plane) :
    pt (b 0) (b 1) (b.repr v 0) (b.repr v 1) = v := by
  simpa only [pt,Fin.sum_univ_two] using b.sum_repr v

lemma det_basis (b : Basis) : D (b 0) (b 1) ≠ 0 := by
  have h := det_pt (b 0) (b 1) (b.repr !₂[1,0] 0) (b.repr !₂[1,0] 1)
    (b.repr !₂[0,1] 0) (b.repr !₂[0,1] 1)
  rw [repr,repr] at h
  intro hz
  rw [hz,mul_zero] at h
  norm_num [D] at h

lemma area_basis (b : Basis) : |D (b 0) (b 1)| = covolume b := by
  simp [D,covolume,Matrix.det_fin_two,mul_comm]

lemma span_basis (b : Basis) : span (b 0) (b 1) = lattice b := by
  ext v
  change (∃ z, ip (b 0) (b 1) z = v) ↔ v ∈ Submodule.span ℤ (Set.range b)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨⟨m,n⟩,rfl⟩
    exact ⟨![m,n],by simp [Fin.sum_univ_two,ip,pt,Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(w 0,w 1),by simp [Fin.sum_univ_two,ip,pt,Int.cast_smul_eq_zsmul]⟩

lemma bounded_lattice (b : Basis) (x : Plane) (R : ℝ) :
    (closedBall x R ∩ lattice b).Finite := by
  have hc : IsClosed (lattice b) :=
    AddSubgroup.isClosed_of_discrete (H := (Submodule.span ℤ (Set.range b)).toAddSubgroup)
  have hd : IsDiscrete (lattice b) := isDiscrete_iff_discreteTopology.mpr (by
    unfold lattice
    change DiscreteTopology (Submodule.span ℤ (Set.range b))
    infer_instance)
  exact ((isCompact_closedBall x R).inter_right hc).finite (hd.mono Set.inter_subset_right)

lemma pt_surj (h : D e f ≠ 0) (v : Plane) : ∃ x y : ℝ, pt e f x y = v := by
  refine ⟨D v f / D e f,D e v / D e f,?_⟩
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [pt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp <;> unfold D <;> ring

lemma pt_inj (h : D e f ≠ 0) {x y u v : ℝ} (he : pt e f x y = pt e f u v) :
    x = u ∧ y = v := by
  have a := det_pt e f x y 0 1
  have b := det_pt e f x y 1 0
  rw [he,det_pt] at a b
  constructor
  · have h' := mul_right_cancel₀ h a
    linarith
  · have h' := mul_right_cancel₀ h b
    linarith

lemma ip_inj (h : D e f ≠ 0) : Function.Injective (ip e f) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  obtain ⟨h₁,h₂⟩ := pt_inj h he
  simp only at h₁ h₂
  exact Prod.ext (Int.cast_injective h₁) (Int.cast_injective h₂)

lemma basis_pair (h : D e f ≠ 0) : ∃ b : Basis, b 0 = e ∧ b 1 = f := by
  have hi : LinearIndependent ℝ ![e,f] := by
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    exact pt_inj h (show pt e f x y = pt e f 0 0 by simp [pt,he])
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range ![e,f]) := by
    intro v _
    obtain ⟨x,y,rfl⟩ := pt_surj h v
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
      ⟨![x,y],by simp [Fin.sum_univ_two,pt]⟩
  exact ⟨Module.Basis.mk hi hs, by simp, by simp⟩

lemma mem_span (e f : Plane) : e ∈ span e f ∧ f ∈ span e f :=
  ⟨⟨(1,0),by simp [ip,pt]⟩,⟨(0,1),by simp [ip,pt]⟩⟩

lemma span_swap (e f : Plane) : span f e = span e f := by
  apply Set.ext
  intro v
  constructor <;> rintro ⟨⟨x,y⟩,rfl⟩ <;> exact ⟨(y,x),by simp [ip,pt,add_comm]⟩

lemma span_neg (e f : Plane) : span e (-f) = span e f := by
  apply Set.ext
  intro v
  constructor <;> rintro ⟨⟨x,y⟩,rfl⟩ <;> exact ⟨(x,-y),by simp [ip,pt]⟩

lemma span_sub (e f : Plane) : span e (f-e) = span e f := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(x-y,y),by simp [ip,pt,sub_smul,smul_sub]; abel⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(x+y,y),by simp [ip,pt,add_smul,smul_sub]⟩

structure Frame (b : Basis) (e f : Plane) : Prop where
  lat : span e f = lattice b
  area : |D e f| = covolume b

variable {b : Basis}

lemma Frame.nz (h : Frame b e f) : D e f ≠ 0 := by
  apply abs_pos.mp
  rw [h.area,←area_basis]
  exact abs_pos.mpr (det_basis b)

lemma Frame.swap (h : Frame b e f) : Frame b f e := by
  refine ⟨(span_swap _ _).trans h.lat,?_⟩
  rw [show D f e = - D e f by unfold D;ring,abs_neg,h.area]

lemma Frame.neg (h : Frame b e f) : Frame b e (-f) := by
  refine ⟨(span_neg _ _).trans h.lat,?_⟩
  rw [show D e (-f) = - D e f by simp [D];ring,abs_neg,h.area]

lemma Frame.sub (h : Frame b e f) : Frame b e (f-e) := by
  refine ⟨(span_sub _ _).trans h.lat,?_⟩
  rw [show D e (f-e) = D e f by simp [D];ring,h.area]

/-- Gauss reduction by minimizing the sum of the two lengths. -/
lemma minimize (b : Basis) :
    ∃ e f, Frame b e f ∧ ∀ u v, Frame b u v → ‖e‖ + ‖f‖ ≤ ‖u‖ + ‖v‖ := by
  let R := ‖b 0‖ + ‖b 1‖
  let C := {z : Plane × Plane | Frame b z.1 z.2 ∧ ‖z.1‖ + ‖z.2‖ ≤ R}
  have hC : C.Finite := by
    refine ((bounded_lattice b 0 R).prod (bounded_lattice b 0 R)).subset ?_
    rintro ⟨u,v⟩ ⟨h,h'⟩
    change Frame b u v at h
    change ‖u‖ + ‖v‖ ≤ R at h'
    have hm := mem_span u v
    rw [h.lat] at hm
    refine ⟨⟨?_,hm.1⟩,⟨?_,hm.2⟩⟩ <;> rw [mem_closedBall,dist_zero_right]
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans h'
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h'
  have hn : hC.toFinset.Nonempty :=
    ⟨(b 0,b 1), hC.mem_toFinset.mpr ⟨⟨span_basis b,area_basis b⟩,le_rfl⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image hC.toFinset (fun z => ‖z.1‖ + ‖z.2‖) hn
  have hz' := hC.mem_toFinset.mp hz
  refine ⟨z.1,z.2,hz'.1,?_⟩
  intro u v h
  rcases le_total (‖u‖ + ‖v‖) R with hu|hu
  · exact hmin (u,v) (hC.mem_toFinset.mpr ⟨h,hu⟩)
  · exact hz'.2.trans hu

lemma minimize_order (b : Basis) :
    ∃ e f, Frame b e f ∧ ‖e‖ ≤ ‖f‖ ∧
      ∀ u v, Frame b u v → ‖e‖ + ‖f‖ ≤ ‖u‖ + ‖v‖ := by
  obtain ⟨e,f,h,hmin⟩ := minimize b
  rcases le_total ‖e‖ ‖f‖ with he|he
  · exact ⟨e,f,h,he,hmin⟩
  · exact ⟨f,e,h.swap,he,fun u v hu => (add_comm _ _).le.trans (hmin u v hu)⟩

lemma reduced (b : Basis) :
    ∃ e f, Frame b e f ∧ ‖e‖ ≤ ‖f‖ ∧ 0 ≤ B e f ∧ 2*B e f ≤ ‖e‖^2 := by
  obtain ⟨e,f,h,ho,hmin⟩ := minimize_order b
  have hstep (g : Plane) (hg : Frame b e g) (he : ‖g‖ = ‖f‖) (hn : 0 ≤ B e g) :
      Frame b e g ∧ ‖e‖ ≤ ‖g‖ ∧ 0 ≤ B e g ∧ 2*B e g ≤ ‖e‖^2 := by
    refine ⟨hg,ho.trans he.ge,hn,?_⟩
    have hl : ‖g‖ ≤ ‖g-e‖ := by linarith only [hmin e (g-e) hg.sub,he]
    have hl' := pow_le_pow_left₀ (norm_nonneg g) hl 2
    have hid : ‖g-e‖^2 = ‖g‖^2 + ‖e‖^2 - 2*B e g := by
      rw [norm_sq,norm_sq,norm_sq]
      simp [B];ring
    linarith only [hl',hid]
  rcases le_total 0 (B e f) with hpos|hneg
  · exact ⟨e,f,hstep f h rfl hpos⟩
  · refine ⟨e,-f,hstep (-f) h.neg (norm_neg _) ?_⟩
    rw [show B e (-f) = -B e f by simp [B]; ring]
    exact neg_nonneg.mpr hneg

end Geo

structure Rep (b : Module.Basis (Fin 2) ℝ Plane) (t : Plane) (c : Cell) : Prop where
  area : covolume b = c.A
  cnt : ∀ d, c.P d = if 0 ≤ d then (multiplicity b t (Real.sqrt d) : ℝ) else 0
  iso : ∃ f : Plane ≃ᵢ Plane, f '' crystal b t = c.pattern
  nontriv : ¬ ((∃ m : ℤ, c.u = m) ∧ (∃ n : ℤ, c.v = n))
  coords : ∃ e f, Geo.Frame b e f ∧ t = Geo.pt e f (-c.u) c.v

namespace Geo

end Geo
end Two
end
end

/-! ## GeoChart -/

section
noncomputable section
namespace Two
open OMA.S_isospectral_two_point_planar_crystals_are_congruent
namespace Geo
variable {e f u v : Plane} {b : Basis}

lemma sq_pt (e f : Plane) (x y : ℝ) :
    ‖pt e f x y‖^2 = x^2*‖e‖^2 + 2*x*y*B e f + y^2*‖f‖^2 := by
  simp only [norm_sq,pt,B,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma gram (hef : D e f ≠ 0) (huv : D u v ≠ 0) (he : ‖e‖^2 = ‖u‖^2)
    (hf : ‖f‖^2 = ‖v‖^2) (hb : B e f = B u v) :
    ∃ g : Plane ≃ₗᵢ[ℝ] Plane, g e = u ∧ g f = v := by
  obtain ⟨l,hl₀,hl₁⟩ := basis_pair hef
  obtain ⟨r,hr₀,hr₁⟩ := basis_pair huv
  let g := l.equiv r (Equiv.refl _)
  have h₀ : g e = u := by rw [← hl₀]; simp [g,hr₀]
  have h₁ : g f = v := by rw [← hl₁]; simp [g,hr₁]
  have hg (z : Plane) : ‖g z‖ = ‖z‖ := by
    obtain ⟨x,y,rfl⟩ := pt_surj hef z
    have hpt : g (pt e f x y) = pt u v x y := by simp [pt,h₀,h₁]
    rw [hpt,←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq_pt,sq_pt,he,hf,hb]
  exact ⟨⟨g,hg⟩,h₀,h₁⟩

lemma map_pt (g : Plane ≃ₗᵢ[ℝ] Plane) (he : g e = u) (hf : g f = v) (x y : ℝ) :
    g (pt e f x y) = pt u v x y := by simp [pt,he,hf]

lemma map_span (g : Plane ≃ₗᵢ[ℝ] Plane) (he : g e = u) (hf : g f = v) :
    g '' span e f = span u v := by
  ext z
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(map_pt g he hf _ _).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,map_pt g he hf _ _⟩

def both (S : Set Plane) (t : Plane) := S ∪ (fun v => v + t) '' S

lemma map_both (g : Plane ≃ₗᵢ[ℝ] Plane) {S S' : Set Plane} (hS : g '' S = S')
    {t t' : Plane} (ht : g t = t') :
    g '' both S t = both S' t' := by
  rw [both,both,Set.image_union,hS,Set.image_image]
  simp only [map_add,ht]
  rw [← Set.image_image (fun v => v + t') g S,hS]

def E (c : Cell) : Plane := !₂[c.a,0]
def F (c : Cell) : Plane := !₂[c.s,c.h]

lemma canon (c : Cell) (x y : ℝ) : pt (E c) (F c) x y = c.pt x y := by
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [pt,E,F,Cell.pt,mul_comm]

lemma canon_span (c : Cell) : span (E c) (F c) = c.base := by
  exact congrArg Set.range (funext fun z => canon c z.1 z.2 :
    ip (E c) (F c) = fun z => c.pt z.1 z.2)

lemma canon_D (c : Cell) : D (E c) (F c) ≠ 0 := by
  simpa [E,F,D] using mul_ne_zero c.ha.ne' c.hh.ne'

lemma canon_sqE (c : Cell) : ‖E c‖^2 = c.a^2 := by
  simp [E,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

lemma canon_sqF (c : Cell) : ‖F c‖^2 = c.s^2 + c.h^2 := by
  simp [F,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

lemma canon_B (c : Cell) : B (E c) (F c) = c.a*c.s := by simp [B,E,F]

lemma norm_form (e f : Plane) {c : Cell}
    (he : ‖e‖^2 = c.a^2) (hf : ‖f‖^2 = c.s^2+c.h^2) (hb : B e f = c.a*c.s)
    (u v : ℝ) (z : ℤ × ℤ) :
    ‖ip e f z + pt e f (-u) v‖^2 = Q c.a c.s c.h u v z := by
  have heq : ip e f z + pt e f (-u) v = pt e f (z.1-u) (z.2+v) := by
    simp only [ip,pt,sub_eq_add_neg,add_smul]
    abel
  rw [heq,sq_pt,he,hf,hb,Q]
  ring

lemma shell_eq (h : Frame b e f) (t : Plane) (g : ℤ × ℤ → ℝ)
    (hg : ∀ z, ‖ip e f z + t‖^2 = g z) (d : ℝ) :
    (∑' z : ℤ × ℤ, if g z = d then (1:ℝ) else 0) =
      if 0 ≤ d then ({v ∈ lattice b | ‖v+t‖ = Real.sqrt d}.ncard : ℝ) else 0 := by
  by_cases hd : 0 ≤ d
  · rw [if_pos hd]
    let S := {z | g z = d}
    let T := {v ∈ lattice b | ‖v+t‖ = Real.sqrt d}
    have iffS (z) : z ∈ S ↔ ‖ip e f z + t‖ = Real.sqrt d := by
      change g z = d ↔ _
      rw [← hg,← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg d),Real.sq_sqrt hd]
    have him : ip e f '' S = T := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨?_,(iffS z).mp hz⟩
        rw [←h.lat]
        exact ⟨z,rfl⟩
      · rintro ⟨hy,he⟩
        rw [←h.lat] at hy
        obtain ⟨z,rfl⟩ := hy
        exact ⟨z,(iffS z).mpr he,rfl⟩
    have hT : T.Finite := by
      apply (bounded_lattice b (-t) (Real.sqrt d)).subset
      rintro y ⟨hy,he⟩
      exact ⟨by rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add,he],hy⟩
    have hS : S.Finite := by
      rw [←him] at hT
      exact hT.of_finite_image (ip_inj h.nz).injOn
    change _ = (T.ncard : ℝ)
    rw [←him,Set.ncard_image_of_injective _ (ip_inj h.nz),Set.ncard_eq_toFinset_card _ hS]
    rw [tsum_eq_sum (s := hS.toFinset) (by
      intro z hz
      exact if_neg (fun he => hz (hS.mem_toFinset.mpr he)))]
    rw [Finset.sum_congr rfl (fun z hz => if_pos
      (show g z = d from hS.mem_toFinset.mp hz))]
    simp
  · rw [if_neg hd]
    have hne (z) : g z ≠ d := by
      rw [←hg]
      exact ne_of_gt (lt_of_lt_of_le (not_le.mp hd) (sq_nonneg _))
    simp [hne]

lemma reduced_rep (t : Plane) (h : Frame b e f) (ho : ‖e‖ ≤ ‖f‖)
    (hn : 0 ≤ B e f) (he : 2*B e f ≤ ‖e‖^2) :
    ∃ c, (t ∉ lattice b → Rep b t c) ∧ covolume b = c.A ∧
      (∀ d, c.L d = if 0 ≤ d then ({v ∈ lattice b | ‖v‖ = Real.sqrt d}.ncard : ℝ) else 0) ∧
      ∃ g : Plane ≃ᵢ Plane, g '' lattice b = c.base := by
  have ha : 0 < ‖e‖ := norm_pos_iff.mpr (by
    intro h0
    exact h.nz (by simp [D,h0]))
  let s := B e f / ‖e‖
  let r := |D e f| / ‖e‖
  have hs : 0 ≤ s := div_nonneg hn ha.le
  have hs' : 2*s ≤ ‖e‖ := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ ha, ← sq]
    exact he
  have hr : 0 < r := div_pos (abs_pos.mpr h.nz) ha
  have hf : ‖f‖^2 = s^2 + r^2 := by
    unfold s r
    rw [div_pow,div_pow,sq_abs,← add_div,lagrange]
    field_simp
  obtain ⟨x,y,hxy⟩ := pt_surj h.nz t
  let c : Cell := ⟨‖e‖,s,r,-x,y,ha,hs,hs',hr,
    (pow_le_pow_left₀ (norm_nonneg _) ho 2).trans hf.le⟩
  have hb : B e f = c.a*c.s := (mul_div_cancel₀ _ ha.ne').symm
  have ht' : t = pt e f (-c.u) c.v := by
    change t = pt e f (- - x) y
    rw [neg_neg,hxy]
  have hA : covolume b = c.A := h.area.symm.trans (mul_div_cancel₀ _ ha.ne').symm
  have hL (d : ℝ) := shell_eq h 0 _ (fun z => (show ‖ip e f z + 0‖^2 = Q c.a c.s c.h 0 0 z by
    simpa only [pt, neg_zero, zero_smul, add_zero] using
      norm_form e f (c := c) rfl hf hb 0 0 z)) d
  obtain ⟨g,ge,gf⟩ := gram h.nz (canon_D c) (canon_sqE c).symm
    (hf.trans (canon_sqF c).symm) (hb.trans (canon_B c).symm)
  have hlat : g '' lattice b = c.base := by rw [←h.lat,map_span g ge gf,canon_span]
  refine ⟨c,?_,hA,(fun d => by simpa only [Cell.L,cnt,add_zero] using hL d),g.toIsometryEquiv,hlat⟩
  intro ht
  refine ⟨hA,?_,?_,?_,⟨e,f,h,ht'⟩⟩
  · intro d
    have hT := shell_eq h t (Q c.a c.s c.h c.u c.v) (fun z => by
      rw [ht']
      exact norm_form e f (c := c) rfl hf hb c.u c.v z) d
    simp only [Cell.P,Cell.L,Cell.T,cnt,hL,hT,OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity,add_zero,Nat.cast_add]
    split <;> simp
  · have htr : g t = c.pt (-c.u) c.v := by rw [ht',map_pt g ge gf,canon]
    exact ⟨g.toIsometryEquiv,map_both g hlat htr⟩
  · rintro ⟨⟨m,hm⟩,⟨n,hn'⟩⟩
    apply ht
    rw [←h.lat,ht',hm,hn']
    exact ⟨(-m,n),by simp [ip]⟩

end Geo

theorem reduce (b : Module.Basis (Fin 2) ℝ Plane) (t : Plane) (ht : t ∉ lattice b) :
    ∃ c, Rep b t c := by
  obtain ⟨_,_,h,ho,hn,he⟩ := Geo.reduced b
  obtain ⟨c,hc,_⟩ := Geo.reduced_rep t h ho hn he
  exact ⟨c,hc ht⟩

theorem lattice_reduce (b : Module.Basis (Fin 2) ℝ Plane) :
    ∃ c : Cell, covolume b = c.A ∧
      (∀ d, c.L d = if 0 ≤ d then ({v ∈ lattice b | ‖v‖ = Real.sqrt d}.ncard : ℝ) else 0) ∧
      ∃ g : Plane ≃ᵢ Plane, g '' lattice b = c.base := by
  obtain ⟨_,_,h,ho,hn,he⟩ := Geo.reduced b
  obtain ⟨c,_,hc⟩ := Geo.reduced_rep 0 h ho hn he
  exact ⟨c,hc⟩

namespace Geo

end Geo
end Two
end
end

/-! ## GeoOrbit -/

section
noncomputable section
namespace Two
open OMA.S_isospectral_two_point_planar_crystals_are_congruent
namespace Geo

def congruent (S T : Set Plane) := ∃ g : Plane ≃ᵢ Plane, g '' S = T

lemma congruent.trans {S T U : Set Plane} (hs : congruent S T) (ht : congruent T U) :
    congruent S U := by
  obtain ⟨f,rfl⟩ := hs
  obtain ⟨g,rfl⟩ := ht
  exact ⟨f.trans g,(Set.image_image g f S).symm⟩

def sites (e f : Plane) (u v : ℝ) := both (span e f) (pt e f (-u) v)

variable {e f e' f' : Plane} {u v x y : ℝ}

lemma sites_mod (hu : Mod1 u x) (hv : Mod1 v y) :
    congruent (sites e f u v) (sites e f x y) := by
  obtain ⟨m,rfl⟩ := hu
  obtain ⟨n,rfl⟩ := hv
  refine ⟨IsometryEquiv.refl _,?_⟩
  change id '' _ = _
  rw [Set.image_id,sites,sites,both,both]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨(i-m,j+n),rfl⟩,by
      simp only [ip,pt,Int.cast_sub,Int.cast_add,neg_add,neg_smul,add_smul,sub_smul]
      abel⟩
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨(i+m,j-n),rfl⟩,by
      simp only [ip,pt,Int.cast_sub,Int.cast_add,neg_add,neg_smul,add_smul,sub_smul]
      abel⟩

lemma sites_map (hd : D e f ≠ 0) (hd' : D e' f' ≠ 0)
    (he : ‖e‖^2 = ‖e'‖^2) (hf : ‖f‖^2 = ‖f'‖^2) (hb : B e f = B e' f')
    (hl : span e' f' = span e f) (hp : pt e' f' (-u) v = pt e f (-x) y) :
    congruent (sites e f u v) (sites e f x y) := by
  obtain ⟨g,ge,gf⟩ := gram hd hd' he hf hb
  exact ⟨g.toIsometryEquiv,map_both g ((map_span g ge gf).trans hl) ((map_pt g ge gf _ _).trans hp)⟩

lemma span_first (e f : Plane) : span (-e) f = span e f :=
  (span_swap _ _).trans ((span_neg _ _).trans (span_swap _ _))

lemma sites_neg (hd : D e f ≠ 0) (u v : ℝ) :
    congruent (sites e f u v) (sites e f (-u) (-v)) := by
  have h : D (-e) (-f) ≠ 0 := by simpa [D] using hd
  refine sites_map hd h (by simp) (by simp) (by simp [B]) ?_ ?_
  · rw [span_neg,span_first]
  · simp [pt]

lemma sites_rect (hd : D e f ≠ 0) (hb : B e f = 0) (u v : ℝ) :
    congruent (sites e f u v) (sites e f (-u) v) := by
  have h : D (-e) f ≠ 0 := by
    rw [show D (-e) f = -D e f by simp [D]; ring]
    exact neg_ne_zero.mpr hd
  refine sites_map hd h (by simp) rfl ?_ (span_first _ _) ?_
  · rw [show B (-e) f = -B e f by simp [B]; ring,hb,neg_zero]
  · simp [pt]

lemma sites_shear (hd : D e f ≠ 0) (hb : 2*B e f = ‖e‖^2) (u v : ℝ) :
    congruent (sites e f u v) (sites e f (v-u) v) := by
  have h : D (-e) (f-e) ≠ 0 := by
    rw [show D (-e) (f-e) = -D e f by simp [D]; ring]
    exact neg_ne_zero.mpr hd
  refine sites_map hd h (by simp) ?_ ?_ ?_ ?_
  · rw [show ‖f-e‖^2 = ‖f‖^2 + ‖e‖^2 - 2*B e f by
      rw [norm_sq,norm_sq,norm_sq]; simp [B]; ring]
    linarith
  · rw [show B (-e) (f-e) = ‖e‖^2 - B e f by rw [norm_sq]; simp [B]; ring]
    linarith
  · rw [span_first,span_sub]
  · simp only [pt,neg_sub,sub_smul,neg_smul,smul_neg,smul_sub]
    abel

lemma sites_swap (hd : D e f ≠ 0) (hb : ‖f‖^2 = ‖e‖^2) (u v : ℝ) :
    congruent (sites e f u v) (sites e f v u) := by
  have h : D (-f) (-e) ≠ 0 := by
    rw [show D (-f) (-e) = -D e f by simp [D]; ring]
    exact neg_ne_zero.mpr hd
  refine sites_map hd h (by simpa using hb.symm) (by simpa using hb) ?_ ?_ ?_
  · simp [B,mul_comm]
  · rw [span_neg,span_first,span_swap]
  · simp [pt,add_comm]

lemma sites_orbit (c : Cell) (o : Orbit c.a c.s c.h u v x y) :
    congruent (sites (E c) (F c) u v) (sites (E c) (F c) x y) := by
  induction o with
  | mod hu hv => exact sites_mod hu hv
  | neg u v => exact sites_neg (canon_D c) u v
  | rect hs u v =>
    exact sites_rect (canon_D c) (by rw [canon_B,hs,mul_zero]) u v
  | shear hs u v =>
    exact sites_shear (canon_D c) (by rw [canon_B,canon_sqE,←hs];ring) u v
  | swap hp u v =>
    exact sites_swap (canon_D c) (by rw [canon_sqF,canon_sqE,hp]) u v
  | trans _ _ ih jh => exact ih.trans jh

lemma canon_sites (c : Cell) : sites (E c) (F c) c.u c.v = c.pattern := by
  rw [sites,canon_span,canon]
  rfl

end Geo

open Geo in
theorem Cell.matching {c d : Cell} (ha : c.a = d.a) (hs : c.s = d.s) (hh : c.h = d.h)
    (o : Orbit c.a c.s c.h c.u c.v d.u d.v) :
    ∃ f : Plane ≃ᵢ Plane, f '' c.pattern = d.pattern := by
  have hE : E d = E c := by simp [E,ha]
  have hF : F d = F c := by simp [F,hs,hh]
  rw [←canon_sites,←canon_sites d,hE,hF]
  exact sites_orbit c o

end Two
end
end

/-! ## GeoHalf -/

section
noncomputable section
namespace Two
open OMA.S_isospectral_two_point_planar_crystals_are_congruent
namespace Geo
variable {e f u v : Plane} {b : Basis}

lemma half_span (e f : Plane) (m n : ℤ) :
    both (span e f) (pt e f ((2*(m:ℝ)+1)/2) ((n:ℝ)/2)) =
      span (pt e f (1/2) ((n:ℝ)/2)) f := by
  ext z
  constructor
  · rintro (⟨⟨i,j⟩,rfl⟩ | ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩)
    · refine ⟨(2*i,j-i*n),?_⟩
      apply PiLp.ext; intro a; simp [ip,pt];ring
    · refine ⟨(2*(i+m)+1,j-(i+m)*n),?_⟩
      apply PiLp.ext; intro a; simp [ip,pt];ring
  · rintro ⟨⟨i,j⟩,rfl⟩
    obtain ⟨k,hk⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
    rcases hk with rfl|rfl
    · left
      refine ⟨(k,j+k*n),?_⟩
      apply PiLp.ext; intro a; simp [ip,pt];ring
    · right
      refine ⟨_,⟨(k-m,j+k*n),rfl⟩,?_⟩
      apply PiLp.ext; intro a; simp [ip,pt];ring

lemma Frame.odd (h : Frame b e f) (m n : ℤ) :
    ∃ b' : Basis, crystal b (pt e f ((2*(m:ℝ)+1)/2) ((n:ℝ)/2)) = lattice b' ∧
      covolume b' = covolume b / 2 := by
  let g := pt e f (1/2) ((n:ℝ)/2)
  have hd : D g f = D e f / 2 := by simp [g,pt,D];ring
  have hn : D g f ≠ 0 := by rw [hd]; exact div_ne_zero h.nz (by norm_num)
  obtain ⟨b',he,hf⟩ := basis_pair hn
  refine ⟨b',?_,?_⟩
  · change both (lattice b) _ = _
    rw [← h.lat,half_span,← span_basis b',he,hf]
  · rw [← area_basis,he,hf,hd,abs_div,h.area]
    norm_num

lemma Frame.half (h : Frame b e f) {t : Plane} (ht : t ∉ lattice b)
    (m n : ℤ) (hs : t = pt e f ((m:ℝ)/2) ((n:ℝ)/2)) :
    ∃ b' : Basis, crystal b t = lattice b' ∧ covolume b' = covolume b / 2 := by
  obtain ⟨i,hi⟩ : ∃ i, m = 2*i ∨ m = 2*i+1 := ⟨m/2, by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, n = 2*j ∨ n = 2*j+1 := ⟨n/2, by omega⟩
  rcases hi with h₀|h₁
  · rcases hj with k₀|k₁
    · exfalso
      apply ht
      rw [← h.lat,hs,h₀,k₀]
      refine ⟨(i,j),?_⟩
      apply PiLp.ext; intro a; simp [ip,pt]
    · rw [hs, k₁]
      have he : pt e f ((m:ℝ)/2) (((2*j+1:ℤ):ℝ)/2) = pt f e ((2*(j:ℝ)+1)/2) ((m:ℝ)/2) := by
        simp [pt,add_comm]
      rw [he]
      exact h.swap.odd j m
  · rw [hs,h₁]
    push_cast
    exact h.odd i n

end Geo

theorem Rep.half_lattice {b : Module.Basis (Fin 2) ℝ Plane} {t : Plane} {c : Cell}
    (h : Rep b t c) (hh : c.Half) :
    ∃ b' : Module.Basis (Fin 2) ℝ Plane, crystal b t = lattice b' ∧
      covolume b' = covolume b / 2 := by
  obtain ⟨e,f,hef,het⟩ := h.coords
  have ht : t ∉ lattice b := by
    rw [←hef.lat,het]
    rintro ⟨⟨i,j⟩,hb⟩
    obtain ⟨hi,hj⟩ := Geo.pt_inj hef.nz hb
    refine h.nontriv ⟨⟨-i,?_⟩,⟨j,hj.symm⟩⟩
    simp only at hi
    rw [Int.cast_neg,hi,neg_neg]
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hh
  exact hef.half ht (-m) n (by rw [het,Int.cast_neg,←hm,←hn]; congr 1 <;> ring)

end Two
end
end

/-! ## GeoFinish -/

section
noncomputable section
namespace Two
open OMA.S_isospectral_two_point_planar_crystals_are_congruent
namespace Geo
variable {b : Basis} {t : Plane} {c d : Cell}

lemma congruent.symm {S T : Set Plane} (hs : congruent S T) : congruent T S := by
  obtain ⟨f,rfl⟩ := hs
  exact ⟨f.symm, by rw [f.image_symm, Set.preimage_image_eq _ f.injective]⟩

lemma p_to_b (c : Cell) : c.p ≤ c.b := by
  unfold Cell.p Cell.b
  nlinarith [c.hs',c.ha]

lemma min_eq (hL : ∀ r, c.L r = d.L r) : c.a = d.a := by
  have h {a b : Cell} (l : ∀ r, a.L r = b.L r) (e : a.a < b.a) : False := by
    have h₁ := a.L_a
    have h₂ : a.a^2 < b.a^2 := by nlinarith [a.ha]
    rw [l,b.L_lt (sq_pos_of_pos a.ha) h₂] at h₁
    norm_num at h₁
  exact le_antisymm (not_lt.mp (h (fun r => (hL r).symm))) (not_lt.mp (h hL))

lemma offaxis_eq (hL : ∀ r, c.L r = d.L r) (ha : c.a = d.a) : c.p = d.p := by
  have h {a b : Cell} (l : ∀ r, a.L r = b.L r) (eq : a.a = b.a) (e : a.p < b.p) :
      False := by
    have hb := e.trans_le (p_to_b b)
    have hl := l a.p
    unfold Cell.L cnt at hl
    rw [a.shell_b_core (fun _ => 1) (fun _ => rfl) (p_to_b a),
        b.shell_b_core (fun _ => 1) (fun _ => rfl) hb.le, if_pos rfl,eq,if_neg e.ne,
        if_neg hb.ne, if_neg (show ¬(b.s = 0 ∧ a.p = b.b) from fun he => hb.ne he.2)] at hl
    split_ifs at hl <;> linarith
  exact le_antisymm (not_lt.mp (h (fun r => (hL r).symm) ha.symm))
    (not_lt.mp (h hL ha))

lemma rigid {b₁ b₂ : Basis} (hA : covolume b₁ = covolume b₂)
    (hs : ∀ r, {v ∈ lattice b₁ | ‖v‖ = r}.ncard = {v ∈ lattice b₂ | ‖v‖ = r}.ncard) :
    congruent (lattice b₁) (lattice b₂) := by
  obtain ⟨x,hx,hL,hg⟩ := lattice_reduce b₁
  obtain ⟨y,hy,hM,hf⟩ := lattice_reduce b₂
  have h : ∀ r, x.L r = y.L r := by intro r; rw [hL,hM,hs]
  have ha := min_eq h
  have hp := offaxis_eq h ha
  have he : x.h = y.h := by
    rw [hx,hy,Cell.A,Cell.A,ha] at hA
    exact mul_left_cancel₀ y.ha.ne' hA
  have hs : x.s = y.s := by
    rw [Cell.p,Cell.p,he] at hp
    exact (sq_eq_sq₀ x.hs y.hs).mp (add_right_cancel hp)
  have hb : x.base = y.base := by simp [Cell.base,Cell.pt,ha,he,hs]
  rw [hb] at hg
  exact congruent.trans hg (congruent.symm hf)

/-- The two cosets are disjoint, so their separate counts give the whole shell. -/
lemma shell_crystal (ht : t ∉ lattice b) (r : ℝ) :
    {v ∈ crystal b t | ‖v‖ = r}.ncard =
      OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity b t r := by
  let A := {v ∈ lattice b | ‖v‖ = r}
  let B := {v ∈ lattice b | ‖v+t‖ = r}
  let F := fun v : Plane => v+t
  have hA : A.Finite := by
    refine (bounded_lattice b 0 r).subset ?_
    rintro v ⟨hv,he⟩
    exact ⟨by rw [Metric.mem_closedBall,dist_zero_right,he],hv⟩
  have hB : B.Finite := by
    refine (bounded_lattice b (-t) r).subset ?_
    rintro v ⟨hv,he⟩
    exact ⟨by rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add,he],hv⟩
  have hdis : Disjoint A (F '' B) := by
    apply Set.disjoint_left.mpr
    rintro v ⟨hv,_⟩ ⟨w,⟨hw,_⟩,rfl⟩
    have h := (Submodule.span ℤ (Set.range b)).sub_mem hv hw
    change w+t-w ∈ Submodule.span ℤ (Set.range b) at h
    rw [add_sub_cancel_left] at h
    exact ht h
  have hset : {v ∈ crystal b t | ‖v‖ = r} = A ∪ F '' B := by
    ext v
    constructor
    · rintro ⟨(hv|⟨w,hw,rfl⟩),he⟩
      · exact Or.inl ⟨hv,he⟩
      · exact Or.inr ⟨w,⟨hw,he⟩,rfl⟩
    · rintro (⟨hv,he⟩|⟨w,⟨hw,he⟩,rfl⟩)
      · exact ⟨Or.inl hv,he⟩
      · exact ⟨Or.inr ⟨w,hw,rfl⟩,he⟩
  rw [hset,Set.ncard_union_eq hdis hA (hB.image _),
    Set.ncard_image_of_injective _ (add_left_injective t)]
  rfl

end Geo

open Geo in
theorem finish
    (mainmath : ∀ c d : Cell, ¬ c.Half → ¬ d.Half → c.A = d.A →
      (∀ r, c.P r = d.P r) → (∀ r, c.W r = d.W r) →
      c.a = d.a ∧ c.s = d.s ∧ c.h = d.h ∧ Orbit c.a c.s c.h c.u c.v d.u d.v)
    (mix : ∀ c d : Cell, d.Half → ¬ ((∃ m : ℤ, d.u = m) ∧ (∃ n : ℤ, d.v = n)) →
      (∀ r, c.W r = d.W r) → (∀ r, c.P r = d.P r) → c.Half) :
    ∀ (b₁ b₂ : Module.Basis (Fin 2) ℝ Plane) (t₁ t₂ : Plane),
      t₁ ∉ lattice b₁ → t₂ ∉ lattice b₂ → covolume b₁ = covolume b₂ →
      (∀ r : ℝ, OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity b₁ t₁ r =
        OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity b₂ t₂ r) →
      ∃ f : Plane ≃ᵢ Plane, f '' crystal b₁ t₁ = crystal b₂ t₂ := by
  intro b₁ b₂ t₁ t₂ h₁ h₂ hA hM
  obtain ⟨c,hc⟩ := Two.reduce b₁ t₁ h₁
  obtain ⟨d,hd⟩ := Two.reduce b₂ t₂ h₂
  have hArea := hc.area.symm.trans (hA.trans hd.area)
  have hP : ∀ r, c.P r = d.P r := by
    intro r
    rw [hc.cnt,hd.cnt,hM]
  have hW := poisson c d hArea hP
  by_cases h : c.Half
  · have hh := mix d c h hc.nontriv (fun r => (hW r).symm) (fun r => (hP r).symm)
    obtain ⟨f,hf,ha⟩ := hc.half_lattice h
    obtain ⟨g,hg,hb⟩ := hd.half_lattice hh
    rw [hf,hg]
    apply rigid (by rw [ha,hb,hA])
    intro r
    rw [← hf,← hg,shell_crystal h₁,shell_crystal h₂,hM]
  · have hh : ¬ d.Half := fun h' => h (mix c d h' hd.nontriv hW hP)
    obtain ⟨ha,hs,he,ho⟩ := mainmath c d h hh hArea hP hW
    exact congruent.trans hc.iso (congruent.trans (Cell.matching ha hs he ho)
      (congruent.symm hd.iso))

end Two
end
end

theorem OMA.solution : type_of% @OMA.S_isospectral_two_point_planar_crystals_are_congruent.main :=
  Two.finish Two.Cell.proper Two.Cell.transfer
