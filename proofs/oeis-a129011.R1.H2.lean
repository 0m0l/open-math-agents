import OMAReductions.R_oeis_a129011_R1

/-!
# Churchhouse's conjecture on OEIS A129011: the middle interval
Source: https://oeis.org/A129011
Credit: @damred.

This proof builds on the merged reduction by @masmt555. The general
rational tilt, rounding and quadratic remainder approach was proposed
by @loisperrigon on the Left to Solve desk for this step, note 1035728.
The two orientations, quantitative tests and certificates here give
a direct proof of the whole interval, without the strip restrictions.

Write T = (4/3) N^(1/4). For a move (+u,-v), choose the point on the
level curve whose two scaled derivatives agree, with common value l.
Round to lattice points just below the tangent line, then move far
enough to overcome the rounding loss. Explicit secant bounds ensure
the two scaled derivatives stay on the right sides of an integer cell:
the sum of floors cannot increase by more than one at a step.

For T up to 2000 we use a chain of overlapping intervals. For larger T
we use six pairs of tilts. In each pair the difference of the common
derivatives stays away from integers; one of the two lines, in one of
its two orientations, therefore gives a crossing.
-/


noncomputable section
namespace Tilt
open OMA.S_oeis_a129011 Churchhouse

def rad (l d : ℝ) : ℝ := 3*l/(4*d)

theorem rad_pos {l d : ℝ} (hl : 0 < l) (hd : 0 < d) : 0 < rad l d := by
  unfold rad; positivity

theorem rad_eq {l d : ℝ} (hd : 0 < d) : 4*d*rad l d = 3*l := by
  unfold rad; field_simp

/-- The scaled derivative can move by at most this amount in one direction. -/
def err (l b d : ℝ) : ℝ := 21*d^4*b / (25*l^2)

theorem err_nonneg {l b d : ℝ} (hb : 0 < b) : 0 ≤ err l b d := by
  unfold err; positivity

set_option maxHeartbeats 0 in
theorem radius_bound {l b d e : ℝ} (hl : 140 ≤ l) (hd : 0 < d)
    (_hb : 0 < b) (he : |e| ≤ 21*b/20) (hm : err l b d ≤ 1) :
    (99/100*rad l d)^3 ≤ (rad l d)^3 + d*e ∧
    (rad l d)^3 + d*e ≤ (101/100*rad l d)^3 := by
  have lp : 0 < l := by linarith
  have eq := congrArg (fun x : ℝ => x^3) (rad_eq (l:=l) hd)
  have am := (div_le_iff₀ (by positivity : 0 < 25*l^2)).mp hm
  have h3 := mul_le_mul_of_nonneg_right hl (sq_nonneg l)
  constructor
  · apply le_of_mul_le_mul_left (a:=d^3) _ (by positivity)
    linarith only [am,eq,h3,sq_nonneg l,
      mul_le_mul_of_nonneg_left (abs_le.mp he).1 (show 0 ≤ d^4 by positivity)]
  · apply le_of_mul_le_mul_left (a:=d^3) _ (by positivity)
    linarith only [am,eq,h3,sq_nonneg l,
      mul_le_mul_of_nonneg_left (abs_le.mp he).2 (show 0 ≤ d^4 by positivity)]

set_option maxHeartbeats 0 in
theorem ratios {r w : ℝ} (hr : 0 < r) (hl : 99/100*r ≤ w) (hu : w ≤ 101/100*r) :
    let p := 3*w^2+2*w*r+r^2
    let q := w^2+w*r+r^2
    297*r^2 ≤ 100*q ∧ 81*q^2 ≤ 128*r^2*p ∧ 32*r^2*p ≤ 27*q^2 := by
  intro p q
  have pw := (show 0 ≤ 99/100*r by positivity).trans hl
  have w1 := pow_le_pow_left₀ (by positivity) hl 2
  have w2 := pow_le_pow_left₀ pw hu 2
  have r1 := mul_le_mul_of_nonneg_right hl hr.le
  have r2 := mul_le_mul_of_nonneg_right hu hr.le
  have a : 297*r^2 ≤ 100*q := by unfold q; linarith only [r1,w1,sq_nonneg r]
  have b : 100*q ≤ 304*r^2 := by unfold q; linarith only [r2,w2,sq_nonneg r]
  have c : 59*r^2 ≤ 10*p := by unfold p; linarith only [r1,w1,sq_nonneg r]
  have d : 10*p ≤ 61*r^2 := by unfold p; linarith only [r2,w2,sq_nonneg r]
  have aq : 0 ≤ 297*r^2 := by positivity
  refine ⟨a,?_,?_⟩
  · linarith only [sq_nonneg (r^2),pow_le_pow_left₀ (aq.trans a) b 2, mul_le_mul_of_nonneg_right c (sq_nonneg r)]
  · linarith only [sq_nonneg (r^2),pow_le_pow_left₀ aq a 2, mul_le_mul_of_nonneg_right d (sq_nonneg r)]

set_option maxHeartbeats 0 in
theorem secant {l b d e w : ℝ} (hl : 140 ≤ l) (hd : 0 < d)
    (hb : 0 < b) (he : |e| ≤ 21*b/20) (hm : err l b d ≤ 1)
    (hw : 0 ≤ w) (hw3 : w^3 = (rad l d)^3+d*e) :
    let R := w^4 - (rad l d)^4 - l*e
    3*d^4*e^2 ≤ 8*l^2*R ∧ 2*l^2*R ≤ d^4*e^2 ∧
    |4/3*d*w-l| ≤ err l b d := by
  intro R
  let r := rad l d
  have rp : 0 < r := rad_pos (by linarith) hd
  have eq : 4*d*r=3*l := rad_eq hd
  have je := congrArg (fun t : ℝ => t^2) eq
  obtain ⟨lo,hi⟩ := radius_bound hl hd hb he hm
  rw [← hw3] at lo hi
  have L : 99/100*r ≤ w :=
    (pow_le_pow_iff_left₀ (by positivity) hw (by decide : 3 ≠ 0)).mp lo
  have U : w ≤ 101/100*r :=
    (pow_le_pow_iff_left₀ hw (by positivity) (by decide : 3 ≠ 0)).mp hi
  let p := 3*w^2+2*w*r+r^2
  let q := w^2+w*r+r^2
  obtain ⟨ql,pr,rp'⟩ := ratios rp L U
  change 297*r^2 ≤ 100*q at ql
  have Q : d*e = (w-r)*q := by dsimp [q,r]; linarith only [hw3]
  have P : 3*R = (w-r)^2*p := by
    change 3 * (w^4-r^4-l*e) = _
    dsimp [p]
    linarith only [congrArg (fun z : ℝ => z*e) eq,congrArg (fun z : ℝ => z*r) Q]
  have A : d^4*e^2 = (w-r)^2*d^2*q^2 := by
    calc
      _ = d^2*(d*e)^2 := by ring
      _ = _ := by rw [Q]; ring
  have B : 27*l^2*R = (w-r)^2*d^2*(16*r^2*p) := by
    calc
      _ = (3*l)^2 * (3*R) := by ring
      _ = _ := by rw [← eq,P]; ring
  have F : 0 ≤ (w-r)^2*d^2 := by positivity
  change 81*q^2 ≤ 128*r^2*p at pr
  change 32*r^2*p ≤ 27*q^2 at rp'
  refine ⟨?_,?_,?_⟩
  · linarith only [B,A,mul_le_mul_of_nonneg_left pr F]
  · linarith only [B,A,mul_le_mul_of_nonneg_left rp' F]
  have E : 3*q*(4/3*d*w-l) = 4*d^2*e := by
    linarith only [congrArg (fun z : ℝ => z*q) eq,congrArg (fun z : ℝ => z*d) Q]
  have qp : 0 < q := by nlinarith only [ql,show 0 < r^2 by positivity]
  have J : 5*l^2 ≤ 3*d^2*q := by
    linarith only [sq_nonneg l,je,mul_le_mul_of_nonneg_left ql (sq_nonneg d)]
  have lp : 0 < l := by linarith
  rw [err,le_div_iff₀ (by positivity)]
  have E' := congrArg (fun z : ℝ => |z|) E
  rw [abs_mul (3*q),abs_mul (4*d^2),abs_of_pos (by positivity : 0 < 3*q),
    abs_of_pos (by positivity : 0 < 4*d^2)] at E'
  linarith only [mul_le_mul_of_nonneg_right J (abs_nonneg (4/3*d*w-l)),
    mul_le_mul_of_nonneg_left he (show 0 ≤ d^4 by positivity),
    congrArg (fun z : ℝ => z*d^2) E']

end Tilt
end

noncomputable section
namespace Tilt
open OMA.S_oeis_a129011 Churchhouse

def slope (d n : ℕ) : ℝ := 4/3*d*(n:ℝ)^(1/3:ℝ)
def val (n : ℕ) : ℝ := (n:ℝ)^(4/3:ℝ)

theorem slope_mono (d : ℕ) {n m : ℕ} (h : n ≤ m) : slope d n ≤ slope d m :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)) (by positivity)

theorem one_hop {d n s : ℕ} :
    (slope d (n+d) ≤ (s:ℝ) → a (n+d) ≤ a n+s) ∧
    ((s:ℝ) ≤ slope d n → a n+s ≤ a (n+d)) := by
  obtain ⟨L,U⟩ := tangent (x:=(n:ℝ)) (y:=((n+d:ℕ):ℝ))
    (by positivity) (by exact_mod_cast Nat.le_add_right n d)
  unfold a slope
  rw [←Nat.floor_add_natCast (by positivity)]
  constructor <;> intro hs <;> apply Nat.floor_mono <;> push_cast at L U hs ⊢
  · linarith only [U,hs]
  · linarith only [L,hs]

theorem walk {x y u v t h N : ℕ}
    (ht : v*t ≤ y) (hu : slope u (x+u*t) ≤ (h:ℝ)+1)
    (hv : (h:ℝ) ≤ slope v (y-v*t))
    (h0 : val x + val y < N+1)
    (h1 : (N:ℝ)+2 ≤ val (x+u*t) + val (y-v*t)) :
    ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+u*i)+a (y-v*i)
  have A (n : ℕ) : (a n:ℝ) ≤ val n ∧ val n < (a n:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have lo : f 0 ≤ N := by
    have : a x + a y < N+1 := by
      exact_mod_cast (show (a x:ℝ)+a y < (N:ℝ)+1 by linarith only [(A x).1,(A y).1,h0])
    simpa [f] using Nat.le_of_lt_succ this
  have hi : N ≤ f t := by
    exact_mod_cast (show (N:ℝ) ≤ (a (x+u*t):ℝ)+a (y-v*t) by
      linarith only [(A (x+u*t)).2,(A (y-v*t)).2,h1])
  obtain ⟨i,_,hi⟩ := discrete_cover f t N lo hi (by
    intro j hj
    have a1 := Nat.mul_le_mul_left u hj
    have a2 := Nat.mul_le_mul_left v hj
    rw [Nat.mul_succ] at a1 a2
    have up := (one_hop (d:=u) (n:=x+u*j) (s:=h+1)).1
      ((slope_mono u (by omega : x+u*j+u ≤ x+u*t)).trans (by simpa using hu))
    have dn := (one_hop (d:=v) (n:=y-v*(j+1)) (s:=h)).2
      (hv.trans (slope_mono v (by rw [Nat.mul_succ]; omega)))
    rw [show y-v*(j+1)+v=y-v*j by rw [Nat.mul_succ]; omega] at dn
    dsimp [f]
    rw [Nat.mul_succ,←Nat.add_assoc]
    omega)
  exact ⟨_,_,hi⟩

/-- Round one coordinate down first and absorb its error in the other. -/
theorem rounded {X Y k m : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ (x y : ℕ) (z w : ℝ), (x:ℝ)=X+k*z ∧ (y:ℝ)=Y+m*w ∧
      |z| ≤ 1 ∧ |w| ≤ 1 ∧ -1 ≤ k*(z+w) ∧ z+w ≤ 0 := by
  have mp : 0 < m := by linarith
  have kp : 0 < k := by linarith
  let y := ⌊Y⌋₊
  let w := ((y:ℝ)-Y)/m
  have wp : m*w=(y:ℝ)-Y := by unfold w; field_simp
  have W : -1 ≤ w ∧ w ≤ 0 := by
    have hy : (y:ℝ) ≤ Y := Nat.floor_le hY
    have hy' : Y < (y:ℝ)+1 := Nat.lt_floor_add_one _
    unfold w
    rw [le_div_iff₀ (by linarith : 0 < m),div_le_iff₀ (by linarith : 0 < m)]
    constructor <;> linarith
  let x := ⌊X-k*w⌋₊
  let z := ((x:ℝ)-X)/k
  have zp : k*z=(x:ℝ)-X := by unfold z; field_simp
  have hx : (x:ℝ) ≤ X-k*w :=
    Nat.floor_le (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith) W.2).trans hX))
  have hx' : X-k*w < (x:ℝ)+1 := Nat.lt_floor_add_one _
  have T : z+w ≤ 0 := by apply le_of_mul_le_mul_left (a:=k) _ (by linarith); linarith only [zp,hx]
  refine ⟨x,y,z,w,by linarith only [zp],by linarith only [wp],?_,abs_le.mpr ⟨W.1,W.2.trans zero_le_one⟩,?_,T⟩
  · rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left (a:=k) _ (by linarith)
      linarith only [zp,hx',hk,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k) W.2]
    · linarith only [T,W.1]
  · linarith only [zp,hx']

end Tilt
end

noncomputable section
namespace Tilt
open OMA.S_oeis_a129011 Churchhouse

theorem apply_secant {l b e : ℝ} {d n : ℕ} (hl : 140 ≤ l) (hd : 0 < (d:ℝ))
    (hb : 0 < b) (he : |e| ≤ 21*b/20) (hm : err l b d ≤ 1)
    (hn : (n:ℝ) = (rad l d)^3 + d*e) :
    let R := val n - (rad l d)^4 - l*e
    3*(d:ℝ)^4*e^2 ≤ 8*l^2*R ∧ 2*l^2*R ≤ (d:ℝ)^4*e^2 ∧
    |slope d n-l| ≤ err l b d := by
  have E := secant hl hd hb he hm
    (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity) ((cube_of_third _ (by positivity)).trans hn)
  rw [fourth_thirds _ (by positivity)] at E
  exact E

/-- For the negative shift, nonnegativity of the model implies no truncated subtraction. -/
theorem move_left {l b w : ℝ} {d y t : ℕ} (hl : 140 ≤ l) (hd : 0 < (d:ℝ))
    (hb : 0 < b) (he : |w-(t:ℝ)| ≤ 21*b/20) (hm : err l b d ≤ 1)
    (hy : (y:ℝ) = (rad l d)^3 + d*w) :
    d*t ≤ y ∧ ((y-d*t:ℕ):ℝ)=(rad l d)^3+d*(w-(t:ℝ)) := by
  have R := (radius_bound hl hd hb he hm).1
  have rp := rad_pos (l:=l) (by linarith) hd
  have ht : d*t ≤ y := by
    exact_mod_cast (show (d:ℝ)*t ≤ y by
      linarith only [hy,R,show (0:ℝ) ≤ (99/100*rad l d)^3 by positivity])
  refine ⟨ht,?_⟩
  rw [Nat.cast_sub ht, Nat.cast_mul, hy]; ring

theorem start_term {l b z : ℝ} {d x : ℕ} (hl : 140 ≤ l) (hd : 0 < (d:ℝ))
    (hb : 60 ≤ b) (hz : |z| ≤ 1) (hm : err l b d ≤ 1)
    (hx : (x:ℝ) = (rad l d)^3 + d*z) :
    2*l^2*(val x - (rad l d)^4 - l*z) ≤ (d:ℝ)^4 := by
  have L := (apply_secant hl hd (by linarith : 0 < b) (hz.trans (by linarith)) hm hx).2.1
  have Z : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  linarith only [L,mul_le_mul_of_nonneg_left Z (show 0 ≤ (d:ℝ)^4 by positivity)]

theorem finish_term {l b e : ℝ} {d x : ℕ} (hl : 140 ≤ l) (hd : 0 < (d:ℝ))
    (hb : 60 ≤ b) (he : |e| ≤ 21*b/20) (he' : b ≤ |e|) (hm : err l b d ≤ 1)
    (hx : (x:ℝ) = (rad l d)^3 + d*e) :
    3*(d:ℝ)^4*b^2 ≤ 8*l^2*(val x - (rad l d)^4 - l*e) ∧
    |slope d x-l| ≤ err l b d := by
  have L := apply_secant hl hd (by linarith : 0 < b) he hm hx
  have Z : b^2 ≤ e^2 := by simpa using pow_le_pow_left₀ (by linarith) he' 2
  exact ⟨(mul_le_mul_of_nonneg_left Z (by positivity)).trans L.1,L.2.2⟩

set_option maxHeartbeats 0 in
theorem line {N u v h : ℕ} {k l b : ℝ}
    (hu : 1 ≤ (u:ℝ)) (hv : 1 ≤ (v:ℝ)) (hk : k=(u:ℝ) ∨ k=(v:ℝ))
    (hl : 140 ≤ l) (hlk : 16*k ≤ l) (hb : 60 ≤ b)
    (hb2 : k*((u:ℝ)^4+(v:ℝ)^4)*b^2 = 3*l^3)
    (hD : (u:ℝ)^4+(v:ℝ)^4 < 2*l^2)
    (hN : (rad l u)^4 + (rad l v)^4 = N)
    (hL : (h:ℝ)+err l b v ≤ l) (hU : l+err l b u ≤ (h:ℝ)+1) :
    ∃ i j, a i+a j=N := by
  have up : 0 < (u:ℝ) := by linarith
  have vp : 0 < (v:ℝ) := by linarith
  have kp : 0 < k := by rcases hk with hk|hk <;> linarith
  have lp : 0 < l := by linarith
  have bp : 0 < b := by linarith
  have U : err l b u ≤ 1 := by linarith only [hL,hU,err_nonneg (l:=l) (d:=v) bp]
  have V : err l b v ≤ 1 := by linarith only [hL,hU,err_nonneg (l:=l) (d:=u) bp]
  have rp := rad_pos lp up
  have sp := rad_pos lp vp
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hkz,hzw⟩ :
      ∃ (x y : ℕ) (z w : ℝ), (x:ℝ)=(rad l u)^3+u*z ∧ (y:ℝ)=(rad l v)^3+v*w ∧
      |z| ≤ 1 ∧ |w| ≤ 1 ∧ -1 ≤ k*(z+w) ∧ z+w ≤ 0 := by
    rcases hk with rfl|rfl
    · exact rounded (by positivity) (by positivity) hu hv
    · obtain ⟨y,x,w,z,hy,hx,hw,hz,sum,sum'⟩ :=
        rounded (show 0 ≤ (rad l v)^3 by positivity) (show 0 ≤ (rad l u)^3 by positivity) hv hu
      exact ⟨x,y,z,w,hx,hy,hz,hw,by rwa [add_comm z w],by rwa [add_comm z w]⟩
  let t := ⌈b⌉₊+1
  have lt : b+1 ≤ (t:ℝ) := by simp only [t,Nat.cast_add,Nat.cast_one]; linarith only [Nat.le_ceil b]
  have ut : (t:ℝ) < b+2 := by
    simp only [t,Nat.cast_add,Nat.cast_one]; linarith only [Nat.ceil_lt_add_one bp.le]
  obtain ⟨az,bz⟩ := abs_le.mp hz
  obtain ⟨aw,bw⟩ := abs_le.mp hw
  have Hx : |z+(t:ℝ)| ≤ 21*b/20 := abs_le.mpr (by constructor <;> linarith only [az,bz,lt,ut,hb])
  have Hy : |w-(t:ℝ)| ≤ 21*b/20 := abs_le.mpr (by constructor <;> linarith only [aw,bw,lt,ut,hb])
  have X : b ≤ |z+(t:ℝ)| := (show b ≤ z+(t:ℝ) by linarith only [az,lt]).trans (le_abs_self _)
  have Y : b ≤ |w-(t:ℝ)| := (show b ≤ -(w-(t:ℝ)) by linarith only [bw,lt]).trans (neg_le_abs _)
  have ex : ((x+u*t:ℕ):ℝ)=(rad l u)^3+u*(z+(t:ℝ)) := by push_cast; rw [hx]; ring
  obtain ⟨ht,ey⟩ := move_left hl vp bp Hy V hy
  obtain ⟨fx,sx⟩ := finish_term hl up hb Hx X U ex
  obtain ⟨fy,sy⟩ := finish_term hl vp hb Hy Y V ey
  apply walk (h:=h) ht
  · linarith only [(abs_le.mp sx).2,hU]
  · linarith only [(abs_le.mp sy).1,hL]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*l^2 by positivity)
    linarith only [start_term hl up hb hz U hx, start_term hl vp hb hw V hy,hD,
      congrArg (fun a : ℝ => 2*l^2*a) hN, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ l^3) hzw]
  · apply le_of_mul_le_mul_left (a:=8*k*l^2) _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left fx kp.le,mul_le_mul_of_nonneg_left fy kp.le,hb2,
      congrArg (fun a : ℝ => 8*k*l^2*a) hN,
      mul_le_mul_of_nonneg_left hlk (sq_nonneg l),
      mul_le_mul_of_nonneg_left hkz (show 0 ≤ l^3 by positivity)]

end Tilt
end

noncomputable section
namespace Tilt
open OMA.S_oeis_a129011

def grid : ℕ := 1000000
theorem gpos : (0:ℝ)<grid := by exact_mod_cast (show 0<grid by decide)

def Gauge (T : ℝ) (u v : ℕ) (l : ℝ) : Prop :=
  0 ≤ l ∧ ((u:ℝ)^4+(v:ℝ)^4)*l^4 = (T*u*v)^4

theorem gauge_swap {T l : ℝ} {u v : ℕ} (j : Gauge T u v l) : Gauge T v u l :=
  ⟨j.1,by rw [add_comm,j.2,mul_right_comm]⟩

theorem gauge_exists {T : ℝ} {u v : ℕ} (hu : 1 ≤ u) :
    ∃ l, Gauge T u v l := by
  have up : (0:ℝ) < u := by exact_mod_cast (show 0<u by omega)
  let D := (u:ℝ)^4+(v:ℝ)^4
  have dp : 0 < D := by unfold D; positivity
  let x := (T*u*v)^4 / D
  have xp : 0 ≤ x := by unfold x; positivity
  refine ⟨x^(1/4:ℝ),Real.rpow_nonneg xp _,?_⟩
  have E : (x^(1/4:ℝ))^4=x := by rw [←Real.rpow_mul_natCast xp]; norm_num
  rw [E]
  exact mul_div_cancel₀ _ dp.ne'

theorem rad_sum {T l : ℝ} {N u v : ℕ}
    (hT : 81*T^4 = 256*N) (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ))
    (g : Gauge T u v l) : (rad l u)^4 + (rad l v)^4 = N := by
  unfold rad
  field_simp
  linarith only [g.2,congrArg (fun z : ℝ => z*(u:ℝ)^4*(v:ℝ)^4) hT]

abbrev safe (k u v H p q : ℕ) :=
  1 ≤ u ∧ 1 ≤ v ∧ (k=u ∨ k=v) ∧ 140 ≤ H ∧ 16*k ≤ H ∧
  1200*k*(u^4+v^4) ≤ H^3 ∧ u^4+v^4 < 2*H^2 ∧
  9*v^8*grid^2 ≤ 4*k*(u^4+v^4)*H*p^2 ∧ 9*u^8*grid^2 ≤ 4*k*(u^4+v^4)*H*q^2

set_option maxHeartbeats 0 in
theorem control {l b : ℝ} {k D H d p : ℕ}
    (hl : 0 < l) (hk : 0 < (k:ℝ)) (hD : 0 < (D:ℝ)) (hH : (H:ℝ) ≤ l)
    (hb2 : (k:ℝ)*D*b^2=3*l^3)
    (hp : 9*d^8*grid^2 ≤ 4*k*D*H*p^2) :
    (grid:ℝ)*err l b d ≤ p := by
  have g := gpos
  have P : 9*(d:ℝ)^8*grid^2 ≤ 4*(k:ℝ)*D*H*p^2 := by exact_mod_cast hp
  have P' : 9*(d:ℝ)^8*grid^2 ≤ 4*(k:ℝ)*D*l*p^2 := by
    linarith only [P,mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 4*(k:ℝ)*D*p^2)]
  unfold err
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left (a:=(k:ℝ)*D) _ (by positivity)
  linarith only [congrArg (fun z : ℝ => z*(d:ℝ)^8*grid^2) hb2,
    mul_le_mul_of_nonneg_left P' (show 0 ≤ l^3 by positivity),
    show 0 ≤ (d:ℝ)^8*grid^2*l^3 by positivity]

set_option maxHeartbeats 0 in
theorem solve {N k u v H h p q : ℕ} {T l : ℝ}
    (hT : 81*T^4=256*N) (g : Gauge T u v l) (s : safe k u v H p q)
    (hH : (H:ℝ) ≤ l)
    (L : (grid:ℝ)*h+p ≤ (grid:ℝ)*l)
    (U : (grid:ℝ)*l+q ≤ (grid:ℝ)*(h+1)) :
    ∃ i j, a i+a j=N := by
  obtain ⟨hu,hv,hk,h140,h16,h3,h2,hp,hq⟩ := s
  have up : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have vp : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hl : 140 ≤ l := le_trans (by exact_mod_cast h140) hH
  have lp : 0 < l := by linarith
  have hlk : 16*(k:ℝ) ≤ l := le_trans (by exact_mod_cast h16) hH
  let D := u^4+v^4
  have De : (D:ℝ)=(u:ℝ)^4+(v:ℝ)^4 := by unfold D; push_cast; rfl
  have Dp : 0 < (D:ℝ) := by rw [De]; exact add_pos_of_pos_of_nonneg (pow_pos (by linarith : 0 < (u:ℝ)) _) (by positivity)
  have hD : (D:ℝ)<2*l^2 := lt_of_lt_of_le (by exact_mod_cast (show D<2*H^2 from h2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH 2) (by norm_num))
  have hB : 1200*(k:ℝ)*D ≤ l^3 := le_trans (by exact_mod_cast (show 1200*k*D ≤ H^3 from h3))
    (pow_le_pow_left₀ (by positivity) hH 3)
  let b := Real.sqrt (3*l^3/((k:ℝ)*D))
  have hb2 : (k:ℝ)*D*b^2 = 3*l^3 := by
    unfold b; rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hb : 60 ≤ b := by
    apply le_of_sq_le_sq _ (by unfold b; positivity)
    apply le_of_mul_le_mul_left (a:=(k:ℝ)*D) _ (by positivity)
    linarith only [hB,hb2]
  have A := control lp kp Dp hH hb2 hp
  have B := control lp kp Dp hH hb2 hq
  rw [De] at hb2 hD
  refine line (h:=h) up vp (by exact_mod_cast hk) hl hlk hb hb2 hD
    (rad_sum hT (by linarith) (by linarith) g) ?_ ?_
  · apply le_of_mul_le_mul_left (a:=(grid:ℝ)) _ gpos
    linarith only [L,A]
  · apply le_of_mul_le_mul_left (a:=(grid:ℝ)) _ gpos
    linarith only [U,B]

end Tilt
end

noncomputable section
namespace Tilt
open OMA.S_oeis_a129011

def Covers (A B : ℕ) : Prop :=
  ∀ {T : ℝ} {N : ℕ}, 81*T^4=256*N → (A:ℝ) ≤ (grid:ℝ)*T → (grid:ℝ)*T ≤ B →
    ∃ i j, a i+a j=N

theorem join {A B C : ℕ} (i : Covers A B) (j : Covers B C) : Covers A C := by
  intro T N e L U
  rcases le_total ((grid:ℝ)*T) B with h|h
  · exact i e L h
  · exact j e h U

theorem window {T l : ℝ} {A B r s t u v : ℕ}
    (hu : 1 ≤ u)
    (g : Gauge T u v l) (L : (A:ℝ) ≤ (t:ℝ)*T) (U : (t:ℝ)*T ≤ B)
    (a : (u^4+v^4)*r^4 ≤ (A*u*v)^4) (b : (B*u*v)^4 ≤ (u^4+v^4)*s^4) :
    (r:ℝ) ≤ (t:ℝ)*l ∧ (t:ℝ)*l ≤ s := by
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have Dp : 0 < (u:ℝ)^4+(v:ℝ)^4 := by positivity
  have x : 0 ≤ (t:ℝ)*T := le_trans (Nat.cast_nonneg _) L
  have lp := g.1
  have E : ((u:ℝ)^4+(v:ℝ)^4)*((t:ℝ)*l)^4 = ((t:ℝ)*T*u*v)^4 := by
    linarith only [congrArg (fun z : ℝ => (t:ℝ)^4*z) g.2]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ Dp
    rw [E]
    refine le_trans (by exact_mod_cast a : ((u:ℝ)^4+(v:ℝ)^4)*(r:ℝ)^4 ≤ ((A:ℝ)*u*v)^4) ?_
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L (by positivity)) (by positivity)) 4
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ Dp
    rw [E]
    refine le_trans ?_ (by exact_mod_cast b : ((B:ℝ)*u*v)^4 ≤ ((u:ℝ)^4+(v:ℝ)^4)*(s:ℝ)^4)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right U (by positivity)) (by positivity)) 4

structure Tile where
  stop : ℕ
  k : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p : ℕ
  q : ℕ

def tile (A : ℕ) (c : Tile) : Bool :=
  decide (safe c.k c.u c.v c.h c.p c.q ∧ c.q ≤ grid*(c.h+1) ∧
    (c.u^4+c.v^4)*(grid*c.h+c.p)^4 ≤ (A*c.u*c.v)^4 ∧
    (c.stop*c.u*c.v)^4 ≤ (c.u^4+c.v^4)*(grid*(c.h+1)-c.q)^4)

theorem tile_sound {A : ℕ} {c : Tile} (ok : tile A c = true) : Covers A c.stop := by
  intro T N e L U
  unfold tile at ok
  obtain ⟨s,q,x,y⟩ := of_decide_eq_true ok
  obtain ⟨l,g⟩ := gauge_exists (T:=T) (v:=c.v) s.1
  obtain ⟨w,z⟩ := window s.1 g L U x y
  rw [Nat.cast_sub q] at z
  push_cast at w z
  apply solve (h:=c.h) e g s
  · apply le_of_mul_le_mul_left _ gpos
    linarith only [w,Nat.cast_nonneg (α:=ℝ) c.p]
  · exact w
  · linarith only [z]

def chain (A B : ℕ) : List Tile → Bool
  | [] => decide (B < A)
  | c::cs => tile A c && chain c.stop B cs

theorem chain_sound {A B : ℕ} (cs : List Tile) (ok : chain A B cs = true) :
    Covers A B := by
  induction cs generalizing A with
  | nil =>
    intro T N _ L U
    -- A nonempty closed interval needs a terminal tile.
    simp only [chain,decide_eq_true_eq] at ok
    have : (B:ℝ) < A := by exact_mod_cast ok
    linarith
  | cons c cs ih =>
    simp only [chain,Bool.and_eq_true] at ok
    exact join (tile_sound ok.1) (ih ok.2)

end Tilt
end

namespace Tilt

/- Rational certificate for the initial interval. Each row is
   ⟨next endpoint, k, u, v, h, lower slack, upper slack⟩.
   Endpoints and slacks are in millionths. The rows merely select
   witnesses: the corresponding inequalities are checked in the kernel. -/

def block0 : List Tile := [
  ⟨171258495,2,2,1,168,19848,317554⟩,
  ⟨171560748,2,1,2,168,317554,19848⟩,
  ⟨172329918,1,1,1,144,88389,88389⟩,
  ⟨172576079,2,1,2,169,316613,19789⟩,
  ⟨173519488,1,1,1,145,88084,88084⟩,
  ⟨173611543,3,2,3,331,391486,77331⟩,
  ⟨173943799,3,3,1,173,7272,588960⟩,
  ⟨174709056,1,1,1,146,87781,87781⟩,
  ⟨175323352,2,2,1,172,19615,313840⟩,
  ⟨175898618,1,1,1,147,87482,87482⟩,
  ⟨176339546,2,2,1,173,19559,312932⟩,
  ⟨177088177,1,1,1,148,87186,87186⟩,
  ⟨177652728,2,1,2,174,312031,19502⟩,
  ⟨178277733,1,1,1,149,86893,86893⟩,
  ⟨178668056,2,1,2,175,311138,19447⟩,
  ⟨179467285,1,1,1,150,86603,86603⟩,
  ⟨179727416,3,3,2,343,75966,384577⟩,
  ⟨180656833,1,1,1,151,86316,86316⟩,
  ⟨180976905,3,3,1,180,7129,577395⟩,
  ⟨181846379,1,1,1,152,86031,86031⟩,
  ⟨182436546,2,2,1,179,19228,307642⟩,
  ⟨183035921,1,1,1,153,85750,85750⟩,
  ⟨183452687,2,2,1,180,19175,306786⟩,
  ⟨184225460,1,1,1,154,85471,85471⟩,
  ⟨184760015,2,1,2,181,305938,19122⟩,
  ⟨185414995,1,1,1,155,85195,85195⟩,
  ⟨185775341,2,1,2,182,305096,19069⟩,
  ⟨186604528,1,1,1,156,84921,84921⟩,
  ⟨187004756,3,3,1,186,7013,568006⟩,
  ⟨187794057,1,1,1,157,84650,84650⟩,
  ⟨188009354,3,3,1,187,6994,566485⟩,
  ⟨188983583,1,1,1,158,84382,84382⟩,
  ⟨189549380,2,2,1,186,18863,301798⟩,
  ⟨190173107,1,1,1,159,84116,84116⟩,
  ⟨190851960,2,1,2,187,300990,18812⟩,
  ⟨191362626,1,1,1,160,83853,83853⟩,
  ⟨191867282,2,1,2,188,300188,18762⟩,
  ⟨192552144,1,1,1,161,83592,83592⟩,
  ⟨192882603,2,1,2,189,299393,18713⟩,
  ⟨193741658,1,1,1,162,83334,83334⟩,
  ⟨194036690,3,3,1,193,6885,557610⟩,
  ⟨194931169,1,1,1,163,83078,83078⟩,
  ⟨195058811,3,2,3,372,369283,72945⟩,
  ⟨195645835,2,2,1,192,18566,297045⟩,
  ⟨196120679,1,1,1,164,82824,82824⟩,
  ⟨196661890,2,2,1,193,18518,296274⟩,
  ⟨197310184,1,1,1,165,82573,82573⟩,
  ⟨197959208,2,1,2,194,295510,18470⟩,
  ⟨198499687,1,1,1,166,82324,82324⟩,
  ⟨198974528,2,1,2,195,294751,18422⟩,
  ⟨199689188,1,1,1,167,82077,82077⟩,
  ⟨200063620,3,3,1,199,6780,549139⟩,
  ⟨200878687,1,1,1,168,81832,81832⟩,
  ⟨201068070,3,3,1,200,6763,547765⟩,
  ⟨201742070,2,2,1,198,18282,292509⟩,
  ⟨202072511,3,3,1,201,6746,546401⟩,
  ⟨202758088,2,2,1,199,18236,291774⟩,
  ⟨203257675,1,1,1,170,81349,81349⟩,
  ⟨203774102,2,2,1,200,18191,291043⟩,
  ⟨204447166,1,1,1,171,81111,81111⟩,
  ⟨205066439,2,1,2,201,290318,18145⟩,
  ⟨205636653,1,1,1,172,80875,80875⟩,
  ⟨206090173,3,3,1,205,6680,541044⟩,
  ⟨206826139,1,1,1,173,80641,80641⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block0_cover : Covers 170600000 206826138 :=
  chain_sound block0 (by decide +kernel)

def block1 : List Tile := [
  ⟨207097073,2,1,2,203,288885,18056⟩,
  ⟨208015622,1,1,1,174,80409,80409⟩,
  ⟨208136236,3,2,3,397,357466,70611⟩,
  ⟨208199572,4,1,4,207,832434,3252⟩,
  ⟨208854085,2,2,1,205,17967,287472⟩,
  ⟨209205102,1,1,1,175,80179,80179⟩,
  ⟨209870067,2,2,1,206,17924,286773⟩,
  ⟨210394581,1,1,1,176,79951,79951⟩,
  ⟨210886042,2,2,1,207,17880,286080⟩,
  ⟨211584056,1,1,1,177,79725,79725⟩,
  ⟨212173653,2,1,2,208,285391,17837⟩,
  ⟨212773531,1,1,1,178,79500,79500⟩,
  ⟨213188967,2,1,2,209,284708,17795⟩,
  ⟨213963002,1,1,1,179,79278,79278⟩,
  ⟨214204282,2,1,2,210,284029,17752⟩,
  ⟨215152472,1,1,1,180,79057,79057⟩,
  ⟨215312084,3,3,2,411,69398,351325⟩,
  ⟨215965846,2,2,1,212,17668,282686⟩,
  ⟨216341939,1,1,1,181,78839,78839⟩,
  ⟨216981791,2,2,1,213,17627,282022⟩,
  ⟨217531404,1,1,1,182,78622,78622⟩,
  ⟨217997733,2,2,1,214,17586,281362⟩,
  ⟨218720866,1,1,1,183,78407,78407⟩,
  ⟨219280851,2,1,2,215,280707,17545⟩,
  ⟨219910328,1,1,1,184,78193,78193⟩,
  ⟨220296164,2,1,2,216,280057,17504⟩,
  ⟨221099786,1,1,1,185,77982,77982⟩,
  ⟨221311476,2,1,2,217,279410,17464⟩,
  ⟨222289243,1,1,1,186,77772,77772⟩,
  ⟨222675581,3,1,3,221,521090,6434⟩,
  ⟨223478697,1,1,1,187,77564,77564⟩,
  ⟨224093285,2,2,1,220,17344,277499⟩,
  ⟨224668151,1,1,1,188,77357,77357⟩,
  ⟨225372724,2,1,2,221,276870,17305⟩,
  ⟨225857602,1,1,1,189,77152,77152⟩,
  ⟨226388035,2,1,2,222,276246,17266⟩,
  ⟨227047050,1,1,1,190,76949,76949⟩,
  ⟨227403346,2,1,2,223,275626,17227⟩,
  ⟨228236498,1,1,1,191,76747,76747⟩,
  ⟨228694101,3,1,3,227,514158,6348⟩,
  ⟨229425942,1,1,1,192,76547,76547⟩,
  ⟨229697187,3,1,3,228,513029,6334⟩,
  ⟨230615386,1,1,1,193,76348,76348⟩,
  ⟨231204564,2,2,1,227,17075,273187⟩,
  ⟨231804828,1,1,1,194,76151,76151⟩,
  ⟨232479897,2,1,2,228,272587,17037⟩,
  ⟨232994267,1,1,1,195,75956,75956⟩,
  ⟨233495206,2,1,2,229,271991,17000⟩,
  ⟨234183704,1,1,1,196,75762,75762⟩,
  ⟨234510515,2,1,2,230,271399,16963⟩,
  ⟨235373141,1,1,1,197,75569,75569⟩,
  ⟨235715703,3,1,3,234,506409,6252⟩,
  ⟨236562575,1,1,1,198,75378,75378⟩,
  ⟨236765591,3,3,2,452,66176,335013⟩,
  ⟨237752007,1,1,1,199,75189,75189⟩,
  ⟨238315645,2,2,1,234,16817,269070⟩,
  ⟨238941439,1,1,1,200,75000,75000⟩,
  ⟨239587057,2,1,2,235,268497,16782⟩,
  ⟨240130867,1,1,1,201,74814,74814⟩,
  ⟨240602365,2,1,2,236,267927,16746⟩,
  ⟨241320296,1,1,1,202,74628,74628⟩,
  ⟨241734215,3,1,3,240,500039,6174⟩,
  ⟨242509722,1,1,1,203,74444,74444⟩,
  ⟨242737300,3,1,3,241,499000,6161⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block1_cover : Covers 206826138 242737299 :=
  chain_sound block1 (by decide +kernel)

def block2 : List Tile := [
  ⟨243699145,1,1,1,204,74262,74262⟩,
  ⟨244410711,2,2,1,240,16606,265685⟩,
  ⟨244888569,1,1,1,205,74080,74080⟩,
  ⟨245426543,2,2,1,241,16571,265133⟩,
  ⟨246077990,1,1,1,206,73900,73900⟩,
  ⟨246694207,2,1,2,242,264585,16537⟩,
  ⟨247267410,1,1,1,207,73721,73721⟩,
  ⟨247752724,3,1,3,246,493903,6098⟩,
  ⟨248474018,2,2,1,244,16469,263498⟩,
  ⟨248755809,3,1,3,247,492902,6086⟩,
  ⟨249646244,1,1,1,209,73368,73368⟩,
  ⟨249846449,3,3,2,477,64418,326115⟩,
  ⟨250835659,1,1,1,210,73193,73193⟩,
  ⟨251521462,2,2,1,247,16369,261893⟩,
  ⟨252025073,1,1,1,211,73019,73019⟩,
  ⟨252537270,2,2,1,248,16336,261365⟩,
  ⟨253214485,1,1,1,212,72847,72847⟩,
  ⟨253801346,2,1,2,249,260839,16303⟩,
  ⟨254403895,1,1,1,213,72676,72676⟩,
  ⟨254816651,2,1,2,250,260317,16270⟩,
  ⟨255593305,1,1,1,214,72506,72506⟩,
  ⟨255831955,2,1,2,251,259798,16238⟩,
  ⟨256782713,1,1,1,215,72337,72337⟩,
  ⟨256847259,2,1,2,252,259282,16206⟩,
  ⟨257303916,3,3,1,256,5978,484160⟩,
  ⟨257972120,1,1,1,216,72169,72169⟩,
  ⟨258632053,2,2,1,254,16142,258259⟩,
  ⟨259161524,1,1,1,217,72003,72003⟩,
  ⟨259893171,2,1,2,255,257752,16110⟩,
  ⟨260350929,1,1,1,218,71837,71837⟩,
  ⟨260908475,2,1,2,256,257248,16078⟩,
  ⟨261540331,1,1,1,219,71673,71673⟩,
  ⟨261923778,2,1,2,257,256747,16047⟩,
  ⟨262729732,1,1,1,220,71510,71510⟩,
  ⟨262939081,2,1,2,258,256249,16016⟩,
  ⟨263919131,1,1,1,221,71348,71348⟩,
  ⟨264331927,3,3,1,263,5898,477674⟩,
  ⟨265108530,1,1,1,222,71187,71187⟩,
  ⟨265742494,2,2,1,261,15924,254772⟩,
  ⟨266297926,1,1,1,223,71028,71028⟩,
  ⟨267000293,2,1,2,262,254286,15893⟩,
  ⟨267487322,1,1,1,224,70869,70869⟩,
  ⟨268015595,2,1,2,263,253802,15863⟩,
  ⟨268676717,1,1,1,225,70711,70711⟩,
  ⟨269030897,2,1,2,264,253321,15833⟩,
  ⟨269866110,1,1,1,226,70555,70555⟩,
  ⟨270355735,3,3,1,269,5832,472316⟩,
  ⟨271061501,2,1,2,266,252367,15773⟩,
  ⟨271359685,3,3,1,270,5821,471441⟩,
  ⟨272244894,1,1,1,228,70244,70244⟩,
  ⟨272852795,2,2,1,268,15714,251423⟩,
  ⟨273434283,1,1,1,229,70091,70091⟩,
  ⟨274107405,2,1,2,269,250955,15685⟩,
  ⟨274623672,1,1,1,230,69938,69938⟩,
  ⟨275122706,2,1,2,270,250490,15656⟩,
  ⟨275813059,1,1,1,231,69787,69787⟩,
  ⟨276138007,2,1,2,271,250028,15627⟩,
  ⟨277002446,1,1,1,232,69636,69636⟩,
  ⟨277383287,3,3,1,276,5757,466288⟩,
  ⟨278191830,1,1,1,233,69487,69487⟩,
  ⟨278387204,3,3,1,277,5747,465446⟩,
  ⟨279381214,1,1,1,234,69338,69338⟩,
  ⟨279962966,2,2,1,275,15513,248203⟩,
  ⟨280570597,1,1,1,235,69190,69190⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block2_cover : Covers 242737299 280570596 :=
  chain_sound block2 (by decide +kernel)

def block3 : List Tile := [
  ⟨281214509,2,1,2,276,247753,15485⟩,
  ⟨281759978,1,1,1,236,69044,69044⟩,
  ⟨282229809,2,1,2,277,247305,15457⟩,
  ⟨282949359,1,1,1,237,68898,68898⟩,
  ⟨283406723,3,3,1,282,5696,461301⟩,
  ⟨284138738,1,1,1,238,68753,68753⟩,
  ⟨284410613,3,3,1,283,5686,460486⟩,
  ⟨285328117,1,1,1,239,68609,68609⟩,
  ⟨286057301,2,2,1,281,15347,245538⟩,
  ⟨286517494,1,1,1,240,68466,68466⟩,
  ⟨287073014,2,2,1,282,15319,245103⟩,
  ⟨287706870,1,1,1,241,68324,68324⟩,
  ⟨288321606,2,1,2,283,244669,15292⟩,
  ⟨288896246,1,1,1,242,68182,68182⟩,
  ⟨289430001,3,3,1,288,5636,456471⟩,
  ⟨290120143,2,2,1,285,15239,243809⟩,
  ⟨290433867,3,3,1,289,5626,455680⟩,
  ⟨291274993,1,1,1,244,67902,67902⟩,
  ⟨291437728,3,3,1,290,5616,454894⟩,
  ⟨292464364,1,1,1,245,67764,67764⟩,
  ⟨293167250,2,2,1,288,15159,242536⟩,
  ⟨293653736,1,1,1,246,67626,67626⟩,
  ⟨294182948,2,2,1,289,15133,242116⟩,
  ⟨294843106,1,1,1,247,67489,67489⟩,
  ⟨295428695,2,1,2,290,241698,15107⟩,
  ⟨296032476,1,1,1,248,67352,67352⟩,
  ⟨296456973,3,3,1,295,5569,451022⟩,
  ⟨297221843,1,1,1,249,67217,67217⟩,
  ⟨297460809,3,3,1,296,5559,450260⟩,
  ⟨298411210,1,1,1,250,67083,67083⟩,
  ⟨298909958,3,1,3,297,449501,5550⟩,
  ⟨299600576,1,1,1,251,66949,66949⟩,
  ⟨300277090,2,2,1,295,14978,239641⟩,
  ⟨300789942,1,1,1,252,66816,66816⟩,
  ⟨301520481,2,1,2,296,239236,14953⟩,
  ⟨301979306,1,1,1,253,66684,66684⟩,
  ⟨302535778,2,1,2,297,238833,14928⟩,
  ⟨303168670,1,1,1,254,66552,66552⟩,
  ⟨303551076,2,1,2,298,238432,14902⟩,
  ⟨304358031,1,1,1,255,66422,66422⟩,
  ⟨304609839,4,4,1,304,2684,686907⟩,
  ⟨305547393,1,1,1,256,66292,66292⟩,
  ⟨305931528,3,1,3,304,444296,5486⟩,
  ⟨306736754,1,1,1,257,66163,66163⟩,
  ⟨307386827,2,2,1,302,14803,236848⟩,
  ⟨307937690,3,1,3,306,442842,5468⟩,
  ⟨308627559,2,1,2,303,236457,14779⟩,
  ⟨309115472,1,1,1,259,65907,65907⟩,
  ⟨309642855,2,1,2,304,236067,14755⟩,
  ⟨310304830,1,1,1,260,65780,65780⟩,
  ⟨310658152,2,1,2,305,235680,14730⟩,
  ⟨311494187,1,1,1,261,65654,65654⟩,
  ⟨311950015,3,1,3,310,439975,5432⟩,
  ⟨312688744,2,1,2,307,234911,14682⟩,
  ⟨312953095,3,1,3,311,439267,5424⟩,
  ⟨313872899,1,1,1,263,65404,65404⟩,
  ⟨314496467,2,2,1,309,14635,234150⟩,
  ⟨315062254,1,1,1,264,65280,65280⟩,
  ⟨315734631,2,1,2,310,233772,14611⟩,
  ⟨316251608,1,1,1,265,65156,65156⟩,
  ⟨316749926,2,1,2,311,233396,14588⟩,
  ⟨317440960,1,1,1,266,65034,65034⟩,
  ⟨317968501,3,1,3,316,435778,5380⟩,
  ⟨318630313,1,1,1,267,64912,64912⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block3_cover : Covers 280570596 318630312 :=
  chain_sound block3 (by decide +kernel)

def block4 : List Tile := [
  ⟨318971581,3,1,3,317,435090,5372⟩,
  ⟨319819664,1,1,1,268,64791,64791⟩,
  ⟨320075706,3,2,3,611,288144,56918⟩,
  ⟨321009015,1,1,1,269,64670,64670⟩,
  ⟨321606016,2,2,1,316,14472,231542⟩,
  ⟨322198364,1,1,1,270,64550,64550⟩,
  ⟨322841696,2,1,2,317,231176,14449⟩,
  ⟨323387713,1,1,1,271,64431,64431⟩,
  ⟨323856991,2,1,2,318,230812,14426⟩,
  ⟨324577062,1,1,1,272,64312,64312⟩,
  ⟨324990065,3,1,3,323,431030,5322⟩,
  ⟨325766408,1,1,1,273,64195,64195⟩,
  ⟨325993145,3,1,3,324,430365,5314⟩,
  ⟨326955755,1,1,1,274,64077,64077⟩,
  ⟨327699847,2,2,1,322,14336,229374⟩,
  ⟨328145100,1,1,1,275,63961,63961⟩,
  ⟨328715479,2,2,1,323,14314,229019⟩,
  ⟨329334445,1,1,1,276,63845,63845⟩,
  ⟨329948757,2,1,2,324,228665,14292⟩,
  ⟨330523790,1,1,1,277,63729,63729⟩,
  ⟨331008547,3,1,3,329,427082,5273⟩,
  ⟨331762366,2,2,1,326,14248,227963⟩,
  ⟨332106359,3,2,3,634,282869,55876⟩,
  ⟨332902476,1,1,1,279,63501,63501⟩,
  ⟨333152501,3,2,3,636,282424,55788⟩,
  ⟨334091819,1,1,1,280,63387,63387⟩,
  ⟨334809239,2,2,1,329,14183,226921⟩,
  ⟨335281160,1,1,1,281,63274,63274⟩,
  ⟨336040518,2,1,2,330,226577,14162⟩,
  ⟨336607729,3,3,1,335,5226,423240⟩,
  ⟨337055812,2,1,2,331,226234,14140⟩,
  ⟨337659841,1,1,1,283,63050,63050⟩,
  ⟨338071105,2,1,2,332,225893,14119⟩,
  ⟨338849180,1,1,1,284,62939,62939⟩,
  ⟨339086398,2,1,2,333,225554,14098⟩,
  ⟨340038518,1,1,1,285,62829,62829⟩,
  ⟨340358233,3,3,2,650,55184,279366⟩,
  ⟨341227856,1,1,1,286,62719,62719⟩,
  ⟨341918552,2,2,1,336,14035,224545⟩,
  ⟨342417194,1,1,1,287,62609,62609⟩,
  ⟨343147570,2,1,2,337,224211,14014⟩,
  ⟨343633602,3,3,1,342,5172,418886⟩,
  ⟨344162863,2,1,2,338,223880,13993⟩,
  ⟨344795866,1,1,1,289,62392,62392⟩,
  ⟨345178156,2,1,2,339,223549,13972⟩,
  ⟨345985200,1,1,1,290,62285,62285⟩,
  ⟨346334875,4,1,4,345,644801,2519⟩,
  ⟨347174535,1,1,1,291,62178,62178⟩,
  ⟨347648327,3,3,1,346,5142,416458⟩,
  ⟨348363869,1,1,1,292,62071,62071⟩,
  ⟨349027791,2,2,1,343,13891,222242⟩,
  ⟨349553202,1,1,1,293,61965,61965⟩,
  ⟨350254617,2,1,2,344,221919,13870⟩,
  ⟨350742535,1,1,1,294,61859,61859⟩,
  ⟨351269909,2,1,2,345,221597,13850⟩,
  ⟨351931866,1,1,1,295,61755,61755⟩,
  ⟨352285201,2,1,2,346,221276,13830⟩,
  ⟨353121198,1,1,1,296,61650,61650⟩,
  ⟨353670336,3,3,1,352,5098,412893⟩,
  ⟨354315785,2,1,2,348,220639,13790⟩,
  ⟨354673995,3,3,1,353,5091,412308⟩,
  ⟨355499858,1,1,1,298,61443,61443⟩,
  ⟨356136961,2,2,1,350,13751,220008⟩,
  ⟨356689188,1,1,1,299,61340,61340⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block4_cover : Covers 318630312 356689187 :=
  chain_sound block4 (by decide +kernel)

def block5 : List Tile := [
  ⟨357361659,2,1,2,351,219695,13731⟩,
  ⟨357878516,1,1,1,300,61238,61238⟩,
  ⟨358376950,2,1,2,352,219382,13712⟩,
  ⟨359067845,1,1,1,301,61136,61136⟩,
  ⟨359392242,2,1,2,353,219071,13692⟩,
  ⟨360257172,1,1,1,302,61035,61035⟩,
  ⟨360695899,3,3,1,359,5048,408848⟩,
  ⟨361446499,1,1,1,303,60934,60934⟩,
  ⟨361722035,4,4,1,361,2463,630349⟩,
  ⟨362635825,1,1,1,304,60834,60834⟩,
  ⟨363246062,2,2,1,357,13616,217841⟩,
  ⟨363825151,1,1,1,305,60734,60734⟩,
  ⟨364468698,2,1,2,358,217536,13596⟩,
  ⟨365014477,1,1,1,306,60634,60634⟩,
  ⟨365483987,2,1,2,359,217233,13578⟩,
  ⟨366203801,1,1,1,307,60536,60536⟩,
  ⟨366717717,3,3,1,365,5006,405474⟩,
  ⟨367393126,1,1,1,308,60437,60437⟩,
  ⟨367733064,4,4,1,367,2443,625176⟩,
  ⟨368582450,1,1,1,309,60339,60339⟩,
  ⟨369339527,2,2,1,363,13503,216033⟩,
  ⟨369771772,1,1,1,310,60242,60242⟩,
  ⟨370355100,2,2,1,364,13484,215736⟩,
  ⟨370961095,1,1,1,311,60145,60145⟩,
  ⟨371575732,2,1,2,365,215440,13465⟩,
  ⟨372150416,1,1,1,312,60049,60049⟩,
  ⟨372739453,3,3,1,371,4966,402182⟩,
  ⟨373401812,2,2,1,367,13429,214852⟩,
  ⟨373743968,4,4,1,373,2423,620127⟩,
  ⟨374529058,1,1,1,314,59857,59857⟩,
  ⟨374746680,3,3,1,373,4952,401102⟩,
  ⟨375718378,1,1,1,315,59762,59762⟩,
  ⟨376448513,2,2,1,370,13374,213979⟩,
  ⟨376907699,1,1,1,316,59667,59667⟩,
  ⟨377667472,2,1,2,371,213691,13356⟩,
  ⟨378153283,3,1,3,376,399499,4933⟩,
  ⟨378682762,2,1,2,372,213403,13338⟩,
  ⟨379286336,1,1,1,318,59479,59479⟩,
  ⟨379764712,3,3,1,378,4920,398440⟩,
  ⟨380510764,2,2,1,374,13302,212832⟩,
  ⟨380768311,3,3,1,379,4913,397914⟩,
  ⟨381664972,1,1,1,320,59293,59293⟩,
  ⟨382165598,3,1,3,380,397390,4907⟩,
  ⟨382854288,1,1,1,321,59201,59201⟩,
  ⟨383557440,2,2,1,377,13249,211984⟩,
  ⟨384043605,1,1,1,322,59109,59109⟩,
  ⟨384774499,2,1,2,378,211703,13232⟩,
  ⟨385232921,1,1,1,323,59017,59017⟩,
  ⟨385789789,2,1,2,379,211423,13214⟩,
  ⟨386422237,1,1,1,324,58926,58926⟩,
  ⟨386805078,2,1,2,380,211145,13197⟩,
  ⟨387611552,1,1,1,325,58835,58835⟩,
  ⟨388184071,3,1,3,386,394290,4868⟩,
  ⟨388835656,2,1,2,382,210592,13162⟩,
  ⟨389187149,3,1,3,387,393780,4862⟩,
  ⟨389990180,1,1,1,327,58655,58655⟩,
  ⟨390666312,2,2,1,384,13128,210043⟩,
  ⟨391193306,3,1,3,389,392767,4849⟩,
  ⟨391881523,2,1,2,385,209770,13111⟩,
  ⟨392368806,1,1,1,329,58477,58477⟩,
  ⟨392896812,2,1,2,386,209498,13094⟩,
  ⟨393558119,1,1,1,330,58388,58388⟩,
  ⟨393912101,2,1,2,387,209227,13077⟩,
  ⟨394747431,1,1,1,331,58300,58300⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block5_cover : Covers 356689187 394747430 :=
  chain_sound block5 (by decide +kernel)

def block6 : List Tile := [
  ⟨395205619,3,1,3,393,390763,4825⟩,
  ⟨395942678,2,1,2,389,208688,13043⟩,
  ⟨396208698,3,1,3,394,390266,4819⟩,
  ⟨397126054,1,1,1,333,58124,58124⟩,
  ⟨397775131,2,2,1,391,13010,208154⟩,
  ⟨398315365,1,1,1,334,58037,58037⟩,
  ⟨398988544,2,1,2,392,207888,12993⟩,
  ⟨399504674,1,1,1,335,57951,57951⟩,
  ⟨400003832,2,1,2,393,207624,12977⟩,
  ⟨400693985,1,1,1,336,57864,57864⟩,
  ⟨401224090,3,1,3,399,387813,4788⟩,
  ⟨401883294,1,1,1,337,57778,57778⟩,
  ⟨402227168,3,1,3,400,387328,4782⟩,
  ⟨403072603,1,1,1,338,57693,57693⟩,
  ⟨403390643,4,1,4,402,597341,2334⟩,
  ⟨404261911,1,1,1,339,57608,57608⟩,
  ⟨404883899,2,2,1,398,12895,206315⟩,
  ⟨405451219,1,1,1,340,57523,57523⟩,
  ⟨406095561,2,1,2,399,206057,12879⟩,
  ⟨406640527,1,1,1,341,57438,57438⟩,
  ⟨407242558,3,1,3,405,384930,4753⟩,
  ⟨407930499,2,2,1,401,12847,205542⟩,
  ⟨408245637,3,1,3,406,384456,4747⟩,
  ⟨409019140,1,1,1,343,57271,57271⟩,
  ⟨409396511,4,1,4,408,592932,2317⟩,
  ⟨410208447,1,1,1,344,57187,57187⟩,
  ⟨410977090,2,2,1,404,12799,204777⟩,
  ⟨411397752,1,1,1,345,57105,57105⟩,
  ⟨412187288,2,1,2,405,204524,12783⟩,
  ⟨412587057,1,1,1,346,57022,57022⟩,
  ⟨413202576,2,1,2,406,204272,12767⟩,
  ⟨413776362,1,1,1,347,56940,56940⟩,
  ⟨414264105,3,1,3,412,381646,4712⟩,
  ⟨415039198,2,2,1,408,12736,203771⟩,
  ⟨415402378,4,1,4,414,588620,2300⟩,
  ⟨416154971,1,1,1,349,56776,56776⟩,
  ⟨416403357,4,1,4,415,587910,2297⟩,
  ⟨417344275,1,1,1,350,56695,56695⟩,
  ⟨418085769,2,2,1,411,12690,203026⟩,
  ⟨418533578,1,1,1,351,56614,56614⟩,
  ⟨419294300,2,1,2,412,202780,12674⟩,
  ⟨419907204,3,3,1,418,4678,378897⟩,
  ⟨420912183,1,1,1,353,56454,56454⟩,
  ⟨421324873,2,1,2,414,202289,12644⟩,
  ⟨422101485,1,1,1,354,56374,56374⟩,
  ⟨422409223,4,1,4,421,583706,2281⟩,
  ⟨423290787,1,1,1,355,56294,56294⟩,
  ⟨423643141,3,2,3,809,250413,49465⟩,
  ⟨424480088,1,1,1,356,56215,56215⟩,
  ⟨425194403,2,2,1,418,12583,201319⟩,
  ⟨425669388,1,1,1,357,56137,56137⟩,
  ⟨426401308,2,1,2,419,201079,12568⟩,
  ⟨426931852,3,3,1,425,4640,375764⟩,
  ⟨427416595,2,1,2,420,200839,12553⟩,
  ⟨428047989,1,1,1,359,55980,55980⟩,
  ⟨428431882,2,1,2,421,200600,12538⟩,
  ⟨429237289,1,1,1,360,55902,55902⟩,
  ⟨429447169,2,1,2,422,200363,12523⟩,
  ⟨430426588,1,1,1,361,55825,55825⟩,
  ⟨430945903,3,3,1,429,4618,374008⟩,
  ⟨431615886,1,1,1,362,55748,55748⟩,
  ⟨432302995,2,2,1,425,12479,199654⟩,
  ⟨432805185,1,1,1,363,55671,55671⟩,
  ⟨433508315,2,1,2,426,199420,12464⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block6_cover : Covers 394747430 433508314 :=
  chain_sound block6 (by decide +kernel)

def block7 : List Tile := [
  ⟨433994484,1,1,1,364,55594,55594⟩,
  ⟨434523601,2,1,2,427,199186,12450⟩,
  ⟨435183781,1,1,1,365,55518,55518⟩,
  ⟨435538888,2,1,2,428,198953,12435⟩,
  ⟨436373079,1,1,1,366,55442,55442⟩,
  ⟨436966933,3,3,1,435,4586,371419⟩,
  ⟨437569460,2,1,2,430,198490,12406⟩,
  ⟨437970432,3,3,1,436,4581,370993⟩,
  ⟨438751672,1,1,1,368,55291,55291⟩,
  ⟨439411545,2,2,1,432,12377,198030⟩,
  ⟨439977428,3,3,1,438,4570,370145⟩,
  ⟨440615319,2,1,2,433,197801,12363⟩,
  ⟨441130264,1,1,1,370,55142,55142⟩,
  ⟨441630605,2,1,2,434,197573,12349⟩,
  ⟨442319560,1,1,1,371,55067,55067⟩,
  ⟨442645890,2,1,2,435,197346,12335⟩,
  ⟨443508855,1,1,1,372,54993,54993⟩,
  ⟨443991400,3,3,1,442,4549,368467⟩,
  ⟨444698150,1,1,1,373,54919,54919⟩,
  ⟨444994889,3,3,1,443,4544,368051⟩,
  ⟨445887444,1,1,1,374,54846,54846⟩,
  ⟨446520055,2,2,1,439,12278,196445⟩,
  ⟨447076738,1,1,1,375,54773,54773⟩,
  ⟨447722320,2,1,2,440,196221,12264⟩,
  ⟨448266032,1,1,1,376,54700,54700⟩,
  ⟨448737606,2,1,2,441,195999,12250⟩,
  ⟨449455326,1,1,1,377,54627,54627⟩,
  ⟨450012317,3,3,1,448,4519,365991⟩,
  ⟨450768177,2,1,2,443,195556,12223⟩,
  ⟨451377976,3,1,3,449,365583,4514⟩,
  ⟨451833912,1,1,1,379,54483,54483⟩,
  ⟨452613034,2,2,1,445,12195,195116⟩,
  ⟨453023204,1,1,1,380,54411,54411⟩,
  ⟨453814033,2,1,2,446,194897,12182⟩,
  ⟨454387208,3,1,3,452,364368,4499⟩,
  ⟨455401787,1,1,1,382,54269,54269⟩,
  ⟨456033184,3,3,1,454,4489,363564⟩,
  ⟨456675005,2,2,1,449,12141,194245⟩,
  ⟨457036657,3,3,1,455,4484,363165⟩,
  ⟨457780371,1,1,1,384,54127,54127⟩,
  ⟨458399517,3,1,3,456,362766,4479⟩,
  ⟨458969661,1,1,1,385,54057,54057⟩,
  ⟨459721475,2,2,1,452,12100,193599⟩,
  ⟨460158951,1,1,1,386,53987,53987⟩,
  ⟨460921031,2,1,2,453,193385,12087⟩,
  ⟨461408749,3,1,3,459,361579,4464⟩,
  ⟨461936316,2,1,2,454,193172,12074⟩,
  ⟨462537532,1,1,1,388,53847,53847⟩,
  ⟨463057469,3,3,1,461,4455,360794⟩,
  ⟨463783426,2,2,1,456,12047,192748⟩,
  ⟨464417980,3,1,3,462,360403,4450⟩,
  ⟨464982171,2,1,2,457,192537,12034⟩,
  ⟨465421057,3,1,3,463,360014,4445⟩,
  ⟨466105400,1,1,1,391,53640,53640⟩,
  ⟨466829881,2,2,1,459,12008,192117⟩,
  ⟨467427210,3,1,3,465,359238,4436⟩,
  ⟨468483975,1,1,1,393,53504,53504⟩,
  ⟨469078235,3,3,1,467,4426,358468⟩,
  ⟨469876329,2,2,1,462,11969,191493⟩,
  ⟨470862551,1,1,1,395,53368,53368⟩,
  ⟨471439518,3,1,3,469,357703,4417⟩,
  ⟨472089165,2,1,2,464,191079,11943⟩,
  ⟨472458105,4,1,4,471,551855,2156⟩,
  ⟨473241125,1,1,1,397,53234,53234⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block7_cover : Covers 433508314 473241124 :=
  chain_sound block7 (by decide +kernel)

def block8 : List Tile := [
  ⟨473938252,2,2,1,466,11917,190669⟩,
  ⟨474448749,3,1,3,472,356565,4403⟩,
  ⟨475135018,2,1,2,467,190465,11905⟩,
  ⟨475619699,1,1,1,399,53100,53100⟩,
  ⟨476150303,2,1,2,468,190261,11892⟩,
  ⟨476808984,1,1,1,400,53034,53034⟩,
  ⟨477165588,2,1,2,469,190058,11879⟩,
  ⟨477998271,1,1,1,401,52967,52967⟩,
  ⟨478461057,3,1,3,476,355063,4384⟩,
  ⟨479196156,2,1,2,471,189654,11854⟩,
  ⟨479512077,3,3,2,916,46486,235333⟩,
  ⟨480376841,1,1,1,403,52836,52836⟩,
  ⟨481046591,2,2,1,473,11829,189253⟩,
  ⟨481566127,1,1,1,404,52770,52770⟩,
  ⟨482242009,2,1,2,474,189053,11816⟩,
  ⟨482755411,1,1,1,405,52705,52705⟩,
  ⟨483257293,2,1,2,475,188854,11804⟩,
  ⟨483944695,1,1,1,406,52640,52640⟩,
  ⟨484479518,3,1,3,482,352847,4357⟩,
  ⟨485287862,2,1,2,477,188458,11779⟩,
  ⟨486323263,1,1,1,408,52511,52511⟩,
  ⟨486485671,3,1,3,484,352117,4348⟩,
  ⟨487512546,1,1,1,409,52447,52447⟩,
  ⟨488154898,2,2,1,480,11742,187868⟩,
  ⟨488701830,1,1,1,410,52383,52383⟩,
  ⟨489348998,2,1,2,481,187672,11730⟩,
  ⟨489891113,1,1,1,411,52319,52319⟩,
  ⟨490497978,3,1,3,488,350671,4330⟩,
  ⟨491201307,2,2,1,483,11706,187283⟩,
  ⟨491543701,3,3,2,939,45913,232433⟩,
  ⟨492269678,1,1,1,413,52192,52192⟩,
  ⟨492589927,3,3,2,941,45864,232186⟩,
  ⟨493458960,1,1,1,414,52129,52129⟩,
  ⟨494247709,2,2,1,486,11670,186705⟩,
  ⟨494648242,1,1,1,415,52066,52066⟩,
  ⟨495440701,2,1,2,487,186513,11658⟩,
  ⟨495837523,1,1,1,416,52004,52004⟩,
  ⟨496455984,2,1,2,488,186322,11646⟩,
  ⟨497026805,1,1,1,417,51941,51941⟩,
  ⟨497519515,3,1,3,495,348182,4299⟩,
  ⟨498309571,2,2,1,490,11622,185941⟩,
  ⟨498522591,3,1,3,496,347831,4295⟩,
  ⟨499405367,1,1,1,419,51817,51817⟩,
  ⟨499525668,3,1,3,497,347481,4290⟩,
  ⟨500340498,2,2,1,492,11598,185563⟩,
  ⟨500594648,1,1,1,420,51755,51755⟩,
  ⟨501355961,2,2,1,493,11586,185374⟩,
  ⟨501783927,1,1,1,421,51694,51694⟩,
  ⟨502547686,2,1,2,494,185187,11575⟩,
  ⟨503195106,3,3,1,501,4273,346091⟩,
  ⟨504162486,1,1,1,423,51572,51572⟩,
  ⟨504578254,2,1,2,496,184813,11551⟩,
  ⟨505351766,1,1,1,424,51511,51511⟩,
  ⟨505667713,3,3,2,966,45267,229162⟩,
  ⟨506541046,1,1,1,425,51450,51450⟩,
  ⟨506961447,4,4,1,506,2080,532427⟩,
  ⟨507730324,1,1,1,426,51390,51390⟩,
  ⟨508464184,2,2,1,500,11505,184072⟩,
  ⟨508919604,1,1,1,427,51329,51329⟩,
  ⟨509654670,2,1,2,501,183888,11493⟩,
  ⟨510219012,3,3,1,508,4244,343698⟩,
  ⟨510669953,2,1,2,502,183705,11482⟩,
  ⟨511298160,1,1,1,429,51210,51210⟩,
  ⟨511685236,2,1,2,503,183522,11471⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block8_cover : Covers 473241124 511685235 :=
  chain_sound block8 (by decide +kernel)

def block9 : List Tile := [
  ⟨512487438,1,1,1,430,51150,51150⟩,
  ⟨512700520,2,1,2,504,183340,11459⟩,
  ⟨513676715,1,1,1,431,51091,51091⟩,
  ⟨514232650,3,3,1,512,4227,342353⟩,
  ⟨514865993,1,1,1,432,51032,51032⟩,
  ⟨515572380,2,2,1,507,11425,182797⟩,
  ⟨516055270,1,1,1,433,50973,50973⟩,
  ⟨516761652,2,1,2,508,182617,11414⟩,
  ⟨517244547,1,1,1,434,50914,50914⟩,
  ⟨517776934,2,1,2,509,182437,11403⟩,
  ⟨518433825,1,1,1,435,50855,50855⟩,
  ⟨518792217,2,1,2,510,182259,11392⟩,
  ⟨519623101,1,1,1,436,50797,50797⟩,
  ⟨520253078,3,3,1,518,4203,340365⟩,
  ⟨520822784,2,1,2,512,181902,11369⟩,
  ⟨521256479,3,3,1,519,4198,340037⟩,
  ⟨522001653,1,1,1,438,50681,50681⟩,
  ⟨522680549,2,2,1,514,11347,181548⟩,
  ⟨523263279,3,3,1,521,4190,339383⟩,
  ⟨523868632,2,1,2,515,181372,11336⟩,
  ⟨524380205,1,1,1,440,50565,50565⟩,
  ⟨524883915,2,1,2,516,181196,11325⟩,
  ⟨525569480,1,1,1,441,50508,50508⟩,
  ⟨525989707,4,4,1,525,2042,522704⟩,
  ⟨526758755,1,1,1,442,50451,50451⟩,
  ⟨527276867,3,3,1,525,4174,338088⟩,
  ⟨527948030,1,1,1,443,50394,50394⟩,
  ⟨528280262,3,3,1,526,4170,337766⟩,
  ⟨529137305,1,1,1,444,50337,50337⟩,
  ⟨529788693,2,2,1,521,11271,180324⟩,
  ⟨530326578,1,1,1,445,50281,50281⟩,
  ⟨530975610,2,1,2,522,180151,11260⟩,
  ⟨531624111,3,1,3,529,336807,4159⟩,
  ⟨531998523,4,4,1,531,2031,519742⟩,
  ⟨532705127,1,1,1,447,50168,50168⟩,
  ⟨533297223,3,3,1,531,4151,336172⟩,
  ⟨534021458,2,1,2,525,179636,11228⟩,
  ⟨535083674,1,1,1,449,50056,50056⟩,
  ⟨535881367,2,2,1,527,11206,179295⟩,
  ⟨536307387,3,3,1,534,4139,335227⟩,
  ⟨537067305,2,1,2,528,179125,11196⟩,
  ⟨537642569,3,1,3,535,334913,4135⟩,
  ⟨538651493,1,1,1,452,49890,49890⟩,
  ⟨539097869,2,1,2,530,178787,11175⟩,
  ⟨539840766,1,1,1,453,49835,49835⟩,
  ⟨540320929,3,3,1,538,4124,333978⟩,
  ⟨541128434,2,1,2,532,178450,11154⟩,
  ⟨541654873,3,1,3,539,333668,4120⟩,
  ⟨542219311,1,1,1,455,49725,49725⟩,
  ⟨542989465,2,2,1,534,11133,178116⟩,
  ⟨543408583,1,1,1,456,49670,49670⟩,
  ⟨544174281,2,1,2,535,177949,11122⟩,
  ⟨544664101,3,1,3,542,332744,4108⟩,
  ⟨545189563,2,1,2,536,177783,11112⟩,
  ⟨545787126,1,1,1,458,49562,49562⟩,
  ⟨546341215,3,3,1,544,4101,332131⟩,
  ⟨547051226,2,2,1,538,11091,177452⟩,
  ⟨547673329,3,1,3,545,331827,4097⟩,
  ⟨548235409,2,1,2,539,177288,11081⟩,
  ⟨548676405,3,1,3,546,331523,4093⟩,
  ⟨549354940,1,1,1,461,49400,49400⟩,
  ⟨550097540,2,2,1,541,11060,176960⟩,
  ⟨550682557,3,1,3,548,330917,4086⟩,
  ⟨551733480,1,1,1,463,49294,49294⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block9_cover : Covers 511685235 551733479 :=
  chain_sound block9 (by decide +kernel)

def block10 : List Tile := [
  ⟨552361470,3,3,1,550,4078,330315⟩,
  ⟨553143851,2,2,1,544,11030,176471⟩,
  ⟨554112022,1,1,1,465,49187,49187⟩,
  ⟨554694861,3,1,3,552,329716,4071⟩,
  ⟨555342382,2,1,2,546,176148,11010⟩,
  ⟨555697937,3,1,3,553,329418,4067⟩,
  ⟨556490561,1,1,1,467,49082,49082⟩,
  ⟨557205593,2,2,1,548,10990,175826⟩,
  ⟨557704088,3,1,3,555,328824,4060⟩,
  ⟨558388228,2,1,2,549,175666,10980⟩,
  ⟨558869100,1,1,1,469,48977,48977⟩,
  ⟨559403509,2,1,2,550,175506,10970⟩,
  ⟨560058369,1,1,1,470,48925,48925⟩,
  ⟨560713316,3,1,3,558,327938,4049⟩,
  ⟨561434073,2,1,2,552,175188,10950⟩,
  ⟨562436907,1,1,1,472,48821,48821⟩,
  ⟨562777381,3,2,3,1075,217233,42911⟩,
  ⟨563626174,1,1,1,473,48770,48770⟩,
  ⟨564313623,2,2,1,555,10920,174714⟩,
  ⟨564815443,1,1,1,474,48718,48718⟩,
  ⟨565495200,2,1,2,556,174556,10910⟩,
  ⟨566004711,1,1,1,475,48667,48667⟩,
  ⟨566510482,2,1,2,557,174400,10900⟩,
  ⟨567193979,1,1,1,476,48616,48616⟩,
  ⟨567734847,3,1,3,565,325901,4024⟩,
  ⟨568541044,2,1,2,559,174087,10881⟩,
  ⟨569572514,1,1,1,478,48514,48514⟩,
  ⟨570053250,4,4,1,569,1962,502087⟩,
  ⟨570761782,1,1,1,479,48463,48463⟩,
  ⟨571586888,2,1,2,562,173622,10852⟩,
  ⟨572056081,4,4,1,571,1958,501207⟩,
  ⟨572602170,2,1,2,563,173468,10842⟩,
  ⟨573140316,1,1,1,481,48362,48362⟩,
  ⟨573753301,3,1,3,571,324184,4003⟩,
  ⟨574467916,2,2,1,565,10823,173160⟩,
  ⟨575518850,1,1,1,483,48262,48262⟩,
  ⟨575853842,3,2,3,1100,214751,42420⟩,
  ⟨576708116,1,1,1,484,48212,48212⟩,
  ⟨577514195,2,2,1,568,10794,172703⟩,
  ⟨577897382,1,1,1,485,48163,48163⟩,
  ⟨578693857,2,1,2,569,172551,10785⟩,
  ⟨579086648,1,1,1,486,48113,48113⟩,
  ⟨579709139,2,1,2,570,172399,10775⟩,
  ⟨580275914,1,1,1,487,48064,48064⟩,
  ⟨580774832,3,1,3,578,322215,3978⟩,
  ⟨581575896,2,2,1,572,10757,172098⟩,
  ⟨582070169,4,4,1,581,1941,496875⟩,
  ⟨582754982,2,1,2,573,171947,10747⟩,
  ⟨583087087,3,3,2,1114,42153,213397⟩,
  ⟨583843711,1,1,1,490,47916,47916⟩,
  ⟨584622167,2,2,1,575,10728,171648⟩,
  ⟨585074373,4,4,1,584,1936,495597⟩,
  ⟨585800826,2,1,2,576,171499,10719⟩,
  ⟨586475716,3,3,1,584,3958,320555⟩,
  ⟨587411506,1,1,1,493,47770,47770⟩,
  ⟨587831387,2,1,2,578,171202,10701⟩,
  ⟨588600770,1,1,1,494,47722,47722⟩,
  ⟨589079965,4,4,1,588,1930,493908⟩,
  ⟨589861950,2,1,2,580,170907,10682⟩,
  ⟨590489100,3,3,1,588,3944,319463⟩,
  ⟨590979298,1,1,1,496,47626,47626⟩,
  ⟨591730119,2,2,1,582,10664,170613⟩,
  ⟨592168563,1,1,1,497,47578,47578⟩,
  ⟨592907792,2,1,2,583,170466,10655⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block10_cover : Covers 551733479 592907791 :=
  chain_sound block10 (by decide +kernel)

def block11 : List Tile := [
  ⟨593499131,3,3,1,591,3934,318651⟩,
  ⟨594547091,1,1,1,499,47482,47482⟩,
  ⟨594938354,2,1,2,585,170175,10636⟩,
  ⟨595736354,1,1,1,500,47435,47435⟩,
  ⟨596089707,4,4,1,595,1918,490994⟩,
  ⟨596925618,1,1,1,501,47387,47387⟩,
  ⟨597512497,3,3,1,595,3921,317578⟩,
  ⟨598114881,1,1,1,502,47340,47340⟩,
  ⟨598838053,2,2,1,589,10600,169596⟩,
  ⟨599519175,3,3,1,597,3915,317046⟩,
  ⟨600493407,1,1,1,504,47246,47246⟩,
  ⟨601030039,2,1,2,591,169309,10582⟩,
  ⟨601682670,1,1,1,505,47199,47199⟩,
  ⟨602098018,4,4,1,601,1909,488537⟩,
  ⟨602899721,2,2,1,593,10564,169023⟩,
  ⟨603532524,3,3,1,601,3902,315989⟩,
  ⟨604075880,2,1,2,594,168881,10556⟩,
  ⟨604535859,3,3,1,602,3898,315727⟩,
  ⟨605250457,1,1,1,508,47060,47060⟩,
  ⟨605945968,2,2,1,596,10538,168597⟩,
  ⟨606542529,3,3,1,604,3892,315203⟩,
  ⟨607121722,2,1,2,597,168456,10529⟩,
  ⟨607628982,1,1,1,510,46967,46967⟩,
  ⟨608137003,2,1,2,598,168315,10520⟩,
  ⟨608818244,1,1,1,511,46921,46921⟩,
  ⟨609152283,2,1,2,599,168174,10511⟩,
  ⟨610007505,1,1,1,512,46875,46875⟩,
  ⟨610555859,3,3,1,608,3879,314165⟩,
  ⟨611196766,1,1,1,513,46830,46830⟩,
  ⟨611870174,3,1,3,609,313907,3876⟩,
  ⟨612386028,1,1,1,514,46784,46784⟩,
  ⟨613213405,2,1,2,603,167616,10476⟩,
  ⟨613876324,3,1,3,611,313393,3870⟩,
  ⟨614764550,1,1,1,516,46693,46693⟩,
  ⟨615243966,2,1,2,605,167338,10459⟩,
  ⟨615953811,1,1,1,517,46648,46648⟩,
  ⟨616575836,3,3,1,614,3860,312626⟩,
  ⟨617274526,2,1,2,607,167062,10442⟩,
  ⟨618332332,1,1,1,519,46558,46558⟩,
  ⟨619146336,2,2,1,609,10425,166788⟩,
  ⟨619601724,4,1,4,618,481771,1882⟩,
  ⟨620320367,2,1,2,610,166651,10416⟩,
  ⟨620897852,3,1,3,618,311613,3848⟩,
  ⟨621900113,1,1,1,522,46424,46424⟩,
  ⟨622350928,2,1,2,612,166379,10399⟩,
  ⟨623089372,1,1,1,523,46380,46380⟩,
  ⟨623605631,4,1,4,622,480220,1876⟩,
  ⟨624381488,2,1,2,614,166107,10382⟩,
  ⟨624910154,3,1,3,622,310609,3835⟩,
  ⟨625467891,1,1,1,525,46292,46292⟩,
  ⟨626254202,2,2,1,616,10365,165837⟩,
  ⟨626916304,3,1,3,624,310111,3829⟩,
  ⟨627846410,1,1,1,527,46204,46204⟩,
  ⟨628442608,2,1,2,618,165569,10349⟩,
  ⟨629035670,1,1,1,528,46160,46160⟩,
  ⟨629619043,3,3,1,627,3820,309368⟩,
  ⟨630315832,2,2,1,620,10332,165302⟩,
  ⟨630928605,3,1,3,628,309122,3817⟩,
  ⟨631488448,2,1,2,621,165169,10324⟩,
  ⟨631931680,3,1,3,629,308876,3814⟩,
  ⟨632603447,1,1,1,531,46029,46029⟩,
  ⟨633362052,2,2,1,623,10307,164903⟩,
  ⟨633937831,3,1,3,631,308386,3808⟩,
  ⟨634981963,1,1,1,533,45943,45943⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block11_cover : Covers 592907791 634981962 :=
  chain_sound block11 (by decide +kernel)

def block12 : List Tile := [
  ⟨635638950,3,3,1,633,3802,307899⟩,
  ⟨636408268,2,2,1,626,10282,164508⟩,
  ⟨637360480,1,1,1,535,45857,45857⟩,
  ⟨637950132,3,1,3,635,307413,3796⟩,
  ⟨638595408,2,1,2,628,164245,10266⟩,
  ⟨638953207,3,1,3,636,307171,3793⟩,
  ⟨639738996,1,1,1,537,45771,45771⟩,
  ⟨640469885,2,2,1,630,10250,163985⟩,
  ⟨640959358,3,1,3,638,306690,3787⟩,
  ⟨641641249,2,1,2,631,163855,10241⟩,
  ⟨642152526,4,4,1,641,1848,473049⟩,
  ⟨642662150,3,3,1,640,3781,306210⟩,
  ⟨643306769,1,1,1,540,45644,45644⟩,
  ⟨643968583,3,1,3,641,305971,3778⟩,
  ⟨644687088,2,1,2,634,163466,10217⟩,
  ⟨645685283,1,1,1,542,45560,45560⟩,
  ⟨646157897,4,4,1,645,1843,471580⟩,
  ⟨646874540,1,1,1,543,45518,45518⟩,
  ⟨647577704,2,2,1,637,10193,163081⟩,
  ⟨648063797,1,1,1,544,45476,45476⟩,
  ⟨648748207,2,1,2,638,162953,10185⟩,
  ⟨649253054,1,1,1,545,45434,45434⟩,
  ⟨649763486,2,1,2,639,162826,10177⟩,
  ⟨650442310,1,1,1,546,45393,45393⟩,
  ⟨650990110,3,1,3,648,304314,3757⟩,
  ⟨651794046,2,1,2,641,162571,10161⟩,
  ⟨652820823,1,1,1,548,45310,45310⟩,
  ⟨653181704,3,3,2,1248,39826,201615⟩,
  ⟨654010080,1,1,1,549,45268,45268⟩,
  ⟨654839885,2,1,2,644,162192,10137⟩,
  ⟨655199336,1,1,1,550,45227,45227⟩,
  ⟨655855164,2,1,2,645,162067,10130⟩,
  ⟨656388591,1,1,1,551,45186,45186⟩,
  ⟨657008561,3,1,3,654,302915,3740⟩,
  ⟨657731704,2,2,1,647,10114,161816⟩,
  ⟨658767103,1,1,1,553,45104,45104⟩,
  ⟨659175260,4,4,1,658,1824,466898⟩,
  ⟨659956358,1,1,1,554,45064,45064⟩,
  ⟨660777899,2,2,1,650,10091,161442⟩,
  ⟨661177919,4,4,1,660,1822,466190⟩,
  ⟨661946841,2,1,2,651,161318,10083⟩,
  ⟨662334868,1,1,1,556,44983,44983⟩,
  ⟨663027011,3,1,3,660,301535,3723⟩,
  ⟨663824090,2,2,1,653,10067,161071⟩,
  ⟨664713379,1,1,1,558,44902,44902⟩,
  ⟨665183227,4,4,1,664,1816,464784⟩,
  ⟨666007959,2,1,2,655,160825,10052⟩,
  ⟨666342737,3,2,3,1273,199626,39433⟩,
  ⟨667091888,1,1,1,560,44822,44822⟩,
  ⟨667885675,2,2,1,657,10037,160580⟩,
  ⟨668281143,1,1,1,561,44782,44782⟩,
  ⟨669053797,2,1,2,658,160458,10029⟩,
  ⟨669751382,3,3,1,667,3704,299948⟩,
  ⟨670659652,1,1,1,563,44702,44702⟩,
  ⟨671191166,4,4,1,670,1808,462698⟩,
  ⟨671947256,2,2,1,661,10006,160093⟩,
  ⟨672192487,4,4,1,671,1807,462353⟩,
  ⟨673038161,1,1,1,565,44623,44623⟩,
  ⟨673193806,4,4,1,672,1805,462009⟩,
  ⟨674227415,1,1,1,566,44583,44583⟩,
  ⟨674993438,2,2,1,664,9984,159731⟩,
  ⟨675416669,1,1,1,567,44544,44544⟩,
  ⟨676160752,2,1,2,665,159611,9976⟩,
  ⟨676774453,3,3,1,674,3684,298387⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block12_cover : Covers 634981962 676774452 :=
  chain_sound block12 (by decide +kernel)

def block13 : List Tile := [
  ⟨677795176,1,1,1,569,44466,44466⟩,
  ⟨678200392,4,4,1,677,1799,460300⟩,
  ⟨678984429,1,1,1,570,44427,44427⟩,
  ⟨679336163,3,3,2,1298,39051,197694⟩,
  ⟨680173683,1,1,1,571,44388,44388⟩,
  ⟨680787627,3,3,1,678,3673,297505⟩,
  ⟨681362936,1,1,1,572,44349,44349⟩,
  ⟨682101187,2,2,1,671,9931,158896⟩,
  ⟨682794210,3,3,1,680,3668,297067⟩,
  ⟨683741442,1,1,1,574,44272,44272⟩,
  ⟨684282984,2,1,2,673,158659,9917⟩,
  ⟨684930696,1,1,1,575,44233,44233⟩,
  ⟨685298264,2,1,2,674,158542,9909⟩,
  ⟨686119948,1,1,1,576,44195,44195⟩,
  ⟨686807371,3,3,1,684,3657,296198⟩,
  ⟨687328821,2,1,2,676,158307,9895⟩,
  ⟨687810661,3,3,1,685,3655,295981⟩,
  ⟨688498454,1,1,1,578,44118,44118⟩,
  ⟨689208924,2,2,1,678,9880,158073⟩,
  ⟨689817238,3,3,1,687,3649,295550⟩,
  ⟨690876958,1,1,1,580,44042,44042⟩,
  ⟨691389937,2,1,2,680,157841,9866⟩,
  ⟨692066211,1,1,1,581,44004,44004⟩,
  ⟨692413349,3,3,2,1323,38680,195817⟩,
  ⟨693255463,1,1,1,582,43966,43966⟩,
  ⟨693830386,3,3,1,691,3639,294693⟩,
  ⟨694444714,1,1,1,583,43929,43929⟩,
  ⟨695125410,3,1,3,692,294480,3636⟩,
  ⟨695633966,1,1,1,584,43891,43891⟩,
  ⟨696466333,2,1,2,685,157263,9829⟩,
  ⟨697131559,3,1,3,694,294056,3631⟩,
  ⟨698012470,1,1,1,586,43816,43816⟩,
  ⟨698496890,2,1,2,687,157034,9815⟩,
  ⟨699201721,1,1,1,587,43779,43779⟩,
  ⟨699850095,3,3,1,697,3623,293422⟩,
  ⟨700527448,2,1,2,689,156806,9801⟩,
  ⟨701580224,1,1,1,589,43704,43704⟩,
  ⟨702408971,2,2,1,691,9787,156579⟩,
  ⟨702859942,3,3,1,700,3615,292793⟩,
  ⟨703573284,2,1,2,692,156466,9780⟩,
  ⟨704153083,3,1,3,701,292584,3613⟩,
  ⟨705147978,1,1,1,592,43593,43593⟩,
  ⟨705685704,4,1,4,704,451387,1764⟩,
  ⟨706470516,2,2,1,695,9758,156128⟩,
  ⟨707526479,1,1,1,594,43520,43520⟩,
  ⟨708165383,3,1,3,705,291753,3602⟩,
  ⟨708715730,1,1,1,595,43483,43483⟩,
  ⟨709516671,2,2,1,698,9737,155792⟩,
  ⟨710171532,3,1,3,707,291340,3597⟩,
  ⟨711094231,1,1,1,597,43410,43410⟩,
  ⟨711695513,2,1,2,700,155569,9724⟩,
  ⟨712283481,1,1,1,598,43374,43374⟩,
  ⟨712892740,3,3,1,710,3590,290724⟩,
  ⟨713726071,2,1,2,702,155348,9710⟩,
  ⟨714661981,1,1,1,600,43302,43302⟩,
  ⟨715186905,3,1,3,712,290315,3585⟩,
  ⟨715851230,1,1,1,601,43266,43266⟩,
  ⟨716624359,2,2,1,705,9689,155017⟩,
  ⟨717193055,3,1,3,714,289908,3580⟩,
  ⟨718229730,1,1,1,603,43194,43194⟩,
  ⟨718912398,3,3,1,716,3575,289503⟩,
  ⟨719670508,2,2,1,708,9668,154688⟩,
  ⟨720608230,1,1,1,605,43122,43122⟩,
  ⟨721205354,3,1,3,718,289099,3570⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block13_cover : Covers 676774452 721205353 :=
  chain_sound block13 (by decide +kernel)

def block14 : List Tile := [
  ⟨721848299,2,1,2,710,154470,9655⟩,
  ⟨722257578,4,4,1,721,1743,446034⟩,
  ⟨722986729,1,1,1,607,43051,43051⟩,
  ⟨723732036,2,2,1,712,9641,154253⟩,
  ⟨724260147,4,4,1,723,1740,445416⟩,
  ⟨724932040,3,3,1,722,3560,288298⟩,
  ⟨725762799,2,2,1,714,9628,154037⟩,
  ⟨726554476,1,1,1,610,42945,42945⟩,
  ⟨727223802,3,1,3,724,287899,3555⟩,
  ⟨727939970,2,1,2,716,153821,9614⟩,
  ⟨728932974,1,1,1,612,42875,42875⟩,
  ⟨729266556,4,4,1,728,1734,443884⟩,
  ⟨730122222,1,1,1,613,42840,42840⟩,
  ⟨730839702,2,2,1,719,9594,153500⟩,
  ⟨731311471,1,1,1,614,42805,42805⟩,
  ⟨732001083,2,1,2,720,153393,9588⟩,
  ⟨732500720,1,1,1,615,42770,42770⟩,
  ⟨733016362,2,1,2,721,153287,9581⟩,
  ⟨733689968,1,1,1,616,42736,42736⟩,
  ⟨734245325,3,1,3,731,286517,3538⟩,
  ⟨735046918,2,1,2,723,153075,9568⟩,
  ⟨736068464,1,1,1,618,42667,42667⟩,
  ⟨736432198,3,2,3,1407,189882,37508⟩,
  ⟨737257713,1,1,1,619,42632,42632⟩,
  ⟨738092753,2,1,2,726,152758,9548⟩,
  ⟨738446960,1,1,1,620,42598,42598⟩,
  ⟨739108032,2,1,2,727,152653,9541⟩,
  ⟨739636209,1,1,1,621,42563,42563⟩,
  ⟨740263773,3,1,3,737,285349,3523⟩,
  ⟨740993490,2,2,1,729,9528,152444⟩,
  ⟨742014704,1,1,1,623,42495,42495⟩,
  ⟨742283148,4,4,1,741,1719,439973⟩,
  ⟨743203951,1,1,1,624,42461,42461⟩,
  ⟨744039622,2,2,1,732,9509,152131⟩,
  ⟨744393199,1,1,1,625,42427,42427⟩,
  ⟨745199701,2,1,2,733,152027,9502⟩,
  ⟨745724758,4,1,4,744,439085,1716⟩,
  ⟨746771694,1,1,1,627,42359,42359⟩,
  ⟨747289502,4,4,1,746,1713,438496⟩,
  ⟨748101129,2,2,1,736,9483,151717⟩,
  ⟨749150188,1,1,1,629,42292,42292⟩,
  ⟨749508574,3,2,3,1432,188217,37179⟩,
  ⟨750339436,1,1,1,630,42258,42258⟩,
  ⟨751147257,2,2,1,739,9464,151409⟩,
  ⟨751528682,1,1,1,631,42225,42225⟩,
  ⟨752306648,2,1,2,740,151306,9457⟩,
  ⟨752731592,4,1,4,751,437034,1708⟩,
  ⟨753321926,2,1,2,741,151204,9451⟩,
  ⟨754026774,3,3,1,751,3490,282676⟩,
  ⟨755096422,1,1,1,634,42125,42125⟩,
  ⟨755352482,2,1,2,743,151001,9438⟩,
  ⟨756285669,1,1,1,635,42092,42092⟩,
  ⟨756735497,4,1,4,755,435875,1703⟩,
  ⟨757474916,1,1,1,636,42058,42058⟩,
  ⟨758254881,2,2,1,746,9419,150697⟩,
  ⟨758737449,4,1,4,757,435299,1701⟩,
  ⟨759413594,2,1,2,747,150596,9413⟩,
  ⟨760046333,3,3,1,757,3476,281554⟩,
  ⟨761042654,1,1,1,639,41960,41960⟩,
  ⟨761444150,2,1,2,749,150395,9400⟩,
  ⟨762231900,1,1,1,640,41927,41927⟩,
  ⟨762741355,4,1,4,761,434153,1696⟩,
  ⟨763474706,2,1,2,751,150194,9388⟩,
  ⟨764059365,3,3,1,761,3467,280813⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block14_cover : Covers 721205353 764059364 :=
  chain_sound block14 (by decide +kernel)

def block15 : List Tile := [
  ⟨764610393,1,1,1,642,41861,41861⟩,
  ⟨765362495,2,2,1,753,9375,149995⟩,
  ⟨766065879,3,3,1,763,3463,280445⟩,
  ⟨766988885,1,1,1,644,41796,41796⟩,
  ⟨767535817,2,1,2,755,149796,9363⟩,
  ⟨768178130,1,1,1,645,41764,41764⟩,
  ⟨768551095,2,1,2,756,149697,9357⟩,
  ⟨769367375,1,1,1,646,41732,41732⟩,
  ⟨770078903,3,3,1,767,3454,279712⟩,
  ⟨770581651,2,1,2,758,149499,9344⟩,
  ⟨771082158,3,3,1,768,3451,279530⟩,
  ⟨771745866,1,1,1,648,41667,41667⟩,
  ⟨772470099,2,2,1,760,9332,149302⟩,
  ⟨773088666,3,3,1,770,3447,279167⟩,
  ⟨774124357,1,1,1,650,41603,41603⟩,
  ⟨774642762,2,1,2,762,149106,9320⟩,
  ⟨775313602,1,1,1,651,41571,41571⟩,
  ⟨775754046,4,1,4,774,430492,1682⟩,
  ⟨776531583,2,2,1,764,9307,148911⟩,
  ⟨777101679,3,3,1,774,3438,278445⟩,
  ⟨777692092,1,1,1,653,41507,41507⟩,
  ⟨778380606,3,1,3,775,278265,3436⟩,
  ⟨778881336,1,1,1,654,41476,41476⟩,
  ⟨779719152,2,1,2,767,148619,9289⟩,
  ⟨780386755,3,1,3,777,277907,3431⟩,
  ⟨781259827,1,1,1,656,41412,41412⟩,
  ⟨781759902,4,1,4,780,428833,1676⟩,
  ⟨782449071,1,1,1,657,41381,41381⟩,
  ⟨783121189,3,3,1,780,3425,277372⟩,
  ⟨783780262,2,1,2,771,148233,9265⟩,
  ⟨784827560,1,1,1,659,41318,41318⟩,
  ⟨785669909,2,2,1,773,9253,148042⟩,
  ⟨786130940,3,3,1,783,3418,276840⟩,
  ⟨787206049,1,1,1,661,41255,41255⟩,
  ⟨787841373,2,1,2,775,147850,9241⟩,
  ⟨788411350,3,1,3,785,276487,3414⟩,
  ⟨788856651,2,1,2,776,147755,9235⟩,
  ⟨789584537,1,1,1,663,41193,41193⟩,
  ⟨790143936,3,3,1,787,3410,276135⟩,
  ⟨790887206,2,1,2,778,147565,9223⟩,
  ⟨791963025,1,1,1,665,41131,41131⟩,
  ⟨792777487,2,2,1,780,9211,147376⟩,
  ⟨793426722,3,1,3,790,275611,3403⟩,
  ⟨794341513,1,1,1,667,41069,41069⟩,
  ⟨794948316,2,1,2,782,147187,9200⟩,
  ⟨795530756,1,1,1,668,41039,41039⟩,
  ⟨796163418,3,3,1,793,3397,275089⟩,
  ⟨796978871,2,1,2,784,146999,9188⟩,
  ⟨797909244,1,1,1,670,40977,40977⟩,
  ⟨798442094,3,1,3,795,274743,3392⟩,
  ⟨799098486,1,1,1,671,40947,40947⟩,
  ⟨799885055,2,2,1,787,9170,146719⟩,
  ⟨800448243,3,1,3,797,274398,3388⟩,
  ⟨801476973,1,1,1,673,40886,40886⟩,
  ⟨802182890,3,3,1,799,3384,274054⟩,
  ⟨802931153,2,2,1,790,9153,146440⟩,
  ⟨803855460,1,1,1,675,40825,40825⟩,
  ⟨804460540,3,1,3,801,273712,3380⟩,
  ⟨805101092,2,1,2,792,146255,9141⟩,
  ⟨805475416,3,2,3,1539,181556,35863⟩,
  ⟨806233945,1,1,1,677,40765,40765⟩,
  ⟨806992614,2,2,1,794,9130,146071⟩,
  ⟨807469764,3,1,3,804,273201,3373⟩,
  ⟨808146924,2,1,2,795,145979,9124⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block15_cover : Covers 764059364 808146923 :=
  chain_sound block15 (by decide +kernel)

def block16 : List Tile := [
  ⟨808612431,1,1,1,679,40705,40705⟩,
  ⟨809205592,3,3,1,806,3369,272861⟩,
  ⟨810038709,2,2,1,797,9113,145795⟩,
  ⟨810990917,1,1,1,681,40645,40645⟩,
  ⟨811482061,3,1,3,808,272523,3365⟩,
  ⟨812208033,2,1,2,799,145613,9101⟩,
  ⟨812485135,3,1,3,809,272355,3363⟩,
  ⟨813369401,1,1,1,683,40586,40586⟩,
  ⟨814100165,2,2,1,801,9090,145431⟩,
  ⟨814558644,1,1,1,684,40556,40556⟩,
  ⟨815253865,2,1,2,802,145340,9084⟩,
  ⟨815793093,4,1,4,814,419781,1640⟩,
  ⟨816497432,3,1,3,813,271684,3355⟩,
  ⟨817284420,2,1,2,804,145159,9073⟩,
  ⟨818126371,1,1,1,687,40467,40467⟩,
  ⟨818503580,3,1,3,815,271351,3351⟩,
  ⟨819315613,1,1,1,688,40438,40438⟩,
  ⟨819796998,4,1,4,818,418754,1636⟩,
  ⟨820509730,3,1,3,817,271018,3346⟩,
  ⟨821345530,2,1,2,808,144800,9050⟩,
  ⟨821798950,4,1,4,820,418243,1634⟩,
  ⟨822883339,1,1,1,691,40350,40350⟩,
  ⟨823518952,3,1,3,820,270522,3340⟩,
  ⟨824253793,2,2,1,811,9034,144532⟩,
  ⟨825261822,1,1,1,693,40292,40292⟩,
  ⟨825802854,4,1,4,824,417226,1630⟩,
  ⟨826528175,3,1,3,823,270029,3334⟩,
  ⟨827299879,2,2,1,814,9017,144265⟩,
  ⟨827804807,4,1,4,826,416721,1628⟩,
  ⟨828829547,1,1,1,696,40205,40205⟩,
  ⟨829537398,3,1,3,826,269538,3328⟩,
  ⟨830345963,2,2,1,817,9000,144000⟩,
  ⟨831208030,1,1,1,698,40147,40147⟩,
  ⟨831553126,3,3,2,1589,35295,178677⟩,
  ⟨832397271,1,1,1,699,40118,40118⟩,
  ⟨832809687,4,1,4,831,415465,1623⟩,
  ⟨833586512,1,1,1,700,40090,40090⟩,
  ⟨834407406,2,2,1,821,8979,143649⟩,
  ⟨834811640,4,1,4,833,414966,1621⟩,
  ⟨835559410,2,1,2,822,143561,8973⟩,
  ⟨835964994,1,1,1,702,40033,40033⟩,
  ⟨836574687,2,1,2,823,143474,8968⟩,
  ⟨837296248,3,3,1,834,3312,268242⟩,
  ⟨838343476,1,1,1,704,39976,39976⟩,
  ⟨838815543,4,1,4,837,413973,1618⟩,
  ⟨839620519,2,1,2,826,143213,8951⟩,
  ⟨840305947,3,3,1,837,3306,267761⟩,
  ⟨840817496,4,1,4,839,413480,1616⟩,
  ⟨841911198,1,1,1,707,39891,39891⟩,
  ⟨842666350,2,1,2,829,142954,8935⟩,
  ⟨843315644,3,3,1,840,3300,267282⟩,
  ⟨844289680,1,1,1,709,39834,39834⟩,
  ⟨844821400,4,1,4,843,412498,1612⟩,
  ⟨845576361,2,2,1,832,8919,142696⟩,
  ⟨846668161,1,1,1,711,39778,39778⟩,
  ⟨847328569,3,3,1,844,3292,266648⟩,
  ⟨847857402,1,1,1,712,39750,39750⟩,
  ⟨848622437,2,2,1,835,8903,142439⟩,
  ⟨849335029,3,3,1,846,3289,266333⟩,
  ⟨850235881,1,1,1,714,39695,39695⟩,
  ⟨850788566,2,1,2,837,142269,8892⟩,
  ⟨851425122,1,1,1,715,39667,39667⟩,
  ⟨851828233,4,1,4,850,410796,1605⟩,
  ⟨852683868,2,2,1,839,8882,142099⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block16_cover : Covers 808146923 852683867 :=
  chain_sound block16 (by decide +kernel)

def block17 : List Tile := [
  ⟨853347948,3,3,1,850,3281,265705⟩,
  ⟨853834397,2,1,2,840,142015,8876⟩,
  ⟨854422292,4,4,1,853,1602,410073⟩,
  ⟨854992842,1,1,1,718,39584,39584⟩,
  ⟨855729940,2,2,1,842,8866,141846⟩,
  ⟨856357633,3,3,1,853,3275,265238⟩,
  ⟨857371321,1,1,1,720,39529,39529⟩,
  ⟨857895505,2,1,2,844,141678,8855⟩,
  ⟨858626550,3,1,3,855,264927,3271⟩,
  ⟨858910782,2,1,2,845,141594,8850⟩,
  ⟨859749801,1,1,1,722,39474,39474⟩,
  ⟨860370544,3,3,1,857,3267,264618⟩,
  ⟨860941335,2,1,2,847,141427,8840⟩,
  ⟨861635772,3,1,3,858,264464,3265⟩,
  ⟨862128279,1,1,1,724,39420,39420⟩,
  ⟨862971889,2,1,2,849,141260,8829⟩,
  ⟨863641920,3,1,3,860,264156,3262⟩,
  ⟨864506759,1,1,1,726,39365,39365⟩,
  ⟨865002443,2,1,2,851,141094,8819⟩,
  ⟨865695998,1,1,1,727,39338,39338⟩,
  ⟨866389903,3,3,1,863,3256,263696⟩,
  ⟨867032997,2,1,2,853,140928,8808⟩,
  ⟨868074477,1,1,1,729,39284,39284⟩,
  ⟨868929569,2,2,1,855,8798,140764⟩,
  ⟨869660365,3,1,3,866,263239,3250⟩,
  ⟨870452955,1,1,1,731,39230,39230⟩,
  ⟨871094104,2,1,2,857,140599,8788⟩,
  ⟨871666513,3,1,3,868,262936,3247⟩,
  ⟨872109380,2,1,2,858,140517,8783⟩,
  ⟨872831432,1,1,1,733,39177,39177⟩,
  ⟨873412474,3,3,1,870,3243,262633⟩,
  ⟨874139934,2,1,2,860,140354,8773⟩,
  ⟨875209910,1,1,1,735,39124,39124⟩,
  ⟨876037052,2,2,1,862,8762,140191⟩,
  ⟨876681884,3,1,3,873,262182,3237⟩,
  ⟨877588388,1,1,1,737,39070,39070⟩,
  ⟨878201041,2,1,2,864,140029,8752⟩,
  ⟨878777626,1,1,1,738,39044,39044⟩,
  ⟨879431812,3,3,1,876,3232,261732⟩,
  ⟨880231595,2,1,2,866,139867,8742⟩,
  ⟨881156103,1,1,1,740,38991,38991⟩,
  ⟨881697254,3,1,3,878,261434,3228⟩,
  ⟨882345341,1,1,1,741,38965,38965⟩,
  ⟨883144528,2,2,1,869,8727,139625⟩,
  ⟨883703403,3,1,3,880,261137,3224⟩,
  ⟨884723819,1,1,1,743,38912,38912⟩,
  ⟨885451139,3,3,1,882,3221,260841⟩,
  ⟨886190586,2,2,1,872,8712,139385⟩,
  ⟨887102295,1,1,1,745,38860,38860⟩,
  ⟨887715699,3,1,3,884,260545,3217⟩,
  ⟨888353808,2,1,2,874,139225,8702⟩,
  ⟨888864347,4,1,4,887,402136,1571⟩,
  ⟨889480771,1,1,1,747,38808,38808⟩,
  ⟨890251996,2,2,1,876,8692,139066⟩,
  ⟨890724920,3,1,3,887,260104,3212⟩,
  ⟨891399638,2,1,2,877,138987,8687⟩,
  ⟨891867274,4,1,4,890,401458,1569⟩,
  ⟨892473676,3,3,1,889,3208,259812⟩,
  ⟨893298052,2,2,1,879,8677,138829⟩,
  ⟨894237722,1,1,1,751,38705,38705⟩,
  ⟨894737217,3,1,3,891,259520,3204⟩,
  ⟨895460745,2,1,2,881,138671,8667⟩,
  ⟨895871179,4,1,4,894,400559,1565⟩,
  ⟨896616198,1,1,1,753,38653,38653⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block17_cover : Covers 852683867 896616197 :=
  chain_sound block17 (by decide +kernel)

def block18 : List Tile := [
  ⟨897359458,2,2,1,883,8658,138514⟩,
  ⟨897873131,4,1,4,896,400112,1563⟩,
  ⟨898506574,2,1,2,884,138435,8653⟩,
  ⟨898994673,1,1,1,755,38602,38602⟩,
  ⟨899521850,2,1,2,885,138357,8648⟩,
  ⟨900183911,1,1,1,756,38576,38576⟩,
  ⟨900755661,3,1,3,897,258651,3194⟩,
  ⟨901552404,2,1,2,887,138201,8638⟩,
  ⟨902562386,1,1,1,758,38525,38525⟩,
  ⟨902878011,4,1,4,901,399000,1559⟩,
  ⟨903751622,1,1,1,759,38500,38500⟩,
  ⟨904598234,2,1,2,890,137968,8623⟩,
  ⟨904940859,1,1,1,760,38475,38475⟩,
  ⟨905613509,2,1,2,891,137891,8619⟩,
  ⟨906130097,1,1,1,761,38449,38449⟩,
  ⟨906774105,3,1,3,903,257790,3183⟩,
  ⟨907512964,2,2,1,893,8609,137736⟩,
  ⟨908508571,1,1,1,763,38399,38399⟩,
  ⟨908883867,4,1,4,907,397678,1554⟩,
  ⟨909697808,1,1,1,764,38374,38374⟩,
  ⟨910559013,2,2,1,896,8595,137505⟩,
  ⟨910887045,1,1,1,765,38349,38349⟩,
  ⟨911705168,2,1,2,897,137429,8590⟩,
  ⟨912106768,3,3,2,1743,33699,170601⟩,
  ⟨912792549,3,1,3,909,256938,3173⟩,
  ⟨913605060,2,2,1,899,8580,137276⟩,
  ⟨914454755,1,1,1,768,38274,38274⟩,
  ⟨914889723,4,1,4,913,396369,1549⟩,
  ⟨915643992,1,1,1,769,38249,38249⟩,
  ⟨915890699,4,1,4,914,396152,1548⟩,
  ⟨916833229,1,1,1,770,38224,38224⟩,
  ⟨917666456,2,2,1,903,8561,136971⟩,
  ⟨918022466,1,1,1,771,38199,38199⟩,
  ⟨918812104,2,1,2,904,136895,8556⟩,
  ⟨919211703,1,1,1,772,38174,38174⟩,
  ⟨919827380,2,1,2,905,136820,8552⟩,
  ⟨920563709,3,3,1,917,3159,255814⟩,
  ⟨921590175,1,1,1,774,38125,38125⟩,
  ⟨921896555,4,1,4,920,394858,1543⟩,
  ⟨922779411,1,1,1,775,38101,38101⟩,
  ⟨923162490,3,2,3,1764,169583,33498⟩,
  ⟨923968648,1,1,1,776,38076,38076⟩,
  ⟨924773894,2,2,1,910,8528,136443⟩,
  ⟨925183605,3,3,2,1768,33460,169391⟩,
  ⟨925919038,2,1,2,911,136369,8524⟩,
  ⟨926582977,3,3,1,923,3148,254982⟩,
  ⟨927536356,1,1,1,779,38003,38003⟩,
  ⟨927949591,2,1,2,913,136219,8514⟩,
  ⟨928725593,1,1,1,780,37978,37978⟩,
  ⟨928964867,2,1,2,914,136145,8510⟩,
  ⟨929914828,1,1,1,781,37954,37954⟩,
  ⟨930595819,3,3,1,927,3142,254431⟩,
  ⟨931104064,1,1,1,782,37930,37930⟩,
  ⟨931881324,2,2,1,917,8496,135922⟩,
  ⟨932602238,3,3,1,929,3138,254157⟩,
  ⟨933482536,1,1,1,784,37881,37881⟩,
  ⟨934041249,2,1,2,919,135774,8486⟩,
  ⟨934671772,1,1,1,785,37857,37857⟩,
  ⟨935056525,2,1,2,920,135700,8482⟩,
  ⟨935861008,1,1,1,786,37833,37833⟩,
  ⟨936238818,3,2,3,1789,168394,33263⟩,
  ⟨937087077,2,1,2,922,135553,8473⟩,
  ⟨937618282,3,3,1,934,3130,253476⟩,
  ⟨938239479,1,1,1,788,37785,37785⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block18_cover : Covers 896616197 938239478 :=
  chain_sound block18 (by decide +kernel)

def block19 : List Tile := [
  ⟨938988749,2,2,1,924,8463,135406⟩,
  ⟨939624699,3,3,1,936,3126,253205⟩,
  ⟨940617950,1,1,1,790,37737,37737⟩,
  ⟨941148183,2,1,2,926,135260,8454⟩,
  ⟨941881694,3,1,3,938,252935,3123⟩,
  ⟨942163458,2,1,2,927,135187,8450⟩,
  ⟨942996422,1,1,1,792,37689,37689⟩,
  ⟨943637529,3,3,1,940,3120,252665⟩,
  ⟨944194011,2,1,2,929,135041,8441⟩,
  ⟨944890915,3,1,3,941,252531,3118⟩,
  ⟨945374892,1,1,1,794,37642,37642⟩,
  ⟨946224564,2,1,2,931,134896,8431⟩,
  ⟨946897063,3,1,3,943,252263,3115⟩,
  ⟨947753362,1,1,1,796,37595,37595⟩,
  ⟨948255116,2,1,2,933,134751,8422⟩,
  ⟨948942598,1,1,1,797,37571,37571⟩,
  ⟨949656767,3,3,1,946,3110,251863⟩,
  ⟨950285669,2,1,2,935,134607,8413⟩,
  ⟨951321068,1,1,1,799,37524,37524⟩,
  ⟨952188237,2,2,1,937,8404,134463⟩,
  ⟨952915506,3,1,3,949,251464,3105⟩,
  ⟨953699538,1,1,1,801,37477,37477⟩,
  ⟨954346773,2,1,2,939,134320,8395⟩,
  ⟨954928761,4,1,4,953,387962,1516⟩,
  ⟨955675998,3,3,1,952,3100,251068⟩,
  ⟨956377324,2,1,2,941,134177,8387⟩,
  ⟨957267242,1,1,1,804,37407,37407⟩,
  ⟨957930875,3,1,3,954,250805,3097⟩,
  ⟨958456477,1,1,1,805,37384,37384⟩,
  ⟨959295645,2,2,1,944,8373,133964⟩,
  ⟨959937023,3,1,3,956,250542,3094⟩,
  ⟨960834946,1,1,1,807,37338,37338⟩,
  ⟨961453706,2,1,2,946,133822,8364⟩,
  ⟨962024181,1,1,1,808,37314,37314⟩,
  ⟨962698424,3,3,1,959,3089,250150⟩,
  ⟨963484257,2,1,2,948,133681,8356⟩,
  ⟨964402650,1,1,1,810,37268,37268⟩,
  ⟨964952392,3,1,3,961,249889,3086⟩,
  ⟨965591885,1,1,1,811,37245,37245⟩,
  ⟨966403047,2,2,1,951,8342,133470⟩,
  ⟨966958540,3,1,3,963,249630,3082⟩,
  ⟨967970354,1,1,1,813,37199,37199⟩,
  ⟨968717639,3,3,1,965,3079,249371⟩,
  ⟨969575914,2,1,2,954,133260,8329⟩,
  ⟨970348822,1,1,1,815,37154,37154⟩,
  ⟨970970835,3,1,3,967,249113,3076⟩,
  ⟨971606466,2,1,2,956,133120,8320⟩,
  ⟨971973910,3,1,3,968,248984,3074⟩,
  ⟨972727290,1,1,1,817,37108,37108⟩,
  ⟨973510445,2,2,1,958,8312,132981⟩,
  ⟨973980057,3,1,3,970,248727,3071⟩,
  ⟨974652294,2,1,2,959,132912,8307⟩,
  ⟨975105758,1,1,1,819,37063,37063⟩,
  ⟨975740048,3,3,1,972,3068,248471⟩,
  ⟨976556470,2,2,1,961,8299,132774⟩,
  ⟨977484226,1,1,1,821,37018,37018⟩,
  ⟨977992352,3,1,3,974,248216,3065⟩,
  ⟨978713398,2,1,2,963,132636,8290⟩,
  ⟨979129153,3,2,3,1871,164662,32526⟩,
  ⟨979862694,1,1,1,823,36973,36973⟩,
  ⟨980617836,2,2,1,965,8282,132498⟩,
  ⟨981051928,1,1,1,824,36950,36950⟩,
  ⟨981759246,3,3,1,978,3059,247708⟩,
  ⟨982241161,1,1,1,825,36928,36928⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block19_cover : Covers 938239478 982241160 :=
  chain_sound block19 (by decide +kernel)

def block20 : List Tile := [
  ⟨982774502,2,1,2,967,132361,8273⟩,
  ⟨983430395,1,1,1,826,36906,36906⟩,
  ⟨984010796,3,1,3,980,247455,3055⟩,
  ⟨984805054,2,1,2,969,132224,8264⟩,
  ⟨985808862,1,1,1,828,36861,36861⟩,
  ⟨986016943,3,1,3,982,247203,3052⟩,
  ⟨986998096,1,1,1,829,36839,36839⟩,
  ⟨987850881,2,1,2,972,132020,8252⟩,
  ⟨988187329,1,1,1,830,36817,36817⟩,
  ⟨988866158,2,1,2,973,131952,8247⟩,
  ⟨989376563,1,1,1,831,36794,36794⟩,
  ⟨990029238,3,1,3,986,246701,3046⟩,
  ⟨990896709,2,1,2,975,131817,8239⟩,
  ⟨991755030,1,1,1,833,36750,36750⟩,
  ⟨992136813,3,3,2,1896,32311,163573⟩,
  ⟨992944263,1,1,1,834,36728,36728⟩,
  ⟨993817264,2,2,1,978,8226,131615⟩,
  ⟨994229095,3,3,2,1900,32277,163401⟩,
  ⟨995322730,1,1,1,836,36684,36684⟩,
  ⟨996047680,3,1,3,992,245954,3037⟩,
  ⟨996863283,2,2,1,981,8214,131413⟩,
  ⟨997701196,1,1,1,838,36640,36640⟩,
  ⟨998053828,3,1,3,994,245706,3034⟩,
  ⟨998893963,2,2,1,983,8205,131279⟩,
  ⟨999056902,3,1,3,995,245583,3032⟩,
  ⟨1000079662,1,1,1,840,36597,36597⟩,
  ⟨1000924641,2,2,1,985,8197,131146⟩,
  ⟨1001268895,1,1,1,841,36575,36575⟩,
  ⟨1002064743,2,1,2,986,131080,8193⟩,
  ⟨1002598170,4,4,1,1001,1479,378546⟩,
  ⟨1003647360,1,1,1,843,36532,36532⟩,
  ⟨1004095294,2,1,2,988,130947,8185⟩,
  ⟨1004836594,1,1,1,844,36510,36510⟩,
  ⟨1005213576,3,3,2,1921,32100,162505⟩,
  ⟨1006025827,1,1,1,845,36488,36488⟩,
  ⟨1006602825,4,4,1,1005,1476,377792⟩,
  ⟨1007215059,1,1,1,846,36467,36467⟩,
  ⟨1008032012,2,2,1,992,8168,130683⟩,
  ⟨1008605152,4,4,1,1007,1475,377416⟩,
  ⟨1009593524,1,1,1,848,36424,36424⟩,
  ⟨1010186949,2,1,2,994,130551,8160⟩,
  ⟨1010851945,3,3,1,1007,3014,244115⟩,
  ⟨1011202225,2,1,2,995,130485,8156⟩,
  ⟨1011971990,1,1,1,850,36381,36381⟩,
  ⟨1012217501,2,1,2,996,130420,8152⟩,
  ⟨1013161223,1,1,1,851,36359,36359⟩,
  ⟨1013861526,3,3,1,1010,3010,243752⟩,
  ⟨1014350455,1,1,1,852,36338,36338⟩,
  ⟨1015139379,2,2,1,999,8139,130224⟩,
  ⟨1015867912,3,3,1,1012,3007,243511⟩,
  ⟨1016728919,1,1,1,854,36296,36296⟩,
  ⟨1017293880,2,1,2,1001,130094,8131⟩,
  ⟨1017918153,1,1,1,855,36274,36274⟩,
  ⟨1018309156,2,1,2,1002,130029,8127⟩,
  ⟨1019107385,1,1,1,856,36253,36253⟩,
  ⟨1019617924,4,4,1,1018,1467,375372⟩,
  ⟨1020339707,2,1,2,1004,129899,8119⟩,
  ⟨1020883874,3,3,1,1017,2999,242912⟩,
  ⟨1021485849,1,1,1,858,36211,36211⟩,
  ⟨1022246741,2,2,1,1006,8111,129770⟩,
  ⟨1022890257,3,3,1,1019,2996,242674⟩,
  ⟨1023864313,1,1,1,860,36169,36169⟩,
  ⟨1024400810,2,1,2,1008,129641,8103⟩,
  ⟨1025136818,3,1,3,1021,242436,2994⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block20_cover : Covers 982241160 1025136817 :=
  chain_sound block20 (by decide +kernel)

def block21 : List Tile := [
  ⟨1025624878,4,4,1,1024,1462,374270⟩,
  ⟨1026431361,2,1,2,1010,129513,8095⟩,
  ⟨1027432009,1,1,1,863,36106,36106⟩,
  ⟨1028146040,3,1,3,1024,242080,2989⟩,
  ⟨1028628351,4,4,1,1027,1460,373723⟩,
  ⟨1029477188,2,1,2,1013,129321,8083⟩,
  ⟨1030152187,3,1,3,1026,241844,2986⟩,
  ⟨1030999706,1,1,1,866,36043,36043⟩,
  ⟨1031507739,2,1,2,1015,129193,8075⟩,
  ⟨1032188938,1,1,1,867,36022,36022⟩,
  ⟨1032922165,3,3,1,1029,2982,241492⟩,
  ⟨1033538290,2,1,2,1017,129066,8067⟩,
  ⟨1034567401,1,1,1,869,35981,35981⟩,
  ⟨1035167556,3,1,3,1031,241257,2979⟩,
  ⟨1035756633,1,1,1,870,35960,35960⟩,
  ⟨1036584117,2,1,2,1020,128876,8055⟩,
  ⟨1037173703,3,1,3,1033,241024,2976⟩,
  ⟨1038135096,1,1,1,872,35919,35919⟩,
  ⟨1038639910,4,4,1,1037,1453,371917⟩,
  ⟨1039507458,2,2,1,1023,8043,128687⟩,
  ⟨1040513559,1,1,1,874,35878,35878⟩,
  ⟨1041185998,3,1,3,1037,240558,2970⟩,
  ⟨1041702791,1,1,1,875,35857,35857⟩,
  ⟨1042553464,2,2,1,1026,8032,128499⟩,
  ⟨1043192146,3,1,3,1039,240327,2967⟩,
  ⟨1044081254,1,1,1,877,35816,35816⟩,
  ⟨1044706322,2,1,2,1028,128374,8024⟩,
  ⟨1045270485,1,1,1,878,35796,35796⟩,
  ⟨1045963621,3,3,1,1042,2963,239980⟩,
  ⟨1046736873,2,1,2,1030,128249,8016⟩,
  ⟨1047648948,1,1,1,880,35755,35755⟩,
  ⟨1048207514,3,1,3,1044,239750,2960⟩,
  ⟨1048838179,1,1,1,881,35735,35735⟩,
  ⟨1049660807,2,2,1,1033,8004,128063⟩,
  ⟨1050213660,3,1,3,1046,239521,2958⟩,
  ⟨1051216640,1,1,1,883,35695,35695⟩,
  ⟨1051813250,2,1,2,1035,127939,7997⟩,
  ⟨1052405873,1,1,1,884,35674,35674⟩,
  ⟨1053024396,4,1,4,1051,369431,1444⟩,
  ⟨1053843801,2,1,2,1037,127816,7989⟩,
  ⟨1054784334,1,1,1,886,35634,35634⟩,
  ⟨1055229028,3,1,3,1051,238951,2951⟩,
  ⟨1055973565,1,1,1,887,35614,35614⟩,
  ⟨1056768147,2,2,1,1040,7977,127631⟩,
  ⟨1057235176,3,1,3,1053,238724,2948⟩,
  ⟨1057904903,2,1,2,1041,127570,7974⟩,
  ⟨1058352027,1,1,1,889,35574,35574⟩,
  ⟨1059005048,3,3,1,1055,2945,238497⟩,
  ⟨1059814148,2,2,1,1043,7966,127448⟩,
  ⟨1060730489,1,1,1,891,35534,35534⟩,
  ⟨1061247471,3,1,3,1057,238272,2942⟩,
  ⟨1061966006,2,1,2,1045,127325,7958⟩,
  ⟨1062294490,3,2,3,2030,158082,31227⟩,
  ⟨1063108951,1,1,1,893,35494,35494⟩,
  ⟨1063875482,2,2,1,1047,7951,127204⟩,
  ⟨1064298181,1,1,1,894,35474,35474⟩,
  ⟨1065024158,3,3,1,1061,2937,237822⟩,
  ⟨1065487412,1,1,1,895,35454,35454⟩,
  ⟨1066037082,4,1,4,1064,367168,1435⟩,
  ⟨1066676642,1,1,1,896,35435,35435⟩,
  ⟨1067265912,3,1,3,1063,237598,2934⟩,
  ⟨1068057658,2,1,2,1051,126962,7936⟩,
  ⟨1069055104,1,1,1,898,35395,35395⟩,
  ⟨1069675583,4,4,1,1068,1432,366479⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block21_cover : Covers 1025136817 1069675582 :=
  chain_sound block21 (by decide +kernel)

def block22 : List Tile := [
  ⟨1070275133,3,1,3,1066,237264,2930⟩,
  ⟨1071103485,2,1,2,1054,126781,7924⟩,
  ⟨1071677875,4,4,1,1070,1431,366137⟩,
  ⟨1072622795,1,1,1,901,35336,35336⟩,
  ⟨1073284354,3,1,3,1069,236930,2926⟩,
  ⟨1074149310,2,1,2,1057,126601,7913⟩,
  ⟨1075001256,1,1,1,903,35297,35297⟩,
  ⟨1075370794,3,2,3,2055,157118,31036⟩,
  ⟨1076190486,1,1,1,904,35278,35278⟩,
  ⟨1076683605,4,4,1,1075,1427,365284⟩,
  ⟨1077379717,1,1,1,905,35258,35258⟩,
  ⟨1078210412,2,1,2,1061,126362,7898⟩,
  ⟨1078685894,4,4,1,1077,1426,364945⟩,
  ⟨1079758177,1,1,1,907,35219,35219⟩,
  ⟨1080305869,3,1,3,1076,236158,2916⟩,
  ⟨1081136134,2,2,1,1064,7887,126184⟩,
  ⟨1082136638,1,1,1,909,35180,35180⟩,
  ⟨1082690472,4,4,1,1081,1423,364269⟩,
  ⟨1083325868,1,1,1,910,35161,35161⟩,
  ⟨1084182130,2,2,1,1067,7876,126006⟩,
  ⟨1084692758,4,4,1,1083,1422,363933⟩,
  ⟨1085704328,1,1,1,912,35122,35122⟩,
  ⟨1086332615,2,1,2,1069,125888,7868⟩,
  ⟨1087094183,3,3,1,1083,2907,235394⟩,
  ⟨1088082788,1,1,1,914,35084,35084⟩,
  ⟨1088697330,4,4,1,1087,1419,363262⟩,
  ⟨1089378441,2,1,2,1072,125712,7857⟩,
  ⟨1090461247,1,1,1,916,35046,35046⟩,
  ⟨1091289448,2,2,1,1074,7850,125595⟩,
  ⟨1091700756,4,4,1,1090,1418,362762⟩,
  ⟨1092424267,2,1,2,1075,125536,7846⟩,
  ⟨1093113267,3,3,1,1089,2899,234745⟩,
  ⟨1094028937,1,1,1,919,34988,34988⟩,
  ⟨1094454817,2,1,2,1077,125420,7839⟩,
  ⟨1095218167,1,1,1,920,34969,34969⟩,
  ⟨1095705321,4,4,1,1094,1415,362098⟩,
  ⟨1096485368,2,1,2,1079,125303,7832⟩,
  ⟨1097125987,3,3,1,1093,2893,234315⟩,
  ⟨1097707602,4,4,1,1096,1414,361768⟩,
  ⟨1098785855,1,1,1,923,34913,34913⟩,
  ⟨1099531194,2,1,2,1082,125130,7821⟩,
  ⟨1100135526,3,3,1,1096,2889,233994⟩,
  ⟨1101164314,1,1,1,925,34875,34875⟩,
  ⟨1101712161,4,4,1,1100,1411,361110⟩,
  ⟨1102577020,2,1,2,1085,124956,7810⟩,
  ⟨1103542774,1,1,1,927,34837,34837⟩,
  ⟨1104148242,3,3,1,1100,2884,233568⟩,
  ⟨1104732004,1,1,1,928,34818,34818⟩,
  ⟨1105504074,2,2,1,1088,7799,124784⟩,
  ⟨1106154599,3,3,1,1102,2881,233356⟩,
  ⟨1107110462,1,1,1,930,34781,34781⟩,
  ⟨1107718994,4,4,1,1106,1407,360129⟩,
  ⟨1108550063,2,2,1,1091,7789,124612⟩,
  ⟨1109488920,1,1,1,932,34744,34744⟩,
  ⟨1110167312,3,3,1,1106,2876,232934⟩,
  ⟨1110722408,4,4,1,1109,1405,359641⟩,
  ⟨1111596052,2,2,1,1094,7778,124441⟩,
  ⟨1112173668,3,3,1,1108,2874,232723⟩,
  ⟨1113056608,1,1,1,935,34688,34688⟩,
  ⟨1113745047,2,1,2,1096,124328,7771⟩,
  ⟨1114410370,3,1,3,1110,232513,2871⟩,
  ⟨1115435066,1,1,1,937,34651,34651⟩,
  ⟨1116186377,3,3,1,1112,2868,232304⟩,
  ⟨1116790873,2,1,2,1099,124158,7760⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block22_cover : Covers 1069675582 1116790872 :=
  chain_sound block22 (by decide +kernel)

def block23 : List Tile := [
  ⟨1117813524,1,1,1,939,34614,34614⟩,
  ⟨1118422664,3,1,3,1114,232096,2866⟩,
  ⟨1119002754,1,1,1,940,34595,34595⟩,
  ⟨1119836698,2,1,2,1102,123989,7750⟩,
  ⟨1120428812,3,1,3,1116,231888,2863⟩,
  ⟨1121381211,1,1,1,942,34559,34559⟩,
  ⟨1121867248,2,1,2,1104,123877,7743⟩,
  ⟨1122570441,1,1,1,943,34540,34540⟩,
  ⟨1123208612,3,3,1,1119,2859,231577⟩,
  ⟨1123897798,2,1,2,1106,123764,7736⟩,
  ⟨1124948898,1,1,1,945,34504,34504⟩,
  ⟨1125810654,2,2,1,1108,7729,123653⟩,
  ⟨1126447252,3,1,3,1122,231267,2856⟩,
  ⟨1127327356,1,1,1,947,34467,34467⟩,
  ⟨1127958899,2,1,2,1110,123541,7722⟩,
  ⟨1128516585,1,1,1,948,34449,34449⟩,
  ⟨1129227666,3,3,1,1125,2852,230958⟩,
  ⟨1129989449,2,1,2,1112,123430,7715⟩,
  ⟨1130895042,1,1,1,950,34413,34413⟩,
  ⟨1131462620,3,1,3,1127,230753,2849⟩,
  ⟨1132101484,4,1,4,1130,356284,1392⟩,
  ⟨1132917950,2,2,1,1115,7704,123264⟩,
  ⟨1133468767,3,1,3,1129,230549,2847⟩,
  ⟨1134462727,1,1,1,953,34359,34359⟩,
  ⟨1135104412,4,1,4,1133,355812,1390⟩,
  ⟨1135963934,2,2,1,1118,7694,123098⟩,
  ⟨1136841184,1,1,1,955,34323,34323⟩,
  ⟨1137481061,3,1,3,1133,230141,2842⟩,
  ⟨1138111650,2,1,2,1120,122989,7687⟩,
  ⟨1138754172,4,4,1,1137,1388,355185⟩,
  ⟨1139487208,3,1,3,1135,229939,2839⟩,
  ⟨1140408870,1,1,1,958,34269,34269⟩,
  ⟨1141157475,2,1,2,1123,122824,7677⟩,
  ⟨1141757565,4,4,1,1140,1386,354718⟩,
  ⟨1142787327,1,1,1,960,34233,34233⟩,
  ⟨1143499502,3,1,3,1139,229534,2834⟩,
  ⟨1144203300,2,1,2,1126,122660,7667⟩,
  ⟨1145165783,1,1,1,962,34198,34198⟩,
  ⟨1145762087,4,4,1,1144,1384,354097⟩,
  ⟨1146508722,3,1,3,1142,229233,2831⟩,
  ⟨1147544240,1,1,1,964,34162,34162⟩,
  ⟨1148287970,3,3,1,1144,2828,229032⟩,
  ⟨1149163184,2,2,1,1131,7650,122389⟩,
  ⟨1149922696,1,1,1,966,34127,34127⟩,
  ⟨1150521016,3,1,3,1146,228832,2826⟩,
  ⟨1151310226,2,1,2,1133,122281,7643⟩,
  ⟨1152301153,1,1,1,968,34091,34091⟩,
  ⟨1152769992,4,4,1,1151,1379,353019⟩,
  ⟨1153530237,3,1,3,1149,228533,2822⟩,
  ⟨1154356051,2,1,2,1136,122119,7633⟩,
  ⟨1154772250,4,4,1,1153,1378,352712⟩,
  ⟨1155868836,1,1,1,971,34039,34039⟩,
  ⟨1156539457,3,1,3,1152,228236,2818⟩,
  ⟨1157401875,2,1,2,1139,121958,7623⟩,
  ⟨1158247292,1,1,1,973,34004,34004⟩,
  ⟨1158776761,4,4,1,1157,1376,352102⟩,
  ⟨1159436520,1,1,1,974,33986,33986⟩,
  ⟨1159777888,4,4,1,1158,1375,351950⟩,
  ⟨1160625748,1,1,1,975,33969,33969⟩,
  ⟨1161462975,2,1,2,1143,121745,7610⟩,
  ⟨1161814976,1,1,1,976,33951,33951⟩,
  ⟨1162557898,3,1,3,1158,227644,2811⟩,
  ⟨1163377749,2,2,1,1145,7603,121638⟩,
  ⟨1164193431,1,1,1,978,33917,33917⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block23_cover : Covers 1116790872 1164193430 :=
  chain_sound block23 (by decide +kernel)

def block24 : List Tile := [
  ⟨1164783521,4,4,1,1163,1372,351193⟩,
  ⟨1165524076,2,1,2,1147,121532,7596⟩,
  ⟨1166571887,1,1,1,980,33882,33882⟩,
  ⟨1167439049,2,2,1,1149,7590,121427⟩,
  ⟨1167786899,4,4,1,1166,1371,350741⟩,
  ⟨1168569901,2,1,2,1150,121374,7586⟩,
  ⟨1169137586,4,1,4,1167,350590,1370⟩,
  ⟨1170139570,1,1,1,983,33830,33830⟩,
  ⟨1170600450,2,1,2,1152,121268,7580⟩,
  ⟨1171360907,3,3,1,1167,2800,226764⟩,
  ⟨1171791400,4,4,1,1170,1368,350141⟩,
  ⟨1172631000,2,1,2,1154,121163,7573⟩,
  ⟨1173707252,1,1,1,986,33779,33779⟩,
  ⟨1174546325,2,2,1,1156,7567,121058⟩,
  ⟨1175143441,4,1,4,1173,349692,1366⟩,
  ⟨1176085706,1,1,1,988,33745,33745⟩,
  ⟨1176692100,2,1,2,1158,120954,7560⟩,
  ⟨1177379923,3,3,1,1173,2793,226183⟩,
  ⟨1178464162,1,1,1,990,33710,33710⟩,
  ⟨1178872078,3,3,2,2253,29641,150055⟩,
  ⟨1179737925,2,1,2,1161,120797,7550⟩,
  ⟨1180842617,1,1,1,992,33676,33676⟩,
  ⟨1181653597,2,2,1,1163,7544,120693⟩,
  ⟨1182395766,3,3,1,1178,2787,225703⟩,
  ⟨1183221070,1,1,1,994,33643,33643⟩,
  ⟨1183804886,4,4,1,1182,1361,348359⟩,
  ⟨1184410298,1,1,1,995,33626,33626⟩,
  ⟨1184814299,2,1,2,1166,120538,7534⟩,
  ⟨1185599525,1,1,1,996,33609,33609⟩,
  ⟨1186154173,4,1,4,1184,348064,1360⟩,
  ⟨1186844848,2,1,2,1168,120435,7528⟩,
  ⟨1187411606,3,3,1,1183,2781,225225⟩,
  ⟨1187977980,1,1,1,998,33575,33575⟩,
  ⟨1188760865,2,2,1,1170,7521,120332⟩,
  ⟨1189417941,3,3,1,1185,2779,225035⟩,
  ⟨1190356433,1,1,1,1000,33542,33542⟩,
  ⟨1190905948,2,1,2,1172,120229,7515⟩,
  ⟨1191647028,3,1,3,1187,224846,2776⟩,
  ⟨1192734888,1,1,1,1002,33508,33508⟩,
  ⟨1193430610,3,3,1,1189,2774,224656⟩,
  ⟨1193951773,2,1,2,1175,120076,7505⟩,
  ⟨1194656247,3,1,3,1190,224562,2773⟩,
  ⟨1195162955,4,1,4,1193,346749,1355⟩,
  ⟨1195982322,2,1,2,1177,119974,7499⟩,
  ⟨1196662394,3,1,3,1192,224374,2771⟩,
  ⟨1197491796,1,1,1,1006,33441,33441⟩,
  ⟨1198012872,2,1,2,1179,119872,7492⟩,
  ⟨1198681022,1,1,1,1007,33425,33425⟩,
  ⟨1199449609,3,3,1,1195,2767,224092⟩,
  ⟨1200043421,2,1,2,1181,119770,7486⟩,
  ⟨1201059476,1,1,1,1009,33392,33392⟩,
  ⟨1201677761,3,1,3,1197,223904,2765⟩,
  ⟨1202248703,1,1,1,1010,33375,33375⟩,
  ⟨1203089245,2,1,2,1184,119618,7477⟩,
  ⟨1203683908,3,1,3,1199,223718,2762⟩,
  ⟨1204627156,1,1,1,1012,33342,33342⟩,
  ⟨1205172712,4,1,4,1203,345305,1349⟩,
  ⟨1206021360,2,2,1,1187,7467,119467⟩,
  ⟨1207005610,1,1,1,1014,33309,33309⟩,
  ⟨1207696201,3,1,3,1203,223345,2758⟩,
  ⟨1208194836,1,1,1,1015,33293,33293⟩,
  ⟨1209067328,2,2,1,1190,7458,119316⟩,
  ⟨1209702348,3,1,3,1205,223160,2756⟩,
  ⟨1210573290,1,1,1,1017,33260,33260⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block24_cover : Covers 1164193430 1210573289 :=
  chain_sound block24 (by decide +kernel)

def block25 : List Tile := [
  ⟨1211211444,2,1,2,1192,119216,7451⟩,
  ⟨1211836249,4,4,1,1210,1345,344304⟩,
  ⟨1212490761,3,3,1,1208,2752,222883⟩,
  ⟨1213241994,2,1,2,1194,119116,7445⟩,
  ⟨1214140969,1,1,1,1020,33211,33211⟩,
  ⟨1214717715,3,1,3,1210,222698,2750⟩,
  ⟨1215330195,1,1,1,1021,33195,33195⟩,
  ⟨1216174583,2,2,1,1197,7436,118967⟩,
  ⟨1216723861,3,1,3,1212,222515,2748⟩,
  ⟨1217708649,1,1,1,1023,33162,33162⟩,
  ⟨1218318367,2,1,2,1199,118868,7430⟩,
  ⟨1218897875,1,1,1,1024,33146,33146⟩,
  ⟨1219512912,3,3,1,1215,2744,222240⟩,
  ⟨1220348916,2,1,2,1201,118769,7424⟩,
  ⟨1221276327,1,1,1,1026,33114,33114⟩,
  ⟨1221847415,4,4,1,1220,1340,342890⟩,
  ⟨1222522403,3,3,1,1218,2741,221966⟩,
  ⟨1223394741,2,1,2,1204,118621,7414⟩,
  ⟨1223849646,4,4,1,1222,1339,342610⟩,
  ⟨1224844006,1,1,1,1029,33066,33066⟩,
  ⟨1225531894,3,3,1,1221,2737,221693⟩,
  ⟨1226327801,2,2,1,1207,7405,118473⟩,
  ⟨1227222459,1,1,1,1031,33033,33033⟩,
  ⟨1227854107,4,4,1,1226,1337,342050⟩,
  ⟨1228541383,3,3,1,1224,2734,221421⟩,
  ⟨1229600911,1,1,1,1033,33001,33001⟩,
  ⟨1230389086,2,2,1,1211,7393,118277⟩,
  ⟨1230857450,4,4,1,1229,1335,341633⟩,
  ⟨1231550872,3,3,1,1227,2731,221150⟩,
  ⟨1232419728,2,2,1,1213,7387,118180⟩,
  ⟨1233168589,1,1,1,1036,32954,32954⟩,
  ⟨1233776108,3,1,3,1229,220970,2729⟩,
  ⟨1234562762,2,1,2,1215,118082,7381⟩,
  ⟨1235547041,1,1,1,1038,32922,32922⟩,
  ⟨1236202958,4,1,4,1234,340940,1332⟩,
  ⟨1236785329,3,1,3,1232,220701,2725⟩,
  ⟨1237608586,2,1,2,1218,117937,7372⟩,
  ⟨1238204909,4,1,4,1236,340664,1331⟩,
  ⟨1239114719,1,1,1,1041,32874,32874⟩,
  ⟨1239794549,3,1,3,1235,220433,2722⟩,
  ⟨1240654411,2,1,2,1221,117792,7362⟩,
  ⟨1241493170,1,1,1,1043,32843,32843⟩,
  ⟨1241869697,4,4,1,1240,1329,340114⟩,
  ⟨1242684960,2,1,2,1223,117696,7356⟩,
  ⟨1243209787,4,1,4,1241,339977,1329⟩,
  ⟨1243871623,1,1,1,1045,32811,32811⟩,
  ⟨1244715510,2,1,2,1225,117600,7350⟩,
  ⟨1245211739,4,1,4,1243,339703,1327⟩,
  ⟨1246250074,1,1,1,1047,32780,32780⟩,
  ⟨1246875257,4,4,1,1245,1326,339430⟩,
  ⟨1247761333,2,1,2,1228,117456,7341⟩,
  ⟨1248628525,1,1,1,1049,32749,32749⟩,
  ⟨1249215642,4,1,4,1247,339158,1325⟩,
  ⟨1249825282,3,1,3,1245,219546,2711⟩,
  ⟨1250695497,2,2,1,1231,7333,117313⟩,
  ⟨1251217593,4,1,4,1249,338886,1324⟩,
  ⟨1252196202,1,1,1,1052,32702,32702⟩,
  ⟨1252837706,2,1,2,1233,117217,7327⟩,
  ⟨1253385427,1,1,1,1053,32687,32687⟩,
  ⟨1253883034,4,4,1,1252,1323,338480⟩,
  ⟨1254756777,2,2,1,1235,7321,117122⟩,
  ⟨1255763878,1,1,1,1055,32656,32656⟩,
  ⟨1256222471,4,1,4,1254,338210,1322⟩,
  ⟨1256953104,1,1,1,1056,32640,32640⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block25_cover : Covers 1210573289 1256953103 :=
  chain_sound block25 (by decide +kernel)

def block26 : List Tile := [
  ⟨1257802736,2,2,1,1238,7312,116980⟩,
  ⟨1258224422,4,1,4,1256,337941,1321⟩,
  ⟨1259331555,1,1,1,1058,32609,32609⟩,
  ⟨1259944628,2,1,2,1240,116886,7306⟩,
  ⟨1260642543,3,3,1,1256,2699,218582⟩,
  ⟨1261710007,1,1,1,1060,32578,32578⟩,
  ⟨1262228326,4,1,4,1260,337404,1318⟩,
  ⟨1262990452,2,1,2,1243,116745,7297⟩,
  ⟨1264088456,1,1,1,1062,32548,32548⟩,
  ⟨1264909971,2,2,1,1245,7291,116651⟩,
  ⟨1265658339,3,3,1,1261,2694,218148⟩,
  ⟨1266466908,1,1,1,1064,32517,32517⟩,
  ⟨1267051551,2,1,2,1247,116558,7285⟩,
  ⟨1267664656,3,3,1,1263,2692,217976⟩,
  ⟨1268234180,4,1,4,1266,336603,1315⟩,
  ⟨1269082100,2,1,2,1249,116464,7279⟩,
  ⟨1270034584,1,1,1,1067,32471,32471⟩,
  ⟨1270674133,3,3,1,1266,2688,217717⟩,
  ⟨1271237106,4,1,4,1269,336205,1314⟩,
  ⟨1272017203,2,2,1,1252,7271,116325⟩,
  ⟨1272680450,3,3,1,1268,2686,217545⟩,
  ⟨1273602258,1,1,1,1070,32426,32426⟩,
  ⟨1274240033,4,1,4,1272,335809,1312⟩,
  ⟨1275063160,2,2,1,1255,7262,116185⟩,
  ⟨1275980708,1,1,1,1072,32396,32396⟩,
  ⟨1276693082,3,3,1,1272,2682,217203⟩,
  ⟨1277242960,4,1,4,1275,335413,1311⟩,
  ⟨1278109115,2,2,1,1258,7253,116047⟩,
  ⟨1278699397,3,3,1,1274,2680,217033⟩,
  ⟨1279548384,1,1,1,1075,32350,32350⟩,
  ⟨1280250119,2,1,2,1260,115955,7248⟩,
  ⟨1280920555,3,1,3,1276,216862,2678⟩,
  ⟨1281926834,1,1,1,1077,32320,32320⟩,
  ⟨1282280668,2,1,2,1262,115863,7242⟩,
  ⟨1283116059,1,1,1,1078,32305,32305⟩,
  ⟨1283715184,3,3,1,1279,2675,216608⟩,
  ⟨1284311217,2,1,2,1264,115771,7236⟩,
  ⟨1284932848,3,1,3,1280,216523,2674⟩,
  ⟨1285494509,1,1,1,1080,32275,32275⟩,
  ⟨1286341767,2,1,2,1266,115680,7230⟩,
  ⟨1286938994,3,1,3,1282,216354,2672⟩,
  ⟨1287872958,1,1,1,1082,32246,32246⟩,
  ⟨1288372315,2,1,2,1268,115588,7225⟩,
  ⟨1289062183,1,1,1,1083,32231,32231⟩,
  ⟨1289734125,3,3,1,1285,2668,216102⟩,
  ⟨1290402864,2,1,2,1270,115497,7219⟩,
  ⟨1291440633,1,1,1,1085,32201,32201⟩,
  ⟨1292323568,2,2,1,1272,7213,115406⟩,
  ⟨1292957434,3,1,3,1288,215850,2665⟩,
  ⟨1293819083,1,1,1,1087,32171,32171⟩,
  ⟨1294463962,2,1,2,1274,115316,7208⟩,
  ⟨1295008308,1,1,1,1088,32156,32156⟩,
  ⟨1295753063,3,3,1,1291,2662,215599⟩,
  ⟨1296494511,2,1,2,1276,115225,7202⟩,
  ⟨1297386756,1,1,1,1090,32127,32127⟩,
  ⟨1297972801,3,1,3,1293,215432,2660⟩,
  ⟨1298575981,1,1,1,1091,32112,32112⟩,
  ⟨1299430790,2,2,1,1279,7194,115090⟩,
  ⟨1299978947,3,1,3,1295,215266,2658⟩,
  ⟨1300954430,1,1,1,1093,32083,32083⟩,
  ⟨1301570883,2,1,2,1281,115000,7188⟩,
  ⟨1302143655,1,1,1,1094,32068,32068⟩,
  ⟨1302775152,3,3,1,1298,2655,215017⟩,
  ⟨1303601433,2,1,2,1283,114911,7182⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block26_cover : Covers 1256953103 1303601432 :=
  chain_sound block26 (by decide +kernel)

def block27 : List Tile := [
  ⟨1304522104,1,1,1,1096,32039,32039⟩,
  ⟨1304994313,3,1,3,1300,214851,2653⟩,
  ⟨1305711329,1,1,1,1097,32024,32024⟩,
  ⟨1306538009,2,2,1,1286,7174,114777⟩,
  ⟨1307000460,3,1,3,1302,214686,2651⟩,
  ⟨1308089777,1,1,1,1099,31995,31995⟩,
  ⟨1308794082,3,3,1,1304,2649,214522⟩,
  ⟨1309583960,2,2,1,1289,7166,114643⟩,
  ⟨1310468226,1,1,1,1101,31966,31966⟩,
  ⟨1311012753,3,1,3,1306,214357,2647⟩,
  ⟨1311723628,2,1,2,1291,114554,7160⟩,
  ⟨1312277108,4,1,4,1310,330902,1293⟩,
  ⟨1313018899,3,1,3,1308,214193,2645⟩,
  ⟨1314035899,1,1,1,1104,31923,31923⟩,
  ⟨1314813009,3,3,1,1310,2643,214030⟩,
  ⟨1315675860,2,2,1,1295,7149,114377⟩,
  ⟨1316414347,1,1,1,1106,31894,31894⟩,
  ⟨1317031192,3,1,3,1312,213867,2641⟩,
  ⟨1317815273,2,1,2,1297,114289,7144⟩,
  ⟨1318792796,1,1,1,1108,31865,31865⟩,
  ⟨1319283936,4,1,4,1317,330022,1290⟩,
  ⟨1320040412,3,1,3,1315,213622,2638⟩,
  ⟨1320861097,2,1,2,1300,114157,7135⟩,
  ⟨1321285888,4,1,4,1319,329771,1289⟩,
  ⟨1322360468,1,1,1,1111,31822,31822⟩,
  ⟨1323049631,3,1,3,1318,213379,2635⟩,
  ⟨1323906920,2,1,2,1303,114025,7127⟩,
  ⟨1324738917,1,1,1,1113,31793,31793⟩,
  ⟨1325289790,4,1,4,1323,329272,1287⟩,
  ⟨1326058851,3,1,3,1321,213137,2632⟩,
  ⟨1327117365,1,1,1,1115,31765,31765⟩,
  ⟨1327968018,2,1,2,1307,113851,7116⟩,
  ⟨1328306588,1,1,1,1116,31751,31751⟩,
  ⟨1329068071,3,1,3,1324,212895,2629⟩,
  ⟨1329890284,2,2,1,1309,7111,113764⟩,
  ⟨1330685037,1,1,1,1118,31722,31722⟩,
  ⟨1331295644,4,1,4,1329,328528,1284⟩,
  ⟨1332077291,3,1,3,1327,212654,2626⟩,
  ⟨1333063485,1,1,1,1120,31694,31694⟩,
  ⟨1333951547,2,2,1,1313,7100,113590⟩,
  ⟨1334298572,4,1,4,1332,328158,1282⟩,
  ⟨1335074938,2,1,2,1314,113547,7097⟩,
  ⟨1335441932,1,1,1,1122,31666,31666⟩,
  ⟨1336090213,2,1,2,1315,113504,7094⟩,
  ⟨1336631157,1,1,1,1123,31651,31651⟩,
  ⟨1337301498,4,1,4,1335,327789,1281⟩,
  ⟨1338120761,2,1,2,1317,113418,7089⟩,
  ⟨1339009605,1,1,1,1125,31623,31623⟩,
  ⟨1339303449,4,1,4,1337,327544,1280⟩,
  ⟨1340198828,1,1,1,1126,31609,31609⟩,
  ⟨1341058754,2,2,1,1320,7081,113289⟩,
  ⟨1341388052,1,1,1,1127,31595,31595⟩,
  ⟨1342181859,2,1,2,1321,113246,7078⟩,
  ⟨1342901291,3,3,1,1338,2615,211778⟩,
  ⟨1343766500,1,1,1,1129,31567,31567⟩,
  ⟨1344308327,4,1,4,1342,326933,1278⟩,
  ⟨1345120015,2,2,1,1324,7070,113117⟩,
  ⟨1346144947,1,1,1,1131,31539,31539⟩,
  ⟨1346913896,3,3,1,1342,2611,211463⟩,
  ⟨1347334171,1,1,1,1132,31525,31525⟩,
  ⟨1348165959,2,2,1,1327,7062,112990⟩,
  ⟨1348920198,3,3,1,1344,2609,211305⟩,
  ⟨1349712617,1,1,1,1134,31498,31498⟩,
  ⟨1350314181,4,1,4,1348,326205,1275⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block27_cover : Covers 1303601432 1350314180 :=
  chain_sound block27 (by decide +kernel)

def block28 : List Tile := [
  ⟨1350926500,3,3,1,1346,2607,211148⟩,
  ⟨1351319327,2,1,2,1330,112862,7054⟩,
  ⟨1352091065,1,1,1,1136,31470,31470⟩,
  ⟨1352334601,2,1,2,1331,112820,7052⟩,
  ⟨1353280289,1,1,1,1137,31456,31456⟩,
  ⟨1353935953,3,3,1,1349,2604,210913⟩,
  ⟨1354469512,1,1,1,1138,31442,31442⟩,
  ⟨1355273161,2,2,1,1334,7044,112693⟩,
  ⟨1355942254,3,3,1,1351,2602,210757⟩,
  ⟨1356847959,1,1,1,1140,31415,31415⟩,
  ⟨1357410973,2,1,2,1336,112608,7038⟩,
  ⟨1358157194,3,1,3,1353,210601,2601⟩,
  ⟨1359226406,1,1,1,1142,31387,31387⟩,
  ⟨1359954855,3,3,1,1355,2599,210446⟩,
  ⟨1360456795,2,1,2,1339,112482,7031⟩,
  ⟨1361166413,3,1,3,1356,210368,2598⟩,
  ⟨1361604853,1,1,1,1144,31360,31360⟩,
  ⟨1362487344,2,1,2,1341,112398,7025⟩,
  ⟨1363172560,3,1,3,1358,210213,2596⟩,
  ⟨1363983300,1,1,1,1146,31332,31332⟩,
  ⟨1364517893,2,1,2,1343,112314,7020⟩,
  ⟨1365178706,3,1,3,1360,210059,2594⟩,
  ⟨1365605838,3,3,2,2610,27539,139416⟩,
  ⟨1366441618,2,2,1,1345,7015,112231⟩,
  ⟨1367550970,1,1,1,1149,31291,31291⟩,
  ⟨1368187926,3,1,3,1363,209827,2591⟩,
  ⟨1368740193,1,1,1,1150,31278,31278⟩,
  ⟨1369594264,2,1,2,1348,112106,7007⟩,
  ⟨1370194073,3,1,3,1365,209673,2589⟩,
  ⟨1371118640,1,1,1,1152,31250,31250⟩,
  ⟨1371624812,2,1,2,1350,112023,7002⟩,
  ⟨1372307863,1,1,1,1153,31237,31237⟩,
  ⟨1372995800,3,3,1,1368,2586,209443⟩,
  ⟨1373655360,2,1,2,1352,111940,6997⟩,
  ⟨1374686309,1,1,1,1155,31210,31210⟩,
  ⟨1375579442,2,2,1,1354,6992,111857⟩,
  ⟨1376212512,3,1,3,1371,209214,2583⟩,
  ⟨1377064756,1,1,1,1157,31183,31183⟩,
  ⟨1377716458,2,1,2,1356,111775,6986⟩,
  ⟨1378341497,4,1,4,1376,322869,1262⟩,
  ⟨1379443202,1,1,1,1159,31156,31156⟩,
  ⟨1380224804,3,1,3,1375,208910,2580⟩,
  ⟨1380762280,2,1,2,1359,111651,6979⟩,
  ⟨1381821648,1,1,1,1161,31129,31129⟩,
  ⟨1382686636,2,2,1,1361,6974,111569⟩,
  ⟨1383346376,4,1,4,1381,322284,1259⟩,
  ⟨1384200095,1,1,1,1163,31102,31102⟩,
  ⟨1384823377,2,1,2,1363,111487,6968⟩,
  ⟨1385389317,1,1,1,1164,31089,31089⟩,
  ⟨1386036730,3,3,1,1381,2574,208455⟩,
  ⟨1386853925,2,1,2,1365,111406,6963⟩,
  ⟨1387767764,1,1,1,1166,31062,31062⟩,
  ⟨1388351254,4,1,4,1386,321702,1257⟩,
  ⟨1389046173,3,3,1,1384,2571,208229⟩,
  ⟨1390146209,1,1,1,1168,31036,31036⟩,
  ⟨1390915022,2,1,2,1369,111243,6953⟩,
  ⟨1391354180,4,1,4,1389,321354,1256⟩,
  ⟨1392055616,3,3,1,1387,2568,208004⟩,
  ⟨1392945570,2,1,2,1371,111162,6948⟩,
  ⟨1393713878,1,1,1,1171,30996,30996⟩,
  ⟨1394357108,4,1,4,1392,321008,1254⟩,
  ⟨1395065058,3,3,1,1390,2566,207779⟩,
  ⟨1396092323,1,1,1,1173,30970,30970⟩,
  ⟨1396901016,2,2,1,1375,6938,111000⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block28_cover : Covers 1350314180 1396901015 :=
  chain_sound block28 (by decide +kernel)

def block29 : List Tile := [
  ⟨1397360034,4,1,4,1395,320663,1253⟩,
  ⟨1398470769,1,1,1,1175,30943,30943⟩,
  ⟨1399077646,3,3,1,1394,2562,207481⟩,
  ⟨1399946953,2,2,1,1378,6930,110879⟩,
  ⟨1400849214,1,1,1,1177,30917,30917⟩,
  ⟨1401363937,4,1,4,1399,320204,1251⟩,
  ⟨1402087086,3,3,1,1397,2559,207258⟩,
  ⟨1402364912,4,1,4,1400,320089,1251⟩,
  ⟨1403227659,1,1,1,1179,30891,30891⟩,
  ⟨1404113586,2,1,2,1382,110718,6920⟩,
  ⟨1404416882,1,1,1,1180,30878,30878⟩,
  ⟨1405128860,2,1,2,1383,110678,6918⟩,
  ⟨1405606106,1,1,1,1181,30864,30864⟩,
  ⟨1406304706,3,1,3,1401,206962,2556⟩,
  ⟨1407159408,2,1,2,1385,110598,6913⟩,
  ⟨1407984551,1,1,1,1183,30838,30838⟩,
  ⟨1408370766,4,1,4,1406,319406,1248⟩,
  ⟨1409189956,2,1,2,1387,110519,6908⟩,
  ⟨1409600627,3,2,3,2694,137225,27107⟩,
  ⟨1410362996,1,1,1,1185,30812,30812⟩,
  ⟨1411220505,2,1,2,1389,110439,6903⟩,
  ⟨1411635276,3,3,2,2698,27086,137123⟩,
  ⟨1412741441,1,1,1,1187,30786,30786⟩,
  ⟨1413375643,4,1,4,1411,318839,1246⟩,
  ⟨1414266327,2,1,2,1392,110320,6895⟩,
  ⟨1415119886,1,1,1,1189,30760,30760⟩,
  ⟨1415377595,4,1,4,1413,318614,1245⟩,
  ⟨1416309108,1,1,1,1190,30748,30748⟩,
  ⟨1416400288,3,2,3,2707,136895,27041⟩,
  ⟨1417498330,1,1,1,1191,30735,30735⟩,
  ⟨1418327423,2,1,2,1396,110162,6886⟩,
  ⟨1418687553,1,1,1,1192,30722,30722⟩,
  ⟨1419344657,3,1,3,1414,206008,2544⟩,
  ⟨1419876775,1,1,1,1193,30709,30709⟩,
  ⟨1420382472,4,1,4,1418,318051,1243⟩,
  ⟨1421268504,2,2,1,1399,6878,110044⟩,
  ⟨1422255221,1,1,1,1195,30683,30683⟩,
  ⟨1422676897,3,2,3,2719,136592,26982⟩,
  ⟨1423444443,1,1,1,1196,30670,30670⟩,
  ⟨1424314439,2,2,1,1402,6871,109926⟩,
  ⟨1424711810,3,3,2,2723,26962,136492⟩,
  ⟨1425822887,1,1,1,1198,30645,30645⟩,
  ⟨1426449616,2,1,2,1404,109848,6866⟩,
  ⟨1427165728,3,3,1,1422,2537,205428⟩,
  ⟨1428201332,1,1,1,1200,30619,30619⟩,
  ⟨1428480164,2,1,2,1406,109769,6861⟩,
  ⟨1429390555,1,1,1,1201,30606,30606⟩,
  ⟨1430175161,3,3,1,1425,2534,205212⟩,
  ⟨1430579776,1,1,1,1202,30594,30594⟩,
  ⟨1431421618,2,2,1,1409,6854,109652⟩,
  ⟨1432181450,3,3,1,1427,2532,205068⟩,
  ⟨1432958221,1,1,1,1204,30568,30568⟩,
  ⟨1433556534,2,1,2,1411,109575,6849⟩,
  ⟨1434187739,3,3,1,1429,2530,204924⟩,
  ⟨1434571809,2,1,2,1412,109536,6846⟩,
  ⟨1435336665,1,1,1,1206,30543,30543⟩,
  ⟨1435753166,3,2,3,2744,135969,26858⟩,
  ⟨1436602356,2,1,2,1414,109458,6842⟩,
  ⟨1437715109,1,1,1,1208,30518,30518⟩,
  ⟨1438528795,2,2,1,1416,6837,109381⟩,
  ⟨1439203458,3,3,1,1434,2526,204567⟩,
  ⟨1440093554,1,1,1,1210,30492,30492⟩,
  ⟨1440663453,2,1,2,1418,109304,6832⟩,
  ⟨1441412266,3,1,3,1436,204424,2524⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block29_cover : Covers 1396901015 1441412265 :=
  chain_sound block29 (by decide +kernel)

def block30 : List Tile := [
  ⟨1442471998,1,1,1,1212,30467,30467⟩,
  ⟨1443216033,3,3,1,1438,2522,204282⟩,
  ⟨1443709275,2,1,2,1421,109188,6825⟩,
  ⟨1444421485,3,1,3,1439,204211,2522⟩,
  ⟨1445092503,4,4,1,1443,1232,315284⟩,
  ⟨1446039664,1,1,1,1215,30430,30430⟩,
  ⟨1446755097,2,1,2,1424,109073,6818⟩,
  ⟨1447430705,3,1,3,1442,203999,2519⟩,
  ⟨1448418108,1,1,1,1217,30405,30405⟩,
  ⟨1449096840,4,4,1,1447,1230,314848⟩,
  ⟨1449800919,2,1,2,1427,108959,6810⟩,
  ⟨1450796552,1,1,1,1219,30380,30380⟩,
  ⟨1451442997,3,1,3,1446,203716,2516⟩,
  ⟨1452100092,4,4,1,1450,1229,314522⟩,
  ⟨1453174996,1,1,1,1221,30355,30355⟩,
  ⟨1453862015,2,1,2,1431,108806,6801⟩,
  ⟨1454452216,3,1,3,1449,203505,2513⟩,
  ⟨1455553440,1,1,1,1223,30330,30330⟩,
  ⟨1456256892,3,3,1,1451,2511,203365⟩,
  ⟨1456907837,2,1,2,1434,108692,6794⟩,
  ⟨1457931884,1,1,1,1225,30305,30305⟩,
  ⟨1458464509,3,1,3,1453,203225,2509⟩,
  ⟨1459121105,1,1,1,1226,30293,30293⟩,
  ⟨1459953659,2,1,2,1437,108579,6787⟩,
  ⟨1460470655,3,1,3,1455,203085,2508⟩,
  ⟨1461499549,1,1,1,1228,30268,30268⟩,
  ⟨1462275745,3,3,1,1457,2506,202946⟩,
  ⟨1462999481,2,1,2,1440,108466,6780⟩,
  ⟨1463877993,1,1,1,1230,30243,30243⟩,
  ⟨1464482948,3,1,3,1459,202807,2504⟩,
  ⟨1465114170,4,4,1,1463,1224,313122⟩,
  ⟨1465942171,2,2,1,1443,6773,108353⟩,
  ⟨1466489093,3,1,3,1461,202668,2503⟩,
  ⟨1467445657,1,1,1,1233,30207,30207⟩,
  ⟨1468117417,4,4,1,1466,1222,312801⟩,
  ⟨1468988101,2,2,1,1446,6765,108240⟩,
  ⟨1469824101,1,1,1,1235,30182,30182⟩,
  ⟨1470501386,3,1,3,1465,202391,2499⟩,
  ⟨1471121673,2,1,2,1448,108166,6761⟩,
  ⟨1472202544,1,1,1,1237,30158,30158⟩,
  ⟨1473049338,2,2,1,1450,6756,108091⟩,
  ⟨1473510605,3,1,3,1468,202184,2497⟩,
  ⟨1474580988,1,1,1,1239,30133,30133⟩,
  ⟨1475316587,3,3,1,1470,2495,202046⟩,
  ⟨1476198043,2,1,2,1453,107979,6749⟩,
  ⟨1476959430,1,1,1,1241,30109,30109⟩,
  ⟨1477522898,3,1,3,1472,201909,2493⟩,
  ⟨1478228590,2,1,2,1455,107905,6745⟩,
  ⟨1479337873,1,1,1,1243,30085,30085⟩,
  ⟨1480156504,2,2,1,1457,6740,107831⟩,
  ⟨1480532116,3,1,3,1475,201704,2491⟩,
  ⟨1481274412,2,1,2,1458,107794,6738⟩,
  ⟨1481716316,1,1,1,1245,30061,30061⟩,
  ⟨1482338573,3,3,1,1477,2489,201567⟩,
  ⟨1483202431,2,2,1,1460,6733,107720⟩,
  ⟨1484094759,1,1,1,1247,30037,30037⟩,
  ⟨1484544409,3,1,3,1479,201431,2487⟩,
  ⟨1485335508,2,1,2,1462,107647,6728⟩,
  ⟨1485547483,3,1,3,1480,201363,2486⟩,
  ⟨1486473202,1,1,1,1249,30013,30013⟩,
  ⟨1487366056,2,1,2,1464,107573,6724⟩,
  ⟨1487662424,1,1,1,1250,30000,30000⟩,
  ⟨1488381330,2,1,2,1465,107536,6721⟩,
  ⟨1488851644,1,1,1,1251,29989,29989⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block30_cover : Covers 1441412265 1488851643 :=
  chain_sound block30 (by decide +kernel)

def block31 : List Tile := [
  ⟨1489559775,3,1,3,1484,201091,2483⟩,
  ⟨1490411878,2,1,2,1467,107463,6717⟩,
  ⟨1491230087,1,1,1,1253,29965,29965⟩,
  ⟨1491663596,3,3,2,2851,26350,133393⟩,
  ⟨1492442426,2,1,2,1469,107390,6712⟩,
  ⟨1492765687,3,2,3,2853,133346,26340⟩,
  ⟨1493608530,1,1,1,1255,29941,29941⟩,
  ⟨1494472973,2,1,2,1471,107317,6708⟩,
  ⟨1495146589,4,4,1,1493,1211,309960⟩,
  ⟨1495986973,1,1,1,1257,29917,29917⟩,
  ⟨1496581286,3,1,3,1491,200619,2477⟩,
  ⟨1497416754,2,2,1,1474,6701,107207⟩,
  ⟨1498365415,1,1,1,1259,29893,29893⟩,
  ⟨1498587432,3,1,3,1493,200484,2476⟩,
  ⟨1499554637,1,1,1,1260,29881,29881⟩,
  ⟨1500151983,4,4,1,1498,1209,309442⟩,
  ⟨1500743858,1,1,1,1261,29869,29869⟩,
  ⟨1501579891,2,1,2,1478,107062,6692⟩,
  ⟨1502154140,4,4,1,1500,1208,309236⟩,
  ⟨1503122300,1,1,1,1263,29846,29846⟩,
  ⟨1503610439,2,1,2,1480,106990,6687⟩,
  ⟨1504407652,3,3,1,1499,2471,200082⟩,
  ⟨1505500743,1,1,1,1265,29822,29822⟩,
  ⟨1506158453,4,4,1,1504,1207,308824⟩,
  ⟨1506689964,1,1,1,1266,29810,29810⟩,
  ⟨1507569837,2,2,1,1484,6678,106846⟩,
  ⟨1508160608,4,4,1,1506,1206,308619⟩,
  ⟨1509068406,1,1,1,1268,29787,29787⟩,
  ⟨1509702082,2,1,2,1486,106774,6674⟩,
  ⟨1510426486,3,3,1,1505,2466,199683⟩,
  ⟨1511446848,1,1,1,1270,29763,29763⟩,
  ⟨1511732630,2,1,2,1488,106702,6669⟩,
  ⟨1512636068,1,1,1,1271,29752,29752⟩,
  ⟨1513435902,3,3,1,1508,2463,199484⟩,
  ⟨1513825290,1,1,1,1272,29740,29740⟩,
  ⟨1514676993,2,2,1,1491,6663,106595⟩,
  ⟨1515442179,3,3,1,1510,2462,199352⟩,
  ⟨1516203731,1,1,1,1274,29717,29717⟩,
  ⟨1516808999,2,1,2,1493,106523,6658⟩,
  ⟨1517477101,4,1,4,1515,307701,1202⟩,
  ⟨1518582174,1,1,1,1276,29693,29693⟩,
  ⟨1519172457,4,4,1,1517,1202,307498⟩,
  ⟨1519854821,2,1,2,1496,106416,6651⟩,
  ⟨1520960616,1,1,1,1278,29670,29670⟩,
  ⟨1521784148,2,2,1,1498,6647,106345⟩,
  ⟨1522464146,3,3,1,1517,2456,198892⟩,
  ⟨1523339057,1,1,1,1280,29647,29647⟩,
  ⟨1523915915,2,1,2,1500,106274,6643⟩,
  ⟨1524667332,3,1,3,1519,198761,2454⟩,
  ⟨1525717499,1,1,1,1282,29624,29624⟩,
  ⟨1526476698,3,3,1,1521,2453,198630⟩,
  ⟨1526961737,2,1,2,1503,106168,6636⟩,
  ⟨1527676551,3,1,3,1522,198565,2452⟩,
  ⟨1528182142,4,4,1,1526,1198,306590⟩,
  ⟨1529285162,1,1,1,1285,29589,29589⟩,
  ⟨1530007559,2,1,2,1506,106062,6629⟩,
  ⟨1530685770,3,1,3,1525,198369,2449⟩,
  ⟨1531663604,1,1,1,1287,29566,29566⟩,
  ⟨1532186444,4,4,1,1530,1197,306189⟩,
  ⟨1533053380,2,1,2,1509,105957,6623⟩,
  ⟨1534042045,1,1,1,1289,29543,29543⟩,
  ⟨1534698062,3,1,3,1529,198110,2446⟩,
  ⟨1535231265,1,1,1,1290,29532,29532⟩,
  ⟨1536099202,2,1,2,1512,105852,6616⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block31_cover : Covers 1488851643 1536099201 :=
  chain_sound block31 (by decide +kernel)

def block32 : List Tile := [
  ⟨1536704208,3,1,3,1531,197980,2445⟩,
  ⟨1537609707,1,1,1,1292,29509,29509⟩,
  ⟨1538192894,4,4,1,1536,1194,305590⟩,
  ⟨1539044372,2,2,1,1515,6610,105747⟩,
  ⟨1539988148,1,1,1,1294,29486,29486⟩,
  ⟨1540716500,3,1,3,1535,197722,2442⟩,
  ⟨1541196118,4,4,1,1539,1193,305292⟩,
  ⟨1542090293,2,2,1,1518,6603,105642⟩,
  ⟨1542722646,3,1,3,1537,197594,2440⟩,
  ⟨1543555810,1,1,1,1297,29452,29452⟩,
  ⟨1544221392,2,1,2,1520,105573,6599⟩,
  ⟨1544745030,1,1,1,1298,29441,29441⟩,
  ⟨1545536303,3,3,1,1540,2438,197401⟩,
  ⟨1546251940,2,1,2,1522,105503,6594⟩,
  ⟨1547123472,1,1,1,1300,29418,29418⟩,
  ⟨1547738011,3,1,3,1542,197273,2436⟩,
  ⟨1548312692,1,1,1,1301,29407,29407⟩,
  ⟨1549197440,2,2,1,1525,6588,105400⟩,
  ⟨1549744158,3,1,3,1544,197145,2434⟩,
  ⟨1550691134,1,1,1,1303,29384,29384⟩,
  ⟨1551328308,2,1,2,1527,105331,6584⟩,
  ⟨1551880354,1,1,1,1304,29373,29373⟩,
  ⟨1552558257,3,3,1,1547,2432,196954⟩,
  ⟨1553358856,2,1,2,1529,105262,6579⟩,
  ⟨1554258796,1,1,1,1306,29350,29350⟩,
  ⟨1554759523,3,1,3,1549,196827,2430⟩,
  ⟨1555448016,1,1,1,1307,29339,29339⟩,
  ⟨1556304586,2,2,1,1532,6573,105159⟩,
  ⟨1556765668,3,1,3,1551,196700,2429⟩,
  ⟨1557826456,1,1,1,1309,29317,29317⟩,
  ⟨1558577072,3,3,1,1553,2427,196573⟩,
  ⟨1559450499,2,1,2,1535,105056,6566⟩,
  ⟨1560204898,1,1,1,1311,29294,29294⟩,
  ⟨1560777960,3,1,3,1555,196447,2426⟩,
  ⟨1561481046,2,1,2,1537,104987,6562⟩,
  ⟨1562583338,1,1,1,1313,29272,29272⟩,
  ⟨1563411731,2,2,1,1539,6558,104919⟩,
  ⟨1563845873,3,3,2,2989,25734,130277⟩,
  ⟨1564961779,1,1,1,1315,29250,29250⟩,
  ⟨1565599020,3,3,1,1560,2422,196132⟩,
  ⟨1566457649,2,2,1,1542,6552,104817⟩,
  ⟨1567340220,1,1,1,1317,29227,29227⟩,
  ⟨1567799472,3,1,3,1562,196006,2420⟩,
  ⟨1568587963,2,1,2,1544,104749,6547⟩,
  ⟨1569226164,4,4,1,1567,1182,302553⟩,
  ⟨1569805617,3,1,3,1564,195881,2419⟩,
  ⟨1570907881,1,1,1,1320,29194,29194⟩,
  ⟨1571633784,2,1,2,1547,104647,6541⟩,
  ⟨1572229379,4,4,1,1570,1181,302263⟩,
  ⟨1573286321,1,1,1,1322,29172,29172⟩,
  ⟨1573817909,3,1,3,1568,195631,2416⟩,
  ⟨1574679605,2,1,2,1550,104546,6535⟩,
  ⟨1575664761,1,1,1,1324,29150,29150⟩,
  ⟨1576233664,4,4,1,1574,1180,301879⟩,
  ⟨1576853982,1,1,1,1325,29139,29139⟩,
  ⟨1577725426,2,1,2,1553,104445,6528⟩,
  ⟨1578235807,4,4,1,1576,1179,301687⟩,
  ⟨1579232422,1,1,1,1327,29117,29117⟩,
  ⟨1579836348,3,1,3,1574,195257,2411⟩,
  ⟨1580671931,2,2,1,1556,6522,104344⟩,
  ⟨1581610862,1,1,1,1329,29095,29095⟩,
  ⟨1582240090,4,4,1,1580,1177,301305⟩,
  ⟨1582845566,3,1,3,1577,195072,2409⟩,
  ⟨1583717848,2,2,1,1559,6516,104244⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block32_cover : Covers 1536099201 1583717847 :=
  chain_sound block32 (by decide +kernel)

def block33 : List Tile := [
  ⟨1584242230,4,4,1,1582,1177,301115⟩,
  ⟨1585178523,1,1,1,1332,29062,29062⟩,
  ⟨1585854786,3,1,3,1580,194886,2406⟩,
  ⟨1586544412,4,1,4,1584,300925,1176⟩,
  ⟨1587556962,1,1,1,1334,29041,29041⟩,
  ⟨1588246511,4,4,1,1586,1175,300735⟩,
  ⟨1588893437,2,1,2,1564,104077,6505⟩,
  ⟨1589935403,1,1,1,1336,29019,29019⟩,
  ⟨1590824985,2,2,1,1566,6501,104011⟩,
  ⟨1591249721,4,4,1,1589,1174,300451⟩,
  ⟨1592313843,1,1,1,1338,28997,28997⟩,
  ⟨1592954532,2,1,2,1568,103944,6497⟩,
  ⟨1593686785,3,3,1,1588,2400,194395⟩,
  ⟨1594692282,1,1,1,1340,28976,28976⟩,
  ⟨1595253999,4,4,1,1593,1173,300073⟩,
  ⟨1596000353,2,1,2,1571,103845,6491⟩,
  ⟨1597070723,1,1,1,1342,28954,28954⟩,
  ⟨1597932122,2,2,1,1573,6487,103779⟩,
  ⟨1598702453,3,3,1,1593,2397,194089⟩,
  ⟨1599449163,1,1,1,1344,28932,28932⟩,
  ⟨1600061447,2,1,2,1575,103713,6483⟩,
  ⟨1600708719,3,3,1,1595,2395,193968⟩,
  ⟨1601827602,1,1,1,1346,28911,28911⟩,
  ⟨1602261483,4,4,1,1600,1170,299416⟩,
  ⟨1603107269,2,1,2,1578,103614,6476⟩,
  ⟨1604206043,1,1,1,1348,28889,28889⟩,
  ⟨1605039257,2,2,1,1580,6472,103549⟩,
  ⟨1605724385,3,3,1,1600,2391,193664⟩,
  ⟨1606584482,1,1,1,1350,28868,28868⟩,
  ⟨1607266825,4,4,1,1605,1168,298950⟩,
  ⟨1608085171,2,2,1,1583,6466,103451⟩,
  ⟨1608962921,1,1,1,1352,28847,28847⟩,
  ⟨1609736916,3,3,1,1604,2388,193423⟩,
  ⟨1610270030,4,4,1,1608,1167,298671⟩,
  ⟨1611341361,1,1,1,1354,28825,28825⟩,
  ⟨1612244732,2,1,2,1587,103320,6458⟩,
  ⟨1612937757,3,1,3,1607,193242,2386⟩,
  ⟨1613719801,1,1,1,1356,28804,28804⟩,
  ⟨1614275279,2,1,2,1589,103255,6454⟩,
  ⟨1614943902,3,1,3,1609,193122,2385⟩,
  ⟨1615572702,4,1,4,1613,298207,1165⟩,
  ⟨1616305826,2,1,2,1591,103190,6450⟩,
  ⟨1617287460,1,1,1,1359,28772,28772⟩,
  ⟨1617953122,3,1,3,1612,192942,2382⟩,
  ⟨1618575628,4,1,4,1616,297930,1164⟩,
  ⟨1619665899,1,1,1,1361,28751,28751⟩,
  ⟨1620366921,2,1,2,1595,103061,6442⟩,
  ⟨1620962340,3,1,3,1615,192763,2380⟩,
  ⟨1622044338,1,1,1,1363,28730,28730⟩,
  ⟨1622777636,3,3,1,1617,2379,192644⟩,
  ⟨1623412742,2,1,2,1598,102964,6436⟩,
  ⟨1624422778,1,1,1,1365,28709,28709⟩,
  ⟨1624974632,3,1,3,1619,192525,2377⟩,
  ⟨1625611998,1,1,1,1366,28698,28698⟩,
  ⟨1626458562,2,1,2,1601,102868,6430⟩,
  ⟨1626980778,3,1,3,1621,192406,2376⟩,
  ⟨1627990437,1,1,1,1368,28677,28677⟩,
  ⟨1628796428,3,3,1,1623,2374,192287⟩,
  ⟨1629504383,2,1,2,1604,102771,6424⟩,
  ⟨1630368875,1,1,1,1370,28657,28657⟩,
  ⟨1630993070,3,1,3,1625,192169,2373⟩,
  ⟨1631588309,4,1,4,1629,296739,1160⟩,
  ⟨1632452477,2,2,1,1607,6418,102675⟩,
  ⟨1632999216,3,1,3,1627,192051,2371⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block33_cover : Covers 1583717847 1632999215 :=
  chain_sound block33 (by decide +kernel)

def block34 : List Tile := [
  ⟨1633936534,1,1,1,1373,28625,28625⟩,
  ⟨1634591235,4,1,4,1632,296466,1159⟩,
  ⟨1635125753,1,1,1,1374,28615,28615⟩,
  ⟨1635818348,3,3,1,1630,2369,191874⟩,
  ⟨1636611299,2,1,2,1611,102548,6410⟩,
  ⟨1637504193,1,1,1,1376,28594,28594⟩,
  ⟨1638014580,3,1,3,1632,191756,2368⟩,
  ⟨1638693412,1,1,1,1377,28584,28584⟩,
  ⟨1639559605,2,2,1,1614,6404,102452⟩,
  ⟨1640020727,3,1,3,1634,191639,2366⟩,
  ⟨1641071851,1,1,1,1379,28563,28563⟩,
  ⟨1641837134,3,3,1,1636,2365,191522⟩,
  ⟨1642702940,2,1,2,1617,102357,6398⟩,
  ⟨1643450290,1,1,1,1381,28542,28542⟩,
  ⟨1644033018,3,1,3,1638,191405,2364⟩,
  ⟨1644733488,2,1,2,1619,102294,6394⟩,
  ⟨1645828728,1,1,1,1383,28522,28522⟩,
  ⟨1646666730,2,2,1,1621,6390,102231⟩,
  ⟨1647309491,4,4,1,1645,1154,295293⟩,
  ⟨1648207167,1,1,1,1385,28501,28501⟩,
  ⟨1648859050,3,3,1,1643,2360,191113⟩,
  ⟨1649712641,2,2,1,1624,6384,102136⟩,
  ⟨1650585607,1,1,1,1387,28480,28480⟩,
  ⟨1651054529,3,1,3,1645,190997,2358⟩,
  ⟨1651840403,2,1,2,1626,102074,6380⟩,
  ⟨1652314815,4,4,1,1650,1152,294845⟩,
  ⟨1653060675,3,1,3,1647,190881,2357⟩,
  ⟨1654153264,1,1,1,1390,28450,28450⟩,
  ⟨1654886224,2,1,2,1629,101980,6374⟩,
  ⟨1655342484,1,1,1,1391,28439,28439⟩,
  ⟨1656069894,3,1,3,1650,190708,2355⟩,
  ⟨1656916771,2,1,2,1631,101917,6370⟩,
  ⟨1657720922,1,1,1,1393,28419,28419⟩,
  ⟨1658321202,4,4,1,1656,1150,294310⟩,
  ⟨1659079112,3,1,3,1653,190534,2353⟩,
  ⟨1660099360,1,1,1,1395,28399,28399⟩,
  ⟨1660977866,2,1,2,1635,101792,6362⟩,
  ⟨1661617574,4,1,4,1659,294044,1149⟩,
  ⟨1662477799,1,1,1,1397,28378,28378⟩,
  ⟨1663091404,3,1,3,1657,190304,2350⟩,
  ⟨1663926887,2,2,1,1638,6357,101699⟩,
  ⟨1664856237,1,1,1,1399,28358,28358⟩,
  ⟨1665328648,4,4,1,1663,1148,293690⟩,
  ⟨1666100623,3,1,3,1660,190132,2348⟩,
  ⟨1666972797,2,2,1,1641,6351,101606⟩,
  ⟨1667623427,4,1,4,1665,293514,1147⟩,
  ⟨1668423894,1,1,1,1402,28328,28328⟩,
  ⟨1669109842,3,1,3,1663,189961,2346⟩,
  ⟨1669625378,4,1,4,1667,293338,1146⟩,
  ⟨1670115327,2,1,2,1644,101513,6345⟩,
  ⟨1670802333,1,1,1,1404,28307,28307⟩,
  ⟨1671335027,4,4,1,1669,1146,293162⟩,
  ⟨1672145874,2,1,2,1646,101452,6341⟩,
  ⟨1673180771,1,1,1,1406,28287,28287⟩,
  ⟨1674079917,2,2,1,1648,6337,101390⟩,
  ⟨1674630255,4,1,4,1672,292899,1145⟩,
  ⟨1675559209,1,1,1,1408,28267,28267⟩,
  ⟨1676206968,2,1,2,1650,101329,6334⟩,
  ⟨1676946686,3,3,1,1671,2340,189505⟩,
  ⟨1677937647,1,1,1,1410,28247,28247⟩,
  ⟨1678634157,4,1,4,1676,292549,1143⟩,
  ⟨1679252789,2,1,2,1653,101237,6328⟩,
  ⟨1680316085,1,1,1,1412,28227,28227⟩,
  ⟨1681187036,2,2,1,1655,6324,101175⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block34_cover : Covers 1632999215 1681187035 :=
  chain_sound block34 (by decide +kernel)

def block35 : List Tile := [
  ⟨1681962330,3,3,1,1676,2337,189223⟩,
  ⟨1682694523,1,1,1,1414,28207,28207⟩,
  ⟨1683347779,4,4,1,1681,1142,292113⟩,
  ⟨1684232944,2,2,1,1658,6318,101084⟩,
  ⟨1685072961,1,1,1,1416,28187,28187⟩,
  ⟨1685640985,4,1,4,1683,291940,1141⟩,
  ⟨1686359704,2,1,2,1660,101023,6314⟩,
  ⟨1687451399,1,1,1,1418,28167,28167⟩,
  ⟨1688294154,2,2,1,1662,6311,100962⟩,
  ⟨1688984230,3,3,1,1683,2332,188829⟩,
  ⟨1689829837,1,1,1,1420,28147,28147⟩,
  ⟨1690420798,2,1,2,1664,100901,6307⟩,
  ⟨1691177447,3,1,3,1685,188717,2330⟩,
  ⟨1692208274,1,1,1,1422,28128,28128⟩,
  ⟨1692996744,3,3,1,1687,2329,188605⟩,
  ⟨1693648789,4,1,4,1691,291248,1138⟩,
  ⟨1694586712,1,1,1,1424,28108,28108⟩,
  ⟨1695401270,2,2,1,1669,6297,100750⟩,
  ⟨1696192811,3,1,3,1690,188437,2327⟩,
  ⟨1696965150,1,1,1,1426,28088,28088⟩,
  ⟨1697652691,4,1,4,1695,290905,1137⟩,
  ⟨1698542986,2,1,2,1672,100660,6292⟩,
  ⟨1699343587,1,1,1,1428,28069,28069⟩,
  ⟨1700018641,3,3,1,1694,2324,188215⟩,
  ⟨1700655617,4,1,4,1698,290647,1136⟩,
  ⟨1701722025,1,1,1,1430,28049,28049⟩,
  ⟨1702604080,2,1,2,1676,100540,6284⟩,
  ⟨1703214322,3,1,3,1697,188048,2322⟩,
  ⟨1704100463,1,1,1,1432,28029,28029⟩,
  ⟨1704659519,4,1,4,1702,290306,1135⟩,
  ⟨1705554291,2,2,1,1679,6279,100450⟩,
  ⟨1706478900,1,1,1,1434,28010,28010⟩,
  ⟨1707226614,3,1,3,1701,187827,2319⟩,
  ⟨1707680447,2,1,2,1681,100390,6275⟩,
  ⟨1708374308,4,4,1,1706,1133,289965⟩,
  ⟨1709046791,3,3,1,1703,2318,187717⟩,
  ⟨1710046556,1,1,1,1437,27981,27981⟩,
  ⟨1710726268,2,1,2,1684,100300,6269⟩,
  ⟨1711377487,4,4,1,1709,1132,289711⟩,
  ⟨1712424994,1,1,1,1439,27961,27961⟩,
  ⟨1713059301,3,3,1,1707,2315,187496⟩,
  ⟨1713772088,2,1,2,1687,100211,6264⟩,
  ⟨1714803431,1,1,1,1441,27942,27942⟩,
  ⟨1715707309,2,2,1,1689,6260,100152⟩,
  ⟨1716382786,4,4,1,1714,1131,289288⟩,
  ⟨1717181869,1,1,1,1443,27922,27922⟩,
  ⟨1717833182,2,1,2,1691,100093,6256⟩,
  ⟨1718384906,4,4,1,1716,1130,289119⟩,
  ⟨1719078064,3,3,1,1713,2311,187168⟩,
  ⟨1719863729,2,1,2,1693,100034,6253⟩,
  ⟨1720749524,1,1,1,1446,27893,27893⟩,
  ⟨1721388083,4,4,1,1719,1129,288867⟩,
  ⟨1722087445,3,3,1,1716,2309,187004⟩,
  ⟨1723127961,1,1,1,1448,27874,27874⟩,
  ⟨1723924823,2,1,2,1697,99916,6245⟩,
  ⟨1724391261,4,4,1,1722,1128,288615⟩,
  ⟨1725506398,1,1,1,1450,27855,27855⟩,
  ⟨1726284998,3,1,3,1720,186787,2307⟩,
  ⟨1726970643,2,1,2,1700,99827,6240⟩,
  ⟨1727884835,1,1,1,1452,27836,27836⟩,
  ⟨1728395497,4,4,1,1726,1127,288280⟩,
  ⟨1729109332,3,3,1,1723,2304,186624⟩,
  ⟨1730016464,2,1,2,1703,99739,6234⟩,
  ⟨1730684881,4,1,4,1728,288113,1126⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block35_cover : Covers 1681187035 1730684880 :=
  chain_sound block35 (by decide +kernel)

def block36 : List Tile := [
  ⟨1731452491,1,1,1,1455,27807,27807⟩,
  ⟨1732118711,3,3,1,1726,2302,186462⟩,
  ⟨1732967434,2,2,1,1706,6229,99652⟩,
  ⟨1733830927,1,1,1,1457,27788,27788⟩,
  ⟨1734401847,4,4,1,1732,1125,287781⟩,
  ⟨1735128090,3,3,1,1729,2300,186300⟩,
  ⟨1736209364,1,1,1,1459,27769,27769⟩,
  ⟨1737028639,2,2,1,1710,6221,99535⟩,
  ⟨1737691709,4,1,4,1735,287532,1124⟩,
  ⟨1738587801,1,1,1,1461,27750,27750⟩,
  ⟨1739324946,3,1,3,1733,186085,2298⟩,
  ⟨1740169198,2,1,2,1713,99448,6216⟩,
  ⟨1740966238,1,1,1,1463,27731,27731⟩,
  ⟨1741409254,4,4,1,1739,1122,287201⟩,
  ⟨1742199745,2,1,2,1715,99390,6212⟩,
  ⟨1742696587,4,1,4,1740,287118,1122⟩,
  ⟨1743344675,1,1,1,1465,27712,27712⟩,
  ⟨1744230291,2,1,2,1717,99332,6209⟩,
  ⟨1744698538,4,1,4,1742,286953,1121⟩,
  ⟨1745723112,1,1,1,1467,27693,27693⟩,
  ⟨1746414542,4,4,1,1744,1121,286789⟩,
  ⟨1747276112,2,1,2,1720,99245,6203⟩,
  ⟨1748101548,1,1,1,1469,27674,27674⟩,
  ⟨1748702440,4,1,4,1746,286624,1120⟩,
  ⟨1749355675,3,1,3,1743,185550,2291⟩,
  ⟨1750227552,2,2,1,1723,6198,99159⟩,
  ⟨1750704391,4,1,4,1748,286460,1119⟩,
  ⟨1751669203,1,1,1,1472,27646,27646⟩,
  ⟨1752364894,3,1,3,1746,185391,2289⟩,
  ⟨1752858422,1,1,1,1473,27636,27636⟩,
  ⟨1753421942,4,4,1,1751,1119,286215⟩,
  ⟨1754288755,2,2,1,1727,6191,99044⟩,
  ⟨1755236858,1,1,1,1475,27618,27618⟩,
  ⟨1755709268,4,1,4,1753,286052,1118⟩,
  ⟨1756426077,1,1,1,1476,27608,27608⟩,
  ⟨1757196857,3,3,1,1751,2286,185126⟩,
  ⟨1757711219,4,1,4,1755,285889,1117⟩,
  ⟨1758804512,1,1,1,1478,27590,27590⟩,
  ⟨1759459393,2,1,2,1732,98901,6182⟩,
  ⟨1760206233,3,3,1,1754,2284,184967⟩,
  ⟨1761182949,1,1,1,1480,27571,27571⟩,
  ⟨1761715120,4,1,4,1759,285563,1116⟩,
  ⟨1762505214,2,1,2,1735,98815,6176⟩,
  ⟨1763561386,1,1,1,1482,27552,27552⟩,
  ⟨1764441761,2,2,1,1737,6173,98758⟩,
  ⟨1765221858,3,3,1,1759,2281,184704⟩,
  ⟨1765939822,1,1,1,1484,27534,27534⟩,
  ⟨1766566307,2,1,2,1739,98702,6169⟩,
  ⟨1767228108,3,3,1,1761,2279,184599⟩,
  ⟨1768318258,1,1,1,1486,27515,27515⟩,
  ⟨1768721948,4,1,4,1766,284997,1114⟩,
  ⟨1769612127,2,1,2,1742,98617,6164⟩,
  ⟨1770696694,1,1,1,1488,27497,27497⟩,
  ⟨1771548863,2,2,1,1744,6160,98560⟩,
  ⟨1772243731,3,3,1,1766,2276,184338⟩,
  ⟨1773075131,1,1,1,1490,27478,27478⟩,
  ⟨1773726826,4,1,4,1771,284594,1112⟩,
  ⟨1774594764,2,2,1,1747,6155,98475⟩,
  ⟨1775453567,1,1,1,1492,27460,27460⟩,
  ⟨1776256229,3,3,1,1770,2274,184129⟩,
  ⟨1776729752,4,1,4,1774,284354,1111⟩,
  ⟨1777832002,1,1,1,1494,27442,27442⟩,
  ⟨1778655964,2,2,1,1751,6148,98363⟩,
  ⟨1779447862,3,1,3,1773,183974,2272⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block36_cover : Covers 1730684880 1779447861 :=
  chain_sound block36 (by decide +kernel)

def block37 : List Tile := [
  ⟨1780210439,1,1,1,1496,27423,27423⟩,
  ⟨1780780134,2,1,2,1753,98307,6145⟩,
  ⟨1781454008,3,1,3,1775,183870,2270⟩,
  ⟨1781795407,2,1,2,1754,98279,6143⟩,
  ⟨1782588875,1,1,1,1498,27405,27405⟩,
  ⟨1783278099,3,3,1,1777,2269,183766⟩,
  ⟨1783825955,2,1,2,1756,98223,6139⟩,
  ⟨1784463226,3,1,3,1778,183715,2269⟩,
  ⟨1784967310,1,1,1,1500,27387,27387⟩,
  ⟨1785856501,2,1,2,1758,98167,6136⟩,
  ⟨1786469372,3,1,3,1780,183612,2267⟩,
  ⟨1787345747,1,1,1,1502,27368,27368⟩,
  ⟨1787887048,2,1,2,1760,98111,6132⟩,
  ⟨1788534965,1,1,1,1503,27359,27359⟩,
  ⟨1789296842,3,3,1,1783,2265,183457⟩,
  ⟨1789917594,2,1,2,1762,98055,6129⟩,
  ⟨1790913401,1,1,1,1505,27341,27341⟩,
  ⟨1791484736,3,1,3,1785,183354,2264⟩,
  ⟨1792102618,1,1,1,1506,27332,27332⟩,
  ⟨1792963414,2,1,2,1765,97972,6124⟩,
  ⟨1793490882,3,1,3,1787,183252,2263⟩,
  ⟨1794481054,1,1,1,1508,27314,27314⟩,
  ⟨1794993961,2,1,2,1767,97916,6120⟩,
  ⟨1795670272,1,1,1,1509,27305,27305⟩,
  ⟨1796318708,3,3,1,1790,2261,183098⟩,
  ⟨1797024508,2,1,2,1769,97861,6117⟩,
  ⟨1798048707,1,1,1,1511,27287,27287⟩,
  ⟨1798751212,4,1,4,1796,282607,1104⟩,
  ⟨1799509319,3,1,3,1793,182945,2259⟩,
  ⟨1800427143,1,1,1,1513,27269,27269⟩,
  ⟨1801085601,2,1,2,1773,97751,6110⟩,
  ⟨1801754138,4,1,4,1799,282371,1104⟩,
  ⟨1802805579,1,1,1,1515,27251,27251⟩,
  ⟨1803521610,3,1,3,1797,182741,2257⟩,
  ⟨1804131421,2,1,2,1776,97668,6105⟩,
  ⟨1805184014,1,1,1,1517,27233,27233⟩,
  ⟨1806069059,2,2,1,1778,6101,97613⟩,
  ⟨1806759016,4,1,4,1804,281979,1102⟩,
  ⟨1807562450,1,1,1,1519,27215,27215⟩,
  ⟨1808356188,3,3,1,1802,2253,182487⟩,
  ⟨1809207788,2,1,2,1781,97531,6096⟩,
  ⟨1809940886,1,1,1,1521,27197,27197⟩,
  ⟨1810543121,3,1,3,1804,182386,2252⟩,
  ⟨1811238334,2,1,2,1783,97476,6093⟩,
  ⟨1812319321,1,1,1,1523,27179,27179⟩,
  ⟨1813176154,2,2,1,1785,6089,97422⟩,
  ⟨1813765843,4,1,4,1811,281434,1100⟩,
  ⟨1814697757,1,1,1,1525,27161,27161⟩,
  ⟨1815378047,3,3,1,1809,2249,182134⟩,
  ⟨1816222052,2,2,1,1788,6084,97340⟩,
  ⟨1817076193,1,1,1,1527,27143,27143⟩,
  ⟨1817769745,4,1,4,1815,281123,1099⟩,
  ⟨1818567704,3,1,3,1812,181983,2247⟩,
  ⟨1819454627,1,1,1,1529,27126,27126⟩,
  ⟨1820283249,2,2,1,1792,6077,97231⟩,
  ⟨1820772671,4,1,4,1818,280891,1098⟩,
  ⟨1821833063,1,1,1,1531,27108,27108⟩,
  ⟨1822579995,3,1,3,1816,181782,2245⟩,
  ⟨1823421615,2,1,2,1795,97150,6072⟩,
  ⟨1824211498,1,1,1,1533,27090,27090⟩,
  ⟨1824776573,4,1,4,1822,280583,1097⟩,
  ⟨1825589213,3,1,3,1819,181633,2243⟩,
  ⟨1826589933,1,1,1,1535,27073,27073⟩,
  ⟨1827482707,2,1,2,1799,97042,6066⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block37_cover : Covers 1779447861 1827482706 :=
  chain_sound block37 (by decide +kernel)

def block38 : List Tile := [
  ⟨1827779499,4,1,4,1825,280352,1096⟩,
  ⟨1828497981,2,1,2,1800,97015,6064⟩,
  ⟨1828968368,1,1,1,1537,27055,27055⟩,
  ⟨1829601505,3,1,3,1823,181433,2240⟩,
  ⟨1830436239,2,2,1,1802,6061,96961⟩,
  ⟨1831346804,1,1,1,1539,27037,27037⟩,
  ⟨1831783402,4,1,4,1829,280045,1094⟩,
  ⟨1832559074,2,1,2,1804,96907,6057⟩,
  ⟨1832784377,4,1,4,1830,279969,1094⟩,
  ⟨1833725238,1,1,1,1541,27020,27020⟩,
  ⟨1834589621,2,1,2,1806,96853,6054⟩,
  ⟨1834914456,1,1,1,1542,27011,27011⟩,
  ⟨1835619942,3,1,3,1829,181135,2237⟩,
  ⟨1836528032,2,2,1,1808,6050,96800⟩,
  ⟨1837292891,1,1,1,1544,26994,26994⟩,
  ⟨1837789254,4,1,4,1835,279587,1093⟩,
  ⟨1838650714,2,1,2,1810,96746,6047⟩,
  ⟨1839671326,1,1,1,1546,26976,26976⟩,
  ⟨1840456103,3,3,1,1834,2234,180888⟩,
  ⟨1840860544,1,1,1,1547,26967,26967⟩,
  ⟨1841696534,2,1,2,1813,96666,6042⟩,
  ⟨1842462346,3,3,1,1836,2232,180790⟩,
  ⟨1843238979,1,1,1,1549,26950,26950⟩,
  ⟨1843795107,4,1,4,1841,279131,1091⟩,
  ⟨1844650422,2,2,1,1816,6037,96586⟩,
  ⟨1845617413,1,1,1,1551,26933,26933⟩,
  ⟨1845824586,3,2,3,3528,119913,23687⟩,
  ⟨1846806631,1,1,1,1552,26924,26924⟩,
  ⟨1847696317,2,2,1,1819,6032,96507⟩,
  ⟨1848481075,3,3,1,1842,2229,180495⟩,
  ⟨1849185065,1,1,1,1554,26907,26907⟩,
  ⟨1849818720,2,1,2,1821,96454,6029⟩,
  ⟨1850524151,4,4,1,1848,1089,278602⟩,
  ⟨1851563501,1,1,1,1556,26889,26889⟩,
  ⟨1851849266,2,1,2,1823,96401,6026⟩,
  ⟨1852752718,1,1,1,1557,26881,26881⟩,
  ⟨1853496681,3,3,1,1847,2226,180251⟩,
  ⟨1853941935,1,1,1,1558,26872,26872⟩,
  ⟨1854803406,2,2,1,1826,6021,96322⟩,
  ⟨1855502924,3,3,1,1849,2225,180153⟩,
  ⟨1856320370,1,1,1,1560,26855,26855⟩,
  ⟨1856925633,2,1,2,1828,96269,6017⟩,
  ⟨1857687545,3,1,3,1851,180056,2223⟩,
  ⟨1858698804,1,1,1,1562,26838,26838⟩,
  ⟨1859515408,3,3,1,1853,2222,179958⟩,
  ⟨1859971453,2,1,2,1831,96190,6012⟩,
  ⟨1861077240,1,1,1,1564,26820,26820⟩,
  ⟨1861910495,2,2,1,1833,6009,96137⟩,
  ⟨1862702909,3,1,3,1856,179813,2220⟩,
  ⟨1863455674,1,1,1,1566,26803,26803⟩,
  ⟨1864032545,2,1,2,1835,96085,6006⟩,
  ⟨1864709054,3,1,3,1858,179716,2219⟩,
  ⟨1865834109,1,1,1,1568,26786,26786⟩,
  ⟨1866540952,4,4,1,1864,1084,277404⟩,
  ⟨1867078365,2,1,2,1838,96007,6001⟩,
  ⟨1867718273,3,1,3,1861,179571,2217⟩,
  ⟨1868212543,1,1,1,1570,26769,26769⟩,
  ⟨1869108912,2,1,2,1840,95954,5998⟩,
  ⟨1869820468,4,1,4,1867,277181,1083⟩,
  ⟨1870590978,1,1,1,1572,26752,26752⟩,
  ⟨1871139459,2,1,2,1842,95902,5994⟩,
  ⟨1871822418,4,1,4,1869,277033,1083⟩,
  ⟨1872555977,3,3,1,1866,2214,179330⟩,
  ⟨1873170005,2,1,2,1844,95850,5991⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block38_cover : Covers 1827482706 1873170004 :=
  chain_sound block38 (by decide +kernel)

def block39 : List Tile := [
  ⟨1874158629,1,1,1,1575,26727,26727⟩,
  ⟨1874825345,4,1,4,1872,276810,1082⟩,
  ⟨1875565338,3,3,1,1869,2213,179186⟩,
  ⟨1876537063,1,1,1,1577,26710,26710⟩,
  ⟨1877231098,2,1,2,1848,95747,5985⟩,
  ⟨1877828271,4,1,4,1875,276589,1081⟩,
  ⟨1878915498,1,1,1,1579,26693,26693⟩,
  ⟨1879577819,3,3,1,1873,2210,178995⟩,
  ⟨1880276917,2,1,2,1851,95669,5980⟩,
  ⟨1881293932,1,1,1,1581,26676,26676⟩,
  ⟨1881832173,4,1,4,1879,276294,1080⟩,
  ⟨1882587179,3,3,1,1876,2209,178852⟩,
  ⟨1883672367,1,1,1,1583,26659,26659⟩,
  ⟨1884338011,2,1,2,1855,95566,5973⟩,
  ⟨1884861583,1,1,1,1584,26651,26651⟩,
  ⟨1885596539,3,3,1,1879,2207,178709⟩,
  ⟨1886368557,2,1,2,1857,95514,5970⟩,
  ⟨1887240018,1,1,1,1586,26634,26634⟩,
  ⟨1887838026,4,1,4,1885,275854,1078⟩,
  ⟨1888605898,3,3,1,1882,2205,178567⟩,
  ⟨1889618452,1,1,1,1588,26617,26617⟩,
  ⟨1890429650,2,1,2,1861,95412,5964⟩,
  ⟨1890840952,4,1,4,1888,275635,1077⟩,
  ⟨1891615258,3,3,1,1885,2203,178424⟩,
  ⟨1892460197,2,1,2,1863,95360,5960⟩,
  ⟨1893186103,1,1,1,1591,26592,26592⟩,
  ⟨1893843878,4,1,4,1891,275416,1076⟩,
  ⟨1894624617,3,3,1,1888,2202,178283⟩,
  ⟨1895564538,1,1,1,1593,26575,26575⟩,
  ⟨1896430621,2,2,1,1867,5954,95258⟩,
  ⟨1896846805,4,1,4,1894,275198,1075⟩,
  ⟨1897942971,1,1,1,1595,26559,26559⟩,
  ⟨1898637095,3,3,1,1892,2199,178094⟩,
  ⟨1899476513,2,2,1,1870,5949,95182⟩,
  ⟨1900321405,1,1,1,1597,26542,26542⟩,
  ⟨1900850706,4,1,4,1898,274908,1074⟩,
  ⟨1901646453,3,3,1,1895,2197,177953⟩,
  ⟨1902699840,1,1,1,1599,26525,26525⟩,
  ⟨1903537703,2,2,1,1874,5943,95080⟩,
  ⟨1903889056,1,1,1,1600,26517,26517⟩,
  ⟨1904655811,3,3,1,1898,2196,177812⟩,
  ⟨1905568298,2,2,1,1876,5940,95029⟩,
  ⟨1906267491,1,1,1,1602,26500,26500⟩,
  ⟨1906856558,4,1,4,1904,274474,1073⟩,
  ⟨1907689294,2,1,2,1878,94979,5937⟩,
  ⟨1908645924,1,1,1,1604,26484,26484⟩,
  ⟨1909064132,3,3,2,3649,23291,117908⟩,
  ⟨1909847331,3,1,3,1903,177579,2193⟩,
  ⟨1910735114,2,1,2,1881,94903,5932⟩,
  ⟨1911156358,3,3,2,3653,23278,117844⟩,
  ⟨1912213575,1,1,1,1607,26459,26459⟩,
  ⟨1912862411,4,1,4,1910,274043,1071⟩,
  ⟨1913690676,2,2,1,1884,5927,94827⟩,
  ⟨1914592008,1,1,1,1609,26443,26443⟩,
  ⟨1914867169,3,2,3,3660,117731,23256⟩,
  ⟨1915781225,1,1,1,1610,26435,26435⟩,
  ⟨1915913269,3,2,3,3662,117699,23250⟩,
  ⟨1916970443,1,1,1,1611,26426,26426⟩,
  ⟨1917842026,2,1,2,1888,94727,5921⟩,
  ⟨1918159660,1,1,1,1612,26418,26418⟩,
  ⟨1918874986,3,1,3,1912,177160,2188⟩,
  ⟨1919782458,2,2,1,1890,5918,94677⟩,
  ⟨1920538093,1,1,1,1614,26402,26402⟩,
  ⟨1920887846,2,1,2,1891,94652,5916⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block39_cover : Covers 1873170004 1920887845 :=
  chain_sound block39 (by decide +kernel)

def block40 : List Tile := [
  ⟨1921727309,1,1,1,1615,26394,26394⟩,
  ⟨1922140546,3,3,2,3674,23212,117507⟩,
  ⟨1922918392,2,1,2,1893,94602,5913⟩,
  ⟨1923715069,3,3,1,1917,2185,176929⟩,
  ⟨1924105744,1,1,1,1617,26377,26377⟩,
  ⟨1924948939,2,1,2,1895,94552,5910⟩,
  ⟨1925721306,3,3,1,1919,2184,176837⟩,
  ⟨1926484177,1,1,1,1619,26361,26361⟩,
  ⟨1926979485,2,1,2,1897,94502,5907⟩,
  ⟨1927727543,3,3,1,1921,2183,176745⟩,
  ⟨1927994758,2,1,2,1898,94477,5905⟩,
  ⟨1928862610,1,1,1,1621,26345,26345⟩,
  ⟨1929010031,2,1,2,1899,94452,5904⟩,
  ⟨1930051827,1,1,1,1622,26337,26337⟩,
  ⟨1930950725,2,2,1,1901,5901,94402⟩,
  ⟨1931740016,3,3,1,1925,2180,176561⟩,
  ⟨1932430261,1,1,1,1624,26320,26320⟩,
  ⟨1933071123,2,1,2,1903,94353,5898⟩,
  ⟨1933746253,3,3,1,1927,2179,176469⟩,
  ⟨1934808695,1,1,1,1626,26304,26304⟩,
  ⟨1935216958,3,3,2,3699,23133,117109⟩,
  ⟨1936116943,2,1,2,1906,94278,5893⟩,
  ⟨1937187128,1,1,1,1628,26288,26288⟩,
  ⟨1938057801,2,2,1,1908,5890,94229⟩,
  ⟨1938761843,3,3,1,1932,2176,176241⟩,
  ⟨1939565561,1,1,1,1630,26272,26272⟩,
  ⟨1940178036,2,1,2,1910,94180,5887⟩,
  ⟨1940942588,3,1,3,1934,176150,2175⟩,
  ⟨1941943994,1,1,1,1632,26256,26256⟩,
  ⟨1942620556,4,4,1,1940,1063,271916⟩,
  ⟨1943223856,2,1,2,1913,94106,5882⟩,
  ⟨1944322428,1,1,1,1634,26240,26240⟩,
  ⟨1945164877,2,2,1,1915,5879,94057⟩,
  ⟨1945957952,3,1,3,1939,175922,2172⟩,
  ⟨1946700861,1,1,1,1636,26224,26224⟩,
  ⟨1947284948,2,1,2,1917,94008,5876⟩,
  ⟨1947964098,3,1,3,1941,175832,2171⟩,
  ⟨1949079294,1,1,1,1638,26208,26208⟩,
  ⟨1949796139,3,3,1,1943,2170,175741⟩,
  ⟨1950330768,2,1,2,1920,93934,5871⟩,
  ⟨1950973316,3,1,3,1944,175696,2170⟩,
  ⟨1951629962,4,4,1,1949,1060,271287⟩,
  ⟨1952646944,1,1,1,1641,26184,26184⟩,
  ⟨1953376587,2,1,2,1923,93861,5867⟩,
  ⟨1953982534,3,1,3,1947,175561,2168⟩,
  ⟨1955025377,1,1,1,1643,26168,26168⟩,
  ⟨1955814844,3,3,1,1949,2167,175470⟩,
  ⟨1956422407,2,1,2,1926,93788,5862⟩,
  ⟨1957403811,1,1,1,1645,26152,26152⟩,
  ⟨1957994825,3,1,3,1951,175381,2166⟩,
  ⟨1958637274,4,4,1,1956,1058,270801⟩,
  ⟨1959468225,2,1,2,1929,93715,5858⟩,
  ⟨1960000971,3,1,3,1953,175291,2165⟩,
  ⟨1960971461,1,1,1,1648,26128,26128⟩,
  ⟨1961640407,4,4,1,1959,1058,270594⟩,
  ⟨1962514045,2,1,2,1932,93642,5853⟩,
  ⟨1963349894,1,1,1,1650,26112,26112⟩,
  ⟨1964013263,3,1,3,1957,175111,2162⟩,
  ⟨1964643539,4,4,1,1962,1057,270387⟩,
  ⟨1965728327,1,1,1,1652,26096,26096⟩,
  ⟨1966575138,2,1,2,1936,93545,5847⟩,
  ⟨1967022480,3,1,3,1960,174977,2161⟩,
  ⟨1968106759,1,1,1,1654,26081,26081⟩,
  ⟨1968855367,3,3,1,1962,2160,174888⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block40_cover : Covers 1920887845 1968855366 :=
  chain_sound block40 (by decide +kernel)

def block41 : List Tile := [
  ⟨1969620957,2,1,2,1939,93473,5843⟩,
  ⟨1970485192,1,1,1,1656,26065,26065⟩,
  ⟨1971034771,3,1,3,1964,174799,2159⟩,
  ⟨1971674409,1,1,1,1657,26057,26057⟩,
  ⟨1972577876,2,2,1,1942,5838,93401⟩,
  ⟨1973040918,3,1,3,1966,174710,2157⟩,
  ⟨1974052842,1,1,1,1659,26041,26041⟩,
  ⟨1974874068,3,3,1,1968,2156,174621⟩,
  ⟨1975712595,2,1,2,1945,93329,5834⟩,
  ⟨1976431274,1,1,1,1661,26026,26026⟩,
  ⟨1977053209,3,1,3,1970,174533,2155⟩,
  ⟨1977743142,2,1,2,1947,93281,5831⟩,
  ⟨1978809708,1,1,1,1663,26010,26010⟩,
  ⟨1979684948,2,2,1,1949,5828,93233⟩,
  ⟨1980062426,3,1,3,1973,174400,2154⟩,
  ⟨1981188141,1,1,1,1665,25994,25994⟩,
  ⟨1981895884,3,3,1,1975,2152,174312⟩,
  ⟨1982730836,2,2,1,1952,5823,93161⟩,
  ⟨1983566573,1,1,1,1667,25979,25979⟩,
  ⟨1984074718,3,1,3,1977,174223,2151⟩,
  ⟨1984850054,2,1,2,1954,93113,5820⟩,
  ⟨1985945006,1,1,1,1669,25963,25963⟩,
  ⟨1986792019,2,2,1,1956,5817,93066⟩,
  ⟨1987134223,1,1,1,1670,25955,25955⟩,
  ⟨1987914583,3,3,1,1981,2149,174047⟩,
  ⟨1988822611,2,2,1,1958,5814,93018⟩,
  ⟨1989512655,1,1,1,1672,25940,25940⟩,
  ⟨1990093155,3,1,3,1983,173960,2148⟩,
  ⟨1990941693,2,1,2,1960,92971,5811⟩,
  ⟨1991891088,1,1,1,1674,25924,25924⟩,
  ⟨1992278536,3,2,3,3808,115421,22800⟩,
  ⟨1993102373,3,1,3,1986,173828,2147⟩,
  ⟨1993987511,2,1,2,1963,92900,5807⟩,
  ⟨1994674839,4,4,1,1992,1049,268343⟩,
  ⟨1995458737,1,1,1,1677,25901,25901⟩,
  ⟨1996111591,3,1,3,1989,173697,2145⟩,
  ⟨1996944975,2,2,1,1966,5802,92829⟩,
  ⟨1997837169,1,1,1,1679,25886,25886⟩,
  ⟨1998117737,3,1,3,1991,173610,2144⟩,
  ⟨1999026386,1,1,1,1680,25878,25878⟩,
  ⟨1999680051,4,4,1,1997,1047,268007⟩,
  ⟨2000215602,1,1,1,1681,25870,25870⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem block41_cover : Covers 1968855366 2000000000 :=
  chain_sound block41 (by decide +kernel)

theorem small : Covers 170600000 2000000000 :=
  (join (join (join (join (join (join block0_cover block1_cover) (join block2_cover block3_cover)) (join (join block4_cover block5_cover) (join block6_cover block7_cover))) (join (join (join block8_cover block9_cover) (join block10_cover block11_cover)) (join (join block12_cover block13_cover) (join block14_cover block15_cover)))) (join (join (join (join block16_cover block17_cover) (join block18_cover block19_cover)) (join (join block20_cover block21_cover) (join block22_cover block23_cover))) (join (join (join block24_cover block25_cover) (join block26_cover block27_cover)) (join (join block28_cover block29_cover) (join block30_cover block31_cover))))) (join (join (join (join block32_cover block33_cover) (join block34_cover block35_cover)) (join (join block36_cover block37_cover) (join block38_cover block39_cover))) (join block40_cover block41_cover)))

end Tilt

noncomputable section
namespace Tilt
open OMA.S_oeis_a129011

/-- The two orientations cover every phase except a small neighborhood of the integers. -/
theorem near {T l : ℝ} {N k H : ℕ}
    (hT : 81*T^4=256*N) (g : Gauge T k 1 l)
    (a : safe k k 1 H 10000 500000) (b : safe k 1 k H 500000 10000)
    (hH : (H:ℝ) ≤ l) (miss : ¬ ∃ i j, OMA.S_oeis_a129011.a i+OMA.S_oeis_a129011.a j=N) :
    ∃ n : ℕ, |l-(n:ℝ)| < 1/100 := by
  let h := ⌊l⌋₊
  have low : (h:ℝ) ≤ l := Nat.floor_le g.1
  have high : l < (h:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases L : l < (h:ℝ)+1/100
  · exact ⟨h,abs_lt.mpr (by constructor <;> linarith only [low,L])⟩
  by_cases U : (h:ℝ)+1-1/100 < l
  · exact ⟨h+1,abs_lt.mpr (by push_cast; constructor <;> linarith only [high,U])⟩
  exfalso
  apply miss
  rcases le_total l ((h:ℝ)+1/2) with p|p
  · apply solve (h:=h) hT g a hH <;> norm_num [grid] <;> linarith only [L,U,p]
  · apply solve (h:=h) hT (gauge_swap g) b hH <;> norm_num [grid] <;> linarith only [L,U,p]

def micro : ℕ := 1000000000000

abbrev strip (A k p : ℕ) :=
  safe k k 1 (9*k^3) 10000 500000 ∧ safe k 1 k (9*k^3) 500000 10000 ∧
  (k^4+1^4)*p^4 ≤ (micro*k*1)^4 ∧ (micro*k*1)^4 ≤ (k^4+1^4)*(p+1)^4 ∧
  (9*k^3)*micro ≤ A*p

set_option maxHeartbeats 0 in
theorem strip_sound {T : ℝ} {A k p N : ℕ}
    (hT : 81*T^4=256*N) (hA : (A:ℝ) ≤ T)
    (s : strip A k p) (miss : ¬ ∃ i j, a i+a j=N) :
    ∃ (l : ℝ) (i : ℕ), T*p ≤ l*micro ∧ l*micro ≤ T*(p+1) ∧ |l-(i:ℝ)|<1/100 := by
  obtain ⟨sa,sb,pl,pu,hp⟩ := s
  obtain ⟨x,g⟩ := gauge_exists (T:=1) (v:=1) sa.1
  obtain ⟨L,U⟩ := window sa.1 g (t:=micro) (by simp : (micro:ℝ) ≤ micro*(1:ℝ))
    (by simp : (micro:ℝ)*1 ≤ micro) pl pu
  push_cast at U
  have tp : 0 ≤ T := (Nat.cast_nonneg _).trans hA
  have j : Gauge T k 1 (T*x) := by
    refine ⟨mul_nonneg tp g.1,?_⟩
    linarith only [congrArg (fun z : ℝ => z*T^4) g.2]
  have LL : T*p ≤ T*x*micro := by linarith only [mul_le_mul_of_nonneg_left L tp]
  have UU : T*x*micro ≤ T*(p+1) := by linarith only [mul_le_mul_of_nonneg_left U tp]
  have H : ((9*k^3:ℕ):ℝ) ≤ T*x := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0 < micro by decide) : (0:ℝ) < micro)
    exact le_trans (by exact_mod_cast hp : ((9*k^3:ℕ):ℝ)*micro ≤ (A:ℝ)*p)
      ((mul_le_mul_of_nonneg_right hA (by positivity)).trans LL)
  obtain ⟨i,I⟩ := near hT j sa sb H miss
  exact ⟨T*x,i,LL,UU,I⟩

abbrev pair (A B k p q : ℕ) :=
  strip A k p ∧ strip A (k+1) q ∧ p+1 ≤ q ∧
  A*(p+1)+20000000000 ≤ A*q ∧ B*(q+1) ≤ B*p+980000000000

set_option maxHeartbeats 0 in
theorem pair_sound {A B k p q : ℕ} (ok : pair A B k p q) :
    Covers (grid*A) (grid*B) := by
  intro T N hT L U
  rw [Nat.cast_mul] at L U
  have hA := le_of_mul_le_mul_left L gpos
  have hB := le_of_mul_le_mul_left U gpos
  obtain ⟨p0,q0,pq,lo,hi⟩ := ok
  by_contra miss
  obtain ⟨x,i,xL,xU,ix⟩ := strip_sound hT hA p0 miss
  obtain ⟨y,j,yL,yU,jy⟩ := strip_sound hT hA q0 miss
  have pq' : (p:ℝ)+1 ≤ q := by exact_mod_cast pq
  have lo' : (A:ℝ)*(p+1)+20000000000 ≤ (A:ℝ)*q := by exact_mod_cast lo
  have hi' : (B:ℝ)*(q+1) ≤ (B:ℝ)*p+980000000000 := by exact_mod_cast hi
  have x1 : T*(p+1)+20000000000 ≤ T*q := by
    linarith only [lo',mul_le_mul_of_nonneg_left pq' (sub_nonneg.mpr hA)]
  have x2 : T*(q+1) ≤ T*p+980000000000 := by
    linarith only [hi',mul_le_mul_of_nonneg_left (by linarith : (p:ℝ) ≤ q+1) (sub_nonneg.mpr hB)]
  norm_num [micro] at xL xU yL yU
  rcases le_or_gt j i with h|h
  · have ij : (j:ℝ) ≤ i := by exact_mod_cast h
    linarith only [ij,(abs_lt.mp ix).1,(abs_lt.mp jy).2,xU,yL,x1]
  · have ij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
    linarith only [ij,(abs_lt.mp ix).2,(abs_lt.mp jy).1,xL,yU,x2]

theorem large : Covers 2000000000 1400000000000 :=
  join (pair_sound (by decide +kernel : pair 2000 4000 5 999600399520 999807191738))
  (join (pair_sound (by decide +kernel : pair 4000 9000 6 999807191738 999895903813))
  (join (pair_sound (by decide +kernel : pair 9000 30000 8 999938974155 999961899681))
  (join (pair_sound (by decide +kernel : pair 30000 170000 12 999987944036 999991246996))
  (join (pair_sound (by decide +kernel : pair 170000 800000 16 999996185339 999997006763))
        (pair_sound (by decide +kernel : pair 800000 1400000 20 999998437506 999998714531)) ))))

end Tilt
end

namespace Tilt
open OMA.S_oeis_a129011

theorem middle {N : ℕ} (n0 : 2^28 < N) (n1 : N < 2^80) :
    ∃ i j, a i+a j=N := by
  let R := (N:ℝ)^(1/4:ℝ)
  have rp : 0 ≤ R := by unfold R; positivity
  have r4 : R^4=N := by unfold R; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have L : 128 ≤ R := by
    apply (pow_le_pow_iff_left₀ (by norm_num) rp (by decide : 4 ≠ 0)).mp
    rw [r4]
    exact_mod_cast (show (128:ℕ)^4 ≤ N by exact n0.le)
  have U : R ≤ 1048576 := by
    apply (pow_le_pow_iff_left₀ rp (by norm_num) (by decide : 4 ≠ 0)).mp
    rw [r4]
    exact_mod_cast (show N ≤ (1048576:ℕ)^4 by exact n1.le)
  refine join small large (T:=4/3*R) ?_ ?_ ?_
  · linarith only [r4]
  · norm_num [grid]; linarith only [L]
  · norm_num [grid]; linarith only [U]

end Tilt

theorem OMA.solution : OMA.R_oeis_a129011_R1.H2 := by
  intro N _ _ n0 n1 _ _ _ _ _ _
  exact Churchhouse.segment_of_representation (Tilt.middle n0 n1)
