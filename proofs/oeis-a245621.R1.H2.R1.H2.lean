import OMAReductions.R_oeis_a245621_R1_H2_R1

-- Credit: @damred
/-!
We rule out the whole class j = 4 (mod 9), without using a height bound.
In the cubic order with t³ = 1 + t + t² the element (j+1) + (2j+1)t
has norm k³.  A norm-Euclidean descent gives it as a cube times a
unit. This first step is also used in my proof for the neighbouring
class j = 3 (mod 9); it is included here to make this file standalone.

For j = 4 (mod 9) the surviving unit is t, giving the plane cubic
F(x,u,z)=0 with D(x,u,z)=1, where u=y+z. Two charts on this cubic
yield a point (U,V) on V²=U³+297. The local conditions at 2 and 3
have two independent consequences:

* A Jacobi-symbol argument forces U−57 not to be a nonzero square at 229.
* Explicit descents in the quadratic orders of discriminants 33 and -11
  force the third intersection with the line through (-6,-9) to have its
  second coordinate S in a very small set modulo 229.

The finite tables below show that these conditions are incompatible with
D=1. No generators of a Mordell–Weil group or height estimates are used.
-/

namespace Tribonacci229

/-- Coordinates in the basis 1, t, t². -/
structure E where
  x : ℤ
  y : ℤ
  z : ℤ

def mul (u v : E) : E :=
  ⟨u.x*v.x + u.z*v.y + (u.y+u.z)*v.z,
    u.y*v.x + (u.x+u.z)*v.y + (u.y+2*u.z)*v.z,
    u.z*v.x + (u.y+u.z)*v.y + (u.x+u.y+2*u.z)*v.z⟩

def e : E := ⟨1,0,0⟩
def t : E := ⟨0,1,0⟩
def cube (u : E) : E := mul (mul u u) u
def sc (a : ℤ) (u : E) : E := ⟨a*u.x,a*u.y,a*u.z⟩
def sub (u v : E) : E := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def adj (u : E) : E :=
  ⟨u.x^2+u.x*u.y+3*u.x*u.z-u.y^2-2*u.y*u.z,
    -u.x*u.y-u.y^2-u.y*u.z+2*u.z^2,
    -u.x*u.z+u.y^2+u.y*u.z-u.z^2⟩

def N (u : E) : ℤ := u.x^3+u.x^2*u.y+3*u.x^2*u.z-u.x*u.y^2-4*u.x*u.y*u.z-
    u.x*u.z^2+u.y^3+u.y^2*u.z-u.y*u.z^2+u.z^3
def L (r : ℝ) (u : E) : ℝ := u.x+u.y*r+u.z*r^2
def ev (a : ℤ) (u : E) : ℤ := u.x+u.y*a+u.z*a^2

lemma ext {u v : E} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

lemma assoc (u v w : E) : mul (mul u v) w = mul u (mul v w) := by
  apply ext <;> simp only [mul] <;> ring

lemma comm (u v : E) : mul u v = mul v u := by
  apply ext <;> simp only [mul] <;> ring

lemma mul_e (u : E) : mul u e = u := by
  apply ext <;> simp [mul,e]

lemma mul_adj (u : E) : mul u (adj u) = sc (N u) e := by
  apply ext <;> simp only [mul,adj,sc,N,e] <;> ring

lemma mul_cube (u v : E) : cube (mul u v) = mul (cube u) (cube v) := by
  simp only [cube]
  grind [assoc,comm]

lemma N_sc (a : ℤ) (u : E) : N (sc a u) = a^3*N u := by
  simp only [N,sc]; ring

set_option maxHeartbeats 1000000 in
lemma N_mul (u v : E) : N (mul u v) = N u * N v := by
  simp only [N,mul]; ring

lemma N_cube (u : E) : N (cube u) = (N u)^3 := by
  rw [cube, N_mul, N_mul]; ring

lemma L_mul {r : ℝ} (hr : r^3-r^2-r-1=0) (u v : E) :
    L r (mul u v) = L r u * L r v := by
  simp only [L,mul]; push_cast
  linear_combination -(u.z * v.y + u.y * v.z + u.z * v.z * (r+1)) * hr

lemma ev_mul (a : ℤ) (u v : E) :
    ev a (mul u v) = ev a u * ev a v -
      (u.z*v.y+u.y*v.z+u.z*v.z*(a+1)) * (a^3-a^2-a-1) := by
  simp only [ev,mul]; ring

lemma N_zero (u : E) (h : N u = 0) : u = sc 0 e := by
  have key : ∀ x y z : ZMod 3,
      x^3+x^2*y+3*x^2*z-x*y^2-4*x*y*z-x*z^2+y^3+y^2*z-y*z^2+z^3 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by decide
  have hm := congrArg (Int.cast : ℤ → ZMod 3) h
  simp only [N] at hm
  push_cast at hm
  obtain ⟨hx,hy,hz⟩ := key _ _ _ hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  norm_num at ha hb hc
  by_cases hu : u = sc 0 e
  · exact hu
  let v : E := ⟨a,b,c⟩
  have hsc : u = sc 3 v := ext ha hb hc
  rw [hsc, N_sc] at h
  have hv := N_zero v (by omega)
  rw [hsc,hv]
  rfl
termination_by u.x.natAbs + u.y.natAbs + u.z.natAbs
decreasing_by
  have hne : ¬(u.x=0 ∧ u.y=0 ∧ u.z=0) := fun h => hu (ext h.1 h.2.1 h.2.2)
  omega

/-- The basis 1,t,t²−t has an open norm-unit ball containing the
closed coefficient cube with side length one. -/
def F (x y z : ℝ) : ℝ :=
  x^3+2*x^2*z+2*x*z^2+2*z^3+(x^2-2*x*z)*y-(x+2*z)*y^2+y^3

private lemma halfBox {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : |F x y z| < 8 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  have x2 : x^2 ≤ 1 := by nlinarith
  have y2 : y^2 ≤ 1 := by nlinarith
  have z2 : z^2 ≤ 1 := by nlinarith
  have z3 : z^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right z2 hz]
  have y3 : y^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right yu (sq_nonneg y)]
  have ly3 : -1 ≤ y^3 := by nlinarith [mul_le_mul_of_nonneg_right yl (sq_nonneg y)]
  let b := x^3+2*x^2*z+2*x*z^2+2*z^3
  change |b+(x^2-2*x*z)*y-(x+2*z)*y^2+y^3| < 8
  by_cases hp : 0 ≤ x
  · have hb : 0 ≤ b := by dsimp [b]; positivity
    have ub : b ≤ 7 := by
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
        mul_le_mul_of_nonneg_right hz' (sq_nonneg x),
        mul_le_mul_of_nonneg_right hu (sq_nonneg z)]
    have d : |x^2 - 2*x*z| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-z)]
    have dy : |(x^2-2*x*z)*y| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ d (abs_nonneg _) hy
    obtain ⟨ly,uy⟩ := abs_le.mp dy
    have q : 0 ≤ (x+2*z)*y^2 := by positivity
    apply abs_lt.mpr
    constructor
    · have hq : (x+2*z)*y^2 ≤ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right (show x+2*z ≤ 3 by linarith) (sq_nonneg y)]
      linarith
    rcases lt_or_ge y 0 with hn|hn
    · have : y^3 < 0 := by nlinarith [mul_neg_of_neg_of_pos hn (sq_pos_of_neg hn)]
      linarith
    by_cases hz2 : 2*z ≤ 1
    · have : b ≤ 5 := by
        dsimp [b]
        nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
          mul_le_mul_of_nonneg_right hz2 (sq_nonneg x),
          mul_le_mul_of_nonneg_right hu (sq_nonneg z),
          mul_le_mul_of_nonneg_right hz2 (sq_nonneg z)]
      linarith
    have hxy : (x^2-2*x*z)*y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hn
    nlinarith [mul_le_mul_of_nonneg_right (show y ≤ x+2*z by linarith) (sq_nonneg y)]
  have hd : 0 ≤ x^2-2*x*z := by nlinarith
  have hd' : x^2-2*x*z ≤ 3 := by nlinarith
  have hq := mul_le_mul_of_nonneg_right (show x+2*z ≤ 2 by linarith) (sq_nonneg y)
  have hq' := mul_le_mul_of_nonneg_right (show -1 ≤ x+2*z by linarith) (sq_nonneg y)
  have haux : 0 ≤ x^2+x*z+z^2 := by nlinarith [sq_nonneg (x+z)]
  have haux' : x^2+x*z+z^2 ≤ 1 := by
    rcases le_total (-x) z with h|h <;> nlinarith
  have hid : b = z^3 + (z+x)*(x^2+x*z+z^2) := by dsimp [b]; ring
  have hb : -1 ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ z+x by linarith) haux,
      show 0 ≤ z^3 by positivity]
  have ub : b ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show z+x ≤ 1 by linarith) haux]
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left yl hd, mul_le_mul_of_nonneg_left yu hd]

lemma box {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |F x y z| < 8 := by
  rcases le_total 0 z with h|h
  · exact halfBox hx hy h (abs_le.mp hz).2
  rw [show F x y z = -F (-x) (-y) (-z) by unfold F; ring, abs_neg]
  exact halfBox (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
    (by linarith [(abs_le.mp hz).1])

lemma scaled_box (w : E) (m : ℤ) (hm : 0 < m) (hx : |2*w.x| ≤ m)
    (hy : |2*(w.y+w.z)| ≤ m) (hz : |2*w.z| ≤ m) : |N w| < m^3 := by
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have bd (a : ℤ) (ha : |2*a| ≤ m) : |2*(a : ℝ)/m| ≤ 1 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact_mod_cast ha
  have h := box (bd _ hx) (bd _ hy) (bd _ hz)
  rw [show F (2*(w.x : ℝ)/m) (2*((w.y+w.z : ℤ) : ℝ)/m) (2*(w.z : ℝ)/m) =
      8*(N w : ℝ)/(m : ℝ)^3 by
        unfold F N; push_cast; field_simp; ring,
    abs_div, abs_of_pos (pow_pos hr 3), abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num),
    div_lt_iff₀ (pow_pos hr 3)] at h
  have : |(N w : ℝ)| < (m : ℝ)^3 := by linarith
  exact_mod_cast this

lemma roundInt (a m : ℤ) (hm : 0 < m) : ∃ q : ℤ, |2*(a-m*q)| ≤ m := by
  refine ⟨(a+m/2)/m, ?_⟩
  have h := Int.emod_add_mul_ediv (a+m/2) m
  have h' := Int.emod_lt_of_pos (a+m/2) hm
  have h'' := Int.emod_nonneg (a+m/2) (ne_of_gt hm)
  rw [abs_le]
  omega

lemma roundE (u : E) (m : ℤ) (hm : 0 < m) : ∃ q : E, |N (sub u (sc m q))| < m^3 := by
  obtain ⟨a,ha⟩ := roundInt u.x m hm
  obtain ⟨b,hb⟩ := roundInt (u.y+u.z) m hm
  obtain ⟨c,hc⟩ := roundInt u.z m hm
  refine ⟨⟨a,b-c,c⟩, scaled_box _ m hm ha ?_ hc⟩
  simp only [sub,sc]
  convert hb using 2
  ring

lemma euclid (u d : E) (hd : 0 < N d) :
    ∃ q : E, |N (sub u (mul d q))| < N d := by
  obtain ⟨q,hq⟩ := roundE (mul u (adj d)) (N d) hd
  refine ⟨q, ?_⟩
  have he : mul (sub u (mul d q)) (adj d) = sub (mul u (adj d)) (sc (N d) q) := by
    have ha : mul (mul d q) (adj d) = sc (N d) q := by
      rw [comm d q, assoc, mul_adj]
      apply ext <;> simp only [mul,sc,e] <;> ring
    rw [← ha]
    generalize mul d q = v
    apply ext <;> simp only [mul,sub] <;> ring
  have hadj : N (adj d) = (N d)^2 := by
    apply mul_left_cancel₀ (ne_of_gt hd)
    rw [← N_mul, mul_adj, N_sc, show N e = 1 by rfl]
    ring
  rw [← he, N_mul, hadj, abs_mul, abs_of_pos (pow_pos hd 2),
    show (N d)^3 = N d * (N d)^2 by ring] at hq
  exact lt_of_mul_lt_mul_right hq (sq_nonneg _)

lemma evN {k a : ℤ} (ha : k ∣ a^3-a^2-a-1) (u : E) (hu : k ∣ ev a u) :
    k ∣ N u := by
  have h : k ∣ ev a (mul u (adj u)) := by
    rw [ev_mul]
    exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right ha _)
  rw [mul_adj] at h
  simpa [ev,sc,e] using h

lemma generator {k a : ℤ} (ha : k ∣ a^3-a^2-a-1) (d : E) (hd : 0 < N d)
    (hev : k ∣ ev a d) (hmin : ∀ r : E, k ∣ ev a r → 0 < N r → N d ≤ N r)
    (u : E) (hu : k ∣ ev a u) : ∃ q : E, u = mul d q := by
  obtain ⟨q,hq⟩ := euclid u d hd
  let r := sub u (mul d q)
  have he : k ∣ ev a r := by
    rw [show ev a r = ev a u - ev a (mul d q) by dsimp [r,ev,sub]; ring, ev_mul]
    exact dvd_sub hu (dvd_sub (dvd_mul_of_dvd_left hev _) (dvd_mul_of_dvd_right ha _))
  have hz : N r = 0 := by
    change |N r| < N d at hq
    rcases lt_trichotomy 0 (N r) with h|h|h
    · exact False.elim (by linarith [hmin r he h, le_abs_self (N r)])
    · exact h.symm
    have hs : k ∣ ev a (sc (-1) r) := by
      rw [show ev a (sc (-1) r) = -ev a r by simp only [ev,sc]; ring]
      exact dvd_neg.mpr he
    have hn : N (sc (-1) r) = -N r := by rw [N_sc]; ring
    have := hmin _ hs (by linarith)
    linarith [neg_le_abs (N r)]
  have heq := N_zero r hz
  change sub u (mul d q) = sc 0 e at heq
  exact ⟨q, ext (sub_eq_zero.mp (congrArg E.x heq))
    (sub_eq_zero.mp (congrArg E.y heq)) (sub_eq_zero.mp (congrArg E.z heq))⟩

def det (u v w : E) : ℤ :=
  u.x * (v.y*w.z-v.z*w.y) - u.y * (v.x*w.z-v.z*w.x) + u.z * (v.x*w.y-v.y*w.x)

set_option maxHeartbeats 1500000 in
lemma det_mul (d u v w : E) :
    det (mul d u) (mul d v) (mul d w) = N d * det u v w := by
  simp only [det,N,mul]; ring

/-- The kernel of evaluation modulo k has a generator of norm exactly k:
its index follows from the three explicit columns k, t−a, t²−a². -/
lemma normGenerator {k a : ℤ} (hk : 0 < k) (ha : k ∣ a^3-a^2-a-1) :
    ∃ d : E, k ∣ ev a d ∧ N d = k := by
  classical
  have ex : ∃ n : ℕ, ∃ d : E, k ∣ ev a d ∧ 0 < N d ∧ (n : ℤ) = N d := by
    refine ⟨(k^3).toNat,sc k e, ?_, ?_, ?_⟩
    · simp [ev,sc,e]
    · rw [N_sc, show N e = 1 by rfl]; positivity
    · rw [N_sc, show N e = 1 by rfl, mul_one, Int.toNat_of_nonneg (by positivity)]
  obtain ⟨d,hd,hpos,hval⟩ := Nat.find_spec ex
  have hmin (r : E) (he : k ∣ ev a r) (hr : 0 < N r) : N d ≤ N r := by
    have := Nat.find_min' ex (m := (N r).toNat)
      ⟨r,he,hr,(Int.toNat_of_nonneg (le_of_lt hr))⟩
    omega
  have hg := generator ha d hpos hd hmin
  obtain ⟨u,hu⟩ := hg ⟨k,0,0⟩ (by simp [ev])
  obtain ⟨v,hv⟩ := hg ⟨-a,1,0⟩ (by simp [ev])
  obtain ⟨w,hw⟩ := hg ⟨-(a^2),0,1⟩ (by simp [ev])
  have hdvd : N d ∣ k := by
    refine ⟨det u v w, ?_⟩
    rw [← det_mul, ←hu, ←hv, ←hw]; simp [det]
  exact ⟨d,hd,le_antisymm (Int.le_of_dvd hk hdvd)
    (Int.le_of_dvd hpos (evN ha d hd))⟩

def beta (j : ℤ) : E := ⟨j+1, 2*j+1, 0⟩

/-- Index k³ is attained at beta itself.  The generator at index k
therefore has cube equal to beta times an element of norm one. -/
lemma extract (j k : ℤ) (hk : 0 < k) (h : 7*j^3+12*j^2+8*j+2=k^3) :
    ∃ d u : E, N u = 1 ∧ cube d = mul (beta j) u := by
  let a := (28*j^2+34*j+15)*(j+1)
  have ha : k^3 ∣ a^3-a^2-a-1 := by
    refine ⟨3136*j^6+15456*j^5+32512*j^4+37592*j^3+25344*j^2+9510*j+1567, ?_⟩
    rw [← h]; dsimp [a]; ring
  have he : k^3 ∣ ev a (beta j) := by
    refine ⟨8*(j+1), ?_⟩
    rw [← h]; dsimp [a,ev,beta]; ring
  have hn : N (beta j) = k^3 := by rw [← h]; dsimp [N,beta]; ring
  obtain ⟨d,hd,hnd⟩ := normGenerator hk (dvd_trans (dvd_pow_self k (by decide : 3 ≠ 0)) ha)
  have hc : k^3 ∣ ev a (cube d) := by
    rw [cube,ev_mul,ev_mul,sub_mul,←pow_two,←pow_succ]
    exact dvd_sub (dvd_sub (pow_dvd_pow_of_dvd hd 3)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)) (dvd_mul_of_dvd_right ha _)
  obtain ⟨u,hu⟩ := generator ha (beta j) (by rw [hn]; positivity) he
    (fun r hr hp => hn ▸ Int.le_of_dvd hp (evN ha r hr)) (cube d) hc
  refine ⟨d,u,?_,hu⟩
  have hnu := congrArg N hu
  rw [N_cube, hnd, N_mul, hn] at hnu
  apply mul_left_cancel₀ (show k^3 ≠ 0 by positivity)
  rw [mul_one]
  exact hnu.symm

/-! ## Units
Use the real root r and the conjugate-pair norm L r (adj u).
In the interval 1 ≤ L r u < r, the positive form L² + 2 L(adj)
leaves just a small integral check. -/

lemma root : ∃ r : ℝ, 9/5 ≤ r ∧ r ≤ 19/10 ∧ r^3-r^2-r-1=0 := by
  let f : ℝ → ℝ := fun x => x^3-x^2-x-1
  obtain ⟨r,⟨hl,hu⟩,hr⟩ := intermediate_value_Icc (show (9:ℝ)/5 ≤ 19/10 by norm_num)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f (9/5)) (f (19/10)) by norm_num [Set.mem_Icc,f])
  exact ⟨r,hl,hu,hr⟩

lemma L_unit_pos {r : ℝ} (hl : 9/5 ≤ r) (hr : r^3-r^2-r-1=0)
    (u : E) (hn : N u = 1) : 0 < L r u := by
  have hp : L r u * L r (adj u) = 1 := by
    rw [← L_mul hr, mul_adj, hn]; norm_num [L,sc,e]
  have hid : 4*L r (adj u) =
      (2*u.x+(1-r)*u.y+(3-r^2)*u.z)^2+
      (3*r^2-2*r-5)*(u.y+(1-r)*u.z)^2 := by
    simp only [L,adj]; push_cast
    linear_combination (-4*r*u.z^2+4*u.y*u.z+4*u.z^2) * hr
  have hq : 0 ≤ L r (adj u) := by
    have hc : 0 ≤ 3*r^2-2*r-5 := by nlinarith
    have hnon := mul_nonneg hc (sq_nonneg ((u.y:ℝ)+(1-r)*u.z))
    linarith [sq_nonneg (2*(u.x:ℝ)+(1-r)*u.y+(3-r^2)*u.z)]
  exact pos_of_mul_pos_left (by rw [hp];norm_num) hq

lemma energy {r : ℝ} (hl : 9/5 ≤ r) (hu : r ≤ 19/10) (hr : r^3-r^2-r-1=0)
    (u : E) :
    ((u.x:ℝ)+u.z)^2+2*((u.y:ℝ)+u.z)^2+2*(u.z:ℝ)^2 ≤ (L r u)^2+2*L r (adj u) := by
  let x : ℝ := u.x+u.z
  let y : ℝ := u.y+u.z
  let z : ℝ := u.z
  have hid : (L r u)^2+2*L r (adj u) = 3*x^2+2*x*y-2*x*z+
      (3*r^2-2*r-2)*y^2+(4*r-2*r^2)*y*z+(4*r-r^2)*z^2 := by
    dsimp [L,adj,x,y,z]; push_cast
    linear_combination (r*u.z^2+2*u.y*u.z+u.z^2) * hr
  have h1 : 7/2 ≤ 3*r^2-2*r-2 := by nlinarith
  have h2 : 7/2 ≤ 4*r-r^2 := by nlinarith
  have hb : 0 ≤ 4*r-2*r^2 := by nlinarith
  have hb' : 4*r-2*r^2 ≤ 1 := by nlinarith
  rw [hid]
  change x^2+2*y^2+2*z^2 ≤ _
  nlinarith only [sq_nonneg (x+y),sq_nonneg (x-z),
    mul_nonneg hb (sq_nonneg (y+z)),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg y),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg z),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg y),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg z)]

set_option maxHeartbeats 800000 in
private lemma small {r : ℝ} (hl : 9/5 ≤ r) (hu : r ≤ 19/10) (a b c : ℤ)
    (hs : a^2+2*b^2+2*c^2 < 6)
    (hn : N ⟨a-c,b-c,c⟩ = 1)
    (hlo : 1 ≤ L r ⟨a-c,b-c,c⟩) (hhi : L r ⟨a-c,b-c,c⟩ < r) :
    (⟨a-c,b-c,c⟩ : E) = e := by
  have al : -2 ≤ a := by nlinarith [sq_nonneg b,sq_nonneg c]
  have au : a ≤ 2 := by nlinarith [sq_nonneg b,sq_nonneg c]
  have bl : -1 ≤ b := by nlinarith [sq_nonneg a,sq_nonneg c]
  have bu : b ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg c]
  have cl : -1 ≤ c := by nlinarith [sq_nonneg a,sq_nonneg b]
  have cu : c ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg b]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at hs <;> norm_num [N] at hn <;> norm_num [L,e] at hlo <;>
    norm_num [L,e] at hhi <;> norm_num [e] <;> nlinarith

lemma small_unit {r : ℝ} (hl : 9/5 ≤ r) (hu : r ≤ 19/10) (hr : r^3-r^2-r-1=0)
    (u : E) (hn : N u = 1) (hlo : 1 ≤ L r u) (hhi : L r u < r) : u = e := by
  have hp : L r u * L r (adj u) = 1 := by
    rw [← L_mul hr, mul_adj, hn]; norm_num [L,sc,e]
  have hq : L r (adj u) ≤ 1 := by nlinarith
  have he := energy hl hu hr u
  have hs : ((u.x:ℝ)+u.z)^2+2*((u.y:ℝ)+u.z)^2+2*(u.z:ℝ)^2 < 6 := by nlinarith
  have his : (u.x+u.z)^2+2*(u.y+u.z)^2+2*u.z^2 < 6 := by exact_mod_cast hs
  have heq : (⟨u.x+u.z-u.z,u.y+u.z-u.z,u.z⟩ : E) = u := by simp
  simpa only [heq] using small hl hu _ _ _ his (by rwa [heq]) (by rwa [heq]) (by rwa [heq])

lemma tpowers {r : ℝ} (hl : 9/5 ≤ r) (hr : r^3-r^2-r-1=0) (m : ℤ) :
    ∃ v : E, N v = 1 ∧ L r v = r^m := by
  have hp : 0 < r := by linarith
  induction m using Int.induction_on with
  | zero => exact ⟨e, by rfl, by norm_num [L,e]⟩
  | succ i ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨mul v t, ?_, ?_⟩
    · rw [N_mul,hv,show N t = 1 by rfl,one_mul]
    rw [L_mul hr,he,zpow_add₀ (ne_of_gt hp)]
    simp [L,t]
  | pred i ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨mul v (adj t), ?_, ?_⟩
    · rw [N_mul,hv,show N (adj t) = 1 by rfl,one_mul]
    have hi : L r (adj t) = r⁻¹ := by
      apply mul_left_cancel₀ (ne_of_gt hp)
      rw [mul_inv_cancel₀ (ne_of_gt hp)]
      simp [L,t,adj]
      nlinarith
    rw [L_mul hr,he,hi,zpow_sub₀ (ne_of_gt hp),zpow_one,div_eq_mul_inv]

lemma absorb_unit (u : E) (hn : N u = 1) :
    ∃ v w : E, (w = e ∨ w = t ∨ w = mul t t) ∧ mul u (mul (cube v) w) = e := by
  obtain ⟨r,hl,hu,hr⟩ := root
  have hp : 0 < r := by linarith
  have hu' := L_unit_pos hl hr u hn
  obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow hu' (show 1 < r by linarith)
  obtain ⟨v,hv,he⟩ := tpowers hl hr ((-n)/3)
  have hew : ∃ w : E, (w = e ∨ w = t ∨ w = mul t t) ∧ N w = 1 ∧ L r w = r^((-n)%3) := by
    have h : (-n)%3 = 0 ∨ (-n)%3 = 1 ∨ (-n)%3 = 2 := by omega
    rcases h with h|h|h
    · exact ⟨e,.inl rfl,rfl,by rw [h];norm_num [L,e]⟩
    · exact ⟨t,.inr (.inl rfl),rfl,by rw [h];simp [L,t]⟩
    · exact ⟨mul t t,.inr (.inr rfl),rfl,by rw [h];norm_num [L,t,mul]⟩
  obtain ⟨w,hw,hnw,hew⟩ := hew
  have hzw : L r (mul (cube v) w) = (r^n)⁻¹ := by
    rw [L_mul hr,hew,cube,L_mul hr,L_mul hr,he,←zpow_add₀ (ne_of_gt hp),
      ←zpow_add₀ (ne_of_gt hp),←zpow_add₀ (ne_of_gt hp),
      show (-n/3 + -n/3 + -n/3 + -n%3) = -n by omega, zpow_neg]
  refine ⟨v,w,hw,small_unit hl hu hr _ ?_ ?_ ?_⟩
  · rw [N_mul,N_mul,N_cube,hv,hnw,hn];norm_num
  · rw [L_mul hr,hzw,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact hlo
  rw [L_mul hr,hzw,← div_eq_mul_inv,div_lt_iff₀ (by positivity), mul_comm]
  rwa [zpow_add₀ (ne_of_gt hp),zpow_one] at hhi

/-! ## The cubic coordinates -/

def X3 {R : Type} [CommRing R] (x y z : R) : R :=
  x^3+6*x*y*z+3*x*z^2+y^3+3*y^2*z+6*y*z^2+4*z^3

def Y3 {R : Type} [CommRing R] (x y z : R) : R :=
  3*x^2*y+6*x*y*z+6*x*z^2+y^3+6*y^2*z+9*y*z^2+6*z^3

def Z3 {R : Type} [CommRing R] (x y z : R) : R :=
  3*x^2*z+3*x*y^2+6*x*y*z+6*x*z^2+y^3+6*y^2*z+12*y*z^2+7*z^3

lemma cube_coords (v : E) :
    cube v = ⟨X3 v.x v.y v.z, Y3 v.x v.y v.z, Z3 v.x v.y v.z⟩ := by
  apply ext <;> simp only [cube,mul,X3,Y3,Z3] <;> ring

end Tribonacci229

namespace Sieve229

/-! ## Small tables at 229

Rather than enumerating all pairs modulo 229, complete the square in
F(x,1,z)=0. Its discriminant is g(z); a square root of g(z) is among
±g(z)^29 and ±107g(z)^29, since 107² = -1 modulo 229. The function pw
is just ordinary powering, written using a natural representative to
keep the kernel computations small. -/

local instance : Fact (Nat.Prime 229) := ⟨by norm_num⟩
abbrev K := ZMod 229
def F {R : Type} [CommRing R] (x u z : R) : R :=
  3*u*x^2+3*x*(u+z)^2+2*u^3+6*u^2*z+3*u*z^2+2*z^3
def X {R : Type} [CommRing R] (x u z : R) : R := 9*x*u+9*z^2+12*u*z+6*u^2
def Y {R : Type} [CommRing R] (x u z : R) : R :=
  (3*X x u z+6*u^2)*z+(X x u z-15*u^2)*u
def D {R : Type} [CommRing R] (x u z : R) : R :=
  3*x^2*z+3*x*(u-z)^2+6*x*(u-z)*z+6*x*z^2+(u-z)^3+6*(u-z)^2*z+12*(u-z)*z^2+7*z^3-
  (x^3+6*x*(u-z)*z+3*x*z^2+(u-z)^3+3*(u-z)^2*z+6*(u-z)*z^2+4*z^3)
def pw (x : K) (n : ℕ) : K := (x.val ^ n : ℕ)
lemma pw_eq (x : K) (n : ℕ) : pw x n = x^n := by simp [pw]
def elim (s : K) : K := s*(s-11)*(s-46)*(s-85)*(s-125)
def sVal (a b : K) : K :=
  let m := (b+9)*pw (a+6) 227
  m*(m^2+12-a)-9
def passes (a b : K) : Prop :=
  a ≠ -6 ∧ a ≠ 57 ∧ (pw (a-57) 114 = 1 ∨ elim (sVal a b ^ 2) ≠ 0)
instance (a b : K) : Decidable (passes a b) := by unfold passes; infer_instance


def g (z : K) : K := 9*z^4+12*z^3+18*z^2-36*z-15
def xt (h z : K) : K := (h-3*(1+z)^2)*191
def go (z h : K) : Prop :=
  h^2 = g z → pw (D (xt h z) 1 z) 76 = 1 → passes (X (xt h z) 1 z) (Y (xt h z) 1 z)
instance (z h : K) : Decidable (go z h) := by unfold go; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma tSmall : ∀ z : K, go z (pw (g z) 29) ∧ go z (-(pw (g z) 29)) ∧
    go z (107*pw (g z) 29) ∧ go z (-(107*pw (g z) 29)) := by decide +kernel

lemma roots : ∀ a : K, a = pw (a^2) 29 ∨ a = -(pw (a^2) 29) ∨
    a = 107*pw (a^2) 29 ∨ a = -(107*pw (a^2) 29) := by decide +kernel

lemma table (x z : K) (h : F x 1 z = 0) : D x 1 z ^ 76 = 1 → passes (X x 1 z) (Y x 1 z) := by
  let a := 6*x+3*(1+z)^2
  have ha : a^2 = g z := by
    unfold F at h; dsimp [a,g]
    linear_combination 12*h
  have hb : xt a z = x := by
    dsimp [xt,a]
    have hr : (6:K)*191=1 := by decide
    linear_combination x * hr
  have hc : go z a := by
    have hr := roots a
    rw [ha] at hr
    rcases tSmall z with ⟨h₁,h₂,h₃,h₄⟩
    rcases hr with h'|h'|h'|h' <;> rw [h'] <;> assumption
  simpa only [hb,pw_eq] using hc ha

/-- The possible squares S² after descending through the second quadratic
order; d is the parameter constructed from the extracted cube root. -/
def qVal (d : K) : K :=
  let u := (1+44*d^3)*pw (3*d) 227
  (u^3-11)*((u^3+88)*pw (u^3) 227)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma dTable : ∀ d : K, pw (qVal d) 114 = 1 ∨ qVal d = 0 → elim (qVal d) = 0 := by
  decide +kernel

lemma passExc : passes (-2) 17 := by decide +kernel


lemma clearRat (u v : ℚ) (k : ℤ) (he : v^2 = u^3 + k) :
    ∃ a b c : ℤ, 0 < b ∧ IsCoprime a b ∧ IsCoprime c b ∧
      u = a / (b:ℚ)^2 ∧ v = c / (b:ℚ)^3 ∧ c^2 = a^3 + k*b^6 := by
  have hd : v.den^2 = u.den^3 := by
    simpa only [Rat.den_pow,Rat.add_intCast_den] using congrArg Rat.den he
  have hu := u.den_pos
  have hv := v.den_pos
  have hdiv : u.den ∣ v.den := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp
    rw [hd]; exact pow_dvd_pow _ (by decide : 2 ≤ 3)
  obtain ⟨b,hb⟩ := hdiv
  have h2 : u.den = b^2 := by
    rw [hb,mul_pow,show u.den^3 = u.den^2*u.den by ring] at hd
    exact (mul_left_cancel₀ (by positivity : u.den^2 ≠ 0) hd).symm
  have h3 : v.den = b^3 := by rw [hb,h2]; ring
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h] at h2; omega)
  have au : u = (u.num:ℚ) / (b:ℚ)^2 := by simpa [h2] using (Rat.num_div_den u).symm
  have av : v = (v.num:ℚ) / (b:ℚ)^3 := by simpa [h3] using (Rat.num_div_den v).symm
  refine ⟨u.num,b,v.num,by positivity,?_,?_,by simpa using au,by simpa using av,?_⟩
  · have hc : IsCoprime u.num (u.den:ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using u.reduced
    rw [h2,Nat.cast_pow] at hc
    exact (IsCoprime.pow_right_iff (m := 2) (by decide)).mp hc
  · have hc : IsCoprime v.num (v.den:ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using v.reduced
    rw [h3,Nat.cast_pow] at hc
    exact (IsCoprime.pow_right_iff (m := 3) (by decide)).mp hc
  · rw [au,av] at he
    have hb' : (b:ℚ) ≠ 0 := by positivity
    field_simp at he
    rw [mul_comm (k:ℤ)]
    exact_mod_cast he

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
open NumberTheorySymbols

lemma nz_coprime {a b : ℤ} (hc : IsCoprime a b) {p : ℕ} [Fact p.Prime]
    (hb : (b:ZMod p) = 0) : (a:ZMod p) ≠ 0 := by
  obtain ⟨s,t,hs⟩ := hc
  intro ha
  have he := congrArg (Int.cast : ℤ → ZMod p) hs
  simp [ha,hb] at he

/-- At every prime divisor of 34 A + 123 B², the integer 34 · 229 is
a square. This uses (-123)³ + 297 · 34³ = 229 · 207². -/
lemma sq_at_factor {a b c : ℤ} (hc : IsCoprime a b)
    (he : c^2 = a^3+297*b^6) {p : ℕ} [Fact p.Prime] (hp : (p:ℤ) ∣ 34*a+123*b^2) :
    IsSquare (7786 : ZMod p) := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
  push_cast at h
  by_cases hx : (34:ZMod p) = 0
  · exact ⟨0, by linear_combination 229*hx⟩
  have hb : (b:ZMod p) ≠ 0 := by
    intro hz
    rw [hz] at h
    simp [hx,nz_coprime hc hz] at h
  by_cases ht : (207:ZMod p) = 0
  · exact ⟨37, by linear_combination 31*ht⟩
  have ht' : (207:ZMod p)*b^3 ≠ 0 := by exact mul_ne_zero ht (pow_ne_zero _ hb)
  have he' := congrArg (Int.cast : ℤ → ZMod p) he
  push_cast at he'
  have hu : (34:ZMod p)*a= -123*b^2 := by linear_combination h
  have hv := congrArg (fun x : ZMod p => x^3) hu
  refine ⟨(34:ZMod p)^2*c / (207*b^3), ?_⟩
  field_simp
  linear_combination -(34^4)*he' - 34*hv


lemma cast_abs_pow (k : ℤ) (p d : ℕ) :
    ((k.natAbs:ℤ):ZMod p)^(2*d) = (k:ZMod p)^(2*d) := by
  rw [Int.natCast_natAbs,pow_mul,pow_mul,←Int.cast_pow,sq_abs,Int.cast_pow]

lemma odd8 (n : ℤ) (hn : n%8=7) : Odd n.natAbs ∧ J(2 | n.natAbs)=1 := by
  have h : Odd n.natAbs := Nat.odd_iff.mpr (by omega)
  refine ⟨h,?_⟩
  rw [jacobiSym.at_two h,ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega
lemma cong17 {x y : ℤ} (h : x=17*y) (hx : x%8=7) : y%8=7 := by omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1700000 in
lemma jacobi_obstruction {a b c : ℤ} (hc : IsCoprime a b)
    (he : c^2=a^3+297*b^6) (h8 : (34*a+123*b^2)%8=7) :
    ((a:K)-57*b^2)^114 ≠ 1 := by
  intro hk
  let L := 34*a+123*b^2
  have hl : (L:K)^114 = -1 := by
    have hl' : (L:K) = 34 * ((a:K)-57*b^2) := by
      dsimp [L]; push_cast
      have hh : (2061:K)=0 := by decide
      linear_combination (b:K)^2 * hh
    rw [hl',mul_pow,hk,mul_one]
    rw [←pw_eq]
    decide +kernel
  obtain ⟨k,hd,hm,hu,hv⟩ : ∃ k : ℤ, k ∣ L ∧ k%8=7 ∧ (k:ZMod 17)^8=1 ∧ (k:K)^114 = -1 := by
    by_cases hz : (b:ZMod 17)=0
    · have hbc : (17:ℤ) ∣ b := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 17).mp hz
      obtain ⟨t,ht⟩ := hbc
      let k := 2*a + 123*17*t^2
      have hd : L = 17*k := by dsimp [L,k]; rw [ht]; ring
      refine ⟨k, ⟨17, by rw [hd,mul_comm]⟩, ?_, ?_, ?_⟩
      · exact cong17 hd h8
      · have hac := nz_coprime hc hz
        have hca := congrArg (Int.cast : ℤ → ZMod 17) he
        push_cast at hca
        rw [hz,zero_pow (by decide : 6 ≠ 0),mul_zero,add_zero] at hca
        have zz : ∀ a c : ZMod 17, a ≠ 0 → c^2 = a^3 → (2*a)^8=1 := by decide +kernel
        dsimp [k]; push_cast
        rw [show (2091:ZMod 17)=0 by decide,zero_mul,add_zero]
        exact zz _ _ hac hca
      · rw [hd,Int.cast_mul,Int.cast_ofNat,mul_pow,show (17:K)^114=1 by decide +kernel,one_mul] at hl
        exact hl
    refine ⟨L, dvd_refl _,h8,?_,hl⟩
    dsimp [L]; push_cast
    rw [show (34:ZMod 17)=0 by decide,zero_mul,zero_add,mul_pow,←pow_mul,
      show (123:ZMod 17)^8=1 by decide,one_mul]
    exact ZMod.pow_card_sub_one_eq_one hz
  obtain ⟨ho,hj₂⟩ := odd8 k hm
  have hj₁ : J(17 | k.natAbs)=1 := by
    rw [show (17:ℤ)=(↑(17:ℕ)) by decide, jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ho]
    have hl' := legendreSym.eq_pow 17 (k.natAbs:ℤ)
    have h' : ((k.natAbs:ℤ):ZMod 17)^8 = 1 :=
      (cast_abs_pow k 17 4).trans hu
    rw [show 17/2=8 by decide,h',jacobiSym.legendreSym.to_jacobiSym] at hl'
    rcases jacobiSym.trichotomy (k.natAbs:ℤ) 17 with ht|ht|ht <;> rw [ht] at hl' ⊢ <;> revert hl' <;> decide
  have hj₃ : J(229 | k.natAbs)= -1 := by
    rw [show (229:ℤ)=(↑(229:ℕ)) by decide, jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ho]
    have hl' := legendreSym.eq_pow 229 (k.natAbs:ℤ)
    have h' : ((k.natAbs:ℤ):K)^114 = -1 :=
      (cast_abs_pow k 229 57).trans hv
    rw [show 229/2=114 by decide,h',jacobiSym.legendreSym.to_jacobiSym] at hl'
    rcases jacobiSym.trichotomy (k.natAbs:ℤ) 229 with ht|ht|ht <;> rw [ht] at hl' ⊢ <;> revert hl' <;> decide
  have hj : J(7786 | k.natAbs) = -1 := by
    rw [show (7786:ℤ)=2*17*229 by decide,jacobiSym.mul_left,jacobiSym.mul_left,hj₂,hj₁,hj₃]
    decide
  obtain ⟨p,hp,hpk,hj'⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  let _ : Fact p.Prime := ⟨hp⟩
  have hpk' : (p:ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp (by simpa using hpk)
  apply (ZMod.nonsquare_of_jacobiSym_eq_neg_one hj')
  push_cast
  exact sq_at_factor hc he (hpk'.trans hd)

/-! ## Two elementary descents in quadratic orders
Write w² = w + h, with h = 8 or -3.  This gives the discriminants
33 and -11 respectively. We only need a principal generator for a
specific kernel of evaluation modulo a positive integer. -/
namespace Quad

structure Q where
  x : ℤ
  y : ℤ

def mul (h : ℤ) (u v : Q) : Q := ⟨u.x*v.x+h*u.y*v.y, u.x*v.y+u.y*v.x+u.y*v.y⟩
def cb (h : ℤ) (u : Q) : Q := mul h (mul h u u) u
def conj (u : Q) : Q := ⟨u.x+u.y,-u.y⟩
def nor (h : ℤ) (u : Q) : ℤ := u.x^2+u.x*u.y-h*u.y^2
def ev (t : ℤ) (u : Q) : ℤ := u.x+u.y*t

lemma ext {u v : Q} (hx : u.x=v.x) (hy : u.y=v.y) : u=v := by cases u; cases v; simp_all
lemma nmul (h : ℤ) (u v : Q) : nor h (mul h u v) = nor h u * nor h v := by
  dsimp [nor,mul]; ring
lemma mcb (h : ℤ) (u v : Q) : cb h (mul h u v) = mul h (cb h u) (cb h v) := by
  apply ext <;> dsimp [cb,mul] <;> ring
lemma assoc (h : ℤ) (u v w : Q) : mul h (mul h u v) w = mul h u (mul h v w) := by
  apply ext <;> dsimp [mul] <;> ring
lemma ncb (h : ℤ) (u : Q) : nor h (cb h u) = (nor h u)^3 := by
  simp only [cb,nmul]; ring
lemma from_ev {m t h : ℤ} (u : Q) (ha : m ∣ t^2-t-h) (he : m ∣ ev t u) :
    m ∣ nor h u := by
  rw [show nor h u = ev t u * ev t (conj u) + (t^2-t-h)*u.y^2 by
    dsimp [nor,ev,conj]; ring]
  exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left ha _)

/-- The rectangle |2x+y| < √(12m), |y| ≤ √(m/3) gives the needed
short element for *both* discriminants. -/
lemma rect (m t : ℤ) (hm : 0 < m) :
    ∃ u : Q, m ∣ ev t u ∧ (u.x ≠ 0 ∨ u.y ≠ 0) ∧
       (2*u.x+u.y)^2 < 12*m ∧ 3*u.y^2 ≤ m := by
  let k := m.toNat
  have hk : (k : ℤ) = m := Int.toNat_of_nonneg hm.le
  let u := (12*k-1).sqrt+1
  let v := (k/3).sqrt+1
  have hu : 12*k ≤ u^2 := by
    have := Nat.lt_succ_sqrt (12*k-1)
    change 12*k-1 < u*u at this
    rw [sq]; omega
  have hv : k < 3*v^2 := by
    have := Nat.lt_succ_sqrt (k/3)
    change k/3 < v*v at this
    rw [sq]; omega
  have hcard : 2*k < u*v := by
    by_contra! hle
    have hp : (u*v)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left hle 2
    have hk' : 0 < k := by omega
    rw [mul_pow] at hp
    nlinarith [Nat.mul_le_mul_right (v^2) hu, Nat.mul_lt_mul_of_pos_left hv hk']
  let f (z : Fin u × Fin v) : Fin (2*k) :=
    ⟨(((z.1.val:ℤ)+(2*t-1)*z.2.val)%(2*m)).toNat, by
      have := Int.emod_lt_of_pos ((z.1.val:ℤ)+(2*t-1)*z.2.val) (by omega : 0 < 2*m)
      omega⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcard)
  let r := (a.1.val : ℤ)-b.1.val
  let s := (a.2.val : ℤ)-b.2.val
  have he' : ((b.1.val:ℤ)+(2*t-1)*b.2.val) ≡ ((a.1.val:ℤ)+(2*t-1)*a.2.val) [ZMOD 2*m] := by
    have hk' := congrArg Fin.val he
    dsimp [f] at hk'
    have h1 := Int.emod_nonneg ((a.1.val:ℤ)+(2*t-1)*a.2.val) (by omega : 2*m ≠ 0)
    have h2 := Int.emod_nonneg ((b.1.val:ℤ)+(2*t-1)*b.2.val) (by omega : 2*m ≠ 0)
    unfold Int.ModEq; omega
  obtain ⟨q,hq⟩ := he'.dvd
  let x := m*q-t*s
  have hx : 2*x+s=r := by dsimp [x,s,r]; linear_combination -hq
  refine ⟨⟨x,s⟩, ⟨q,by dsimp [ev,x]; ring⟩, ?_, ?_, ?_⟩
  · change x ≠ 0 ∨ s ≠ 0
    by_contra! h
    apply hab
    dsimp [r,s] at hx h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · change (2*x+s)^2 < 12*m
    rw [hx,← hk]
    have hr : r.natAbs < u := by dsimp [r]; omega
    have hr' : r.natAbs^2 ≤ 12*k-1 := Nat.le_sqrt'.mp (by exact Nat.le_of_lt_succ hr)
    have hr'' : r.natAbs^2 < 12*k := by omega
    rw [← sq_abs,← Int.natCast_natAbs]
    exact_mod_cast hr''
  · change 3*s^2 ≤ m
    rw [← hk]
    have hs : s.natAbs < v := by dsimp [s]; omega
    have hs' : s.natAbs^2 ≤ k/3 := Nat.le_sqrt'.mp (by exact Nat.le_of_lt_succ hs)
    have hs'' : 3*s.natAbs^2 ≤ k := by omega
    rw [← sq_abs s,← Int.natCast_natAbs]
    exact_mod_cast hs''

lemma nz33 (u : Q) (hu : u.x ≠ 0 ∨ u.y ≠ 0) : nor 8 u ≠ 0 := by
  intro he
  have h : (2*u.x+u.y)^2=33*u.y^2 := by dsimp [nor] at he; linear_combination 4*he
  have hy : u.y ≠ 0 := by
    intro hz; rw [hz] at h; simp at h; exact hu.elim (fun h' => h' h) (fun h' => h' hz)
  have hi : Irrational (Real.sqrt 33) := by
    norm_cast
    have hh : ¬IsSquare (33:ℕ) := by
      rintro ⟨k,hk⟩
      rcases le_or_gt k 5 with hk'|hk' <;> nlinarith
    simpa using irrational_sqrt_natCast_iff.mpr hh
  apply hi.ne_rational |2*u.x+u.y| |u.y|
  rw [Int.cast_abs,Int.cast_abs]
  have hy' : (u.y:ℝ) ≠ 0 := by exact_mod_cast hy
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity),div_pow,sq_abs,sq_abs,
    eq_div_iff (pow_ne_zero _ hy')]
  exact_mod_cast h.symm

lemma nm_three (u : Q) : nor 8 u % 3 ≠ 2 := by
  have h : ∀ x y : ZMod 3, x^2+x*y-8*y^2 ≠ 2 := by decide
  intro he
  apply h u.x u.y
  have he' : (nor 8 u : ZMod 3) = 2 := by
    rw [← ZMod.intCast_mod (nor 8 u) 3]
    change ((nor 8 u%3:ℤ):ZMod 3)=2
    rw [he]; norm_num
  simpa [nor] using he'

lemma halve (u : Q) (he : 2 ∣ nor 8 u) :
    ∃ v w : Q, nor 8 w = -2 ∧ mul 8 u w = ⟨2*v.x,2*v.y⟩ := by
  have hx : 2 ∣ u.x ∨ 2 ∣ u.x+u.y := by
    have : 2 ∣ u.x*(u.x+u.y) := by
      rw [show u.x*(u.x+u.y) = nor 8 u + 2*(4*u.y^2) by dsimp [nor]; ring]
      exact dvd_add he (dvd_mul_right _ _)
    exact (by norm_num : Prime (2:ℤ)).dvd_or_dvd this
  rcases hx with ⟨a,ha⟩|⟨a,ha⟩
  · refine ⟨⟨3*a-4*u.y,u.y-a⟩,⟨3,-1⟩,by decide,?_⟩
    apply ext <;> dsimp [mul] <;> omega
  · refine ⟨⟨u.x+4*u.y,a+u.y⟩,⟨2,1⟩,by decide,?_⟩
    apply ext <;> dsimp [mul] <;> omega

lemma generator33 {m t : ℤ} (hm : m%3=1) (hm' : m%2=1)
    (ht : m ∣ t^2-t-8) : ∃ v : Q, m ∣ ev t v ∧ nor 8 v=m := by
  obtain ⟨u,hev,hu,hx,hy⟩ := rect |m| t (abs_pos.mpr (by omega))
  rw [abs_dvd] at hev
  have hn := from_ev u ht hev
  have hlo : -3*|m| < nor 8 u := by
    dsimp [nor]; nlinarith [sq_nonneg (2*u.x+u.y)]
  have hhi : nor 8 u < 3*|m| := by
    dsimp [nor]; nlinarith [sq_nonneg u.y]
  have hcase : nor 8 u = m ∨ nor 8 u = -2*m := by
    obtain ⟨q,hq⟩ := hn
    have hq' : |q| < 3 := by
      apply lt_of_mul_lt_mul_left _ (abs_nonneg m)
      rw [←abs_mul,←hq]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have := nm_three u
    have := nz33 u hu
    rw [abs_lt] at hq'
    rcases (show q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  rcases hcase with h|h
  · exact ⟨u,hev,h⟩
  obtain ⟨v,w,hw,hvw⟩ := halve u (by rw [h]; omega)
  have hv : 2 ∣ m-1 := by omega
  obtain ⟨k,hk⟩ := hv
  have h2 : m ∣ 2*ev t v := by
    rw [show 2*ev t v = ev t (mul 8 u w) by rw [hvw]; dsimp [ev]; ring]
    rw [show ev t (mul 8 u w) = ev t u * ev t w - (t^2-t-8)*(u.y*w.y) by dsimp [ev,mul]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hev _) (dvd_mul_of_dvd_left ht _)
  have he : m ∣ ev t v := by
    rw [show ev t v = m*ev t v - 2*ev t v*k by linear_combination -(ev t v)*hk]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left h2 _)
  refine ⟨v,he,?_⟩
  have h4 : 4*nor 8 v = (-2*m)*(-2) := by
    rw [← h, ← hw, ← nmul,hvw]
    dsimp [nor]; ring
  omega

lemma avoidTwo (u : Q) (h : 2 ∣ nor (-3) u) : 4 ∣ nor (-3) u := by
  have hp : (nor (-3) u : ZMod 2) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have aux : ∀ x y : ZMod 2, x^2+x*y-(-3)*y^2=0 → x=0 ∧ y=0 := by decide
  dsimp [nor] at hp;push_cast at hp
  obtain ⟨hx,hy⟩ := aux u.x u.y hp
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  exact ⟨a^2+a*b+3*b^2,by dsimp [nor]; rw [ha,hb];push_cast;ring⟩

lemma cancelThree {m a b : ℤ} (ha : m ∣ 3*a) (hb : m ∣ b*a)
    (hc : ¬ 3 ∣ b) : m ∣ a := by
  rcases (show 3 ∣ b-1 ∨ 3 ∣ b+1 from by omega) with ⟨t,ht⟩|⟨t,ht⟩
  · rw [show a = b*a-3*a*t by linear_combination -a*ht]
    exact dvd_sub hb (dvd_mul_of_dvd_left ha _)
  · rw [show a = 3*a*t-b*a by linear_combination a*ht]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) hb

lemma reduceThree {m t : ℤ} (ht : m ∣ t^2-t-(-3)) (u : Q) (hu : m ∣ ev t u)
    (hn : nor (-3) u=3*m) : ∃ v : Q, m ∣ ev t v ∧ nor (-3) v = m := by
  have hz : 3 ∣ u.x ∨ 3 ∣ u.x+u.y := by
    apply (show Prime (3:ℤ) by norm_num).dvd_or_dvd
    exact ⟨m-u.y^2,by dsimp [nor] at hn;linear_combination hn⟩
  have pick : (3 ∣ u.x ∧ (¬ 3 ∣ t ∨ ¬ 3 ∣ u.x+u.y)) ∨
      (3 ∣ u.x+u.y ∧ (¬ 3 ∣ 1-t ∨ ¬ 3 ∣ u.x)) := by omega
  obtain ⟨v,w,he,hnw,hok⟩ : ∃ v w : Q, mul (-3) v w = u ∧ nor (-3) w = 3 ∧
      (¬ 3 ∣ ev t w ∨ ¬ 3 ∣ ev t (conj v)) := by
    rcases pick with ⟨⟨k,hk⟩,hp⟩|⟨⟨k,hk⟩,hp⟩
    · refine ⟨⟨k+u.y,-k⟩,⟨0,1⟩,?_,by decide,?_⟩
      · apply ext <;> dsimp [mul] <;> omega
      · dsimp [ev,conj]
        rcases hp with h|h
        · exact Or.inl (by simpa)
        by_cases ht' : 3 ∣ t
        · right; rintro ⟨n,h'⟩
          apply h
          obtain ⟨s,hs⟩ := ht'
          refine ⟨k+n-k*s,?_⟩
          linear_combination hk+h'-k*hs
        exact Or.inl (by simpa)
    · refine ⟨⟨-u.y,k⟩,⟨1,-1⟩,?_,by decide,?_⟩
      · apply ext <;> dsimp [mul] <;> omega
      · dsimp [ev,conj]
        by_cases ht' : 3 ∣ 1-t
        · right; rintro ⟨n,h'⟩
          have h : ¬ 3 ∣ u.x := hp.resolve_left (by omega)
          apply h
          obtain ⟨s,hs⟩ := ht'
          refine ⟨k+n-k*s,?_⟩
          linear_combination hk+h'-k*hs
        exact Or.inl (by simpa [sub_eq_add_neg] using ht')
  have hv : nor (-3) v = m := by rw [←he,nmul,hnw] at hn; omega
  have hw : m ∣ ev t w * ev t v := by
    rw [show ev t w * ev t v = ev t (mul (-3) v w) + (t^2-t-(-3))*(v.y*w.y) by dsimp [ev,mul]; ring,he]
    exact dvd_add hu (dvd_mul_of_dvd_left ht _)
  have hc (z : Q) : m ∣ (nor (-3) z-ev t (conj z)*ev t z) := by
    rw [show nor (-3) z-ev t (conj z)*ev t z = (t^2-t-(-3))*z.y^2 by dsimp [nor,ev,conj];ring]
    exact dvd_mul_of_dvd_left ht _
  have h3 : m ∣ 3 * ev t v := by
    rw [← hnw,show nor (-3) w * ev t v =
      (nor (-3) w-ev t (conj w)*ev t w)*ev t v + ev t (conj w)*(ev t w*ev t v) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hc w) _) (dvd_mul_of_dvd_right hw _)
  refine ⟨v,?_,hv⟩
  rcases hok with ho|ho
  · exact cancelThree h3 hw ho
  have h' := hc v
  rw [hv] at h'
  exact cancelThree h3 ((dvd_sub_right (dvd_refl m)).mp h') ho

lemma generator11 {m t : ℤ} (hm : 0 < m) (hm' : m%2=1)
    (ht : m ∣ t^2-t-(-3)) : ∃ v : Q, m ∣ ev t v ∧ nor (-3) v=m := by
  obtain ⟨u,hev,hu,hx,hy⟩ := rect m t hm
  have hn := from_ev u ht hev
  have hlo : 0 < nor (-3) u := by
    dsimp [nor]
    rcases hu with hu|hu
    · nlinarith [sq_pos_of_ne_zero hu,sq_nonneg (u.x+u.y),sq_nonneg u.y]
    · nlinarith [sq_pos_of_ne_zero hu,sq_nonneg (u.x+u.y),sq_nonneg u.x]
  have hhi : nor (-3) u < 4*m := by dsimp [nor]; nlinarith
  obtain ⟨q,hq⟩ := hn
  have hq' : 0 < q ∧ q < 4 := by
    rw [hq] at hlo hhi
    exact ⟨pos_of_mul_pos_right hlo hm.le,lt_of_mul_lt_mul_left (by linarith : m*q < m*4) hm.le⟩
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
  · exact ⟨u,hev,by omega⟩
  · have := avoidTwo u (by omega)
    omega
  exact reduceThree ht u hev (by omega)

lemma extract {h m : ℤ} {u : Q} (hm : m ≠ 0) (hn : nor h u = m^3)
    (hc : IsCoprime u.y m)
    (gen : ∀ t : ℤ, m ∣ t^2-t-h → ∃ d : Q, m ∣ ev t d ∧ nor h d=m) :
    ∃ d v : Q, nor h v = 1 ∧ u = mul h (cb h d) v := by
  have hc' : IsCoprime (m^3) (u.y^2) := hc.symm.pow
  obtain ⟨r,s,hs⟩ := (show IsCoprime u.y (m^3) from hc.pow_right)
  let t := -(u.x*r)
  have he : m^3 ∣ ev t u := by
    exact ⟨s*u.x,by dsimp [ev,t];linear_combination -u.x*hs⟩
  have ht : m^3 ∣ t^2-t-h := by
    apply hc'.dvd_of_dvd_mul_right
    rw [show (t^2-t-h)*u.y^2 = nor h u - ev t u * ev t (conj u) by
      dsimp [nor,ev,conj];ring,hn]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left he _)
  obtain ⟨d,hd,hnd⟩ := gen t ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans ht)
  let w := cb h d
  have hnw : nor h w = m^3 := by rw [show w=cb h d by rfl,ncb,hnd]
  have hw : m^3 ∣ ev t w := by
    have eq (a b : Q) : ev t (mul h a b) = ev t a * ev t b - (t^2-t-h)*(a.y*b.y) := by
      dsimp [ev,mul];ring
    unfold w cb
    rw [eq,eq,sub_mul,←pow_two,←pow_succ]
    exact dvd_sub (dvd_sub (pow_dvd_pow_of_dvd hd _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ht _) _)) (dvd_mul_of_dvd_left ht _)
  have hx : m^3 ∣ (mul h (conj w) u).x := by
    rw [show (mul h (conj w) u).x =
          ev t w * u.x + ((1-t)*w.y)*ev t u + (t^2-t-h)*(w.y*u.y) by dsimp [ev,mul,conj]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_right he _))
      (dvd_mul_of_dvd_left ht _)
  have hy : m^3 ∣ (mul h (conj w) u).y := by
    rw [show (mul h (conj w) u).y =
          ev t w * u.y - w.y*ev t u by dsimp [ev,mul,conj];ring]
    exact dvd_sub (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_right he _)
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hv : mul h (conj w) u = ⟨m^3*a,m^3*b⟩ := ext ha hb
  have h3 := pow_ne_zero 3 hm
  have heq : u = mul h w ⟨a,b⟩ := by
    have ht' := congrArg (mul h w) hv
    rw [←assoc,show mul h w (conj w) = ⟨nor h w,0⟩ by
      apply ext <;> dsimp [mul,conj,nor] <;> ring,hnw] at ht'
    apply ext
    · apply mul_left_cancel₀ h3
      convert congrArg Q.x ht' using 1 <;> dsimp [mul] <;> ring
    · apply mul_left_cancel₀ h3
      convert congrArg Q.y ht' using 1 <;> dsimp [mul] <;> ring
  refine ⟨d,⟨a,b⟩,?_,heq⟩
  rw [heq,nmul,hnw] at hn
  exact mul_left_cancel₀ h3 (by simpa using hn)

/-- Multiplication by one of the units 23 ± 4√33 decreases the
absolute second coefficient of every nonscalar norm-one unit. -/
def up : Q := ⟨19,8⟩
def dn : Q := ⟨27,-8⟩

lemma shape33 (v : Q) (hn : nor 8 v=1) :
    ∃ z : Q, v = cb 8 z ∨ mul 8 v up = cb 8 z ∨ mul 8 v dn = cb 8 z := by
  by_cases hv : v.y=0
  · have hx : v.x^2=1 := by simpa [nor,hv] using hn
    refine ⟨v, Or.inl ?_⟩
    apply ext <;> dsimp [cb,mul] <;> rw [hv] <;> simp [←sq,hx]
  let r := 2*v.x+v.y
  have hr : r^2=33*v.y^2+4 := by dsimp [nor] at hn;dsimp [r];linear_combination 4*hn
  have hy : 2 ≤ |v.y| := by
    by_contra! h
    rw [abs_lt] at h
    have hu : v.y=1 ∨ v.y = -1 := by omega
    rcases hu with hu|hu <;> rw [hu] at hr <;> norm_num at hr <;>
      rcases (show r ≤ -7 ∨ -6 ≤ r ∧ r ≤ 6 ∨ 7 ≤ r by omega) with hh|hh|hh <;> nlinarith
  have lo : 22*|v.y| < 4*|r| := by
    nlinarith [sq_abs v.y,sq_abs r, abs_nonneg r,abs_nonneg v.y]
  have hi : 4*|r| < 24*|v.y| := by
    nlinarith [sq_abs v.y,sq_abs r, abs_nonneg r,abs_nonneg v.y]
  have choice : (mul 8 v up).y.natAbs < v.y.natAbs ∨ (mul 8 v dn).y.natAbs < v.y.natAbs := by
    simp only [←Int.natCast_natAbs] at lo hi
    dsimp [up,dn,mul,r] at *
    omega
  rcases choice with h|h
  · obtain ⟨z,hz|hz|hz⟩ := shape33 (mul 8 v up) (by rw [nmul,hn]; decide)
    · exact ⟨z,Or.inr (Or.inl hz)⟩
    · refine ⟨mul 8 z dn, Or.inr (Or.inr ?_)⟩
      rw [mcb,←hz]
      apply ext <;> dsimp [cb,mul,up,dn] <;> ring
    · refine ⟨z, Or.inl ?_⟩
      rw [←hz]
      apply ext <;> dsimp [mul,up,dn] <;> ring
  · obtain ⟨z,hz|hz|hz⟩ := shape33 (mul 8 v dn) (by rw [nmul,hn]; decide)
    · exact ⟨z,Or.inr (Or.inr hz)⟩
    · refine ⟨z,Or.inl ?_⟩
      rw [←hz]
      apply ext <;> dsimp [mul,up,dn] <;> ring
    · refine ⟨mul 8 z up,Or.inr (Or.inl ?_)⟩
      rw [mcb,←hz]
      apply ext <;> dsimp [cb,mul,up,dn] <;> ring
termination_by v.y.natAbs

lemma three_cb (z : Q) : 3 ∣ (cb 8 z).y := by
  exact ⟨z.x^2*z.y+z.x*z.y^2+3*z.y^3, by dsimp [cb,mul];ring⟩

lemma cube33 (v : Q) (hn : nor 8 v = 1) (hy : 3 ∣ v.y) :
    ∃ z : Q, v=cb 8 z := by
  have hx : ¬3 ∣ v.x := by
    rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := hy
    have : (3:ℤ) ∣ 1 := ⟨3*(a^2+a*b-8*b^2),by rw [←hn];dsimp [nor];rw [ha,hb];ring⟩
    omega
  obtain ⟨z,hz|hz|hz⟩ := shape33 v hn
  · exact ⟨z,hz⟩
  · have h := three_cb z
    rw [←hz] at h; dsimp [up,mul] at h; omega
  · have h := three_cb z
    rw [←hz] at h; dsimp [dn,mul] at h; omega

lemma take33 (u : Q) (m : ℤ) (hm : m%3=1) (hm' : m%2=1) (hu : 3 ∣ u.y)
    (hn : nor 8 u = m^3) (hc : IsCoprime u.y m) :
    ∃ z : Q, u=cb 8 z ∧ nor 8 z=m := by
  obtain ⟨d,v,hv,he⟩ := extract (by omega : m ≠ 0) hn hc (fun _ => generator33 hm hm')
  have hy : 3 ∣ v.y := by
    have hh := three_cb d
    have hn' : 3 ∣ (cb 8 d).x*v.y := by
      rw [he] at hu
      dsimp [mul] at hu
      have hh' := dvd_sub hu (dvd_mul_of_dvd_left hh (v.x+v.y))
      obtain ⟨k,hk⟩ := hh'
      exact ⟨k,by linear_combination hk⟩
    rcases (show Prime (3:ℤ) by norm_num).dvd_or_dvd hn' with h|h
    · have h3 : 3 ∣ nor 8 u := by
        rw [he,nmul]
        apply dvd_mul_of_dvd_left
        dsimp [nor]
        exact dvd_sub (dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_left h _))
          (dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _)
      rw [hn] at h3
      have := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow h3
      omega
    exact h
  obtain ⟨w,hw⟩ := cube33 v hv hy
  rw [hw,←mcb] at he
  refine ⟨mul 8 d w,he,?_⟩
  rw [he,ncb] at hn
  exact (show Odd 3 by decide).pow_injective hn

lemma take11 (u : Q) (m : ℤ) (hm : 0 < m) (hm' : m%2=1)
    (hn : nor (-3) u = m^3) (hc : IsCoprime u.y m) :
    ∃ z : Q, u=cb (-3) z ∧ nor (-3) z=m := by
  obtain ⟨d,v,hv,he⟩ := extract hm.ne' hn hc (fun _ => generator11 hm hm')
  have hy : v.y=0 := by
    by_contra h
    dsimp [nor] at hv
    nlinarith [sq_nonneg (2*v.x+v.y),show 1 ≤ v.y^2 by
      rcases lt_or_gt_of_ne h with h|h <;> nlinarith]
  have hx : v.x^2=1 := by simpa [nor,hy] using hv
  have hw : v=cb (-3) v := by
    apply ext <;> dsimp [cb,mul] <;> rw [hy] <;> simp [←sq,hx]
  have he' : u=cb (-3) (mul (-3) d v) := by
    rw [mcb,←hw]; exact he
  refine ⟨_,he',?_⟩
  rw [he',ncb] at hn
  exact (show Odd 3 by decide).pow_injective hn

end Quad

/-! ## The two 3-isogenies, in coordinates -/

def cr (a b : ℚ) : ℚ := a^3+99*a*b^2
def ci (a b : ℚ) : ℚ := 3*a^2*b+33*b^3

/-- Here (C + 3√33 B³)/(9+3√33) is integral of cube norm.
The congruence modulo 27 removes the fundamental-unit ambiguity. -/
lemma first (a b c : ℤ) (hb : b ≠ 0) (hc : IsCoprime c b)
    (he : c^2=a^3+297*b^6) (ha : a%4=2) (ha' : a%9=3)
    (hcc : 108 ∣ c-9*b^3) :
    ∃ p q : ℚ, p^2-33*q^2 ≠ 0 ∧ cr p q + 3*ci p q=1 ∧
      (c:ℚ)/b^3 = 9*cr p q+99*ci p q := by
  obtain ⟨t,ht⟩ := hcc
  obtain ⟨m,hm⟩ : ∃ m : ℤ, a = -6*m := ⟨-(a/6),by omega⟩
  have hm' : m%3=1 := by omega
  have hm'' : m%2=1 := by omega
  let u : Quad.Q := ⟨b^3-6*t,3*t⟩
  have hct : c=9*b^3+108*t := by linear_combination ht
  have hn : Quad.nor 8 u = m^3 := by
    rw [hm,hct] at he
    dsimp [u,Quad.nor]
    apply mul_left_cancel₀ (by decide : (216:ℤ) ≠ 0)
    linear_combination -he
  have hu : IsCoprime u.y m := by
    have hc' : IsCoprime (3*t) b := by
      obtain ⟨r,s,hr⟩ := hc
      exact ⟨36*r,s+9*r*b^2,by linear_combination hr-r*ht⟩
    obtain ⟨r,s,hr⟩ := (show IsCoprime (3*t) (b^6) from hc'.pow_right)
    apply (IsCoprime.pow_right_iff (m:=3) (by decide)).mp
    rw [←hn]
    refine ⟨r+s*(3*b^3+18*t),s,?_⟩
    dsimp [u,Quad.nor];linear_combination hr
  obtain ⟨z,hz,hz'⟩ := Quad.take33 u m hm' hm'' ⟨t,rfl⟩ hn hu
  have hz₁ := congrArg Quad.Q.x hz
  have hz₂ := congrArg Quad.Q.y hz
  dsimp [u,Quad.cb,Quad.mul] at hz₁ hz₂
  let p := (2*(z.x:ℚ)+z.y)/(2*b)
  let q := (z.y:ℚ)/(2*b)
  have hn' : p^2-33*q^2=(m:ℚ)/b^2 := by
    dsimp [p,q];rw [←hz'];unfold Quad.nor;push_cast;field_simp;ring
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have h₁ := congrArg (Int.cast : ℤ → ℚ) hz₁
  have h₂ := congrArg (Int.cast : ℤ → ℚ) hz₂
  push_cast at h₁ h₂
  have hr : cr p q = ((b:ℚ)^3-6*t+3*t/2)/b^3 := by
    dsimp [cr,p,q];field_simp
    linear_combination -8*h₁-4*h₂
  have hi : ci p q = (3*(t:ℚ)/2)/b^3 := by
    dsimp [ci,p,q];field_simp
    linear_combination -4*h₂
  refine ⟨p,q,?_,?_,?_⟩
  · rw [hn']
    exact div_ne_zero (by exact_mod_cast (show m ≠ 0 by clear * - hm';omega)) (pow_ne_zero _ hb')
  · rw [hr,hi];field_simp; ring
  · rw [hr,hi,hct];push_cast;field_simp;ring

/-- Take the third intersection with the line joining (U,V) to (-6,-9).
Its second coordinate S satisfies S+3√33 = (a+b√33)³. -/
lemma secant (U V p q : ℚ) (he : V^2=U^3+297) (hu : U+6≠0)
    (hn : p^2-33*q^2 ≠ 0) (hp : cr p q+3*ci p q=1)
    (hv : V=9*cr p q+99*ci p q) :
    let m := (V+9)/(U+6)
    let S := m*(m^2+12-U)-9
    ∃ a b : ℚ, S=cr a b ∧ ci a b=3 := by
  intro m S
  let c := 6*m-9
  let P := cr p q
  let Q := ci p q
  change P+3*Q=1 at hp
  change V=9*P+99*Q at hv
  have hm : V=m*(U+6)-9 := by dsimp [m];field_simp;ring
  have hF : m^2*(U+6)-18*m-U^2+6*U-36=0 := by
    apply mul_left_cancel₀ hu
    rw [hm] at he
    linear_combination he
  have hl : 216*P= -9*V+297 := by linear_combination 297*hp+9*hv
  have hr : 216*Q=3*V-27 := by linear_combination -27*hp-3*hv
  have h₁ : 216*(P*S+99*Q)=cr c 3 := by
    rw [mul_add,←mul_assoc 216 P S,hl,show 216*(99*Q)=99*(216*Q) by ring,hr,hm]
    dsimp [S,c,cr];linear_combination -9*m^2*hF
  have h₂ : 216*(3*P+Q*S)=ci c 3 := by
    rw [mul_add,show 216*(3*P)=3*(216*P) by ring,hl,←mul_assoc 216 Q S,hr,hm]
    dsimp [S,c,ci];linear_combination 3*m^2*hF
  let a := (p*c-99*q)/(6*(p^2-33*q^2))
  let b := (3*p-c*q)/(6*(p^2-33*q^2))
  have hd : 6*(p^2-33*q^2) ≠ 0 := mul_ne_zero (by norm_num) hn
  have hac : (6*(p^2-33*q^2))*a=p*c-99*q := mul_div_cancel₀ _ hd
  have hbc : (6*(p^2-33*q^2))*b=3*p-c*q := mul_div_cancel₀ _ hd
  have ha : 6*(p*a+33*q*b)=c := by
    apply mul_left_cancel₀ hn;linear_combination p*hac+33*q*hbc
  have hb : 6*(p*b+q*a)=3 := by
    apply mul_left_cancel₀ hn;linear_combination q*hac+p*hbc
  have h₃ : 216*(P*cr a b+33*Q*ci a b)=cr c 3 := by
    conv_rhs => rw [←ha,←hb]
    dsimp [P,Q,cr,ci];ring
  have h₄ : 216*(P*ci a b+Q*cr a b)=ci c 3 := by
    conv_rhs => rw [←ha,←hb]
    dsimp [P,Q,cr,ci];ring
  have hn' : 216*(P^2-33*Q^2) ≠ 0 := by
    rw [show P^2-33*Q^2=(p^2-33*q^2)^3 by dsimp [P,Q,cr,ci];ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  refine ⟨a,b,?_,?_⟩
  · apply mul_left_cancel₀ hn'
    linear_combination P*h₁-33*Q*h₂-P*h₃+33*Q*h₄
  · apply mul_left_cancel₀ hn'
    linear_combination Q*h₁-P*h₂-Q*h₃+P*h₄

lemma second {a b c : ℤ} (hb : 0 < b) (ha : IsCoprime a b)
    (he : c^2 = a^3+(-11)*b^6) : ∃ w : ℤ, 3*a*w = 2*b^3+11*w^3 := by
  have ha' : 0 < a := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg a)
    nlinarith [show 0 < b^6 by positivity]
  have ho : a%2=1 := by
    by_contra h
    have hc : ∀ x y z : ZMod 8, z^2=x^3+(-11)*y^6 → 4*x=0 → 4*y=0 := by decide +kernel
    have he' := congrArg (Int.cast : ℤ → ZMod 8) he
    push_cast at he'
    have hxa : (4:ZMod 8)*a=0 := by
      rw [←Int.cast_ofNat (R:=ZMod 8) (n:=4), ←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    have hxb := hc a b c he' hxa
    have ha₂ : (a:ZMod 2)=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    have hb₂ : (b:ZMod 2)=0 := by
      have hh : (8:ℤ) ∣ 4*b := by
        have hcast : ((4*b:ℤ):ZMod 8)=0 := by simpa using hxb
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    exact nz_coprime ha hb₂ ha₂
  let u : Quad.Q := ⟨c-b^3,2*b^3⟩
  have hn : Quad.nor (-3) u = a^3 := by dsimp [Quad.nor,u]; linear_combination he
  have h2 : IsCoprime 2 a := ⟨-(a/2),1,by omega⟩
  have hu : IsCoprime u.y a := h2.mul_left ha.symm.pow_left
  obtain ⟨z,hz,hz'⟩ := Quad.take11 u a ha' ho hn hu
  have hy := congrArg Quad.Q.y hz
  dsimp [u,Quad.cb,Quad.mul] at hy
  exact ⟨z.y,by rw [←hz']; dsimp [Quad.nor]; linear_combination -hy⟩

lemma to_other {a b : ℚ} (hi : ci a b = 3) :
    ∃ r t w : ℤ, 0 < t ∧ IsCoprime r t ∧ r ≠ 0 ∧
       (∃ z : ℤ, 3*r*z=2*t^3+11*z^3) ∧ w^2=r^3+(-11)*t^6 ∧
       cr a b * ((t:ℚ)^3*r^3) = w*(r^3+88*(t:ℚ)^6) := by
  unfold ci at hi
  have h : a^2*b+11*b^3=1 := by linear_combination hi/3
  have hb : b≠0 := by intro hz; rw [hz] at hi;norm_num at hi
  have h' : (a/b)^2 = (1/b)^3+((-11:ℤ):ℚ) := by push_cast;field_simp;linear_combination h
  obtain ⟨r,t,w,ht,hr,_,h₁,h₂,he⟩ := clearRat _ _ (-11) h'
  have ht' : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have hr' : r ≠ 0 := by intro h0;rw [h0] at h₁;simp [hb] at h₁
  refine ⟨r,t,w,ht,hr,hr',second ht hr he,he,?_⟩
  have hm : cr a b = (a/b)*((1/b)^3+88)/((1/b)^3) := by
    dsimp [cr];field_simp
    linear_combination a*h
  rw [h₁,h₂] at hm
  have hr'' : (r:ℚ)≠0 := by exact_mod_cast hr'
  rw [hm];field_simp

def M {R : Type} [CommRing R] (a b : R) := b*(a+6*b^2)
def NN {R : Type} [CommRing R] (a b c : R) :=
  (c+9*b^3)*((c+9*b^3)^2*b^2+(12*b^2-a)*(M a b)^2) - 9*((M a b)^3*b^2)
def DD {R : Type} [CommRing R] (a b : R) := (M a b)^3*b^2
def sec {R : Type} [Field R] (u v : R) :=
  let m := (v+9)/(u+6)
  m*(m^2+12-u)-9

lemma slope_clear {R : Type} [Field R] (a b c : R) (hb : b ≠ 0) (hu : a/b^2+6 ≠ 0) :
    sec (a/b^2) (c/b^3) * DD a b = NN a b c := by
  let m := (c/b^3+9)/(a/b^2+6)
  have he : m*M a b = c+9*b^3 := by
    have hu' : m*(a/b^2+6) = c/b^3+9 := div_mul_cancel₀ _ hu
    rw [show M a b = (a/b^2+6)*b^3 by dsimp [M]; field_simp,←mul_assoc,hu']
    field_simp
  have ha : a/b^2*b^2=a := div_mul_cancel₀ _ (pow_ne_zero _ hb)
  change (m*(m^2+12-a/b^2)-9)*_ = _
  unfold NN DD
  rw [←he]
  linear_combination -m*(M a b)^3*ha

lemma pw_inv {x : K} (hx : x ≠ 0) : pw x 227 = x⁻¹ := by
  rw [pw_eq]
  apply mul_right_cancel₀ hx
  rw [←pow_succ,inv_mul_cancel₀ hx]
  exact ZMod.pow_card_sub_one_eq_one hx

lemma d_elim (r t z S : K) (hr : r ≠ 0) (ht : t ≠ 0)
    (hz : 3*r*z=2*t^3+11*z^3)
    (hS : S^2 = ((r/t^2)^3-11)*(((r/t^2)^3+88)/((r/t^2)^3))^2) :
    elim (S^2)=0 := by
  let d := z/(2*t)
  have he : (r/t^2)*(3*d)=1+44*d^3 := by
    dsimp [d]
    have h2 : (2:K)≠0 := by decide
    field_simp
    linear_combination 4*hz
  have hd : 3*d ≠ 0 := by
    intro h
    have hz' : d=0 := (mul_eq_zero.mp h).resolve_left (by decide)
    rw [hz'] at he
    simp at he
  have hq : S^2 = qVal d := by
    have hu : 1+44*d^3=(r/t^2)*(3*d) := he.symm
    dsimp [qVal]
    rw [hu,pw_inv hd,mul_inv_cancel_right₀ hd,
      pw_inv (pow_ne_zero 3 (div_ne_zero hr (pow_ne_zero 2 ht)))]
    simpa [div_eq_mul_inv] using hS
  rw [hq]
  apply dTable
  rw [←hq]
  rcases eq_or_ne S 0 with h|h
  · right;simp [h]
  left;rw [pw_eq,←pow_mul]
  exact ZMod.pow_card_sub_one_eq_one h

lemma mod_lift (a b c r t z w : K) (hb : b ≠ 0)
    (ha : a/b^2+6 ≠ 0) (hp : t=0 → r≠0)
    (hz : 3*r*z=2*t^3+11*z^3) (he : w^2=r^3+(-11)*t^6)
    (hN : NN a b c*(t^3*r^3) = w*(r^3+88*t^6)*DD a b) :
    elim (sVal (a/b^2) (c/b^3) ^ 2)=0 := by
  have h6 : a+6*b^2 ≠ 0 := by
    intro h
    apply ha
    field_simp
    linear_combination h
  have hD : DD a b ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hb h6)) (pow_ne_zero _ hb)
  let S := sVal (a/b^2) (c/b^3)
  have hs : S * DD a b = NN a b c := by
    dsimp [S,sVal]
    rw [pw_inv ha, ←div_eq_mul_inv]
    exact slope_clear a b c hb ha
  have hN' : S*(t^3*r^3)=w*(r^3+88*t^6) := by
    apply mul_right_cancel₀ hD
    rw [mul_right_comm,hs]
    exact hN
  have ht : t ≠ 0 := by
    intro h
    have hr := hp h
    have hw : w≠0 := by intro h'; rw [h,h'] at he;simp at he;exact pow_ne_zero 3 hr he.symm
    rw [h] at hN'; simp [hr,hw] at hN'
  have hr : r ≠ 0 := by
    intro h
    have hw : w≠0 := by intro h';rw [h,h'] at he;simp [ht,show (11:K)≠0 by decide] at he
    rw [h] at hN'; simp [ht,hw,show (88:K)≠0 by decide] at hN'
  refine d_elim r t z S hr ht hz ?_
  have h' := congrArg (fun x : K => x^2) hN'
  rw [mul_pow w,he] at h'
  field_simp
  convert h' using 1 <;> ring

lemma point_obstruction {a b c : ℤ} (hb : 0 < b) (ha : IsCoprime a b) (hc : IsCoprime c b)
    (he : c^2=a^3+297*b^6) (ha₂ : a%4=2) (ha₃ : a%9=3)
    (hcc : 108 ∣ c-9*b^3) (h8 : (34*a+123*b^2)%8=7)
    (hpass : (b:K)≠0 → passes ((a:K)/b^2) ((c:K)/b^3)) : False := by
  have hj := jacobi_obstruction ha he h8
  have hb' : (b:K) ≠ 0 := by
    intro hz
    have h := nz_coprime ha hz
    have e := congrArg (Int.cast : ℤ → K) he
    push_cast at e
    rw [hz,zero_pow (by decide : 6≠0),mul_zero,add_zero] at e
    have hn := nz_coprime hc hz
    apply hj
    rw [hz,zero_pow (by decide : 2≠0),mul_zero,sub_zero]
    have h' := congrArg (fun x : K => x^114) e
    change ((c:K)^2)^114 = ((a:K)^3)^114 at h'
    rw [←pow_mul,←pow_mul,show 3*114=228+114 by decide,pow_add,
      show (a:K)^228=1 from ZMod.pow_card_sub_one_eq_one h,one_mul] at h'
    exact h'.symm.trans (ZMod.pow_card_sub_one_eq_one hn)
  obtain ⟨hu,_,ht⟩ := hpass hb'
  have hu' := sub_ne_zero.mpr hu
  rw [sub_neg_eq_add] at hu'
  have hm : (a:ℚ)/b^2+6 ≠ 0 := by
    intro hz
    field_simp at hz
    rw [mul_zero] at hz
    have h0 : a+b^2*6=0 := by exact_mod_cast hz
    have h0' := congrArg (Int.cast : ℤ → K) h0
    push_cast at h0'
    apply hu'
    field_simp
    linear_combination h0'
  have he' : ((c:ℚ)/b^3)^2 = ((a:ℚ)/b^2)^3+297 := by
    have e := congrArg (Int.cast : ℤ → ℚ) he;push_cast at e
    field_simp
    linear_combination e
  obtain ⟨p,q,hpq,hp,hq⟩ := first a b c hb.ne' hc he ha₂ ha₃ hcc
  obtain ⟨x,y,hx,hy⟩ := secant _ _ p q he' hm hpq hp hq
  obtain ⟨r,t,w,_,hr,_,⟨z,hz⟩,hw,hs⟩ := to_other hy
  have hN : NN a b c * (t^3*r^3) = w*(r^3+88*t^6)*DD a b := by
    have h₁ := slope_clear (a:ℚ) b c (by positivity) hm
    change sec ((a:ℚ)/b^2) ((c:ℚ)/b^3) = cr x y at hx
    rw [hx] at h₁
    have h₂ : NN (a:ℚ) b c * (t^3*(r:ℚ)^3) = w*(r^3+88*(t:ℚ)^6)*DD (a:ℚ) b := by
      rw [←h₁,mul_right_comm,hs]
    unfold NN DD M at h₂ ⊢
    exact_mod_cast h₂
  have hNk : NN (a:K) b c * ((t:K)^3*r^3) = w*((r:K)^3+88*t^6)*DD (a:K) b := by
    have h' := congrArg (Int.cast : ℤ → K) hN
    unfold NN DD M at h' ⊢
    push_cast at h'
    exact h'
  have hz' := congrArg (Int.cast : ℤ → K) hz
  have hw' := congrArg (Int.cast : ℤ → K) hw
  push_cast at hz' hw'
  have hh := mod_lift _ _ _ _ _ _ _ hb' hu' (nz_coprime hr) hz' hw' hNk
  have hh' := ht.resolve_right (not_not.mpr hh)
  rw [pw_eq,show (a:K)/b^2-57=((a:K)-57*b^2)/b^2 by field_simp,
    div_pow,←pow_mul,show (b:K)^(2*114)=1 from ZMod.pow_card_sub_one_eq_one hb',div_one] at hh'
  exact hj hh'

/-! ## The plane cubic and its two charts on the Mordell curve -/

def X' {R : Type} [CommRing R] (x u z : R) : R :=
  6*u^2-45*u*x-18*u*z-18*x^2-126*x*z-75*z^2
def Y' {R : Type} [CommRing R] (x u z : R) : R :=
  630*u^2*x+414*u^2*z+783*u*x^2+2349*u*x*z+1206*u*z^2+
  459*x^3+810*x^2*z+675*x*z^2+225*z^3

lemma charts (x u z : ℤ) (hf : F x u z=0) (hu : u≠0) :
    ∃ a b c : ℤ, 0<b ∧ IsCoprime a b ∧ IsCoprime c b ∧ c^2=a^3+297*b^6 ∧
      a*u^2 = X x u z*b^2 ∧ c*u^3 = Y x u z*b^3 ∧
      a*(3*x+2*z)^2 = X' x u z*b^2 ∧ c*(3*x+2*z)^3 = Y' x u z*b^3 := by
  have he : Y x u z ^2 = X x u z ^3+297*u^6 := by
    unfold Y X;unfold F at hf
    linear_combination -27*u*(8*u^2+9*u*x+12*u*z+9*z^2)*hf
  have hX : X x u z*(3*x+2*z)^2 = X' x u z*u^2 := by
    unfold X X';unfold F at hf
    linear_combination 3*(-u+9*x+6*z)*hf
  have hY : Y x u z*(3*x+2*z)^3 = Y' x u z*u^3 := by
    unfold Y X Y';unfold F at hf
    linear_combination 9*(-35*u^2*x-23*u^2*z+9*u*x^2+9*u*x*z+
      2*u*z^2+27*x^2*z+36*x*z^2+12*z^3)*hf
  have hu' : (u:ℚ)≠0 := by exact_mod_cast hu
  have he' : (((Y x u z:ℤ):ℚ)/u^3)^2 = (((X x u z:ℤ):ℚ)/u^2)^3+((297:ℤ):ℚ) := by
    field_simp
    have e := congrArg (Int.cast : ℤ → ℚ) he;push_cast at e
    linear_combination e
  obtain ⟨a,b,c,hb,ha,hc,huv,hvv,hec⟩ := clearRat _ _ (297:ℤ) he'
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hAu : a*u^2 = X x u z*b^2 := by
    have := (div_eq_div_iff (pow_ne_zero _ hu') (pow_ne_zero _ hb')).mp huv
    exact_mod_cast this.symm
  have hCu : c*u^3 = Y x u z*b^3 := by
    have := (div_eq_div_iff (pow_ne_zero _ hu') (pow_ne_zero _ hb')).mp hvv
    exact_mod_cast this.symm
  refine ⟨a,b,c,hb,ha,hc,hec,hAu,hCu,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination (3*x+2*z)^2*hAu+b^2*hX
  · apply mul_right_cancel₀ (pow_ne_zero 3 hu)
    linear_combination (3*x+2*z)^3*hCu+b^3*hY

lemma pass_chart (x u z a b c : K) (hb : b ≠ 0)
    (hD : D x u z=1) (hX : a*u^2=X x u z*b^2) (hY : c*u^3=Y x u z*b^3)
    (hX' : a*(3*x+2*z)^2=X' x u z*b^2) (hY' : c*(3*x+2*z)^3=Y' x u z*b^3)
    (hF : F x u z=0) : passes (a/b^2) (c/b^3) := by
  rcases eq_or_ne u 0 with hu|hu
  · subst u
    have hz : z=0 := by
      have hh : 9*z^2*b^2=0 := by simpa [X,eq_comm] using hX
      by_contra hn
      exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hn)) (pow_ne_zero _ hb) hh
    subst z
    have hx : x≠0 := by intro hx;subst x; simp [D] at hD
    have h₁ : a/b^2 = -2 := by
      apply (div_eq_iff (pow_ne_zero _ hb)).mpr
      apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (show (3:K)≠0 by decide) hx))
      dsimp [X'] at hX'
      linear_combination hX'
    have h₂ : c/b^3 = 17 := by
      apply (div_eq_iff (pow_ne_zero _ hb)).mpr
      apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (show (3:K)≠0 by decide) hx))
      dsimp [Y'] at hY'
      linear_combination hY'
    rw [h₁,h₂]; exact passExc
  have h₁ : a/b^2 = X (x/u) 1 (z/u) := by
    dsimp [X] at hX ⊢
    field_simp;linear_combination hX
  have h₂ : c/b^3 = Y (x/u) 1 (z/u) := by
    dsimp [Y,X] at hY ⊢
    field_simp;linear_combination hY
  have h₃ : F (x/u) 1 (z/u)=0 := by
    dsimp [F] at hF ⊢
    field_simp;linear_combination hF
  have h₄ : D (x/u) 1 (z/u) = 1/u^3 := by
    dsimp [D] at hD ⊢
    field_simp;linear_combination hD
  rw [h₁,h₂]
  apply table _ _ h₃
  rw [h₄,div_pow,one_pow,←pow_mul,show u^(3*76)=1 from ZMod.pow_card_sub_one_eq_one hu,div_one]

lemma three_chart (x u z : ℤ) (hx : x%3=2) (hu : u%3=2) (hz : z%3=1) :
    X x u z % 9=3 ∧ 27 ∣ Y x u z - 9*u^3 := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, x = 2+3*i := ⟨x/3,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, u = 2+3*j := ⟨u/3,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : ℤ, z = 1+3*k := ⟨z/3,by omega⟩
  subst x u z
  dsimp [Y,X]
  ring_nf
  constructor <;> omega

lemma two_chart (x u z : ℤ) (hf : F x u z = 0)
    (hx : x%2=1) (hu : u%2=0) (hz : z%2=0) :
    X' x u z % 4=2 ∧ 4 ∣ Y' x u z - (3*x+2*z)^3 := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, x = 1+2*i := ⟨x/2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, u = 2*j := ⟨u/2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : ℤ, z = 2*k := ⟨z/2,by omega⟩
  subst x u z
  dsimp [F] at hf
  dsimp [X',Y']
  ring_nf at hf ⊢
  constructor <;> omega

lemma scaled_integers {a b d t : ℤ} (ha : IsCoprime a b) (h : a*d^2=t*b^2) :
    b ∣ d := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
  apply ha.symm.pow_left.dvd_of_dvd_mul_left
  rw [h];exact dvd_mul_left _ _

lemma cube_mod {c b y u h n : ℤ} (h1 : c*u^3=y*b^3)
    (ho : IsCoprime n u) (hy : n ∣ y-h*u^3) :
    n ∣ c-h*b^3 := by
  apply (show IsCoprime n (u^3) from ho.pow_right).dvd_of_dvd_mul_right
  rw [show (c-h*b^3)*u^3=(y-h*u^3)*b^3 by linear_combination h1]
  exact dvd_mul_of_dvd_left hy _

lemma mod_p_sq (b : ℤ) (h : ¬3 ∣ b) : 3 ∣ b^2-1 := by
  have he : 3 ∣ b-1 ∨ 3 ∣ b+1 := by omega
  rw [show b^2-1=(b-1)*(b+1) by ring]
  exact he.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)

lemma residue3 (x u z a b c : ℤ) (ha : IsCoprime a b)
    (hx : x%3=2) (hu : u%3=2) (hz : z%3=1)
    (hX : a*u^2=X x u z*b^2) (hY : c*u^3=Y x u z*b^3) :
    a%9=3 ∧ 27 ∣ c-9*b^3 := by
  have hc : IsCoprime 3 u := ⟨(u+1)/3,-1,by omega⟩
  have ho : IsCoprime 9 (u^2) := by
    rw [show (9:ℤ)=3^2 by decide];exact hc.pow
  obtain ⟨h₁,h₂⟩ := three_chart x u z hx hu hz
  refine ⟨?_, cube_mod hY (by rw [show (27:ℤ)=3^3 by decide];exact hc.pow_left) h₂⟩
  have hb : ¬3 ∣ b := fun h => (show ¬3 ∣ u by omega) (h.trans (scaled_integers ha hX))
  obtain ⟨s,hs⟩ := mod_p_sq u (by omega)
  obtain ⟨t,ht⟩ := mod_p_sq b hb
  obtain ⟨v,hv⟩ : (9:ℤ) ∣ X x u z-3 := by omega
  have hd : 9 ∣ a-3 := by
    apply ho.dvd_of_dvd_mul_right
    refine ⟨v*b^2+t-s,?_⟩
    linear_combination hX+b^2*hv+3*ht-3*hs
  omega

lemma residue2 (x u z a b c : ℤ) (ha : IsCoprime a b)
    (hf : F x u z = 0) (hx : x%2=1) (hu : u%2=0) (hz : z%2=0)
    (hX : a*(3*x+2*z)^2=X' x u z*b^2) (hY : c*(3*x+2*z)^3=Y' x u z*b^3) :
    a%4=2 ∧ 4 ∣ c-9*b^3 ∧ (34*a+123*b^2)%8=7 := by
  let d := 3*x+2*z
  have hd : d%2=1 := by dsimp [d];omega
  have hb : ¬2 ∣ b := fun h => (show ¬2 ∣ d by omega) (h.trans (scaled_integers ha hX))
  have hc : IsCoprime 2 d := ⟨(d+1)/2,-1,by omega⟩
  have ho : IsCoprime 4 (d^2) := by
    rw [show (4:ℤ)=2^2 by decide]; exact hc.pow
  obtain ⟨h₁,h₂⟩ := two_chart x u z hf hx hu hz
  have h₃ : 4 ∣ c-1*b^3 := by
    exact cube_mod hY (by rw [show (4:ℤ)=2^2 by decide];exact hc.pow_left) (by simpa using h₂)
  have he : ∀ n : ℤ, ¬ 2 ∣ n → 8 ∣ n^2-1 := by
    intro n hn
    obtain ⟨k,hk⟩ : ∃ k : ℤ, n=2*k+1 := ⟨n/2,by omega⟩
    have hh : 2 ∣ k*(k+1) := by
      rcases (show 2 ∣ k ∨ 2 ∣ k+1 by omega) with h|h
      · exact dvd_mul_of_dvd_left h _
      exact dvd_mul_of_dvd_right h _
    obtain ⟨l,hl⟩ := hh
    subst n
    exact ⟨l,by linear_combination 4*hl⟩
  obtain ⟨s,hs⟩ := he d (by omega)
  obtain ⟨t,ht⟩ := he b hb
  obtain ⟨v,hv⟩ : (4:ℤ) ∣ X' x u z-2 := by omega
  have h₄ : 4 ∣ a-2 := by
    apply ho.dvd_of_dvd_mul_right
    refine ⟨v*b^2+4*t-4*s,?_⟩
    change a*d^2 = _ at hX
    linear_combination hX+b^2*hv+2*ht-2*hs
  omega

theorem obstruction (x u z : ℤ)
    (hf : F x u z=0) (hd : D x u z=1)
    (hx : x%2=1) (hu : u%2=0) (hz : z%2=0)
    (hx' : x%3=2) (hu' : u%3=2) (hz' : z%3=1) : False := by
  obtain ⟨a,b,c,hb,ha,hc,he,hX,hY,hX',hY'⟩ := charts x u z hf (by omega)
  obtain ⟨ha₂,hc₂,h8⟩ := residue2 x u z a b c ha hf hx hu hz hX' hY'
  obtain ⟨ha₃,hc₃⟩ := residue3 x u z a b c ha hx' hu' hz' hX hY
  have hc' : 108 ∣ c-9*b^3 := by omega
  apply point_obstruction hb ha hc he ha₂ ha₃ hc' h8
  intro hk
  apply pass_chart (x:K) u z a b c hk
  · have h := congrArg (Int.cast : ℤ → K) hd; simpa [D] using h
  · have h := congrArg (Int.cast : ℤ → K) hX; simpa [X] using h
  · have h := congrArg (Int.cast : ℤ → K) hY; simpa [X,Y] using h
  · have h := congrArg (Int.cast : ℤ → K) hX'; simpa [X'] using h
  · have h := congrArg (Int.cast : ℤ → K) hY'; simpa [Y'] using h
  · have h := congrArg (Int.cast : ℤ → K) hf; simpa [F] using h

end Sieve229

namespace Tribonacci229

/-! ## The unit exponent and the two small local conditions -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma unit_classes : ∀ x y z : ZMod 9,
    ¬ (X3 x y z=5 ∧ Y3 x y z=0 ∧ Z3 x y z=0) ∧
    ¬ (Y3 x y z+Z3 x y z=5 ∧ Y3 x y z+2*Z3 x y z=0 ∧ X3 x y z+Y3 x y z+2*Z3 x y z=0) ∧
    (Z3 x y z=5 → X3 x y z+Z3 x y z=0 → Y3 x y z+Z3 x y z=0 →
      3*x=6 ∧ 3*y=3 ∧ 3*z=3) := by
  decide +kernel

lemma parity : ∀ x y z : ZMod 2, Z3 x y z-X3 x y z=1 → Y3 x y z+Z3 x y z=0 →
    x=1 ∧ y=0 ∧ z=0 := by decide

lemma castnine (v : E) :
    ¬ (((cube v).x:ZMod 9)=5 ∧ ((cube v).y:ZMod 9)=0 ∧ ((cube v).z:ZMod 9)=0) ∧
    ¬ (((cube v).y:ZMod 9)+(cube v).z=5 ∧ ((cube v).y:ZMod 9)+2*(cube v).z=0 ∧
      ((cube v).x:ZMod 9)+(cube v).y+2*(cube v).z=0) ∧
    (((cube v).z:ZMod 9)=5 → ((cube v).x:ZMod 9)+(cube v).z=0 →
      ((cube v).y:ZMod 9)+(cube v).z=0 →
      3*(v.x:ZMod 9)=6 ∧ 3*(v.y:ZMod 9)=3 ∧ 3*(v.z:ZMod 9)=3) := by
  rw [cube_coords]
  simpa [X3,Y3,Z3] using unit_classes v.x v.y v.z

lemma casttwo (v : E) (hd : (cube v).z-(cube v).x=1) (hf : (cube v).y+(cube v).z=0) :
    v.x%2=1 ∧ v.y%2=0 ∧ v.z%2=0 := by
  have h : (v.x:ZMod 2)=1 ∧ (v.y:ZMod 2)=0 ∧ (v.z:ZMod 2)=0 := by
    apply parity
    · have h := congrArg (Int.cast : ℤ → ZMod 2) hd
      rw [cube_coords] at h; simpa [X3,Z3] using h
    · have h := congrArg (Int.cast : ℤ → ZMod 2) hf
      rw [cube_coords] at h; simpa [Y3,Z3] using h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have x := (ZMod.intCast_zmod_eq_zero_iff_dvd (v.x-1) 2).mp (by simp [h₁])
  have y := (ZMod.intCast_zmod_eq_zero_iff_dvd v.y 2).mp h₂
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd v.z 2).mp h₃
  omega

lemma incompatible {j : ℕ} (hj : j%9=4) (v w : E)
    (hw : w = e ∨ w = t ∨ w = mul t t) (h : mul (cube v) w = beta j) : False := by
  have hj' : (j : ZMod 9) = 4 := by
    apply (ZMod.val_injective 9)
    rw [ZMod.val_natCast,hj]; rfl
  have hn := castnine v
  rcases hw with rfl|rfl|rfl
  · rw [mul_e] at h
    apply hn.1
    rw [h]; norm_num [beta,hj']; decide
  · have hx : (cube v).z = (j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.x h
    have hy : (cube v).x + (cube v).z = 2*(j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.y h
    have hz : (cube v).y + (cube v).z = 0 := by simpa [mul,t,beta] using congrArg E.z h
    have hd : (cube v).z-(cube v).x = 1 := by omega
    obtain ⟨hx₂,hy₂,hz₂⟩ := casttwo v hd hz
    obtain ⟨h₁,h₂,h₃⟩ := hn.2.2 (by rw [hx]; norm_num [hj'])
      (by rw [←Int.cast_add,hy];norm_num [hj']; decide)
      (by rw [←Int.cast_add,hz,Int.cast_zero])
    have h₁' := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.x-6) 9).mp (by push_cast;rw [h₁,sub_self])
    have h₂' := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.y-3) 9).mp (by push_cast;rw [h₂,sub_self])
    have h₃' := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.z-3) 9).mp (by push_cast;rw [h₃,sub_self])
    apply Sieve229.obstruction v.x (v.y+v.z) v.z
    · rw [cube_coords] at hz
      dsimp [Y3,Z3] at hz
      dsimp [Sieve229.F];linear_combination hz
    · rw [cube_coords] at hd
      simpa [X3,Z3,Sieve229.D] using hd
    all_goals omega
  · have hx : (cube v).y + (cube v).z = (j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.x h
    have hy : (cube v).y + 2*(cube v).z = 2*(j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.y h
    have hz : (cube v).x + (cube v).y + 2*(cube v).z = 0 := by simpa [mul,t,beta] using congrArg E.z h
    apply hn.2.1
    refine ⟨?_,?_,?_⟩
    · rw [←Int.cast_add,hx]; norm_num [hj']
    · have he := congrArg (Int.cast : ℤ → ZMod 9) hy
      norm_num [hj'] at he
      simpa only [show (9:ZMod 9)=0 by decide] using he
    · exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) hz

theorem no_cube (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2=k^3) (hj : j%9=4) : False := by
  have hk : 0 < k := by
    by_contra! hle
    have hk0 : k = 0 := by omega
    rw [hk0] at h
    norm_num at h
  obtain ⟨d,u,hn,hdu⟩ := extract j k (by exact_mod_cast hk) (by exact_mod_cast h)
  obtain ⟨v,w,hw,hvw⟩ := absorb_unit u hn
  apply incompatible hj (mul d v) w hw
  rw [mul_cube,hdu,assoc,assoc,hvw,mul_e]

end Tribonacci229

theorem OMA.solution : OMA.R_oeis_a245621_R1_H2_R1.H2 := by
  intro j k h hj _ _ _
  exact (Tribonacci229.no_cube j k h hj).elim
