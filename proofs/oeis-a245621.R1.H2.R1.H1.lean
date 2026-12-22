import OMAReductions.R_oeis_a245621_R1_H2_R1

-- Credit: @damred
/-!
We rule out the whole class j = 3 (mod 9), without using a height bound.
In the cubic order with t³ = 1 + t + t² the element (j+1) + (2j+1)t
has norm k³.  A norm-Euclidean descent gives it as a cube times a
unit. Reduction of the exponent of the fundamental unit modulo three
then gives incompatible conditions at 7 and 9.
-/

namespace TribonacciDescent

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

/-! ## The two finite obstructions -/

def X3 {R : Type} [CommRing R] (x y z : R) : R :=
  x^3+6*x*y*z+3*x*z^2+y^3+3*y^2*z+6*y*z^2+4*z^3

def Y3 {R : Type} [CommRing R] (x y z : R) : R :=
  3*x^2*y+6*x*y*z+6*x*z^2+y^3+6*y^2*z+9*y*z^2+6*z^3

def Z3 {R : Type} [CommRing R] (x y z : R) : R :=
  3*x^2*z+3*x*y^2+6*x*y*z+6*x*z^2+y^3+6*y^2*z+12*y*z^2+7*z^3

lemma cube_coords (v : E) :
    cube v = ⟨X3 v.x v.y v.z, Y3 v.x v.y v.z, Z3 v.x v.y v.z⟩ := by
  apply ext <;> simp only [cube,mul,X3,Y3,Z3] <;> ring

set_option maxHeartbeats 1500000 in
lemma mod9 : ∀ x y z : ZMod 9,
    ¬ ((X3 x y z = 4 ∧ Y3 x y z = 7 ∧ Z3 x y z = 0) ∨
       (Z3 x y z = 4 ∧ X3 x y z + Z3 x y z = 7 ∧ Y3 x y z + Z3 x y z = 0)) := by
  decide

set_option maxHeartbeats 1500000 in
lemma mod7 : ∀ x y z : ZMod 7,
    ¬ (Y3 x y z = 1 ∧ X3 x y z + Y3 x y z + 2*Z3 x y z = 0) := by
  decide

lemma cast9 (v : E) :
    (((cube v).x : ZMod 9) = 4 ∧ ((cube v).y : ZMod 9) = 7 ∧ ((cube v).z : ZMod 9) = 0) ∨
    (((cube v).z : ZMod 9) = 4 ∧ ((cube v).x : ZMod 9) + (cube v).z = 7 ∧
       ((cube v).y : ZMod 9) + (cube v).z = 0) → False := by
  rw [cube_coords]
  simpa [X3,Y3,Z3] using mod9 v.x v.y v.z

lemma cast7 (v : E) :
    (((cube v).y : ZMod 7) = 1 ∧ ((cube v).x : ZMod 7) + (cube v).y + 2*(cube v).z = 0) →
      False := by
  rw [cube_coords]
  simpa [X3,Y3,Z3] using mod7 v.x v.y v.z

lemma incompatible {j : ℕ} (hj : j%9=3) (v w : E)
    (hw : w = e ∨ w = t ∨ w = mul t t) (h : mul (cube v) w = beta j) : False := by
  have hj' : (j : ZMod 9) = 3 := by
    apply (ZMod.val_injective 9)
    rw [ZMod.val_natCast,hj]; rfl
  rcases hw with rfl|rfl|rfl
  · rw [mul_e] at h
    apply cast9 v
    left
    rw [h]
    norm_num [beta,hj']
  · have hx : (cube v).z = (j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.x h
    have hy : (cube v).x + (cube v).z = 2*(j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.y h
    have hz : (cube v).y + (cube v).z = 0 := by simpa [mul,t,beta] using congrArg E.z h
    apply cast9 v
    right
    rw [← Int.cast_add,← Int.cast_add,hz,hy,hx]
    norm_num [hj']
  have hx : (cube v).y + (cube v).z = (j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.x h
  have hy : (cube v).y + 2*(cube v).z = 2*(j:ℤ)+1 := by simpa [mul,t,beta] using congrArg E.y h
  have hz : (cube v).x + (cube v).y + 2*(cube v).z = 0 := by simpa [mul,t,beta] using congrArg E.z h
  apply cast7 v
  constructor
  · rw [show (cube v).y = 1 by omega,Int.cast_one]
  · exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) hz

theorem no_cube (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2=k^3) (hj : j%9=3) : False := by
  have hk : 0 < k := by
    by_contra! hle
    have hk0 : k = 0 := by omega
    rw [hk0] at h
    norm_num at h
  obtain ⟨d,u,hn,hdu⟩ := extract j k (by exact_mod_cast hk) (by exact_mod_cast h)
  obtain ⟨v,w,hw,hvw⟩ := absorb_unit u hn
  apply incompatible hj (mul d v) w hw
  rw [mul_cube,hdu,assoc,assoc,hvw,mul_e]

end TribonacciDescent

theorem OMA.solution : OMA.R_oeis_a245621_R1_H2_R1.H1 := by
  intro j k h hj _ _ _
  exact (TribonacciDescent.no_cube j k h hj).elim
