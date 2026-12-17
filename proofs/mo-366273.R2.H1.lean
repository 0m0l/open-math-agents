import OMAReductions.R_mo_366273_R2

-- Credit: @damred
/-!
# Integral points of 216.a1 in the class needed for MO 366273

The list is known computationally (LMFDB, curve 216.a1), as noted in
the reduction. Here we give a direct proof without using a table of
integral points or a bound for elliptic logarithms.

We descend through the cubic order with t³ = 2. In the more difficult of
the two square classes we get a quartic Thue equation. We determine its
solutions by a two-unit reduction, a sieve at 13 and lifting at 3.
-/

namespace CubeRootTwo

/-- Coordinates in the basis 1, t, t². -/
structure E where
  x : ℤ
  y : ℤ
  z : ℤ

def mul (u v : E) : E :=
  ⟨u.x*v.x+2*u.z*v.y+2*u.y*v.z,
    u.y*v.x+u.x*v.y+2*u.z*v.z,
    u.z*v.x+u.y*v.y+u.x*v.z⟩

def e : E := ⟨1,0,0⟩
def t : E := ⟨1,1,1⟩
def f : E := ⟨-1,1,0⟩
def sq (u : E) : E := mul u u
def sc (a : ℤ) (u : E) : E := ⟨a*u.x,a*u.y,a*u.z⟩
def sub (u v : E) : E := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def adj (u : E) : E :=
  ⟨u.x^2-2*u.y*u.z, 2*u.z^2-u.x*u.y, u.y^2-u.x*u.z⟩

def N (u : E) : ℤ := u.x^3+2*u.y^3+4*u.z^3-6*u.x*u.y*u.z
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

lemma mul_sq (u v : E) : sq (mul u v) = mul (sq u) (sq v) := by
  simp only [sq]
  grind [assoc,comm]

lemma N_sc (a : ℤ) (u : E) : N (sc a u) = a^3*N u := by
  simp only [N,sc]; ring

set_option maxHeartbeats 1000000 in
lemma N_mul (u v : E) : N (mul u v) = N u * N v := by
  simp only [N,mul]; ring

lemma N_sq (u : E) : N (sq u) = (N u)^2 := by
  rw [sq, N_mul, pow_two]

lemma L_mul {r : ℝ} (hr : r^3=2) (u v : E) :
    L r (mul u v) = L r u * L r v := by
  simp only [L,mul]; push_cast
  linear_combination -(u.z*v.y+u.y*v.z+u.z*v.z*r) * hr

lemma ev_mul (a : ℤ) (u v : E) :
    ev a (mul u v) = ev a u * ev a v -
      (u.z*v.y+u.y*v.z+u.z*v.z*a) * (a^3-2) := by
  simp only [ev,mul]; ring

lemma N_zero (u : E) (h : N u = 0) : u = sc 0 e := by
  have ha : 2 ∣ u.x^3 := ⟨3*u.x*u.y*u.z-u.y^3-2*u.z^3, by unfold N at h; linarith⟩
  obtain ⟨a,ha⟩ := (show Prime (2:ℤ) from Int.prime_two).dvd_of_dvd_pow ha
  have hb : 2 ∣ u.y^3 := ⟨3*a*u.y*u.z-2*a^3-u.z^3, by unfold N at h; rw [ha] at h; linarith⟩
  obtain ⟨b,hb⟩ := (show Prime (2:ℤ) from Int.prime_two).dvd_of_dvd_pow hb
  have hc : 2 ∣ u.z^3 := ⟨3*a*b*u.z-a^3-2*b^3, by unfold N at h; rw [ha,hb] at h; linarith⟩
  obtain ⟨c,hc⟩ := (show Prime (2:ℤ) from Int.prime_two).dvd_of_dvd_pow hc
  by_cases hu : u = sc 0 e
  · exact hu
  let v : E := ⟨a,b,c⟩
  have hsc : u = sc 2 v := ext ha hb hc
  rw [hsc, N_sc] at h
  have hv := N_zero v (by omega)
  rw [hsc,hv]
  rfl
termination_by u.x.natAbs + u.y.natAbs + u.z.natAbs
decreasing_by
  have hne : ¬(u.x=0 ∧ u.y=0 ∧ u.z=0) := fun h => hu (ext h.1 h.2.1 h.2.2)
  omega

def F (x y z : ℝ) : ℝ := x^3+2*y^3+4*z^3-6*x*y*z

private lemma cubeBound {x : ℝ} (h : |x| ≤ 1) : |x^3| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h

private lemma shiftBound {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hf : 8 ≤ F x y z) : |F (x+2) y z| < 8 ∨ |F x (y+2) z| < 8 := by
  obtain ⟨lx,ux⟩ := abs_le.mp hx
  obtain ⟨ly,uy⟩ := abs_le.mp hy
  obtain ⟨lz,uz⟩ := abs_le.mp hz
  obtain ⟨l3,u3⟩ := abs_le.mp (cubeBound hx)
  obtain ⟨m3,v3⟩ := abs_le.mp (cubeBound hy)
  obtain ⟨n3,w3⟩ := abs_le.mp (cubeBound hz)
  unfold F at *
  have hxy : |x*y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
  have hneg : x*y*z < 0 := by linarith
  have zp : 0 < z := by
    by_contra! zn
    have a := mul_le_mul_of_nonpos_right (abs_le.mp hxy).2 zn
    nlinarith [mul_nonneg (sq_nonneg (z+3/4)) (show 0 ≤ 3/2-z by linarith)]
  have xy : x*y < 0 := neg_of_mul_neg_left hneg zp.le
  rcases (mul_neg_iff.mp xy) with ⟨xp,yn⟩ | ⟨xn,yp⟩
  · right
    have xz : x*z ≤ 1 := mul_le_one₀ ux zp.le uz
    have m : 3 ≤ -6*x*y*z := by linarith [mul_nonpos_of_nonpos_of_nonneg yn.le (sq_nonneg y)]
    have h1 : 1/2 ≤ x*z := by nlinarith [mul_le_mul_of_nonneg_right ly (mul_pos xp zp).le]
    have h2 : y ≤ -1/2 := by nlinarith [mul_le_mul_of_nonpos_right xz yn.le]
    have ht : 2*(y+2)^3-3*(y+2) ≤ 9/4 := by
      nlinarith [mul_nonneg (show 0 ≤ -y-1/2 by linarith)
        (show 0 ≤ 2*(y+2)^2+3*(y+2)+3/2 by nlinarith)]
    rw [abs_lt]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right xz (show 0 ≤ y+2 by linarith),
        mul_nonneg (show 0 ≤ y+4 by linarith) (sq_nonneg (y+1)),
        pow_pos xp 3, pow_pos zp 3]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ y+2 by linarith)]
  left
  have yz : y*z ≤ 1 := mul_le_one₀ uy zp.le uz
  have m : 2 ≤ -6*x*y*z := by linarith [mul_nonpos_of_nonpos_of_nonneg xn.le (sq_nonneg x)]
  have h1 : 1/3 ≤ y*z := by nlinarith [mul_le_mul_of_nonneg_right lx (mul_pos yp zp).le]
  have h2 : x ≤ -1/3 := by nlinarith [mul_le_mul_of_nonpos_right yz xn.le]
  have ht : (x+2)^3-2*(x+2) ≤ 35/27 := by
    nlinarith [mul_nonneg (show 0 ≤ -x-1/3 by linarith)
      (show 0 ≤ (x+2)^2+5/3*(x+2)+7/9 by nlinarith)]
  rw [abs_lt]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right yz (show 0 ≤ x+2 by linarith),
      mul_nonneg (show 0 ≤ x+4 by linarith) (sq_nonneg (x+1)),
      pow_pos yp 3, pow_pos zp 3]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x+2 by linarith)]
private lemma box {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ∃ i j : ℤ, |F (x+2*i) (y+2*j) z| < 8 := by
  rcases lt_or_ge (F x y z) 8 with h|h
  · rcases lt_or_ge (- F x y z) 8 with h'|h'
    · exact ⟨0,0,by simpa using (show |F x y z| < 8 by rw [abs_lt];constructor <;> linarith)⟩
    have e (a b c : ℝ) : F (-a) (-b) (-c) = -F a b c := by unfold F; ring
    rw [←e] at h'
    rcases shiftBound (by rwa [abs_neg] : |-x| ≤ 1) (by rwa [abs_neg] : |-y| ≤ 1)
      (by rwa [abs_neg] : |-z| ≤ 1) h' with w|w
    · rw [show -x+2 = -(x-2) by ring,e,abs_neg] at w
      exact ⟨-1,0,by simpa [sub_eq_add_neg] using w⟩
    · rw [show -y+2 = -(y-2) by ring,e,abs_neg] at w
      exact ⟨0,-1,by simpa [sub_eq_add_neg] using w⟩
  rcases shiftBound hx hy hz h with w|w
  · exact ⟨1,0,by simpa using w⟩
  · exact ⟨0,1,by simpa using w⟩

lemma roundInt (a m : ℤ) (hm : 0 < m) : ∃ q : ℤ, |2*(a-m*q)| ≤ m := by
  refine ⟨(a+m/2)/m, ?_⟩
  have h := Int.emod_add_mul_ediv (a+m/2) m
  have h' := Int.emod_lt_of_pos (a+m/2) hm
  have h'' := Int.emod_nonneg (a+m/2) (ne_of_gt hm)
  rw [abs_le]
  omega

lemma roundE (u : E) (m : ℤ) (hm : 0 < m) : ∃ q : E, |N (sub u (sc m q))| < m^3 := by
  obtain ⟨a,ha⟩ := roundInt u.x m hm
  obtain ⟨b,hb⟩ := roundInt u.y m hm
  obtain ⟨c,hc⟩ := roundInt u.z m hm
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have bd (v : ℤ) (hv : |2*v| ≤ m) : |2*(v : ℝ)/m| ≤ 1 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact_mod_cast hv
  obtain ⟨i,j,h⟩ := box (bd _ ha) (bd _ hb) (bd _ hc)
  let q : E := ⟨a-i,b-j,c⟩
  refine ⟨q,?_⟩
  rw [show F (2*((u.x-m*a:ℤ) : ℝ)/m+2*i) (2*((u.y-m*b:ℤ) : ℝ)/m+2*j)
      (2*((u.z-m*c:ℤ) : ℝ)/m) = 8*(N (sub u (sc m q)) : ℝ)/(m : ℝ)^3 by
        dsimp [F,N,sub,sc,q]; push_cast; field_simp; ring,
    abs_div, abs_of_pos (pow_pos hr 3), abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num),
    div_lt_iff₀ (pow_pos hr 3)] at h
  have : |(N (sub u (sc m q)) : ℝ)| < (m : ℝ)^3 := by linarith
  exact_mod_cast this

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

lemma evN {k a : ℤ} (ha : k ∣ a^3-2) (u : E) (hu : k ∣ ev a u) :
    k ∣ N u := by
  have h : k ∣ ev a (mul u (adj u)) := by
    rw [ev_mul]
    exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right ha _)
  rw [mul_adj] at h
  simpa [ev,sc,e] using h

lemma generator {k a : ℤ} (ha : k ∣ a^3-2) (d : E) (hd : 0 < N d)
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
lemma normGenerator {k a : ℤ} (hk : 0 < k) (ha : k ∣ a^3-2) :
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

def beta (j : ℤ) : E := ⟨2*j-1, 1-j, 0⟩

lemma extract (j k : ℤ) (hk : 0 < k) (h : 6*j^3-6*j^2+1=k^2) :
    ∃ d u : E, N u = 1 ∧ sq d = mul (beta j) u := by
  let a := 2-6*j^2
  have ha : k^2 ∣ a^3-2 := by
    refine ⟨-6*(6*j^3+6*j^2-1), ?_⟩
    rw [← h]; dsimp [a]; ring
  have he : k^2 ∣ ev a (beta j) := by
    refine ⟨1, ?_⟩
    rw [← h]; dsimp [a,ev,beta]; ring
  have hn : N (beta j) = k^2 := by rw [← h]; dsimp [N,beta]; ring
  obtain ⟨d,hd,hnd⟩ := normGenerator hk (dvd_trans (dvd_pow_self k (by decide : 2 ≠ 0)) ha)
  have hc : k^2 ∣ ev a (sq d) := by
    rw [sq,ev_mul,←pow_two]
    exact dvd_sub (pow_dvd_pow_of_dvd hd 2) (dvd_mul_of_dvd_right ha _)
  obtain ⟨u,hu⟩ := generator ha (beta j) (by rw [hn]; positivity) he
    (fun r hr hp => hn ▸ Int.le_of_dvd hp (evN ha r hr)) (sq d) hc
  refine ⟨d,u,?_,hu⟩
  have hnu := congrArg N hu
  rw [N_sq, hnd, N_mul, hn] at hnu
  apply mul_left_cancel₀ (show k^2 ≠ 0 by positivity)
  rw [mul_one]
  exact hnu.symm

lemma root : ∃ r : ℝ, 5/4 ≤ r ∧ r ≤ 13/10 ∧ r^3=2 := by
  obtain ⟨r,⟨hl,hu⟩,hr⟩ := intermediate_value_Icc (show (5:ℝ)/4 ≤ 13/10 by norm_num)
    (show ContinuousOn (fun x : ℝ => x^3) _ by fun_prop)
    (show (2:ℝ) ∈ Set.Icc ((5/4)^3) ((13/10)^3) by norm_num [Set.mem_Icc])
  exact ⟨r,hl,hu,hr⟩

lemma tpowers {r : ℝ} (hl : 1 < L r t) (hr : r^3=2) (m : ℤ) :
    ∃ v : E, N v = 1 ∧ L r v = (L r t)^m := by
  have hp : L r t ≠ 0 := by linarith
  induction m using Int.induction_on with
  | zero => exact ⟨e, by rfl, by norm_num [L,e]⟩
  | succ i ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨mul v t, ?_, ?_⟩
    · rw [N_mul,hv,show N t = 1 by rfl,one_mul]
    rw [L_mul hr,he,zpow_add₀ hp,zpow_one]
  | pred i ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨mul v f, ?_, ?_⟩
    · rw [N_mul,hv,show N f = 1 by rfl,one_mul]
    have hi : L r f = (L r t)⁻¹ := by
      apply mul_left_cancel₀ hp
      rw [mul_inv_cancel₀ hp,← L_mul hr,show mul t f = e by rfl]
      norm_num [L,e]
    rw [L_mul hr,he,hi,zpow_sub₀ hp,zpow_one,div_eq_mul_inv]

private lemma finite_units (a b c : ℤ) (h : 3*a^2+4*b^2+7*c^2 < 24)
    (hn : N ⟨a,b,c⟩ = 1) :
    (⟨a,b,c⟩:E) = e ∨ (⟨a,b,c⟩:E) = sq f ∨
    (⟨a,b,c⟩:E) = t ∨ (⟨a,b,c⟩:E) = f := by
  have al : -2 ≤ a := by nlinarith [sq_nonneg b,sq_nonneg c]
  have au : a ≤ 2 := by nlinarith [sq_nonneg b,sq_nonneg c]
  have bl : -2 ≤ b := by nlinarith [sq_nonneg a,sq_nonneg c]
  have bu : b ≤ 2 := by nlinarith [sq_nonneg a,sq_nonneg c]
  have cl : -1 ≤ c := by nlinarith [sq_nonneg a,sq_nonneg b]
  have cu : c ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg b]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at h <;> norm_num [N] at hn <;> norm_num [e,sq,mul,f,t]

private lemma energy {r : ℝ} (hl : 5/4 ≤ r) (hr : r^3=2) (u : E)
    (hn : N u = 1) (hu : |L r u| < 4) (hv : 1 ≤ |L r u| *4) :
    u = e ∨ u = sq f ∨ u = t ∨ u = f := by
  have hp : |L r u| * |L r (adj u)| = 1 := by
    rw [← abs_mul, ← L_mul hr, mul_adj, hn]; norm_num [L,sc,e]
  have hh : L r (adj u) ≤ 4 := by
    have := mul_le_mul_of_nonneg_right hv (abs_nonneg (L r (adj u)))
    nlinarith [le_abs_self (L r (adj u))]
  have he : L r u ^ 2 + 2*L r (adj u) =
      3*(u.x:ℝ)^2+3*r^2*(u.y:ℝ)^2+6*r*(u.z:ℝ)^2 := by
    dsimp [L,adj]; push_cast
    linear_combination (2*u.y*u.z+r*u.z^2) * hr
  have h1 : 4 ≤ 3*r^2 := by nlinarith
  have h2 : 7 ≤ 6*r := by linarith
  have hs : 3*(u.x:ℝ)^2+4*(u.y:ℝ)^2+7*(u.z:ℝ)^2 < 24 := by
    obtain ⟨lo,up⟩ := abs_lt.mp hu
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (u.y:ℝ)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (u.z:ℝ))]
  exact finite_units u.x u.y u.z (by exact_mod_cast hs) hn

lemma units (u : E) (hn : N u = 1) :
    ∃ v : E, mul u (sq v) = e ∨ mul u (sq v) = f := by
  obtain ⟨r,hl,hu,hr⟩ := root
  let h := L r t
  have hlo : 1 < L r t := by norm_num [L,t]; nlinarith
  have hhi : h < 4 := by norm_num [h,L,t]; nlinarith
  have hp : 0 < h := by exact zero_lt_one.trans hlo
  have hx : L r u * L r (adj u) = 1 := by
    rw [← L_mul hr,mul_adj,hn]; norm_num [L,sc,e]
  have hpos : 0 < |L r u| := abs_pos.mpr (left_ne_zero_of_mul_eq_one hx)
  obtain ⟨n,ha,hb⟩ := exists_mem_Ico_zpow (mul_pos hpos hp)
    (show 1 < h^2 by change 1 < h at hlo; nlinarith)
  obtain ⟨v,hv1,hv⟩ := tpowers hlo hr (-n)
  have hsz : |L r (mul u (sq v))| = |L r u| / (h^2)^n := by
    rw [L_mul hr, abs_mul, sq, L_mul hr, hv, ←pow_two,
      abs_of_nonneg (sq_nonneg ((L r t)^(-n))), zpow_neg, inv_pow, div_eq_mul_inv]
    have hz : (h^n)^2 = (h^2)^n := by
      rw [pow_two, ←zpow_add₀ hp.ne', show n+n=2*n by ring, zpow_mul]
      norm_num
    rw [←hz]
  have hup : |L r (mul u (sq v))| < 4 := by
    rw [hsz, div_lt_iff₀ (by positivity)]
    rw [zpow_add₀ (by positivity : h^2 ≠ 0), zpow_one] at hb
    have : |L r u| < (h^2)^n*h := by apply lt_of_mul_lt_mul_right _ hp.le; linarith
    rw [mul_comm (4:ℝ)]
    exact this.trans (mul_lt_mul_of_pos_left hhi (by positivity : 0 < (h^2)^n))
  have hlow : 1 ≤ |L r (mul u (sq v))| *4 := by
    rw [hsz,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    nlinarith
  rcases energy hl hr (mul u (sq v)) (by rw [N_mul,N_sq,hn,hv1];norm_num) hup hlow with h|h|h|h
  · exact ⟨v,.inl h⟩
  · exact ⟨mul v t,.inl (by rw [mul_sq, ←assoc, h, ←mul_sq];rfl)⟩
  · exact ⟨mul v f,.inr (by rw [mul_sq, ←assoc, h];rfl)⟩
  · exact ⟨v,.inr h⟩

def alpha (x : ℤ) : E := ⟨x,2,1⟩

lemma descend (j k : ℤ) (hk : 0 < k) (h : 6*j^3-6*j^2+1=k^2) :
    ∃ d : E, sq d = alpha (6*j-2) ∨ sq d = mul (alpha (6*j-2)) f := by
  obtain ⟨d,u,hu,hd⟩ := extract j k hk h
  obtain ⟨v,hv⟩ := units u hu
  let z : E := ⟨0,1,1⟩
  have hz : mul (sq z) (beta j) = alpha (6*j-2) := by
    apply ext <;> simp only [mul,sq,z,beta,alpha] <;> ring
  refine ⟨mul z (mul d v),?_⟩
  rw [mul_sq,mul_sq,hd,assoc (beta j)]
  rcases hv with hv|hv
  · left; rw [hv,mul_e,hz]
  right; rw [hv,←assoc,hz]

end CubeRootTwo



namespace Quartic

/-! ## A quartic order
For a root X of P(X,1), use the basis 1, B(X), C(X), D(X) below.
These coordinates give integral matrices for the units used later.
-/

def P (a b : ℤ) : ℤ := (a^2+2*b^2)^2+8*a*b*(a+2*b)^2
def poly (x : ℝ) : ℝ := x^4+8*x^3+36*x^2+32*x+4

noncomputable def B (x : ℝ) : ℝ := (x^3+6*x^2+30*x+8)/12
noncomputable def C (x : ℝ) : ℝ := (2*x^3+15*x^2+60*x+22)/12
noncomputable def D (x : ℝ) : ℝ := (x^3+9*x^2+42*x+26)/12
noncomputable def lin (x b c d : ℝ) : ℝ := B x*b+C x*c+D x*d

def normF {R : Type} [CommRing R] (a b c d : R) : R :=
  a^4-4*a^3*d+6*a^2*b^2-12*a^2*b*c-8*a*b^3+12*a*b^2*d-4*a*c^3+
  12*a*c^2*d+12*a*c*d^2+12*a*d^3-3*b^4-12*b^3*c-16*b^3*d+
  12*b*c^3+36*b*c^2*d+12*b*c*d^2-12*b*d^3-6*c^4-8*c^3*d-12*c^2*d^2-24*c*d^3-6*d^4

abbrev Z := ℤ × ℤ × ℤ × ℤ
def N (q : Z) : ℤ := normF q.1 q.2.1 q.2.2.1 q.2.2.2
noncomputable def L (r : ℝ) (q : Z) : ℝ := q.1+lin r q.2.1 q.2.2.1 q.2.2.2
def e : Z := (1,0,0,0)

private lemma table {r : ℝ} (h : poly r = 0) :
    B r * B r = -1 - 2*C r + 2*D r ∧ B r * C r = 2 - D r ∧
    B r * D r = -2*B r + C r ∧ C r * C r = 1-B r-C r+D r ∧
    C r * D r = 1+B r-C r+D r ∧ D r * D r = 3+B r+C r-D r := by
  unfold poly at h
  unfold B C D
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination (r^2+4*r+28)/144 * h
  · linear_combination (2*r^2+11*r+50)/144 * h
  · linear_combination (r^2+7*r+34)/144 * h
  · linear_combination (4*r^2+28*r+97)/144 * h
  · linear_combination (2*r^2+17*r+71)/144 * h
  · linear_combination (r^2+10*r+49)/144 * h

lemma prodEval {r : ℝ} (hr : poly r = 0) (a b c d i j k l : ℝ) :
    (a+lin r b c d)*(i+lin r j k l) =
    a*i+(-b+2*c)*j+(2*b+c+d)*k+(c+3*d)*l+
    lin r (b*i+(a-2*d)*j+(-c+d)*k+(-2*b+c+d)*l)
      (c*i+(-2*b+d)*j+(a-c-d)*k+(b-c+d)*l)
      (d*i+(2*b-c)*j+(-b+c+d)*k+(a+c-d)*l) := by
  obtain ⟨bb,bc,bd,cc,cd,dd⟩ := table hr
  unfold lin
  linear_combination b*j*bb + (b*k+c*j)*bc + (b*l+d*j)*bd + c*k*cc + (c*l+d*k)*cd + d*l*dd

set_option maxHeartbeats 3000000 in
private lemma van {r : ℝ} (hr : poly r = 0) (a b c d : ℝ)
    (h : a+lin r b c d = 0) : normF a b c d = 0 := by
  have he := prodEval hr a b c d
    (a^3-4*a^2*d+5*a*b^2-8*a*b*c+a*c^2+2*a*c*d+3*a*d^2-4*b^3+4*b^2*d+3*b*c^2+
      2*b*c*d-3*b*d^2-2*c^3+2*c^2*d-2*c*d^2+2*d^3)
    (-a^2*b-a*c^2+2*a*c*d+a*d^2-b^3+3*b*c^2+6*b*c*d+b*d^2-2*c^3-2*c^2*d-2*c*d^2-2*d^3)
    (-a^2*c-2*a*b^2+2*a*b*d-a*c^2+2*a*c*d+a*d^2-2*b^3-3*b^2*c-4*b^2*d+
      3*b*c^2+6*b*c*d+b*d^2-c^3+c^2*d-c*d^2-3*d^3)
    (-a^2*d+2*a*b^2-2*a*b*c+a*c^2+2*a*c*d+3*a*d^2-2*b^3+b^2*d+3*b*c^2+
      2*b*c*d-3*b*d^2-c^3-c^2*d-5*c*d^2-d^3)
  rw [h,zero_mul] at he
  unfold normF
  unfold lin at he
  linear_combination -he

def Q (a b c d t u : ℝ) : ℝ :=
  a^2-(4*d+t+u)*a+6*b^2-12*b*c+4*d*(t+u)+t^2+t*u+u^2

private lemma splitAux (a b c d t u : ℝ)
    (ht : normF (-t) b c d = 0) (hu : normF (-u) b c d = 0) (hne : t ≠ u) :
    normF a b c d = (a+t)*(a+u)*Q a b c d t u := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold Q
  unfold normF at *
  linear_combination -(a+u)*ht + (a+t)*hu

lemma split {r s : ℝ} (hr : poly r = 0) (hs : poly s = 0) (hne : B r ≠ B s)
    (a b c d : ℝ) :
    normF a b c d = (a+lin r b c d)*(a+lin s b c d)*Q a b c d (lin r b c d) (lin s b c d) := by
  have hx (b' : ℝ) (h' : lin r b' c d ≠ lin s b' c d) :
      normF a b' c d = (a+lin r b' c d)*(a+lin s b' c d)*
        Q a b' c d (lin r b' c d) (lin s b' c d) :=
    splitAux _ _ _ _ _ _ (van hr _ _ _ _ (neg_add_cancel _))
      (van hs _ _ _ _ (neg_add_cancel _)) h'
  by_cases hb : lin r b c d = lin s b c d
  · have hShift (i : ℝ) (hi : i ≠ 0) : lin r (b+i) c d ≠ lin s (b+i) c d := by
      intro h
      apply mul_ne_zero (sub_ne_zero.mpr hne) hi
      unfold lin at h hb
      linear_combination h-hb
    let m : ℝ → ℝ := fun v => normF a v c d
    let n : ℝ → ℝ := fun v => (a+lin r v c d)*(a+lin s v c d)*
      Q a v c d (lin r v c d) (lin s v c d)
    have hm : ContinuousWithinAt m (Set.Ioi b) b := by unfold m normF; fun_prop
    have hn : ContinuousWithinAt n (Set.Ioi b) b := by unfold n Q lin; fun_prop
    have he : Filter.EventuallyEq (nhdsWithin b (Set.Ioi b)) m n := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hx v (by simpa using hShift (v-b) (sub_pos.mpr (show b < v from hv)).ne')
    exact tendsto_nhds_unique (hm.tendsto.congr' he) hn.tendsto
  exact hx b hb
abbrev EndZ := Module.End ℤ Z
abbrev AutZ := EndZˣ
def dot (a x : Z) : ℤ := a.1*x.1 + a.2.1*x.2.1 + a.2.2.1*x.2.2.1 + a.2.2.2*x.2.2.2
def m4 (a b c d : Z) : EndZ where
  toFun x := (dot a x, dot b x, dot c x, dot d x)
  map_add' := by
    intro x y
    ext <;> simp [dot] <;> ring
  map_smul' := by
    intro i x
    ext <;> simp [dot] <;> ring

lemma m4_apply (a b c d x : Z) : m4 a b c d x = (dot a x,dot b x,dot c x,dot d x) := rfl

def U : AutZ where
  val := m4 (1,-2,-1,-1) (0,1,1,-1) (-1,0,2,1) (0,1,-1,0)
  inv := m4 (-4,-1,-5,-7) (-1,0,-1,-1) (-1,0,-1,-2) (-2,-1,-2,-3)
  val_inv := by ext <;> simp [m4_apply,dot]
  inv_val := by ext <;> simp [m4_apply,dot]

def W : AutZ where
  val := m4 (6,-7,-10,-2) (-3,4,6,2) (-5,7,10,3) (1,-1,-1,0)
  inv := m4 (0,-3,2,2) (1,-2,2,-2) (-1,-1,0,3) (1,3,-1,-2)
  val_inv := by ext <;> simp [m4_apply,dot]
  inv_val := by ext <;> simp [m4_apply,dot]

def T : AutZ where
  val := m4 (-1,8,-6,2) (-4,-1,-2,10) (2,8,-3,-6) (0,-10,6,1)
  inv := m4 (43,12,46,70) (8,3,10,14) (10,4,13,18) (20,6,22,33)
  val_inv := by ext <;> simp [m4_apply,dot]
  inv_val := by ext <;> simp [m4_apply,dot]

def act (M : AutZ) (x : Z) : Z := (M : EndZ) x

lemma act_mul (M H : AutZ) (x : Z) : act (M*H) x = act M (act H x) := rfl
lemma act_one (x : Z) : act 1 x = x := rfl

lemma commuteUW : Commute U W := by
  change U*W = W*U
  apply Units.ext
  ext <;> simp [U,W,m4_apply,dot]

lemma commuteWT : Commute W T := by
  change W*T = T*W
  apply Units.ext
  ext <;> simp [T,W,m4_apply,dot]

lemma U_sq : U^2 = W*T := by
  rw [pow_two]
  apply Units.ext
  ext <;> simp [U,T,W,m4_apply,dot]

set_option maxHeartbeats 1200000 in
lemma N_U (x : Z) : N (act U x) = -N x := by
  simp only [act,U,m4_apply,N,normF,dot,Units.val_mk]
  ring

set_option maxHeartbeats 1200000 in
lemma N_W (x : Z) : N (act W x) = N x := by
  simp only [act,W,m4_apply,N,normF,dot,Units.val_mk]
  ring

lemma L_U {r : ℝ} (hr : poly r = 0) (x : Z) :
    L r (act U x) = (1-C r)*L r x := by
  obtain ⟨a,b,c,d⟩ := x
  have h := prodEval hr 1 0 (-1) 0 a b c d
  simp only [act,U,m4_apply,L,dot,Units.val_mk]
  push_cast
  unfold lin at h ⊢
  linear_combination -h

lemma L_W {r : ℝ} (hr : poly r = 0) (x : Z) :
    L r (act W x) = (6-3*B r-5*C r+D r)*L r x := by
  obtain ⟨a,b,c,d⟩ := x
  have h := prodEval hr 6 (-3) (-5) 1 a b c d
  simp only [act,W,m4_apply,L,dot,Units.val_mk]
  push_cast
  unfold lin at h ⊢
  linear_combination -h

lemma charPow (g : Z → ℝ) (M : AutZ) (h : ℝ) (hp : h ≠ 0)
    (hf : ∀ x, g (act M x) = h*g x) (i : ℤ) (x : Z) :
    g (act (M^i) x) = h^i*g x := by
  induction i using Int.induction_on with
  | zero => simp [act_one]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, act_mul,hf,ih,zpow_add₀ hp,zpow_one,mul_assoc]
  | pred i ih =>
    apply mul_left_cancel₀ hp
    have h1 : M*M^(-(i:ℤ)-1) = M^(-(i:ℤ)) := by
      simpa using (zpow_add M 1 (-(i:ℤ)-1)).symm
    have h2 : h*h^(-(i:ℤ)-1) = h^(-(i:ℤ)) := by
      simpa using (zpow_add₀ hp 1 (-(i:ℤ)-1)).symm
    rw [←hf, ←act_mul,h1,←mul_assoc,h2,ih]
/-! ## A small region for the unit action -/

def near (r s : ℝ) : Prop :=
  |B r+1.324| ≤ 0.001 ∧ |C r+1.924| ≤ 0.001 ∧ |D r+0.547| ≤ 0.001 ∧
  |B s-0.304| ≤ 0.001 ∧ |C s-1.114| ≤ 0.001 ∧ |D s-1.661| ≤ 0.001

lemma roots : ∃ r s : ℝ, poly r = 0 ∧ poly s = 0 ∧ near r s := by
  have pc : Continuous poly := by unfold poly; fun_prop
  obtain ⟨r,⟨rl,ru⟩,hr⟩ := intermediate_value_Icc' (show (-0.947490:ℝ) ≤ -0.947488 by norm_num)
    pc.continuousOn (show 0 ∈ Set.Icc (poly (-0.947488)) (poly (-0.947490)) by
      norm_num [Set.mem_Icc,poly])
  obtain ⟨s,⟨sl,su⟩,hs⟩ := intermediate_value_Icc (show (-0.149243:ℝ) ≤ -0.149241 by norm_num)
    pc.continuousOn (show 0 ∈ Set.Icc (poly (-0.149243)) (poly (-0.149241)) by
      norm_num [Set.mem_Icc,poly])
  have rr : (-0.947488:ℝ)^2 ≤ r^2 ∧ r^2 ≤ (-0.947490:ℝ)^2 := by constructor <;> nlinarith
  have ss : (-0.149241:ℝ)^2 ≤ s^2 ∧ s^2 ≤ (-0.149243:ℝ)^2 := by constructor <;> nlinarith
  have r3 : (-0.947490:ℝ)^3 ≤ r^3 ∧ r^3 ≤ (-0.947488:ℝ)^3 :=
    ⟨Odd.strictMono_pow (by decide : Odd 3) |>.monotone rl,
      Odd.strictMono_pow (by decide : Odd 3) |>.monotone ru⟩
  have s3 : (-0.149243:ℝ)^3 ≤ s^3 ∧ s^3 ≤ (-0.149241:ℝ)^3 :=
    ⟨Odd.strictMono_pow (by decide : Odd 3) |>.monotone sl,
      Odd.strictMono_pow (by decide : Odd 3) |>.monotone su⟩
  refine ⟨r,s,hr,hs,?_⟩
  simp only [near,B,C,D,abs_le]
  rcases rr with ⟨rr,rr'⟩; rcases ss with ⟨ss,ss'⟩
  rcases r3 with ⟨r3,r3'⟩; rcases s3 with ⟨s3,s3'⟩
  repeat' constructor
  all_goals linarith

private lemma tol {x y z : ℝ} (hx : |x| ≤ 0.001) (hy : |y| ≤ 0.001) (hz : |z| ≤ 0.001)
    (b c d : ℝ) : 1000000*(x*b+y*c+z*d)^2 ≤ 3*(b^2+c^2+d^2) := by
  have small (u : ℝ) (hu : |u| ≤ 0.001) (t : ℝ) : 1000000*(u*t)^2 ≤ t^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    nlinarith [mul_le_mul_of_nonneg_right (show 1000000*u^2 ≤ 1 by nlinarith) (sq_nonneg t)]
  nlinarith only [small x hx b,small y hy c,small z hz d,
    sq_nonneg (x*b-y*c),sq_nonneg (y*c-z*d),sq_nonneg (z*d-x*b)]

set_option maxHeartbeats 1100000 in
private lemma energy (a b c d t u : ℝ)
    (ht : 1000000*(t+1.324*b+1.924*c+0.547*d)^2 ≤ 3*(b^2+c^2+d^2))
    (hu : 1000000*(u-0.304*b-1.114*c-1.661*d)^2 ≤ 3*(b^2+c^2+d^2)) :
    5*a^2+14*b^2+8*c^2+14*d^2 ≤ 2*(Q a b c d t u+1.2*(a+t)^2+2*(a+u)^2) := by
  generalize he : t+1.324*b+1.924*c+0.547*d = i at ht
  generalize hf : u-0.304*b-1.114*c-1.661*d = j at hu
  rw [show t = i-1.324*b-1.924*c-0.547*d by linarith,
    show u = j+0.304*b+1.114*c+1.661*d by linarith]
  unfold Q
  linarith only [ht,hu,sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d,
    sq_nonneg i,sq_nonneg j,sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c+d),sq_nonneg (i+j),
    sq_nonneg (a+100*i),sq_nonneg (b-100*i),sq_nonneg (c-100*i),sq_nonneg (d+100*i),
    sq_nonneg (a+100*j),sq_nonneg (b+100*j),sq_nonneg (c+100*j),sq_nonneg (d+100*j)]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
private lemma tiny : ∀ i : Fin 9, ∀ j : Fin 5, ∀ k : Fin 7, ∀ l : Fin 5,
    let a : ℤ := (i.val:ℤ)-4
    let b : ℤ := (j.val:ℤ)-2
    let c : ℤ := (k.val:ℤ)-3
    let d : ℤ := (l.val:ℤ)-2
    |normF a b c d| = 1 →
    56 ≤ |1000*a - 1324*b - 1924*c - 547*d| →
    280 ≤ |1000*a + 304*b + 1114*c + 1661*d| →
    |1000*a + 304*b + 1114*c + 1661*d| ≤ 3600 →
    (a,b,c,d) = e ∨ (a,b,c,d) = -e := by decide +kernel

private lemma smallZ (a b c d : ℤ)
    (h : 5*a^2+14*b^2+8*c^2+14*d^2 ≤ 120)
    (hn : |normF a b c d| = 1)
    (ht : 56 ≤ |1000*a - 1324*b - 1924*c - 547*d|)
    (hu : 280 ≤ |1000*a + 304*b + 1114*c + 1661*d|)
    (hv : |1000*a + 304*b + 1114*c + 1661*d| ≤ 3600) :
    (a,b,c,d) = e ∨ (a,b,c,d) = -e := by
  have al : -4 ≤ a := by nlinarith only [h,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have ar : a ≤ 4 := by nlinarith only [h,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have bl : -2 ≤ b := by nlinarith only [h,sq_nonneg a,sq_nonneg c,sq_nonneg d]
  have br : b ≤ 2 := by nlinarith only [h,sq_nonneg a,sq_nonneg c,sq_nonneg d]
  have cl : -3 ≤ c := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg d]
  have cr : c ≤ 3 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg d]
  have dl : -2 ≤ d := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have dr : d ≤ 2 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have k := tiny ⟨(a+4).toNat,by omega⟩ ⟨(b+2).toNat,by omega⟩
    ⟨(c+3).toNat,by omega⟩ ⟨(d+2).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ a+4),Int.toNat_of_nonneg (by omega : 0 ≤ b+2),
    Int.toNat_of_nonneg (by omega : 0 ≤ c+3),Int.toNat_of_nonneg (by omega : 0 ≤ d+2),
    add_sub_cancel_right] at k
  exact k hn ht hu hv

lemma small {r s : ℝ} (hr : poly r = 0) (hs : poly s = 0) (h : near r s)
    (q : Z) (hn : |N q| = 1)
    (hrl : 0.064 ≤ |L r q|) (hru : (L r q)^2 ≤ 15)
    (hsl : 0.29 ≤ |L s q|) (hsu : (L s q)^2 ≤ 12)
    (hp : 1 ≤ 18 * |L r q * L s q|) : q = e ∨ q = -e := by
  obtain ⟨r1,r2,r3,s1,s2,s3⟩ := h
  have hne : B r ≠ B s := by
    have := (abs_le.mp r1).2
    have := (abs_le.mp s1).1
    linarith
  obtain ⟨a,b,c,d⟩ := q
  let t := lin r b c d
  let u := lin s b c d
  have ht : 1000000*(t+1.324*b+1.924*c+0.547*d)^2 ≤
      3*((b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2) := by
    convert tol r1 r2 r3 b c d using 2
    dsimp [t,lin]; ring
  have hu : 1000000*(u-0.304*b-1.114*c-1.661*d)^2 ≤
      3*((b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2) := by
    convert tol s1 s2 s3 b c d using 2
    dsimp [u,lin]; ring
  have hn' : |normF (a:ℝ) b c d| = 1 := by
    have hn'' : |normF a b c d| = 1 := hn
    unfold normF at *
    exact_mod_cast hn''
  rw [split hr hs hne, abs_mul] at hn'
  change 1 ≤ 18*|((a:ℝ)+t)*(a+u)| at hp
  have hq : Q a b c d t u ≤ 18 := by
    change |((a:ℝ)+t)*(a+u)| * |Q a b c d t u| = 1 at hn'
    linarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (Q a b c d t u)),
      le_abs_self (Q a b c d t u)]
  change ((a:ℝ)+t)^2 ≤ 15 at hru
  change ((a:ℝ)+u)^2 ≤ 12 at hsu
  have he : 5*(a:ℝ)^2+14*(b:ℝ)^2+8*(c:ℝ)^2+14*(d:ℝ)^2 ≤ 120 := by
    linarith only [energy a b c d t u ht hu,hru,hsu,hq]
  have hh : (b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2 ≤ 15 := by
    linarith only [he,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (d:ℝ)]
  have small1 : |1000*(t+1.324*b+1.924*c+0.547*d)| ≤ 8 := by
    rw [abs_le]; constructor <;> nlinarith only [ht,hh]
  have small2 : |1000*(u-0.304*b-1.114*c-1.661*d)| ≤ 8 := by
    rw [abs_le]; constructor <;> nlinarith only [hu,hh]
  change 0.064 ≤ |(a:ℝ)+t| at hrl
  change 0.29 ≤ |(a:ℝ)+u| at hsl
  obtain ⟨l1,r1⟩ := abs_le.mp small1
  obtain ⟨l2,r2⟩ := abs_le.mp small2
  have k1 : 56 ≤ |1000*(a:ℝ)-1324*b-1924*c-547*d| := by
    rw [le_abs] at hrl ⊢
    rcases hrl with h|h
    · left;linarith
    right;linarith
  have k2 : 280 ≤ |1000*(a:ℝ)+304*b+1114*c+1661*d| := by
    rw [le_abs] at hsl ⊢
    rcases hsl with h|h
    · left;linarith
    right;linarith
  have k3 : |1000*(a:ℝ)+304*b+1114*c+1661*d| ≤ 3600 := by
    rw [abs_le]
    have hsu' : ((a:ℝ)+u)^2 ≤ 12 := hsu
    constructor <;> nlinarith only [hsu',l2,r2]
  exact smallZ a b c d (by exact_mod_cast he) hn (by exact_mod_cast k1)
    (by exact_mod_cast k2) (by exact_mod_cast k3)

private lemma round (x : ℝ) : ∃ i : ℤ, |(2:ℝ)*(i-x)| ≤ 1 := by
  refine ⟨⌊x+1/2⌋,?_⟩
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

private lemma lattice {a b c d : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : 0 < d)
    (h : a+b < 0) (g t : ℝ) :
    ∃ i j : ℤ,
      let x := (2:ℝ)*(g+i*a+j*c);
      let y := (2:ℝ)*(t+i*b+j*d);
      -(a+c) ≤ x ∧ x ≤ a+c ∧ b-d ≤ y ∧ y ≤ d-b ∧ a+b-(c+d) ≤ x+y := by
  have hdet : 0 < a*d-b*c := by nlinarith
  let r := (t*c-g*d)/(a*d-b*c)
  let s := (g*b-t*a)/(a*d-b*c)
  have hr : r*(a*d-b*c)=t*c-g*d := div_mul_cancel₀ _ hdet.ne'
  have hs : s*(a*d-b*c)=g*b-t*a := div_mul_cancel₀ _ hdet.ne'
  have he : g + r*a+s*c = 0 := by
    apply mul_right_cancel₀ hdet.ne'
    linear_combination a*hr+c*hs
  have hf : t + r*b+s*d = 0 := by
    apply mul_right_cancel₀ hdet.ne'
    linear_combination b*hr+d*hs
  obtain ⟨i,hi⟩ := round r
  obtain ⟨j,hj⟩ := round s
  obtain ⟨il,iu⟩ := abs_le.mp hi
  obtain ⟨jl,ju⟩ := abs_le.mp hj
  refine ⟨i,j,?_⟩
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right il ha.le,mul_le_mul_of_nonneg_right jl hc.le]
  · nlinarith [mul_le_mul_of_nonneg_right iu ha.le,mul_le_mul_of_nonneg_right ju hc.le]
  · nlinarith [mul_le_mul_of_nonpos_right iu hb.le,mul_le_mul_of_nonneg_right jl hd.le]
  · nlinarith [mul_le_mul_of_nonpos_right il hb.le,mul_le_mul_of_nonneg_right ju hd.le]
  · nlinarith [mul_le_mul_of_nonpos_right iu h.le,
      mul_le_mul_of_nonneg_right jl (add_pos hc hd).le]

open Real in
private lemma expBounds (x y a b c d : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 2.9 < a) (ha' : a < 3) (hb : 0.11 < b) (_hb' : b < 0.12)
    (hc : 19 < c) (hc' : c < 19.1) (hd : 1.16 < d) (hd' : d < 1.19)
    (h1 : -(log a+log c) ≤ 2*(log 2+log x))
    (h2 : 2*(log 2+log x) ≤ log a+log c)
    (h3 : log b-log d ≤ 2*log y) (h4 : 2*log y ≤ log d-log b)
    (h5 : log a+log b-(log c+log d) ≤ 2*(log 2+log x)+2*log y) :
    0.064 ≤ x ∧ x^2 ≤ 15 ∧ 0.29 ≤ y ∧ y^2 ≤ 12 ∧ 1 ≤ 18*(x*y) := by
  have ax : 0 < a := by linarith
  have bx : 0 < b := by linarith
  have cx : 0 < c := by linarith
  have dx : 0 < d := by linarith
  have ac : a*c ≤ 57.3 := by nlinarith
  have ab : 0.319 ≤ a*b := by nlinarith
  have cd : c*d ≤ 22.729 := by nlinarith
  have u1 : 1 ≤ (a*c)*(2*x)^2 := by
    by_contra! he
    have hl := Real.log_lt_log (by positivity) he
    rw [Real.log_one,Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul ax.ne' cx.ne', Real.log_mul (by norm_num) hx.ne'] at hl
    norm_num at hl;linarith
  have u2 : (2*x)^2 ≤ a*c := by
    by_contra! he
    have hl := Real.log_lt_log (by positivity) he
    rw [Real.log_mul ax.ne' cx.ne',Real.log_pow, Real.log_mul (by norm_num) hx.ne'] at hl
    norm_num at hl;linarith
  have u3 : b ≤ d*y^2 := by
    by_contra! he
    have hl := Real.log_lt_log (by positivity) he
    rw [Real.log_mul dx.ne' (by positivity),Real.log_pow] at hl
    norm_num at hl;linarith
  have u4 : b*y^2 ≤ d := by
    by_contra! he
    have hl := Real.log_lt_log dx he
    rw [Real.log_mul bx.ne' (by positivity),Real.log_pow] at hl
    norm_num at hl;linarith
  have u5 : a*b ≤ (c*d)*(2*(x*y))^2 := by
    by_contra! he
    have hl := Real.log_lt_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul cx.ne' dx.ne',
      Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_mul hx.ne' hy.ne',
      Real.log_mul ax.ne' bx.ne'] at hl
    norm_num at hl;linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [u1,hx,mul_le_mul_of_nonneg_right ac (sq_nonneg (2*x))]
  · nlinarith only [u2,ac]
  · nlinarith only [u3,hy,hb,mul_le_mul_of_nonneg_right hd'.le (sq_nonneg y)]
  · nlinarith only [u4,hd',mul_le_mul_of_nonneg_right hb.le (sq_nonneg y)]
  · have p := mul_pos hx hy
    have hz := ab.trans (u5.trans (mul_le_mul_of_nonneg_right cd (sq_nonneg _)))
    generalize x*y = z at p hz ⊢
    nlinarith only [p,hz]

open Real in
lemma balance (g t a b c d : ℝ) (hg : 0 < g) (ht : 0 < t)
    (ha : 2.9 < a) (ha' : a < 3) (hb : 0.11 < b) (hb' : b < 0.12)
    (hc : 19 < c) (hc' : c < 19.1) (hd : 1.16 < d) (hd' : d < 1.19) :
    ∃ i j : ℤ, let x := a^i*(c^j*g);
               let y := b^i*(d^j*t);
               0.064 ≤ x ∧ x^2 ≤ 15 ∧ 0.29 ≤ y ∧ y^2 ≤ 12 ∧ 1 ≤ 18*(x*y) := by
  have ax : 0 < a := by linarith
  have bx : 0 < b := by linarith
  have cx : 0 < c := by linarith
  have dx : 0 < d := by linarith
  have ht' : log a+log b < 0 := by
    rw [← Real.log_mul ax.ne' bx.ne']
    exact Real.log_neg (by positivity) (by nlinarith)
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := lattice (log_pos (by linarith : 1 < a))
    (log_neg bx (by linarith)) (log_pos (by linarith : 1 < c))
    (log_pos (by linarith : 1 < d)) ht' (log 2+log g) (log t)
  refine ⟨i,j,?_⟩
  dsimp
  apply expBounds _ _ a b c d (by positivity) (by positivity) ha ha' hb hb' hc hc' hd hd'
  all_goals
    simp only [Real.log_mul (by positivity : a^i ≠ 0) (by positivity : c^j*g ≠ 0),
      Real.log_mul (by positivity : c^j ≠ 0) hg.ne',
      Real.log_mul (by positivity : b^i ≠ 0) (by positivity : d^j*t ≠ 0),
      Real.log_mul (by positivity : d^j ≠ 0) ht.ne',Real.log_zpow]
    linarith
end Quartic


namespace Quartic

private lemma normalized (q : Z) (hn : N q = 1) :
    ∃ i j : ℤ, let y := act (U^i*W^j) q; y=e ∨ y=-e := by
  obtain ⟨r,s,hr,hs,h⟩ := roots
  have h0 := h
  unfold near at h0
  simp only [abs_le] at h0
  obtain ⟨⟨u1,u2⟩,⟨v1,v2⟩,⟨w1,w2⟩,⟨u3,u4⟩,⟨v3,v4⟩,⟨w3,w4⟩⟩ := h0
  have hz : L r q * L s q ≠ 0 := by
    have he : (N q : ℝ) = normF (q.1:ℝ) q.2.1 q.2.2.1 q.2.2.2 := by
      unfold N normF;push_cast;rfl
    rw [hn,split hr hs (by linarith : B r ≠ B s)] at he
    exact left_ne_zero_of_mul_eq_one (by simpa [L] using he.symm)
  obtain ⟨gr,gs⟩ := mul_ne_zero_iff.mp hz
  let a := 1-C r
  let b := 1-C s
  let c := 6-3*B r-5*C r+D r
  let d := 6-3*B s-5*C s+D s
  have ha : 2.9 < a ∧ a < 3 := by unfold a;constructor <;> linarith
  have hb : 0.11 < -b ∧ -b < 0.12 := by unfold b;constructor <;> linarith
  have hc : 19 < c ∧ c < 19.1 := by unfold c;constructor <;> linarith
  have hd : 1.16 < d ∧ d < 1.19 := by unfold d;constructor <;> linarith
  obtain ⟨i,j,hl,hu,hsl,hsu,hp⟩ := balance |L r q| |L s q| a (-b) c d
    (abs_pos.mpr gr) (abs_pos.mpr gs) ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd.1 hd.2
  let y := act (U^i*W^j) q
  have hh : |N y| = 1 := by
    have hU := charPow (fun z => |(N z:ℝ)|) U 1 one_ne_zero (by intro z;simp [N_U]) i
    have hW := charPow (fun z => |(N z:ℝ)|) W 1 one_ne_zero (by intro z;simp [N_W]) j
    have : |(N y:ℝ)| = 1 := by
      change |(N (act (U^i) (act (W^j) q)):ℝ)| = 1
      rw [hU,hW,hn]
      simp
    exact_mod_cast this
  have hL : |L r y| = a^i*(c^j*|L r q|) := by
    have pa : 0 < a := by linarith [ha.1]
    have pc : 0 < c := by linarith [hc.1]
    rw [show y = act (U^i) (act (W^j) q) by rfl,
      charPow (L r) U a pa.ne' (L_U hr),charPow (L r) W c pc.ne' (L_W hr),
      abs_mul,abs_mul,abs_zpow,abs_zpow,abs_of_pos pa,abs_of_pos pc]
  have hμ : |L s y| = (-b)^i*(d^j*|L s q|) := by
    have pb : b < 0 := by linarith [hb.1]
    have pd : 0 < d := by linarith [hd.1]
    rw [show y = act (U^i) (act (W^j) q) by rfl,
      charPow (L s) U b pb.ne (L_U hs),charPow (L s) W d pd.ne' (L_W hs),
      abs_mul,abs_mul,abs_zpow,abs_zpow,abs_of_neg pb,abs_of_pos pd]
  refine ⟨i,j,small hr hs h y hh (by rwa [hL]) ?_ (by rwa [hμ]) ?_ ?_⟩
  · rw [← sq_abs,hL];exact hu
  · rw [← sq_abs,hμ];exact hsu
  rw [abs_mul,hL,hμ]
  exact hp

lemma units (q : Z) (hn : N q = 1) :
    ∃ j k : ℤ, q = act (W^j*T^k) e ∨ q = -act (W^j*T^k) e := by
  obtain ⟨i,j,hq⟩ := normalized q hn
  have ep : (-1:ℝ)^i = 1 := by
    have gU := charPow (fun z => (N z:ℝ)) U (-1) (by norm_num) (by intro z;simp [N_U]) i
    have gW := charPow (fun z => (N z:ℝ)) W 1 one_ne_zero (by intro z;simp [N_W]) j
    have eq : (N (act (U^i*W^j) q):ℝ) = 1 := by
      rcases hq with hq|hq <;> rw [hq] <;> norm_num [N,e,normF]
    rw [act_mul,gU,gW,hn] at eq
    simpa using eq
  have even : Even i := by
    rcases Int.even_or_odd i with h|h
    · exact h
    rw [h.neg_one_zpow] at ep
    norm_num at ep
  obtain ⟨k,hk⟩ := even
  have hm : (U^i*W^j)⁻¹ = W^(-j-k)*T^(-k) := by
    rw [mul_inv_rev, ←zpow_neg, ←zpow_neg, hk, ←two_mul,show -((2:ℤ) * k) = 2*(-k) by ring,zpow_mul,show U^(2:ℤ) = W*T by simpa using U_sq,
      commuteWT.mul_zpow,←mul_assoc,←zpow_add,sub_eq_add_neg]
  refine ⟨-j-k,-k,?_⟩
  rw [←hm]
  have hh {a b : Z} (h : a=b) := congrArg (act (U^i*W^j)⁻¹) h
  rcases hq with hq|hq
  · left;simpa only [←act_mul,inv_mul_cancel,act_one] using hh hq
  right
  have he := hh hq
  rw [←act_mul,inv_mul_cancel,act_one] at he
  simpa [act] using he

end Quartic


namespace Quartic

/-! ## Lifting the two linear conditions
In the last orbit the two linear forms vanish modulo 3 to one extra digit.
Uniformly, use the lattice ℤδ + kℤ⁴ (k = 1 or 3) and keep track of the
linearized action in its quotient by ℤδ + 3kℤ⁴.
-/

def fstL : Z →ₗ[ℤ] ℤ where
  toFun z := z.2.1 + z.2.2.1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def sndL : Z →ₗ[ℤ] ℤ where
  toFun z := z.2.2.2 - z.2.1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def inPlane (z : Z) : Prop := fstL z = 0 ∧ sndL z = 0

def First (δ : Z) (k n : ℤ) (G : AutZ) (a : Z) : Prop :=
  ∃ (A : EndZ) (x : ℤ) (b : Z), (G:EndZ) = 1+(3*n) • A ∧
    A δ = x • δ + k • (a+(3:ℤ) • b)

namespace First
variable {δ a b : Z} {k n : ℤ} {G H : AutZ}

private lemma lat {A : EndZ} {x : ℤ} {u : Z} (h : A δ = x • δ+k • u)
    {v w : Z} {y : ℤ} (e : v=y • δ+k • w) :
    A v = (x*y) • δ+k • (y • u+A w) := by
  rw [e,map_add,map_smul,map_smul,h]
  module

lemma mul (g : First δ k n G a) (h : First δ k n H b) :
    First δ k n (G*H) (a+b) := by
  obtain ⟨A,x,u,ge,ga⟩ := g
  obtain ⟨B,y,v,he,hb⟩ := h
  refine ⟨A+B+(3*n) • (A*B),x+y+3*n*(x*y),
    u+v+n • (y • (a+(3:ℤ) • u)+A (b+(3:ℤ) • v)),?_,?_⟩
  · rw [Units.val_mul,ge,he]
    simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
    module
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply]
  rw [lat ga hb,ga,hb]
  module

lemma inv (g : First δ k n G a) (hk : k ∣ 3) :
    First δ k n G⁻¹ (-a) := by
  obtain ⟨A,x,u,ge,ga⟩ := g
  let B := -((G⁻¹:AutZ):EndZ)*A
  have he : ((G⁻¹:AutZ):EndZ) = 1+(3*n) • B := by
    have hc := G.inv_val
    change ((G⁻¹:AutZ):EndZ)*(G:EndZ) = 1 at hc
    rw [ge,mul_add,mul_one,mul_smul_comm] at hc
    rw [←hc]
    dsimp only [B]
    rw [neg_mul,smul_neg]
    abel
  have eq : B δ = -(A δ) - (3*n) • B (A δ) := by
    calc
      _ = -(((G⁻¹:AutZ):EndZ) (A δ)) := rfl
      _ = _ := by rw [he];simp [sub_eq_add_neg,add_comm,mul_assoc]
  obtain ⟨t,ht⟩ := hk
  let v := -(a+(3:ℤ) • u) - (t*n) • B (A δ)
  have hb : B δ = (-x) • δ+k • v := by
    dsimp only [v]
    conv_lhs => rw [eq]
    rw [show 3*n=k*t*n by rw [←ht]]
    conv_lhs => lhs; rw [ga]
    module
  refine ⟨B,-x-3*n*(-x*x),-u-n • (x • v+B (a+(3:ℤ) • u)),he,?_⟩
  rw [eq,lat hb ga,ga]
  module

lemma pow (g : First δ k n G a) (hk : k ∣ 3) (i : ℤ) :
    First δ k n (G^i) (i • a) := by
  induction i using Int.induction_on with
  | zero =>
    refine ⟨0,0,0,?_,?_⟩ <;> simp
  | succ i ih => rw [zpow_add,zpow_one,add_smul,one_smul];exact ih.mul g
  | pred i ih => rw [zpow_sub,zpow_one,sub_smul,one_smul,sub_eq_add_neg];exact ih.mul (g.inv hk)

lemma cube (g : First δ k n G a) :
    First δ k (3*n) (G^(3:ℤ)) a := by
  obtain ⟨A,x,u,ge,ga⟩ := g
  let v := a+(3:ℤ) • u
  let w := x • v+A v
  let t := (x*x) • v+A w
  have e2 : A (A δ) = (x*x) • δ + k • w := lat ga ga
  have e3 : A (A (A δ)) = (x*(x*x)) • δ+k • t := lat ga e2
  refine ⟨A+(3*n) • (A*A)+(3*(n*n)) • (A*(A*A)),
    x+3*n*(x*x)+3*(n*n)*(x*(x*x)),u+n • w+(n*n) • t,?_,?_⟩
  · rw [show G^(3:ℤ)=G*(G*G) by norm_num [pow_succ,mul_assoc]]
    simp only [Units.val_mul,ge,add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
    module
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply]
  rw [e3,e2,ga]
  module

private lemma linear {L : Z →ₗ[ℤ] ℤ} {i j : ℤ} (hz : L δ = 0)
    (g : First δ k n G (i • a+j • b)) (hn : 0 < n) (hk : 0 < k)
    (he : L (act G δ) = 0) : 3 ∣ i*L a+j*L b := by
  obtain ⟨A,x,u,ge,ga⟩ := g
  rw [act,ge,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,ga] at he
  simp only [map_add,map_smul,hz,smul_eq_mul,zero_add,mul_zero] at he
  have h1 := (mul_eq_zero.mp he).resolve_left (by positivity)
  have h2 := (mul_eq_zero.mp h1).resolve_left hk.ne'
  omega

lemma lift {n : ℤ} {G H : AutZ} (hk : 0 < k) (hd : k ∣ 3) (hδ : inPlane δ)
    (hind : ∀ i j : ℤ, 3 ∣ i*fstL a+j*fstL b → 3 ∣ i*sndL a+j*sndL b →
      3 ∣ i ∧ 3 ∣ j)
    (hn : 0 < n) (g : First δ k n G a) (h : First δ k n H b) (i j : ℤ)
    (hij : inPlane (act (G^i*H^j) δ)) : i=0 ∧ j=0 := by
  by_cases hzero : i=0 ∧ j=0
  · exact hzero
  have gf := (g.pow hd i).mul (h.pow hd j)
  obtain ⟨hi,hj⟩ := hind i j (linear hδ.1 gf hn hk hij.1) (linear hδ.2 gf hn hk hij.2)
  have he : inPlane (act ((G^(3:ℤ))^(i/3)*(H^(3:ℤ))^(j/3)) δ) := by
    rw [←zpow_mul,←zpow_mul,Int.mul_ediv_cancel' hi,Int.mul_ediv_cancel' hj]
    exact hij
  obtain ⟨u,v⟩ := lift hk hd hδ hind (by positivity) g.cube h.cube (i/3) (j/3) he
  omega
termination_by i.natAbs+j.natAbs
decreasing_by omega

end First
end Quartic

namespace Quartic

def d2 : Z := (1,-1,1,-1)
def d6 : Z := (-1,-1,1,-1)
def dm : Z := (0,1,-1,1)
def seed (z : Z) : Prop := z = e ∨ z = d2 ∨ z = d6

def J := W^(-5:ℤ)*T

def proj (n : ℤ) (z : Z) : Prop := n ∣ fstL z ∧ n ∣ sndL z
instance (n : ℤ) (z : Z) : Decidable (proj n z) := by unfold proj; infer_instance

private def quotient (n : ℤ) (M : EndZ) : EndZ :=
  let a := M e
  let b := M (0,1,0,0)
  let c := M (0,0,1,0)
  let d := M (0,0,0,1)
  m4 (a.1/n,b.1/n,c.1/n,d.1/n)
    (a.2.1/n,b.2.1/n,c.2.1/n,d.2.1/n)
    (a.2.2.1/n,b.2.2.1/n,c.2.2.1/n,d.2.2.1/n)
    (a.2.2.2/n,b.2.2.2/n,c.2.2.2/n,d.2.2.2/n)

private def scalarMod (n : ℤ) (M : AutZ) : Prop :=
  ∃ c : ℤ, (∀ i : ℤ, n ∣ c*i ↔ n ∣ i) ∧ ∃ A : EndZ,
    (M:EndZ) = c • (1:EndZ) + n • A

private lemma invProj {n : ℤ} {M : AutZ} (hm : scalarMod n M) (z : Z) :
    proj n (act M z) ↔ proj n z := by
  obtain ⟨c,hc,A,ha⟩ := hm
  have hl (L : Z →ₗ[ℤ] ℤ) : n ∣ L (act M z) ↔ n ∣ L z := by
    rw [act,ha,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      dvd_add_left (dvd_mul_right n _),hc]
  exact and_congr (hl fstL) (hl sndL)

private lemma invProjPow {n : ℤ} {M : AutZ} (hm : scalarMod n M) (i : ℤ) (z : Z) :
    proj n (act (M^i) z) ↔ proj n z := by
  induction i using Int.induction_on with
  | zero => simp [act_one]
  | succ i ih => rw [add_comm,zpow_add,zpow_one,act_mul,invProj hm,ih]
  | pred i ih =>
    rw [←invProj hm,←act_mul,show M*M^(-(i:ℤ)-1) = M^(-(i:ℤ)) by
      simpa using (zpow_add M 1 (-(i:ℤ)-1)).symm,ih]

private lemma shift {n d : ℤ} {M : AutZ} (hm : scalarMod n (M^d)) (i : ℤ) (z : Z) :
    proj n (act (M^i) z) ↔ proj n (act (M^(i%d)) z) := by
  have he : M^i = (M^d)^(i/d)*M^(i%d) := by
    rw [← zpow_mul,← zpow_add,add_comm,Int.emod_add_mul_ediv]
  rw [he,act_mul,invProjPow hm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma valW : scalarMod 13 (W^(61:ℤ)) := by
  refine ⟨5,by intro i;omega,quotient 13 (((W^(61:ℤ):AutZ):EndZ) - (5:ℤ) • (1:EndZ)),?_⟩
  ext <;> decide +kernel

private lemma valJ : scalarMod 13 (J^(3:ℤ)) := by
  refine ⟨1,by simp,quotient 13 (((J^(3:ℤ):AutZ):EndZ) - 1),?_⟩
  ext <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma residue : ∀ j : Fin 61,
    ¬proj 13 (act (W^j.val * J) e) ∧ ¬proj 13 (act (W^j.val * J^2) e) ∧
    ¬proj 13 (act (W^j.val * J) d2) ∧ ¬proj 13 (act (W^j.val * J^2) d2) ∧
    ¬proj 13 (act (W^j.val * J) d6) ∧ ¬proj 13 (act (W^j.val * J^2) d6) := by
  decide +kernel

private lemma planeProj {z : Z} (h : inPlane z) (n : ℤ) : proj n z := by
  simp [proj,h.1,h.2]

private lemma kMod {δ : Z} (hδ : seed δ) {j k : ℤ} (h : inPlane (act (W^j*T^k) δ)) :
    3 ∣ k := by
  have cw : Commute W J := ((Commute.refl W).zpow_right (-5)).mul_right commuteWT
  have he : W^j*T^k = W^(j+5*k)*J^k := by
    unfold J
    rw [((commuteWT.zpow_left (-5)).mul_zpow k),←mul_assoc,←zpow_mul,←zpow_add]
    rw [show j+5*k+(-5)*k=j by ring]
  have hp := planeProj h 13
  rw [he,act_mul,shift valW,←act_mul,((cw.zpow_right k).zpow_left _).eq,
    act_mul,shift valJ,←act_mul,((cw.zpow_left _).zpow_right _).symm.eq] at hp
  let i : Fin 61 := ⟨((j+5*k)%61).toNat,by omega⟩
  have hi : (j+5*k)%61 = (i.val:ℤ) := by unfold i;simp;omega
  rw [hi,zpow_natCast] at hp
  obtain ⟨a,b,c,d,f,g⟩ := residue i
  by_contra hc
  have hr : k%3=1 ∨ k%3=2 := by omega
  rcases hr with hr|hr
  · rw [hr,zpow_one] at hp
    rcases hδ with rfl|rfl|rfl
    · exact a hp
    · exact c hp
    · exact f hp
  rw [hr,show J^(2:ℤ)=J^2 by norm_num] at hp
  rcases hδ with rfl|rfl|rfl
  · exact b hp
  · exact d hp
  · exact g hp

private lemma jMod {δ : Z} (hδ : seed δ) {j k : ℤ} (h : inPlane (act (W^j*T^k) δ))
    (hk : 3 ∣ k) : 3 ∣ j ∨ (δ=e ∧ 3 ∣ j+1) := by
  have w3 : scalarMod 3 (W^(3:ℤ)) := by
    refine ⟨-1,by simp,quotient 3 (((W^(3:ℤ):AutZ):EndZ) + 1),?_⟩
    ext <;> decide +kernel
  have t3 : scalarMod 3 (T^(3:ℤ)) := by
    refine ⟨-1,by simp,quotient 3 (((T^(3:ℤ):AutZ):EndZ) + 1),?_⟩
    ext <;> decide +kernel
  have hp := planeProj h 3
  rw [act_mul,shift w3,←act_mul,((commuteWT.zpow_right k).zpow_left _).eq,
    act_mul,shift t3,Int.emod_eq_zero_of_dvd hk,zpow_zero,act_one] at hp
  by_cases hj : 3 ∣ j
  · exact Or.inl hj
  rcases (show j%3=1 ∨ j%3=2 by omega) with hm|hm
  · rw [hm] at hp
    exfalso
    rcases hδ with rfl|rfl|rfl <;> exact (by decide +kernel : ¬_) hp
  rw [hm] at hp
  right
  refine ⟨?_,by omega⟩
  rcases hδ with rfl|rfl|rfl
  · rfl
  · exact False.elim ((by decide +kernel : ¬proj 3 (act (W^(2:ℤ)) d2)) hp)
  exact False.elim ((by decide +kernel : ¬proj 3 (act (W^(2:ℤ)) d6)) hp)

/-! ## The four lifting calculations -/

private lemma liftCases {δ : Z} (hδ : seed δ ∨ δ=dm) (i j : ℤ)
    (h : inPlane (act ((-(W^(3:ℤ)))^i*(-(T^(3:ℤ)))^j) δ)) : i=0 ∧ j=0 := by
  let A := m4 (-663,877,1274,362) (369,-489,-710,-202) (623,-825,-1199,-341) (-87,115,167,47)
  let B := m4 (-140,420,-354,310) (-256,-292,-6,670) (82,588,-298,-262) (76,-594,414,-134)
  have hw : ((-(W^(3:ℤ)):AutZ):EndZ) = 1+(3*(1:ℤ)) • A := by
    unfold A;ext <;> decide +kernel
  have ht : ((-(T^(3:ℤ)):AutZ):EndZ) = 1+(3*(1:ℤ)) • B := by
    unfold B;ext <;> decide +kernel
  rcases hδ with (rfl|rfl|rfl)|rfl
  · refine First.lift (a:=(0,0,2,0)) (b:=(1,2,1,1)) (k:=1) (n:=1)
      (by decide) (by decide) (by unfold inPlane;decide +kernel) ?_ (by decide)
      ⟨A,0,(-221,123,207,-29),hw,?_⟩ ⟨B,0,(-47,-86,27,25),ht,?_⟩ i j h
    · intro p q; norm_num [fstL,sndL];omega
    · unfold A;decide +kernel
    · unfold B;decide +kernel
  · refine First.lift (a:=(2,2,2,2)) (b:=(0,2,1,0)) (k:=1) (n:=1)
      (by decide) (by decide) (by unfold inPlane;decide +kernel) ?_ (by decide)
      ⟨A,0,(-210,116,196,-28),hw,?_⟩ ⟨B,0,(-408,-214,-181,406),ht,?_⟩ i j h
    · intro p q; norm_num [fstL,sndL];omega
    · unfold A;decide +kernel
    · unfold B;decide +kernel
  · refine First.lift (a:=(2,0,0,1)) (b:=(0,2,2,1)) (k:=3) (n:=1)
      (by decide) (by decide) (by unfold inPlane;decide +kernel) ?_ (by decide)
      ⟨A,1,(77,-43,-73,10),hw,?_⟩ ⟨B,-1,(-105,-15,-79,118),ht,?_⟩ i j h
    · intro p q; norm_num [fstL,sndL];omega
    · unfold A;decide +kernel
    · unfold B;decide +kernel
  · refine First.lift (a:=(1,1,0,1)) (b:=(1,0,0,1)) (k:=1) (n:=1)
      (by decide) (by decide) (by unfold inPlane;decide +kernel) ?_ (by decide)
      ⟨A,0,(-12,6,11,-2),hw,?_⟩ ⟨B,0,(361,128,208,-381),ht,?_⟩ i j h
    · intro p q; norm_num [fstL,sndL];omega
    · unfold A;decide +kernel
    · unfold B;decide +kernel

private lemma planeNeg {z : Z} : inPlane (-z) ↔ inPlane z := by simp [inPlane]
private lemma act_neg (M : AutZ) (z : Z) : act (-M) z = -act M z := rfl

private lemma kill {δ : Z} (hδ : seed δ ∨ δ=dm) {j k : ℤ}
    (h : inPlane (act (W^j*T^k) δ)) (hj : 3 ∣ j) (hk : 3 ∣ k) : j=0 ∧ k=0 := by
  obtain ⟨i,rfl⟩ := hj
  obtain ⟨s,rfl⟩ := hk
  rw [zpow_mul,zpow_mul] at h
  have he : inPlane (act ((-(W^(3:ℤ)))^i*(-(T^(3:ℤ)))^s) δ) := by
    rcases Int.even_or_odd i with hi|hi <;> rcases Int.even_or_odd s with hs|hs <;>
      simpa only [hi.neg_zpow,hs.neg_zpow,neg_mul,mul_neg,neg_neg,act_neg,planeNeg] using h
  obtain ⟨rfl,rfl⟩ := liftCases hδ i s he
  simp

lemma orbit {δ : Z} (hδ : seed δ) {j k : ℤ} (h : inPlane (act (W^j*T^k) δ)) :
    act (W^j*T^k) δ = δ ∨ (δ=e ∧ act (W^j*T^k) δ = dm) := by
  have hk := kMod hδ h
  rcases jMod hδ h hk with hj|⟨rfl,hj⟩
  · obtain ⟨rfl,rfl⟩ := kill (.inl hδ) h hj hk
    left;simp [act_one]
  have he : act (W^j*T^k) e = act (W^(j+1)*T^k) dm := by
    rw [show dm = act (W^(-1:ℤ)) e by decide +kernel,←act_mul,mul_assoc,
      ((commuteWT.zpow_left (-1)).zpow_right k).symm.eq,←mul_assoc,←zpow_add,
      show j+1+ -1=j by ring]
  rw [he] at h ⊢
  obtain ⟨hj0,hk0⟩ := kill (.inr rfl) h hj hk
  right;simp [hj0,hk0,act_one]

end Quartic


namespace Quartic

/-! ## Solving the quartic Thue equations -/

def pair (a b : ℤ) : Z := (a+b,-b,b,-b)

private lemma identify {a b : ℤ} {δ : Z} (hδ : seed δ)
    (M : EndZ) (he : M e = δ) (hw : Commute M (W:EndZ)) (ht : Commute M (T:EndZ))
    (q : Z) (hn : N q = 1) (hq : M q = pair a b) :
    pair a b = δ ∨ pair a b = -δ ∨ (δ=e ∧ (pair a b = dm ∨ pair a b = -dm)) := by
  obtain ⟨i,j,h⟩ := units q hn
  have hc : M (act (W^i*T^j) e) = act (W^i*T^j) δ := by
    have hh := (hw.units_zpow_right i).mul_right (ht.units_zpow_right j)
    rw [act,Units.val_mul,←Module.End.mul_apply,hh.eq,Module.End.mul_apply,he]
    rfl
  have hp : inPlane (pair a b) := by simp [inPlane,pair,fstL,sndL]
  rcases h with h|h
  · rw [←hq,h,hc] at hp ⊢
    rcases orbit hδ hp with u|⟨u,v⟩
    · exact .inl u
    exact .inr (.inr ⟨u,.inl v⟩)
  rw [←hq,h,map_neg,hc] at hp ⊢
  have ht' : inPlane (act (W^i*T^j) δ) := by simpa [inPlane] using hp
  rcases orbit hδ ht' with u|⟨u,v⟩
  · exact .inr (.inl (congrArg Neg.neg u))
  exact .inr (.inr ⟨u,.inr (congrArg Neg.neg v)⟩)

private lemma p1 {a b : ℤ} (h : P a b = 1) :
    (a=1 ∧ b=0) ∨ (a = -1 ∧ b=0) ∨ (a = -1 ∧ b=1) ∨ (a=1 ∧ b = -1) := by
  have hn : N (pair a b) = 1 := by
    rw [←h]
    simp only [N,normF,pair,P]
    ring
  have hg := identify (a:=a) (b:=b) (δ:=e) (.inl rfl) 1 rfl
    (Commute.one_left _) (Commute.one_left _) (pair a b) hn rfl
  simp [pair,e,dm] at hg
  omega

private lemma p2 {a b : ℤ} (h : P a b = 4) (he : 2 ∣ a) :
    (a=0 ∧ b=1) ∨ (a=0 ∧ b = -1) := by
  let M := m4 (1,3,-2,-2) (-1,3,-2,2) (1,1,1,-3) (-1,-3,1,3)
  have hw : Commute M (W:EndZ) := by
    unfold Commute SemiconjBy M;ext <;> decide +kernel
  have ht : Commute M (T:EndZ) := by
    unfold Commute SemiconjBy M;ext <;> decide +kernel
  obtain ⟨t,rfl⟩ := he
  let q : Z := (b+7*t,t,t,3*t)
  have hn : N q = 1 := by
    apply mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0)
    rw [mul_one]
    conv_rhs => rw [←h]
    simp only [N,normF,q,P]
    ring
  have hq : M q = pair (2*t) b := by
    simp only [M,q,pair,m4_apply,dot,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have hg := identify (δ:=d2) (.inr (.inl rfl)) M (by unfold M;decide +kernel) hw ht q hn hq
  simp [pair,e,d2] at hg
  omega

private lemma p6 {a b : ℤ} (h : P a b = 36) (he : 6 ∣ a+2*b) : a+2*b=0 := by
  let M := m4 (-1,3,-2,-2) (-1,1,-2,2) (1,1,-1,-3) (-1,-3,1,1)
  have hw : Commute M (W:EndZ) := by
    unfold Commute SemiconjBy M;ext <;> decide +kernel
  have ht : Commute M (T:EndZ) := by
    unfold Commute SemiconjBy M;ext <;> decide +kernel
  obtain ⟨t,ht'⟩ := he
  have ha : a=6*t-2*b := by omega
  rw [ha] at h ⊢
  let q : Z := (b-3*t,t,t,-t)
  have hn : N q = 1 := by
    apply mul_left_cancel₀ (by norm_num : (36:ℤ) ≠ 0)
    rw [mul_one]
    conv_rhs => rw [←h]
    simp only [N,normF,q,P]
    ring
  have hq : M q = pair (6*t-2*b) b := by
    simp only [M,q,pair,m4_apply,dot,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have hg := identify (δ:=d6) (.inr (.inr rfl)) M (by unfold M;decide +kernel) hw ht q hn hq
  simp [pair,e,d6] at hg
  omega

private lemma p3 {a b : ℤ} (h : P a b = 9) : False := by
  have h' := congrArg (fun z : ℤ => (z : ZMod 16)) h
  unfold P at h'
  push_cast at h'
  have test : ∀ c d : ZMod 16, (c^2+2*d^2)^2+8*c*d*(c+2*d)^2 ≠ 9 := by decide +kernel
  exact test a b h'

lemma thue {a b h x : ℤ} (hp : P a b = h^2) (hh : h ∣ 6) (he : h ∣ a+2*b)
    (hne : a+2*b ≠ 0)
    (hx : (2-x)*h^2 = 4*(a+2*b)^2*a^2 - 8*b*(a+2*b)*(a^2+2*b^2)) :
    x = -2 ∨ x=10 ∨ x=22 := by
  have hn := Int.natAbs_le_of_dvd_ne_zero hh (by decide)
  have hl : -6 ≤ h := by omega
  have hu : h ≤ 6 := by omega
  have hc : h^2=1 ∨ (h^2=4 ∧ 2 ∣ a) ∨ h^2=9 ∨ (h^2=36 ∧ 6 ∣ a+2*b) := by
    interval_cases h <;> norm_num at hh <;> norm_num at he ⊢ <;> omega
  rcases hc with h1|⟨h2,h2'⟩|h3|⟨h6,h6'⟩
  · rw [h1] at hp hx
    rcases p1 hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hx <;> omega
  · rw [h2] at hp hx
    rcases p2 hp h2' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hx <;> omega
  · exact (p3 (hp.trans h3)).elim
  exact (hne (p6 (hp.trans h6) h6')).elim

end Quartic


namespace CubeRootTwo

/-! ## Returning to the integral point -/

private lemma par (u : ℤ) : u^2%2=u%2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one u with h|h <;> rw [h] <;> decide

private lemma bound {v w : ℤ} (he : v^3-v=2*(w^3-w)) (hd : -3 ≤ v-2*w) :
    w ≤ 6 := by
  by_contra! h
  have hp : 0 ≤ (v-(2*w-3))*(v^2+v*(2*w-3)+(2*w-3)^2-1) := by
    apply mul_nonneg (by omega)
    have hv : 1 ≤ v := by omega
    nlinarith [sq_nonneg (2*w-3),mul_nonneg (show 0 ≤ v by omega)
      (show 0 ≤ 2*w-3 by omega)]
  nlinarith only [hp,he,h,mul_nonneg (show 0 ≤ w-6 by omega) (sq_nonneg w)]

private lemma finitePairs : ∀ i : Fin 31, ∀ j : Fin 13,
    let v := (i.val:ℤ)-15; let w := (j.val:ℤ)-6
    v^3-v=2*(w^3-w) → w%2=1 → v ≠ 0 →
      (v=1 ∨ v = -1) ∧ (w=1 ∨ w = -1) := by
  decide +kernel

private lemma plain {u v w j : ℤ} (hx : u^2+4*v*w = 6*j-2)
    (h1 : u*v+w^2=1) (h2 : v^2+2*u*w=1) : 6*j-2=4 := by
  have hc : IsCoprime (v-2*w) w := by
    refine ⟨u,2*u+w,?_⟩
    linear_combination h1
  have hd : v-2*w ∣ 3 := by
    apply (hc.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨u-v-2*w,?_⟩
    linear_combination h2-h1
  have hb := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
  have he : v^3-v=2*(w^3-w) := by linear_combination v*h2-2*w*h1
  have hu := bound he (by omega)
  have hl := bound (v:=-v) (w:=-w) (by linear_combination -he) (by omega)
  have heu : 2 ∣ u := by
    have := par u
    rw [show 4*v*w=4*(v*w) by ring] at hx
    omega
  have hw : w%2=1 := by
    have hh := dvd_mul_of_dvd_left heu v
    have := par w
    omega
  have hv : v ≠ 0 := by
    intro hv
    rw [hv,show 2*u*w=2*(u*w) by ring] at h2
    norm_num at h2
    omega
  let i : Fin 31 := ⟨(v+15).toNat,by omega⟩
  let l : Fin 13 := ⟨(w+6).toNat,by omega⟩
  have hf := finitePairs i l
  dsimp only at hf
  rw [show (i.val:ℤ)-15=v by unfold i;dsimp;omega,show (l.val:ℤ)-6=w by unfold l;dsimp;omega] at hf
  obtain ⟨hv',hw'⟩ := hf he hw hv
  clear * - h1 hx hv' hw'
  rcases hv' with rfl|rfl <;> rcases hw' with rfl|rfl <;>
    norm_num at h1 <;> subst u <;> norm_num at hx <;> omega

private lemma primitive {g a b v x : ℤ} (hg : g ≠ 0) (hc : IsCoprime a b)
    (he : g*(a^2+2*b^2)+v*(a+2*b)=0) (hf : v^2+8*g^2*a*b=1)
    (hx : 4*g^2*a^2+8*g*b*v=2-x) : x = -2 ∨ x=10 ∨ x=22 := by
  have hd : g ∣ a+2*b := by
    refine ⟨-v*(a^2+2*b^2)+8*g*a*b*(a+2*b),?_⟩
    linear_combination v*he-(a+2*b)*hf
  obtain ⟨h,hh⟩ := hd
  have hv : a^2+2*b^2 = -(v*h) := by
    apply mul_left_cancel₀ hg
    rw [hh] at he
    linear_combination he
  have h6 : h ∣ 6 := by
    have hp := (hc.add_mul_right_left 2).of_isCoprime_of_dvd_left
      (show h ∣ a+2*b from ⟨g,by rw [hh,mul_comm]⟩)
    apply (hp.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-v-g*(a-2*b),?_⟩
    linear_combination hv-(a-2*b)*hh
  apply Quartic.thue (a:=a) (b:=b) _ h6 ⟨g,by rw [hh,mul_comm]⟩
  · rw [hh];exact mul_ne_zero hg (by intro h0;subst h;norm_num at h6)
  · rw [hh,hv]
    linear_combination -h^2*hx
  unfold Quartic.P
  rw [hv,hh]
  linear_combination h^2*hf

private lemma twist {u v w x : ℤ} (hx : u^2+4*v*w = 2-x)
    (ha : 2*u*v+2*w^2=x-2) (hb : v^2+2*u*w=1) :
    x=2 ∨ x = -2 ∨ x=10 ∨ x=22 := by
  have hu : 2 ∣ u := by
    have := par u
    rw [show 4*v*w=4*(v*w) by ring] at hx
    rw [show 2*u*v=2*(u*v) by ring] at ha
    omega
  obtain ⟨d,rfl⟩ := hu
  have hw : 2 ∣ w := by
    have := par w
    have hr : 2*d^2+2*v*w+2*d*v+w^2=0 := by
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      linear_combination hx+ha
    rw [show 2*v*w=2*(v*w) by ring,show 2*d*v=2*(d*v) by ring] at hr
    omega
  obtain ⟨z,rfl⟩ := hw
  by_cases h0 : d=0 ∧ z=0
  · obtain ⟨rfl,rfl⟩ := h0
    left;norm_num at hx;omega
  right
  let g : ℤ := d.gcd z
  have hg : g ≠ 0 := by
    unfold g
    exact_mod_cast (mt Int.gcd_eq_zero_iff.mp h0)
  obtain ⟨a,ha'⟩ := Int.gcd_dvd_left d z
  obtain ⟨b,hb'⟩ := Int.gcd_dvd_right d z
  change d=g*a at ha'
  change z=g*b at hb'
  have hc : IsCoprime a b := by
    refine ⟨d.gcdA z,d.gcdB z,?_⟩
    apply mul_left_cancel₀ hg
    calc
      _ = d*d.gcdA z+z*d.gcdB z := by
        linear_combination -d.gcdA z*ha'-d.gcdB z*hb'
      _ = g*1 := by rw [mul_one];exact (Int.gcd_eq_gcd_ab d z).symm
  rw [ha',hb'] at hx ha hb
  apply primitive (v:=v) hg hc
  · apply mul_left_cancel₀ (mul_ne_zero (show (4:ℤ) ≠ 0 by decide) hg)
    linear_combination hx+ha
  · linear_combination hb
  linear_combination hx

lemma abscissas (j k : ℤ) (hk : 0 < k) (h : 6*j^3-6*j^2+1=k^2) :
    6*j-2=4 ∨ 6*j-2=2 ∨ 6*j-2 = -2 ∨ 6*j-2=10 ∨ 6*j-2=22 := by
  obtain ⟨⟨u,v,w⟩,he|he⟩ := descend j k hk h
  · left
    have hx := congrArg E.x he
    have hy := congrArg E.y he
    have hz := congrArg E.z he
    simp only [sq,mul,alpha] at hx hy hz
    apply plain (u:=u) (v:=v) (w:=w)
    · linear_combination hx
    · apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      linear_combination hy
    linear_combination hz
  right
  have hx := congrArg E.x he
  have hy := congrArg E.y he
  have hz := congrArg E.z he
  simp only [sq,mul,alpha,f] at hx hy hz
  apply twist (u:=u) (v:=v) (w:=w)
  · linear_combination hx
  · linear_combination hy
  linear_combination hz

end CubeRootTwo

theorem OMA.solution : OMA.R_mo_366273_R2.H1 := by
  intro x y h hy
  obtain ⟨k,hk⟩ : (6:ℤ) ∣ y := by omega
  have hn : 0 < |k| := abs_pos.mpr (by omega)
  have hj : 6 ∣ x+2 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 6)) h
    rw [hk] at hc
    push_cast at hc
    have test : ∀ r s : ZMod 6, (6*s)^2=r^3-12*r+20 → r+2=0 := by decide +kernel
    have ht := test x k hc
    have hz := (ZMod.intCast_eq_intCast_iff' (x+2) 0 6).mp (by simpa using ht)
    omega
  obtain ⟨j,hj⟩ := hj
  have hx : x=6*j-2 := by omega
  have he : 6*j^3-6*j^2+1=|k|^2 := by
    rw [sq_abs]
    rw [hk,hx] at h
    apply mul_left_cancel₀ (show (36:ℤ) ≠ 0 by decide)
    linear_combination -h
  have hs : y^2=6^2 ∨ y^2=2^2 ∨ y^2=30^2 ∨ y^2=102^2 := by
    rw [hx] at h
    rcases CubeRootTwo.abscissas j |k| hn he with e|e|e|e|e <;> rw [e] at h <;>
      norm_num at h ⊢ <;> omega
  simp only [sq_eq_sq_iff_eq_or_eq_neg] at hs
  omega
