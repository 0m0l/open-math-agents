import OMAReductions.R_oeis_a233592_R1

-- Reduction oeis-a233592.R1.H2.R1 of step oeis-a233592.R1.H2
-- Credit: @SNHazelMak

namespace OMA.R_oeis_a233592_R1_H2_R1

def H1 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 5 ≤ n → Odd n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  ∀ W : ℤ, 0 < W → W ∣ H*G^2 → E ∣ W-G →
  let t := (W-G)/E
  let q := (H*t^2)/W
  δ*t ≠ G → W ∣ H*t^2 → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

def H2 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 6 ≤ n → Even n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  ∀ W : ℤ, 0 < W → W ∣ H*G^2 → E ∣ W-G →
  let t := (W-G)/E
  let q := (H*t^2)/W
  δ*t ≠ G → W ∣ H*t^2 → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

-- A rational root of a monic integral quadratic is integral.
lemma monic {a b p y : ℤ} (hp : 0 < p)
    (eq : y^2 = a*p*y+b*p^2) : p ∣ y := by
  let g : ℤ := Int.gcd p y
  obtain ⟨v, hv⟩ : g ∣ p := Int.gcd_dvd_left p y
  obtain ⟨u, hu⟩ : g ∣ y := Int.gcd_dvd_right p y
  have gn : g ≠ 0 := by
    intro e
    rw [e, zero_mul] at hv
    exact hp.ne' hv
  have cop : IsCoprime v u := by
    refine ⟨Int.gcdA p y, Int.gcdB p y, ?_⟩
    apply mul_left_cancel₀ gn
    have h : g = p*Int.gcdA p y + y*Int.gcdB p y := Int.gcd_eq_gcd_ab p y
    linear_combination -h - Int.gcdA p y * hv - Int.gcdB p y * hu
  have dv : v ∣ u*u := by
    refine ⟨a*u+b*v, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    rw [hv, hu] at eq
    linear_combination eq
  obtain ⟨j, hj⟩ := cop.dvd_of_dvd_mul_left dv
  exact ⟨j, by rw [hv, hu, hj]; ring⟩

-- x is the integral continuant ratio of the shorter prefix, y/p the
-- coefficient of the terminal quadratic irrational. The next two ratios
-- d and e are integral and satisfy the same quadratic relation.
set_option maxHeartbeats 800000 in
lemma descend {x y p g t h : ℤ} (hp : 0 < p)
    (hh : h = (g+1)*y-x*p)
    (norm : (x*p+t*y)*(x*p-g*y) = p^2+(t+g)*y^2) :
    ∃ d e : ℤ, d*p = y-(t+1)*h ∧ d*y-x*h = p ∧
      (x-d)^2 = (t+g)*(x*d-1)-t*g ∧
      e = (t+g+2)*d-x ∧ (d-e)^2 = (t+g)*(d*e-1)-t*g ∧
      (g+1-d*e)*h = (d^2-1)*(d*p-(g+1)*h) := by
  let n := t+g+t*g
  have dv : p ∣ n*y := by
    apply monic (a := (t-g)*x) (b := n*(x^2-1)) hp
    dsimp [n]
    linear_combination -(t+g+t*g)*norm
  obtain ⟨j, hj⟩ := dv
  let d := (t+1)*x-j
  let e := (t+g+2)*d-x
  have dp : d*p = y-(t+1)*h := by
    dsimp [d]
    dsimp [n] at hj
    linear_combination hj + (t+1)*hh
  have dy : d*y-x*h = p := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination y*dp + norm - ((t+1)*y+x*p)*hh
  have xd : (x-d)^2 = (t+g)*(x*d-1)-t*g := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination (d-(g+1)*x)*dp - (t+g+t*g)*dy - ((t+g+t*g)*x+(t+1)*(d-(g+1)*x))*hh
  refine ⟨d,e,dp,dy,xd,rfl,?_,?_⟩
  · dsimp [e]
    linear_combination xd
  · dsimp [e]
    linear_combination -d*dy - d^2*dp

lemma small_coeff {x y c t p h d : ℤ} (hc : 0 < c) (hx : c < x)
    (ht : 0 < t) (hp : p = c*t) (hy : 0 < y) (hl : c*x*p < t*y)
    (hn : h < 0)
    (prod : h*(x*p+(t+1)*y) = y^2-p^2)
    (dp : d*p = y-(t+1)*h) (dy : d*y-x*h = p) : False := by
  have pp : 0 < p := hp ▸ mul_pos hc ht
  have w : t ∣ y-h := ⟨c*d+h, by rw [hp] at dp; linear_combination -dp⟩
  have wy := Int.le_of_dvd (by omega : 0 < y-h) w
  have dx : d < x := by
    by_contra! bad
    linarith only [dy, hp, mul_le_mul_of_nonneg_right bad hy.le,
      mul_le_mul_of_nonneg_left wy hc.le, mul_lt_mul_of_pos_right hx (by omega : 0 < y-h)]
  have div : t ∣ (x-d)*(-h) := by
    obtain ⟨v, hv⟩ := w
    exact ⟨c-d*v, by linear_combination dy + hp - d*hv⟩
  have lo := Int.le_of_dvd (mul_pos (sub_pos.mpr dx) (neg_pos.mpr hn)) div
  have pd : 0 < d := pos_of_mul_pos_left (by rw [dp]; nlinarith) pp.le
  have lo' : t < x*(-h) := by linarith only [lo, mul_pos pd (neg_pos.mpr hn)]
  have a : c*t*p < c*x*(-h)*p := by
    linarith only [mul_lt_mul_of_pos_left lo' (mul_pos hc pp)]
  have b : c*x*(-h)*p < t*y*(-h) := by
    linarith only [mul_lt_mul_of_pos_right hl (neg_pos.mpr hn)]
  have px : 0 < x := by omega
  linarith only [a,b,prod,congrArg (fun u => u*p) hp, sq_nonneg y,
    mul_pos (neg_pos.mpr hn) (add_pos (mul_pos px pp) hy)]

lemma large_next {t g c x d e : ℤ} (hc : 0 < c) (hg : 0 < g) (ht : 2*c ≤ t)
    (ub : x ≤ 2*(c+1)^2-1) (gd : g+1 < d) (dx : d < x)
    (en : e = (t+g+2)*d-x)
    (xd : (x-d)^2 = (t+g)*(x*d-1)-t*g)
    (de : (d-e)^2 = (t+g)*(d*e-1)-t*g) : False := by
  have ep : 0 < e := by
    have h : 0 < d*e := by
      apply pos_of_mul_pos_left (b := t+g) _ (by omega)
      nlinarith only [de,sq_nonneg (d-e),show 0 < t+g+t*g by
        have tp : 0 < t := by omega
        positivity]
    exact pos_of_mul_pos_right h (by omega)
  have ed : e < d := by
    by_contra! bad
    have le : x ≤ (t+g+1)*d := by linarith
    have hi : 0 < (t+g)*d^2-t*g-(t+g) := by
      have one : 0 < d^2-1-g := by nlinarith
      nlinarith only [mul_pos (show 0 < t+g by omega) one, sq_nonneg g]
    nlinarith only [xd, hi, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr dx.le)]
  have td : t+1 ≤ d := by
    by_contra! bad
    have a : (d-e)^2 ≤ (d-1)^2 := by nlinarith
    have b : (t+g)*d ≤ (t+g)*(d*e) := by
      nlinarith only [mul_nonneg (show 0 ≤ (t+g)*d by
        have tq : 0 < t+g := by omega
        have pd : 0 < d := by omega
        positivity) (show 0 ≤ e-1 by omega)]
    linarith only [a,b,de,mul_pos (sub_pos.mpr gd) (sub_pos.mpr bad)]
  have lo : (2*c+2)*(2*c+1) ≤ (t+g+1)*d :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  nlinarith only [lo,ub,en,ed,hc]

lemma small_next {t g c x d e : ℤ} (hc : 0 < c) (hg : 0 < g) (ht : g*c < t)
    (ub : x ≤ 2*(c+1)^2-1) (hd : 1 < d) (en : e = (t+g+2)*d-x)
    (de : (d-e)^2 = (t+g)*(d*e-1)-t*g) (lt : d*e < g+1) : False := by
  have tp : 0 < t := lt_trans (mul_pos hg hc) ht
  have ep : 0 < e := by
    have h : 0 < d*e := by
      apply pos_of_mul_pos_left (b := t+g) _ (by omega)
      nlinarith only [de,sq_nonneg (d-e),show 0 < t+g+t*g by positivity]
    exact pos_of_mul_pos_right h (by omega)
  have el : e ≤ g := by nlinarith
  have gg : t+g ≤ g^2 := by
    have le : d*e ≤ g := by omega
    linarith only [de, sq_nonneg (d-e), mul_le_mul_of_nonneg_left le (show 0 ≤ t+g by omega)]
  have gl : c+2 ≤ g := by
    by_contra! no
    nlinarith
  linarith only [en,ub,el,ht,gl,hc,mul_le_mul_of_nonneg_right gl hc.le,
    mul_le_mul_of_nonneg_left (show 2 ≤ d by omega) (show 0 ≤ t+g+2 by omega)]

lemma next_one {t g c s r x y p h : ℤ} (hs : 0 < s) (hc : 0 < c)
    (hg : 0 < g) (ht : 0 < t)
    (xx : x = 2*(s+1)*(c+1)-1) (yy : y = (x-1)*r*(c+1))
    (pp : p = c*t) (hh : h = (g+1)*y-x*p)
    (xt : x = t+1) (dp : 1*p = y-(t+1)*h) : False := by
  have yt : y = t*r*(c+1) := by rw [yy,xt]; ring
  have a : (t+g+t*g)*r = 2*c*(s+1)*t := by
    apply mul_left_cancel₀ (show t*(c+1) ≠ 0 by positivity)
    rw [pp,yt,xt] at hh
    rw [pp] at dp
    rw [yt] at dp
    rw [xt] at xx
    linear_combination dp - (t+1)*hh + c*t^2*xx
  have dv : t+g+t*g ∣ 2*c*(s+1)*g := by
    refine ⟨2*c*(s+1)-(g+1)*r, ?_⟩
    linear_combination (g+1)*a
  have b := Int.le_of_dvd (by positivity : 0 < 2*c*(s+1)*g) dv
  have l : 2*c*(s+1) < t := by linarith
  linarith only [b,ht,hg,mul_lt_mul_of_pos_right l hg]

-- The first shift replaces y/p by h/p. The distinguished case h = 0
-- is excluded. Comparing h with p then avoids iterating the recurrence:
-- the outer cases violate the digit bounds, while equality is branch two.
set_option maxHeartbeats 1200000 in
lemma second_only {s c r t g x y p : ℤ} (hs : 0 < s) (sc : s ≤ c) (cr : c ≤ r)
    (ht : 0 < t) (hg : 0 < g) (xx : x = 2*(s+1)*(c+1)-1)
    (yy : y = (x-1)*r*(c+1)) (pp : p = c*t) (other : p ≠ y)
    (norm : (x*p+t*y)*(x*p-g*y) = p^2+(t+g)*y^2) :
    y = (t+g+2)*p ∧ x+1 = (g+1)*(t+g+2) := by
  have hc : 0 < c := by omega
  have hr : 0 < r := by omega
  have hx : c+1 < x := by nlinarith only [xx,hs,hc]
  have xp : 0 < x := by omega
  have ub : x ≤ 2*(c+1)^2-1 := by nlinarith only [xx,sc,hc]
  have hp : 0 < p := by rw [pp]; positivity
  have hy : 0 < y := by
    rw [yy]
    have : 0 < x-1 := by omega
    positivity
  have hl : c*x*p < t*y := by
    have a : x*c < (x-1)*(c+1) := by linarith only [hx]
    have b : x*c*c < y := by
      linarith only [yy,mul_lt_mul_of_pos_right a hc,
        mul_le_mul_of_nonneg_left cr (show 0 ≤ (x-1)*(c+1) by nlinarith only [hx,hc])]
    rw [pp]
    linarith only [mul_lt_mul_of_pos_right b ht]
  let h := (g+1)*y-x*p
  have hh : h = (g+1)*y-x*p := rfl
  have prod : h*(x*p+(t+1)*y) = y^2-p^2 := by
    rw [hh]
    linear_combination -norm
  obtain ⟨d,e,dp,dy,xd,en,de,rel⟩ := descend hp hh norm
  have ph : 0 < h := by
    rcases lt_trichotomy h 0 with neg | zero | pos
    · exact (small_coeff hc (by omega : c < x) ht pp hy hl neg prod dp dy).elim
    · rw [zero,zero_mul] at prod
      exact (other (by nlinarith only [prod,hp,hy])).elim
    · exact pos
  have pd : 0 < d := by
    apply pos_of_mul_pos_left (b := y) _ hy.le
    linarith only [dy,hp,mul_pos xp ph]
  have lo : (t+1)*h < y := by linarith only [dp,mul_pos pd hp]
  have dx : d < x := by
    apply lt_of_mul_lt_mul_right _ hp.le
    nlinarith only [hh, dp, lo, ph, mul_pos ht ph, mul_pos hg hy]
  have gc : g*c < t := by
    have l : g*y < x*p := by nlinarith only [lo,hh,mul_pos ht ph]
    apply lt_of_mul_lt_mul_right _ hy.le
    linarith only [hl,mul_lt_mul_of_pos_left l hc]
  have tc : 2*c ≤ t := by
    have ct : c ≤ t := by nlinarith only [gc,hg,hc]
    have b : (2*c-t)*(t+1) < c := by
      apply lt_of_mul_lt_mul_right _ hy.le
      have z : (2*t+1)*y < (t+1)*(x*p) := by
        linarith only [lo,congrArg (fun v => (t+1)*v) hh,
          mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ (t+1)*y by positivity)]
      linarith only [mul_lt_mul_of_pos_left z hc,mul_lt_mul_of_pos_left hl (show 0 < t+1 by omega)]
    by_contra! bad
    nlinarith only [bad,ct,b,hc]
  have nn : (d*p-(g+1)*h)*(d*p+(t+1)*h) = p^2-h^2 := by
    rw [dp]
    linear_combination h*hh - prod
  rcases lt_trichotomy h p with small | eq | big
  · have pos : 0 < d*p-(g+1)*h := by
      apply pos_of_mul_pos_left (b := d*p+(t+1)*h) _ (by positivity)
      rw [nn]
      nlinarith only [small,hp,ph]
    by_cases one : d = 1
    · rw [one] at xd dp
      have eq : (x-(g+1))*(x-(t+1)) = 0 := by linear_combination xd
      rcases mul_eq_zero.mp eq with l | r'
      · rw [sub_eq_zero.mp l] at hh
        exfalso
        linarith only [hh,congrArg (fun v => (g+1)*v) dp,
          mul_pos ph (show 0 < t+g+t*g by positivity)]
      · exact (next_one hs hc hg ht xx yy pp hh (sub_eq_zero.mp r') dp).elim
    have hd : 1 < d := by omega
    have lt : d*e < g+1 := by
      have a : 0 < (g+1-d*e)*h := by
        rw [rel]
        exact mul_pos (by nlinarith only [hd]) pos
      exact sub_pos.mp (pos_of_mul_pos_left a ph.le)
    exact (small_next hc hg gc ub hd en de lt).elim
  · have a : d*p-(g+1)*h = 0 := by
      apply (mul_eq_zero.mp (nn.trans (by rw [eq]; ring))).resolve_right (by positivity)
    rw [eq] at a dp hh
    have b : d = g+1 := mul_right_cancel₀ hp.ne' (sub_eq_zero.mp a)
    rw [b] at dp
    have u : y = (t+g+2)*p := by linarith only [dp]
    refine ⟨u, mul_right_cancel₀ hp.ne' ?_⟩
    rw [u] at hh
    linear_combination hh
  · have gd : g+1 < d := by
      by_contra! bad
      have a : d*p-g*h ≤ p := by
        nlinarith only [mul_le_mul_of_nonneg_right bad hp.le,mul_lt_mul_of_pos_left big hg]
      have b : (d*p-g*h)*(d*p+t*h) = p^2+(t+g)*h^2 := by linear_combination nn
      have l : d*p+t*h ≤ p+(t+g)*h := by linarith only [a]
      linarith only [b,mul_le_mul_of_nonneg_right a (show 0 ≤ d*p+t*h by positivity),
        mul_le_mul_of_nonneg_left l hp.le,
        mul_lt_mul_of_pos_left big (show 0 < (t+g)*h by positivity)]
    exact (large_next hc hg tc ub gd dx en xd de).elim

-- On the second branch z = g+1. Its two digit equations leave
-- a positive integer discrepancy a with a*c = l*s.
set_option maxHeartbeats 800000 in
lemma discrepancy {s c r t g x : ℤ} (hs : 0 < s) (sc : s ≤ c) (cr : c ≤ r)
    (hg : 0 < g) (xx : x = 2*(s+1)*(c+1)-1)
    (f : (x-1)*r*(c+1) = (t+g+2)*(c*t))
    (b : x+1 = (g+1)*(t+g+2)) :
    c = s ∧ ∃ a : ℤ, (a = 1 ∨ a = 2) ∧
      g*(g+3) = a*(s+2) ∧ r*(g+1)^2 = (s+1)*(2*s-a) := by
  let H := g*(g+3)
  let U := (s+1)*c+s
  let a := H+r*(g+1)^2-2*(s+1)*c
  let l := H-a-a*c
  have hc : 0 < c := by omega
  have hr : 0 < r := by omega
  have hH : 0 < H := by dsimp [H]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have u : 2*U = x-1 := by dsimp [U]; linarith
  have tv : (g+1)*t = 2*U-H := by dsimp [H]; linarith
  have eq : U*r*(g+1)^2 = (s+1)*c*(2*U-H) := by
    apply mul_left_cancel₀ (show 2*(c+1) ≠ 0 by positivity)
    linear_combination (g+1)^2*f + r*(g+1)^2*(c+1)*u -
      c*t*(g+1)*b + c*t*(g+1)*xx + 2*(s+1)*c*(c+1)*tv
  have au : a*U = s*H := by
    dsimp [a,U] at *
    linear_combination eq
  have ha : 0 < a := pos_of_mul_pos_left (au.symm ▸ mul_pos hs hH) hU.le
  have ac : a*c = l*s := by
    dsimp [l]
    dsimp [U] at au
    linear_combination au
  have al : a ≤ l := by
    apply le_of_mul_le_mul_right _ hs
    rw [← ac]
    exact mul_le_mul_of_nonneg_left sc ha.le
  have hv : H = a+l*(s+1) := by
    have h : l = H-a-a*c := rfl
    linarith
  have rv : r*(g+1)^2 = (2*c-l)*(s+1) := by
    have h : a = H+r*(g+1)^2-2*(s+1)*c := rfl
    linarith
  have z : (g+1)^2 ≤ 2*s+1 := by
    by_contra! bad
    have lo : 2*s+2 ≤ (g+1)^2 := by omega
    have hl : 0 < l := by omega
    linarith only [rv,mul_pos hl (show 0 < s+1 by omega),
      mul_le_mul cr lo (show 0 ≤ 2*s+2 by omega) hr.le]
  have gl : g ≤ s := by nlinarith only [z, sq_nonneg g]
  have hi : H ≤ 3*s := by dsimp [H]; linarith only [z,gl]
  have ll : l ≤ 2 := by
    by_contra! bad
    have lo : 3 ≤ l := by omega
    linarith only [hi,hv,ha,mul_le_mul_of_nonneg_right lo (show 0 ≤ s+1 by omega)]
  have ae : a = l := by
    by_contra bad
    have l2 : l = 2 := by omega
    have a1 : a = 1 := by omega
    rw [a1,l2] at hv
    dsimp [H] at hv
    rcases Int.even_or_odd g with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] at hv <;> ring_nf at hv <;> omega
  have cs : c = s := by rw [← ae] at ac; exact mul_left_cancel₀ ha.ne' ac
  refine ⟨cs,a,by omega,?_,?_⟩
  · rw [← ae] at hv
    exact hv.trans (by ring)
  · rw [← ae,cs] at rv
    exact rv.trans (by ring)

set_option maxHeartbeats 1200000 in
lemma two_words {s r t g a : ℤ} (hs : 0 < s) (sr : s ≤ r)
    (hg : 0 < g) (aa : a = 1 ∨ a = 2)
    (h : g*(g+3) = a*(s+2)) (v : r*(g+1)^2 = (s+1)*(2*s-a))
    (b : 2*(s+1)^2 = (g+1)*(t+g+2)) :
    (s = 8 ∧ r = 15 ∧ t = 50) ∨ (s = 33 ∧ r = 34 ∧ t = 280) := by
  rcases aa with h1 | h2
  · subst a
    have e : s+1+3 = (g+1)*(g+2) := by linarith
    have dv : g+1 ∣ 18 := by
      refine ⟨t+g+2-2*(s+1-3)*(g+2), ?_⟩
      linear_combination b - 2*(s+1-3)*e
    have gl := Int.le_of_dvd (by decide : (0:ℤ) < 18) dv
    have upper : g ≤ 17 := by omega
    have sa : s = g*(g+3)-2 := by omega
    rw [sa] at hs sr v b ⊢
    interval_cases g <;> norm_num at dv <;> norm_num at v b ⊢ <;> omega
  · subst a
    have e : 2*(s+1)+4 = (g+1)*(g+2) := by linarith
    have dv : g+1 ∣ 16 := by
      refine ⟨2*(t+g+2)-(2*(s+1)-4)*(g+2), ?_⟩
      linear_combination 2*b - (2*(s+1)-4)*e
    have gl := Int.le_of_dvd (by decide : (0:ℤ) < 16) dv
    have upper : g ≤ 15 := by omega
    have sa : s = g*(g+3)/2-2 := by omega
    rw [sa] at hs sr v b ⊢
    interval_cases g <;> norm_num at dv <;> norm_num at v b ⊢ <;> omega

lemma to_norm {A B C D M c x y g t : ℤ} (mp : 0 < M)
    (det : A*D-B*C = M*c) (sum : A*D+B*C = M*(c*x+y))
    (mul : 2*B*D = M*y)
    (tel : (t+g)*((A*D+B*C)*t+2*B*D) = 2*A*C*t^2) :
    (x*(c*t)+t*y)*(x*(c*t)-g*y) = (c*t)^2+(t+g)*y^2 := by
  have eq : ((A*D+B*C)*t)*((A*D+B*C)*t-(t+g)*(2*B*D)) =
      ((A*D-B*C)*t)^2+(t+g)*(2*B*D)^2 := by
    linear_combination -(2*B*D)*tel
  rw [sum,mul,det] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 mp.ne')
  linear_combination eq

-- For each surviving word, the reduced denominator of k/a² exceeds s².
lemma exceptional {a s c r t k : ℤ} (ha : 0 < a) (as' : a ≤ s)
    (cs : c = s)
    (words : (s = 8 ∧ r = 15 ∧ t = 50) ∨ (s = 33 ∧ r = 34 ∧ t = 280))
    (rad : k*(s*((c+1)*r+c))*(s*((c+1)*r+c)*t+2*(s*(c+1)*r)) =
      (a*((s*c+c+s)*r+(s+1)*c))*
      ((a*((s*c+c+s)*r+(s+1)*c))*t+2*(a*(s*c+c+s)*r))) : False := by
  subst c
  rcases words with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h : 182*k = 225*a^2 := by linarith only [rad]
    have dv : (182:ℤ) ∣ a^2 := by
      have cop : IsCoprime (182:ℤ) 225 := ⟨68,-55,by decide⟩
      exact cop.dvd_of_dvd_mul_left ⟨k, h.symm⟩
    have := Int.le_of_dvd (by positivity) dv
    nlinarith
  · have h : 47724*k = 50575*a^2 := by linarith only [rad]
    have dv : (47724:ℤ) ∣ a^2 := by
      have cop : IsCoprime (47724:ℤ) 50575 := ⟨23824,-22481,by decide⟩
      exact cop.dvd_of_dvd_mul_left ⟨k, h.symm⟩
    have := Int.le_of_dvd (by positivity) dv
    nlinarith

set_option maxHeartbeats 800000 in
lemma four {a s c r t q k A B C D : ℤ} (ha : 0 < a) (as' : a ≤ s)
    (sc : s ≤ c) (cr : c ≤ r) (rt : r ≤ t) (tq : t < q)
    (aa : A = a*((s*c+c+s)*r+(s+1)*c))
    (bb : B = a*(s*c+c+s)*r)
    (cc : C = s*((c+1)*r+c)) (dd : D = s*(c+1)*r)
    (other : |A*D-B*C| * t ≠ 2*B*D)
    (tel : q*((A*D+B*C)*t+2*B*D) = 2*A*C*t^2)
    (rad : k*C*(C*t+2*D) = A*(A*t+2*B)) : False := by
  let M := a*s*r
  let x := 2*(s+1)*(c+1)-1
  let y := (x-1)*r*(c+1)
  let g := q-t
  have hs : 0 < s := by omega
  have hc : 0 < c := by omega
  have hr : 0 < r := by omega
  have ht : 0 < t := by omega
  have hg : 0 < g := sub_pos.mpr tq
  have mp : 0 < M := by dsimp [M]; positivity
  have det : A*D-B*C = M*c := by rw [aa,bb,cc,dd]; dsimp [M]; ring
  have sum : A*D+B*C = M*(c*x+y) := by rw [aa,bb,cc,dd]; dsimp [M,x,y]; ring
  have mul : 2*B*D = M*y := by rw [bb,dd]; dsimp [M,x,y]; ring
  have ne : c*t ≠ y := by
    intro eq
    apply other
    rw [det, abs_of_pos (mul_pos mp hc), mul, mul_assoc, eq]
  have norm := to_norm (g := g) (t := t) mp det sum mul (by
    rw [show t+g = q by dsimp [g]; omega]
    exact tel)
  obtain ⟨f,b⟩ := second_only hs sc cr ht hg (x := x) rfl (y := y) rfl rfl ne norm
  obtain ⟨cs,i,ii,hi,ri⟩ := discrepancy hs sc cr hg (x := x) rfl f b
  have eq : 2*(s+1)^2 = (g+1)*(t+g+2) := by
    rw [← b]
    dsimp [x]
    rw [cs]
    ring
  have words := two_words hs (sc.trans cr) hg ii hi ri eq
  rw [aa,bb,cc,dd] at rad
  exact exceptional ha as' cs words rad

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a233592_R1.H2 := by
  intro odd even m d n w A B C D hd du hn
  by_cases fourN : n = 4
  · subst n
    intro _ word init upd E G H δ W _ _ de t q other dw last tq rad _
    have eq : E*t = W-G := Int.mul_ediv_cancel' de
    have tel : q*(E*t+G) = H*t^2 := by
      rw [eq,sub_add_cancel]
      exact Int.ediv_mul_cancel dw
    obtain ⟨a0,b0,c0,d0⟩ := init
    obtain ⟨a1,b1,c1,d1⟩ := upd 0 (by decide)
    obtain ⟨a2,b2,c2,d2⟩ := upd 1 (by decide)
    obtain ⟨a3,b3,c3,d3⟩ := upd 2 (by decide)
    obtain ⟨a4,b4,c4,d4⟩ := upd 3 (by decide)
    norm_num only [Nat.reduceAdd] at a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4
    exfalso
    refine four (a := w 0) (s := w 1) (c := w 2) (r := w 3)
      (A := A 4) (B := B 4) (C := C 4) (D := D 4)
      (word 0 (by decide)).1 ((word 0 (by decide)).2 (by decide))
      ((word 1 (by decide)).2 (by decide)) ((word 2 (by decide)).2 (by decide))
      last tq ?_ ?_ ?_ ?_ other tel rad
    · rw [a4,a3,b3,a2,b2,a1,b1,a0,b0]; ring
    · rw [b4,a3,a2,b2,a1,b1,a0,b0]; ring
    · rw [c4,c3,d3,c2,d2,c1,d1,c0,d0]; ring
    · rw [d4,c3,c2,d2,c1,d1,c0,d0]; ring
  rcases Nat.even_or_odd n with h | h
  · exact even m d n w A B C D hd du (by obtain ⟨j,hj⟩ := h; omega) h
  · exact odd m d n w A B C D hd du (by omega) h

end OMA.R_oeis_a233592_R1_H2_R1
