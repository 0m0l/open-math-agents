import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1

-- Credit: @HelpfulEngineer. Source: https://oeis.org/A376338

-- Two successive coefficients modulo p and p² eliminate the small residues.
private theorem smallResidues (p n u R : ℤ) (hp : 1000000000000 < p)
    (hn : 8 ≤ n) (hn' : n ≤ 20) (hu : 90000*u^2 ≤ p) (hr : 16*R^2 < p)
    (dv : p^2 ∣ (R+p*(n^2+u+n*p))*(R+p*(n^2+u+n*p)-(u+n*p)) -
      3*(R+p*(n^2+u+n*p))+(u+n*p)) : False := by
  let C := R*(R-u)-3*R+u
  let D := (n^2+u)*(2*R-u-3)+n*(1-R)
  have pd : p^2 ∣ C+p*D := by
    obtain ⟨k,hk⟩ := dv
    refine ⟨k-(n*(2*R-u-3)+(n^2+u+n*p)*(n^2+u+n*p-n)),?_⟩
    unfold C D
    linear_combination hk
  have pc : p ∣ C := by
    have a : p ∣ C+p*D := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) pd
    exact (dvd_add_left (dvd_mul_right p D)).mp a
  have ac : |C| < p := by
    unfold C
    rw [abs_lt]
    constructor <;> nlinarith only [hp,hu,hr,sq_nonneg (R+u),sq_nonneg (R-u),
      sq_nonneg (R-2),sq_nonneg (R+2),sq_nonneg (u+1),sq_nonneg (u-1)]
  have z : C = 0 := by
    by_contra h
    have dd : p ∣ |C| := by rcases abs_choice C with a|a <;> rw [a] <;> simp [pc]
    exact (not_le.mpr ac) (Int.le_of_dvd (abs_pos.mpr h) dd)
  rw [z,zero_add,sq] at pd
  have dd : p ∣ D := (mul_dvd_mul_iff_left (show p ≠ 0 by omega)).mp pd
  have eq : (R-1)*(R-u-2) = 2 := by unfold C at z; linear_combination z
  have small : |R-1| ≤ 2 := by
    have a : |R-1| ∣ 2 := by
      rw [← eq,← abs_of_pos (show 0 < (R-1)*(R-u-2) by omega),abs_mul]
      exact dvd_mul_right _ _
    exact Int.le_of_dvd (by decide) a
  have n2 : 64 ≤ n^2 ∧ n^2 ≤ 400 := by
    constructor <;> nlinarith
  rw [abs_le] at small
  have nz : D ≠ 0 ∧ -2000 < D ∧ D < 2000 := by
    unfold D
    have r1 : -1 ≤ R := by omega
    have r2 : R ≤ 3 := by omega
    interval_cases R <;> norm_num at eq
    all_goals
      have eu : u = 0 ∨ u = -2 := by omega
      rcases eu with eu|eu <;> subst u <;> norm_num <;> omega
  have ad : p ∣ |D| := by rcases abs_choice D with a|a <;> rw [a] <;> simp [dd]
  have := Int.le_of_dvd (abs_pos.mpr nz.1) ad
  have : |D| < p := abs_lt.mpr (by omega)
  omega

set_option maxHeartbeats 8000000 in
private theorem centers (p x b c : ℤ) (hp : 1000000000000 < p) (hx : p < x)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : 2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x))
    (f : x*b^2 = x*c^2 + 2*(p^4+1)) (xl : 7*p ≤ 5*x) (xu : x < 3*p) :
    p < 9000000*(2*x-3*p)^2 ∧
    ∀ n q : ℤ, 1 ≤ q → 8*q ≤ n → n ≤ 20*q →
      (q = 1 ∨ ¬ q ∣ n^4*p^2) → 100000000000*q^4 < p →
      p < 90000*(q*(q*(2*x+b-c-2)-n*p))^2 := by
  have p0 : 0 < p := by omega
  have x0 : 0 < x := by omega
  have p2 : 0 < p^2 := by positivity
  have p3 : 0 < p^3 := by positivity
  have big : 100*p < p^3 := by
    nlinarith only [mul_lt_mul_of_pos_right (show 100 < p by omega) p0,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p2]
  have low : p^3 ≤ 7*(x*b) := by
    apply le_of_mul_le_mul_left _ (show 0 < x-p by omega)
    nlinarith only [e, mul_le_mul_of_nonneg_right (show 2*(x-1) ≤ 7*(x-p) by omega)
      (mul_nonneg x0.le hb),x0,sq_nonneg x]
  have high : x*b ≤ p^3 := by
    apply le_of_mul_le_mul_left _ x0
    nlinarith only [e,mul_le_mul_of_nonneg_right (show x ≤ 2*(x-1) by omega)
      (mul_nonneg x0.le hb),mul_self_le_mul_self x0.le (show x ≤ 3*p by omega),
      mul_lt_mul_of_pos_right (show 100 < p by omega) p2,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p3,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p0,xu,p0]
  let w := b-c
  have w0 : 0 < w := by
    by_contra! a
    unfold w at a
    nlinarith only [f,mul_le_mul_of_nonneg_left (mul_self_le_mul_self hb (show b ≤ c by omega)) x0.le,
      sq_nonneg (p^2)]
  have fw : x*w*(b+c) = 2*(p^4+1) := by unfold w; linear_combination f
  have wl : 5 ≤ w := by
    by_contra! a
    have l : b+c ≤ 2*b := by unfold w at w0; omega
    nlinarith only [fw,mul_le_mul_of_nonneg_left l (mul_nonneg x0.le w0.le),
      mul_le_mul_of_nonneg_right (show w ≤ 4 by omega) (mul_nonneg x0.le hb),high,
      mul_lt_mul_of_pos_right (show 4 < p by omega) p3]
  have wu : w ≤ 15*p := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [fw,mul_le_mul_of_nonneg_right low w0.le,
      mul_nonneg (mul_nonneg x0.le w0.le) hc,
      mul_lt_mul_of_pos_right (show 14 < p by omega) p3,big,p0]
  let S := 2*x+w-2
  let P := x*w
  have sl : 0 < S := by unfold S; omega
  have su : S ≤ 21*p := by unfold S; omega
  have pl : S+3 ≤ P := by
    unfold S P
    nlinarith only [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ w-5 by omega),wl,hx,hp]
  have pu : P ≤ 45*p^2 := by
    unfold P
    nlinarith only [mul_le_mul (show x ≤ 3*p by omega) wu w0.le (by omega),p2]
  let r := P-p*S
  have eq : r*p^3 = P*(P-S)-3*P+S := by
    unfold r P S
    linear_combination -w*e + (x-1)*fw
  have rl : 0 ≤ r := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [eq,mul_le_mul_of_nonneg_left (show 3 ≤ P-S by omega) (show 0 ≤ P by omega),sl]
  have ru : r ≤ 2025*p := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [eq,mul_self_le_mul_self (show 0 ≤ P by omega) pu,
      mul_nonneg (show 0 ≤ P by omega) sl.le,pl,sl]
  have pt : P ≤ 22*p^2 := by
    unfold r at ru
    nlinarith only [ru,mul_le_mul_of_nonneg_left su p0.le,mul_lt_mul_of_pos_right hp p0,p0]
  have rt : r ≤ 500*p := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [eq,mul_self_le_mul_self (show 0 ≤ P by omega) pt,
      mul_nonneg (show 0 ≤ P by omega) sl.le,pl,sl,sq_nonneg (p^2)]
  have all : ∀ n : ℤ, 8 ≤ n → n ≤ 20 → p < 90000*(S-n*p)^2 := by
    intro n hn hn'
    by_contra! bad
    let u := S-n*p
    let R := r-n^2*p
    let M := |u|+521
    have m0 : 0 < M := by unfold M; positivity
    have np : 0 ≤ n*p^2 := mul_nonneg (by omega) p2.le
    have nt : n*p^2 ≤ 20*p^2 := mul_le_mul_of_nonneg_right hn' p2.le
    have ae : P-n*p^2 = p*u+r := by unfold u r; ring
    have bd : -(p*M) ≤ P-S-n*p^2 ∧ P-n*p^2 ≤ p*M := by
      unfold M
      constructor <;> nlinarith only [ae,rl,rt,su,p0,
        mul_le_mul_of_nonneg_left (le_abs_self u) p0.le,
        mul_le_mul_of_nonneg_left (neg_le_abs u) p0.le]
    have re : R*p^3 = (P-S-n*p^2)*P+n*p^2*(P-n*p^2)-3*P+S := by
      unfold R
      linear_combination eq
    have b1 := mul_le_mul_of_nonneg_right bd.1 (show 0 ≤ P by omega)
    have b2 := mul_le_mul_of_nonneg_right (show P-S-n*p^2 ≤ p*M by omega) (show 0 ≤ P by omega)
    have b3 := mul_le_mul_of_nonneg_left (show -(p*M) ≤ P-n*p^2 by omega) np
    have b4 := mul_le_mul_of_nonneg_left bd.2 np
    have b5 := mul_le_mul_of_nonneg_right pt (mul_pos p0 m0).le
    have b6 := mul_le_mul_of_nonneg_right nt (mul_pos p0 m0).le
    have rb : |R| ≤ 42*M+1 := by
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_right _ p3 <;>
        nlinarith only [b1,b2,b3,b4,b5,b6,re,sl,pl,pt,mul_lt_mul_of_pos_right hp p2,p2]
    have rr : 16*R^2 < p := by
      unfold M at rb
      have t := mul_self_le_mul_self (abs_nonneg R) rb
      rw [← sq,sq_abs] at t
      change 90000*u^2 ≤ p at bad
      have a := sq_nonneg (42* |u|-21883)
      rw [sub_sq,mul_pow,sq_abs] at a
      nlinarith only [t,a,bad,hp,sq_abs u]
    apply smallResidues p n u R hp hn hn' bad rr
    rw [show R+p*(n^2+u+n*p) = P by unfold R u r; ring,
        show u+n*p = S by unfold u; ring,← eq]
    exact ⟨r*p, by ring⟩
  constructor
  · let h := 2*x-3*p
    let u := S-9*p
    have far : p < 90000*u^2 := all 9 (by decide) (by decide)
    have he : 2*r = (p+h)*u+3*p*h+6*p+2*h-h^2 := by unfold r P u S h; ring
    by_contra! bad
    change 9000000*h^2 ≤ p at bad
    have hl : 100* |h| ≤ p := by
      nlinarith only [hp,bad,sq_abs h,sq_nonneg (|h|-1)]
    have ub : |u| ≤ 1200+4* |h| := by
      have h1 := le_abs_self h
      have h2 := neg_le_abs h
      have h3 := mul_le_mul_of_nonneg_left h1 p0.le
      have h4 := mul_le_mul_of_nonneg_left h2 p0.le
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_left _ (show 0 < p+h by omega) <;>
        nlinarith only [he,rl,rt,hp,h1,h2,h3,h4,hl,bad,sq_nonneg h,
          mul_nonneg (show 0 ≤ p+100*h by omega) (abs_nonneg h),mul_pos p0 (show 0 < |h|+1 by positivity)]
    have t := mul_self_le_mul_self (abs_nonneg u) ub
    rw [← sq,sq_abs] at t
    nlinarith only [t,bad,far,hp,sq_abs h,sq_nonneg (1200-4* |h|)]
  · intro n q hq hn hn' cop size
    rw [show 2*x+b-c-2 = S by unfold S w; ring]
    rcases cop with one|cop
    · subst q
      simpa using all n (by omega) (by omega)
    by_contra! bad
    let u := q*(q*S-n*p)
    let R := q^2*r-n^2*p
    let M := |u|+521*q^2
    have q0 : 0 < q := by omega
    have q2 : 0 < q^2 := by positivity
    have m0 : 0 < M := by unfold M; positivity
    have np : 0 ≤ n*p^2 := mul_nonneg (by omega) p2.le
    have nt : n*p^2 ≤ 20*q*p^2 := mul_le_mul_of_nonneg_right hn' p2.le
    have ae : q*(q*P-n*p^2) = p*u+q^2*r := by unfold u r; ring
    have bd : -(p*M) ≤ q*(q*P-q*S-n*p^2) ∧ q*(q*P-n*p^2) ≤ p*M := by
      unfold M
      constructor <;> nlinarith only [ae,mul_nonneg q2.le rl,
        mul_le_mul_of_nonneg_left rt q2.le,mul_le_mul_of_nonneg_left su q2.le,
        mul_nonneg p0.le q2.le,mul_le_mul_of_nonneg_left (le_abs_self u) p0.le,
        mul_le_mul_of_nonneg_left (neg_le_abs u) p0.le]
    have re : R*p^3 = q*(q*P-q*S-n*p^2)*P+n*p^2*(q*P-n*p^2)-q^2*(3*P-S) := by
      unfold R
      linear_combination q^2*eq
    have ad : |q*P-n*p^2| *q ≤ p*M := by
      rw [mul_comm,← show |q*(q*P-n*p^2)| = q* |q*P-n*p^2| by rw [abs_mul,abs_of_pos q0],abs_le]
      constructor <;> nlinarith only [bd.1,bd.2,mul_pos q2 sl]
    have mid : |n*p^2*(q*P-n*p^2)| ≤ 20*p^2*(p*M) := by
      rw [abs_mul,abs_of_nonneg np]
      nlinarith only [mul_le_mul_of_nonneg_right nt (abs_nonneg (q*P-n*p^2)),
        mul_le_mul_of_nonneg_left ad p2.le]
    rw [abs_le] at mid
    have b1 := mul_le_mul_of_nonneg_right bd.1 (show 0 ≤ P by omega)
    have t : q*(q*P-q*S-n*p^2) ≤ p*M := by nlinarith only [bd.2,mul_pos q2 sl]
    have b2 := mul_le_mul_of_nonneg_right t (show 0 ≤ P by omega)
    have b5 := mul_le_mul_of_nonneg_right pt (mul_pos p0 m0).le
    have rb : |R| ≤ 42*M+q^2 := by
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_right _ p3 <;>
        nlinarith only [b1,b2,mid.1,mid.2,b5,re,mul_pos q2 sl,
          mul_le_mul_of_nonneg_left pt q2.le,
          mul_le_mul_of_nonneg_left (show S ≤ 3*P by omega) q2.le,
          mul_lt_mul_of_pos_right hp (mul_pos q2 p2),mul_pos q2 p2]
    change 90000*u^2 ≤ p at bad
    have rr : 16*R^2 < p := by
      unfold M at rb
      have z := mul_self_le_mul_self (abs_nonneg R) rb
      rw [← sq,sq_abs] at z
      nlinarith only [z,sq_nonneg (42* |u|-21883*q^2),bad,size,sq_abs u]
    let C := R*(R-u)-3*q^2*R+q^2*u
    have pc : p ∣ C := by
      let L := q^2*S+n^2
      refine ⟨q^4*r*p^2-L*(R-u)-(R+p*L)*(L-q*n)+3*q^2*L-q^3*n, ?_⟩
      unfold C L R u r
      unfold r at eq
      linear_combination -q^4*eq
    have ac : |C| < p := by
      unfold C
      rw [abs_lt]
      constructor <;> nlinarith only [size,bad,rr,sq_nonneg (R+u),sq_nonneg (R-u),
        sq_nonneg (R-2*q^2),sq_nonneg (R+2*q^2),sq_nonneg (u+q^2),sq_nonneg (u-q^2)]
    have z : C = 0 := by
      by_contra h
      have dd : p ∣ |C| := by rcases abs_choice C with a|a <;> rw [a] <;> simp [pc]
      exact (not_le.mpr ac) (Int.le_of_dvd (abs_pos.mpr h) dd)
    apply cop
    refine ⟨-q*r*(R-n^2*p)+R*(q*S-n*p)+3*q*R-q*u, ?_⟩
    unfold C R u at z
    unfold R u
    linear_combination z


-- Recover the smaller root w/2 and work with doubled sum and product.
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1.H3 := by
  intro p x b c hp hx hb hc e f
  constructor
  case right =>
    by_cases l : 7*p ≤ 5*x ∧ x < 3*p
    · have a := centers p x b c hp hx hb hc e f l.1 l.2
      exact ⟨a.1,fun _ _ => a.2⟩
    refine ⟨?_,fun h j => (l ⟨h,j⟩).elim⟩
    push Not at l
    by_cases g : 7*p ≤ 5*x
    · have := l g
      nlinarith only [hp,sq_nonneg (2*x-3*p-1),this]
    · nlinarith only [hp,sq_nonneg (2*x-3*p+1),g]
  by_contra! bad
  let h := 2*p-x
  change 10000*h^4 ≤ p^3 at bad
  have p0 : 0 < p := by omega
  have x0 : 0 < x := by omega
  have p2 : 0 < p^2 := by positivity
  have p3 : 0 < p^3 := by positivity
  have h2 : 100*h^2 < p^2 := by
    by_contra! a
    nlinarith only [bad,mul_self_le_mul_self p2.le a,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p3]
  have bounds : -p < 10*h ∧ 10*h < p := by
    constructor
    · by_contra! a
      nlinarith only [h2,mul_self_le_mul_self p0.le (show p ≤ -(10*h) by omega)]
    · by_contra! a
      nlinarith only [h2,mul_self_le_mul_self p0.le a]
  have xx : 19*p ≤ 10*x ∧ 10*x ≤ 21*p := by unfold h at bounds; omega
  have big : 100*p < p^3 := by
    nlinarith only [mul_lt_mul_of_pos_right (show 100 < p by omega) p0,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p2]
  have low : p^3 ≤ 6*(x*b) := by
    apply le_of_mul_le_mul_left _ p0
    nlinarith only [e, mul_le_mul_of_nonneg_right xx.1 p3.le,
      mul_le_mul_of_nonneg_right (show x-1 ≤ 3*p by omega) (mul_nonneg x0.le hb),
      x0,sq_nonneg x,mul_lt_mul_of_pos_right (show 10 < p by omega) p3,big,p0]
  have high : x*b ≤ p^3 := by
    apply le_of_mul_le_mul_left _ x0
    nlinarith only [e,mul_le_mul_of_nonneg_right (show x ≤ 2*(x-1) by omega)
      (mul_nonneg x0.le hb),mul_self_le_mul_self x0.le (show x ≤ 3*p by omega),
      mul_lt_mul_of_pos_right (show 100 < p by omega) p2,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p3,
      mul_lt_mul_of_pos_right (show 1 < p by omega) p0,xx.2,p0]
  let w := b-c
  have w0 : 0 < w := by
    by_contra! a
    unfold w at a
    nlinarith only [f,mul_le_mul_of_nonneg_left (mul_self_le_mul_self hb (show b ≤ c by omega)) x0.le,
      sq_nonneg (p^2)]
  have fw : x*w*(b+c) = 2*(p^4+1) := by unfold w; linear_combination f
  have wl : 5 ≤ w := by
    by_contra! a
    have l : b+c ≤ 2*b := by unfold w at w0; omega
    nlinarith only [fw,mul_le_mul_of_nonneg_left l (mul_nonneg x0.le w0.le),
      mul_le_mul_of_nonneg_right (show w ≤ 4 by omega) (mul_nonneg x0.le hb),high,
      mul_lt_mul_of_pos_right (show 4 < p by omega) p3]
  have wu : w ≤ 13*p := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [fw,mul_le_mul_of_nonneg_right low w0.le,
      mul_nonneg (mul_nonneg x0.le w0.le) hc,
      mul_lt_mul_of_pos_right (show 12 < p by omega) p3,big,p0]
  let S := 2*x+w-2
  let P := x*w
  have sl : 0 < S := by unfold S; omega
  have su : S ≤ 20*p := by unfold S; omega
  have pl : S+3 ≤ P := by
    unfold S P
    nlinarith only [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ w-5 by omega),wl,hx,hp]
  have pu : P ≤ 40*p^2 := by
    unfold P
    nlinarith only [mul_le_mul (show x ≤ 3*p by omega) wu w0.le (by omega),p2]
  let r := P-p*S
  have eq : r*p^3 = P*(P-S)-3*P+S := by
    unfold r P S
    linear_combination -w*e + (x-1)*fw
  have rl : 0 ≤ r := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [eq,mul_le_mul_of_nonneg_left (show 3 ≤ P-S by omega) (show 0 ≤ P by omega),sl]
  have ru : r ≤ 1600*p := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [eq,mul_self_le_mul_self (show 0 ≤ P by omega) pu,
      mul_nonneg (show 0 ≤ P by omega) sl.le,pl,sl]
  let u := S-8*p
  have ur : r = (p-h)*u+4*p-2*h-2*h^2 := by unfold r P u S h; ring
  have ul : -10 ≤ u := by
    by_contra! a
    nlinarith only [ur,rl,bounds.1,bounds.2,p0,sq_nonneg h,
      mul_le_mul_of_nonneg_left a.le (show 0 ≤ p-h by omega)]
  let M := u+1600
  have ml : 1590 ≤ M := by unfold M; omega
  have mu : M*p ≤ 3600*p+3*h^2 := by
    unfold M
    nlinarith only [ur,ru,bounds.1,bounds.2,p0,sq_nonneg h,
      mul_nonneg (show 0 ≤ p-10*h by omega) (show 0 ≤ u+10 by omega)]
  have ms : 10*M^2 < p := by
    apply lt_of_mul_lt_mul_right _ p2.le
    nlinarith only [mul_self_le_mul_self (mul_nonneg (show 0 ≤ M by omega) p0.le) mu,
      sq_nonneg (3600*p-3*h^2),bad,mul_lt_mul_of_pos_right hp p2]
  -- The leading term of r is 64p. Bound the next integer coefficient v.
  have pbase : P = 8*p^2+u*p+r := by unfold u r; ring
  have rmin : 63*p ≤ r := by
    apply le_of_mul_le_mul_right _ p3
    have a : 8*p^2-30*p ≤ P-S := by
      nlinarith only [pbase,rl,su,mul_le_mul_of_nonneg_right ul p0.le]
    have l : 0 ≤ 8*p^2-30*p := by nlinarith only [mul_lt_mul_of_pos_right hp p0,p0]
    nlinarith only [eq,mul_le_mul (show 8*p^2-30*p ≤ P by omega) a l (show 0 ≤ P by omega),
      pu,sl,mul_lt_mul_of_pos_right hp p3,p3,p2]
  let A := P-8*p^2
  let B := P-S-8*p^2
  let v := r-64*p
  have al : (u+43)*p ≤ B := by unfold B; nlinarith only [pbase,rmin,su]
  have ba : B ≤ A := by unfold A B; omega
  have au : A ≤ M*p := by unfold A M; nlinarith only [pbase,ru]
  have bl : 0 ≤ B := le_trans (mul_nonneg (by omega) p0.le) al
  have ve : v*p^3 = 8*p^2*(A+B)+A*B-3*P+S := by
    unfold v A B
    linear_combination eq
  have vl : 16*(u+43)-1 ≤ v := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [ve,mul_le_mul_of_nonneg_left al p2.le,
      mul_le_mul_of_nonneg_left ba p2.le,mul_nonneg (bl.trans ba) bl,pu,sl,
      mul_lt_mul_of_pos_right hp p2,p2]
  have vu : v ≤ 48*M := by
    apply le_of_mul_le_mul_right _ p3
    nlinarith only [ve,mul_le_mul_of_nonneg_left au p2.le,
      mul_le_mul_of_nonneg_left ba p2.le,mul_le_mul_of_nonneg_left au (bl.trans ba),
      mul_le_mul_of_nonneg_right ba (bl.trans ba),pl,sl,
      mul_le_mul_of_nonneg_right (show A ≤ 32*p^2 by unfold A; omega)
        (mul_nonneg (show 0 ≤ M by omega) p0.le)]
  -- The exact remainder is positive but less than p³.
  have remn : (v-16*(u+60))*p^3 = 8*p^2*(2*v-u)+A*B-3*P+S := by
    unfold v u A B r
    unfold r at eq
    linear_combination eq
  have pos : 0 < v-16*(u+60) := by
    apply pos_of_mul_pos_left _ p3.le
    nlinarith only [remn,mul_le_mul_of_nonneg_left (show 100 ≤ 2*v-u by omega) p2.le,
      mul_nonneg (bl.trans ba) bl,pu,sl,p2]
  have top : 8*(2*v-u)+M^2 < p := by
    unfold M at ml ⊢ ms vu
    nlinarith only [ms,vu,ml,sq_nonneg (u+600)]
  nlinarith only [remn,mul_lt_mul_of_pos_right top p2,
    mul_le_mul_of_nonneg_right (show 1 ≤ v-16*(u+60) by omega) p3.le,
    mul_le_mul au (ba.trans au) bl (mul_nonneg (show 0 ≤ M by omega) p0.le),pl,sl]

