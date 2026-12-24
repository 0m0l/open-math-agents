import OMAReductions.R_oeis_a254661_R3
import Mathlib

-- Reduction oeis-a254661.R3.H3.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A254661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285451
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350870

/-!
# Coefficient 3 via a directed system of isometries

Let N = 6n+1 and consider x²+3y²+18z²=N. Suppose N is a nonzero
square modulo 7 and that no representation has the required sign.
The local hypothesis says that every point is close to one of nine
directions, up to signs, modulo 7^5. It also asserts that closeness
improves by one digit for each direction.

The directions need not be individually fixed. From each one we use
two norm-preserving maps of denominator 7 to other directions on the
list. The extra digit keeps both images integral and close to their
target directions. The two resulting linear equations are independent
modulo 7 in the transverse coordinates. Simultaneous induction now
forces arbitrary divisibility by 7. Hence the point lies exactly on
one of the nine lines.

All nine directions are primitive and have norm at most 104459062.
Squarefreeness and the lower bound supplied by the parent exclude them.
H2 concerns the other residue classes.
-/

namespace OMA.R_oeis_a254661_R3_H3_R1

open OMA.R_oeis_a254661_R3

/-- The local step. Nearness is stated using two integral minors.
The second clause needs to lift just one power of seven. -/
def H1 : Prop :=
  ∀ N : ℤ, N%3=1 → N%7 ∈ ([1,2,4] : List ℤ) → (¬∃ u v w : ℤ, u^2+3*v^2+18*w^2=N ∧ u%3=1 ∧ 0 < u+3*v) →
  let L : List (ℤ × ℤ × ℤ) := [(1,0,0),(1,0,4),(2,0,2409),(2,0,1),(5546,1764,1891),(1010,252,2395),(6194,1476,1819),(6194,2064,1721),(10,3,3)]
  let near := fun (d : ℤ × ℤ × ℤ) (t x y z : ℤ) =>
    t ∣ d.1*y-d.2.1*x ∧ t ∣ d.1*z-d.2.2*x
  ∀ x y z : ℤ, x^2+3*y^2+18*z^2=N →
    (∃ d ∈ L, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ near d 16807 x v w) ∧
    (∀ d ∈ L, near d 16807 x y z → near d 117649 x y z)

/-- The coefficient-three question off the nonzero squares modulo 7. -/
def H2 : Prop :=
  ∀ n : ℕ, 10^9 < n → Squarefree (6*n+1) →
    (6*(n:ℤ)+1)%7 ∉ ([1,2,4] : List ℤ) →
    ∃ t j k : ℕ, n=t*(t+1)/2+3*j^2+k*(3*k+1)/2

theorem all_pow (p y : ℤ) (hp : 1 < p)
    (h : ∀ k : ℕ, p^k ∣ y) : y=0 := by
  by_contra ne
  have pos := Int.natAbs_pos.mpr ne
  have d := Int.natAbs_dvd_natAbs.mpr (h y.natAbs)
  rw [Int.natAbs_pow] at d
  exact (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ p.natAbs) y.natAbs)).not_ge (Nat.le_of_dvd pos d)


set_option maxHeartbeats 1000000 in
theorem edge {N a b c u v w m x y z : ℤ} (A B C D E F G H I : ℤ)
    (cp : IsCoprime a 117649)
    (row : A*a+B*b+C*c=7*u ∧ D*a+E*b+F*c=7*v ∧ G*a+H*b+I*c=7*w)
    (iso : A^2+3*D^2+18*G^2=49 ∧ B^2+3*E^2+18*H^2=147 ∧
      C^2+3*F^2+18*I^2=882 ∧ A*B+3*D*E+18*G*H=0 ∧
      A*C+3*D*F+18*G*I=0 ∧ B*C+3*E*F+18*H*I=0)
    (ih : ∀ X Y Z : ℤ, X^2+3*Y^2+18*Z^2=N →
      16807 ∣ u*Y-v*X ∧ 16807 ∣ u*Z-w*X → m ∣ u*Y-v*X ∧ m ∣ u*Z-w*X)
    (en : x^2+3*y^2+18*z^2=N)
    (h : 117649 ∣ a*y-b*x ∧ 117649 ∣ a*z-c*x) :
    7*m ∣ (u*E-v*B)*(a*y-b*x)+(u*F-v*C)*(a*z-c*x) := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h
  have cp7 : IsCoprime a 7 := cp.of_isCoprime_of_dvd_right (by decide)
  have cp5 : IsCoprime a 16807 := cp.of_isCoprime_of_dvd_right (by decide)
  have r (R S T t : ℤ) (e : R*a+S*b+T*c=7*t) :
      ∃ X, 7*X=R*x+S*y+T*z ∧ a*X=t*x+16807*(S*j+T*k) := by
    have val : a*(R*x+S*y+T*z)=7*(t*x+16807*(S*j+T*k)) := by
      linear_combination x*e+S*hj+T*hk
    have d : (7:ℤ) ∣ R*x+S*y+T*z :=
      cp7.symm.dvd_of_dvd_mul_left ⟨_,val⟩
    obtain ⟨X,hX⟩ := d
    refine ⟨X,hX.symm,?_⟩
    rw [hX,mul_left_comm] at val
    exact mul_left_cancel₀ (by decide : (7:ℤ)≠0) val
  obtain ⟨X,hX,tX⟩ := r _ _ _ _ row.1
  obtain ⟨Y,hY,tY⟩ := r _ _ _ _ row.2.1
  obtain ⟨Z,hZ,tZ⟩ := r _ _ _ _ row.2.2
  have eq : X^2+3*Y^2+18*Z^2=N := by
    apply mul_left_cancel₀ (by decide : (49:ℤ)≠0)
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := iso
    calc
      _ = (7*X)^2+3*(7*Y)^2+18*(7*Z)^2 := by ring
      _ = _ := by
        rw [hX,hY,hZ]
        linear_combination x^2*a1+y^2*a2+z^2*a3+2*x*y*a4+2*x*z*a5+2*y*z*a6+49*en
  have close : 16807 ∣ u*Y-v*X ∧ 16807 ∣ u*Z-w*X := by
    constructor
    · apply cp5.symm.dvd_of_dvd_mul_left
      refine ⟨u*(E*j+F*k)-v*(B*j+C*k),?_⟩
      linear_combination u*tY-v*tX
    · apply cp5.symm.dvd_of_dvd_mul_left
      refine ⟨u*(H*j+I*k)-w*(B*j+C*k),?_⟩
      linear_combination u*tZ-w*tX
  obtain ⟨l,hl⟩ := (ih X Y Z eq close).1
  refine ⟨a*l,?_⟩
  linear_combination -a*u*hY+a*v*hX + 7*a*hl - x*u*row.2.1 + x*v*row.1

private theorem independent {i : ℕ} {U V : ℤ} (r s t u : ℤ)
    (cop : IsCoprime (7:ℤ) (r*u-s*t))
    (a : 7*(7:ℤ)^i ∣ r*U+s*V)
    (b : 7*(7:ℤ)^i ∣ t*U+u*V) :
    (7:ℤ)^(i+1) ∣ U ∧ (7:ℤ)^(i+1) ∣ V := by
  have k := cop.pow_left (m:=i+1)
  constructor
  · apply k.dvd_of_dvd_mul_left
    rw [pow_succ',show (r*u-s*t)*U=u*(r*U+s*V)-s*(t*U+u*V) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  · apply k.dvd_of_dvd_mul_left
    rw [pow_succ',show (r*u-s*t)*V=r*(t*U+u*V)-t*(r*U+s*V) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _)

/- Propagate both transverse congruences simultaneously along the nine directions.
Each pair of outgoing edges has independent transverse rows modulo seven. -/
set_option maxHeartbeats 9000000 in
private theorem fixed {N : ℤ} (local_data : H1) (r : N%3=1)
    (split : N%7 ∈ ([1,2,4] : List ℤ)) (bad : ¬∃ u v w : ℤ, u^2+3*v^2+18*w^2=N ∧ u%3=1 ∧ 0 < u+3*v) :
    let L : List (ℤ × ℤ × ℤ) := [(1,0,0),(1,0,4),(2,0,2409),(2,0,1),(5546,1764,1891),(1010,252,2395),(6194,1476,1819),(6194,2064,1721),(10,3,3)]
    ∀ d ∈ L, ∀ x y z : ℤ, x^2+3*y^2+18*z^2=N →
    16807 ∣ d.1*y-d.2.1*x ∧ 16807 ∣ d.1*z-d.2.2*x →
    d.1*y-d.2.1*x=0 ∧ d.1*z-d.2.2*x=0 := by
  intro L
  have lifts (i : ℕ) : ∀ d ∈ L, ∀ x y z : ℤ, x^2+3*y^2+18*z^2=N →
      16807 ∣ d.1*y-d.2.1*x ∧ 16807 ∣ d.1*z-d.2.2*x →
      (7:ℤ)^i ∣ d.1*y-d.2.1*x ∧ (7:ℤ)^i ∣ d.1*z-d.2.2*x := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro d hd x y z e h
      have g := (local_data N r split bad x y z e).2 d hd h
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · refine independent 5 12 5 (-12) (by decide +kernel) ?_ ?_
        · exact edge (a:=1) (b:=0) (c:=0) (u:=1) (v:=0) (w:=0) 7 0 0 0 5 12 0 (-2) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (1,0,0) (by decide)) e g
        · exact edge (a:=1) (b:=0) (c:=0) (u:=1) (v:=0) (w:=0) 7 0 0 0 5 (-12) 0 2 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (1,0,0) (by decide)) e g
      · refine independent (-67) 6 67 6 (by decide +kernel) ?_ ?_
        · exact edge (a:=1) (b:=0) (c:=4) (u:=10) (v:=3) (w:=3) (-2) 9 18 (-3) (-4) 6 1 (-1) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (10,3,3) (by decide)) e g
        · exact edge (a:=1) (b:=0) (c:=4) (u:=10) (v:=3) (w:=3) (-2) (-9) 18 (-3) 4 6 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (10,3,3) (by decide)) e g
      · refine independent (-43352) 12 43352 12 (by decide +kernel) ?_ ?_
        · exact edge (a:=2) (b:=0) (c:=2409) (u:=6194) (v:=2064) (w:=1721) (-2) 9 18 (-3) (-4) 6 1 (-1) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (6194,2064,1721) (by decide)) e g
        · exact edge (a:=2) (b:=0) (c:=2409) (u:=6194) (v:=2064) (w:=1721) (-2) (-9) 18 (-3) 4 6 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (6194,2064,1721) (by decide)) e g
      · refine independent 8 (-12) (-8) (-12) (by decide +kernel) ?_ ?_
        · exact edge (a:=2) (b:=0) (c:=1) (u:=2) (v:=0) (w:=1) (-2) 9 18 3 4 (-6) 1 (-1) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (2,0,1) (by decide)) e g
        · exact edge (a:=2) (b:=0) (c:=1) (u:=2) (v:=0) (w:=1) (-2) (-9) 18 3 (-4) (-6) 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (2,0,1) (by decide)) e g
      · refine independent 6308 (-65028) 6308 1524 (by decide +kernel) ?_ ?_
        · exact edge (a:=5546) (b:=1764) (c:=1891) (u:=5546) (v:=1764) (w:=1891) (-2) 9 18 3 4 (-6) 1 (-1) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (5546,1764,1891) (by decide)) e g
        · exact edge (a:=5546) (b:=1764) (c:=1891) (u:=1010) (v:=252) (w:=2395) (-2) (-9) 18 (-3) 4 6 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (1010,252,2395) (by decide)) e g
      · refine independent (-38060) 10596 38060 1524 (by decide +kernel) ?_ ?_
        · exact edge (a:=1010) (b:=252) (c:=2395) (u:=6194) (v:=1476) (w:=1819) (-2) 9 18 (-3) (-4) 6 1 (-1) 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (6194,1476,1819) (by decide)) e g
        · exact edge (a:=1010) (b:=252) (c:=2395) (u:=5546) (v:=1764) (w:=1891) (-2) (-9) 18 (-3) 4 6 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (5546,1764,1891) (by decide)) e g
      · refine independent (-30970) 74328 (-1772) (-10596) (by decide +kernel) ?_ ?_
        · exact edge (a:=6194) (b:=1476) (c:=1819) (u:=6194) (v:=2064) (w:=1721) 7 0 0 0 (-5) 12 0 2 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (6194,2064,1721) (by decide)) e g
        · exact edge (a:=6194) (b:=1476) (c:=1819) (u:=1010) (v:=252) (w:=2395) (-2) (-9) 18 3 (-4) (-6) 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (1010,252,2395) (by decide)) e g
      · refine independent (-30970) 74328 (-8) (-12) (by decide +kernel) ?_ ?_
        · exact edge (a:=6194) (b:=2064) (c:=1721) (u:=6194) (v:=1476) (w:=1819) 7 0 0 0 (-5) 12 0 2 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (6194,1476,1819) (by decide)) e g
        · exact edge (a:=6194) (b:=2064) (c:=1721) (u:=2) (v:=0) (w:=2409) (-2) (-9) 18 3 (-4) (-6) 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (2,0,2409) (by decide)) e g
      · refine independent (-50) 120 (-4) (-6) (by decide +kernel) ?_ ?_
        · exact edge (a:=10) (b:=3) (c:=3) (u:=10) (v:=3) (w:=3) 7 0 0 0 (-5) 12 0 2 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (10,3,3) (by decide)) e g
        · exact edge (a:=10) (b:=3) (c:=3) (u:=1) (v:=0) (w:=4) (-2) (-9) 18 3 (-4) (-6) 1 1 5
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (ih (1,0,4) (by decide)) e g
  intro d hd x y z e h
  exact ⟨all_pow 7 _ (by decide) fun i => (lifts i d hd x y z e h).1,
    all_pow 7 _ (by decide) fun i => (lifts i d hd x y z e h).2⟩
private theorem impossible {n : ℕ} (lo : 10^9 < n) (free : Squarefree (6*n+1))
    (a b c i j k : ℤ) (m : ℕ)
    (row : a ≠ 0 ∧ i*a+j*b+k*c=1 ∧ (m:ℤ)=a^2+3*b^2+18*c^2 ∧
      m≤104459062)
    {x y z : ℤ} (e : x^2+3*y^2+18*z^2=6*(n:ℤ)+1)
    (line : a*y-b*x=0 ∧ a*z-c*x=0) : False := by
  obtain ⟨ha,hg,hq,hsize⟩ := row
  obtain ⟨hy,hz⟩ := line
  let r := i*x+j*y+k*z
  have ex : x=a*r := by
    unfold r
    linear_combination -x*hg-j*hy-k*hz
  have ey : y=b*r := by
    apply mul_left_cancel₀ ha
    linear_combination hy+b*ex
  have ez : z=c*r := by
    apply mul_left_cancel₀ ha
    linear_combination hz+c*ex
  have nn : 6*n+1=r.natAbs*r.natAbs*m := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [←pow_two,sq_abs,hq]
    rw [ex,ey,ez] at e
    linear_combination -e
  have one := Nat.isUnit_iff.mp (free r.natAbs ⟨m,nn⟩)
  rw [one] at nn
  omega


set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_oeis_a254661_R3.H3 := by
  intro local_data tail n lo free
  by_cases r : (6*(n:ℤ)+1)%7 ∈ ([1,2,4] : List ℤ)
  case neg => exact tail n lo free r
  obtain ⟨x,y,z,h,_⟩ := Pentagon.form3 PentaSeed.three_squares (m:=6*n+1) (by omega)
  have e : x^2+3*y^2+18*z^2=6*(n:ℤ)+1 := by rw [h];push_cast;rfl
  by_contra fail
  have bad : ¬∃ u v w : ℤ, u^2+3*v^2+18*w^2=6*(n:ℤ)+1 ∧ u%3=1 ∧ 0<u+3*v := by
    rintro ⟨u,v,w,f,a,b⟩
    exact fail (Pentagon.plus_form (n:=n) (c:=3) (x:=u) (y:=v) (z:=w)
      (by norm_num;exact f) b a)
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (local_data (6*(n:ℤ)+1) (by omega) r bad x y z e).1
  have f : x^2+3*v^2+18*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  have line := fixed local_data (by omega) r bad d hd x v w f near
  change d ∈ ([(1,0,0),(1,0,4),(2,0,2409),(2,0,1),(5546,1764,1891),(1010,252,2395),(6194,1476,1819),(6194,2064,1721),(10,3,3)] : List (ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact impossible lo free 1 0 0 1 0 0 1 (by decide) f line
  · exact impossible lo free 1 0 4 1 0 0 289 (by decide) f line
  · exact impossible lo free 2 0 2409 (-1204) 0 1 104459062 (by decide) f line
  · exact impossible lo free 2 0 1 0 0 1 22 (by decide) f line
  · exact impossible lo free 5546 1764 1891 118125 (-371385) 1 104459062 (by decide) f line
  · exact impossible lo free 1010 252 2395 (-1197) 4788 1 104459062 (by decide) f line
  · exact impossible lo free 6194 1476 1819 309969 (-1300779) 1 104459062 (by decide) f line
  · exact impossible lo free 6194 2064 1721 (-860) 2580 1 104459062 (by decide) f line
  · exact impossible lo free 10 3 3 1 (-3) 0 289 (by decide) f line

end OMA.R_oeis_a254661_R3_H3_R1
