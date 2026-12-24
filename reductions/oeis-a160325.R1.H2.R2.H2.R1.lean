import OMAReductions.R_oeis_a160325_R1_H2_R2
import Mathlib

-- Reduction oeis-a160325.R1.H2.R2.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A160325
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350320
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/reductions/oeis-a160325.R1.H2.R2.lean

namespace OMA.R_oeis_a160325_R1_H2_R2_H2_R1

/-!
# Integral rotations on the exceptional lines

Put N = 6n+1 and F = x²+3y²+24z². We treat two further splitting
primes, 11 and 13. The first hypothesis is a local constraint on
representations of a hypothetical exception, without a size or
squarefreeness restriction. It specifies a small list of directions
and, near each direction, a stronger congruence. The second hypothesis
concerns the remaining residue classes.

The argument below removes the infinite part of the first case.
Around each direction we use a pair of mutually inverse rational
rotations. The stronger congruence makes both rotations integral and
keeps the result in the same class. Adding the two images on the
transverse plane gives a scalar whose denominator is divisible by p.
This forces exact alignment by divisibility by every power of p.
All the surviving lines have even or small norm.
-/

/-- Local restriction for the two splitting primes. The last entry
of each row is the denominator of a rational rotation. -/
def H1 : Prop :=
  ∀ p N : ℤ, ((p = 11 ∧ N%11 ∈ ([1,3,4,5,9] : List ℤ)) ∨
    (p = 13 ∧ N%13 ∈ ([2,5,6,7,8,11] : List ℤ))) → N%3 = 1 →
  (¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=N ∧ u%3=2 ∧ -1 ≤ u+3*v) →
  let t : ℤ := if p=11 then 121 else 39
  let axes : List (ℤ × ℤ × ℤ × ℤ) :=
    if p=11 then [(1,0,0,11),(1,0,1,33),(7,0,4,891),(8,2,1,33),(10,0,1,33),(13,4,3,891),(19,4,1,891)]
    else [(2,0,1,39),(4,1,0,39),(7,2,1,117),(10,0,1,39),(20,2,1,117),(44,4,1,351)]
  let along := fun (d : ℤ × ℤ × ℤ × ℤ) (m x y z : ℤ) =>
    m ∣ d.1*y-d.2.1*x ∧ m ∣ d.1*z-d.2.2.1*x
  ∀ x y z : ℤ, x^2+3*y^2+24*z^2=N →
    (∃ d ∈ axes, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ along d t x v w) ∧
    (∀ d ∈ axes, along d t x y z → along d (d.2.2.2*t) x y z)

/-- Neither new prime gives a nonzero square root of -2N. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → Squarefree (6*n+1) →
    ((6*n+1)%5 = 0 ∨ (6*n+1)%5 = 1 ∨ (6*n+1)%5 = 4) →
    ((6*n+1)%7 = 0 ∨ (6*n+1)%7 = 1 ∨ (6*n+1)%7 = 2 ∨ (6*n+1)%7 = 4) →
    (6*(n:ℤ)+1)%11 ∉ ([1,3,4,5,9] : List ℤ) →
    (6*(n:ℤ)+1)%13 ∉ ([2,5,6,7,8,11] : List ℤ) →
    ∀ x y z : ℤ, x^2+3*y^2+24*z^2 = 6*(n:ℤ)+1 → x%3 = 1 →
    0 ≤ y → 0 ≤ z → 3*y+1 < x →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2 = 6*(n:ℤ)+1 ∧ u%3 = 2 ∧ -1 ≤ u+3*v

theorem integral_image {a b c q t x y z : ℤ}
    (A B C D E F G H I : ℤ)
    (cq : IsCoprime a (q*t))
    (row : A*a+B*b+C*c=q*a ∧ D*a+E*b+F*c=q*b ∧ G*a+H*b+I*c=q*c)
    (iso : 0 < q ∧ A^2+3*D^2+24*G^2=q^2 ∧ B^2+3*E^2+24*H^2=3*q^2 ∧
        C^2+3*F^2+24*I^2=24*q^2 ∧ A*B+3*D*E+24*G*H=0 ∧
        A*C+3*D*F+24*G*I=0 ∧ B*C+3*E*F+24*H*I=0)
    (near : q*t ∣ a*y-b*x ∧ q*t ∣ a*z-c*x) :
    ∃ X Y Z : ℤ, q*X=A*x+B*y+C*z ∧ q*Y=D*x+E*y+F*z ∧ q*Z=G*x+H*y+I*z ∧
    X^2+3*Y^2+24*Z^2=x^2+3*y^2+24*z^2 ∧ t ∣ a*Y-b*X ∧ t ∣ a*Z-c*X := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := near
  have each (r s w e h : ℤ) (line : r*a+s*b+w*c=q*e) (edge : q*t ∣ a*h-e*x) :
      ∃ k, q*(h+t*k)=r*x+s*y+w*z := by
    obtain ⟨j,hj⟩ := edge
    have dvd : q*t ∣ r*x+s*y+w*z-q*h := by
      apply cq.symm.dvd_of_dvd_mul_left
      refine ⟨s*u+w*v-q*j,?_⟩
      linear_combination x*line+s*hu+w*hv-q*hj
    obtain ⟨k,hk⟩ := dvd
    exact ⟨k,by linear_combination -hk⟩
  obtain ⟨i,ei⟩ := each A B C a x row.1 (by simp)
  obtain ⟨j,ej⟩ := each D E F b y row.2.1 ⟨u,hu⟩
  obtain ⟨k,ek⟩ := each G H I c z row.2.2 ⟨v,hv⟩
  refine ⟨_,_,_,ei,ej,ek,?_,⟨q*u+a*j-b*i,?_⟩,⟨q*v+a*k-c*i,?_⟩⟩
  · obtain ⟨hq,h₁,h₂,h₃,h₄,h₅,h₆⟩ := iso
    apply mul_left_cancel₀ (show q^2 ≠ 0 by positivity)
    calc
      _ = (q*(x+t*i))^2+3*(q*(y+t*j))^2+24*(q*(z+t*k))^2 := by ring
      _ = _ := by
        rw [ei,ej,ek]
        linear_combination x^2*h₁+y^2*h₂+z^2*h₃+2*x*y*h₄+2*x*z*h₅+2*y*z*h₆
  · linear_combination hu
  · linear_combination hv

private theorem all_pow (p y : ℤ) (hp : 1 < p)
    (h : ∀ k : ℕ, p^k ∣ y) : y=0 := by
  by_contra ne
  have pos := Int.natAbs_pos.mpr ne
  have d := Int.natAbs_dvd_natAbs.mpr (h y.natAbs)
  rw [Int.natAbs_pow] at d
  exact (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ p.natAbs) y.natAbs)).not_ge (Nat.le_of_dvd pos d)

set_option maxHeartbeats 3000000 in
theorem axial {p t N a b c q : ℤ} (k : ℤ)
    (A B C D E F G H I A' B' C' D' E' F' G' H' I' : ℤ)
    (cond : 1 < p ∧ p ∣ q ∧ IsCoprime p k ∧ IsCoprime a (q*t))
    (row : A*a+B*b+C*c=q*a ∧ D*a+E*b+F*c=q*b ∧ G*a+H*b+I*c=q*c)
    (iso : 0 < q ∧ A^2+3*D^2+24*G^2=q^2 ∧ B^2+3*E^2+24*H^2=3*q^2 ∧
        C^2+3*F^2+24*I^2=24*q^2 ∧ A*B+3*D*E+24*G*H=0 ∧
        A*C+3*D*F+24*G*I=0 ∧ B*C+3*E*F+24*H*I=0)
    (row' : A'*a+B'*b+C'*c=q*a ∧ D'*a+E'*b+F'*c=q*b ∧ G'*a+H'*b+I'*c=q*c)
    (iso' : 0 < q ∧ A'^2+3*D'^2+24*G'^2=q^2 ∧ B'^2+3*E'^2+24*H'^2=3*q^2 ∧
        C'^2+3*F'^2+24*I'^2=24*q^2 ∧ A'*B'+3*D'*E'+24*G'*H'=0 ∧
        A'*C'+3*D'*F'+24*G'*I'=0 ∧ B'*C'+3*E'*F'+24*H'*I'=0)
    (tr : a*(D+D')-b*(A+A')= -k*b ∧ a*(E+E')-b*(B+B')=k*a ∧
          a*(F+F')-b*(C+C')=0 ∧ a*(G+G')-c*(A+A')= -k*c ∧
          a*(H+H')-c*(B+B')=0 ∧ a*(I+I')-c*(C+C')=k*a)
    (refine_line : ∀ x y z : ℤ, x^2+3*y^2+24*z^2=N →
        (t ∣ a*y-b*x ∧ t ∣ a*z-c*x) → q*t ∣ a*y-b*x ∧ q*t ∣ a*z-c*x)
    (x y z : ℤ) (norm : x^2+3*y^2+24*z^2=N)
    (near : t ∣ a*y-b*x ∧ t ∣ a*z-c*x) :
    a*y-b*x=0 ∧ a*z-c*x=0 := by
  obtain ⟨hp,dvd,cp,cq⟩ := cond
  suffices ∀ n : ℕ, ∀ u v w : ℤ, u^2+3*v^2+24*w^2=N →
      (t ∣ a*v-b*u ∧ t ∣ a*w-c*u) →
      p^n ∣ a*v-b*u ∧ p^n ∣ a*w-c*u from
    ⟨all_pow p _ hp fun n => (this n x y z norm near).1,
     all_pow p _ hp fun n => (this n x y z norm near).2⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro u v w hw h
    have hx := refine_line u v w hw h
    obtain ⟨i,j,l,ei,ej,el,nn,hl⟩ := integral_image A B C D E F G H I cq row iso hx
    obtain ⟨r,s,m,er,es,em,nm,hm⟩ := integral_image A' B' C' D' E' F' G' H' I' cq row' iso' hx
    have hi := ih i j l (nn.trans hw) hl
    have hr := ih r s m (nm.trans hw) hm
    have gain (X Y Z : ℤ) (eq : q*(Y+Z) = k*X) (hy : p^n ∣ Y) (hz : p^n ∣ Z) :
        p^(n+1) ∣ X := by
      apply (cp.pow_left (m:=n+1)).dvd_of_dvd_mul_left
      rw [←eq,pow_succ']
      exact mul_dvd_mul dvd (dvd_add hy hz)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := tr
    constructor
    · apply gain _ _ _ _ hi.1 hr.1
      linear_combination a*ej + a*es - b*ei - b*er + u*h₁ + v*h₂ + w*h₃
    · apply gain _ _ _ _ hi.2 hr.2
      linear_combination a*el + a*em - c*ei - c*er + u*h₄ + v*h₅ + w*h₆

private theorem impossible {n : ℕ} (lo : 200 < n) (free : Squarefree (6*n+1))
    (a b c i j k : ℤ) (m : ℕ)
    (row : a ≠ 0 ∧ i*a+j*b+k*c=1 ∧ (m:ℤ)=a^2+3*b^2+24*c^2 ∧
      (m≤1201 ∨ m%2=0))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1)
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5500 in
private theorem exclude11 (local_data : H1) {n : ℕ}
    (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v)
    (split : (6*(n:ℤ)+1)%11 ∈ ([1,3,4,5,9] : List ℤ))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) : False := by
  have line := local_data 11 (6*(n:ℤ)+1) (Or.inl ⟨rfl,split⟩) (by omega) bad
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (line x y z e).1
  have f : x^2+3*v^2+24*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  change d ∈ ([(1,0,0,11),(1,0,1,33),(7,0,4,891),(8,2,1,33),(10,0,1,33),(13,4,3,891),(19,4,1,891)] : List (ℤ × ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply impossible lo free 1 0 0 1 (-1) (-1) 1 (by decide) f
    refine axial (p:=11) (q:=11) (t:=121) (-14)
      11 0 0 0 (-7) (-24) 0 3 (-7)
      11 0 0 0 (-7) 24 0 (-3) (-7)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (1,0,0,11) (by decide)
  · apply impossible lo free 1 0 1 0 (-1) 1 25 (by decide) f
    refine axial (p:=11) (q:=33) (t:=121) (-34)
      (-15) (-48) 48 16 (-17) (-16) 2 2 31
      (-15) 48 48 (-16) (-17) 16 2 (-2) 31
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (1,0,1,33) (by decide)
  · apply impossible lo free 7 0 4 (-1) (-2) 2 433 (by decide) f
    refine axial (p:=11) (q:=891) (t:=121) (-1682)
      (-645) (-480) 2688 160 (-841) (-280) 112 35 695
      (-645) 480 2688 (-160) (-841) 280 112 (-35) 695
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (7,0,4,891) (by decide)
  · apply impossible lo free 8 2 1 0 0 1 100 (by decide) f
    refine axial (p:=11) (q:=33) (t:=121) (-34)
      15 0 144 16 (-11) (-40) 2 11 (-5)
      15 48 48 0 (-11) 88 6 (-5) (-5)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (8,2,1,33) (by decide)
  · apply impossible lo free 10 0 1 0 (-1) 1 124 (by decide) f
    refine axial (p:=11) (q:=33) (t:=121) (-58)
      21 (-12) 120 4 (-29) (-40) 5 5 (-17)
      21 12 120 (-4) (-29) 40 5 (-5) (-17)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (10,0,1,33) (by decide)
  · apply impossible lo free 13 4 3 0 1 (-1) 433 (by decide) f
    refine axial (p:=11) (q:=891) (t:=121) (-1682)
      (-165) 264 4224 328 (-649) 632 136 209 23
      (-165) 984 3264 88 (-649) 1672 176 79 23
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (13,4,3,891) (by decide)
  · apply impossible lo free 19 4 1 0 0 1 433 (by decide) f
    refine axial (p:=11) (q:=891) (t:=121) (-1682)
      603 792 2304 344 (-649) (-376) 56 143 (-745)
      603 1032 1344 264 (-649) 1144 96 (-47) (-745)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (19,4,1,891) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5500 in
private theorem exclude13 (local_data : H1) {n : ℕ}
    (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=6*(n:ℤ)+1 ∧ u%3=2 ∧ -1 ≤ u+3*v)
    (split : (6*(n:ℤ)+1)%13 ∈ ([2,5,6,7,8,11] : List ℤ))
    {x y z : ℤ} (e : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) : False := by
  have line := local_data 13 (6*(n:ℤ)+1) (Or.inr ⟨rfl,split⟩) (by omega) bad
  obtain ⟨d,hd,v,w,ev,ew,near⟩ := (line x y z e).1
  have f : x^2+3*v^2+24*w^2=6*(n:ℤ)+1 := by rwa [ev,ew]
  change d ∈ ([(2,0,1,39),(4,1,0,39),(7,2,1,117),(10,0,1,39),(20,2,1,117),(44,4,1,351)] : List (ℤ × ℤ × ℤ × ℤ)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · apply impossible lo free 2 0 1 0 (-1) 1 28 (by decide) f
    refine axial (p:=13) (q:=39) (t:=39) 22
      15 (-60) 48 20 11 (-40) 2 5 35
      15 60 48 (-20) 11 40 2 (-5) 35
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (2,0,1,39) (by decide)
  · apply impossible lo free 4 1 0 0 1 (-1) 19 (by decide) f
    refine axial (p:=13) (q:=39) (t:=39) (-74)
      27 48 24 16 (-25) (-32) (-1) 4 (-37)
      27 48 (-24) 16 (-25) 32 1 (-4) (-37)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (4,1,0,39) (by decide)
  · apply impossible lo free 7 2 1 0 0 1 85 (by decide) f
    refine axial (p:=13) (q:=117) (t:=39) (-106)
      45 (-12) 528 60 (-29) (-128) 6 40 (-5)
      45 180 144 (-4) (-29) 320 22 (-16) (-5)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (7,2,1,117) (by decide)
  · apply impossible lo free 10 0 1 0 (-1) 1 124 (by decide) f
    refine axial (p:=13) (q:=39) (t:=39) (-46)
      27 (-24) 120 8 (-23) (-80) 5 10 (-11)
      27 24 120 (-8) (-23) 80 5 (-10) (-11)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (10,0,1,39) (by decide)
  · apply impossible lo free 20 2 1 0 0 1 436 (by decide) f
    refine axial (p:=13) (q:=117) (t:=39) (-202)
      99 36 288 28 (-95) (-136) 8 23 (-89)
      99 84 192 12 (-95) 184 12 (-17) (-89)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (20,2,1,117) (by decide)
  · apply impossible lo free 44 4 1 0 0 1 2008 (by decide) f
    refine axial (p:=13) (q:=351) (t:=39) (-302)
      333 72 504 64 (-139) (-856) 1 113 (-145)
      333 192 24 24 (-139) 904 21 (-107) (-145)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ x v w f near
    intro i j l h
    exact (line i j l h).2 (44,4,1,351) (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R2.H2 := by
  intro local_data residual n lo free h5 h7 x y z e hx hy hz narrow
  by_cases h11 : (6*(n:ℤ)+1)%11 ∈ ([1,3,4,5,9] : List ℤ)
  · by_contra bad
    exact exclude11 local_data lo free bad h11 e
  by_cases h13 : (6*(n:ℤ)+1)%13 ∈ ([2,5,6,7,8,11] : List ℤ)
  · by_contra bad
    exact exclude13 local_data lo free bad h13 e
  exact residual n lo free h5 h7 h11 h13 x y z e hx hy hz narrow

end OMA.R_oeis_a160325_R1_H2_R2_H2_R1
