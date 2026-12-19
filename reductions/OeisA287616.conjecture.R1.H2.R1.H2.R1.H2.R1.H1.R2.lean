import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Two additional rational reflections for the fixed-radius quadratic descent
in Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035. In the branch where the
pentagonal coordinate is already good, the reflections with denominators
7 and 43 can repair the heptagonal coordinate and keep the other residue.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R2

private abbrev weight (u v w : ℕ) : ℕ :=
  let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
  let badV := if odd ∧ v % 6 = 1 then 0 else 1
  let badW := if odd ∧ w % 10 = 1 then 0 else 1
  let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
  let regretW := if (u + w) % 3 = 0 then 0 else badW
  let evenPenalty := if odd then 0 else 2
  5 * (badV + badW) + regretV + regretW + evenPenalty

private abbrev rank (n u v w : ℕ) : ℕ :=
  weight u v w * (3*(120*n+23)+1)+u+v+w

private abbrev Descent (n u v w : ℕ) : Prop :=
  ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
    a.gcd (b.gcd c)=1 ∧ rank n a b c < rank n u v w

/-- A pair of compatible linear equations gives an involutive change of the
    first and third coordinates. Its denominator is coprime to the fixed
    middle coordinate, so cancellation preserves primitivity. -/
private theorem reflected {n u v w a b d t s : ℕ}
    (dpos : 0 < d) (unit : v.Coprime d) (norm : t^2+5*s^2=d^2)
    (first : (d : ℤ)*a=t*(u : ℤ)+s*(w : ℤ))
    (second : (d : ℤ)*b+t*(w : ℤ)=5*s*(u : ℤ))
    (value : 15*u^2+5*v^2+3*w^2=120*n+23) (primitive : u.gcd (v.gcd w)=1) :
    15*a^2+5*v^2+3*b^2=120*n+23 ∧ a.gcd (v.gcd b)=1 := by
  have dd : (d : ℤ)≠0 := by exact_mod_cast dpos.ne'
  have normZ : (t : ℤ)^2+5*(s : ℤ)^2=(d : ℤ)^2 := by exact_mod_cast norm
  have bEq : (d : ℤ)*b=5*s*(u : ℤ)-t*(w : ℤ) := by linarith only [second]
  have eqZ : 15*(a : ℤ)^2+3*(b : ℤ)^2=15*(u : ℤ)^2+3*(w : ℤ)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dd)
    calc
      (d : ℤ)^2*(15*(a : ℤ)^2+3*(b : ℤ)^2)=15*((d : ℤ)*a)^2+3*((d : ℤ)*b)^2 := by ring
      _=15*((t : ℤ)*u+(s : ℤ)*w)^2+3*(5*(s : ℤ)*u-(t : ℤ)*w)^2 := by rw [first,bEq]
      _=((t : ℤ)^2+5*(s : ℤ)^2)*(15*(u : ℤ)^2+3*(w : ℤ)^2) := by ring
      _=_ := by rw [normZ]
  have newValue : 15*a^2+3*b^2=15*u^2+3*w^2 := by exact_mod_cast eqZ
  refine ⟨by omega,?_⟩
  have oldU : (t : ℤ)*a+s*(b : ℤ)=(d : ℤ)*u := by
    apply mul_left_cancel₀ dd
    calc
      (d : ℤ)*((t : ℤ)*a+s*(b : ℤ))=
          (t : ℤ)*((d : ℤ)*a)+s*((d : ℤ)*b) := by ring
      _=(t^2+5*(s : ℤ)^2)*(u : ℤ) := by rw [first,bEq]; ring
      _=_ := by rw [normZ]; ring
  have oldW : 5*(s : ℤ)*a-t*(b : ℤ)=(d : ℤ)*w := by
    apply mul_left_cancel₀ dd
    calc
      (d : ℤ)*(5*(s : ℤ)*a-t*(b : ℤ))=
          5*(s : ℤ)*((d : ℤ)*a)-t*((d : ℤ)*b) := by ring
      _=(t^2+5*(s : ℤ)^2)*(w : ℤ) := by rw [first,bEq]; ring
      _=_ := by rw [normZ]; ring
  let g := a.gcd (v.gcd b)
  have ga : g∣a := Nat.gcd_dvd_left _ _
  have gv : g∣v := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gb : g∣b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have gaZ : (g : ℤ)∣a := Int.natCast_dvd_natCast.mpr ga
  have gbZ : (g : ℤ)∣b := Int.natCast_dvd_natCast.mpr gb
  have gu : g∣d*u := by
    have z : (g : ℤ)∣(t : ℤ)*a+s*(b : ℤ) :=
      dvd_add (dvd_mul_of_dvd_right gaZ _) (dvd_mul_of_dvd_right gbZ _)
    rw [oldU] at z
    exact_mod_cast z
  have gw : g∣d*w := by
    have z : (g : ℤ)∣5*(s : ℤ)*a-t*(b : ℤ) :=
      Int.dvd_sub (dvd_mul_of_dvd_right gaZ _) (dvd_mul_of_dvd_right gbZ _)
    rw [oldW] at z
    exact_mod_cast z
  have cop : g.Coprime d := unit.coprime_dvd_left gv
  have gOld : g∣u.gcd (v.gcd w) :=
    Nat.dvd_gcd (cop.dvd_of_dvd_mul_left gu) (Nat.dvd_gcd gv (cop.dvd_of_dvd_mul_left gw))
  rw [primitive] at gOld
  exact Nat.dvd_one.mp gOld

private theorem repair_decreases {n u v w a b : ℕ}
    (value : 15*a^2+5*v^2+3*b^2=120*n+23) (primitive : a.gcd (v.gcd b)=1)
    (oldU : u%2=1) (oldW : w%2=1) (oldBad : w%10=9) (goodV : v%6=1)
    (newU : a%2=1) (newW : b%10=1) : Descent n u v w := by
  have vodd : v%2=1 := by omega
  have bodd : b%2=1 := by omega
  have old : 5 ≤ weight u v w := by
    unfold weight
    simp [oldU,oldW,oldBad,goodV,vodd]
  have new : weight a v b=0 := by
    simp [weight,newU,newW,goodV,vodd,bodd]
  have aSq := Nat.le_self_pow (by decide : 2 ≠ 0) a
  have vSq := Nat.le_self_pow (by decide : 2 ≠ 0) v
  have bSq := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have sum : a+v+b < 3*(120*n+23)+1 := by omega
  have up := Nat.mul_le_mul_right (3*(120*n+23)+1) (show 1 ≤ weight u v w by omega)
  refine ⟨a,v,b,value,primitive,?_⟩
  change weight a v b * (3*(120*n+23)+1)+a+v+b <
    weight u v w * (3*(120*n+23)+1)+u+v+w
  rw [new,zero_mul,zero_add]
  omega

private theorem repair_seven {n u v w : ℕ}
    (value : 15*u^2+5*v^2+3*w^2=120*n+23) (primitive : u.gcd (v.gcd w)=1)
    (oldU : u%2=1) (oldW : w%2=1) (oldBad : w%10=9) (goodV : v%6=1)
    (modular : u%7=(2*w)%7) (window : 2*w < 15*u) (cop : ¬7∣v) :
    Descent n u v w := by
  let a := (2*u+3*w)/7
  let b := (15*u-2*w)/7
  have ae : 7*a=2*u+3*w := by dsimp [a]; omega
  have be : 7*b+2*w=15*u := by dsimp [b]; omega
  have pa : a%2=1 := by omega
  have bw : b%10=1 := by omega
  have cv : v.Coprime 7 := (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr cop).symm
  obtain ⟨val,pure⟩ := reflected (d:=7) (t:=2) (s:=3) (by decide) cv (by decide)
    (by exact_mod_cast ae) (by exact_mod_cast be) value primitive
  exact repair_decreases val pure oldU oldW oldBad goodV pa bw

set_option maxHeartbeats 8000000 in
private theorem repair_forty_three {n u v w : ℕ}
    (value : 15*u^2+5*v^2+3*w^2=120*n+23) (primitive : u.gcd (v.gcd w)=1)
    (oldU : u%2=1) (oldW : w%2=1) (oldBad : w%10=9) (goodV : v%6=1)
    (modular : u%43=(19*w)%43) (window : 38*w < 45*u) (cop : ¬43∣v) :
    Descent n u v w := by
  let a := (38*u+9*w)/43
  let b := (45*u-38*w)/43
  have ae : 43*a=38*u+9*w := by dsimp [a]; omega
  have be : 43*b+38*w=45*u := by dsimp [b]; omega
  have pa : a%2=1 := by omega
  have bw : b%10=1 := by omega
  have cv : v.Coprime 43 := (((by decide : Nat.Prime 43).coprime_iff_not_dvd).mpr cop).symm
  obtain ⟨val,pure⟩ := reflected (d:=43) (t:=38) (s:=9) (by decide) cv (by decide)
    (by exact_mod_cast ae) (by exact_mod_cast be) value primitive
  exact repair_decreases val pure oldU oldW oldBad goodV pa bw

private abbrev Setting (n u v w : ℕ) : Prop :=
  15*u^2+5*v^2+3*w^2=120*n+23 ∧ u.gcd (v.gcd w)=1 ∧
    u%2=1 ∧ w%2=1 ∧ w%10=9 ∧ v%6=1 ∧ (u+w)%3≠0 ∧
    (u%3=w%3 → 2*w ≤ 5*u) ∧ (v%8=w%8 → w ≤ 5*v)

private abbrev HasReflection (u v w : ℕ) : Prop :=
  (u%7=(2*w)%7 ∧ 2*w < 15*u ∧ ¬7∣v) ∨
    (u%43=(19*w)%43 ∧ 38*w < 45*u ∧ ¬43∣v)

/-- Still unresolved above the five-to-one cutoff. -/
def H1 : Prop := ∀ n u v w : ℕ, Setting n u v w →
  ¬HasReflection u v w → 5*v < w → Descent n u v w

/-- Still unresolved at or below the five-to-one cutoff. -/
def H2 : Prop := ∀ n u v w : ℕ, Setting n u v w →
  ¬HasReflection u v w → w ≤ 5*v → Descent n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro above below n u v w value primitive oldU oldW oldBad goodV blocked windowUW windowVW
  change Descent n u v w
  by_cases easy : HasReflection u v w
  · rcases easy with ⟨m,win,cop⟩|⟨m,win,cop⟩
    · exact repair_seven value primitive oldU oldW oldBad goodV m win cop
    · exact repair_forty_three value primitive oldU oldW oldBad goodV m win cop
  · have input : Setting n u v w :=
      ⟨value,primitive,oldU,oldW,oldBad,goodV,blocked,windowUW,windowVW⟩
    by_cases high : 5*v < w
    · exact above n u v w input easy high
    · exact below n u v w input easy (by omega)

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R2

