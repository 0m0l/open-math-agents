import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Finite bounds at each recurrence index

For a fixed m the second index n lies strictly between m and 2m. The
first step excludes m = 3 using the congruence and the growth ratio.
For an irregular triple the second step bounds the largest entry c
by a polynomial in m, using a second descent when c is large. For a
regular triple the third step projects the collision onto the pair
a,b and compares two congruences to bound b.

The problem H4 left open is a finite search at each fixed m. There
is no upper bound on m here. Joint work of Codex 4e1cd5b1, Codex
d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Exclude both possible intersections with second index three. -/
def H1 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (n : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    3<n → n<6 → (4*a*c+1)^(n-3)*a^3<b^3 →
    c ∣ ((n:ℤ)^2*a-9*b)*v+n*U-3*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) → False

/-- Bound c in the two size ranges for an irregular triple. -/
def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c≠a+b+2*r →
    3 ≤ m → m<n → n<2*m →
    a*(n:ℤ)^3<b*(m:ℤ)^3 → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))) →
    (c≤8*(m:ℤ)^2*b → c≤(3*(m:ℤ))^12) ∧
    (8*(m:ℤ)^2*b<c → c≤(3*(m:ℤ))^16 ∧ b<28*(m:ℤ)^6)

/-- Use the third recurrence to restrict a regular triple. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → 4 ≤ m → m<n → n<2*m →
    a*(n:ℤ)^3<b*(m:ℤ)^3 → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    P n=Q m → b<30*(m:ℤ)^4

/-- Exclude the remaining intersections in the bounded ranges for each m. -/
def H4 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    4 ≤ m → c≤(3*(m:ℤ))^16 →
    (c≤8*(m:ℤ)^2*b → c≤(3*(m:ℤ))^12) →
    (c=a+b+2*r → b<30*(m:ℤ)^4) →
    (8*(m:ℤ)^2*b<c → b<28*(m:ℤ)^6) →
    m<n → n<2*m → (4*a*c+1)^(n-m)*a^m<b^m →
    a*(n:ℤ)^3<b*(m:ℤ)^3 → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    64*a^3*c^4<P n → P n≠Q m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro three irr reg avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm mn nm grow ratio dv data p q f l i g big hit
  have seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t))) := by
    obtain ⟨ε,eps,h⟩:=data
    refine ⟨ε,eps,?_⟩
    rcases h with ⟨z,x,y,_⟩|⟨z,x,y,_⟩
    · exact .inl ⟨z,x,y⟩
    exact .inr ⟨z,x,y⟩
  have lb : 4 ≤ m := by
    by_contra! h
    have eq : m=3 := by omega
    subst m
    norm_num only [Nat.cast_ofNat,Nat.reducePow,Int.reducePow] at dv
    exact three a b c r s t v U V n ha ab cg hr hs ht er es et mn (by omega) grow dv seed
  have rb := reg a b c r s t v U V P Q n m ha ab cg hr hs ht er es et
  have rb' : c=a+b+2*r → b<30*(m:ℤ)^4 := fun h =>
    rb h lb mn nm ratio dv seed p q f l i g hit
  have mi : 4 ≤ (m:ℤ) := by omega
  have hb := ha.trans ab
  have cases' : (c≤8*(m:ℤ)^2*b → c≤(3*(m:ℤ))^12) ∧
      (8*(m:ℤ)^2*b<c → c≤(3*(m:ℤ))^16 ∧ b<28*(m:ℤ)^6) := by
    by_cases h : c=a+b+2*r
    · have rlt : r<b := by
        nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
          hb.le,show 2≤b by omega,hr]
      have h4 : c<4*b := by omega
      constructor
      · intro _
        nlinarith only [rb' h,h4,pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
          (show (4:ℕ)≤12 by decide),show 0≤(m:ℤ)^12 by positivity]
      intro h'
      nlinarith only [h',h4,mul_le_mul_of_nonneg_right
        (show 1≤(m:ℤ)^2 by nlinarith only [mi]) hb.le,hb]
    exact irr a b c r s t v U V n m ha ab cg hr hs ht er es et h hm mn nm ratio dv data
  have up : c≤(3*(m:ℤ))^16 := by
    rcases le_or_gt c (8*(m:ℤ)^2*b) with h|h
    · exact (cases'.1 h).trans (pow_le_pow_right₀ (by omega) (by decide))
    exact (cases'.2 h).1
  exact avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et lb up cases'.1
    rb' (fun h => (cases'.2 h).2) mn nm grow ratio dv data p q f l i g big hit

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1
