import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# An eighth-power bound and a discriminant test

The first two steps treat the unit and nonunit seeds in the shorter
range. The unit case uses the third recurrence. The other seed gives
a linear congruence with an error term independent of the larger roots.
Using the quadratic relation for b and c then gives a nonzero integer
coefficient of b squared.

In the longer range a further descent leads to an integer discriminant.
Its nonnegativity and square condition rule out all indices through 20
there. The residual H4 still has an unbounded recurrence index.

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Bound the entries for an irregular triple with unit seed. -/
def H1 : Prop :=
  ∀ (a b c r s t ε : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c≠a+b+2*r → 3 ≤ m → m<n → n<2*m →
    c≤4*(m:ℤ)^2*b → (ε=1 ∨ ε= -1) →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*ε+n*s-m*t →
    P 0=ε → P 1=(2*a*c+1)*ε+2*c*s →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=ε → Q 1=(2*b*c+1)*ε+2*c*t →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    P n=Q m → b<64*(m:ℤ)^6 ∧ c<(2*(m:ℤ))^8

/-- Bound the entries for an irregular triple with the other seed. -/
def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c≠a+b+2*r → 3 ≤ m → m<n → n<2*m →
    c≤8*(m:ℤ)^2*b → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ v=ε*(r*c-s*t) ∧
       U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)) →
    b≤640*(m:ℤ)^6 ∧ c≤(4*(m:ℤ))^8

/-- Exclude indices through 20 and bound the entries in the larger range. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    4 ≤ m → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    P n=Q m → 8*(m:ℤ)^2*b<c → 20 < m ∧ b≤24000*(m:ℤ)^3 ∧ c≤(32*(m:ℤ))^8

/-- Exclude the remaining recurrence intersections. -/
def H4 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    5 ≤ m → c≤(3*(m:ℤ))^12 → c≤(32*(m:ℤ))^8 →
    (c≤8*(m:ℤ)^2*b → b≤640*(m:ℤ)^6 ∧ c≤(4*(m:ℤ))^8) →
    (c=a+b+2*r → b<30*(m:ℤ)^4) →
    (8*(m:ℤ)^2*b<c → 20 < m ∧ b≤24000*(m:ℤ)^3 ∧ b<300*(m:ℤ)^4) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro unit other high avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm bound reg wide mn nm est ratio dv seed p q f l i g big hit
  have pm : 5 ≤ (m:ℤ) := by omega
  have hb := ha.trans ab
  have short : c≤8*(m:ℤ)^2*b → b≤640*(m:ℤ)^6 ∧ c≤(4*(m:ℤ))^8 := by
    intro low
    by_cases h : c=a+b+2*r
    · have rlt : r<b := by
        nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
          hb.le,show 2≤b by omega,hr]
      have m1 : 1≤(m:ℤ) := by omega
      constructor
      · nlinarith only [reg h,pow_le_pow_right₀ m1 (by decide : (4:ℕ)≤6),hb]
      nlinarith only [reg h,pow_le_pow_right₀ m1 (by decide : (4:ℕ)≤8),
        show c<4*b by omega,hb]
    obtain ⟨ε,eps,choices⟩:=seed
    rcases choices with ⟨z,x,y,lj⟩|⟨z,x,y,_⟩
    · rw [z,x,y] at dv
      rw [z] at p l
      rw [z,x] at q
      rw [z,y] at i
      obtain ⟨ub,uc⟩:=unit a b c r s t ε P Q n m ha ab cg hr hs ht er es et h
        (by omega) mn nm lj eps dv p q f l i g hit
      exact ⟨by linarith only [ub,hb],by nlinarith only [uc,hc]⟩
    exact other a b c r s t v U V n m ha ab cg hr hs ht er es et h
      (by omega) mn nm low dv ⟨ε,eps,z,x,y⟩
  have long := high a b c r s t v U V P Q n m ha ab cg hr hs ht er es et
    (by omega) mn nm est ratio dv seed p q f l i g hit
  have up : c≤(32*(m:ℤ))^8 := by
    rcases le_or_gt c (8*(m:ℤ)^2*b) with h|h
    · nlinarith only [(short h).2,hc]
    exact (long h).2.2
  exact avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et hm bound up
    short reg (fun h => ⟨(long h).1,(long h).2.1,wide h⟩) mn nm est ratio dv seed p q f l i g big hit

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
