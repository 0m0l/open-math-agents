import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Exclusion at index four and a uniform bound of degree twelve

The first two steps handle the fourth index. In the irregular case
with c at most 128b, interval estimates give b below 2048. A finite
check in the kernel covers all possible roots after one descent.

The third step improves the large-c estimate using the actual
recurrences for small index differences and a second descent for
large differences. The remaining intersection problem H4 starts
at index five. No upper bound on the index is known here.

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Exclude index four for a regular triple. -/
def H1 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(4:ℤ)^4 → 4<n → n<8 →
    (4*a*c+1)^(n-4)*a^4<b^4 →
    c ∣ ((n:ℤ)^2*a-16*b)*v+n*U-4*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    P n=Q 4 → False

/-- Exclude index four for an irregular triple. -/
def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (n : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c≠a+b+2*r → 4<n → n<8 →
    (4*a*c+1)^(n-4)*a^4<b^4 → a*(n:ℤ)^3<b*4^3 →
    c ∣ ((n:ℤ)^2*a-16*b)*v+n*U-4*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤64*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) → False

/-- Improve both bounds in the large range. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    4 ≤ m → m<n → n<2*m →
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
    P n=Q m → 8*(m:ℤ)^2*b<c → b<300*(m:ℤ)^4 ∧ c≤(3*(m:ℤ))^12

/-- Exclude the remaining collisions from index five onward. -/
def H4 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    5 ≤ m → c≤(3*(m:ℤ))^12 →
    (c=a+b+2*r → b<30*(m:ℤ)^4) →
    (8*(m:ℤ)^2*b<c → b<300*(m:ℤ)^4) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro reg irr large avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm _ low rb _ mn nm grow ratio dv data p q f l i g big hit
  have lb : 5 ≤ m := by
    by_contra! h
    have eq : m=4 := by omega
    subst m
    norm_num only [Nat.cast_ofNat,Nat.reducePow,Int.reducePow] at dv data
    by_cases ec : c=a+b+2*r
    · apply reg a b c r s t v U V P Q n ha ab cg hr hs ht er es et ec
        (by simpa using rb ec) mn (by omega) grow dv _ p q f l i g hit
      obtain ⟨ε,eps,h⟩:=data
      refine ⟨ε,eps,?_⟩
      rcases h with ⟨z,x,y,_⟩|⟨z,x,y,_⟩
      · exact .inl ⟨z,x,y⟩
      exact .inr ⟨z,x,y⟩
    apply irr a b c r s t v U V n ha ab cg hr hs ht er es et ec mn (by omega)
      grow (by simpa using ratio) dv
    obtain ⟨ε,eps,h⟩:=data
    refine ⟨ε,eps,?_⟩
    rcases h with ⟨z,x,y,up⟩|⟨z,x,y,_⟩
    · exact .inl ⟨z,x,y,by linarith only [up]⟩
    exact .inr ⟨z,x,y⟩
  have high := large a b c r s t v U V P Q n m ha ab cg hr hs ht er es et hm mn nm
    ratio dv data p q f l i g hit
  have up : c≤(3*(m:ℤ))^12 := by
    rcases le_or_gt c (8*(m:ℤ)^2*b) with h|h
    · exact low h
    exact (high h).2
  exact avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et lb up rb
    (fun h => (high h).1) mn nm grow ratio dv data p q f l i g big hit

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
