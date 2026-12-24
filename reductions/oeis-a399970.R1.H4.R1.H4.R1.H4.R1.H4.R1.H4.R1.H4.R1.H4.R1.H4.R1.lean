import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A seventh-power bound in the small nonunit branch

Use the quadratic relation between successive entries of the Vieta descent
and the recurrence congruence to exclude large second entries.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (a b c r s t v U V ε : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    21 ≤ m → m<n → n<2*m →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (ε=1 ∨ ε= -1) → v=ε*(r*c-s*t) → U=r+a*(r*c-s*t) → V=r+b*(r*c-s*t) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    P n=Q m → c≤8*(m:ℤ)^2*b → c≠a+b+2*r →
    b≤1000000*(m:ℤ)^5 ∧ c≤8000000*(m:ℤ)^7

def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    21 ≤ m → c≤(3*(m:ℤ))^12 → c≤(32*(m:ℤ))^8 →
    (c≤8*(m:ℤ)^2*b → b≤640*(m:ℤ)^6 ∧ c≤(4*(m:ℤ))^8) →
    (c=a+b+2*r → b<30*(m:ℤ)^4 ∧ b<a*(n:ℤ)^2 ∧ b^n*(4*a*b+1)<3*(c+1)^n) →
    (8*(m:ℤ)^2*b<c → b≤24000*(m:ℤ)^3 ∧ b<300*(m:ℤ)^4) →
    m<n → n<2*m → (4*a*c+1)^(n-m)*a^m<b^m →
    a*(n:ℤ)^3<b*(m:ℤ)^3 → c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        b≤1000000*(m:ℤ)^5 ∧ (c≤8*(m:ℤ)^2*b → c≤8000000*(m:ℤ)^7) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    64*a^3*c^4<P n → P n≠Q m

theorem main : H1 → H2 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro step tail a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm bound up short reg wide mn nm est ratio dv seed p q f l i g big hit
  apply tail a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm bound up short reg wide mn nm est ratio dv _ p q f l i g big hit
  obtain ⟨ε,ep,z|⟨z,x,y,w⟩⟩:=seed
  · exact ⟨ε,ep,Or.inl z⟩
  have pm : 0<(m:ℤ) := by omega
  have bnd : b≤1000000*(m:ℤ)^5 := by
    by_cases low : c≤8*(m:ℤ)^2*b
    · by_cases ec : c=a+b+2*r
      · linarith only [(reg ec).1,pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
          (show (4:ℕ)≤5 by decide),show 0<(m:ℤ)^5 by positivity]
      exact (step a b c r s t v U V ε P Q n m ha ab cg hr hs ht er es et
        hm mn nm dv ep z x y p q f l i g hit low ec).1
    linarith only [(wide (lt_of_not_ge low)).1,pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
      (show (3:ℕ)≤5 by decide),show 0<(m:ℤ)^5 by positivity]
  refine ⟨ε,ep,Or.inr ⟨z,x,y,bnd,?_,w⟩⟩
  intro h
  linarith only [h,mul_le_mul_of_nonneg_left bnd (sq_nonneg (m:ℤ))]

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
