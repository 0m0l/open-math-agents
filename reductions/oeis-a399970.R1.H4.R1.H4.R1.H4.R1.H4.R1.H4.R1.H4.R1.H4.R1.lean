import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# The recurrence problem through index twenty

Use the eighth-power reduction to separate small irregular triples
from regular ones. Only the latter require a search of the rational
approximations to a quadratic root. Split that search into two ranges.

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Bound all regular triples and exclude indices five through twelve. -/
def H1 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(m:ℤ)^4 →
    5 ≤ m → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n=Q m →
    13 ≤ m ∧ b<a*(n:ℤ)^2 ∧ b^n*(4*a*b+1)<3*(c+1)^n

/-- Exclude irregular triples in the smaller range at indices four through twenty. -/
def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c≠a+b+2*r → 4 ≤ m → m≤20 →
    b≤640*(m:ℤ)^6 → c≤8*(m:ℤ)^2*b → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n≠Q m

/-- Exclude the remaining regular triples at indices thirteen through twenty. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(m:ℤ)^4 →
    b<a*(n:ℤ)^2 → b^n*(4*a*b+1)<3*(c+1)^n →
    13 ≤ m → m≤20 → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n≠Q m

/-- The unbounded recurrence problem after the finite exclusions. -/
def H4 : Prop :=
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
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    64*a^3*c^4<P n → P n≠Q m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro first small last tail a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    hm bound up short reg wide mn nm est ratio dv seed p q f l i g big hit
  have data : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t))) := by
    obtain ⟨ε,ep,⟨z,x,y,_⟩|⟨z,x,y,_⟩⟩:=seed
    · exact ⟨ε,ep,Or.inl ⟨z,x,y⟩⟩
    exact ⟨ε,ep,Or.inr ⟨z,x,y⟩⟩
  have rg := fun (ec : c=a+b+2*r) =>
    first a b c r s t v U V P Q n m ha ab hr hs ht er es et ec (reg ec)
      hm mn nm est ratio dv data p q f l i g hit
  have above : 21 ≤ m := by
    by_contra! h
    have low : c≤8*(m:ℤ)^2*b := by
      by_contra! k
      exact (by omega : ¬ 20 < m) (wide k).1
    by_cases ec : c=a+b+2*r
    · obtain ⟨lo,cap,pow⟩:=rg ec
      exact last a b c r s t v U V P Q n m ha ab hr hs ht er es et ec (reg ec)
        cap pow lo (by omega) mn nm est ratio dv data p q f l i g hit
    exact small a b c r s t v U V P Q n m ha ab cg hr hs ht er es et ec (by omega)
      (by omega) (short low).1 low mn nm est dv data p q f l i g hit
  exact tail a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et above bound up
    short (fun ec => ⟨reg ec,(rg ec).2⟩) (fun h => (wide h).2) mn nm est ratio dv seed p q f l i g big hit

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
