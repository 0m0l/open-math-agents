import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Regular triples at indices thirteen through twenty

Split the rational approximation search into three ranges. Each proof
uses only the earlier bound on b and integer tests on the convergents
visited by a Stern-Brocot search.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- Exclude regular triples at indices 13 through 16. -/
def H1 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(m:ℤ)^4 →
    13 ≤ m → m≤16 → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n≠Q m

/-- Exclude regular triples at indices 17 and 18. -/
def H2 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(m:ℤ)^4 →
    17 ≤ m → m≤18 → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n≠Q m

/-- Exclude regular triples at indices 19 and 20. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    c=a+b+2*r → b<30*(m:ℤ)^4 →
    19 ≤ m → m≤20 → m<n → n<2*m →
    (4*a*c+1)^(n-m)*a^m<b^m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    (∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) → P n≠Q m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro first middle last a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb
    _ _ hm mx mn nm grow ratio dv seed p q f l i g hit
  by_cases lo : m≤16
  · exact first a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb
      hm lo mn nm grow ratio dv seed p q f l i g hit
  by_cases med : m≤18
  · exact middle a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb
      (by omega) med mn nm grow ratio dv seed p q f l i g hit
  exact last a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb
    (by omega) mx mn nm grow ratio dv seed p q f l i g hit

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
