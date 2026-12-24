import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1
import Mathlib

/-!
# An intersection problem for two second-order recurrences

The common signed representative v of a large extension supplies
the initial value of both recurrences. Each step on the first orbit
multiplies by the square of the Pell unit for ac, and similarly for bc.
The comparison of the two first-kind Chebyshev polynomials controls
the possible indices. An expansion modulo twice the square of c
gives a separate divisibility test on these indices.

The remaining intersection problem H4 involves only the original
triple and two indices. It has no extension or modular root variables.
Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1

/-- Recover the recurrence from one pair and bound the first three steps. -/
def H1 : Prop :=
  ∀ a c d s x z v : ℤ, 0<a → a<c → 8≤c → 0<s → 0<x → 8*c^3<z →
    s^2=a*c+1 → x^2=a*d+1 → z^2=c*d+1 →
    -c<2*v → 2*v<c → (∃ k, v=z+2*c*k) →
    ∃ (n : ℕ) (U : ℤ) (P : ℕ → ℤ), 2 ≤ n ∧ 0<U ∧
      U^2*c=(a*c+1)*(a*v^2+c-a) ∧
      P 0=v ∧ P 1=(2*a*c+1)*v+2*c*U ∧
      (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) ∧ P n=z ∧
      (64*a^3*c^4<z → 4 ≤ n)

/-- Compare the indices and extract the first divisibility condition. -/
def H2 : Prop :=
  ∀ (a b c v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 4 ≤ n → 2 ≤ m →
    U^2*c=(a*c+1)*(a*v^2+c-a) → V^2*c=(b*c+1)*(b*v^2+c-b) →
    P 0=v → P 1=(2*a*c+1)*v+2*c*U →
    (∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) →
    Q 0=v → Q 1=(2*b*c+1)*v+2*c*V →
    (∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) →
    0<P n → P n=Q m →
    3 ≤ m ∧ m<n ∧ n<2*m ∧ (4*a*c+1)^(n-m)*a^m<b^m ∧
    a*(n:ℤ)^3<b*(m:ℤ)^3 ∧ c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V

/-- Determine the initial data and bound c in each case. -/
def H3 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 0<r → 0<s → 0<t → 0<U → 0<V →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    U^2*c=(a*c+1)*(a*v^2+c-a) → V^2*c=(b*c+1)*(b*v^2+c-b) →
    (v^2=1 ∨ v^2=(r*c-s*t)^2) →
    3 ≤ m → m<n → n<2*m → a*(n:ℤ)^3<b*(m:ℤ)^3 →
    c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V →
    ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4)))

/-- Exclude collisions of the two explicitly initialized recurrences. -/
def H4 : Prop :=
  ∀ (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ),
    0<a → a<b → a+b<c → 8≤c → 0<r → 0<s → 0<t →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    3 ≤ m → m<n → n<2*m → (4*a*c+1)^(n-m)*a^m<b^m →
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

private theorem size {a b c r s t : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) :
    8≤c ∧ 0<r*c-s*t ∧ 2*(r*c-s*t)<c := by
  have hc : 0<c := by omega
  have ar : a<r := by nlinarith only [er,mul_lt_mul_of_pos_left ab ha,hr,ha]
  have rb : r<b := by
    nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
      (show 0≤b by omega),show 2≤b by omega,hr]
  have p := mul_pos hs ht
  have q := mul_pos hr hc
  have l : (r*c)^2-(s*t)^2=c^2-(a+b)*c-1 := by
    rw [mul_pow,mul_pow,er,es,et]
    ring
  have w : s*t<r*c := by
    by_contra! h
    nlinarith only [l,pow_le_pow_left₀ q.le h 2,
      mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) hc.le,show 1<c by omega]
  have low : a+b+2*r≤c := by
    apply le_of_mul_le_mul_right _ hc
    nlinarith only [l,pow_le_pow_left₀ p.le (show s*t≤r*c-1 by omega) 2]
  refine ⟨by omega,by omega,?_⟩
  apply lt_of_mul_lt_mul_right _ hc.le
  have two := mul_le_mul_of_nonneg_right (show 2≤r by omega) hc.le
  nlinarith only [l,mul_nonneg (show 0≤r*c-s*t by omega)
    (show 0≤r*c+s*t-2*c by linarith only [p,two]),mul_pos (show 0<a+b by omega) hc]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1_H4_R1.H4 := by
  intro reach compare bound avoid a b c d r s t x y z _ ha ab bc cg _ er es et ex ey ez
    lo xy yz _ _ gap seed
  obtain ⟨v,k,ek,vs⟩ := seed
  have hr : 0<r := by nlinarith only [er,Nat.zero_le (a*b)]
  have hs : 0<s := by nlinarith only [es,Nat.zero_le (a*c)]
  have ht : 0<t := by nlinarith only [et,Nat.zero_le (b*c)]
  have hx : 0<x := by omega
  have hy : 0<y := by omega
  have hz : 0<z := by omega
  zify at ha ab bc cg hr hs ht hx hy hz er es et ex ey ez gap
  obtain ⟨hc,wp,wh⟩ := size ha ab cg hr hs ht er es et
  have vv : -(c:ℤ)<2*v ∧ 2*v<c := by
    rcases vs with one | two
    · have h : v=1 ∨ v= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using one : v^2=(1:ℤ)^2)
      omega
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp two with h | h <;> omega
  have big : 64*(a:ℤ)^3*c^4<z := by
    by_contra! h
    nlinarith only [ez,mul_lt_mul_of_pos_left gap (show 0<(c:ℤ) by omega),
      pow_le_pow_left₀ hz.le h 2]
  have low : 8*(c:ℤ)^3<z := by
    have cp : 0<(c:ℤ) := by omega
    have h : 1≤(a:ℤ)^3*c :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by omega)) (by omega)
    nlinarith only [big,mul_le_mul_of_nonneg_right h (show 0≤(c:ℤ)^3 by positivity),
      show 0<(c:ℤ)^3 by positivity]
  obtain ⟨n,U,P,_,up,eu,p,q,f,pz,bn⟩ :=
    reach a c d s x z v ha (ab.trans bc) hc hs hx low es ex ez vv.1 vv.2 ⟨k,ek⟩
  obtain ⟨m,V,Q,hm,vp,ev,l,i,g,qz,_⟩ :=
    reach b c d t y z v (ha.trans ab) bc hc ht hy low et ey ez vv.1 vv.2 ⟨k,ek⟩
  have hit := pz.trans qz.symm
  obtain ⟨lb,mn,nm,est,ratio,dv⟩ := compare a b c v U V P Q n m ha ab cg hc
    (bn big) hm eu ev p q f l i g (by omega) hit
  have data := bound a b c r s t v U V n m ha ab cg hr hs ht up vp er es et eu ev
    vs lb mn nm ratio dv
  exact False.elim (avoid a b c r s t v U V P Q n m ha ab cg hc hr hs ht er es et
    lb mn nm est ratio dv data p q f l i g (by omega) hit)

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
