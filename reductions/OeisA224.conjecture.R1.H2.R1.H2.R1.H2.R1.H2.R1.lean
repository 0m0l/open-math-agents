import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reconstruct the repeated largest prime power in Ordowski's conjecture from its
cofactor, the quotient, a prime divisor and one parity bit. Credit: @ECqwq with Codex.
The parent cofactor formulation and its local sieves are due to @Hennyrick (#5709).
The prime-power square count and CRT come from @HudZah and the cited reductions.
Source: https://oeis.org/A000224
Source: https://github.com/lefttosolve2/open-math-agents/pull/5709

For each m the quotient satisfies 4 m^2 < k a(m)^2 < 10 m^2. Every q dividing
m that is prime gives the tighter k (a(m)q)^2 < (2m(q+1))^2. Each parity
gives a cofactor-only integer whose prime divisors contain every candidate p.
Writing x=p^e, the cleared equation is D x^2=L x+F with D,F positive.
The discriminant gives at most one x per candidate p and parity. Recover the
candidate exponent from x and test that x really is a pure power. Also
p^(e+1) divides F, yielding p^(e-1) <= 64 m^2 for every repeated exponent.
The residual tests are finite for each cofactor; cofactor size is unrestricted.
-/

namespace OrdowskiCofactorRoot
open OeisA224

/-- Without any primality assumption the cleared equation is a positive
quadratic. In particular the positive integral root is unique. -/
theorem reconstruct {m p x A d C c k : ℕ} (xp : 0<x) (cp : 0<C)
    (bd : 1≤A*d) (big : C≤A*c) (localCount : C*d=p*x+c)
    (E : (m*x)^2=k*(A*d)*(A*d-1)+1) :
    let D := (C*m)^2-k*(A*p)^2
    let L := k*A*p*(2*A*c-C)
    let F := k*A*c*(A*c-C)+C^2
    0<D ∧ D*x^2=L*x+F ∧
    (L^2+4*D*F).sqrt^2=L^2+4*D*F ∧ L+(L^2+4*D*F).sqrt=2*D*x ∧
    x=(L+(L^2+4*D*F).sqrt)/(2*D) := by
  let D := (C*m)^2-k*(A*p)^2
  let L := k*A*p*(2*A*c-C)
  let F := k*A*c*(A*c-C)+C^2
  change 0<D ∧ D*x^2=L*x+F ∧ _ ∧ _
  have ef : (m*x)^2+k*(A*d)=k*(A*d)^2+1 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel bd)]
  have clear : (C*m)^2*x^2+k*A*C*(p*x+c)=k*A^2*(p*x+c)^2+C^2 := by
    rw [←localCount]
    linear_combination C^2*ef
  have hc : C≤2*A*c := by nlinarith only [big,Nat.zero_le (A*c)]
  have pre : (C*m)^2*x^2=k*(A*p)^2*x^2+L*x+F := by
    dsimp [L,F]
    zify [big,hc] at clear ⊢
    linarith only [clear]
  have fp : 0<F := by dsimp [F]; positivity
  have gap : k*(A*p)^2<(C*m)^2 := by
    by_contra! h
    have bad := Nat.mul_le_mul_right (x^2) h
    omega
  have dq : D*x^2=L*x+F := by
    have dg : D+k*(A*p)^2=(C*m)^2 := Nat.sub_add_cancel gap.le
    nlinarith only [pre,congrArg (fun z : ℕ => z*x^2) dg]
  have dp : 0<D := Nat.sub_pos_of_lt gap
  have gx : L≤D*x := by
    by_contra! small
    have more := Nat.mul_lt_mul_of_pos_right small xp
    nlinarith only [more,dq,fp]
  have pos : L≤2*D*x := by nlinarith only [gx,Nat.zero_le (D*x)]
  have delta : (2*D*x-L)^2=L^2+4*D*F := by
    zify [pos] at dq ⊢
    linear_combination 4*(D:ℤ)*dq
  have root : (L^2+4*D*F).sqrt=2*D*x-L := by rw [←delta,pow_two,Nat.sqrt_eq]
  refine ⟨dp,dq,by rw [root,delta],by rw [root,Nat.add_sub_of_le pos],?_⟩
  change x=(L+(L^2+4*D*F).sqrt)/(2*D)
  rw [root,Nat.add_sub_of_le pos,Nat.mul_div_cancel_left _ (by positivity)]

theorem prime_sieve {p e m k A d c : ℕ} (pr : p.Prime) (p3 : 3≤p) (ep : 2≤e)
    (a2 : 2≤A) (cval : c=if Even e then p+2 else 2*p+1)
    (hf : 2*(p+1)*d=p*p^e+c) (E : (m*p^e)^2=k*(A*d)*(A*d-1)+1)
    (dp : 0<d) :
    (if Even e then p ∣ k*A*(A-1)+1 else p ∣ k*A*(A-2)+4) := by
  have e1 : (m*p^e)^2+k*(A*d)=k*(A*d)^2+1 := by
    have bp : 1≤A*d := Nat.mul_pos (by omega) dp
    nlinarith only [E,congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel bp)]
  have ec := congrArg (fun t : ℕ => (t:ZMod p)) e1
  have hc := congrArg (fun t : ℕ => (t:ZMod p)) hf
  subst c
  by_cases even : Even e
  · rw [if_pos even] at hc ⊢
    push_cast at ec hc
    simp [zero_pow (show e≠0 by omega)] at ec hc
    have : Fact p.Prime := ⟨pr⟩
    have two : (2:ZMod p)≠0 := by
      intro h
      have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have pe : p=2 := (Nat.dvd_prime_two_le Nat.prime_two pr.two_le).mp dvd
      omega
    have one : (d:ZMod p)=1 := by
      apply mul_left_cancel₀ two
      simpa only [mul_one] using hc
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub (show 1≤A by omega)]
    rw [one,mul_one] at ec
    linear_combination -ec
  · rw [if_neg even] at hc ⊢
    push_cast at ec hc
    simp [zero_pow (show e≠0 by omega)] at ec hc
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub a2]
    linear_combination -4*ec - (k:ZMod p)*A*(A*(2*d+1)-2)*hc

theorem quotient_bound {p x m A d c k : ℕ} (p3 : 3≤p) (b4 : 4≤A*d)
    (hf : 2*(p+1)*d=p*x+c) (E : (m*x)^2=k*(A*d)*(A*d-1)+1) :
    k*A^2<10*m^2 := by
  have localRat : 3*x≤8*d := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ (by omega)
    nlinarith only [congrArg (fun z : ℕ => 3*z) hf,Nat.mul_le_mul_right d p3,Nat.zero_le c]
  have eq := congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel (show 1≤A*d by omega))
  have strong : 3*k*(A*d)^2<4*(m*x)^2 := by
    nlinarith only [E,eq,Nat.mul_le_mul_left (k*(A*d)) b4]
  apply Nat.lt_of_mul_lt_mul_right (a:=27*d^2)
  have sq := Nat.pow_le_pow_left localRat 2
  nlinarith only [Nat.mul_lt_mul_of_pos_right strong (by decide : 0<9),
    Nat.mul_le_mul_left (4*m^2) sq,Nat.zero_le (m^2*d^2)]

theorem quotient_floor {p e m A d c k : ℕ} (p3 : 3≤p) (he : 2≤e)
    (b4 : 4≤A*d) (cm : c≤2*p+1) (kp : 0<k)
    (hf : 2*(p+1)*d=p*p^e+c) (E : (m*p^e)^2=k*(A*d)*(A*d-1)+1) :
    4*m^2<k*A^2 := by
  have big := Nat.pow_le_pow_right (show 0<p by omega) he
  have clt : c<p^e := by nlinarith only [big,cm,Nat.mul_le_mul_right p p3,p3]
  have small : 2*d<p^e := by
    by_contra! h
    have := Nat.mul_le_mul_left (p+1) h
    nlinarith only [this,clt,hf]
  have E' : (m*p^e)^2<k*(A*d)^2 := by
    have eq := congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel (show 1≤A*d by omega))
    nlinarith only [E,eq,Nat.mul_le_mul_left (A*d) kp,b4]
  apply Nat.lt_of_mul_lt_mul_right (a:=d^2)
  nlinarith only [E',Nat.mul_le_mul_left (m^2) (Nat.pow_le_pow_left small.le 2)]

theorem cofactor_ceiling {A k p m q : ℕ} (lo : q≤p)
    (h : k*(A*p)^2<(2*(p+1)*m)^2) (qp : 0<q) :
    k*(A*q)^2<(2*(q+1)*m)^2 := by
  have shift : (p+1)*q≤(q+1)*p := by nlinarith only [lo]
  have lower := Nat.mul_lt_mul_of_pos_right h (pow_pos qp 2)
  have upper := Nat.mul_le_mul_left ((2*m)^2) (Nat.pow_le_pow_left shift 2)
  apply Nat.lt_of_mul_lt_mul_right (a:=p^2)
  nlinarith only [lower,upper]

theorem power_filter {p e m A k c : ℕ} (p3 : 3≤p) (he : 2≤e) (mp : 1 < m)
    (cmax : c≤2*p+1) (kb : k*A^2<10*m^2)
    (eqn : ((2*(p+1)*m)^2-k*(A*p)^2)*(p^e)^2 =
      k*A*p*(2*A*c-2*(p+1))*p^e + (k*A*c*(A*c-2*(p+1))+(2*(p+1))^2)) :
    p^(e+1) ∣ k*A*c*(A*c-2*(p+1))+(2*(p+1))^2 ∧ p^(e-1)≤64*m^2 := by
  let F := k*A*c*(A*c-2*(p+1))+(2*(p+1))^2
  have more : p^(e+1) ∣ ((2*(p+1)*m)^2-k*(A*p)^2)*(p^e)^2 := by
    apply dvd_mul_of_dvd_right _ _
    rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)
  have term : p^(e+1)∣k*A*p*(2*A*c-2*(p+1))*p^e := by
    refine ⟨k*A*(2*A*c-2*(p+1)),?_⟩
    rw [pow_succ]; ring
  rw [eqn] at more
  have fv : p^(e+1)∣F := (Nat.dvd_add_right term).mp more
  have positive : 0<F := by dsimp [F]; positivity
  have pSquare : (2*(p+1))^2≤8*p^2 := by nlinarith only [Nat.mul_le_mul_right p p3,p3]
  have cSquare : c^2≤6*p^2 := by
    nlinarith only [Nat.pow_le_pow_left cmax 2,Nat.mul_le_mul_right p p3,p3]
  have height : F≤64*m^2*p^2 := by
    have drop := Nat.mul_le_mul_left (k*A*c) (Nat.sub_le (A*c) (2*(p+1)))
    have termBound := Nat.mul_le_mul kb.le cSquare
    have absorb := Nat.mul_le_mul_right (p^2) (Nat.pow_le_pow_left (show 2 ≤ m by omega) 2)
    dsimp [F]
    nlinarith only [drop,termBound,pSquare,absorb]
  refine ⟨fv,?_⟩
  have bound := (Nat.le_of_dvd positive fv).trans height
  rw [show e+1=(e-1)+2 by omega,pow_add] at bound
  exact Nat.le_of_mul_le_mul_right bound (pow_pos (by omega) _)

end OrdowskiCofactorRoot

open OeisA224
namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m k p : ℕ,
  let A := a m
  let C := 2*(p+1)
  let c := p+2
  let D := (C*m)^2-k*(A*p)^2
  let L := k*A*p*(2*A*c-C)
  let F := k*A*c*(A*c-C)+C^2
  let Q := L^2+4*D*F
  let x := (L+Q.sqrt)/(2*D)
  let e := x.factorization p
  1 < m → p.Prime → m.Coprime p → Odd (m*x) → 5≤(m*x).primeFactors.card →
  (∀ q∈(m*x).primeFactors,q≤p) →
  (∃ q∈(m*x).primeFactors,q<16*(2^(m*x).primeFactors.card)^3) →
  0<k → 4*m^2<k*A^2 → k*A^2<10*m^2 →
  (∀ q∈m.primeFactors,k*(A*q)^2<(2*(q+1)*m)^2) → p∣k*A*(A-1)+1 →
  0<D → Q.sqrt^2=Q → 2*D∣L+Q.sqrt →
  2≤e → Even e → p^(e+1)∣F → p^(e-1)≤64*m^2 →
  (e=2 → a (p^2) ∣ 16*m^4+1-m^2) → x≠p^e

def H2 : Prop := ∀ m k p : ℕ,
  let A := a m
  let C := 2*(p+1)
  let c := 2*p+1
  let D := (C*m)^2-k*(A*p)^2
  let L := k*A*p*(2*A*c-C)
  let F := k*A*c*(A*c-C)+C^2
  let Q := L^2+4*D*F
  let x := (L+Q.sqrt)/(2*D)
  let e := x.factorization p
  1 < m → p.Prime → m.Coprime p → Odd (m*x) → 5≤(m*x).primeFactors.card →
  (∀ q∈(m*x).primeFactors,q≤p) →
  (∃ q∈(m*x).primeFactors,q<16*(2^(m*x).primeFactors.card)^3) →
  0<k → 4*m^2<k*A^2 → k*A^2<10*m^2 →
  (∀ q∈m.primeFactors,k*(A*q)^2<(2*(q+1)*m)^2) → p∣k*A*(A-2)+4 →
  0<D → Q.sqrt^2=Q → 2*D∣L+Q.sqrt →
  2≤e → ¬Even e → p^(e+1)∣F → p^(e-1)≤64*m^2 →
  (e=3 → m^6+11*m^2 ≡ 39*m^4+1 [MOD a (p^3)]) → x≠p^e

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p e hm prime cop he odd card largest small _ _ squareTest cubeTest first second
  let A := a m
  let d := a (p^e)
  let C := 2*(p+1)
  let c := if Even e then p+2 else 2*p+1
  have ap : 2≤A := OMA.R_OeisA224_conjecture_R1.two_le_a m hm
  have ep : 0<e := by omega
  have pwe : 2≤p^e := prime.two_le.trans (Nat.le_pow ep)
  have dp : 2≤d := OMA.R_OeisA224_conjecture_R1.two_le_a _ pwe
  have po := Odd.of_dvd_nat odd (dvd_mul_of_dvd_right (dvd_pow_self p ep.ne') m)
  have p3 : 3≤p := by have := prime.two_le; obtain ⟨j,h⟩ := po; omega
  have b4 : 4≤A*d := by have := Nat.mul_le_mul ap dp; omega
  have cp : (A*d).Coprime (A*d-1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨first,second⟩
  have n2 : 2 ≤ m*p^e := by have := Nat.mul_le_mul hm pwe; omega
  have npos : 1≤(m*p^e)^2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' npos).mp both.symm
  change (m*p^e)^2-1=A*d*(A*d-1)*k at hk
  have E : (m*p^e)^2=k*(A*d)*(A*d-1)+1 := by
    rw [mul_comm k,mul_right_comm]
    omega
  have kp : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,zero_mul,zero_mul] at E
    nlinarith only [E,Nat.pow_le_pow_left n2 2]
  have hf : C*d=p*p^e+c := OMA.RoughSquares.cleared p e prime po
  have cb : C≤A*c := by
    have low : p+1≤c := by dsimp [c]; split <;> omega
    exact Nat.mul_le_mul ap low
  have cm : c≤2*p+1 := by dsimp [c]; split <;> omega
  let D := (C*m)^2-k*(A*p)^2
  let L := k*A*p*(2*A*c-C)
  let F := k*A*c*(A*c-C)+C^2
  let Q := L^2+4*D*F
  have reconstructed := OrdowskiCofactorRoot.reconstruct (pow_pos prime.pos e) (show 0<C by dsimp [C]; omega)
    (show 1≤A*d by omega) cb hf E
  obtain ⟨dg,quadr,perfect,full,rx⟩ := reconstructed
  have root : (L+Q.sqrt)/(2*D)=p^e := rx.symm
  have divides : 2*D∣L+Q.sqrt := ⟨p^e,full⟩
  have kb := OrdowskiCofactorRoot.quotient_bound p3 b4 hf E
  have floorK := OrdowskiCofactorRoot.quotient_floor p3 he b4 cm kp hf E
  have capK (q : ℕ) (mem : q∈m.primeFactors) : k*(A*q)^2<(2*(q+1)*m)^2 := by
    have mem' : q∈(m*p^e).primeFactors := by
      rw [Nat.primeFactors_mul (by omega : m≠0) (pow_ne_zero _ prime.ne_zero)]
      exact Finset.mem_union_left _ mem
    exact OrdowskiCofactorRoot.cofactor_ceiling (largest q mem') (Nat.sub_pos_iff_lt.mp dg)
      (Nat.prime_of_mem_primeFactors mem).pos
  have sieve := OrdowskiCofactorRoot.prime_sieve prime p3 he ap (show c=_ from rfl) hf E (by omega)
  obtain ⟨pfilter,height⟩ := OrdowskiCofactorRoot.power_filter p3 he hm cm kb quadr
  by_cases ev : Even e
  · have chosen := h1 m k p
    dsimp only at chosen
    rw [←(show c=p+2 from if_pos ev)] at chosen
    rw [root, Nat.factorization_pow_self prime] at chosen
    rw [if_pos ev] at sieve
    exact chosen hm prime cop odd card largest small kp floorK kb capK sieve dg perfect divides
      he ev pfilter height squareTest rfl
  · have chosen := h2 m k p
    dsimp only at chosen
    rw [←(show c=2*p+1 from if_neg ev)] at chosen
    rw [root, Nat.factorization_pow_self prime] at chosen
    rw [if_neg ev] at sieve
    exact chosen hm prime cop odd card largest small kp floorK kb capK sieve dg perfect divides
      he ev pfilter height cubeTest rfl

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
