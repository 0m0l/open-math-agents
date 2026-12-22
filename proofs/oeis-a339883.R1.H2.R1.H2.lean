import OMAReductions.R_oeis_a339883_R1_H2_R1
import Mathlib

/-!
# A sharp two-point gap for A339883

Credit: @William7743 with OpenAI Codex. Source: https://oeis.org/A339883 .
Sudharsan Rajendiran formalized the problem. In the other branch of this
project @PythonProgrammer77 has a four-input proof of the odd-start
divisibility result, including the case here:
https://github.com/lefttosolve2/open-math-agents/pull/191371 .

Here we give a different argument using only two inputs. Suppose n,m are
coprime, both are 3 modulo 4, and have equal totients not divisible by 8.
If p is the least prime of n and is smaller than the least prime of m,
then n >= m+p^2-1. Equality requires n=p^3 and m prime.

The key calculation is in close_gap. Writing n=pqA, m=rsB with p<r<2p,
one gets s-1=Aa and q-1=Bb. The two quotients are even and b>a. The
identity n-m=pA-rB+AB(b-a) gives a gap immediately. In the progression,
just use the two terms that are 3 modulo 4. Their distance is 12.
-/

namespace PhiPair
open Nat

variable {n m p q r s A B : ℕ}

lemma odd_divisor (odd : Odd n) (dv : p ∣ n) : Odd p :=
  Nat.not_even_iff_odd.mp fun ep =>
    Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ep).trans dv))

lemma remove_first (large : 1 < n) :
    ∃ a v : ℕ, 0 < v ∧ ¬ n.minFac ∣ v ∧ n=n.minFac^(a+1)*v ∧
      n.totient=n.minFac^a*(n.minFac-1)*v.totient := by
  have pp := Nat.minFac_prime large.ne'
  obtain ⟨e,v,ne,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) _ pp.ne_one
  have ep : e ≠ 0 := by
    rintro rfl
    rw [pow_zero,one_mul] at eq
    have dv := Nat.minFac_dvd n
    rw [eq] at dv
    rw [eq] at ne
    exact ne dv
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep
  have vp : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at eq
    omega
  have cp := (pp.coprime_iff_not_dvd.mpr ne).pow_left (a+1)
  exact ⟨a,v,vp,ne,eq,calc
    n.totient = (n.minFac^(a+1)*v).totient := congrArg Nat.totient eq
    _ = _ := by rw [Nat.totient_mul cp,Nat.totient_prime_pow_succ pp]⟩

lemma at_least_five (big : 1 < n) (odd : Odd n) (three : ¬3 ∣ n) : 5 ≤ n.minFac := by
  have hp := (Nat.minFac_prime big.ne').two_le
  have ne : n.minFac ≠ 3 := by
    intro eq
    have h := Nat.minFac_dvd n
    rw [eq] at h
    exact three h
  have ho := odd_divisor odd (Nat.minFac_dvd n)
  rw [Nat.odd_iff] at ho
  omega

lemma next_prime {v : ℕ} (odd : Odd n) (dv : v ∣ n)
    (ne : ¬n.minFac ∣ v) (vb : 1 < v) : n.minFac < v.minFac ∧ Odd v.minFac := by
  have pp := Nat.minFac_prime vb.ne'
  have h := Nat.minFac_dvd v
  have le := Nat.minFac_le_of_dvd pp.two_le (h.trans dv)
  exact ⟨lt_of_le_of_ne le (by intro eq; rw [eq] at ne; exact ne h),odd_divisor odd (h.trans dv)⟩

lemma mod_four_one (h : p%4=1) (a : ℕ) : p^a % 4 = 1 := by
  induction a with
  | zero => rw [pow_zero]; decide
  | succ a ih => rw [pow_succ,Nat.mul_mod,ih,h]

lemma single_info (op : Odd p) (low : 3 ≤ p) (a : ℕ) (modn : (p^a*p)%4=3) :
    ¬4 ∣ p^a*(p-1) ∧ (p^a=1 ∨ p*p ≤ p^a) := by
  have pt : p%4=3 := by
    have oh := Nat.odd_iff.mp op
    by_contra! ne
    have h : p%4=1 := by omega
    rw [Nat.mul_mod,mod_four_one h,h] at modn
    omega
  constructor
  · have oa : Odd (p^a) := op.pow
    rw [Nat.odd_iff] at oa
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,show (p-1)%4=2 by omega]
    omega
  by_cases z : a=0
  · left; rw [z,pow_zero]
  have ge : 2 ≤ a := by
    by_contra! small
    rw [show a=1 by omega,pow_one,Nat.mul_mod,pt] at modn
    omega
  right
  rw [← sq]
  exact Nat.pow_le_pow_right (by omega) ge

lemma twice_minus (op : Odd p) : 2 ∣ p-1 := by
  rw [Nat.odd_iff] at op
  omega

lemma two_labels {A : ℕ} (op : Odd p) (oq : Odd q)
    (mn : (p*q*A)%4=3) (bad : ¬8 ∣ (p-1)*(q-1)*A) :
    4 ∣ (p-1)*(q-1)*A ∧ A ≠ 1 := by
  have de := twice_minus op
  have df := twice_minus oq
  have four : 4 ∣ (p-1)*(q-1)*A :=
    dvd_mul_of_dvd_left (mul_dvd_mul de df) _
  have pe : p%4=3 := by
    by_contra! ne
    rw [Nat.odd_iff] at op
    exact bad (dvd_mul_of_dvd_left (mul_dvd_mul (by omega : 4 ∣ p-1) df) _)
  have qe : q%4=3 := by
    by_contra! ne
    rw [Nat.odd_iff] at oq
    exact bad (dvd_mul_of_dvd_left (mul_dvd_mul de (by omega : 4 ∣ q-1)) _)
  refine ⟨four,?_⟩
  rintro rfl
  rw [mul_one,Nat.mul_mod,pe,qe] at mn
  omega

/-- If 4 does not divide the totient, the input is a prime power with
odd exponent. In the other case the extra multiplicity A must be
nontrivial since two primes congruent to 3 mod 4 give product 1 mod 4. -/
theorem classify (mn : n%4=3) (bad : ¬8 ∣ n.totient) :
    let p := n.minFac
    (¬4 ∣ n.totient ∧ ∃ A : ℕ, n=p*A ∧ n.totient=(p-1)*A ∧ (A=1 ∨ p*p ≤ A)) ∨
    (4 ∣ n.totient ∧ ∃ q A : ℕ, p < q ∧ Odd q ∧ p ≤ A ∧
      n=p*q*A ∧ n.totient=(p-1)*(q-1)*A) := by
  intro p
  have big : 1 < n := by omega
  have no : Odd n := Nat.odd_iff.mpr (by omega)
  have op : Odd p := odd_divisor no (Nat.minFac_dvd n)
  have low : 3 ≤ p := by
    have hp : 2 ≤ p := (Nat.minFac_prime big.ne').two_le
    rw [Nat.odd_iff] at op
    omega
  obtain ⟨a,v,vp,ne,eq,phi⟩ := remove_first big
  by_cases one : v=1
  · rw [one,mul_one,pow_succ] at eq
    rw [one,Nat.totient_one,mul_one] at phi
    have shape := single_info op low a (eq ▸ mn)
    exact .inl ⟨by rw [phi]; exact shape.1,
      p^a,eq.trans (mul_comm _ _),phi.trans (mul_comm _ _),shape.2⟩
  have dv : v ∣ n := ⟨_,eq.trans (mul_comm _ _)⟩
  have vo := odd_divisor no dv
  obtain ⟨b,z,zp,_,ez,pz⟩ := remove_first (by omega : 1 < v)
  let q := v.minFac
  have next := next_prime no dv ne (by omega)
  have oq : Odd q := next.2
  have dz : z ∣ v := ⟨_,ez.trans (mul_comm _ _)⟩
  have zo := odd_divisor vo dz
  have unit : z=1 := by
    by_contra non
    have zt : 2 < z := by rw [Nat.odd_iff] at zo;omega
    apply bad
    rw [phi,pz]
    have de := dvd_mul_of_dvd_right (twice_minus op) (p^a)
    have df := dvd_mul_of_dvd_right (twice_minus oq) (q^b)
    exact mul_dvd_mul de (mul_dvd_mul df (even_iff_two_dvd.mp (Nat.totient_even zt)))
  rw [unit,mul_one] at ez
  rw [unit,Nat.totient_one,mul_one] at pz
  let A := p^a*q^b
  have en : n=p*q*A := by
    calc
      n = p^(a+1)*q^(b+1) := eq.trans (congrArg (p^(a+1)*·) ez)
      _ = _ := by unfold A;rw [pow_succ',pow_succ'];ring
  have et : n.totient=(p-1)*(q-1)*A := by
    rw [phi,pz]
    unfold A p q
    ring
  have shape := two_labels (A:=A) op oq (by rw [← en];exact mn) (by rw [←et];exact bad)
  have an : A ∣ n := ⟨_,en.trans (mul_comm _ _)⟩
  have ap := Nat.pos_of_dvd_of_pos an (by omega)
  have min : p ≤ A := Nat.minFac_le_of_dvd (by have := shape.2;omega) an
  exact .inr ⟨et.symm ▸ shape.1,q,A,next.1,oq,min,en,et⟩

lemma below_first (odd : Odd n) (dv : A ∣ n) (op : Odd r)
    (rp : 1 < r) (close : r < 2*n.minFac) :
    A.Coprime (r-1) := by
  apply Nat.coprime_of_dvd
  intro k kp ka kr
  have kn := ka.trans dv
  have ge := Nat.minFac_le_of_dvd kp.two_le kn
  have twice := (Nat.coprime_two_left.mpr (odd_divisor odd kn)).mul_dvd_of_dvd_of_dvd
    (twice_minus op) kr
  have bound := Nat.le_of_dvd (by omega : 0 < r-1) twice
  omega

lemma prime_power_gap (rp : r.Prime) (cp : n.Coprime m) (p3 : 3 ≤ p) (pr : p < r)
    (nx : n=p*A) (my : m=r*B)
    (ea : A=1 ∨ p*p ≤ A) (eb : B=1 ∨ r*r ≤ B)
    (tot : (p-1)*A=(r-1)*B) :
    m+p*p ≤ n+1 ∧ (m+p*p=n+1 → n=p^3 ∧ m.Prime) := by
  have an : A ∣ n := ⟨p,nx.trans (mul_comm _ _)⟩
  have bm : B ∣ m := ⟨r,my.trans (mul_comm _ _)⟩
  have cop := (cp.of_dvd_left an).of_dvd_right bm
  have dv : B ∣ p-1 := cop.symm.dvd_of_dvd_mul_right
    (show B ∣ (p-1)*A from ⟨r-1,tot.trans (mul_comm _ _)⟩)
  have small := Nat.le_of_dvd (by omega : 0 < p-1) dv
  have bl : B=1 := eb.resolve_right (by
    have := Nat.le_mul_of_pos_left r (by omega : 0 < r)
    omega)
  rw [bl,mul_one] at my tot
  have al : p*p ≤ A := ea.resolve_left (by intro e;rw [e,mul_one] at tot;omega)
  have h : (p-1)*A+A=p*A := by
    rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  refine ⟨by omega,?_⟩
  intro sharp
  have a : A=p*p := by omega
  exact ⟨by rw [nx,a]; ring, my.symm ▸ rp⟩

lemma far_estimate (pp : 1 < p) (rs : r ≤ s) (large : 2*p ≤ r) :
    (p-1)*(r*s) ≤ p*((r-1)*(s-1)) := by
  have v := Nat.mul_le_mul_right s large
  have w := Nat.mul_le_mul_left r (large.trans rs)
  have pr : 1 ≤ r := by omega
  have ps : 1 ≤ s := by omega
  zify [pr,ps,pp.le] at *
  nlinarith

lemma far_gap (p3 : 3 ≤ p) (pq : p < q) (rs : r < s) (large : 2*p ≤ r)
    (nx : n=p*q*A) (my : m=r*s*B)
    (tot : (p-1)*(q-1)*A=(r-1)*(s-1)*B) :
    m+p*A ≤ n := by
  have pp : 1 < p := by omega
  have first : (p-1)*n=p*((p-1)*(q-1)*A)+(p-1)*(p*A) := by
    rw [nx]
    have lq : 1 ≤ q := by omega
    zify [pp.le,lq]
    ring
  have near : (p-1)*m ≤ p*((r-1)*(s-1)*B) := by
    rw [my,← mul_assoc,← mul_assoc p]
    exact Nat.mul_le_mul_right _ (far_estimate pp rs.le large)
  rw [tot] at first
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-1)
  rw [mul_add,first]
  exact Nat.add_le_add_right near _

lemma even_quotient {b : ℕ} (op : Odd A) (oq : Odd q) (eq : q-1=A*b) : 2 ∣ b := by
  apply (Nat.coprime_two_left.mpr op).dvd_of_dvd_mul_left
  rw [← eq]
  exact twice_minus oq

lemma compare_quotients {a b : ℕ} (p3 : 3 ≤ p) (pr : p < r) (ap : 0 < a)
    (ea : 2 ∣ a) (eb : 2 ∣ b) (eq : (p-1)*b=(r-1)*a) :
    a+2 ≤ b ∧ p*b+a=r*a+b := by
  have lt : a < b := by
    by_contra! le
    have h := (Nat.mul_le_mul_left (p-1) le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega : p-1 < r-1) ap)
    omega
  have e1 : (p-1)*b+b=p*b := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  have e2 : (r-1)*a+a=r*a := by rw [←Nat.succ_mul,show (r-1).succ=r by omega]
  omega

/-- If the smaller least prime is p and r<2p, all divisors of a
repeated factor on one side avoid the smaller prime minus one on the
other side. The two quotients are even and differ by at least two. -/
lemma close_gap (cp : n.Coprime m) (no : Odd n) (mo : Odd m)
    (np : n.minFac=p) (mr : m.minFac=r) (p3 : 3 ≤ p) (pr : p < r)
    (near : r < 2*p) (pq : p < q) (rs : r < s) (pa : p ≤ A)
    (qo : Odd q) (so : Odd s)
    (nx : n=p*q*A) (my : m=r*s*B)
    (tot : (p-1)*(q-1)*A=(r-1)*(s-1)*B) :
    m+p*A ≤ n := by
  have an : A ∣ n := ⟨_,nx.trans (mul_comm _ _)⟩
  have bm : B ∣ m := ⟨_,my.trans (mul_comm _ _)⟩
  have cop := (cp.of_dvd_left an).of_dvd_right bm
  have po := odd_divisor no (show p ∣ n by rw [nx];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ro := odd_divisor mo (show r ∣ m by rw [my];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have left := below_first no an ro (by omega : 1 < r) (by omega)
  have right := below_first mo bm po (by omega : 1 < p) (by omega)
  have ds : A ∣ s-1 := left.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right
    (by rw [← tot]; exact dvd_mul_left _ _))
  have dq : B ∣ q-1 := right.dvd_of_dvd_mul_left (cop.symm.dvd_of_dvd_mul_right
    (by rw [tot]; exact dvd_mul_left _ _))
  obtain ⟨a,ea⟩ := ds
  obtain ⟨b,eb⟩ := dq
  have zero : 0 < a := by
    by_contra! h
    rw [show a=0 by omega,mul_zero] at ea
    omega
  have ap : 0 < A := by omega
  have bp : 0 < B := by
    apply Nat.pos_of_dvd_of_pos bm
    have := Nat.odd_iff.mp mo
    omega
  have e : (p-1)*b=(r-1)*a := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ap bp)
    calc
      A*B*((p-1)*b) = (p-1)*(q-1)*A := by rw [eb]; ring
      _ = (r-1)*(s-1)*B := tot
      _ = A*B*((r-1)*a) := by rw [ea]; ring
  obtain ⟨gap,bal⟩ := compare_quotients p3 pr zero
    (even_quotient (odd_divisor no an) so ea) (even_quotient (odd_divisor mo bm) qo eb) e
  have qb : q=B*b+1 := by omega
  have sa : s=A*a+1 := by omega
  have identity : n+r*B+A*B*a=m+p*A+A*B*b := by
    calc
      n+r*B+A*B*a = p*A+r*B+A*B*(p*b+a) := by rw [nx,qb];ring
      _ = p*A+r*B+A*B*(r*a+b) := by rw [bal]
      _ = m+p*A+A*B*b := by rw [my,sa];ring
  have absorb : r*B+A*B*a ≤ A*B*b := by
    calc
      _ ≤ 2*A*B+A*B*a := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : r ≤ 2*A)) _
      _ = A*B*(a+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ gap
  omega

/-- Only two inputs occur here. Unless eight divides the totient, the
integer with smaller least prime p is larger by at least p²-1. -/
theorem oriented (cn : n%4=3) (cm : m%4=3)
    (cop : n.Coprime m) (same : n.totient=m.totient)
    (bad : ¬8 ∣ n.totient) (order : n.minFac < m.minFac) :
    m+n.minFac*n.minFac ≤ n+1 ∧
      (m+n.minFac*n.minFac=n+1 → n=n.minFac^3 ∧ m.Prime) := by
  have oddn := Nat.odd_iff.mpr (by omega : n%2=1)
  have oddm := Nat.odd_iff.mpr (by omega : m%2=1)
  have p3 : 3 ≤ n.minFac := by
    have op := odd_divisor oddn (Nat.minFac_dvd n)
    have hp := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    rw [Nat.odd_iff] at op
    omega
  have badm : ¬8 ∣ m.totient := by rwa [← same]
  rcases classify cn bad with ⟨low,A,nx,phiN,ea⟩|⟨high,q,A,pq,qo,pa,nx,phiN⟩
  · rcases classify cm badm with ⟨_,B,my,phiM,eb⟩|⟨h,_⟩
    · exact prime_power_gap (Nat.minFac_prime (by omega)) cop p3 order nx my ea eb (phiN.symm.trans (same.trans phiM))
    exact (low (same.symm ▸ h)).elim
  rcases classify cm badm with ⟨low,_⟩|⟨_,s,B,rs,so,_,my,phiM⟩
  · exact (low (same ▸ high)).elim
  have eq := phiN.symm.trans (same.trans phiM)
  have large : m+n.minFac*A ≤ n := by
    by_cases far : 2*n.minFac ≤ m.minFac
    · exact far_gap p3 pq rs far nx my eq
    exact close_gap cop oddn oddm rfl rfl p3 order (by omega) pq rs pa qo so nx my eq
  have := Nat.mul_le_mul_left n.minFac pa
  exact ⟨by omega, fun h => False.elim (by omega)⟩

theorem short_pair (cn : n%4=3) (cm : m%4=3) (tn : ¬3 ∣ n) (tm : ¬3 ∣ m)
    (cop : n.Coprime m) (same : n.totient=m.totient)
    (dist : n < m+24) (rev : m < n+24) : 8 ∣ n.totient := by
  have dis : n.minFac ≠ m.minFac := by
    intro ident
    have pm := Nat.minFac_dvd m
    rw [← ident] at pm
    have pd := Nat.minFac_prime (by omega : n ≠ 1)
    have c := (cop.of_dvd_left (Nat.minFac_dvd n)).of_dvd_right pm
    have impossible := c.gcd_eq_one
    rw [Nat.gcd_self] at impossible
    exact pd.ne_one impossible
  by_contra bad
  rcases lt_or_gt_of_ne dis with lt|gt
  · have bound := (oriented cn cm cop same bad lt).1
    have ge := at_least_five (by omega) (show Odd n from Nat.odd_iff.mpr (by omega)) tn
    have sq := Nat.mul_le_mul ge ge
    omega
  have bound := (oriented cm cn cop.symm same.symm (by rwa [← same]) gt).1
  have ge := at_least_five (by omega) (show Odd m from Nat.odd_iff.mpr (by omega)) tm
  have sq := Nat.mul_le_mul ge ge
  omega

lemma twelve (cn : n%4=3) (tn : ¬3 ∣ n) (he : (n+12).totient=n.totient) :
    8 ∣ n.totient := by
  have on := Nat.odd_iff.mpr (by omega : n%2=1)
  have cop : n.Coprime (n+12) := by
    apply Nat.coprime_of_dvd
    intro p pp pd pn
    have h : p ∣ 12 := by simpa using Nat.dvd_sub pn pd
    have ge := (at_least_five (by omega) on tn).trans (Nat.minFac_le_of_dvd pp.two_le pd)
    rcases pp.dvd_mul.mp (show p ∣ 3*4 from h) with ht|hf
    · have := Nat.le_of_dvd (by decide : 0 < 3) ht;omega
    have := Nat.le_of_dvd (by decide : 0 < 4) hf
    omega
  exact short_pair cn (by omega) tn (by omega) cop he.symm (by omega) (by omega)

open OMA.S_oeis_a339883 in
theorem four_terms (start : IsStart n) (three : ¬3 ∣ n) (odd : Odd n) :
    8 ∣ n.totient := by
  obtain ⟨_,s1,s2,s3⟩ := start
  by_cases z : n%4=3
  · exact twelve z three s2
  rw [Nat.odd_iff] at odd
  rw [← s1]
  apply twelve (by omega) (by omega)
  rw [show n+6+12=n+18 by omega,s1,s3]

end PhiPair

theorem OMA.solution : OMA.R_oeis_a339883_R1_H2_R1.H2 := by
  intro x start three odd _
  exact PhiPair.four_terms start three odd
