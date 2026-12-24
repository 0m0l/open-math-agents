import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Largest prime occurring once in the square-residue conjecture, OEIS A000224.
Credit: @ECqwq, with Codex. The prime-power formula and CRT are due to
@HudZah and the authors of the imported reductions. The two cofactor tests
were established by @davidNbreslauer in desk note 547989; note 547993 gives
an earlier upper bound on the divisor. The parent step is by @Hennyrick.
The fixed-support argument of #9720 and the Pell normalization in #121117
are antecedents of the height bounds and orbit computation. Earlier finite
squarefree searches and the non-effective fixed-support finiteness theorem
are recorded in formal-conjectures issues 8766 and 8773.
Source: https://oeis.org/A000224
Source: https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H2.R1.H1
Source: https://github.com/lefttosolve2/open-math-agents/pull/9720
Source: https://github.com/lefttosolve2/open-math-agents/pull/121117
Source: https://github.com/google-deepmind/formal-conjectures/issues/8766
Source: https://github.com/google-deepmind/formal-conjectures/issues/8773

At arbitrary squarefree support r>=3, prefix gaps give
n <= (2r*4^r)^((3^r-1)/2). The separate five-prime step has a finite Pell
certificate. With arbitrary exponents, a prime with exponent one contributes
one scale, other primes two. For their total t, a solution satisfies
n <= (64*27^r)^((3^t-1)/2) by bounding the product of the denominators
from the smaller scales at each threshold.
For n=mp, A=a(m), d=(p+1)/2, division of the second cofactor residual
also gives 4*A*d < 17*m^2 and 2*p < 17*3^omega(m)*m. At every fixed
support size the possible extensions therefore grow at most linearly in m.
-/

/- Two exact divisor tests for adjoining an odd prime with exponent one. -/
namespace OrdowskiCofactorPair

/-- Modulo A*d−1, the inverse of A is d and A*p=2−A. -/
theorem second_test {m p A d : ℕ} (ha : 2≤A) (hd : 0<d) (pd : p+1=2*d) :
    (m*p)^2 ≡ 1 [MOD A*d-1] ↔ m^2*(A-2)^2 ≡ A^2 [MOD A*d-1] := by
  let N := A*d-1
  have ap : 0<A*d := Nat.mul_pos (by omega) hd
  have pred : A*d=N+1 := (Nat.sub_add_cancel ap).symm
  have ad : (A:ZMod N)*d=1 := calc
    _ = ((N+1:ℕ):ZMod N) := by simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod N)) pred
    _ = 1 := by simp
  have pe : (p:ZMod N)+1=2*d := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod N)) pd
  have rel : (A:ZMod N)*p=2-A := by linear_combination (A:ZMod N)*pe+2*ad
  have id : (m:ZMod N)^2*(A-2)^2=(A:ZMod N)^2*(m*p)^2 := calc
    _ = (m:ZMod N)^2*(2-A)^2 := by ring
    _ = _ := by rw [←rel]; ring
  change (m*p)^2 ≡ 1 [MOD N] ↔ m^2*(A-2)^2 ≡ A^2 [MOD N]
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff]
  push_cast [Nat.cast_sub ha]
  rw [id]
  constructor
  · intro eq; rw [eq,mul_one]
  · intro eq
    have inv (x : ZMod N) : (d:ZMod N)^2*(A^2*x)=x := calc
      _ = ((A:ZMod N)*d)^2*x := by ring
      _ = x := by rw [ad]; ring
    have mult := congrArg (fun t : ZMod N => (d:ZMod N)^2*t) eq
    simpa only [inv,show (d:ZMod N)^2*A^2=1 by rw [←mul_pow,mul_comm,ad]; ring] using mult

/-- For each divisor d of m²−1, put h=(m²−1)/d.  The first test is now a division by A alone. -/
theorem first_test {m p A d h : ℕ} (hm : 0 < m) (hd : 0<d)
    (pd : p+1=2*d) (factor : d*h=m^2-1) :
    (m*p)^2 ≡ 1 [MOD A*d] ↔ A ∣ 4*m^2*(d-1)+h := by
  have pp : 0<p := by omega
  have npos : 1≤(m*p)^2 := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos hm pp) _)
  have mpos : 1 ≤ m^2 := Nat.succ_le_of_lt (pow_pos hm _)
  have formula : (m*p)^2-1=d*(4*m^2*(d-1)+h) := by
    zify [mpos,npos,hd] at pd factor ⊢
    rw [show (p:ℤ)=2*d-1 by linarith only [pd]]
    linear_combination -factor
  calc
    _ ↔ 1 ≡ (m*p)^2 [MOD A*d] := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    _ ↔ _ := by
      rw [Nat.modEq_iff_dvd' npos,formula,Nat.mul_comm A d]
      exact Nat.mul_dvd_mul_iff_left hd


/-- The second test has a much smaller representative after one polynomial division. -/
theorem short_residual {m A d h : ℤ} (factor : d*h=m^2-1) :
    (A*d-1 ∣ m^2*(A-2)^2-A^2) ↔ (A*d-1 ∣ 4*(m^2-A)+(A-4)*h) := by
  have e : m^2*(A-2)^2-A^2 = 4*(m^2-A)+(A-4)*h+(A*d-1)*((A-4)*h) := by
    linear_combination -A*(A-4)*factor
  rw [e,dvd_add_left (dvd_mul_right _ _)]

/-- Every possible extension has d < (17/4)m²/A; this grows linearly in m at fixed support. -/
theorem linear_bound {m A d h : ℤ} (hm : 2 ≤ m) (ha : 2≤A) (am : A ≤ m)
    (hd : 1≤d) (hh : 0≤h) (factor : d*h=m^2-1)
    (test : A*d-1 ∣ m^2*(A-2)^2-A^2) : 4*A*d<17*m^2 := by
  have ht : h ≤ m^2-1 := by nlinarith only [factor,mul_le_mul_of_nonneg_right hd hh]
  let G := 4*(m^2-A)+(A-4)*h
  have gp : 0<G := by
    dsimp [G]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hh,ht,am,
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m by omega),hm]
  have upper := Int.le_of_dvd gp ((short_residual factor).mp test)
  change A*d-1≤4*(m^2-A)+(A-4)*h at upper
  have parent : A*d < 4*m^2+A*h := by linarith only [upper,ha,hh]
  by_contra! bad
  have hp : 0 < m := by omega
  have left : 17*m ≤ 4*d := by
    apply le_of_mul_le_mul_left (a:=m) _ hp
    nlinarith only [bad,mul_le_mul_of_nonneg_right am (show 0≤d by omega)]
  have right : m<4*h := by
    by_contra! large
    nlinarith only [bad,parent,mul_le_mul_of_nonneg_right am hh,mul_le_mul_of_nonneg_left large hp.le]
  nlinarith only [mul_lt_mul_of_pos_left right (show 0<17*m by omega),
    mul_le_mul_of_nonneg_right left (show 0≤4*h by omega),factor,sq_nonneg m]


theorem divisor_size {m A d h : ℕ} (hm : 2 ≤ m) (ha : 2≤A) (am : A ≤ m)
    (hd : 0<d) (factor : d*h=m^2-1) (test : m^2*(A-2)^2 ≡ A^2 [MOD A*d-1]) :
    4*A*d<17*m^2 := by
  have mp : 1 ≤ m^2 := (by decide : 1≤2^2).trans (Nat.pow_le_pow_left hm 2)
  have ap : 1≤A*d := Nat.mul_pos (by omega) hd
  have f := congrArg (fun z : ℕ => (z:ℤ)) factor
  push_cast [Nat.cast_sub mp] at f
  have dv := Nat.modEq_iff_dvd.mp test.symm
  push_cast [Nat.cast_sub ap,Nat.cast_sub ha] at dv
  exact_mod_cast linear_bound (by exact_mod_cast hm) (by exact_mod_cast ha) (by exact_mod_cast am)
    (by exact_mod_cast hd) (Int.natCast_nonneg h) f dv
end OrdowskiCofactorPair

/- Quantitative control of the largest prime extension, uniformly in its cofactor. -/
namespace OrdowskiCofactorPair
open OeisA224

theorem count_ratio {m : ℕ} (odd : Odd m) : m ≤ 3^m.primeFactors.card*a m := by
  have nz : m≠0 := by rintro rfl; simp at odd
  have prodA : a m=∏ p ∈ m.primeFactors,a (p^(m.factorization p)) := by
    apply Nat.multiplicative_factorization a _ OeisA224.a_1 nz
    intro x y cp
    by_cases hx : x=0
    · subst x; have := (show y=1 by simpa using cp); simp [this,OeisA224.a_1]
    by_cases hy : y=0
    · subst y; have := (show x=1 by simpa using cp); simp [this,OeisA224.a_1]
    exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) cp
  have per {p : ℕ} (hp : p∈m.primeFactors) (e : ℕ) : p^e ≤ 3*a (p^e) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have od := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
    have lo := prime.two_le
    have formula := OMA.RoughSquares.cleared p e prime od
    apply Nat.le_of_mul_le_mul_left (c:=p) _ prime.pos
    nlinarith only [formula,Nat.zero_le (if Even e then p+2 else 2*p+1),
      Nat.mul_le_mul_right (a (p^e)) lo]
  have pr := Finset.prod_le_prod' (s:=m.primeFactors) (fun p h => per h (m.factorization p))
  rw [← Nat.prod_primeFactors_pow_factorization nz,Finset.prod_mul_distrib,←prodA] at pr
  simpa using pr

theorem prime_size {m A d p : ℕ}
    (ratio : m ≤ 3^m.primeFactors.card*A) (pd : p+1=2*d) (bound : 4*A*d<17*m^2) :
    2*p<17*3^m.primeFactors.card*m := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  have v := Nat.mul_le_mul_left (17*m) ratio
  nlinarith only [bound,v,congrArg (fun z : ℕ => 2*A*z) pd,Nat.zero_le A]

/-- For any B, B^ω(m) pays a fixed cost for the factors below B; the others are covered by m. -/
theorem support_product {m : ℕ} (nz : m≠0) (B : ℕ) (bp : 0<B) :
    B^m.primeFactors.card ≤ B^B*m := by
  classical
  let F := m.primeFactors
  let low := F.filter (·<B)
  have less : low.card≤B := (Finset.card_le_card (show low⊆Finset.range B from
    fun x h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range B)
  have pt (p : ℕ) (h : p∈F) : B≤(if p<B then B else 1)*p := by
    have hp := (Nat.prime_of_mem_primeFactors h).pos
    split
    · exact Nat.le_mul_of_pos_right B hp
    · simpa using (by omega : B≤p)
  have bound := Finset.prod_le_prod' (s:=F) pt
  rw [Finset.prod_mul_distrib,Finset.prod_const] at bound
  have mul : (∏ p∈F, if p<B then B else 1)=B^low.card := by
    rw [←Finset.prod_filter]; simp [low]
  have primes : (∏ p∈F,p) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.prod_primeFactors_dvd m)
  rw [mul] at bound
  exact bound.trans (Nat.mul_le_mul (Nat.pow_le_pow_right bp less) primes)

/-- Consequently p=O_t(m^(1+1/t)) for each positive integer t. -/
theorem extension_powers {m p : ℕ} (mz : m≠0)
    (linear : 2*p<17*3^m.primeFactors.card*m) (t : ℕ) :
    p^t≤9^t*(3^t)^(3^t)*m^(t+1) := by
  have sm : p ≤ 9*3^m.primeFactors.card*m := by
    nlinarith only [linear,Nat.zero_le (3^m.primeFactors.card*m)]
  have raised := Nat.pow_le_pow_left sm t
  have swap : (3^m.primeFactors.card)^t=(3^t)^m.primeFactors.card := by rw [←pow_mul,mul_comm,pow_mul]
  rw [mul_pow,mul_pow,swap] at raised
  have cut := support_product mz (3^t) (by positivity)
  calc
    p^t ≤ 9^t*(3^t)^m.primeFactors.card*m^t := raised
    _ ≤ 9^t*((3^t)^(3^t)*m)*m^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cut)
    _ = _ := by rw [pow_succ]; ring

end OrdowskiCofactorPair

namespace OrdowskiSquarefreeHeight



private theorem product_le_inflate (l : List ℕ) : l.prod ≤ (l.map (·+1)).prod := by
  induction l with
  | nil => simp 
  | cons u l ih =>
    change u*l.prod ≤ (u+1)*(l.map (·+1)).prod
    exact Nat.mul_le_mul (by omega) ih

private theorem bernoulli (x : ℕ) (l : List ℕ) (lower : ∀ u ∈ l, x≤u) :
    (x+1)*((l.map (·+1)).prod)^2 ≤ (x+1)*l.prod^2 + (2*l.length)*((l.map (·+1)).prod)^2 := by
  induction l with
  | nil => simp 
  | cons u l ih =>
    have xu := lower u (by simp)
    have rest := ih (fun v hv => lower v (by simp [hv]))
    let W := (l.map (·+1)).prod
    let V := l.prod
    have vw : V^2 ≤ W^2 := Nat.pow_le_pow_left (product_le_inflate l) 2
    have one : (x+1)*(2*u+1) ≤ 2*(u+1)^2 := by
      nlinarith only [Nat.mul_le_mul_right (2*u+1) (Nat.succ_le_succ xu),Nat.zero_le u]
    have tail := Nat.mul_le_mul_left ((u+1)^2) rest
    change (u+1)^2*((x+1)*W^2) ≤ _ at tail
    have term := Nat.mul_le_mul one vw
    change (x+1)*((u+1)*W)^2 ≤ (x+1)*(u*V)^2 + (2*(l.length+1))*((u+1)*W)^2
    dsimp only [W,V] at *
    nlinarith only [tail,term]

theorem gap {S P B x a k : ℕ} (l : List ℕ) (sp : 0<S) (lower : ∀ u ∈ l, x≤u)
    (vp : 0<l.prod) (ap : 1<a) (kp : 0<k)
    (N : (P*l.prod)^2 = a*(a-1)*k+1) (A : S*a=B*(l.map (·+1)).prod)
    (extra : B*l.prod+S ≤ B*(l.map (·+1)).prod) :
    k*B^2 < (S*P)^2 ∧ (x+1)*(S*P)^2 ≤ (x+1)*(k*B^2) + 2*l.length*(S*P)^2 := by
  let V := l.prod
  let W := (l.map (·+1)).prod
  let D := (S*P)^2
  have wp : 0<W := lt_of_lt_of_le vp (product_le_inflate l)
  have pred : a-1+1=a := by omega
  have eb : B*V ≤ S*(a-1) := by
    change B*l.prod ≤ _
    nlinarith only [extra,A,congrArg (fun z => S*z) pred]
  have nsmall : (P*V)^2 ≤ k*a^2 := by
    change (P*l.prod)^2 ≤ _
    nlinarith only [N,congrArg (fun z => z*(a*k)) pred,Nat.mul_pos (show 0<a by omega) kp]
  have nlarge : k*(a-1)^2 < (P*V)^2 := by
    change _ < (P*l.prod)^2
    nlinarith only [N,congrArg (fun z => z*((a-1)*k)) pred,Nat.zero_le ((a-1)*k)]
  have gap' : k*B^2 < D := by
    apply Nat.lt_of_mul_lt_mul_right (a := V^2)
    have q := Nat.mul_le_mul_left k (Nat.pow_le_pow_left eb 2)
    dsimp only [D]
    nlinarith only [q,Nat.mul_lt_mul_of_pos_left nlarge (pow_pos sp 2)]
  have near : D*V^2 ≤ (k*B^2)*W^2 := by
    have eqA : S*a=B*W := A
    dsimp only [D]
    nlinarith only [Nat.mul_le_mul_left (S^2) nsmall,congrArg (fun z => k*z^2) eqA]
  have bern := bernoulli x l lower
  change (x+1)*W^2 ≤ (x+1)*V^2 + 2*l.length*W^2 at bern
  refine ⟨gap',?_⟩
  change (x+1)*D ≤ (x+1)*(k*B^2) + 2*l.length*D
  apply Nat.le_of_mul_le_mul_right (c := W^2) _ (pow_pos wp _)
  nlinarith only [Nat.mul_le_mul_left D bern,Nat.mul_le_mul_left (x+1) near]


theorem extra (S B x : ℕ) (l : List ℕ) (low : S≤B*l.prod) :
    B*(x::l).prod+S ≤ B*(((x::l).map (·+1)).prod) := by
  have bound := Nat.mul_le_mul_left (B*(x+1)) (product_le_inflate l)
  change B*(x*l.prod)+S≤B*((x+1)*(l.map (·+1)).prod)
  nlinarith only [bound,low]

private theorem lower_product (l : List ℕ) (h : ∀ x ∈ l, 3 ≤ x) : 3^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y m => h y (List.mem_cons_of_mem _ m))

private theorem scale_le {r : ℕ} (h : 3 ≤ r) : 2^r ≤ 3^(r-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 3+m-1=2+m by omega, pow_add, pow_add]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2≤3) m)

/-- The integer gap gives a constructive bound on the next factor after an ordered prefix. -/
theorem next_factor {r j P B x a k : ℕ} (tail : List ℕ)
    (length : j+(x::tail).length=r) (three : 3≤r) (prefixLower : 3^j≤B)
    (large : ∀ y∈x::tail,3≤y) (first : ∀ y∈tail,x≤y) (ap : 1<a) (kp : 0<k)
    (E : (P*(x::tail).prod)^2=a*(a-1)*k+1) (A : 2^r*a=B*(((x::tail).map (·+1)).prod)) :
    k*B^2 < (2^r*P)^2 ∧ x+1 ≤ 2*(x::tail).length*(2^r*P)^2 := by
  have low := lower_product tail (fun y h => large y (List.mem_cons_of_mem _ h))
  have hlen : j + tail.length = r-1 := by simp only [List.length_cons] at length; omega
  have enough : 2^r≤B*tail.prod := calc
    2^r ≤ 3^(r-1) := scale_le three
    _ = 3^j*3^tail.length := by rw [← pow_add, hlen]
    _ ≤ B*tail.prod := Nat.mul_le_mul prefixLower low
  have pos : 0 < (x::tail).prod := List.prod_pos (fun y h => by have := large y h; omega)
  have g := gap (x::tail) (S:=2^r) (by positivity) (fun y h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · exact first y h) pos ap kp E A (extra _ _ _ _ enough)
  have one := Nat.mul_le_mul_left (x+1) (Nat.succ_le_of_lt g.1)
  have le := g.2
  rw [Nat.mul_succ] at one
  exact ⟨g.1, by omega⟩

private theorem bound_tail {r a k : ℕ} (three : 3≤r) (ap : 1<a) (kp : 0<k)
    (l : List ℕ) {j P B : ℕ} (length : j+l.length=r) (prefixLower : 3^j≤B)
    (large : ∀ y∈l,3≤y) (ord : l.Pairwise (·<·))
    (E : (P*l.prod)^2=a*(a-1)*k+1) (A : 2^r*a=B*(l.map (·+1)).prod) :
    P*l.prod≤(fun z : ℕ => (2*r*(2^r)^2)*z^3)^[l.length] P := by
  induction l generalizing j P B with
  | nil => simp
  | cons x l ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp ord
    have g := (next_factor l length three prefixLower large (fun y h => (first y h).le) ap kp E A).2
    have len : (x::l).length≤r := by omega
    have xb : x ≤ (2*r*(2^r)^2)*P^2 := by
      calc
        x ≤ 2*(x::l).length*(2^r*P)^2 := by omega
        _ ≤ 2*r*(2^r*P)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 len)
        _ = _ := by ring
    have px : P*x≤(2*r*(2^r)^2)*P^3 := by
      calc
        P*x ≤ P*((2*r*(2^r)^2)*P^2) := Nat.mul_le_mul_left _ xb
        _ = _ := by ring
    have tail := ih (j:=j+1) (P:=P*x) (B:=B*(x+1))
      (by simp only [List.length_cons] at length; omega)
      (by rw [pow_succ]; exact Nat.mul_le_mul prefixLower (by have := large x (by simp); omega))
      (fun y h => large y (List.mem_cons_of_mem _ h)) sorted
      (by simpa [mul_assoc] using E) (by simpa [mul_assoc] using A)
    simpa only [List.prod_cons, List.length_cons, Function.iterate_succ_apply, ← mul_assoc] using tail.trans (((show Monotone (fun z : ℕ => (2*r*(2^r)^2)*z^3) from
      fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)).iterate l.length) px)

/-- Uniform effective finiteness at every fixed support size r ≥ 3. -/
theorem finite_box {r a k : ℕ} (l : List ℕ) (length : l.length=r) (three : 3≤r)
    (large : ∀ y∈l,3≤y) (ord : l.Pairwise (·<·)) (ap : 1<a) (kp : 0<k)
    (E : l.prod^2=a*(a-1)*k+1) (A : 2^r*a=(l.map (·+1)).prod) :
    k<4^r ∧ l.prod≤(fun z : ℕ => (2*r*4^r)*z^3)^[r] 1 := by
  have power : (2^r)^2=4^r := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  have bound := bound_tail three ap kp l (j:=0) (P:=1) (B:=1)
    (by simpa using length) (by decide) large ord (by simpa using E) (by simpa using A)
  refine ⟨?_,by simpa [power,length] using bound⟩
  cases l with
  | nil => simp at length; omega
  | cons x l =>
    have first := (List.pairwise_cons.mp ord).1
    have h := (next_factor (j:=0) (P:=1) (B:=1) l (by simpa using length) three (by decide)
      large (fun y m => (first y m).le) ap kp (by simpa using E) (by simpa using A)).1
    simpa [power] using h


theorem cubic_formula (C t P : ℕ) :
    (fun x : ℕ => C*x^3)^[t] P=C^((3^t-1)/2)*P^(3^t) := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    have odd : Odd ((3:ℕ)^t) := (by decide : Odd (3:ℕ)).pow
    obtain ⟨v,hv⟩ := odd
    have ex : (3^(t+1)-1)/2=(3^t-1)/2+3^t := by rw [pow_succ]; omega
    rw [Function.iterate_succ_apply,ih,ex,pow_add,mul_pow,←pow_mul,pow_succ']
    ring

open OeisA224
private theorem no_head {p : ℕ} (pr : p.Prime) (l : List ℕ)
    (ps : ∀ x∈l,x.Prime) (lt : ∀ x∈l,p<x) : ¬p∣l.prod := by
  induction l with
  | nil => exact pr.not_dvd_one
  | cons q l ih =>
    intro dv
    rcases pr.dvd_mul.mp dv with a|b
    · have eq := (Nat.dvd_prime_two_le (ps q (by simp)) pr.two_le).mp a
      have := lt q (by simp)
      omega
    · exact ih (fun r h => ps r (List.mem_cons_of_mem _ h)) (fun r h => lt r (List.mem_cons_of_mem _ h)) b

theorem list_count (l : List ℕ) (ord : l.Pairwise (·<·)) (ps : ∀ p∈l,p.Prime ∧ 3≤p) :
    2^l.length * a l.prod = (l.map (·+1)).prod := by
  induction l with
  | nil => simp [OeisA224.a_1]
  | cons p l ih =>
    obtain ⟨pr,hp⟩ := ps p (by simp)
    obtain ⟨lo,sorted⟩ := List.pairwise_cons.mp ord
    have tail := fun q h => ps q (List.mem_cons_of_mem _ h)
    have nd := no_head pr l (fun q h => (tail q h).1) lo
    have pos := List.prod_pos (fun q h => (tail q h).1.pos)
    have crt := OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime pr.pos pos (pr.coprime_iff_not_dvd.mpr nd)
    have localCount : 2*a p=p+1 := by
      rw [OMA.R_OeisA224_conjecture_R1.card_squares_prime p pr (by omega)]
      have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)); omega
    have base := congrArg₂ (·*·) localCount (ih sorted tail)
    simpa [pow_succ',crt,mul_assoc,mul_comm,mul_left_comm] using base

theorem factor_list {n : ℕ} (odd : Odd n) (sf : Squarefree n) :
    ∃ l : List ℕ,l.length=n.primeFactors.card ∧ l.Pairwise (·<·) ∧ (∀ p∈l,p.Prime ∧ 3≤p) ∧
      l.prod=n ∧ 2^l.length*a n=(l.map (·+1)).prod := by
  let F := n.primeFactors
  let l := F.sort (·≤·)
  have length : l.length=F.card := Finset.length_sort _
  have ord : l.Pairwise (·<·) := F.sortedLT_sort.pairwise
  have product : l.prod=n := (F.sort_perm_toList (·≤·)).prod_eq.trans
    ((Finset.prod_toList F).trans (Nat.prod_primeFactors_of_squarefree sf))
  have primes (p : ℕ) (h : p∈l) : p.Prime ∧ 3≤p := by
    have eq : p∈l ↔ p∈n.primeFactors := Finset.mem_sort _
    have mem := eq.mp h
    have pr := Nat.prime_of_mem_primeFactors mem
    have dv := Nat.dvd_of_mem_primeFactors mem
    have ne : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dv
    exact ⟨pr,by have := pr.two_le; omega⟩
  exact ⟨l,length,ord,primes,product,by rw [←product]; exact list_count l ord primes⟩

theorem squarefree_bound {n r : ℕ} (odd : Odd n) (sf : Squarefree n)
    (card : n.primeFactors.card=r) (three : 3≤r)
    (cong : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    ∃ k, n^2=a n*(a n-1)*k+1 ∧ k<4^r ∧ n≤(2*r*4^r)^((3^r-1)/2) := by
  obtain ⟨l,len,ord,prs,nv,av⟩ := factor_list odd sf
  rw [card] at len
  have two : 2≤n := by
    by_contra! h
    interval_cases n <;> simp_all <;> omega
  have ap := OMA.R_OeisA224_conjecture_R1.two_le_a n two
  have n2 : 1≤n^2 := by nlinarith only [two,Nat.pow_le_pow_left two 2]
  obtain ⟨k,h⟩ := (Nat.modEq_iff_dvd' n2).mp cong.symm
  change n^2-1=a n*(a n-1)*k at h
  have E : n^2=a n*(a n-1)*k+1 := by omega
  have kp : 0<k := by
    by_contra! hh
    rw [show k=0 by omega,mul_zero] at E
    nlinarith only [E,Nat.pow_le_pow_left two 2]
  have A : 2^r*a n=(l.map (·+1)).prod := by simpa [len] using av
  obtain ⟨ku,lim⟩ := finite_box l len three (fun y hy => (prs y hy).2) ord ap kp
    (by simpa [nv] using E) A
  exact ⟨k,E,ku,by simpa [nv,cubic_formula] using lim⟩

end OrdowskiSquarefreeHeight

/- Ordered denominator products sharpen the fixed-support proof in #9720. -/
open Finset Function OeisA224
namespace OrdowskiProductBand

private theorem base_bounds {p e r : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 0 < e) (hc : r ≤ p) :
    r*p^e ≤ 2*(r+1)*a (p^e) ∧ 2*r*a (p^e) ≤ (r+1)*p^e := by
  have eqn := OMA.RoughSquares.cleared p e hp ho
  have ck : (if Even e then p+2 else 2*p+1) ≤ 2*p+1 := by
    split <;> have := hp.one_lt <;> omega
  have pn : p ≤ p^e := Nat.le_pow he
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := p+1) _ (by omega)
    have hmul := Nat.mul_le_mul_right (p^e) hc
    nlinarith only [congrArg (fun x => (r+1)*x) eqn, hmul,
      Nat.zero_le ((r+1)*(if Even e then p+2 else 2*p+1))]
  · apply Nat.le_of_mul_le_mul_left (c := p+1) _ (by omega)
    have small := Nat.mul_le_mul_left r ck
    have h1 := Nat.mul_le_mul_left r pn
    have h2 := Nat.mul_le_mul_right (p+1) (hc.trans pn)
    nlinarith only [congrArg (fun x => r*x) eqn, small, h1, h2]

private theorem impossible_square {n a t k : ℕ} (ha : 0 < a)
    (hk : t^2=k) (kbig : 4<k) (ksmall : k<4*n+5)
    (eqn : n^2 = a*(a-1)*k+1) : False := by
  have ha' : a-1+1=a := Nat.sub_add_cancel ha
  have id : (t*(2*(a-1)+1))^2 + 4 = (2*n)^2+k := by
    rw [mul_pow, hk]
    nlinarith only [eqn,congrArg (fun x => x*(a-1)*k) ha']
  rcases le_or_gt (t*(2*(a-1)+1)) (2*n) with h|h
  · nlinarith only [id,kbig,Nat.pow_le_pow_left h 2]
  · have := Nat.pow_le_pow_left (show 2*n+1 ≤ t*(2*(a-1)+1) by omega) 2
    nlinarith only [id,ksmall,this]



private theorem prod_counts (n : ℕ) (hz : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 hz
  intro x y hc
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa using hc
    simp [hy,OeisA224.a_1]
  by_cases hy : y = 0
  · subst y
    have hx1 : x = 1 := by simpa using hc
    simp [hx1,OeisA224.a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private theorem product_bounds {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ p ∈ s, 3/2 ≤ f p ∧ f p ≤ 3) :
    (3/2 : ℚ)^s.card ≤ ∏ p ∈ s, f p ∧ ∏ p ∈ s, f p ≤ (3 : ℚ)^s.card := by
  have hf0 (p : α) (hp : p ∈ s) : 0 ≤ f p :=
    (by norm_num : (0 : ℚ) ≤ 3/2).trans (hf p hp).1
  constructor
  · simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0 : ℚ) ≤ 3/2)
        (fun p hp => (hf p hp).1))
  · simpa only [Finset.prod_const] using Finset.prod_le_prod hf0 (fun p hp => (hf p hp).2)

private theorem product_approx {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℚ) (ε : ℚ)
    (he : 0 ≤ ε) (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 3)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 3)
    (hfg : ∀ p ∈ s, |f p - g p| ≤ ε) :
    |(∏ p ∈ s, f p) - ∏ p ∈ s, g p| ≤ (6 : ℚ)^s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert p s hp ih =>
    have sf (q : α) (hq : q ∈ s) := hf q (mem_insert_of_mem hq)
    have sg (q : α) (hq : q ∈ s) := hg q (mem_insert_of_mem hq)
    have pd := ih sf sg (fun q hq => hfg q (mem_insert_of_mem hq))
    let F := ∏ q ∈ s, f q
    let G := ∏ q ∈ s, g q
    have hf' := hf p (by simp)
    have g0 : 0 ≤ G := Finset.prod_nonneg (fun q hq => (sg q hq).1)
    have g3 : G ≤ (3 : ℚ)^s.card := by
      simpa only [Finset.prod_const] using
        Finset.prod_le_prod (fun q hq => (sg q hq).1) (fun q hq => (sg q hq).2)
    have g6 : G ≤ (6 : ℚ)^s.card := g3.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    simp only [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ]
    change |f p * F - g p * G| ≤ (6 : ℚ)^s.card * 6 * ε
    rw [show f p * F - g p * G = f p * (F-G) + (f p-g p) * G by ring]
    calc
      _ ≤ f p * |F-G| + |f p-g p| * G := by
        simpa only [abs_mul, abs_of_nonneg hf'.1, abs_of_nonneg g0] using
          abs_add_le (f p * (F-G)) ((f p-g p) * G)
      _ ≤ 3 * (6 : ℚ)^s.card * ε + ε * (6 : ℚ)^s.card := by
        apply add_le_add
        · have := mul_le_mul hf'.2 pd (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 3)
          linarith only [this]
        · exact mul_le_mul (hfg p (by simp)) g6 g0 he
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ (6 : ℚ)^s.card by positivity) he]

private theorem atomic_ratios {p e B C : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 0 < e) (hB : 1 ≤ B) (hC : 0 < C)
    (prime_band : p ≤ B ∨ C < p) (power_band : p^e ≤ B ∨ C < p^e) :
    ∃ u v : ℕ, 0 < v ∧ v ≤ B ∧
      (3/2 : ℚ) ≤ (p^e : ℕ)/(a (p^e) : ℚ) ∧ (p^e : ℕ)/(a (p^e) : ℚ) ≤ 3 ∧
      (3/2 : ℚ) ≤ (u : ℚ)/v ∧ (u : ℚ)/v ≤ 3 ∧
      |(p^e : ℕ)/(a (p^e) : ℚ) - (u : ℚ)/v| ≤ 12/(C : ℚ) := by
  have p3 : 3 ≤ p := by
    have hn := hp.two_le
    obtain ⟨i, hi⟩ := ho
    omega
  let x := p^e
  let d := a x
  let c := if Even e then p+2 else 2*p+1
  have x0 : 0 < x := pow_pos hp.pos e
  have d1 : 2 ≤ d := OMA.R_OeisA224_conjecture_R1.two_le_a x
    (hp.two_le.trans (Nat.le_pow he))
  have cover : (2 : ℚ)*((p : ℚ)+1)*d = p*x+c := by
    exact_mod_cast OMA.RoughSquares.cleared p e hp ho
  have ppos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have dpos : 0 < (d:ℚ) := by exact_mod_cast (show 0 < d by omega)
  have cnonneg : 0 ≤ (c:ℚ) := by positivity
  have c3 : (c:ℚ) ≤ 3*p := by
    have : c ≤ 3*p := by dsimp [c]; split <;> omega
    exact_mod_cast this
  have p3' : 3 ≤ (p:ℚ) := by exact_mod_cast p3
  have x3d : (x:ℚ) ≤ 3*d := by
    have := (base_bounds hp ho he p3).1
    have h : (3:ℚ)*x ≤ 8*d := by exact_mod_cast this
    linarith
  have fbound : (3/2 : ℚ) ≤ (x:ℚ)/d ∧ (x:ℚ)/d ≤ 3 := by
    constructor
    · apply (le_div_iff₀ dpos).mpr
      have h : (6:ℚ)*d ≤ 4*x := by exact_mod_cast (base_bounds hp ho he p3).2
      linarith
    · exact (div_le_iff₀ dpos).mpr x3d
  have xpos : 0 < (x:ℚ) := by exact_mod_cast x0
  have Cpos : 0 < (C:ℚ) := by exact_mod_cast hC
  have one_error : |(x:ℚ)/d - 2*((p:ℚ)+1)/p| ≤ 9/(x:ℚ) := by
    have eq : (x:ℚ)/d - 2*((p:ℚ)+1)/p = -((c:ℚ)/p/d) := by
      field_simp
      linarith only [cover]
    rw [eq, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 3/(d:ℚ) := div_le_div_of_nonneg_right ((div_le_iff₀ ppos).mpr c3) dpos.le
      _ ≤ 9/(x:ℚ) := (div_le_div_iff₀ dpos xpos).mpr (by linarith only [x3d])
  rcases power_band with small | large
  · have dle : d ≤ x := by
      change a x ≤ x
      rw [a, if_neg x0.ne']
      exact Finset.card_image_le.trans_eq (Finset.card_range x)
    exact ⟨x, d, by omega, dle.trans small, fbound.1, fbound.2, fbound.1,
      fbound.2, by rw [sub_self, abs_zero]; positivity⟩
  · have short : 9/(x:ℚ) ≤ 9/(C:ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) Cpos
      exact_mod_cast large.le
    rcases prime_band with smallp | largep
    · refine ⟨2*(p+1), p, hp.pos, smallp, fbound.1, fbound.2, ?_, ?_, ?_⟩
      · push_cast
        apply (le_div_iff₀ ppos).mpr
        linarith only [ppos]
      · push_cast
        apply (div_le_iff₀ ppos).mpr
        linarith only [p3']
      · push_cast
        simpa only [x, d, Nat.cast_pow] using
          one_error.trans (short.trans (div_le_div_of_nonneg_right (show (9:ℚ) ≤ 12 by norm_num) Cpos.le))
    · refine ⟨2, 1, by decide, hB, fbound.1, fbound.2, by norm_num, by norm_num, ?_⟩
      norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one]
      have close_two : 2*((p:ℚ)+1)/p - 2 = 2/(p:ℚ) := by field_simp; ring
      rw [show (x:ℚ)/d - 2 = ((x:ℚ)/d - 2*((p:ℚ)+1)/p) +
        (2*((p:ℚ)+1)/p - 2) by ring]
      have small_two : 2/(p:ℚ) ≤ 2/(C:ℚ) := by
        apply div_le_div_of_nonneg_left (by norm_num) Cpos
        exact_mod_cast largep.le
      calc
        _ ≤ |(x:ℚ)/d - 2*((p:ℚ)+1)/p| + |2*((p:ℚ)+1)/p - 2| := abs_add_le _ _
        _ ≤ 9/(C:ℚ) + 2/(C:ℚ) := by
          rw [close_two, abs_of_nonneg (show 0 ≤ (2:ℚ)/p by positivity)]
          exact add_le_add (one_error.trans short) small_two
        _ ≤ _ := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) Cpos.le

private theorem nearby_square {k u v : ℕ} (hv : 0 < v)
    (h : |(k:ℚ) - ((u:ℚ)/v)^2| < 1/(v:ℚ)^2) : IsSquare k := by
  have vpos : 0 < (v:ℚ)^2 := by positivity
  have prod := (lt_div_iff₀ vpos).mp h
  rw [← abs_of_pos vpos, ← abs_mul, sub_mul, div_pow,
    div_mul_cancel₀ _ vpos.ne'] at prod
  have eq : k*v^2 = u^2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : ((k:ℚ)*v^2)+1 ≤ (u:ℚ)^2 := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [prod, hgap, neg_le_abs ((k:ℚ)*v^2-(u:ℚ)^2)]
    · have hgap : (u:ℚ)^2+1 ≤ (k:ℚ)*v^2 := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [prod, hgap, le_abs_self ((k:ℚ)*v^2-(u:ℚ)^2)]
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(u:ℚ)/v, ?_⟩
  rw [← pow_two, div_pow, eq_div_iff vpos.ne']
  exact_mod_cast eq

private theorem quotient_estimate {n A k r C : ℕ} (hr : 3 ≤ r)
    (hn : C < n) (hc : 0 < C) (ha : 2 ≤ A)
    (hlo : (3/2 : ℚ)^r ≤ (n:ℚ)/A) (hhi : (n:ℚ)/A ≤ (3:ℚ)^r)
    (eqn : n^2 = A*(A-1)*k+1) :
    4 < k ∧ k ≤ 2*9^r ∧ |(k:ℚ)-((n:ℚ)/A)^2| ≤ (2*27^r)/(C:ℚ) := by
  have hA : 2 ≤ (A:ℚ) := by exact_mod_cast ha
  have Ap : 0 < (A:ℚ) := by positivity
  have Asq : 0 < (A:ℚ)^2 := by positivity
  have Cp : 0 < (C:ℚ) := by positivity
  have hk : 1 ≤ k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
    simp [show k=0 by omega] at eqn
    omega
  have k1 : 1 ≤ (k:ℚ) := by exact_mod_cast hk
  have heq : (n:ℚ)^2 = (A:ℚ)*((A:ℚ)-1)*k+1 := by
    have lifted := congrArg (fun x : ℕ => (x:ℚ)) eqn
    push_cast [Nat.cast_sub (show 1 ≤ A by omega)] at lifted
    exact lifted
  have ident : (k:ℚ)-((n:ℚ)/A)^2 = ((k:ℚ)*A-1)/(A:ℚ)^2 := by
    field_simp
    nlinarith only [heq]
  have num0 : 0 ≤ (k:ℚ)*A-1 := by
    nlinarith only [mul_le_mul_of_nonneg_right k1 Ap.le, hA]
  have kmin : 4 < k := by
    have base := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) hr
    have ratio : (2:ℚ) < (n:ℚ)/A := by
      have := base.trans hlo
      norm_num at this
      linarith
    have weight := mul_self_lt_mul_self (by norm_num : (0:ℚ) ≤ 2) ratio
    have tail : 0 ≤ (k:ℚ)-((n:ℚ)/A)^2 := by
      rw [ident]
      positivity
    exact_mod_cast (show (4:ℚ) < k by nlinarith only [weight, tail])
  have hnsq : ((n:ℚ)/A)^2 ≤ (9:ℚ)^r := calc
    _ ≤ ((3:ℚ)^r)^2 := pow_le_pow_left₀ (by positivity) hhi _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have half : (A:ℚ)^2/2 ≤ (A:ℚ)*((A:ℚ)-1) := by
    nlinarith only [mul_nonneg Ap.le (sub_nonneg.mpr hA)]
  have klow : (k:ℚ)/2 ≤ ((n:ℚ)/A)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ Asq).mpr
    nlinarith only [heq, mul_le_mul_of_nonneg_left half (show 0 ≤ (k:ℚ) by positivity)]
  have kup : (k:ℚ) ≤ 2*9^r := by linarith only [klow, hnsq]
  refine ⟨kmin, by exact_mod_cast kup, ?_⟩
  rw [ident, abs_of_nonneg (div_nonneg num0 Asq.le)]
  calc
    _ ≤ (k:ℚ)/A := by
      apply (div_le_iff₀ Asq).mpr
      rw [show (k:ℚ)/A * (A:ℚ)^2 = (k:ℚ)*A by field_simp]
      linarith
    _ ≤ (2*9^r)/(A:ℚ) := div_le_div_of_nonneg_right kup Ap.le
    _ ≤ _ := by
      have size : (C:ℚ) ≤ (3:ℚ)^r*A :=
        (show (C:ℚ) ≤ n by exact_mod_cast hn.le).trans ((div_le_iff₀ Ap).mp hhi)
      apply (div_le_div_iff₀ Ap Cp).mpr
      have hlim := mul_le_mul_of_nonneg_left size (show 0 ≤ (2:ℚ)*9^r by positivity)
      calc
        _ ≤ (2*9^r)*((3:ℚ)^r*A) := hlim
        _ = _ := by rw [← show ((9:ℚ)*3)^r = 27^r by norm_num]; rw [mul_pow]; ring

private theorem count_square_ge (n : ℕ) (hn : 0 < n) : n ≤ (a n)^2 := by
  by_contra! h
  let f (i : ℕ) := i^2
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he.symm
  have sub : ((range (a n+1)).image f) ⊆ (range n).image (fun k : ℕ => k^2 % n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hle : i ≤ a n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hisq := (Nat.pow_le_pow_left hle 2).trans_lt h
    have hin : i < n := (Nat.le_pow (by decide : 0 < 2)).trans_lt hisq
    exact mem_image.mpr ⟨i, mem_range.mpr hin, Nat.mod_eq_of_lt hisq⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at count
  have eq : ((range n).image (fun k : ℕ => k^2 % n)).card = a n := by
    rw [a, if_neg hn.ne']
  rw [eq] at count
  omega

private theorem ratio_bounds (n : ℕ) (hn : 0 < n) (ho : Odd n) :
    let r := n.primeFactors.card
    (3/2:ℚ)^r ≤ (n:ℚ)/a n ∧ (n:ℚ)/a n ≤ (3:ℚ)^r := by
  let f (p : ℕ) := ((p^(n.factorization p) : ℕ):ℚ)/a (p^(n.factorization p))
  have eq : (∏ p ∈ n.primeFactors, f p) = (n:ℚ)/a n := by
    simp only [f, Finset.prod_div_distrib, ← Nat.cast_prod]
    rw [← prod_counts n hn.ne', ← Nat.prod_primeFactors_pow_factorization hn.ne']
  rw [← eq]
  apply product_bounds
  intro p hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have po : Odd p := by
    by_contra! bad
    exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans pd)
  obtain ⟨_, _, _, _, hlo, hhi, _⟩ :=
    atomic_ratios pp po (pp.factorization_pos_of_dvd hn.ne' pd) hn (by decide : 0 < 1)
      (Or.inl (Nat.le_of_dvd hn pd)) (Or.inl (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)))
  exact ⟨hlo, hhi⟩

/-- The quotient in any counterexample is a nonsquare below twice the modulus. -/
theorem counterexample_quotient (n : ℕ) (ho : Odd n) (hr : 3 ≤ n.primeFactors.card)
    (ht : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    ∃ k : ℕ, 4 < k ∧ k ≤ 2*9^n.primeFactors.card ∧ k < 2*n ∧ ¬ IsSquare k ∧
      n^2 = a n*(a n-1)*k+1 := by
  have hn : 1 < n := by
    by_contra! h
    interval_cases n <;> simp at hr
  have npos : 0 < n := by omega
  have n2pos : 0 < n^2 := pow_pos npos _
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt n2pos)).mp ht.symm
  have eqn : n^2 = a n*(a n-1)*k+1 := by omega
  have ha := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  obtain ⟨lo, hi⟩ := ratio_bounds n npos ho
  obtain ⟨kbig, kbound, _⟩ := quotient_estimate hr hn Nat.one_pos ha lo hi eqn
  have doubled : (a n)^2 ≤ 2*(a n*(a n-1)) := by
    have hm := Nat.mul_le_mul_left (a n) (show a n ≤ 2*(a n-1) by omega)
    rw [pow_two, ← mul_left_comm (a n) 2 (a n-1)]
    exact hm
  have size := Nat.mul_le_mul_right k ((count_square_ge n npos).trans doubled)
  have kn : k < 2*n := by
    apply (Nat.mul_lt_mul_left npos).mp
    nlinarith only [size, eqn]
  refine ⟨k, kbig, kbound, kn, ?_, eqn⟩
  rintro ⟨t, he⟩
  exact impossible_square (by omega) (by simpa only [pow_two] using he.symm) kbig (by omega) eqn

theorem product_band (n P C : ℕ) (B : ℕ → ℕ) (ho : Odd n) (hr : 3 ≤ n.primeFactors.card)
    (hB : ∀ p∈n.primeFactors, 1≤B p) (prodB : (∏ p∈n.primeFactors,B p)≤P) (hC : C = 64*27^n.primeFactors.card*P^2)
    (hnC : C < n)
    (hsplit : ∀ p ∈ n.primeFactors,
      (p ≤ B p ∨ C < p) ∧ (p^(n.factorization p) ≤ B p ∨ C < p^(n.factorization p))) :
    ¬ n^2 ≡ 1 [MOD a n*(a n-1)] := by
  classical
  intro ht
  let r := n.primeFactors.card
  let s := n.primeFactors
  let X (p : ℕ) := p^(n.factorization p)
  let D (p : ℕ) := a (X p)
  have Ppos : 0<P := (Finset.prod_pos (fun p hp => hB p hp)).trans_le prodB
  have Cpos : 0 < C := by rw [hC]; positivity
  have Cp : 0 < (C:ℚ) := by exact_mod_cast Cpos
  have hn : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hA : 2 ≤ a n := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  obtain ⟨k, _, _, _, nonsquare, eqn⟩ := counterexample_quotient n ho hr ht
  have atoms (p : ℕ) (hp : p ∈ s) :
      ∃ u v : ℕ, 0 < v ∧ v ≤ B p ∧ (3/2:ℚ) ≤ (X p:ℚ)/D p ∧ (X p:ℚ)/D p ≤ 3 ∧
        (3/2:ℚ) ≤ (u:ℚ)/v ∧ (u:ℚ)/v ≤ 3 ∧ |(X p:ℚ)/D p - (u:ℚ)/v| ≤ 12/(C:ℚ) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have po : Odd p := by
      by_contra! bad
      exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans pd)
    exact atomic_ratios pp po (pp.factorization_pos_of_dvd hn0 pd) (hB p hp) Cpos
      (hsplit p hp).1 (hsplit p hp).2
  choose u v hv vB flo fhi glo ghi diff using atoms
  let U := ∏ p ∈ s.attach, u p p.property
  let V := ∏ p ∈ s.attach, v p p.property
  let F (p : s) : ℚ := (X p:ℚ)/D p
  let G (p : s) : ℚ := (u p p.property:ℚ)/v p p.property
  have vpos : 0 < V := Finset.prod_pos fun p _ => hv p p.property
  have vbound : V≤P := by
    apply LE.le.trans _ prodB
    rw [← s.prod_attach B]
    exact Finset.prod_le_prod' (fun p _ => vB p p.property)
  have Feq : (∏ p ∈ s.attach, F p) = (n:ℚ)/a n := by
    rw [show (∏ p ∈ s.attach, F p) = ∏ p ∈ s, (X p:ℚ)/D p from Finset.prod_attach s (fun p => (X p:ℚ)/D p)]
    simp only [Finset.prod_div_distrib, ← Nat.cast_prod]
    rw [← prod_counts n hn0]
    congr 2
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have Geq : (∏ p ∈ s.attach, G p) = (U:ℚ)/V := by
    simp only [G, Finset.prod_div_distrib, ← Nat.cast_prod, U, V]
  have fbd : (3/2:ℚ)^r ≤ (n:ℚ)/a n ∧ (n:ℚ)/a n ≤ (3:ℚ)^r := by
    rw [← Feq]
    simpa only [Finset.card_attach] using
      product_bounds s.attach F (fun p _ => ⟨flo p p.property, fhi p p.property⟩)
  have gbd : (3/2:ℚ)^r ≤ (U:ℚ)/V ∧ (U:ℚ)/V ≤ (3:ℚ)^r := by
    rw [← Geq]
    simpa only [Finset.card_attach] using
      product_bounds s.attach G (fun p _ => ⟨glo p p.property, ghi p p.property⟩)
  have err : |(n:ℚ)/a n - (U:ℚ)/V| ≤ (6:ℚ)^r * (12/(C:ℚ)) := by
    rw [← Feq, ← Geq]
    simpa only [Finset.card_attach] using product_approx s.attach F G (12/(C:ℚ))
      (by positivity)
      (fun p _ => ⟨(by norm_num : (0:ℚ) ≤ 3/2).trans (flo p p.property), fhi p p.property⟩)
      (fun p _ => ⟨(by norm_num : (0:ℚ) ≤ 3/2).trans (glo p p.property), ghi p p.property⟩)
      (fun p _ => diff p p.property)
  obtain ⟨_, _, qerr⟩ := quotient_estimate (r := r) hr hnC Cpos hA fbd.1 fbd.2 eqn
  let f : ℚ := (n:ℚ)/a n
  let g : ℚ := (U:ℚ)/V
  have sum0 : 0 ≤ f+g := by positivity
  have sum_bd : f+g ≤ 2*(3:ℚ)^r := by linarith only [fbd.2, gbd.2]
  have square_err : |f^2-g^2| ≤ (24*27^r)/(C:ℚ) := by
    rw [show f^2-g^2=(f-g)*(f+g) by ring, abs_mul, abs_of_nonneg sum0]
    calc
      _ ≤ (6:ℚ)^r * (12/(C:ℚ)) * (2*(3:ℚ)^r) := by
        exact mul_le_mul err sum_bd sum0 (by positivity)
      _ = (24*18^r)/(C:ℚ) := by rw [← show ((6:ℚ)*3)^r = 18^r by norm_num, mul_pow]; ring
      _ ≤ _ := by gcongr; norm_num
  have err_total : |(k:ℚ)-g^2| ≤ (26*27^r)/(C:ℚ) := by
    rw [show (k:ℚ)-g^2=((k:ℚ)-f^2)+(f^2-g^2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add qerr square_err).trans (by ring_nf; rfl))
  have Ceq : (C:ℚ) = 64*(27:ℚ)^r*(P:ℚ)^2 := by
    exact_mod_cast hC
  have under_one : (26*27^r)/(C:ℚ) < 1/(V:ℚ)^2 := by
    apply (div_lt_div_iff₀ Cp (by positivity)).mpr
    have vb : (V:ℚ) ≤ (P:ℚ) := by exact_mod_cast vbound
    have vb2 := pow_le_pow_left₀ (show (0:ℚ) ≤ V by positivity) vb 2
    rw [Ceq, one_mul]
    calc
      _ ≤ (26*(27:ℚ)^r)*(P:ℚ)^2 := mul_le_mul_of_nonneg_left vb2 (by positivity)
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num : (26:ℚ)<64) (by positivity)) (by positivity)
  exact nonsquare (nearby_square vpos (err_total.trans_lt under_one))

private theorem known_prod_le (x : ℕ) (l : List ℕ) (pos : ∀ u∈l, 0<u) :
    (l.map (fun u : ℕ => if u<x then u else 1)).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun u h => pos u (by simp [h]))
    have ha := pos a (by simp)
    exact Nat.mul_le_mul (by dsimp; split <;> omega) hl

private theorem unknown_prod (x : ℕ) (l : List ℕ) (small : ∀ u∈l, x≤u) :
    (l.map (fun u : ℕ => if u<x then u else 1)).prod=1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have alo := small a (by simp)
    have rest := ih (fun u h => small u (by simp [h]))
    simp [not_lt_of_ge alo,rest]

theorem sorted_bound (K : ℕ) (pre tail : List ℕ)
    (sorted : tail.Pairwise (·≤·)) (pos : ∀ u∈pre++tail,0<u)
    (rule : ∀ x∈tail, x≤K*(((pre++tail).map (fun u : ℕ => if u<x then u else 1)).prod)^2) :
    (pre++tail).prod≤(fun P : ℕ => K*P^3)^[tail.length] pre.prod := by
  induction tail generalizing pre with
  | nil => simp
  | cons x l ih =>
    have hx := rule x (by simp)
    have low := List.pairwise_cons.mp sorted
    have trivialTail := unknown_prod x (x::l) (by simpa using low.1)
    rw [List.map_append,List.prod_append,trivialTail,mul_one] at hx
    have knownLe := known_prod_le x pre (fun u h => pos u (List.mem_append_left _ h))
    have size := hx.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left knownLe 2))
    have pr : (pre++[x]).prod≤K*pre.prod^3 := by
      simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      nlinarith only [Nat.mul_le_mul_left pre.prod size]
    have rest := ih (pre++[x]) low.2 (by simpa [List.append_assoc] using pos) (by
      intro y hy
      simpa [List.append_assoc] using rule y (List.mem_cons_of_mem _ hy))
    have mono : Monotone (fun P : ℕ => K*P^3) := fun _ _ h =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    rw [List.length_cons,Function.iterate_succ_apply]
    have combined := rest.trans ((mono.iterate l.length) pr)
    simpa only [List.append_assoc,List.singleton_append] using combined

end OrdowskiProductBand

/- Successive denominator bounds at the distinct prime and prime-power scales. -/
namespace OrdowskiProductBand
open OeisA224

private theorem block_product (xs : List ℕ) (block : ℕ → List ℕ) (f : ℕ → ℕ) :
    ((xs.flatMap block).map f).prod=
    (xs.map fun p => ((block p).map f).prod).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih]

theorem height_product {n r : ℕ} (odd : Odd n) (hr : 3≤r) (card : n.primeFactors.card=r)
    (cong : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    let t := ∑ p∈n.primeFactors, if n.factorization p=1 then 1 else 2
    n≤(64*27^r)^((3^t-1)/2) := by
  classical
  have nz : n≠0 := by rintro rfl; simp at odd
  let F := n.primeFactors
  let X (p : ℕ) := p^n.factorization p
  let block (p : ℕ) := if n.factorization p=1 then [p] else [p,X p]
  let L := F.toList.flatMap block
  let sorted := L.mergeSort (·≤·)
  let K := 64*27^r
  have perm : sorted.Perm L := List.mergeSort_perm _ _
  have memX (p : ℕ) : X p∈block p := by
    by_cases e : n.factorization p=1 <;> simp [X,block,e]
  have memP (p : ℕ) : p∈block p := by
    by_cases e : n.factorization p=1 <;> simp [block,e]
  have parts (p : ℕ) (hp : p∈F) {x : ℕ} (hx : x∈block p) : 0<x ∧ x≤n := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have xd : X p∣n := Nat.ordProj_dvd n p
    have eq : x=p ∨ x=X p := by
      by_cases e : n.factorization p=1
      · exact Or.inl (by simpa [block,e] using hx)
      · simpa [block,e] using hx
    rcases eq with rfl|rfl
    · exact ⟨pr.pos,Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pd⟩
    · exact ⟨pow_pos pr.pos _,Nat.le_of_dvd (Nat.pos_of_ne_zero nz) xd⟩
  have full (x : ℕ) (hx : x∈sorted) : 0<x ∧ x≤n := by
    obtain ⟨p,mem,within⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hx)
    exact parts p (Finset.mem_toList.mp mem) within
  have rule (x : ℕ) (hx : x∈sorted) :
      x≤K*((sorted.map (fun u : ℕ => if u<x then u else 1)).prod)^2 := by
    let f (u : ℕ) := if u<x then u else 1
    let B (p : ℕ) := ((block p).map f).prod
    let P := (sorted.map f).prod
    let C := K*P^2
    change x≤C
    by_contra! big
    have prodB : (∏ p∈F,B p)=P := by
      rw [← F.prod_map_toList B]
      exact (block_product F.toList block f).symm.trans (perm.map f).prod_eq.symm
    have positive (p : ℕ) (hp : p∈F) : 0<B p := by
      apply List.prod_pos
      intro v h
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
      dsimp [f]; split
      · exact (parts p hp mem).1
      · decide
    have cover (p : ℕ) (hp : p∈F) (v : ℕ) (hv : v∈block p) : v≤B p ∨ C<v := by
      by_cases low : v<x
      · apply Or.inl
        apply Nat.le_of_dvd (positive p hp)
        apply List.dvd_prod
        exact List.mem_map.mpr ⟨v,hv,by simp [f,low]⟩
      · exact Or.inr (by omega)
    have upper := (full x hx).2
    exact product_band n P C B odd (by omega) positive prodB.le (by simp [C,K,card])
      (by omega) (fun p hp => ⟨cover p hp p (memP p),cover p hp (X p) (memX p)⟩) cong
  have valueBound : n ≤ sorted.prod := by
    rw [perm.prod_eq,←List.map_id (l:=L),block_product,Finset.prod_map_toList]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [List.map_id]
    exact Nat.le_of_dvd (List.prod_pos (fun v hv => (parts p hp hv).1)) (List.dvd_prod (memX p))
  have length : sorted.length=∑ p∈F, if n.factorization p=1 then 1 else 2 := by
    rw [perm.length_eq]
    change (F.toList.flatMap block).length=_
    rw [List.length_flatMap,Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro p _
    by_cases e : n.factorization p=1 <;> simp [block,e]
  have capped := sorted_bound K [] sorted (List.pairwise_mergeSort' (·≤·) L)
    (fun u h => (full u (by simpa using h)).1) (by simpa using rule)
  simp only [List.nil_append,List.prod_nil,OrdowskiSquarefreeHeight.cubic_formula,one_pow,mul_one,length] at capped
  exact valueBound.trans capped

end OrdowskiProductBand

/- Finite squarefree problem at five primes, followed by two cofactor divisor tests. -/
namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OeisA224

/-- The five-prime calculation has no unbounded variables. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Squarefree n → n.primeFactors.card=5 → n≤10240^121 →
    ¬n^2 ≡ 1 [MOD a n*(a n-1)]

/-- Squarefree residual at six or more primes. Enumerate d among the divisors of m²−1. -/
def H2 : Prop := ∀ m d : ℕ, let p := 2*d-1; let n := m*p; let r := n.primeFactors.card
    let A := a m
    1 < m → 0<d → p.Prime → m.Coprime p → Odd n →
    (∀ q∈n.primeFactors,q≤p) → (∃ q∈n.primeFactors,q<16*(2^r)^3) →
    d∣m^2-1 → A∣4*m^2*(d-1)+(m^2-1)/d →
    4*A*d<17*m^2 → 2*p<17*3^m.primeFactors.card*m →
    Squarefree n → 6≤r → n≤(2*r*4^r)^((3^r-1)/2) →
    ¬ m^2*(A-2)^2 ≡ A^2 [MOD A*d-1]

/-- Mixed exponents. A simple prime contributes one threshold; a repeated prime contributes two. -/
def H3 : Prop := ∀ m d : ℕ, let p := 2*d-1; let n := m*p; let r := n.primeFactors.card
    let A := a m
    let t := ∑ q∈n.primeFactors, if n.factorization q=1 then 1 else 2
    1 < m → 0<d → p.Prime → m.Coprime p → Odd n →
    (∀ q∈n.primeFactors,q≤p) → (∃ q∈n.primeFactors,q<16*(2^r)^3) →
    d∣m^2-1 → A∣4*m^2*(d-1)+(m^2-1)/d →
    4*A*d<17*m^2 → 2*p<17*3^m.primeFactors.card*m →
    ¬Squarefree n → 5≤r → n≤(64*27^r)^((3^t-1)/2) →
    ¬ m^2*(A-2)^2 ≡ A^2 [MOD A*d-1]

theorem main : H1 → H2 → H3 → OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro five squarefree repeated m p hm prime cop odd card largest small divisor first second
  let d := a p
  have oddp := Odd.of_dvd_nat odd (dvd_mul_left p m)
  have pd : p+1=2*d := by
    have h := OMA.R_OeisA224_conjecture_R1.card_squares_prime p prime (by
      intro eq; subst p; exact (by decide : ¬Odd (2:ℕ)) oddp)
    have parity := Nat.odd_iff.mp oddp
    dsimp [d]
    omega
  have hd : 0<d := by omega
  have pEq : 2*d-1=p := by omega
  have am := OMA.R_OeisA224_conjecture_R1.two_le_a m hm
  have ad := Nat.mul_pos (by omega : 0<a m) hd
  have c : (a m*d).Coprime (a m*d-1) := (Nat.coprime_self_sub_right ad).mpr (Nat.coprime_one_right _)
  have counts := OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (by omega : 0 < m) prime.pos cop
  have cong : (m*p)^2 ≡ 1 [MOD a (m*p)*(a (m*p)-1)] := by
    rw [counts]
    exact (Nat.modEq_and_modEq_iff_modEq_mul c).mp ⟨first,second⟩
  have div : d∣m^2-1 := by rwa [show (p+1)/2=d by omega] at divisor
  have factor : d*((m^2-1)/d)=m^2-1 := Nat.mul_div_cancel' div
  have pass := (OrdowskiCofactorPair.second_test (m:=m) am hd pd).mp second
  have upper : a m ≤ m := by
    unfold a
    rw [if_neg (by omega)]
    exact Finset.card_image_le.trans (Finset.card_range _).le
  have bound := OrdowskiCofactorPair.divisor_size hm am upper hd factor pass
  have primeBound := OrdowskiCofactorPair.prime_size
    (OrdowskiCofactorPair.count_ratio (Odd.of_dvd_nat odd (dvd_mul_right m p))) pd bound
  have sieve := (OrdowskiCofactorPair.first_test (by omega : 0 < m) hd pd factor).mp first
  by_cases sf : Squarefree (m*p)
  · obtain ⟨_,_,_,lim⟩ := OrdowskiSquarefreeHeight.squarefree_bound odd sf rfl (by omega) cong
    by_cases eq5 : (m*p).primeFactors.card=5
    · rw [eq5] at lim
      exact five _ odd sf eq5 lim cong
    · have remaining := squarefree m d
      dsimp only at remaining
      rw [pEq] at remaining
      exact remaining hm hd prime cop odd largest small div sieve bound primeBound sf (by omega) lim pass
  · have lim := OrdowskiProductBand.height_product odd (r:=(m*p).primeFactors.card) (by omega) rfl cong
    have remaining := repeated m d
    dsimp only at remaining
    rw [pEq] at remaining
    exact remaining hm hd prime cop odd largest small div sieve bound primeBound sf card lim pass
end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
