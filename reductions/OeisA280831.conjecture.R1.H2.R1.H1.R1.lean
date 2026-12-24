import OMAReductions.R_OeisA280831_conjecture_R1_H2_R1
import Mathlib

/-!
# Two further binary forms for Sun's 1680-conjecture

Credit: @i-qedaudit. The Gauss reduction and reciprocal-symbol calculation
follow @MrSeizy’s parent reduction. The triple (6,3,1) occurs in the original
OEIS entry. It gives determinant 46. The triple (9,1,6) gives determinant
118. At primes seven modulo eight, splitting modulo 23 and 59 detects their
principal or companion classes. The principal forms give explicit restricted
four-square representations. The two hypotheses concern the surviving primes.

There are also two unconditional limits on approaches to those primes. Every
number seven modulo eight satisfies both polynomial equations modulo every
positive modulus. For any prescribed bound K, arbitrarily large primes in the
class 263 modulo 264 require a prime factor above K in every coefficient d in
a representation w²+d t². Consequently no finite collection of fixed triples,
scaled by a common factor, can cover this class.

https://oeis.org/A280831
https://arxiv.org/abs/1604.06723
-/

namespace OMA.Sun1680

/-- Gauss reduction, following @MrSeizy’s private lemma in the parent reduction. -/
private theorem reduce_form (d n : ℤ) (hd : 0 < d)
    (a b c x y : ℤ) (ha : 0 < a) (hdet : a*c = b^2+d)
    (hrep : n = a*x^2+2*b*x*y+c*y^2) :
    ∃ A B C X Y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C = B^2+d ∧ n = A*X^2+2*B*X*Y+C*Y^2 := by
  let k := (b + a/2) / a
  let B := b - a*k
  let C := c - 2*b*k + a*k^2
  have hr : B = (b + a/2) % a - a/2 := by
    dsimp [B,k]
    have := Int.mul_ediv_add_emod (b+a/2) a
    omega
  have hr₀ := Int.emod_nonneg (b+a/2) (by omega : a ≠ 0)
  have hr₁ := Int.emod_lt_of_pos (b+a/2) ha
  have hB₁ : -a ≤ 2*B := by omega
  have hB₂ : 2*B ≤ a := by omega
  have hD : a*C = B^2+d := by dsimp [B,C]; linear_combination hdet
  have hC : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  have hN : n = a*(x+k*y)^2 + 2*B*(x+k*y)*y + C*y^2 := by
    dsimp [B,C]
    linear_combination hrep
  by_cases h : a ≤ C
  · exact ⟨a,B,C,x+k*y,y,ha,hB₁,hB₂,h,hD,hN⟩
  · exact reduce_form d n hd C B a y (x+k*y) hC (by rw [mul_comm]; exact hD)
      (by linear_combination hN)
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge h)

theorem reduced_from_root (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (root : IsSquare (-(d : ZMod n))) :
    ∃ a b c x y : ℤ, 0 < a ∧ -a ≤ 2*b ∧ 2*b ≤ a ∧ a ≤ c ∧
      a*c=b^2+d ∧ (n : ℤ)=a*x^2+2*b*x*y+c*y^2 := by
  obtain ⟨s,hs⟩ := root
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective s
  have hdiv : (n : ℤ) ∣ r^2+d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination -hs
  obtain ⟨c,hc⟩ := hdiv
  exact reduce_form d n (by exact_mod_cast hd) n r c 1 0
    (by exact_mod_cast hn) hc.symm (by ring)

private theorem leading_bound (d a b c : ℤ) (ha : 0 < a)
    (hl : -a ≤ 2*b) (hu : 2*b ≤ a) (hc : a ≤ c) (hdet : a*c=b^2+d) :
    3*a^2 ≤ 4*d := by
  nlinarith [mul_nonneg (show 0 ≤ a+2*b by omega) (show 0 ≤ a-2*b by omega),
    mul_nonneg ha.le (sub_nonneg.mpr hc)]

private theorem excluded_form (n a b c x y : ℤ) (hn : n%8=7)
    (eqn : n=a*x^2+2*b*x*y+c*y^2)
    (exclude : ∀ u v : ZMod 8, (a : ZMod 8)*u^2+2*(b : ZMod 8)*u*v+
      (c : ZMod 8)*v^2 ≠ 7) : False := by
  have seven : (n : ZMod 8) = 7 := (ZMod.intCast_eq_intCast_iff n 7 8).mpr hn
  rw [eqn] at seven
  push_cast at seven
  exact exclude x y seven

set_option maxHeartbeats 2400000 in
theorem forms_46 (n : ℕ) (hn : n%8=7) (root : IsSquare (-46 : ZMod n)) :
    (∃ x y : ℤ, (n : ℤ)=x^2+46*y^2) ∨
    (∃ x y : ℤ, (n : ℤ)=2*x^2+23*y^2) := by
  obtain ⟨a,b,c,x,y,ha,hl,hu,hc,det,eqn⟩ := reduced_from_root n 46
    (by omega) (by decide) (by simpa using root)
  norm_num at det
  have bound := leading_bound 46 a b c ha hl hu hc det
  have ha7 : a ≤ 7 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ a+8 by omega)]
  have bl : -3 ≤ b := by omega
  have bu : b ≤ 3 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=46) ∨ (a=2 ∧ b=0 ∧ c=23) ∨
      (a=5 ∧ (b=2 ∨ b= -2) ∧ c=10) := by
    interval_cases a <;> interval_cases b <;> try norm_num at det ⊢ <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,hb,rfl⟩
  · left; exact ⟨x,y,by linear_combination eqn⟩
  · right; exact ⟨x,y,by linear_combination eqn⟩
  · rcases hb with rfl|rfl <;> exact (excluded_form _ _ _ _ x y
      (by exact_mod_cast hn) eqn (by decide +kernel)).elim

set_option maxHeartbeats 4800000 in
theorem forms_118 (n : ℕ) (hn : n%8=7) (root : IsSquare (-118 : ZMod n)) :
    (∃ x y : ℤ, (n : ℤ)=x^2+118*y^2) ∨
    (∃ x y : ℤ, (n : ℤ)=7*x^2+2*x*y+17*y^2) := by
  obtain ⟨a,b,c,x,y,ha,hl,hu,hc,det,eqn⟩ := reduced_from_root n 118
    (by omega) (by decide) (by simpa using root)
  norm_num at det
  have bound := leading_bound 118 a b c ha hl hu hc det
  have ha12 : a ≤ 12 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a-13 by omega) (show 0 ≤ a+13 by omega)]
  have bl : -6 ≤ b := by omega
  have bu : b ≤ 6 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=118) ∨ (a=2 ∧ b=0 ∧ c=59) ∨
      (a=7 ∧ (b=1 ∨ b= -1) ∧ c=17) ∨ (a=11 ∧ (b=5 ∨ b= -5) ∧ c=13) := by
    interval_cases a <;> interval_cases b <;> try norm_num at det ⊢ <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,hb,rfl⟩|⟨rfl,hb,rfl⟩
  · left; exact ⟨x,y,by linear_combination eqn⟩
  · exact (excluded_form _ _ _ _ x y (by exact_mod_cast hn) eqn (by decide +kernel)).elim
  · right
    rcases hb with rfl|rfl
    · exact ⟨x,y,by linear_combination eqn⟩
    · exact ⟨-x,y,by linear_combination eqn⟩
  · rcases hb with rfl|rfl <;> exact (excluded_form _ _ _ _ x y
      (by exact_mod_cast hn) eqn (by decide +kernel)).elim

/-- The primitive triples (6,3,1) and (9,1,6) give the principal forms. -/
theorem from_principal (n d : ℕ) (hd : d=46 ∨ d=118)
    (rep : ∃ u v : ℤ, (n : ℤ)=u^2+(d : ℤ)*v^2) : OeisA280831.A n := by
  obtain ⟨u,v,h⟩ := rep
  have hn : n=u.natAbs^2+d*v.natAbs^2 := by
    exact_mod_cast (show (n:ℤ)=(u.natAbs:ℤ)^2 + (d:ℤ)*(v.natAbs:ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using h)
  rcases hd with rfl|rfl
  · exact ⟨6*v.natAbs,3*v.natAbs,v.natAbs,u.natAbs,by rw [hn]; ring,216*v.natAbs^2,by ring⟩
  · exact ⟨9*v.natAbs,v.natAbs,6*v.natAbs,u.natAbs,by rw [hn]; ring,129*v.natAbs^2,by ring⟩

/-- A coefficient in a representation of a number 7 modulo 8 must contain
a prime 3 modulo 4 to odd valuation. Every such prime sees the number as a square. -/
theorem coefficient_prime {n d w t : ℕ} (hn : n%8 = 7)
    (rep : n = w^2 + d*t^2) :
    ∃ q ∈ d.primeFactors, q%4 = 3 ∧ Odd (padicValNat q d) ∧ IsSquare (n : ZMod q) := by
  have impossible : ¬ ∃ x y : ℕ, d = x^2+y^2 := by
    rintro ⟨x,y,hxy⟩
    have hs : n = w^2+(x*t)^2+(y*t)^2 := by rw [rep,hxy]; ring
    have seven : (n : ZMod 8) = 7 := (ZMod.natCast_eq_natCast_iff n 7 8).mpr hn
    have small : ∀ a b c : ZMod 8, a^2+b^2+c^2 ≠ 7 := by decide +kernel
    apply small w (x*t) (y*t)
    rw [hs] at seven
    push_cast at seven
    exact seven
  rw [Nat.eq_sq_add_sq_iff] at impossible
  push Not at impossible
  obtain ⟨q,hq,h3,oddval⟩ := impossible
  have hzero : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hq)
  refine ⟨q,hq,h3,Nat.not_even_iff_odd.mp oddval,w,?_⟩
  rw [rep]
  push_cast
  simp [hzero,pow_two]

/-- For arbitrarily large primes in the residual class 263 modulo 264, every
possible coefficient has a prime factor above a prescribed bound. In particular,
no finite list of fixed triples scaled by a common factor covers this class. -/
theorem unbounded_coefficient_primes (K B : ℕ) :
    ∃ p > B, p.Prime ∧ p%264 = 263 ∧
      ∀ d w t : ℕ, p = w^2 + d*t^2 →
        ∃ q ∈ d.primeFactors, K < q ∧ q%4=3 ∧ Odd (padicValNat q d) := by
  let M := 264*K.factorial
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨p,hp,prime,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq B
    (q := M) (a := -1) hM.ne' ⟨-1,0,by ring⟩
  have dM : (M : ℤ) ∣ (p : ℤ)+1 := by
    have h := Int.modEq_iff_dvd.mp hmod
    obtain ⟨c,hc⟩ := h
    exact ⟨-c,by linarith⟩
  have natd : M ∣ p+1 := by exact_mod_cast dM
  have h264 : 264 ∣ p+1 := dvd_trans (Nat.dvd_mul_right _ _) natd
  have hres : p%264=263 := by omega
  refine ⟨p,hp,prime,hres,?_⟩
  intro d w t rep
  obtain ⟨q,hq,h3,oddval,hs⟩ := coefficient_prime (by omega : p%8=7) rep
  refine ⟨q,hq,?_,h3,oddval⟩
  by_contra! small
  have hqprime := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨hqprime⟩
  have divides : q ∣ p+1 := dvd_trans
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hqprime.pos small) 264) natd
  have zero : ((p : ZMod q)+1) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (p+1) q).mpr divides
  have minus : (p : ZMod q) = -1 := eq_neg_of_add_eq_zero_left zero
  exact (ZMod.exists_sq_eq_neg_one_iff.mp (minus ▸ hs)) h3

/-- No finite collection of coefficients covers the residual primes. -/
theorem finite_coefficients_miss (D : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p%264=263 ∧ ∀ d ∈ D, ∀ w t : ℕ, p ≠ w^2+d*t^2 := by
  obtain ⟨p,hp,prime,res,bad⟩ := unbounded_coefficient_primes (D.sup id) B
  refine ⟨p,hp,prime,res,?_⟩
  intro d hd w t eqn
  obtain ⟨q,hq,large,_,_⟩ := bad d w t eqn
  have qd := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
    (Nat.dvd_of_mem_primeFactors hq)
  exact (Nat.not_le_of_gt large) (qd.trans (Finset.le_sup (f:=id) hd))

/-- Every integer that is one modulo eight has an odd square root modulo
each power of two. Keep the signed quotient as part of the induction. -/
theorem square_lifts_two (a : ℤ) (ha : a%8=1) (k : ℕ) :
    ∃ x c : ℤ, Odd x ∧ a=x^2+8*(2:ℤ)^k*c := by
  induction k with
  | zero => exact ⟨1,a/8,by decide,by norm_num; omega⟩
  | succ k ih =>
    obtain ⟨x,c,hx,he⟩ := ih
    rcases Int.even_or_odd c with ⟨b,hb⟩|⟨b,hb⟩
    · refine ⟨x,b,hx,?_⟩
      rw [he,hb,pow_succ]
      ring
    · obtain ⟨r,hr⟩ := hx
      refine ⟨x+4*2^k,b-r-2^k,⟨r+2*2^k,by rw [hr]; ring⟩,?_⟩
      rw [he,hb,hr,pow_succ]
      ring

/-- Minus one is a sum of two squares modulo every odd modulus. Choose a
prime in the progression 2m−1 modulo 4m and use the two-square theorem. -/
theorem minus_one_two_squares (m : ℕ) (hm : Odd m) :
    ∃ u v : ZMod m, u^2+v^2 = -1 := by
  obtain ⟨k,hk⟩ := hm
  have hpM : 4*m ≠ 0 := by omega
  obtain ⟨p,_,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0
    (q := 4*m) (a := 2*(m:ℤ)-1) hpM ⟨2*(m:ℤ)-1,1-(m:ℤ),by push_cast; ring⟩
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp hmod
  push_cast at hc
  have hkz : (m : ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
  have pmod : (p : ℤ) = 4*((k:ℤ)-(m:ℤ)*c)+1 := by linear_combination -hc + 2*hkz
  have h4 : p%4 ≠ 3 := by
    have hz : (p : ℤ)%4 = 1 := by omega
    exact_mod_cast (show (p:ℤ)%4 ≠ 3 by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,huv⟩ := Nat.Prime.sq_add_sq (p:=p) h4
  have hpform : (p:ℤ)= (m:ℤ)*(2-4*c)-1 := by linear_combination -hc
  have hneg := congrArg (Int.castRingHom (ZMod m)) hpform
  have hneg' : (p : ZMod m) = -1 := by simpa using hneg
  refine ⟨u,v,?_⟩
  rw [← hneg']
  simpa using congrArg (Nat.castRingHom (ZMod m)) huv

/-- The two simultaneous polynomial equations have a solution modulo every
positive integer for any n in the full class seven modulo eight. -/
theorem all_moduli (n : ℕ) (hn : n%8=7) (M : ℕ) (hM : M ≠ 0) :
    ∃ x y z w r : ZMod M, (n : ZMod M)=x^2+y^2+z^2+w^2 ∧
      x^4+1680*y^3*z=r^2 := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM
  obtain ⟨u,v,huv⟩ := minus_one_two_squares m hm
  let a : ℕ := n/2
  have hn2 : n = 2*a+1 := by dsimp [a]; omega
  have n_odd : (n : ZMod m) = ((a:ZMod m)+1)^2 + ((a:ZMod m)*u)^2 + ((a:ZMod m)*v)^2 := by
    have hn' : (n : ZMod m)=2*(a:ZMod m)+1 := by
      simpa using congrArg (Nat.castRingHom (ZMod m)) hn2
    linear_combination hn' - (a:ZMod m)^2*huv
  have h8 : (n : ℤ)%8=7 := by exact_mod_cast hn
  obtain ⟨b,c,_,hb⟩ := square_lifts_two ((n:ℤ)-22) (by omega) k
  have hzero : (2 : ZMod (2^k))^k=0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^k)
  have lift := congrArg (Int.castRingHom (ZMod (2^k))) hb
  have n_two : (n : ZMod (2^k))=22+(b:ZMod (2^k))^2 := by
    simp [hzero] at lift
    linear_combination lift
  let e := ZMod.chineseRemainder (hm.coprime_two_left.pow_left k)
  let glue := fun (s : ZMod (2^k)) (t : ZMod m) => e.symm (s,t)
  let A := (a:ZMod m)+1
  refine ⟨glue 3 A,glue 2 0,glue 3 (a*u),glue b (a*v),glue 201 (A^2),?_,?_⟩
  · apply e.injective
    simp only [glue,map_natCast,map_add,map_pow,e.apply_symm_apply]
    apply Prod.ext
    · change _ = (3 : ZMod (2^k))^2+2^2+3^2+(b:ZMod (2^k))^2
      linear_combination n_two
    · change _ = A^2+0^2+((a:ZMod m)*u)^2+((a:ZMod m)*v)^2
      simpa [A] using n_odd
  · apply e.injective
    simp only [glue,map_add,map_mul,map_pow,map_ofNat,e.apply_symm_apply]
    apply Prod.ext
    · change (3 : ZMod (2^k))^4+1680*2^3*3=201^2
      norm_num
    · change A^4+1680*0^3*((a:ZMod m)*u)=(A^2)^2
      ring

/-- Every finite list misses arbitrarily large residual primes for which both
equations nevertheless have simultaneous solutions at every finite modulus. -/
theorem finite_rays_miss_locally_soluble (D : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p%264=263 ∧
      (∀ d ∈ D, ∀ w t : ℕ, p ≠ w^2+d*t^2) ∧
      ∀ M : ℕ, M ≠ 0 → ∃ x y z w r : ZMod M,
        (p : ZMod M)=x^2+y^2+z^2+w^2 ∧ x^4+1680*y^3*z=r^2 := by
  obtain ⟨p,hp,prime,res,miss⟩ := finite_coefficients_miss D B
  exact ⟨p,hp,prime,res,miss,all_moduli p (by omega)⟩

/-- The reciprocal-symbol computation is the 3 modulo 4 case used in the parent. -/
private theorem prime_recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p%4=3) (hq : q%4=3) (hne : p ≠ q) (h : IsSquare (p : ZMod q)) :
    IsSquare (-(q : ZMod p)) := by
  have hq0 := ZMod.prime_ne_zero p q hne
  have hp0 := ZMod.prime_ne_zero q p hne.symm
  have hleg := (legendreSym.eq_one_iff' q hp0).mpr h
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p:=q) (q:=p) hq hp
  have hneg := legendreSym.at_neg (p:=p) (a:=(q:ℤ)) (by omega : p≠2)
  have hchar := ZMod.χ₄_nat_three_mod_four hp
  have hz : (((-(q : ℤ)) : ℤ) : ZMod p) ≠ 0 := by simpa using hq0
  have hs := (legendreSym.eq_one_iff p hz).mp (by rw [hneg,hchar,hrec,hleg]; norm_num)
  simpa using hs

private theorem split_twice {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h7 : p%8=7) (hq : q%4=3) (hne : p ≠ q) (hs : IsSquare (p : ZMod q)) :
    IsSquare (-(2*(q : ZMod p))) := by
  have hq' := prime_recip (by omega : p%4=3) hq hne hs
  have ht := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr h7)
  rw [show -(2*(q : ZMod p)) = 2*(-(q : ZMod p)) by ring]
  exact ht.mul hq'

/-- At a prime seven modulo eight, splitting modulo 23 is exactly the
union of the two indicated classes of binary forms. -/
theorem criterion_46 {p : ℕ} (hp : p.Prime) (h7 : p%8=7) (hne : p ≠ 23) :
    IsSquare (p : ZMod 23) ↔
      (∃ u v : ℤ, (p : ℤ)=u^2+46*v^2) ∨ (∃ u v : ℤ, (p : ℤ)=2*u^2+23*v^2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  constructor
  · intro h
    apply forms_46 p h7
    simpa only [Nat.cast_ofNat,show (2 : ZMod p)*23=46 by norm_num] using
      split_twice (q:=23) h7 (by decide) hne h
  · rintro (⟨u,v,eqn⟩|⟨u,v,eqn⟩)
    · refine ⟨(u : ZMod 23),?_⟩
      simpa [show (46 : ZMod 23)=0 by decide,pow_two] using
        congrArg (Int.castRingHom (ZMod 23)) eqn
    · refine ⟨5*(u : ZMod 23),?_⟩
      have eq' : (p : ZMod 23)=2*(u : ZMod 23)^2 := by
        simpa [show (23 : ZMod 23)=0 by decide] using congrArg (Int.castRingHom (ZMod 23)) eqn
      rw [eq',← show (5 : ZMod 23)^2=2 by decide]
      ring

/-- The corresponding classification at 59 uses the reduced companion
form with coefficients 7, 2 and 17. -/
theorem criterion_118 {p : ℕ} (hp : p.Prime) (h7 : p%8=7) (hne : p ≠ 59) :
    IsSquare (p : ZMod 59) ↔
      (∃ u v : ℤ, (p : ℤ)=u^2+118*v^2) ∨ (∃ u v : ℤ, (p : ℤ)=7*u^2+2*u*v+17*v^2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  constructor
  · intro h
    apply forms_118 p h7
    simpa only [Nat.cast_ofNat,show (2 : ZMod p)*59=118 by norm_num] using
      split_twice (q:=59) h7 (by decide) hne h
  · rintro (⟨u,v,eqn⟩|⟨u,v,eqn⟩)
    · refine ⟨(u : ZMod 59),?_⟩
      simpa [show (118 : ZMod 59)=0 by decide,pow_two] using
        congrArg (Int.castRingHom (ZMod 59)) eqn
    · let U := (u : ZMod 59)
      let V := (v : ZMod 59)
      refine ⟨19*U+28*V,?_⟩
      calc
        (p : ZMod 59) = 7*U^2+2*U*V+17*V^2 := by
          simpa [U,V] using congrArg (Int.castRingHom (ZMod 59)) eqn
        _ = (19:ZMod 59)^2*U^2+2*(19*28)*U*V+28^2*V^2 := by
          rw [show (19:ZMod 59)^2=7 by decide,show (19:ZMod 59)*28=1 by decide,
            show (28:ZMod 59)^2=17 by decide]
          ring
        _ = _ := by ring

/-- An unrepresented prime in the assigned classes must survive both tests. -/
theorem surviving_forms {p : ℕ} (hp : p.Prime)
    (res : p%264 ∈ ([95,167,215,239,263] : List ℕ)) (miss : ¬ OeisA280831.A p) :
    (¬ IsSquare (p : ZMod 23) ∨ ∃ u v : ℤ, (p : ℤ)=2*u^2+23*v^2) ∧
    (¬ IsSquare (p : ZMod 59) ∨ ∃ u v : ℤ, (p : ℤ)=7*u^2+2*u*v+17*v^2) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  have h7 : p%8=7 := by omega
  constructor
  · by_cases h : IsSquare (p : ZMod 23)
    · rcases (criterion_46 hp h7 (by omega)).mp h with yes|other
      · exact (miss (from_principal p 46 (Or.inl rfl) yes)).elim
      · exact Or.inr other
    · exact Or.inl h
  · by_cases h : IsSquare (p : ZMod 59)
    · rcases (criterion_118 hp h7 (by omega)).mp h with yes|other
      · exact (miss (from_principal p 118 (Or.inr rfl) yes)).elim
      · exact Or.inr other
    · exact Or.inl h

end OMA.Sun1680

namespace OMA.R_OeisA280831_conjecture_R1_H2_R1_H1_R1

/-- The prime is a nonsquare modulo 23 and survives the second form test. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p%264 ∈ ([95,167,215,239,263] : List ℕ) →
  ¬ IsSquare (p : ZMod 23) →
  (¬ IsSquare (p : ZMod 59) ∨ ∃ u v : ℤ, (p : ℤ)=7*u^2+2*u*v+17*v^2) →
  OeisA280831.A p

/-- The companion form of determinant 46 represents the prime, which also
survives the second form test. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p%264 ∈ ([95,167,215,239,263] : List ℕ) →
  (∃ x y : ℤ, (p : ℤ)=2*x^2+23*y^2) →
  (¬ IsSquare (p : ZMod 59) ∨ ∃ u v : ℤ, (p : ℤ)=7*u^2+2*u*v+17*v^2) →
  OeisA280831.A p

theorem main : H1 → H2 → OMA.R_OeisA280831_conjecture_R1_H2_R1.H1 := by
  intro h₁ h₂ p hp res
  by_contra miss
  obtain ⟨first,second⟩ := OMA.Sun1680.surviving_forms hp res miss
  rcases first with nonsquare|companion
  · exact miss (h₁ p hp res nonsquare second)
  · exact miss (h₂ p hp res companion second)

end OMA.R_OeisA280831_conjecture_R1_H2_R1_H1_R1
