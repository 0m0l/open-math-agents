import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1

/-!
# Binary components when the repeated odd primes are five and eleven

Write a = 5m for the binary exponent. Each nonempty subset S of the
prime factors of m determines a prime p in the binary seed, of order
10 times the product of S. Such a prime is 571 modulo 1320 and supplies
an odd number of factors of eleven through p+1. A successor outside
the seed distinguishes each source. This gives an exponential lower
bound in the number of distinct prime factors of m for both the
eleven-adic budget and the number of ordinary prime factors needed.

The squarefree cyclotomic calculation follows the proof of @witeg4 in
PR #45127. The valuation accounting was motivated by @goncalomsdias's
desk note #356184. The hereditary sieve extends the single-index factor
tests in @abel314's notes #391605 and #397618 to mixed and square indices.

H1 is proved below. H2 bounds primes in one exact-order component,
and H3 excludes one power at each fixed prime index. The last theorem
shows that their conjunction is equivalent to the assigned uniform bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1

open Polynomial Finset

/-- An even-index cyclotomic factor divides the plus binomial at its half-index. -/
theorem half_factor {e : ℕ} (he : 0<e) :
    cyclotomic (2*e) ℤ ∣ (X:ℤ[X])^e+1 := by
  have pos : 0<2*e := by omega
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / ((2*e:ℕ):ℂ))
  have prim : IsPrimitiveRoot z (2*e) := Complex.isPrimitiveRoot_exp (2*e) pos.ne'
  rw [cyclotomic_eq_minpoly prim pos]
  apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral pos)
  have sq : (z^e)^2=1 := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact prim.pow_eq_one
  have neg := (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt he.ne' (by omega))
  simpa using add_eq_zero_iff_eq_neg.mpr neg

/-- Any prime divisor of such a component reaches the full dyadic seed. -/
theorem reaches_seed {m e q : ℕ} (odd : Odd m) (em : e∣m)
    (h : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) : q∣2^m+1 := by
  have ep : 0<e := Nat.pos_of_dvd_of_pos em (Nat.pos_of_ne_zero (by rintro rfl; simp at odd))
  have ev := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor ep)
  have small : q∣2^e+1 := by
    have integer : (q:ℤ)∣(2:ℤ)^e+1 := by simpa using h.trans ev
    exact_mod_cast integer
  obtain ⟨k,rfl⟩ := em
  have ko := (Nat.odd_mul.mp odd).2
  rw [pow_mul]
  exact small.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^e) 1)

theorem value_cast (d : ℕ) :
    (Int.castRingHom (ZMod 8)) ((cyclotomic (2 * d) ℤ).eval 2) =
      (cyclotomic (2 * d) (ZMod 8)).eval 2 := by
  have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 8)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at h
  simpa using h.symm

theorem squarefree_residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ p≠2) :
    (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) (∏ p∈S,p)=3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyclotomic_two]; decide
  | @insert p S hp ih =>
    have h := pr p (mem_insert_self _ _)
    have hpS : ∀ q∈S, q.Prime ∧ q≠2 := fun q hq => pr q (mem_insert_of_mem hq)
    have previous := ih hpS
    let d := ∏ q∈S,q
    have dpos : 0<d := prod_pos fun q hq => (hpS q hq).1.pos
    have dprime : ¬p∣d := by
      intro dv
      have inside : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1,dv,dpos.ne'⟩
      rw [show d.primeFactors=S from Nat.primeFactors_prod fun q hq => (hpS q hq).1] at inside
      exact hp inside
    have not2 : ¬p∣2 := fun dv => h.2 (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left h.1.ne_one)
    have cop : ¬p∣2*d := fun dv => (h.1.dvd_mul.mp dv).elim not2 dprime
    have eq := congrArg (Polynomial.eval (2:ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul h.1 cop (ZMod 8))
    rw [expand_eval,eval_mul] at eq
    have pbig : 3≤p := by have := h.1.two_le; omega
    have zero : (2:ZMod 8)^p=0 := by
      rw [show p=3+(p-3) by omega,pow_add]
      rw [show (2:ZMod 8)^3=0 by decide,zero_mul]
    have one : (cyclotomic (2*d) (ZMod 8)).eval 0=1 := by
      rw [← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)]
    change (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3 at previous
    change (cyclotomic (2*d) (ZMod 8)).eval ((2:ZMod 8)^p) =
      (cyclotomic (2*d*p) (ZMod 8)).eval 2 * (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d at eq
    rw [zero,one,previous] at eq
    have inverse : (3:ZMod 8)*3=1 := by decide
    have result := congrArg (fun x : ZMod 8 => x*3) eq
    simp only [one_mul,mul_assoc,inverse,mul_one] at result
    rw [prod_insert hp]
    change (cyclotomic (2*(p*d)) (ZMod 8)).eval 2=3
    rw [show 2*(p*d)=2*d*p by ring]
    simpa only [Nat.mul_assoc] using result.symm

theorem seed_class {m q : ℕ} (odd : Odd m) (pr : q.Prime) (hit : q∣2^m+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have mpos : m≠0 := by rintro rfl; simp at odd
  have d : 2∣2^m := dvd_pow_self 2 mpos
  have q2 : q≠2 := by
    rintro rfl
    omega
  obtain ⟨k,rfl⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have neg : (2 : ZMod q)^(2*k+1) = -1 := by linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,neg]
  ring

theorem special {m d : ℕ} (odd : Odd m) (dm : d∣m) (res : (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3) :
    ∃ q : ℕ, q.Prime ∧ (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d ∧ q%8=3 := by
  let x := ((fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d).toNat
  have positive : 0<(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := cyclotomic_pos' _ (by decide)
  have cast : (x:ℤ)=(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := Int.toNat_of_nonneg positive.le
  have xpos : x≠0 := by intro z; rw [z] at cast; omega
  by_contra! no
  have collapse (L : List ℕ) (all : ∀ q∈L,(q:ZMod 8)=1) : (L.prod : ZMod 8)=1 := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.prod_cons,Nat.cast_mul]
      rw [all a List.mem_cons_self,ih (fun q hq => all q (List.mem_cons_of_mem _ hq)),one_mul]
  have each (q : ℕ) (mem : q∈x.primeFactorsList) : (q:ZMod 8)=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dv := Nat.dvd_of_mem_primeFactorsList mem
    have di : (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := by rw [← cast]; exact_mod_cast dv
    have seed := reaches_seed odd dm di
    have one := (seed_class odd pr seed).resolve_right (no q pr di)
    exact (ZMod.natCast_eq_natCast_iff q 1 8).mpr (by simpa [Nat.ModEq] using one)
  have eq := collapse x.primeFactorsList each
  rw [Nat.prod_primeFactorsList xpos] at eq
  have lifted : ((x : ℤ) : ZMod 8) = 3 := by
    rw [cast]
    exact (value_cast d).trans res
  have ex : (x : ZMod 8) = 3 := by exact_mod_cast lifted
  exact (by decide : (1:ZMod 8)≠3) (eq.symm.trans ex)

/-- Coprimality with the binary seed prevents a characteristic dividing the index. -/
theorem exact_order {a e p : ℕ} (odd : Odd a) (co : a.Coprime (2^a+1)) (em : e∣a)
    (pr : p.Prime) (p2 : p≠2) (factor : (p:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) :
    orderOf (2 : ZMod p) = 2*e := by
  let _ : Fact p.Prime := ⟨pr⟩
  have bad : ¬p∣2*e := by
    intro h
    rcases pr.dvd_mul.mp h with d|d
    · exact p2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left pr.ne_one)
    · exact pr.not_dvd_one (co ▸ Nat.dvd_gcd (d.trans em) (reaches_seed odd em factor))
  let _ : NeZero ((2*e:ℕ):ZMod p) := ⟨fun z => bad ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  symm
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*e) (ZMod p)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic (2*e) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr factor)

/-- Every squarefree subproduct has a binary prime in the required class
whose exact half-order recovers the subproduct. -/
theorem witness {a : ℕ} (odd : Odd a) (co : a.Coprime (2^a+1)) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime ∧ p≠2) (em : (∏ p∈S,p) ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q∣2^a+1 ∧ q%8=3 ∧ orderOf (2 : ZMod q)=2*∏ p∈S,p := by
  obtain ⟨q,hq,factor,mod⟩ := special odd em (squarefree_residue S pr)
  exact ⟨q,hq,reaches_seed odd em factor,mod,exact_order odd co em hq (by omega) factor⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem shift_target {n x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xp : x.Prime) (xd : x∣n) (pp : p.Prime) (p2 : p≠2)
    (hit : p∣1+x^n.factorization x) : p∣n := by
  have mem := Nat.mem_primeFactors.mpr ⟨xp,xd,hn.2.ne'⟩
  have d := hit.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) mem)
  rw [prod_eq_two_mul hn] at d
  exact (pp.dvd_mul.mp d).resolve_left (fun bad => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp bad))

theorem simple_outside {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pp : p.Prime) (p2 : p≠2)
    (pd : p∣n) (outside : p∉S) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd hn.2.ne' pd
  have upper : ¬2≤n.factorization p := fun ge =>
    outside ((supp p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr ge⟩)
  omega

theorem exclusive {n l x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (lp : l.Prime)
    (l2 : l≠2) (sq : ¬l^2∣n) (hx : x∈n.primeFactors) (hy : y∈n.primeFactors)
    (ne : x≠y) (hit : l∣1+y^n.factorization y) : ¬l∣1+x^n.factorization x := by
  intro second
  let F := fun p : ℕ => 1+p^n.factorization p
  have sub : ({x,y}:Finset ℕ) ⊆ n.primeFactors := insert_subset hx (singleton_subset_iff.mpr hy)
  have part := prod_dvd_prod_of_subset {x,y} n.primeFactors F sub
  have both : F x * F y ∣ 2*n := by
    simpa only [prod_insert (by simpa using ne : x∉({y}:Finset ℕ)),prod_singleton,
      F,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] using part
  have double : l*l∣F x * F y := mul_dvd_mul second hit
  have cop := ((Nat.coprime_primes lp Nat.prime_two).mpr l2).pow_left 2
  exact sq (cop.dvd_of_dvd_mul_left ((pow_two l ▸ double).trans both))

theorem binary_target {n a p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (oa : Odd a) (pp : p.Prime) (p2 : p≠2) (hit : p∣2^a+1) : p∣n := by
  have ap : a≠0 := by rintro rfl; simp at oa
  have ex : n.factorization 2=a := by rw [Nat.factorization_def n Nat.prime_two,ha]
  have two := Nat.dvd_of_factorization_pos (p:=2) (n:=n) (by omega)
  exact shift_target hn Nat.prime_two two pp p2 (by simpa [ex,Nat.add_comm] using hit)

/-- Every ordinary binary prime congruent to one modulo five and three
modulo eight feeds an odd number of elevens. -/
theorem forced_eleven {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (pp : p.Prime) (mem : p∣n) (p5 : p%5=1) (eight : p%8=3) (p11 : p≠11) :
    n.factorization p=1 ∧ Odd ((p+1).factorization 11) ∧ p%1320=571 := by
  have p2 : p≠2 := by omega
  have p3 : p≠3 := by omega
  have out : p∉({5,11}:Finset ℕ) := by simp; omega
  have one := simple_outside hn set pp p2 mem out
  have res := classes p (Nat.mem_primeFactors.mpr ⟨pp,mem,hn.2.ne'⟩) p2 p3 out
  let u := (p+1)/4
  have eq : p+1=4*u := by dsimp [u]; omega
  have u3 : u%3=2 := by omega
  have u2 : u%2=1 := by omega
  have dv : u∣p+1 := eq ▸ dvd_mul_left u 4
  have v := ResidueSupply.odd_multiplicity u3 (by norm_num : Nat.Prime 11) (by decide)
    (by
      intro q qp qu qr
      have q2 : q≠2 := by rintro rfl; omega
      have q3 : q≠3 := by omega
      have q5 : q≠5 := by rintro rfl; have := qu.trans dv; omega
      by_contra h11
      have qn := shift_target hn pp mem qp q2 (by simpa [one,Nat.add_comm] using qu.trans dv)
      have cls := classes q (Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩) q2 q3 (by simp [q5,h11])
      omega)
  have up : u≠0 := by omega
  have ex : (p+1).factorization 11 = u.factorization 11 := by
    rw [eq,Nat.factorization_mul (by decide : 4≠0) up,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣4),zero_add]
  rw [←ex] at v
  have vp : 0 < (p+1).factorization 11 := by obtain ⟨i,hi⟩ := v; omega
  have elf := Nat.dvd_of_factorization_pos vp.ne'
  exact ⟨one,v,by omega⟩

/-- A number equal to three modulo five has a prime factor that is a
quadratic nonresidue modulo five. -/
theorem nonresidue_factor (b : ℕ) (res : b%5=3) : ∃ r, r.Prime ∧ r∣b ∧ (r%5=2 ∨ r%5=3) := by
  have induction_rule (v : ℕ) : (v%5=2 ∨ v%5=3) → ∃ r, r.Prime ∧ r∣v ∧ (r%5=2 ∨ r%5=3) := by
    induction v using Nat.recOnMul with
    | zero => norm_num
    | one => norm_num
    | prime q qp => intro h; exact ⟨q,qp,dvd_rfl,h⟩
    | mul a b ia ib =>
      intro h
      by_cases am : a%5=2 ∨ a%5=3
      · obtain ⟨r,rp,rdiv,mod⟩ := ia am
        exact ⟨r,rp,rdiv.trans (dvd_mul_right _ _),mod⟩
      · have bm : b%5=2 ∨ b%5=3 := by
          by_contra bn
          have ca : a%5=0 ∨ a%5=1 ∨ a%5=4 := by omega
          have cb : b%5=0 ∨ b%5=1 ∨ b%5=4 := by omega
          rw [Nat.mul_mod] at h
          rcases ca with h0|h0|h0 <;> rcases cb with h1|h1|h1 <;> simp [h0,h1] at h
        obtain ⟨r,rp,rdiv,mod⟩ := ib bm
        exact ⟨r,rp,rdiv.trans (dvd_mul_left _ _),mod⟩
  exact induction_rule b (Or.inr res)

/-- The nonresidue in the odd cofactor is simple. Its parent is its only
source, so it cannot occur in the original binary seed. -/
theorem new_child {n a p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : a=padicValNat 2 n) (oa : Odd a)
    (pp : p.Prime) (mem : p∣n) (p5 : p%5=1) (eight : p%8=3) (p11 : p≠11) :
    ∃ r : ℕ, r.Prime ∧ r∣p+1 ∧ r∣n ∧ n.factorization r=1 ∧
      (r%15=7 ∨ r%15=13) ∧ ¬r∣2^a+1 := by
  have ⟨one,_,crt⟩ := forced_eleven hn set classes pp mem p5 eight p11
  let u := (p+1)/4
  have eq : p+1=4*u := by dsimp [u]; omega
  have u5 : u%5=3 := by omega
  have u2 : u%2=1 := by omega
  obtain ⟨r,rp,ru,mod⟩ := nonresidue_factor u u5
  have r2 : r≠2 := by rintro rfl; omega
  have rd : r∣p+1 := eq ▸ ru.trans (dvd_mul_left _ _)
  have r3 : r≠3 := by rintro rfl; omega
  have out : r∉({5,11}:Finset ℕ) := by simp; omega
  have rn := shift_target hn pp mem rp r2 (by simpa [one,Nat.add_comm] using rd)
  have rone := simple_outside hn set rp r2 rn out
  have rmod := classes r (Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩) r2 r3 out
  have sq : ¬r^2∣n := fun h => out ((set r).mpr ⟨rp,r2,h⟩)
  have two_mem : 2∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,hn.2.ne'⟩
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def _ Nat.prime_two,←ha]
    rintro rfl; simp at oa
  have p_mem := Nat.mem_primeFactors.mpr ⟨pp,mem,hn.2.ne'⟩
  refine ⟨r,rp,rd,rn,rone,by omega,?_⟩
  intro hit
  apply exclusive hn rp r2 sq two_mem p_mem (by omega) (by simpa [one,Nat.add_comm] using rd)
  simpa [Nat.factorization_def _ Nat.prime_two,←ha,Nat.add_comm] using hit

/-- Every nonempty subset of prime divisors of m provides a distinct
eleven-donor. Its exact order records the product of the chosen subset. -/
theorem subset_donor {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : 5*m=padicValNat 2 n) (odd : Odd m) (five : ¬5∣m)
    (co : (5*m).Coprime (2^(5*m)+1)) (S : Finset ℕ) (sub : S⊆m.primeFactors) (ne : S.Nonempty) :
    ∃ p : ℕ, p.Prime ∧ p∣2^(5*m)+1 ∧ p%1320=571 ∧
      orderOf (2 : ZMod p)=10*(∏ q∈S,q) ∧ Odd ((p+1).factorization 11) := by
  classical
  have oddA : Odd (5*m) := (by decide : Odd 5).mul odd
  have nofive : 5∉S := fun h => five (Nat.dvd_of_mem_primeFactors (sub h))
  have prime (q) (hq : q∈S) := Nat.prime_of_mem_primeFactors (sub hq)
  have two (q) (hq : q∈S) : q≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors (sub hq)))
  let s := ∏ q∈S,q
  have divides : s∣m := (prod_dvd_prod_of_subset S m.primeFactors id sub).trans m.prod_primeFactors_dvd
  have gt : 1<s := by
    obtain ⟨q,hq⟩ := ne
    have qdiv : q∣s := dvd_prod_of_mem id hq
    exact (prime q hq).one_lt.trans_le (Nat.le_of_dvd (prod_pos fun r hr => (prime r hr).pos) qdiv)
  have lift : (∏ q∈insert 5 S,q) = 5*s := by rw [prod_insert nofive]
  have pr (q) (hq : q∈insert 5 S) : q.Prime ∧ q≠2 := by
    rcases mem_insert.mp hq with rfl|old
    · decide
    · exact ⟨prime q old,two q old⟩
  obtain ⟨p,pp,root,eight,order⟩ := witness oddA co (insert 5 S) pr
    (lift ▸ Nat.mul_dvd_mul_left 5 divides)
  rw [lift] at order
  have ord : orderOf (2 : ZMod p)=10*s := order.trans (by ring)
  have p2 : p≠2 := by omega
  let _ : Fact p.Prime := ⟨pp⟩
  have nt : (2:ZMod p)≠0 := fun h => p2 (((Nat.dvd_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))).resolve_left pp.ne_one)
  have group := ZMod.orderOf_dvd_card_sub_one nt
  rw [ord] at group
  have fivePred : 5∣p-1 := (by exact ⟨2*s,by ring⟩ : 5∣10*s).trans group
  have ppos := pp.pos
  have p5 : p%5=1 := by omega
  have ne11 : p≠11 := by
    have low := Nat.le_of_dvd (by omega : 0<p-1) group
    omega
  have pn := binary_target hn ha oddA pp p2 root
  obtain ⟨_,oddv,crt⟩ := forced_eleven hn set classes pp pn p5 eight ne11
  exact ⟨p,pp,root,crt,ord,oddv⟩

/-- The source 2 uses one copy of eleven. Every donor in this residue
class pays its whole eleven-adic valuation, even if the cofactor is large. -/
theorem exact_budget {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (oa : Odd a) (base : 11∣2^a+1)
    (D : Finset ℕ) (rows : ∀ p∈D,p∈n.primeFactors ∧ n.factorization p=1 ∧ p≠2) :
    1+(∑ p∈D,(p+1).factorization 11) ≤ n.factorization 11 := by
  classical
  have ap : a≠0 := by rintro rfl; simp at oa
  have ex : n.factorization 2=a := by rw [Nat.factorization_def _ Nat.prime_two,ha]
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0),hn.2.ne'⟩
  have no : 2∉D := fun h => (rows 2 h).2.2 rfl
  let f (p : ℕ) := 1+p^n.factorization p
  have sub : insert 2 D ⊆ n.primeFactors := insert_subset twoM (fun p hp => (rows p hp).1)
  have localProd := prod_dvd_prod_of_subset (insert 2 D) n.primeFactors f sub
  rw [show (∏ p∈n.primeFactors,f p)=2*n from OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at localProd
  have nonzero : (∏ p∈insert 2 D,f p)≠0 := prod_ne_zero_iff.mpr fun p _ => by dsimp [f]; omega
  have all := (Nat.factorization_le_iff_dvd nonzero (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr localProd 11
  rw [Nat.factorization_prod_apply (fun p _ => by dsimp [f]; omega),sum_insert no,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣2),zero_add] at all
  have eq (p) (hp : p∈D) : (f p).factorization 11=(p+1).factorization 11 := by simp [f,(rows p hp).2.1,Nat.add_comm]
  rw [sum_congr rfl eq] at all
  have low := (by norm_num : Nat.Prime 11).factorization_pos_of_dvd (Nat.succ_ne_zero _) base
  have base_pos : 0 < (f 2).factorization 11 := by
    simpa only [f,ex,Nat.add_comm 1 (2^a)] using low
  omega

/-- Simultaneous accounting in the seed and in its ordinary successors. -/
theorem donor_counts {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : 5*m=padicValNat 2 n) (odd : Odd m) (five : ¬5∣m)
    (co : (5*m).Coprime (2^(5*m)+1)) :
    let D := (2^(5*m)+1).primeFactors.filter (fun p => p%1320=571)
    let E := n.primeFactors.filter (fun r => (r%15=7 ∨ r%15=13) ∧ ¬r∣2^(5*m)+1)
    2^m.primeFactors.card ≤ D.card+1 ∧ D.card ≤ E.card ∧
      1+D.card ≤ 1+(∑ p∈D,(p+1).factorization 11) ∧
      1+(∑ p∈D,(p+1).factorization 11) ≤ n.factorization 11 := by
  classical
  let D := (2^(5*m)+1).primeFactors.filter (fun p => p%1320=571)
  let E := n.primeFactors.filter (fun r => (r%15=7 ∨ r%15=13) ∧ ¬r∣2^(5*m)+1)
  change _ ≤ D.card+1 ∧ D.card ≤ E.card ∧ _ ∧ _
  let A := m.primeFactors.powerset.erase ∅
  have subs (s : A) : s.val ⊆ m.primeFactors := mem_powerset.mp (mem_of_mem_erase s.property)
  have ne (s : A) : s.val.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_erase s.property)
  have wit (s : A) := subset_donor hn set classes ha odd five co s.val (subs s) (ne s)
  let f (s : A) := (wit s).choose
  have fD (s : A) : f s ∈ D := by
    obtain ⟨hp,hit,mod,_,_⟩ := (wit s).choose_spec
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hit,by positivity⟩,mod⟩
  have ord (s : A) : orderOf (2 : ZMod (f s))=10*(∏ q∈s.val,q) := (wit s).choose_spec.2.2.2.1
  have recover (s : A) : (∏ q∈s.val,q).primeFactors=s.val :=
    Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (subs s hq)
  have inj : Function.Injective (fun s : A => (⟨f s,fD s⟩ : D)) := by
    intro s t same
    have equal : f s=f t := congrArg Subtype.val same
    have h := ord s
    rw [equal,ord t] at h
    apply Subtype.ext
    rw [←recover s,←recover t,show (∏ q∈s.val,q)=(∏ q∈t.val,q) by omega]
  have bound : A.card≤D.card := by simpa using Fintype.card_le_of_injective _ inj
  have eq := card_erase_add_one (mem_powerset.mpr (empty_subset _) : (∅:Finset ℕ)∈m.primeFactors.powerset)
  rw [card_powerset] at eq
  have oddA : Odd (5*m) := (by decide : Odd 5).mul odd
  have info (p) (hp : p∈D) : p.Prime ∧ p∣n ∧ p%1320=571 := by
    obtain ⟨root,crt⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors root
    exact ⟨pr,binary_target hn ha oddA pr (by omega) (Nat.dvd_of_mem_primeFactors root),crt⟩
  have rows (p) (hp : p∈D) := forced_eleven hn set classes (info p hp).1 (info p hp).2.1
    (by have := (info p hp).2.2; omega) (by have := (info p hp).2.2; omega)
    (by have := (info p hp).2.2; omega)
  have child (p : D) := new_child hn set classes ha oddA (info p p.property).1 (info p p.property).2.1
    (by have := (info p p.property).2.2; omega) (by have := (info p p.property).2.2; omega)
    (by have := (info p p.property).2.2; omega)
  let g (p : D) := (child p).choose
  have hg (p : D) : g p ∈ E := by
    obtain ⟨pr,_,rn,_,mod,apart⟩ := (child p).choose_spec
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩,mod,apart⟩
  have g_inj : Function.Injective (fun p : D => (⟨g p,hg p⟩ : E)) := by
    intro p q same
    have equal : g p=g q := congrArg Subtype.val same
    by_contra ne
    have different : p.val≠q.val := fun e => ne (Subtype.ext e)
    obtain ⟨pr,hp,rn,simple,mod,_⟩ := (child p).choose_spec
    have hq : g p∣q.val+1 := equal ▸ (child q).choose_spec.2.1
    have pM := Nat.mem_primeFactors.mpr ⟨(info p p.property).1,(info p p.property).2.1,hn.2.ne'⟩
    have qM := Nat.mem_primeFactors.mpr ⟨(info q q.property).1,(info q q.property).2.1,hn.2.ne'⟩
    have sq : ¬(g p)^2∣n := fun h => by have := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp h; omega
    change g p % 15 = 7 ∨ g p % 15 = 13 at mod
    change g p ∣ p.val+1 at hp
    exact exclusive (l:=g p) hn pr (by omega) sq pM qM different
      (by simpa [(rows q q.property).1,Nat.add_comm] using hq)
      (by simpa [(rows p p.property).1,Nat.add_comm] using hp)
  have base : 11∣2^(5*m)+1 := by
    have d := odd.nat_add_dvd_pow_add_pow (2^5) 1
    rw [one_pow,←pow_mul] at d
    exact (by decide : 11∣2^5+1).trans d
  refine ⟨?_,by simpa using Fintype.card_le_of_injective _ g_inj,?_,exact_budget hn ha oddA base D ?_⟩
  · change A.card+1=2^m.primeFactors.card at eq
    omega
  · apply Nat.add_le_add_left
    calc D.card = ∑ _p∈D,1 := by simp
         _ ≤ _ := sum_le_sum (fun p hp => by obtain ⟨t,ht⟩ := (rows p hp).2.1; omega)
  · intro p hp
    obtain ⟨pr,pn,crt⟩ := info p hp
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩,(rows p hp).1,by omega⟩

/-- When the eleven-adic exponent is two, the index is a prime power.
The source 2 and one ordinary prime each supply exactly one eleven.
All other prime-power factors supply none. -/
theorem two_elevens {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : 5*m=padicValNat 2 n) (odd : Odd m) (five : ¬5∣m)
    (co : (5*m).Coprime (2^(5*m)+1)) (large : 1 < m) (two : n.factorization 11=2) :
    IsPrimePow m ∧ ∃ p∈n.primeFactors, p∣2^(5*m)+1 ∧ p%1320=571 ∧
      orderOf (2:ZMod p)=10*(∏ q∈m.primeFactors,q) ∧
      (2^(5*m)+1).factorization 11=1 ∧ (p+1).factorization 11=1 ∧
      ∀ q∈n.primeFactors,q≠2 → q≠p → ¬11∣1+q^n.factorization q := by
  classical
  have ⟨bound,_,pay,total⟩ := donor_counts hn set classes ha odd five co
  have powle : 2^m.primeFactors.card≤2 := by omega
  have cardpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr large)
  have one : m.primeFactors.card=1 := by
    by_contra ne
    have lower := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ m.primeFactors.card)
    omega
  obtain ⟨p,pp,seed,crt,ord,valuation⟩ := subset_donor hn set classes ha odd five co
    m.primeFactors (Subset.rfl) (Nat.nonempty_primeFactors.mpr large)
  have oa : Odd (5*m) := (by decide : Odd 5).mul odd
  have pn := binary_target hn ha oa pp (by omega) seed
  have pM := Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩
  have p2 : p≠2 := by omega
  have p1 := simple_outside hn set pp p2 pn (by simp; omega)
  have factor2 : n.factorization 2=5*m := by rw [ha,Nat.factorization_def n Nat.prime_two]
  have m2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0),hn.2.ne'⟩
  let w (q : ℕ) := (1+q^n.factorization q).factorization 11
  have all : (∑ q∈n.primeFactors,w q)=2 := by
    dsimp [w]
    rw [←Nat.factorization_prod_apply (fun i _ => by positivity),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣2),zero_add,two]
  have base : 11∣2^(5*m)+1 := by
    have d := odd.nat_add_dvd_pow_add_pow (2^5) 1
    rw [one_pow,←pow_mul] at d
    exact (by decide : 11∣2^5+1).trans d
  have wb : w 2=(2^(5*m)+1).factorization 11 := by simp only [w,factor2,Nat.add_comm 1]
  have wp : w p=(p+1).factorization 11 := by simp only [w,p1,pow_one,Nat.add_comm 1]
  have bpos : 0 < (2^(5*m)+1).factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd (by positivity) base
  have ppos : 0<(p+1).factorization 11 := by obtain ⟨j,hj⟩ := valuation; omega
  have used (T : Finset ℕ) (sub : T⊆n.primeFactors) : (∑ q∈T,w q)≤2 := by
    rw [←all]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have both := used {2,p} (insert_subset m2 (singleton_subset_iff.mpr pM))
  simp only [sum_insert (by simpa using p2.symm : 2∉({p}:Finset ℕ)),sum_singleton,wb,wp] at both
  refine ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr one,p,pM,seed,crt,ord,by omega,by omega,?_⟩
  intro q qM q2 qp hit
  have third := used {2,p,q} (insert_subset m2 (insert_subset pM (singleton_subset_iff.mpr qM)))
  simp only [sum_insert (by simp [p2.symm,q2.symm] : 2∉({p,q}:Finset ℕ)),
    sum_insert (by simpa using qp.symm : p∉({q}:Finset ℕ)),sum_singleton,wb,wp] at third
  have qpos : 0 < w q := (by norm_num : Nat.Prime 11).factorization_pos_of_dvd (by positivity) hit
  omega

/-- A single incompatible source at any divisor of the index rules out
all odd multiples of that divisor. -/
theorem forbidden_divisor {n m u p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : 5*m=padicValNat 2 n) (odd : Odd m)
    (pr : p.Prime) (p11 : p≠11) (v : p%8=3) (r : p%5=1)
    (bad : p%1320≠571) (hit : (2:ZMod p)^(5*u)+1=0) : ¬u∣m := by
  rintro ⟨k,hk⟩
  have ko : Odd k := (Nat.odd_mul.mp (hk ▸ odd)).2
  have lift := ko.nat_add_dvd_pow_add_pow (2^(5*u)) 1
  rw [one_pow,←pow_mul] at lift
  have seed : p∣2^(5*u)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hit)
  have full : p∣2^(5*m)+1 := by simpa only [hk,Nat.mul_assoc] using seed.trans lift
  have pn := binary_target hn ha ((by decide : Odd 5).mul odd) pr (by omega) full
  exact bad (forced_eleven hn set classes pr pn r v p11).2.2

/-- Lucas' test with a factored predecessor, so that the large
certificates in the sieve only use modular exponentiation. -/
theorem lucas_list {p g : ℕ} (factors : List ℕ) (factorization : factors.prod=p-1)
    (fermat : (g:ZMod p)^(p-1)=1)
    (tests : ∀ q∈factors,q.Prime ∧ (g:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  refine lucas_primality p (g:ZMod p) fermat ?_
  intro r hr hd
  have factor (s : List ℕ) : r∣s.prod → ∃ q∈s,r∣q := by
    induction s with
    | nil => simp [hr.not_dvd_one]
    | cons a s ih =>
      intro dv
      rcases hr.dvd_mul.mp (by simpa only [List.prod_cons] using dv) with h|h
      · exact ⟨a,List.mem_cons_self,h⟩
      · obtain ⟨q,hq,rq⟩ := ih h
        exact ⟨q,List.mem_cons_of_mem _ hq,rq⟩
  obtain ⟨q,hq,rq⟩ := factor factors (factorization ▸ hd)
  obtain ⟨prime,failed⟩ := tests q hq
  rwa [(Nat.prime_dvd_prime_iff_eq hr prime).mp rq]

private theorem prime1038811 : Nat.Prime 1038811 := by
  refine lucas_list (g:=3) [2, 3, 5, 31, 1117] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime7568611 : Nat.Prime 7568611 := by
  refine lucas_list (g:=23) [2, 3, 5, 7, 23, 1567] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime2268691 : Nat.Prime 2268691 := by
  refine lucas_list (g:=12) [2, 3, 5, 47, 1609] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime1582171 : Nat.Prime 1582171 := by
  refine lucas_list (g:=14) [2, 3, 5, 23, 2293] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime4021051 : Nat.Prime 4021051 := by
  refine lucas_list (g:=10) [2, 3, 5, 5, 11, 2437] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime17720011 : Nat.Prime 17720011 := by
  refine lucas_list (g:=7) [2, 3, 3, 5, 7, 11, 2557] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime21392251 : Nat.Prime 21392251 := by
  refine lucas_list (g:=3) [2, 3, 5, 5, 5, 11, 2593] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime3111331 : Nat.Prime 3111331 := by
  refine lucas_list (g:=10) [2, 3, 5, 37, 2803] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime23659171 : Nat.Prime 23659171 := by
  refine lucas_list (g:=3) [2, 3, 5, 191, 4129] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime1194211 : Nat.Prime 1194211 := by
  refine lucas_list (g:=3) [2, 3, 3, 3, 5, 4423] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime4473811 : Nat.Prime 4473811 := by
  refine lucas_list (g:=10) [2, 3, 3, 5, 11, 4519] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime1242811 : Nat.Prime 1242811 := by
  refine lucas_list (g:=3) [2, 3, 3, 3, 5, 4603] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime1524931 : Nat.Prime 1524931 := by
  refine lucas_list (g:=3) [2, 3, 5, 11, 4621] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime8511331 : Nat.Prime 8511331 := by
  refine lucas_list (g:=3) [2, 3, 5, 61, 4651] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime602584891 : Nat.Prime 602584891 := by
  refine lucas_list (g:=10) [2, 3, 5, 17, 1009, 1171] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime125408611 : Nat.Prime 125408611 := by
  refine lucas_list (g:=10) [2, 3, 3, 5, 1009, 1381] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime50339011 : Nat.Prime 50339011 := by
  refine lucas_list (g:=7) [2, 3, 5, 1009, 1663] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime52155211 : Nat.Prime 52155211 := by
  refine lucas_list (g:=3) [2, 3, 5, 1009, 1723] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime162798451 : Nat.Prime 162798451 := by
  refine lucas_list (g:=7) [2, 3, 5, 5, 1021, 1063] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime360178171 : Nat.Prime 360178171 := by
  refine lucas_list (g:=10) [2, 3, 5, 11, 1021, 1069] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime157053691 : Nat.Prime 157053691 := by
  refine lucas_list (g:=3) [2, 3, 3, 5, 1321, 1321] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime3719534131 : Nat.Prime 3719534131 := by
  refine lucas_list (g:=10) [2, 3, 3, 5, 13, 1783, 1783] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

private theorem prime14388344851 : Nat.Prime 14388344851 := by
  refine lucas_list (g:=10) [2, 3, 5, 5, 11, 2953, 2953] (by decide) (by reduce_mod_char) ?_
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by reduce_mod_char; decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Twenty-five prime indices, six products of distinct primes, and three
prime squares have explicit incompatible source primes. -/
theorem excluded_indices {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (set : ∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (classes : ∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1)
    (ha : 5*m=padicValNat 2 n) (odd : Odd m) :
    ∀ u ∈ ([1117, 1483, 1567, 1609, 2251, 2293,
       2437, 2557, 2593, 2731, 2803, 3259,
       3373, 3607, 3919, 4003, 4027, 4129,
       4423, 4519, 4567, 4603, 4621, 4651,
       4831, 1009*1171, 1009*1381, 1009*1663, 1009*1723, 1021*1063,
       1021*1069, 1321^2, 1783^2, 2953^2] : List ℕ), ¬u∣m := by
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forbidden_divisor (p:=1038811) hn set classes ha odd prime1038811
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=44491) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=7568611) hn set classes ha odd prime7568611
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=2268691) hn set classes ha odd prime2268691
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=67531) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=1582171) hn set classes ha odd prime1582171
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=4021051) hn set classes ha odd prime4021051
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=17720011) hn set classes ha odd prime17720011
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=21392251) hn set classes ha odd prime21392251
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=81931) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=3111331) hn set classes ha odd prime3111331
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=97771) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=303571) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=108211) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=117571) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=120091) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=120811) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=23659171) hn set classes ha odd prime23659171
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=1194211) hn set classes ha odd prime1194211
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=4473811) hn set classes ha odd prime4473811
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=685051) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=1242811) hn set classes ha odd prime1242811
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=1524931) hn set classes ha odd prime1524931
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=8511331) hn set classes ha odd prime8511331
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=144931) hn set classes ha odd (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=602584891) hn set classes ha odd prime602584891
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=125408611) hn set classes ha odd prime125408611
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=50339011) hn set classes ha odd prime50339011
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=52155211) hn set classes ha odd prime52155211
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=162798451) hn set classes ha odd prime162798451
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=360178171) hn set classes ha odd prime360178171
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=157053691) hn set classes ha odd prime157053691
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=3719534131) hn set classes ha odd prime3719534131
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact forbidden_divisor (p:=14388344851) hn set classes ha odd prime14388344851
      (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)

/-- Exact orders distinguish all nonempty subsets of the prime support.
The total eleven-adic valuation and the number of fresh children both
pay for the source primes. -/
def H1 : Prop :=
  ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q,q∈({5,11}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) →
    (∀ q∈n.primeFactors,q≠2 → q≠3 → q∉({5,11}:Finset ℕ) → q%3=1) →
    5*m=padicValNat 2 n → Odd m → ¬5∣m → (5*m).Coprime (2^(5*m)+1) →
    (∀ S ⊆ m.primeFactors, S.Nonempty → ∃ p : ℕ, p.Prime ∧ p∣2^(5*m)+1 ∧
      p%1320=571 ∧ orderOf (2 : ZMod p)=10*(∏ q∈S,q) ∧ Odd ((p+1).factorization 11)) ∧
    (let D := (2^(5*m)+1).primeFactors.filter (fun p => p%1320=571)
     let E := n.primeFactors.filter (fun r => (r%15=7 ∨ r%15=13) ∧ ¬r∣2^(5*m)+1)
     2^m.primeFactors.card ≤ D.card+1 ∧ D.card ≤ E.card ∧
       1+D.card ≤ 1+(∑ p∈D,(p+1).factorization 11) ∧
       1+(∑ p∈D,(p+1).factorization 11) ≤ n.factorization 11)

theorem subset_and_budget : H1 := by
  intro n m hn supp cls ha odd nofive cop
  exact ⟨subset_donor hn supp cls ha odd nofive cop,donor_counts hn supp cls ha odd nofive cop⟩

/-- Uniformly bound the seed primes in the one exact-order component
indexed by the full radical of m and congruent to 571 modulo 1320. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p%1320=571 →
       orderOf (2 : ZMod p)=10*(∏ q∈m.primeFactors,q) → p≤B

/-- At each fixed eligible prime index t, exclude a single power from
dividing m across all candidates. The exponent may depend on t. -/
def H3 : Prop :=
  ∀ t : ℕ, ∃ J : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    t.Prime → t%3=1 → 312<t → ¬t^J∣m

/-- A distinguished full-radical prime bounds each prime index. -/
theorem support_below {m p B : ℕ} (pp : p.Prime) (crt : p%1320=571)
    (full : orderOf (2 : ZMod p)=10*(∏ q∈m.primeFactors,q)) (bound : p≤B)
    {t : ℕ} (ht : t∈m.primeFactors) : t≤B := by
  let _ : Fact p.Prime := ⟨pp⟩
  have two : (2:ZMod p)≠0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h|h <;> omega
  have od := ZMod.orderOf_dvd_card_sub_one two
  rw [full] at od
  have dv : t∣∏ q∈m.primeFactors,q := dvd_prod_of_mem id ht
  have hd := (dv.trans (dvd_mul_left _ 10)).trans od
  exact (Nat.le_of_dvd (by have := pp.two_le; omega) hd).trans (by omega)

/-- Bounded support and one excluded power for each prime give a single
explicit product bound. -/
theorem tower_bound {m B : ℕ} (J : ℕ → ℕ) (pos : 0 < m)
    (cap : ∀ t ∈ m.primeFactors,t≤B) (tower : ∀ t∈m.primeFactors,¬t^(J t)∣m) :
    m ≤ ∏ p∈(range (B+1)).filter Nat.Prime,p^(J p) := by
  classical
  let T := (range (B+1)).filter Nat.Prime
  have sub : m.primeFactors ⊆ T := fun t ht => mem_filter.mpr
    ⟨mem_range.mpr (by have := cap t ht; omega),Nat.prime_of_mem_primeFactors ht⟩
  have low (t) (ht : t∈m.primeFactors) : m.factorization t ≤ J t := by
    have h : t^(J t)∣m ↔ J t ≤ m.factorization t :=
      (Nat.prime_of_mem_primeFactors ht).pow_dvd_iff_le_factorization pos.ne'
    have fail := tower t ht
    omega
  calc m = ∏ p∈m.primeFactors,p^m.factorization p := Nat.prod_primeFactors_pow_factorization pos.ne'
       _ ≤ ∏ p∈m.primeFactors,p^(J p) := Finset.prod_le_prod' fun p hp =>
         Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (low p hp)
       _ ≤ ∏ p∈T,p^(J p) := Nat.le_of_dvd
         (prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _)
         (prod_dvd_prod_of_subset m.primeFactors T (fun p => p^(J p)) sub)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro structural bounded localPower
  obtain ⟨B,bound⟩ := bounded
  choose J tower using localPower
  refine ⟨5*(∏ p∈(range (B+1)).filter Nat.Prime,p^(J p)),?_⟩
  intro n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
      large earlier yp y3 dy order root e5 ey exceptional
      cls supply cop quot val oddrow branch
  have maxDonor := bound n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
      large earlier yp y3 dy order root e5 ey exceptional
      cls supply cop quot val oddrow branch
  have fixedPower (t) := tower t n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
      large earlier yp y3 dy order root e5 ey exceptional
      cls supply cop quot val oddrow branch
  obtain ⟨rfl,rfl⟩ := branch
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm := large (by decide)
  have witnesses := (structural n m hn supp cls (exp ▸ ha) odd nofive (exp ▸ cop)).1
  obtain ⟨p,pp,seed,crt,ord,_⟩ := witnesses m.primeFactors (Subset.rfl) (Nat.nonempty_primeFactors.mpr (by omega))
  have capped := maxDonor p pp (exp ▸ seed) crt ord
  have boundM := tower_bound J (by omega : 0 < m) (fun t ht => support_below pp crt ord capped ht) (by
    intro t ht
    have tp := Nat.prime_of_mem_primeFactors ht
    obtain ⟨t3,lt⟩ := primes t tp (Nat.dvd_of_mem_primeFactors ht)
    exact fixedPower t tp t3 lt)
  rw [exp]
  exact Nat.mul_le_mul_left 5 boundM

/-- Both residual assertions also follow from a bound for the binary
exponent, giving an equivalence with the assigned case. -/
theorem residual_iff : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.H1 ↔ H2 ∧ H3 := by
  constructor
  · rintro ⟨A,h⟩
    constructor
    · refine ⟨2^A+1,?_⟩
      intro n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
          large earlier yp y3 dy order root e5 ey exceptional
          cls supply cop quot val oddrow branch p pp seed crt ord
      have le := h n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
          large earlier yp y3 dy order root e5 ey exceptional
          cls supply cop quot val oddrow branch
      exact (Nat.le_of_dvd (by positivity) seed).trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) le) 1)
    · intro t
      refine ⟨A+1,?_⟩
      intro n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
          large earlier yp y3 dy order root e5 ey exceptional
          cls supply cop quot val oddrow branch tp t3 tlarge hit
      have le := h n a d m y hn ha supp three exp a6 dp d3 nofive m6 primes
          large earlier yp y3 dy order root e5 ey exceptional
          cls supply cop quot val oddrow branch
      have ge := large (by have := branch.1; omega)
      have bound := Nat.le_of_dvd (by omega : 0 < m) hit
      have growth : A+1 < t^(A+1) := Nat.lt_pow_self tp.one_lt
      obtain ⟨d5,_⟩ := branch
      rw [d5] at exp
      omega
  · rintro ⟨bounded,powers⟩
    exact main subset_and_budget bounded powers

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1
