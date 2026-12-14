import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2
import Mathlib.NumberTheory.LucasPrimality

/-! Mixed successors of a single repeated odd prime in a unitary perfect number.
The order of each repeated-seed prime detects an odd divisor of the exponent.
Every such root occupies an additional simple prime outside the two seeds.
When all ordinary children of a nonpaying root return to the core, the
residues of its roots have a discrete product constraint at 23 and 53.
Five small-core exclusions are known from #56168. The 41/53 supports used
in H4 come from #66132 and #67036. Specific certificate sources are credited below. -/

/- Ordinary prime factors outside a fixed multiplicative subgroup at the first two levels of the repeated component. -/

namespace MixedDonorResidues

open Finset

private theorem prime_outside {m z k : ℕ} (hm : m ≠ 0) (bad : (m : ZMod z)^k ≠ 1) :
    ∃ q ∈ m.primeFactors, (q : ZMod z)^k ≠ 1 := by
  by_contra! all
  apply bad
  have eq := congrArg (fun n : ℕ => (n : ZMod z)^k) (Nat.prod_primeFactors_pow_factorization hm)
  simp only [Nat.cast_prod, Nat.cast_pow, ← Finset.prod_pow] at eq
  rw [eq]
  exact prod_eq_one fun p h => by rw [pow_right_comm, all p h, one_pow]

/-- The odd part of a repeated seed reduces to the inverse of two modulo z.
Every subgroup excluding two must omit at least one of its prime factors. -/
theorem root_outside {z e k : ℕ} (he : 0 < e) (four : z^e % 4 = 1)
    (nontrivial : (2 : ZMod z)^k ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ z^e+1 ∧ (q : ZMod z)^k ≠ 1 := by
  let M := (z^e+1)/2
  have twice : 2*M = z^e+1 := by dsimp [M]; omega
  have pos : 0<M := by dsimp [M]; omega
  have inverse : (2 : ZMod z)*(M : ZMod z) = 1 := by
    have cast := congrArg (fun n : ℕ => (n : ZMod z)) twice
    simpa [he.ne'] using cast
  have bad : (M : ZMod z)^k ≠ 1 := by
    intro h
    apply nontrivial
    simpa only [mul_pow,h,mul_one,one_pow] using congrArg (fun x : ZMod z => x^k) inverse
  obtain ⟨q,hq,escape⟩ := prime_outside pos.ne' bad
  have dm := Nat.dvd_of_mem_primeFactors hq
  have odd : ¬2 ∣ M := by dsimp [M]; omega
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, fun eq => odd (eq ▸ dm),
    twice ▸ dm.trans (dvd_mul_left M 2),escape⟩

/-- For all three large-level cores, some ordinary root has residue neither
one nor minus one modulo the repeated prime. In particular its shift pays no z. -/
theorem nonpaying_root {z e : ℕ} (hz : z ∈ ({23,41,53}:Finset ℕ))
    (he : 0<e) (ev : Even e) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ z^e+1 ∧
      (q : ZMod z) ≠ 1 ∧ (q : ZMod z) ≠ -1 ∧ ¬z∣q+1 := by
  have hp : z.Prime := (show ∀ z ∈ ({23,41,53}:Finset ℕ), z.Prime by decide) z hz
  have square : z^2 ≡ 1 [MOD 4] :=
    (show ∀ z ∈ ({23,41,53}:Finset ℕ), z^2 ≡ 1 [MOD 4] by decide) z hz
  obtain ⟨v,hv⟩ := ev
  have mod4 : z^e % 4=1 := by
    change z^e ≡ 1 [MOD 4]
    rw [show e=2*v by omega, pow_mul]
    simpa using square.pow v
  have bad : (2 : ZMod z)^2 ≠ 1 := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> decide
  let : Fact z.Prime := ⟨hp⟩
  obtain ⟨q,pr,odd,dvd,outs⟩ := root_outside he mod4 bad
  obtain ⟨ne,neg⟩ := sq_ne_one_iff.mp outs
  refine ⟨q,pr,odd,dvd,ne,neg,?_⟩
  intro zd
  have eq := (ZMod.natCast_eq_zero_iff (q+1) z).mpr zd
  push_cast at eq
  exact neg (eq_neg_of_add_eq_zero_left eq)

/-- Modulo 41, both 1 and -3 have eighth power 1 while 2 does not.
This forces a root and an odd child whose two shifts are coprime to 41. -/
theorem nonpaying_child_41 {e : ℕ} (he : 0<e)
    (modulus : ∀ q : ℕ, q.Prime → q≠2 → q∣41^e+1 → 4∣q-1) :
    ∃ q r : ℕ, q.Prime ∧ q≠2 ∧ q∣41^e+1 ∧
      (q : ZMod 41)^8 ≠ 1 ∧ ¬41∣q+1 ∧
      r.Prime ∧ r≠2 ∧ r∣(q+1)/2 ∧ r<q ∧
      (r : ZMod 41) ≠ 1 ∧ (r : ZMod 41) ≠ -1 ∧ ¬41∣r+1 := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have mod4 : (41:ℕ)^e%4=1 := by
    change 41^e ≡ 1 [MOD 4]
    simpa using (show 41 ≡ 1 [MOD 4] by decide).pow e
  obtain ⟨q,pr,odd,dvd,out⟩ := root_outside he mod4 (by decide : (2 : ZMod 41)^8 ≠ 1)
  have pp := pr.one_lt
  have four := modulus q pr odd dvd
  let M := (q+1)/2
  have twice : 2*M=q+1 := by dsimp [M]; omega
  have small : M<q := by dsimp [M]; omega
  have pos : 0<M := by dsimp [M]; omega
  have Modd : ¬2∣M := by dsimp [M]; omega
  have relation : (q:ZMod 41)=2*(M:ZMod 41)-1 := by
    have eq := congrArg (fun n : ℕ => (n:ZMod 41)) twice
    push_cast at eq
    linear_combination -eq
  have bad : (M:ZMod 41)^2≠1 := by
    intro eq
    apply out
    rw [relation]
    rcases sq_eq_one_iff.mp eq with a | a <;> rw [a] <;> decide
  have cop {a : ℕ} (h : (a : ZMod 41) ≠ -1) : ¬41∣a+1 := by
    intro d
    have b := (ZMod.natCast_eq_zero_iff (a+1) 41).mpr d
    push_cast at b
    exact h (eq_neg_of_add_eq_zero_left b)
  obtain ⟨r,hr,escape⟩ := prime_outside pos.ne' bad
  have rd := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨ne,neg⟩ := sq_ne_one_iff.mp escape
  refine ⟨q,r,pr,odd,dvd,out,cop (by rintro a; apply out; rw [a]; decide),
    Nat.prime_of_mem_primeFactors hr, fun eq => Modd (eq ▸ rd),rd,
    (Nat.le_of_dvd pos rd).trans_lt small,ne,neg,cop neg⟩

end MixedDonorResidues

/- Odd divisors of the repeated exponent supply distinct prime roots of its successor.
The cyclotomic half-factor proof is from #45127. The LTE argument
is the general odd-prime-square lemma from the merged Erdos1052EvenThree reduction. -/

namespace MixedDivisorRoots

open Finset Polynomial OMA.R_Erdos1052_erdos_1052_R1

private theorem half_factor {e : ℕ} (he : 0<e) :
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

private theorem odd_prime_square_dvd_successor {p b m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpm : p ∣ m) (hpn : p ∣ b^m+1) : p^2 ∣ b^m+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  obtain ⟨k,hk⟩ := hpm
  have hk' : m=k*p := by simpa [Nat.mul_comm] using hk
  have hlow : p ∣ b^k+1 := by
    apply (ZMod.natCast_eq_zero_iff (b^k+1) p).mp
    have h := (ZMod.natCast_eq_zero_iff (b^m+1) p).mpr hpn
    have hx : ((b:ZMod p)^k)^p+1=0 := by simpa [hk',pow_mul] using h
    simpa only [ZMod.pow_card,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using hx
  have hnot : ¬p∣b^k := by
    intro hd
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hlow hd)
  have hv := padicValNat.pow_add_pow (x:=b^k) (y:=1) hpodd
    (by simpa using hlow) hnot hpodd
  have hbase : 1≤padicValNat p (b^k+1) := one_le_padicValNat_of_dvd (by omega) hlow
  have hvalue : padicValNat p (b^m+1)=padicValNat p (b^k+1)+1 := by
    simpa [←pow_mul,←hk',padicValNat_self] using hv
  apply (padicValNat_dvd_iff_le (by omega)).mpr
  omega

private theorem odd_prime_divisor {m : ℕ} (hm : 2 < m) (h4 : ¬4∣m) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣m := by
  by_cases h : 2∣m
  · obtain ⟨b,rfl⟩ := h
    obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
    refine ⟨q,hq,?_,qd.trans (dvd_mul_left b 2)⟩
    rintro rfl
    omega
  · obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    exact ⟨q,hq,fun e => h (e ▸ qd),qd⟩

/-- A cyclotomic component at every index e/v with v odd contains an odd prime
of exact order 2*(e/v), when the odd part of the successor is squarefree. -/
theorem exact_layer {z e m v : ℕ} (hz : 3≤z) (hm : 0 < m) (hv : Odd v) (he : e=m*v)
    (h4 : ¬4∣z^e+1) (hs : ∀ q, q.Prime → q≠2 → ¬q^2∣z^e+1) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣z^m+1 ∧ q∣z^e+1 ∧ orderOf (z : ZMod q)=2*m := by
  let L := ((cyclotomic (2*m) ℤ).eval (z:ℤ)).natAbs
  have hL : 2<L := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=2*m) (q:=z) (by omega) (by omega)
    change 2 < ((cyclotomic (2*m) ℤ).eval (z:ℤ)).natAbs
    omega
  have dvdL : L∣z^m+1 := by
    have ev := Polynomial.eval_dvd (x:=(z:ℤ)) (half_factor hm)
    simp only [Polynomial.eval_add,eval_pow,eval_X,eval_one] at ev
    have aux : (z:ℤ)^m+1=((z^m+1:ℕ):ℤ) := by push_cast; rfl
    rw [aux] at ev
    exact (Int.natAbs_dvd_natAbs.mpr ev : L ∣ (((z^m+1:ℕ):ℤ)).natAbs)
  have lift : z^m+1 ∣ z^e+1 := by
    rw [he,pow_mul]
    simpa using hv.nat_add_dvd_pow_add_pow (z^m) 1
  have sf : ¬4∣L := fun h => h4 (h.trans (dvdL.trans lift))
  obtain ⟨q,qp,q2,qd⟩ := odd_prime_divisor hL sf
  have small := qd.trans dvdL
  have full := small.trans lift
  have qi : ¬q∣2*m := by
    intro hq
    rcases qp.dvd_mul.mp hq with qtwo | qm
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp qtwo)
    · have qe : q∣e := he ▸ qm.trans (dvd_mul_right m v)
      exact hs q qp q2 (odd_prime_square_dvd_successor qp q2 qe full)
  let _ : Fact q.Prime := ⟨qp⟩
  let _ : NeZero ((2*m:ℕ):ZMod q) := ⟨fun h => qi ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  refine ⟨q,qp,q2,small,full,?_⟩
  symm
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*m) (ZMod q)).eval (z:ZMod q)=0
  have cast := Polynomial.eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic (2*m) ℤ) (z:ℤ)
  rw [Polynomial.map_cyclotomic_int] at cast
  have dvInt : (q:ℤ)∣(cyclotomic (2*m) ℤ).eval (z:ℤ) := Int.natCast_dvd.mpr qd
  simpa using cast.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvInt)

private theorem ordinary_seed_squarefree {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
    ∀ q, q.Prime → q≠2 → ¬q^2∣z^(n.factorization z)+1 := by
  have zz := ((rep z).mpr rfl).2.2
  have zn : z∣n := (dvd_pow_self z (by decide : 2≠0)).trans zz
  have ep := hz.factorization_pos_of_dvd hn.2.ne' zn
  have zm := Nat.mem_primeFactors.mpr ⟨hz,zn,hn.2.ne'⟩
  intro q qp q2 sq
  have full : q^2∣2*n := by
    rw [←prod_eq_two_mul hn]
    apply dvd_trans _ (dvd_prod_of_mem _ zm)
    simpa [Nat.add_comm] using sq
  have cop : q.Coprime 2 := qp.coprime_iff_not_dvd.mpr (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have eq := (rep q).mp ⟨qp,q2,(cop.pow_left 2).dvd_of_dvd_mul_left full⟩
  subst q
  have small := (dvd_pow_self z (by decide : 2≠0)).trans sq
  exact hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z ep.ne')).mp small)

/-- The repeated component plus one is twice the product of its distinct odd primes. -/
theorem repeated_seed_product {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (zbig : 3 ≤ z) (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ee : Even (n.factorization z)) :
    z^(n.factorization z)+1 = 2 * ∏ q∈(z^(n.factorization z)+1).primeFactors.erase 2, q := by
  let N := z^(n.factorization z)+1
  have zo := hz.odd_of_ne_two (by omega : z≠2)
  have z2 : z^2 ≡ 1 [MOD 4] := by
    change z^2%4=1
    rcases (show z%4=1 ∨ z%4=3 by have h := Nat.odd_iff.mp zo; omega) with h | h <;>
      rw [Nat.pow_mod,h]
  obtain ⟨l,hl⟩ := ee
  have eq : z^(n.factorization z)%4=1 := by
    change z^(n.factorization z) ≡ 1 [MOD 4]
    rw [hl,←two_mul,pow_mul]
    simpa using z2.pow l
  have square : Squarefree N := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp hsq
    by_cases q2 : q=2
    · subst q
      change 2*2 ∣ z^(n.factorization z)+1 at hsq
      omega
    · exact ordinary_seed_squarefree hn hz rep q qp q2 (by simpa [N,pow_two] using hsq)
  have two : 2∈N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by dsimp [N]; omega,by dsimp [N]; positivity⟩
  change N = 2 * ∏ q∈N.primeFactors.erase 2, q
  exact (Nat.prod_primeFactors_of_squarefree square).symm.trans
    (Finset.mul_prod_erase N.primeFactors (fun q => q) two).symm

/-- The whole odd divisor lattice of the repeated exponent injects into its seed roots,
with distinct orders 2^(k+1)*d. -/
theorem unitary_all_layers {n z k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (zbig : 3≤z) (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (hk : 0<k) (hu : Odd u) (he : n.factorization z=2^k*u) :
    ∀ d∈u.divisors, ∃ q : ℕ, q.Prime ∧ q≠2 ∧
      q∣z^(2^k*d)+1 ∧ q∣z^(n.factorization z)+1 ∧
      orderOf (z : ZMod q)=2^(k+1)*d := by
  have o := hz.odd_of_ne_two (by omega : z≠2)
  have ee : Even (n.factorization z) := Nat.even_iff.mpr (by
    have hh : 2∣2^k := dvd_pow_self _ hk.ne'
    exact Nat.mod_eq_zero_of_dvd (he ▸ hh.trans (dvd_mul_right _ u)))
  obtain ⟨l,hl⟩ := ee
  have z2 : z^2 ≡ 1 [MOD 4] := by
    change z^2%4=1
    rcases (show z%4=1 ∨ z%4=3 by have h := Nat.odd_iff.mp o; omega) with h | h <;>
      rw [Nat.pow_mod, h]
  have zz : z^(n.factorization z) ≡ 1 [MOD 4] := by
    rw [hl,←two_mul,pow_mul]
    simpa using z2.pow l
  have h4 : ¬4∣z^(n.factorization z)+1 := by
    change z^(n.factorization z)%4=1 at zz
    omega
  intro d hd
  obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hd
  obtain ⟨v,hv⟩ := dv
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have ed : n.factorization z=(2^k*d)*v := by rw [he,hv,Nat.mul_assoc]
  have dm : 0<d := Nat.pos_of_dvd_of_pos (hv ▸ dvd_mul_right d v) hu.pos
  obtain ⟨q,qp,q2,small,full,qo⟩ := exact_layer zbig (show 0<2^k*d by positivity) ov ed h4
    (ordinary_seed_squarefree hn hz rep)
  exact ⟨q,qp,q2,small,full,by simpa [pow_succ',Nat.mul_assoc] using qo⟩

end MixedDivisorRoots

/- Disjoint prime divisors supplied by the two exceptional components. -/

namespace MixedSourceCount
open Finset OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Three contributes four to the dyadic product. Every other odd component contributes at least two. -/
theorem odd_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (e3 : n.factorization 3=1) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n := by
  classical
  let T := n.primeFactors.erase 2
  have three : 3∈T := mem_erase.mpr ⟨by decide,h3⟩
  have even (r : ℕ) (hr : r∈T.erase 3) : 2 ∣ 1+r^n.factorization r := by
    have hr' : r∈T := mem_of_mem_erase hr
    have hp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr')
    have odd : Odd (r^n.factorization r) := (hp.odd_of_ne_two (ne_of_mem_erase hr')).pow
    exact even_iff_two_dvd.mp (by simpa only [Nat.add_comm] using odd.add_one)
  have hd : 2^(T.erase 3).card ∣ ∏ r∈T.erase 3, (1+r^n.factorization r) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun r : ℕ => 1+r^n.factorization r) even
  have four : 2^((T.erase 3).card+2) ∣ ∏ r∈T, (1+r^n.factorization r) := by
    rw [←mul_prod_erase T (fun r => 1+r^n.factorization r) three,e3,pow_one,pow_add,mul_comm (2^_)]
    exact mul_dvd_mul (by decide : 2^2∣1+3) hd
  have all : 2^((T.erase 3).card+2) ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    exact four.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide) hn.2.ne')).mp all
  rw [padicValNat.mul (by decide) hn.2.ne',padicValNat_self] at v
  have card := card_erase_add_one three
  change T.card ≤ _
  omega

/-- The binary seed (except z), repeated seed, and one ordinary child per repeated
root all occupy disjoint places in the odd support. Three and z are additional places. -/
theorem seed_budget {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (z7 : 7≤z)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : padicValNat 2 n %4=2)
    (mixed : ∀ q : ℕ, q.Prime → q≠2 → q∣z^(n.factorization z)+1 →
      ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) :
    2*((z^n.factorization z+1).primeFactors.erase 2).card
        + ((2^(padicValNat 2 n)+1).primeFactors.erase z).card+2 ≤ padicValNat 2 n := by
  classical
  let a := padicValNat 2 n
  let R := z^n.factorization z+1
  let Q := R.primeFactors.erase 2
  let B := (2^a+1).primeFactors.erase z
  let T := n.primeFactors.erase 2
  let P := T.filter (fun r => r∉({z}:Finset ℕ))
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  have zm := Nat.mem_primeFactors.mpr ⟨hz,zn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn zm (by omega) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,sB,sUnique,spentB,_,_,sQ,spentQ⟩ := facts hP (prime_dvd_prime_pow hz) E
  obtain ⟨three,five,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.setup5 hP hz z7 E ha
  have off {x : ℕ} (h : x≠z) : x∉({z}:Finset ℕ) := by simpa using h
  have qb (q : ℕ) (h : q∈Q) : q.Prime ∧ q≠2 ∧ q≠z ∧ q∣R ∧ q∈P := by
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
    have qz : q≠z := by
      intro eq
      subst q
      have ep := hz.factorization_pos_of_dvd hn.2.ne' zn
      exact hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z ep.ne')).mp qd)
    exact ⟨qp,ne,qz,qd,sQ q qp ne (off qz) (by simpa [R,add_comm] using qd)⟩
  have bb (q : ℕ) (h : q∈B) : q.Prime ∧ q≠2 ∧ q≠z ∧ q∣2^a+1 ∧ q∈P := by
    obtain ⟨qz,mem⟩ := mem_erase.mp h
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
    have ne : q≠2 := by
      rintro rfl
      have pos : 0<a := by dsimp [a]; omega
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 pos.ne')).mp qd)
    exact ⟨qp,ne,qz,qd,sB q qp ne (off qz) qd⟩
  have separate : Disjoint Q B := by
    apply disjoint_left.mpr
    intro q hQ hB
    obtain ⟨qp,q2,qz,qd,_⟩ := qb q hQ
    have both := mul_dvd_mul (bb q hB).2.2.2.1 (show q∣1+z^n.factorization z by simpa [R,add_comm] using qd)
    exact S_sq hP (prime_dvd_prime_pow hz) E qp q2 (off qz) (both.mul_right _)
  have chooseChild (q : ℕ) (hq : q∈Q) :
      ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r∈P := by
    obtain ⟨qp,q2,_,qd,_⟩ := qb q hq
    obtain ⟨r,rp,r7,rz,rd,_,rn,_⟩ := mixed q qp q2 qd
    exact ⟨r,rp,r7,rz,rd,mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩⟩,off rz⟩⟩
  choose f hf using chooseChild
  let F (q : ℕ) := if h : q∈Q then f q h else 0
  have spec (q : ℕ) (h : q∈Q) : (F q).Prime ∧ 7≤F q ∧ F q≠z ∧ F q∣q+1 ∧ F q∈P := by
    simpa [F,h] using hf q h
  have inj : Set.InjOn F (Q:Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨pr,ge,ne,xd,_⟩ := spec x hx
    have yd := (spec y hy).2.2.2.1
    rw [←eq] at yd
    exact sUnique (F x) pr (by omega) (off ne) x (qb x hx).2.2.2.2 y (qb y hy).2.2.2.2 xd yd
  let C := Q.image F
  have disC : Disjoint (Q∪B) C := by
    apply disjoint_left.mpr
    intro r hr hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
    obtain ⟨pr,ge,rz,rd,_⟩ := spec q hq
    rcases mem_union.mp hr with qr | br
    · exact spentQ (F q) pr (by omega) (off rz)
        (by simpa [R,add_comm] using (qb _ qr).2.2.2.1) q (qb q hq).2.2.2.2 rd
    · exact spentB (F q) pr (by omega) (off rz) (bb _ br).2.2.2.1 q (qb q hq).2.2.2.2 rd
  have threeOut : 3∉(Q∪B)∪C := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact spentQ 3 (by decide) (by decide) (off (by omega))
          (by simpa [R,add_comm] using (qb 3 h).2.2.2.1) 5 five (by decide)
      · exact spentB 3 (by decide) (by decide) (off (by omega)) (bb 3 h).2.2.2.1 5 five (by decide)
    · obtain ⟨q,hq,eq⟩ := mem_image.mp h
      have := (spec q hq).2.1
      omega
  have sub : insert 3 ((Q∪B)∪C) ⊆ P := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact three
    rcases mem_union.mp hr with hr | hr
    · rcases mem_union.mp hr with hr | hr
      · exact (qb r hr).2.2.2.2
      · exact (bb r hr).2.2.2.2
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      exact (spec q hq).2.2.2.2
  have count := card_le_card sub
  rw [card_insert_of_notMem threeOut, card_union_of_disjoint disC, card_union_of_disjoint separate] at count
  have ccard : C.card=Q.card := card_image_of_injOn inj
  have zT : z∈T := mem_erase.mpr ⟨by omega,zm⟩
  have pp : P=T.erase z := by ext r; simp [P,T,and_comm]
  have pcount : P.card+1=T.card := pp ▸ card_erase_add_one zT
  have t3 : 3∈n.primeFactors := mem_of_mem_erase (mem_filter.mp three).1
  have top := odd_count hn t3 (simple 3 t3 (by decide) (by omega))
  change 2*Q.card+B.card+2 ≤ a
  change T.card≤a at top
  omega

theorem mixed_divisor_bound {n z k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (z7 : 7≤z) (uniq : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : padicValNat 2 n %4=2) (hk : 0<k) (hu : Odd u) (he : n.factorization z=2^k*u)
    (mixed : ∀ q : ℕ, q.Prime → q≠2 → q∣z^(n.factorization z)+1 →
      ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) :
    2*u.divisors.card + ((2^(padicValNat 2 n)+1).primeFactors.erase z).card + 2 ≤ padicValNat 2 n := by
  classical
  let Q := (z^n.factorization z+1).primeFactors.erase 2
  choose q hq using MixedDivisorRoots.unitary_all_layers hn hz (by omega) uniq hk hu he
  let f (d : ℕ) := if h : d∈u.divisors then q d h else 0
  have key (d : ℕ) (hd : d∈u.divisors) :
      f d∈Q ∧ orderOf (z : ZMod (f d))=2^(k+1)*d := by
    obtain ⟨hp,h2,_,hv,ho⟩ := hq d hd
    have eq : f d=q d hd := dif_pos hd
    rw [eq]
    exact ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hv,by positivity⟩⟩,ho⟩
  have card : u.divisors.card≤Q.card := card_le_card_of_injOn f (fun d hd => (key d hd).1) (by
    intro d hd e hE eq
    have lhs := (key d hd).2
    have rhs := (key e hE).2
    rw [eq] at lhs
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (lhs.symm.trans rhs))
  have bound := seed_budget hn hz z7 uniq ha mixed
  change 2*Q.card+_+2≤_ at bound
  omega
end MixedSourceCount

/- Count roots of the repeated component by their residues when every ordinary
child of a root whose shift is prime to z returns to z at its next shift. -/

namespace MixedReturns

open Finset

private theorem classes {z e : ℕ} (zp : z.Prime)
    (modulus : ∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4∣q-1)
    (closed : ¬(∃ q r : ℕ, q∈((z^e+1).primeFactors.erase 2) ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1)) (q : ℕ) (hq : q∈(z^e+1).primeFactors.erase 2) :
    (q:ZMod z) = -1 ∨ (q:ZMod z) = 1 ∨ (q:ZMod z) = -3 := by
  let : Fact z.Prime := ⟨zp⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
  by_cases pay : z∣q+1
  · left
    have eq := (ZMod.natCast_eq_zero_iff (q+1) z).mpr pay
    push_cast at eq
    linear_combination eq
  right
  let M := (q+1)/2
  have ge := qp.two_le
  have c := modulus q qp ne qd
  have tw : 2*M=q+1 := by dsimp [M]; omega
  have odd : ¬2∣M := by dsimp [M]; omega
  have pos : M≠0 := by dsimp [M]; omega
  have sq : (M:ZMod z)^2=1 := by
    have prod := congrArg (fun n : ℕ => (n:ZMod z)^2) (Nat.prod_primeFactors_pow_factorization pos)
    simp only [Nat.cast_prod,Nat.cast_pow,←Finset.prod_pow] at prod
    rw [prod]
    apply prod_eq_one
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := fun eq => odd (eq ▸ rd)
    have dr : r∣q+1 := tw ▸ rd.trans (dvd_mul_left M 2)
    have ret : z∣r+1 := by
      by_contra nr
      exact closed ⟨q,r,hq,pay,rp,r2,dr,nr⟩
    have h := (ZMod.natCast_eq_zero_iff (r+1) z).mpr ret
    push_cast at h
    have neg : (r:ZMod z) = -1 := by linear_combination h
    rw [pow_right_comm,neg]
    norm_num
  have eq := congrArg (fun n : ℕ => (n:ZMod z)) tw
  push_cast at eq
  rcases sq_eq_one_iff.mp sq with hp | hn
  · left; rw [hp] at eq; linear_combination -eq
  · right; rw [hn] at eq; linear_combination -eq

private theorem residue_product {z e h : ℕ} (pos : 0<e)
    (prod : z^e+1=2*∏q∈(z^e+1).primeFactors.erase 2,q)
    (classify : ∀ q∈(z^e+1).primeFactors.erase 2,
      (q:ZMod z) = -1 ∨ (q:ZMod z) = 1 ∨ (q:ZMod z) = -3)
    (sep : (-1:ZMod z)≠1 ∧ (-3:ZMod z)≠1 ∧ (-3:ZMod z)≠-1)
    (logNeg : (-3:ZMod z)^h=-1) :
    (2:ZMod z)*(-3:ZMod z)^((((z^e+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-3).card+h*(((z^e+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-1).card)=1 := by
  classical
  let Q := (z^e+1).primeFactors.erase 2
  let g : ZMod z := -3
  have form (q : ℕ) (hq : q∈Q) : (q:ZMod z)=
      (if (q:ZMod z)=(-3:ZMod z) then g else 1) *
      (if (q:ZMod z)=(-1:ZMod z) then g^h else 1) := by
    rcases classify q hq with hn | h1 | h3
    · simp [g,hn,sep.2.2.symm,logNeg]
    · simp [g,h1,sep.2.1.symm,sep.1.symm]
    · simp [g,h3,sep.2.2]
  have cast := congrArg (fun n : ℕ => (n:ZMod z)) prod
  push_cast at cast
  have zz : (z:ZMod z)^e=0 := by simp [pos.ne']
  rw [zz,zero_add] at cast
  calc
    (2:ZMod z)*(-3:ZMod z)^((((z^e+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-3).card+h*(((z^e+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-1).card)
      = 2 * ((∏ q∈Q, (if (q:ZMod z)=(-3:ZMod z) then g else 1)) *
          (∏ q∈Q, (if (q:ZMod z)=(-1:ZMod z) then g^h else 1))) := by
        simp [Finset.prod_ite, Q, g, pow_add, pow_mul]
    _ = 2 * ∏ q∈Q, (q:ZMod z) := by
        rw [←prod_mul_distrib]
        exact congrArg ((2:ZMod z)*·) (prod_congr rfl fun q hq => (form q hq).symm)
    _ = 1 := cast.symm

private theorem reduce_power {M : Type*} [Monoid M] {g : M} {m t : ℕ}
    (h : g^m=1) : g^t = g^(t%m) := by
  calc g^t = g^(t%m+m*(t/m)) := congrArg (g^·) (Nat.mod_add_div t m).symm
       _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

/-- If every child of a nonpaying root returns to the repeated prime, the
numbers C and D of roots with residues -3 and -1 satisfy exact congruences. -/
theorem returning_log {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zs : z=23 ∨ z=53) (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ee : Even (n.factorization z))
    (modulus : ∀ q : ℕ, q.Prime → q≠2 → q∣z^(n.factorization z)+1 → 4∣q-1)
    (closed : ¬(∃ q r : ℕ, q∈((z^(n.factorization z)+1).primeFactors.erase 2) ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1)) :
    let C := (((z^(n.factorization z)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-3).card
    let D := (((z^(n.factorization z)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod z)=-1).card
    if z=23 then (C+11*D)%22=4 else (C+26*D)%52=29 := by
  have zp : z.Prime := by rcases zs with rfl|rfl <;> decide
  have z3 : 3≤z := by omega
  have zn := ((rep z).mpr rfl).2.2
  have pos := zp.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self z (by decide : 2≠0)).trans zn)
  have prod := MixedDivisorRoots.repeated_seed_product hn zp z3 rep ee
  have cl := classes zp modulus closed
  dsimp only
  rcases zs with rfl | rfl
  · simp only [if_true]
    let j := (((23^(n.factorization 23)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod 23)=-3).card+11*(((23^(n.factorization 23)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod 23)=-1).card
    have eq : (2:ZMod 23)*(-3)^j=1 := residue_product pos prod cl (by decide) (by decide)
    rw [reduce_power (m:=22) (by decide)] at eq
    exact (by decide +kernel : ∀ b : Fin 22, (2:ZMod 23)*(-3)^b.val=1 → b.val=4)
      ⟨j%22,Nat.mod_lt _ (by decide)⟩ eq
  · simp only [show ¬(53:ℕ)=23 by decide,if_false]
    let j := (((53^(n.factorization 53)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod 53)=-3).card+26*(((53^(n.factorization 53)+1).primeFactors.erase 2).filter fun q : ℕ => (q:ZMod 53)=-1).card
    have eq : (2:ZMod 53)*(-3)^j=1 := residue_product pos prod cl (by decide) (by decide)
    rw [reduce_power (m:=52) (by decide)] at eq
    exact (by decide +kernel : ∀ b : Fin 52, (2:ZMod 53)*(-3)^b.val=1 → b.val=29)
      ⟨j%52,Nat.mod_lt _ (by decide)⟩ eq

end MixedReturns

/- General one-53 exclusions. The k=12 witness appears in #65974 and
#74945. The k=13…17 witnesses come from #65040, also used in #77652. Levels 11 and 14 use witnesses
from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.
At k=13 the component itself supplies 13, and at k=15 the chain reaches 11,
so no extra named prime is required. The k=19 and 20 witnesses were drawn
from FactorDB and checked by modular exponentiation and Lucas certificates. -/

namespace Mixed53Levels
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts five_dvd_two_pow_add_one kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Binary Lucas check following #74945 and #59041.
private theorem bin_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem prime_cert (p a : ℕ) (F : List (ℕ × ℕ))
    (prod : p-1=(F.map (fun f => f.1^f.2)).prod)
    (pr : ∀ f∈F, f.1.Prime) (base : npowBinRec (p-1) (a : ZMod p)=1)
    (proper : ∀ f∈F, npowBinRec ((p-1)/f.1) (a : ZMod p) ≠ 1) : p.Prime := by
  refine lucas_primality p (a:ZMod p) (by simpa only [bin_eq] using base) ?_
  intro q qp qd
  rw [prod] at qd
  obtain ⟨x,hx,qd⟩ := (Prime.dvd_prod_iff qp.prime).mp qd
  obtain ⟨⟨r,e⟩,hr,rfl⟩ := List.mem_map.mp hx
  have eq := (Nat.prime_dvd_prime_iff_eq qp (pr (r,e) hr)).mp (qp.dvd_of_dvd_pow qd)
  subst q
  simpa only [bin_eq] using proper (r,e) hr

private theorem prime25995071489 : Nat.Prime 25995071489 := by
  apply prime_cert 25995071489 3 [(2,12),(59,1),(263,1),(409,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> norm_num

private theorem prime6279254532097 : Nat.Prime 6279254532097 := by
  apply prime_cert 6279254532097 5 [(2,13),(3,1),(7,1),(13,1),(109,1),(25759,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem prime497221633 : Nat.Prime 497221633 := by
  apply prime_cert 497221633 5 [(2,16),(3,3),(281,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> norm_num

private theorem prime2752513 : Nat.Prime 2752513 := by
  apply prime_cert 2752513 20 [(2,17),(3,1),(7,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> norm_num

private theorem prime1376257 : Nat.Prime 1376257 := by
  apply prime_cert 1376257 5 [(2,16),(3,1),(7,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> norm_num

private theorem prime983826433 : Nat.Prime 983826433 := by
  apply prime_cert 983826433 11 [(2,18),(3,3),(139,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> norm_num

private theorem prime786433 : Nat.Prime 786433 := by
  apply prime_cert 786433 10 [(2,18),(3,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> norm_num

private theorem prime78137786369 : Nat.Prime 78137786369 := by
  apply prime_cert 78137786369 3 [(2,21),(19,1),(37,1),(53,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> norm_num

private theorem prime815611772929 : Nat.Prime 815611772929 := by
  apply prime_cert 815611772929 13 [(2,22),(3,1),(53,1),(1223,1)] (by decide) _ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> norm_num

private theorem root_dvd {n k q : ℕ} (eq : n % (2*2^k)=2^k)
    (modular : 1+npowBinRec (2^k) (53:ZMod q)=0) : q ∣ 1+53^n := by
  apply dvd_trans _ (one_add_pow_dvd_of_odd_mul eq)
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,bin_eq] using modular

set_option maxRecDepth 10000 in
/-- Exponents through level 17 are excluded without any named simple prime.
Levels 19 and 20 are also excluded, leaving level 18 or a multiple of 2^21. -/
theorem levels {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) (am : padicValNat 2 n %4=2)
    (div : 2048 ∣ n.factorization 53) :
    262144 ∣ n.factorization 53 ∧
    (n.factorization 53 % 524288=262144 ∨ 2097152 ∣ n.factorization 53) := by
  have zp : Nat.Prime 53 := by decide
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({53}:Finset ℕ))
  let e := n.factorization 53
  change (2^n.factorization 2+1)*(1+53^e)*(∏r∈P,(r+1)) = 2^(n.factorization 2+1)*53^e*∏r∈P,r at E
  have ha : n.factorization 2 %4=2 := by rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨child,bin,unique,locked,_,_,seed,_⟩ := facts pr (prime_dvd_prime_pow zp) E
  have fived := five_dvd_two_pow_add_one ha
  have m5 := bin 5 (by decide) (by decide) (by decide) fived
  have memRoot (k q : ℕ) (prime : q.Prime) (q2 : q≠2) (q53 : q≠53)
      (modular : 1+npowBinRec (2^k) (53:ZMod q)=0) (eq : e%(2*2^k)=2^k) : q∈P :=
    seed q prime q2 (fun h => q53 (mem_singleton.mp h)) (root_dvd eq modular)
  have c {r q : ℕ} (mq : q∈P) (prime : r.Prime) (r2 : r≠2) (r53 : r≠53)
      (dv : r∣q+1) : r∈P := child r prime r2 (fun h => r53 (mem_singleton.mp h)) q mq dv
  have bad3 {q : ℕ} (mq : q∈P) (q5 : q≠5) (dv : 3∣q+1) : False :=
    q5 (unique 3 (by decide) (by decide) (by decide) q mq 5 m5 dv (by decide))
  have bad5 {q : ℕ} (mq : q∈P) (dv : 5∣q+1) : False :=
    locked 5 (by decide) (by decide) (by decide) fived q mq dv
  have h11 : e%4096≠2048 := by
    intro eq
    exact bad3 (memRoot 11 25995071489 prime25995071489 (by decide) (by decide) (by decide) eq)
      (by decide) (by decide)
  have h14 : e%32768≠16384 := by
    intro eq
    exact bad3 (memRoot 14 65537 (by norm_num) (by decide) (by decide) (by decide) eq)
      (by decide) (by decide)
  have h12 : e%8192≠4096 := by
    intro eq
    have mq := memRoot 12 6279254532097 prime6279254532097 (by decide) (by decide) (by decide) eq
    exact bad3 (c mq (by norm_num : Nat.Prime 6761) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have h13 : e%16384≠8192 := by
    intro eq
    have mq := memRoot 13 497221633 prime497221633 (by decide) (by decide) (by decide) eq
    have m13 := c mq (r:=13) (by decide) (by decide) (by decide) (by decide)
    exact (by decide : 497221633 ≠ 13) (unique 7 (by decide) (by decide) (by decide)
      497221633 mq 13 m13 (by decide) (by decide))
  have h15 : e%65536≠32768 := by
    intro eq
    have mq := memRoot 15 2752513 prime2752513 (by decide) (by decide) (by decide) eq
    have mid := c mq prime1376257 (by decide) (by decide) (by decide)
    have low := c mid (by norm_num : Nat.Prime 1231) (by decide) (by decide) (by decide)
    exact bad3 (c low (r:=11) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have h16 : e%131072≠65536 := by
    intro eq
    have mq := memRoot 16 983826433 prime983826433 (by decide) (by decide) (by decide) eq
    exact bad3 (c mq (r:=173) (by norm_num) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have h17 : e%262144≠131072 := by
    intro eq
    have mq := memRoot 17 786433 prime786433 (by decide) (by decide) (by decide) eq
    exact bad3 (c mq (r:=11) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have h19 : e%1048576≠524288 := by
    intro eq
    exact bad3 (memRoot 19 78137786369 prime78137786369 (by decide) (by decide) (by decide) eq)
      (by decide) (by decide)
  have h20 : e%2097152≠1048576 := by
    intro eq
    exact bad5 (memRoot 20 815611772929 prime815611772929 (by decide) (by decide) (by decide) eq)
      (by decide)
  change 2048∣e at div
  have h4096 : 4096∣e := by clear * - div h11; omega
  have d13 : 8192∣e := by clear * - h4096 h12; omega
  have d14 : 16384∣e := by clear * - d13 h13; omega
  have d15 : 32768∣e := by clear * - d14 h14; omega
  have d16 : 65536∣e := by clear * - d15 h15; omega
  have d17 : 131072∣e := by clear * - d16 h16; omega
  have d18 : 262144∣e := by clear * - d17 h17; omega
  refine ⟨d18,?_⟩
  by_cases h18 : e%524288=262144
  · exact Or.inl h18
  · have d19 : 524288∣e := by clear * - d18 h18; omega
    have d20 : 1048576∣e := by clear * - d19 h19; omega
    right
    change 2097152∣e
    clear * - d20 h20
    omega

end Mixed53Levels


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1

/-- The five archived cores and the returning configurations below the residue threshold satisfy the explicit bound 63. -/
def H1 : Prop := ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
    z∈({23,37,41,53,61,71,79,83}:Finset ℕ) → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let Q := (z^e+1).primeFactors.erase 2
    let X := (∃ q r : ℕ, q∈Q ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1)
    let C := (Q.filter fun q : ℕ => (q:ZMod z)= -3).card
    a%4=2 → 2^(if z=23 ∨ z=41 ∨ z=53 then 11 else 5)∣e →
    ((z≠23 ∧ z≠41 ∧ z≠53) ∨ (¬X ∧ (z=41 ∨ C < (if z=23 then 4 else 3)))) → a≤63

/-- At 23 and 53 every child of a root with z∤q+1 returns to z. The two root counts satisfy an exact congruence. -/
def H2 : Prop := ∃ A : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (z=23 ∨ z=53) →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let Q := (z^e+1).primeFactors.erase 2
    let B := (2^a+1).primeFactors.erase z
    let F := (if z=41 then {7,13,127,163,1303} else {7,13,127,211,421} : Finset ℕ)
    a%20≠10 → a%28≠14 → a%4=2 → 2048∣e →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4096∣q-1) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) →
    (z=53 → e%524288=262144 ∨ 2097152∣e) → 2*Q.card+B.card+2≤a → (∀ k u : ℕ, 0<k → Odd u → e=2^k*u → 2*u.divisors.card+B.card+2≤a) →
    ((z=41 ∨ z=53) → (∀ p∈F,p∣n) → (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉F)) →
    ¬(∃ q r : ℕ, q∈Q ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1) →
    let C := (Q.filter fun q : ℕ => (q:ZMod z)= -3).card
    let D := (Q.filter fun q : ℕ => (q:ZMod z)= -1).card
    (if z=23 then (C+11*D)%22=4 ∧ 4≤C else (C+26*D)%52=29 ∧ 3≤C) → a≤A

/-- A repeated-component root and a smaller simple child both have shifts prime to z. -/
def H3 : Prop := ∃ A : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (z=23 ∨ z=41 ∨ z=53) →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let Q := (z^e+1).primeFactors.erase 2
    let B := (2^a+1).primeFactors.erase z
    let F := (if z=41 then {7,13,127,163,1303} else {7,13,127,211,421} : Finset ℕ)
    a%20≠10 → a%28≠14 → a%4=2 → 2048∣e →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4096∣q-1) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) →
    (z=53 → e%524288=262144 ∨ 2097152∣e) → 2*Q.card+B.card+2≤a → (∀ k u : ℕ, 0<k → Odd u → e=2^k*u → 2*u.divisors.card+B.card+2≤a) →
    ((z=41 ∨ z=53) → (∀ p∈F,p∣n) → (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉F)) →
    (∃ q∈Q, ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r<q ∧ r∣q+1 ∧ r∣n ∧ n.factorization r=1 ∧ ¬z∣q+1 ∧ ¬z∣r+1) → a≤A

/-- For cores 41 and 53, every root can send a simple child outside the mandatory five-prime support. -/
def H4 : Prop := ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (z=41 ∨ z=53) → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    32∣n.factorization z → padicValNat 2 n%4=2 →
    let C : Finset ℕ := if z=41 then {7,13,127,163,1303} else {7,13,127,211,421}
    (∀ p∈C,p∣n) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^n.factorization z+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^n.factorization z+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉C)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2.H2 := by
  rintro small ⟨A,fullyReturning⟩ ⟨D,escaping⟩ external
  refine ⟨max 63 (max A D), ?_⟩
  intro n hn z hz allz uniq h20 h28 h4
  dsimp only
  intro height cong mixed
  let e := n.factorization z
  let a := padicValNat 2 n
  let Q := (z^e+1).primeFactors.erase 2
  let B := (2^a+1).primeFactors.erase z
  let F := (if z=41 then {7,13,127,163,1303} else {7,13,127,211,421} : Finset ℕ)
  let X := (∃ q r : ℕ, q∈Q ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1)
  let C := (Q.filter fun q : ℕ => (q:ZMod z)= -3).card
  let J := (Q.filter fun q : ℕ => (q:ZMod z)= -1).card
  by_cases rare : (z≠23 ∧ z≠41 ∧ z≠53) ∨ (¬X ∧ (z=41 ∨ C < (if z=23 then 4 else 3)))
  · exact (small n z hn allz uniq h4 height rare).trans (le_max_left _ _)
  have residual : z=23 ∨ z=41 ∨ z=53 := by
    by_contra! miss
    exact rare (Or.inl miss)
  have z7 : 7≤z := by omega
  have he : 2048∣e := by simpa only [if_pos residual, show (2:ℕ)^11=2048 by decide, e] using height
  have modulus : ∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4096∣q-1 := by
    simpa only [if_pos residual, show (2:ℕ)^(11+1)=4096 by decide, e] using cong
  have cost : 2*Q.card+B.card+2≤a := MixedSourceCount.seed_budget hn hz z7 uniq h4 mixed
  have divcost : ∀ k u : ℕ, 0<k → Odd u → e=2^k*u → 2*u.divisors.card+B.card+2≤a :=
    fun _ _ hk hu eq => MixedSourceCount.mixed_divisor_bound hn hz z7 uniq h4 hk hu eq mixed
  have deeper : z=53 → e%524288=262144 ∨ 2097152∣e := by
    intro eq; subst z
    exact (Mixed53Levels.levels hn uniq h4 he).2
  have exchild : (z=41 ∨ z=53) → (∀ p∈F,p∣n) → (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉F) := by
    intro zcase supports
    exact external n z hn zcase uniq ((by decide : 32∣2048).trans he) h4 supports mixed
  by_cases path : X
  · obtain ⟨q,r,qm,qfree,rp,r2,rd,rfree⟩ := path
    obtain ⟨q2,qm'⟩ := Finset.mem_erase.mp qm
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm'
    have qpos := qp.two_le
    have congq := modulus q qp q2 qd
    have big := Nat.le_of_dvd (by omega : 0<q-1) congq
    have rz : r≠z := fun eq => qfree (eq ▸ rd)
    obtain ⟨r7,rn,re⟩ := SuccessorSieve.reaches_simple hn hz z7 uniq h4 qp (by omega) qd rp r2 rz rd
    have lt : r<q := by
      have vo := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
      have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have le := Nat.le_of_dvd (by omega : 0<q+1) rd
      have ne : r≠q := by
        rintro rfl
        exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp rd)
      omega
    exact (escaping n z hn residual uniq h20 h28 h4 he modulus mixed deeper cost divcost exchild
      ⟨q,qm,r,rp,r7,lt,rd,rn,re,qfree,rfree⟩).trans ((le_max_right A D).trans (le_max_right 63 _))
  · have pair : z=23 ∨ z=53 := by
      rcases residual with p | p | p
      · exact Or.inl p
      · exact False.elim (rare (Or.inr ⟨path,Or.inl p⟩))
      · exact Or.inr p
    have even : Even e := even_iff_two_dvd.mpr ((by decide : 2∣2048).trans he)
    have log := MixedReturns.returning_log hn pair uniq even
      (fun q qp q2 qd => (by decide : 4∣4096).trans (modulus q qp q2 qd)) path
    change (if z=23 then (C+11*J)%22=4 else (C+26*J)%52=29) at log
    have few : ¬C < (if z=23 then 4 else 3) := fun h => rare (Or.inr ⟨path,Or.inr h⟩)
    have both : (if z=23 then (C+11*J)%22=4 ∧ 4≤C else (C+26*J)%52=29 ∧ 3≤C) := by
      split_ifs at log few ⊢ <;> exact ⟨log,Nat.le_of_not_gt few⟩
    exact (fullyReturning n z hn pair uniq h20 h28 h4 he modulus mixed deeper cost divcost exchild path both).trans
      ((le_max_left A D).trans (le_max_right 63 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1
