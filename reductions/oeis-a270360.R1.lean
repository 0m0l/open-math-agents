import OMAStatements.S_oeis_a270360

-- Credit: @i-qedaudit
/-!
# OEIS A270360 and the common divisors of powers of 2 and 5

For every positive n and every common prime power q^e dividing 2^n-1 and
5^n-1 we prove q^e ≤ 10^floor(sqrt(n)). Below q^e all the distinct integers
2^i 5^j are distinct n-th roots in its cyclic unit group. The more precise
packing theorem bounds their number by gcd(n, phi(q^e)). At an odd prime
index a common prime is 1 modulo 2n and belongs to four classes modulo 40.

This gives a sufficient condition involving only small prime factors of
Mersenne numbers. Infinitely many Mersenne primes would suffice, and every
individual Mersenne prime of exponent at least 3 gives a term equal to 2.
The unrestricted infinitude remains open. We also characterize the primes
which divide every eligible base; in particular, every sequence term is even.

Sources: https://oeis.org/A270360 and https://oeis.org/A270390.
The integer conjecture is due to Ailon and Rudnick, Acta Arith. 113 (2004).
For finite certificates at prime indices see K.-H. Nguyen-Dang, Theorem 6.4,
https://arxiv.org/abs/2606.07959. The counting proof below applies to
arbitrary positive indices and to entire common prime powers.
-/

namespace CoprimePowers

theorem powPred (x n m : ℕ) (hx : 0 < x) :
    m ∣ x^n-1 ↔ (x : ZMod m)^n = 1 := by
  have pos : 1 ≤ x^n := pow_pos hx _
  rw [← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

theorem seq_spec (n : ℕ) (hn : 0 < n) :
    0 < OMA.S_oeis_a270360.a n ∧
      (5^n-1).Coprime ((OMA.S_oeis_a270360.a n)^n-1) := by
  let D := 5^n-1
  have large : 5 ≤ 5^n := by simpa using Nat.pow_le_pow_right (by decide : 0<5) (show 1≤n by omega)
  have pos : 0 < D := by dsimp [D]; omega
  have hpow : D ∣ D^n := dvd_pow_self D (by omega)
  have hcop : (D^n).Coprime (D^n-1) :=
    (Nat.coprime_self_sub_right (pow_pos pos n)).mpr (Nat.coprime_one_right _)
  exact Nat.sInf_mem (s := {k : ℕ | 0<k ∧ (5^n-1).gcd (k^n-1)=1})
    ⟨D,pos,hcop.coprime_dvd_left hpow⟩

theorem two_iff {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a270360.a n = 2 ↔ (2^n-1).Coprime (5^n-1) := by
  obtain ⟨pos,hcop⟩ := seq_spec n hn
  constructor
  · intro e
    rw [e] at hcop
    exact hcop.symm
  · intro good
    have le : OMA.S_oeis_a270360.a n ≤ 2 :=
      Nat.sInf_le (s := {k : ℕ | 0<k ∧ (5^n-1).gcd (k^n-1)=1})
        (show 0 < 2 ∧ (5^n-1).gcd (2^n-1)=1 from ⟨by decide,good.symm⟩)
    have ne : OMA.S_oeis_a270360.a n ≠ 1 := by
      intro e
      rw [e] at hcop
      have h := hcop.gcd_eq_one
      simp at h
      have big : 5 ≤ 5^n := by simpa using Nat.pow_le_pow_right (by decide : 0<5) (show 1≤n by omega)
      omega
    omega

theorem forced {p n k : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hpn : p-1 ∣ n)
    (hk : 0 < k) (h : (5^n-1).Coprime (k^n-1)) : p ∣ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have fermat (v : ℕ) (hv : 0 < v) (nd : ¬p ∣ v) : p ∣ v^n-1 := by
    apply (powPred v n p hv).mpr
    obtain ⟨s,es⟩ := hpn
    rw [es,pow_mul, ZMod.pow_card_sub_one_eq_one
      (fun e => nd ((ZMod.natCast_eq_zero_iff _ _).mp e)),one_pow]
  by_contra nk
  have nd5 : ¬p ∣ 5 := fun d => h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,fermat 5 (by decide) nd5,fermat k hk nk⟩) h

theorem forced_primes {p n : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hpn : p-1 ∣ n)
    (hn : 0 < n) : p ∣ OMA.S_oeis_a270360.a n :=
  forced hp h5 hpn (seq_spec n hn).1 (seq_spec n hn).2

/-- Every positive-index term is even, as asked in the OEIS entry. -/
theorem every_term_even {n : ℕ} (hn : 0 < n) : Even (OMA.S_oeis_a270360.a n) :=
  even_iff_two_dvd.mpr (forced_primes (by decide) (by decide) (by simp) hn)

/-- The least witnesses eventually exceed any fixed bound on a whole
positive arithmetic progression. -/
theorem large_on_multiples (K : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 0 < n → M ∣ n → K < OMA.S_oeis_a270360.a n := by
  obtain ⟨p,lb,hp⟩ := Nat.exists_infinite_primes (K+6)
  refine ⟨p-1,by omega,fun n hn hM => ?_⟩
  have d := forced_primes hp (by omega) hM hn
  exact lt_of_lt_of_le (by omega : K < p) (Nat.le_of_dvd (seq_spec n hn).1 d)

/-- The mandatory primes of all possible bases k are determined exactly. -/
theorem forced_iff {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    (∀ k : ℕ, 0 < k → (5^n-1).Coprime (k^n-1) → p ∣ k) ↔ p ≠ 5 ∧ p-1 ∣ n := by
  constructor
  · intro all
    let D := 5^n-1
    have large : 5 ≤ 5^n := by simpa using Nat.pow_le_pow_right (by decide : 0<5) hn
    have pos : 0<D := by dsimp [D]; omega
    have hD : D.Coprime (D^n-1) :=
      ((Nat.coprime_self_sub_right (pow_pos pos n)).mpr
        (Nat.coprime_one_right (D^n))).coprime_dvd_left (dvd_pow_self D hn.ne')
    have pd : p ∣ D := all D pos hD
    refine ⟨?_,?_⟩
    · rintro rfl
      exact (by decide : ¬5 ∣ 1) ((Nat.dvd_sub_iff_right (by omega) (dvd_pow_self 5 hn.ne')).mp pd)
    · by_contra no
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
      have nu : (u : ZMod p)^n ≠ 1 := by
        intro h
        have h' : u^n=1 := Units.ext (by simpa using h)
        have d := orderOf_dvd_of_pow_eq_one h'
        rw [hu,Nat.card_eq_fintype_card,ZMod.card_units] at d
        exact no d
      let P := D.primeFactors
      have pin : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp,pd,pos.ne'⟩
      let v (q : ℕ) := if q=p then (u : ZMod p).val else 0
      have cop : Set.Pairwise (P : Set ℕ) Nat.Coprime := by
        intro a ha b hb ne
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
          (Nat.prime_of_mem_primeFactors hb)).mpr ne
      obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset v id P
        (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero) cop
      have eqx : (x : ZMod p)=(u : ZMod p) := by
        have h := (ZMod.natCast_eq_natCast_iff x (v p) p).mpr (hx p pin)
        simpa [v] using h
      have nd : ¬p ∣ x := by
        intro hx'
        exact u.ne_zero (eqx.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hx'))
      have xpos : 0<x := by by_contra! zero; exact nd (by simp [show x=0 by omega])
      apply nd (all x xpos ?_)
      by_contra bad
      obtain ⟨q,hq,hd,hdx⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      by_cases eq : q=p
      · subst q
        have hz := (powPred x n p xpos).mp hdx
        exact nu (eqx ▸ hz)
      · have qin : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq,hd,pos.ne'⟩
        have divx : q ∣ x := Nat.modEq_zero_iff_dvd.mp (by simpa [v,eq] using hx q qin)
        exact hq.not_dvd_one ((Nat.dvd_sub_iff_right (pow_pos xpos n)
          (divx.trans (dvd_pow_self x hn.ne'))).mp hdx)
  · rintro ⟨h5,d⟩ k hk h
    exact forced hp h5 d hk h

/-- The product of any finite selection of mandatory primes divides a(n). -/
theorem mandatory_product {n : ℕ} (hn : 0<n) (P : Finset ℕ)
    (ok : ∀ p ∈ P, p.Prime ∧ p≠5 ∧ p-1 ∣ n) :
    (∏ p ∈ P, p) ∣ OMA.S_oeis_a270360.a n := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ok p hp).1 (ok q hq).1).mpr ne)
  · intro p hp
    exact forced_primes (ok p hp).1 (ok p hp).2.1 (ok p hp).2.2 hn

/-- Distinct nonnegative exponent pairs give distinct integers. -/
theorem independent : Function.Injective (fun t : ℕ × ℕ => 2^t.1*5^t.2 : (ℕ × ℕ) → ℕ) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  change 2^i*5^j = 2^u*5^v at he
  have val (a b p : ℕ) :
      (2^a*5^b).factorization p = a*(2:ℕ).factorization p + b*(5:ℕ).factorization p := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,Nat.factorization_pow]
    simp
  have h2 := congrArg (fun x : ℕ => x.factorization 2) he
  have h5 := congrArg (fun x : ℕ => x.factorization 5) he
  simp only [val] at h2 h5
  norm_num [Nat.prime_two.factorization,(by decide : Nat.Prime 5).factorization] at h2 h5
  exact Prod.ext h2 h5

/-- Every distinct product below a common odd prime-power divisor gives a
different n-th root of unity. The bound also records the common divisor of
the exponent and the unit-group order. -/
theorem packing {n p e : ℕ} (hn : 0<n) (hp : p.Prime) (hodd : p ≠ 2)
    (h2 : p^e ∣ 2^n-1) (h5 : p^e ∣ 5^n-1) (S : Finset (ℕ × ℕ))
    (size : ∀ a ∈ S, 2^a.1*5^a.2 < p^e) :
    S.card ≤ n.gcd (p^e).totient := by
  classical
  let m := p^e
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hodd e
  have two : (2 : ZMod m)^n=1 := (powPred 2 n m (by decide)).mp h2
  have five : (5 : ZMod m)^n=1 := (powPred 5 n m (by decide)).mp h5
  let u := ((isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,two⟩).isUnit).unit
  let v := ((isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,five⟩).isUnit).unit
  have uval : (u : ZMod m)=2 := IsUnit.unit_spec _
  have vval : (v : ZMod m)=5 := IsUnit.unit_spec _
  let f (a : ℕ × ℕ) := u^a.1*v^a.2
  have repr (a : ℕ × ℕ) : (f a : ZMod m)=((2^a.1*5^a.2 : ℕ) : ZMod m) := by
    simp [f,uval,vval]
  have inj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro a ha b hb eq
    apply independent
    have eq' := congrArg (fun x : (ZMod m)ˣ => ZMod.val (x : ZMod m)) eq
    simpa only [repr,ZMod.val_natCast_of_lt (size a ha),ZMod.val_natCast_of_lt (size b hb)] using eq'
  let g := n.gcd m.totient
  let roots : Finset (ZMod m)ˣ := Finset.univ.filter fun x => x^g=1
  have maps : Set.MapsTo f (S : Set (ℕ × ℕ)) (roots : Set (ZMod m)ˣ) := by
    intro a _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd ?_ ?_)⟩
    · apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      have eu : u^n=1 := Units.ext (by simpa [uval] using two)
      have ev : v^n=1 := Units.ext (by simpa [vval] using five)
      have eq : (f a)^n=1 := by
        dsimp [f]
        rw [mul_pow, ← pow_mul, Nat.mul_comm a.1 n, pow_mul,eu,
          ← pow_mul, Nat.mul_comm a.2 n, pow_mul,ev,one_pow,one_pow,one_mul]
      rw [eq]
    · have h := orderOf_dvd_natCard (f a)
      simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using h
  exact (Finset.card_le_card_of_injOn f maps inj).trans
    (IsCyclic.card_pow_eq_one_le (Nat.gcd_pos_of_pos_left _ hn))

theorem small_common_power {n p e : ℕ} (hn : 0<n) (hp : p.Prime)
    (h2 : p^e ∣ 2^n-1) (h5 : p^e ∣ 5^n-1) : p^e ≤ 10^n.sqrt := by
  by_cases zero : e=0
  · subst e; rw [pow_zero]; exact pow_pos (by decide : 0 < 10) n.sqrt
  have hodd : p ≠ 2 := by
    intro eq
    subst p
    have d : 2 ∣ 2^n-1 := dvd_trans (dvd_pow_self 2 zero) h2
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_sub_iff_right (pow_pos (by decide : 0<2) n)
      (dvd_pow_self 2 hn.ne')).mp d)
  by_contra! large
  let r := n.sqrt
  let S := (Finset.range (r+1)) ×ˢ (Finset.range (r+1))
  have size (a : ℕ × ℕ) (ha : a ∈ S) : 2^a.1*5^a.2 < p^e := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
    have i := Finset.mem_range.mp hi
    have j := Finset.mem_range.mp hj
    have b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (show a.1≤r by omega))
      (Nat.pow_le_pow_right (by decide : 0<5) (show a.2≤r by omega))
    rw [← mul_pow] at b
    exact b.trans_lt large
  have h := (packing hn hp hodd h2 h5 S size).trans (Nat.gcd_le_left _ hn)
  have hc : S.card=(r+1)*(r+1) := by simp [S]
  have small := Nat.lt_succ_sqrt n
  change n < (r+1)*(r+1) at small
  omega

theorem odd_root_square {R : Type*} [Monoid R] {x : R} {n : ℕ}
    (hn : Odd n) (h : x^n=1) : IsSquare x := by
  obtain ⟨k,hk⟩ := hn
  refine ⟨x^(k+1),?_⟩
  calc
    x = x^n*x := by rw [h,one_mul]
    _ = x^(k+1)*x^(k+1) := by rw [← pow_succ,← pow_add]; congr 1; omega

/-- For an odd exponent, quadratic reciprocity leaves four residue
classes modulo 40 for every prime dividing both exponential values. -/
theorem classes {n q : ℕ} (hn : Odd n) (hq : q.Prime) (d2 : q ∣ 2^n-1)
    (d5 : q ∣ 5^n-1) : q%40=1 ∨ q%40=9 ∨ q%40=31 ∨ q%40=39 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have pos : 0<n := by obtain ⟨s,hs⟩ := hn; omega
  have ne (b : ℕ) (hb : 0<b) (d : q ∣ b^n-1) : ¬q ∣ b := by
    intro dv
    exact hq.not_dvd_one ((Nat.dvd_sub_iff_right (pow_pos hb n) (dv.trans (dvd_pow_self b pos.ne'))).mp d)
  have oddq : q ≠ 2 := fun h => ne 2 (by decide) d2 (by rw [h])
  have sq2 := odd_root_square hn ((powPred 2 n q (by decide)).mp d2)
  have sq5 := odd_root_square hn ((powPred 5 n q (by decide)).mp d5)
  have eight := (ZMod.exists_sq_eq_two_iff oddq).mp sq2
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : IsSquare (q : ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=q) (by decide) oddq).mpr sq5
  have residues : ∀ x : ZMod 5, (x*x).val=0 ∨ (x*x).val=1 ∨ (x*x).val=4 := by decide
  obtain ⟨y,hy⟩ := five
  have r := residues y
  rw [← hy,ZMod.val_natCast] at r
  have nz : q%5 ≠ 0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (Nat.dvd_of_mod_eq_zero h)
    exact ne 5 (by decide) d5 (eq ▸ dvd_refl q)
  omega

theorem prime_modulus {n q : ℕ} (hn : n.Prime) (hodd : Odd n) (hq : q.Prime)
    (d2 : q ∣ 2^n-1) : q % (2*n)=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q)^n=1 := (powPred 2 n q (by decide)).mp d2
  have n2 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne_zero] at two
    exact zero_ne_one two
  have ord : orderOf (2:ZMod q) = n := by
    rcases hn.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one two) with e | e
    · have h := orderOf_eq_one_iff.mp e
      have dv := (powPred 2 1 q (by decide)).mpr (by simpa using h)
      exact False.elim (hq.not_dvd_one dv)
    · exact e
  have divn := ZMod.orderOf_dvd_card_sub_one n2
  rw [ord] at divn
  have qodd : q ≠ 2 := fun h => n2 ((ZMod.natCast_eq_zero_iff 2 q).mpr (by rw [h]))
  have odd := hq.odd_of_ne_two qodd
  have div2 : 2 ∣ q-1 := by obtain ⟨u,hu⟩ := odd; exact ⟨u,by omega⟩
  have cop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro d; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr d))
  have d := cop.mul_dvd_of_dvd_of_dvd div2 divn
  have md := (Nat.modEq_iff_dvd' (show 1≤q from hq.pos)).mpr d
  change q%(2*n)=1
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < 2*n by have := hn.two_le; omega)] using md.symm

theorem cutoff_lt_mersenne {n : ℕ} (hn : 25≤n) : 10^n.sqrt < 2^n-1 := by
  let r := n.sqrt
  have lb : 5≤r := Nat.le_sqrt'.mpr hn
  have sq := Nat.sqrt_le n
  change r*r≤n at sq
  have sl : 4*r+1≤n := by nlinarith [Nat.mul_le_mul_left r lb]
  have h1 : 10^r ≤ 16^r := Nat.pow_le_pow_left (by decide) r
  have h2 : 16^r = 2^(4*r) := by rw [pow_mul]; rfl
  have h3 := Nat.pow_le_pow_right (by decide : 0<2) sl
  rw [pow_succ] at h3
  have lb2 : 2 ≤ 2^(4*r) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤4*r by omega)
  change 10^r < 2^n-1
  omega

/-- For a prime Mersenne number, the complete list of n-th roots of
unity modulo 2^n−1 consists of the ordinary powers 1,2,...,2^(n−1). -/
theorem mersenne_roots {n k : ℕ} (hn : 2 ≤ n) (hp : (2^n-1).Prime) (hk : 0<k) :
    2^n-1 ∣ k^n-1 ↔ ∃ i<n, k % (2^n-1) = 2^i := by
  classical
  let m := 2^n-1
  let _ : Fact m.Prime := ⟨hp⟩
  have positive : 0<n := by omega
  have powlt (i : ℕ) (hi : i<n) : 2^i < m := by
    have lb : 2 ≤ 2^(n-1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n-1 by omega)
    have up := Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ n-1 by omega)
    have eq : 2^n=2^(n-1)*2 := by conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    dsimp [m]
    omega
  let roots := (Polynomial.nthRoots n (1 : ZMod m)).toFinset
  let f (i : ℕ) : ZMod m := (2^i : ℕ)
  let T := (Finset.range n).image f
  have htwo : (2 : ZMod m)^n=1 := (powPred 2 n m (by decide)).mp (dvd_refl m)
  have hsub : T ⊆ roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    apply Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots positive).mpr ?_)
    simp only [f,Nat.cast_pow,Nat.cast_ofNat]
    rw [← pow_mul,Nat.mul_comm,pow_mul,htwo,one_pow]
  have hinj : Set.InjOn f (Finset.range n) := by
    intro i hi j hj he
    apply Nat.pow_right_injective (a:=2) (by decide)
    have eq := congrArg ZMod.val he
    simpa only [f,ZMod.val_natCast_of_lt (powlt i (Finset.mem_range.mp hi)),
      ZMod.val_natCast_of_lt (powlt j (Finset.mem_range.mp hj))] using eq
  have card : T.card=n := (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  have eqr : T=roots := Finset.eq_of_subset_of_card_le hsub
    (((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1:ZMod m))).trans card.ge)
  have convert (i : ℕ) (hi : i<n) :
      f i = (k : ZMod m) ↔ k%m=2^i := by
    constructor
    · intro h
      have eq := congrArg ZMod.val h.symm
      simpa only [f,ZMod.val_natCast,ZMod.val_natCast_of_lt (powlt i hi),Nat.mod_eq_of_lt (powlt i hi)] using eq
    · intro h
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      change 2^i % m = k%m
      rw [Nat.mod_eq_of_lt (powlt i hi),h]
  rw [powPred k n m hk]
  constructor
  · intro h
    have mem : (k : ZMod m) ∈ T := eqr ▸ Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots positive).mpr h)
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
    exact ⟨i,Finset.mem_range.mp hi,(convert i (Finset.mem_range.mp hi)).mp eq⟩
  · rintro ⟨i,hi,h⟩
    exact (Polynomial.mem_nthRoots positive).mp (Multiset.mem_toFinset.mp
      (hsub (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,(convert i hi).mpr h⟩)))

theorem mersenne_witness {n : ℕ} (hn : 3 ≤ n) (hp : (2^n-1).Prime) :
    OMA.S_oeis_a270360.a n=2 := by
  apply (two_iff (by omega)).mpr
  apply hp.coprime_iff_not_dvd.mpr
  intro dv
  obtain ⟨i,_,eq⟩ := (mersenne_roots (by omega) hp (by decide : 0<5)).mp dv
  have lower : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) hn
  rw [Nat.mod_eq_of_lt (by omega)] at eq
  rcases i with _ | i
  · norm_num at eq
  · rw [pow_succ] at eq
    omega

theorem infinitely_many_of_mersenne (H : Set.Infinite {n : ℕ | (2^n-1).Prime}) :
    Set.Infinite {n : ℕ | 1≤n ∧ OMA.S_oeis_a270360.a n=2} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨n,hp,h⟩ := H.exists_gt (K+3)
  exact ⟨n,⟨by omega,mersenne_witness (by omega) hp⟩,by omega⟩

/-- An infinite divisor-closed set of positive integers either contains
infinitely many primes or contains every power of one fixed prime. -/
theorem divisor_closed_infinite_iff (S : Set ℕ) (pos : ∀ n ∈ S, 0 < n)
    (down : ∀ n ∈ S, ∀ d : ℕ, 0<d → d∣n → d ∈ S) :
    S.Infinite ↔ {p : ℕ | p.Prime ∧ p∈S}.Infinite ∨ ∃ p : ℕ, p.Prime ∧ ∀ e : ℕ, p^e ∈ S := by
  classical
  constructor
  · intro inf
    by_cases hp : {p : ℕ | p.Prime ∧ p∈S}.Infinite
    · exact Or.inl hp
    right
    by_contra none
    let P := (Set.not_infinite.mp hp).toFinset
    have mem (p : ℕ) : p ∈ P ↔ p.Prime ∧ p∈S := by simp [P]
    let stop (p : ℕ) := if h : ∃ e : ℕ, p^e ∉ S then h.choose else 0
    have miss {p : ℕ} (h : p.Prime) : p^(stop p) ∉ S := by
      have hit : ∃ e : ℕ, p^e ∉ S := by
        by_contra! all
        exact none ⟨p,h,all⟩
      simpa [stop,hit] using hit.choose_spec
    let B := ∏ p ∈ P, p^(stop p)
    obtain ⟨n,hn,large⟩ := inf.exists_gt B
    have hn0 := (pos n hn).ne'
    have sub : n.primeFactors ⊆ P := by
      intro p h
      obtain ⟨hprime,d,_⟩ := Nat.mem_primeFactors.mp h
      exact (mem p).mpr ⟨hprime,down n hn p hprime.pos d⟩
    have bound (p : ℕ) (h : p ∈ n.primeFactors) : n.factorization p ≤ stop p := by
      have prime := Nat.prime_of_mem_primeFactors h
      by_contra! fail
      exact miss prime (down n hn _ (pow_pos prime.pos _)
        ((prime.pow_dvd_iff_le_factorization hn0).mpr fail.le))
    have upper : n ≤ B := calc
      n = ∏ p ∈ n.primeFactors, p^(n.factorization p) := Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ ∏ p ∈ n.primeFactors, p^(stop p) := Finset.prod_le_prod' (fun p h =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos (bound p h))
      _ ≤ B := Finset.prod_le_prod_of_subset_of_one_le' sub
        (fun p h _ => pow_pos ((mem p).mp h).1.pos _)
    omega
  · rintro (primes | ⟨p,hp,h⟩)
    · exact primes.mono (fun _ hx => hx.2)
    · exact Set.infinite_iff_exists_gt.mpr (fun K => ⟨p^K,h K,Nat.lt_pow_self hp.one_lt⟩)

theorem good_divisor {n d : ℕ} (hd : 0<d) (h : d∣n) (hn : 0<n)
    (good : OMA.S_oeis_a270360.a n=2) : OMA.S_oeis_a270360.a d=2 :=
  (two_iff hd).mpr (((two_iff hn).mp good).of_dvd
    (Nat.pow_sub_one_dvd_pow_sub_one 2 h) (Nat.pow_sub_one_dvd_pow_sub_one 5 h))

theorem prime_or_power_iff :
    (Set.Infinite {n : ℕ | 1≤n ∧ OMA.S_oeis_a270360.a n=2}) ↔
      {p : ℕ | p.Prime ∧ OMA.S_oeis_a270360.a p=2}.Infinite ∨
      ∃ p : ℕ, p.Prime ∧ ∀ e : ℕ, OMA.S_oeis_a270360.a (p^e)=2 := by
  let S := {n : ℕ | 1≤n ∧ OMA.S_oeis_a270360.a n=2}
  have equiv := divisor_closed_infinite_iff S (fun _ h => h.1)
    (fun _ h _ pos d => ⟨pos,good_divisor pos d h.1 h.2⟩)
  have primes : {p : ℕ | p.Prime ∧ p ∈ S} = {p : ℕ | p.Prime ∧ OMA.S_oeis_a270360.a p=2} := by
    ext p
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.pos,h.2⟩⟩
  rw [primes] at equiv
  exact equiv.trans (or_congr_right ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,fun e => (h e).2⟩,
    fun ⟨p,hp,h⟩ => ⟨p,hp,fun e => ⟨pow_pos hp.pos _,h e⟩⟩⟩)

end CoprimePowers

namespace OMA.R_oeis_a270360_R1

/-- A common prime at an odd prime index lies below a finite cutoff and in
specified congruence classes. -/
def H1 : Prop := ∀ n q : ℕ, n.Prime → Odd n → q.Prime →
  q ∣ 2^n-1 → q ∣ 5^n-1 → q ≤ 10^n.sqrt ∧ q%(2*n)=1 ∧
    (q%40=1 ∨ q%40=9 ∨ q%40=31 ∨ q%40=39)

/-- At unbounded odd prime exponents, all small prime factors of the Mersenne
number avoid the obstruction classes. This hypothesis only concerns base 2. -/
def H2 : Prop := ∀ K : ℕ, ∃ n > K, n.Prime ∧ Odd n ∧
  ∀ q : ℕ, q.Prime → q ≤ 10^n.sqrt → q%(2*n)=1 →
    (q%40=1 ∨ q%40=9 ∨ q%40=31 ∨ q%40=39) → ¬q ∣ 2^n-1

theorem obstruction : H1 := by
  intro n q hn odd hq d2 d5
  exact ⟨by simpa using CoprimePowers.small_common_power (e:=1) hn.pos hq (by simpa) (by simpa),
    CoprimePowers.prime_modulus hn odd hq d2, CoprimePowers.classes odd hq d2 d5⟩

/-- Infinitude of Mersenne primes implies the single-base sieve hypothesis. -/
theorem sieve_of_mersenne (inf : Set.Infinite {n : ℕ | (2^n-1).Prime}) : H2 := by
  intro K
  obtain ⟨n,hm,large⟩ := inf.exists_gt (K+25)
  have hM : (2^n-1).Prime := hm
  have hn : n.Prime := Nat.Prime.of_mersenne hM
  refine ⟨n,by omega,hn,hn.odd_of_ne_two (by omega),?_⟩
  intro q hq small _ _ d
  have equal := (Nat.prime_dvd_prime_iff_eq hq hM).mp d
  have largeM := CoprimePowers.cutoff_lt_mersenne (n:=n) (by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270360.main := by
  intro bound candidates
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨n,large,hn,odd,clean⟩ := candidates K
  refine ⟨n,⟨hn.pos,(CoprimePowers.two_iff hn.pos).mpr ?_⟩,large⟩
  by_contra bad
  obtain ⟨q,hq,d2,d5⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨small,progression,cl⟩ := bound n q hn odd hq d2 d5
  exact clean q hq small progression cl d2

end OMA.R_oeis_a270360_R1
