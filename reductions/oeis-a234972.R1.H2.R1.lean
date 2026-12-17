import OMAReductions.R_oeis_a234972_R1

/-!
# Mersenne primitive roots at non-Fermat, non-safe primes

Reduction oeis-a234972.R1.H2.R1, credited to i-qedaudit. The prime moduli up through 257
are verified directly. For complete coverage of the reduced exponent classes, an algebraic
period test suffices. In the other case an exact character sum counts the primitive witnesses.
Quadratic reciprocity also rules out every fixed finite list of candidate exponents.
Source: https://oeis.org/A234972. Parent reduction: speech115, PR 125302.
-/

namespace OMA.R_oeis_a234972_R1_H2_R1
open scoped BigOperators Classical

/-- If primes below q cover the reduced residue classes of the period of 2, find a generator among
    the translates of the reduced powers and the prime divisors of the period. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 257 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    let m := orderOf (2 : ZMod q)
    (∀ r : ℕ, r < m → r.Coprime m → ∃ p : ℕ, p.Prime ∧ p < q ∧ p ≡ r [MOD m]) →
    ∃ e : ℕ, ((e < m ∧ e.Coprime m) ∨ (e.Prime ∧ e ∣ m)) ∧ orderOf ((2 : ZMod q)^e-1) = q-1

/-- At a period with a missing residue class, bound the signed sum over the odd-index survivors. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 257 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    let m := orderOf (2 : ZMod q)
    ¬ (∀ r : ℕ, r < m → r.Coprime m → ∃ p : ℕ, p.Prime ∧ p < q ∧ p ≡ r [MOD m]) →
    let S := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2, x^((q-1)/d) ≠ 1
    (∑ p ∈ S, jacobiSym ((2^p-1 : ℕ) : ℤ) q) < (S.card : ℤ)

theorem mersenne_cast (q e : ℕ) :
    (((2^e-1 : ℕ) : ZMod q)) = (2 : ZMod q)^e - 1 := by
  have h : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem full_order_test {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) (x : ZMod q) :
    orderOf x = q-1 ↔ x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ q-1 → x^((q-1)/d) ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have pos : 0 < q-1 := by omega
  constructor
  · intro ho
    refine ⟨?_,?_⟩
    · rintro rfl
      rw [orderOf_zero] at ho
      omega
    · intro d hd dv he
      have h := orderOf_dvd_of_pow_eq_one he
      rw [ho] at h
      exact (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd pos dv) hd.pos)
        (Nat.div_lt_self pos hd.one_lt)) h
  · rintro ⟨hx,hh⟩
    exact orderOf_eq_of_pow_and_pow_div_prime pos (ZMod.pow_card_sub_one_eq_one hx) hh

/-- Exponents in one residue class modulo the order of 2 give the same Mersenne residue. -/
theorem same_class {q a b : ℕ} (h : a ≡ b [MOD orderOf (2 : ZMod q)]) :
    (2 : ZMod q)^a-1 = (2 : ZMod q)^b-1 := by
  exact congrArg (fun x : ZMod q => x-1) (pow_eq_pow_of_modEq h (pow_orderOf_eq_one _))

theorem two_period {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    0 < orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) ≤ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (2 : ZMod q) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  exact ⟨Nat.pos_of_dvd_of_pos dv (by omega), Nat.le_of_dvd (by omega) dv⟩

/-- Positive odd integers are simultaneous quadratic residues at suitable primes in the residual family. -/
theorem simultaneous_squares (S : Finset ℕ) (hS : ∀ a ∈ S, Odd a) (C : ℕ) :
    ∃ q : ℕ, q.Prime ∧ C < q ∧ 5 ≤ q ∧ (∀ t : ℕ, q ≠ 2^t+1) ∧
      ¬ ((q-1)/2).Prime ∧ ∀ a ∈ S, IsSquare (a : ZMod q) := by
  let M := 12 * ∏ a ∈ S, a
  have hp : 0 < ∏ a ∈ S, a := Finset.prod_pos (fun a ha => (hS a ha).pos)
  obtain ⟨q,hq,gt,congruent⟩ := Nat.exists_prime_gt_modEq_one (max C 12) (k := M) (by dsimp [M]; positivity)
  let : Fact q.Prime := ⟨hq⟩
  have large : 12 < q := (le_max_right _ _).trans_lt gt
  have h12 : 12 ∣ M := dvd_mul_right _ _
  have twelve : 12 ∣ q-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp (congruent.of_dvd h12).symm
  have four : q % 4 = 1 := congruent.of_dvd (dvd_trans (by decide : 4 ∣ 12) h12)
  refine ⟨q,hq,(le_max_left _ _).trans_lt gt,by omega,?_,?_,?_⟩
  · intro t ht
    have three : 3 ∣ 2^t := by
      have h := dvd_trans (by decide : 3 ∣ 12) twelve
      simpa [ht] using h
    have := Nat.prime_three.dvd_of_dvd_pow three
    omega
  · intro half
    obtain ⟨v,hv⟩ := twelve
    have dv : 2 ∣ (q-1)/2 := ⟨3*v,by omega⟩
    rcases (Nat.dvd_prime half).mp dv with e | e <;> omega
  · intro a ha
    have ad : a ∣ M := dvd_trans (Finset.dvd_prod_of_mem (fun n : ℕ => n) ha) (dvd_mul_left _ _)
    have modA : q % a = 1 % a := congruent.of_dvd ad
    have eq : jacobiSym (a : ℤ) q = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hS a ha) four]
      calc
        jacobiSym (q : ℤ) a = jacobiSym (1 : ℤ) a := by
          apply jacobiSym.mod_left'
          exact_mod_cast modA
        _ = 1 := jacobiSym.one_left _
    simpa using (ZMod.isSquare_of_jacobiSym_eq_one eq)

/-- Arbitrarily large residual primes defeat every Mersenne exponent up to any fixed bound. -/
theorem no_finite_exponents (B C : ℕ) :
    ∃ q : ℕ, q.Prime ∧ C < q ∧ 5 ≤ q ∧ (∀ t : ℕ, q ≠ 2^t+1) ∧
      ¬ ((q-1)/2).Prime ∧
      ∀ p : ℕ, 0 < p → p ≤ B → IsSquare (((2^p-1 : ℕ) : ZMod q)) := by
  let S := (Finset.Icc 1 B).image (fun p : ℕ => 2^p-1)
  have odds : ∀ a ∈ S, Odd a := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hi := (Finset.mem_Icc.mp hp).1
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have h : 0 < 2^r := pow_pos (by decide) _
    rw [pow_succ]
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq,gt,large,fermat,safe,sq⟩ := simultaneous_squares S odds C
  exact ⟨q,hq,gt,large,fermat,safe,fun p hp hb =>
    sq _ (Finset.mem_image.mpr ⟨p,Finset.mem_Icc.mpr ⟨hp,hb⟩,rfl⟩)⟩

/-- The reduced residue classes modulo any fixed period all have prime representatives below a common bound. -/
theorem fixed_period_coverage {m : ℕ} (hm : 0 < m) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ r : ℕ, r < m → r.Coprime m → ∃ p : ℕ, p.Prime ∧ p < q ∧ p ≡ r [MOD m] := by
  classical
  have one (r : ℕ) : ∃ p : ℕ, r.Coprime m → p.Prime ∧ p ≡ r [MOD m] := by
    by_cases h : r.Coprime m
    · obtain ⟨p,_,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hm.ne' h
      exact ⟨p,fun _ => ⟨hp,hr⟩⟩
    · exact ⟨0,fun hc => (h hc).elim⟩
  choose P good using one
  refine ⟨(Finset.range m).sup P + 1,?_⟩
  intro q hq r hr hc
  have hb : P r ≤ (Finset.range m).sup P := Finset.le_sup (f := P) (Finset.mem_range.mpr hr)
  exact ⟨P r,(good r hc).1,by omega,(good r hc).2⟩

/-- With complete coverage, only reduced exponents in one period and the prime divisors of the period matter. -/
theorem covered_period {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    let m := orderOf (2 : ZMod q)
    (∀ r : ℕ, r < m → r.Coprime m → ∃ p : ℕ, p.Prime ∧ p < q ∧ p ≡ r [MOD m]) →
      ((∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1) ↔
       ∃ e : ℕ, ((e < m ∧ e.Coprime m) ∨ (e.Prime ∧ e ∣ m)) ∧ orderOf ((2 : ZMod q)^e-1) = q-1) := by
  dsimp only
  let m := orderOf (2 : ZMod q)
  obtain ⟨pos,le⟩ := two_period hq large
  change 0 < m at pos
  change m ≤ q-1 at le
  intro covered
  constructor
  · rintro ⟨p,hp,_,good⟩
    by_cases dv : p ∣ m
    · exact ⟨p,Or.inr ⟨hp,dv⟩,good⟩
    · have cp := hp.coprime_iff_not_dvd.mpr dv
      have rem : (p%m).Coprime m := by
        change (p%m).gcd m = 1
        rw [← Nat.gcd_rec m p,Nat.gcd_comm]
        exact cp
      refine ⟨p%m,Or.inl ⟨Nat.mod_lt _ pos,rem⟩,?_⟩
      rwa [same_class (q := q) (Nat.mod_modEq p m)]
  · rintro ⟨e,choice,good⟩
    rcases choice with ⟨he,hc⟩ | ⟨hp,dv⟩
    · obtain ⟨p,hp,hpq,eq⟩ := covered e he hc
      exact ⟨p,hp,hpq,by rwa [same_class eq]⟩
    · exact ⟨e,hp,by have := Nat.le_of_dvd pos dv; omega,good⟩

theorem signed_card {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ a ∈ s, if P a then (-1 : ℤ) else 1) =
      (s.card : ℤ) - 2*((s.filter P).card : ℤ) := by
  calc
    _ = ∑ a ∈ s, (1 - 2 * (if P a then 1 else 0) : ℤ) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> norm_num
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole]; simp

theorem mersenne_sign {q p : ℕ} (hq : q.Prime) (large : 5 ≤ q)
    (nz : (2 : ZMod q)^p-1 ≠ 0) :
    jacobiSym ((2^p-1 : ℕ) : ℤ) q =
      if ((2 : ZMod q)^p-1)^((q-1)/2) ≠ 1 then -1 else 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let a : ℕ := 2^p-1
  have odd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have half : (q-1)/2 = q/2 := by omega
  have nz' : (a : ZMod q) ≠ 0 := by simpa [a,mersenne_cast] using nz
  change jacobiSym (a : ℤ) q = _
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← mersenne_cast, half]
  change legendreSym q a = if (a : ZMod q)^(q/2) ≠ 1 then -1 else 1
  split_ifs with e
  · apply (legendreSym.eq_neg_one_iff' q).2
    exact fun hs => e ((ZMod.euler_criterion q nz').mp hs)
  · exact (legendreSym.eq_one_iff' q nz').2 ((ZMod.euler_criterion q nz').mpr (not_not.mp e))

theorem survivor_test {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) (x : ZMod q) :
    orderOf x = q-1 ↔ (x ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2, x^((q-1)/d) ≠ 1) ∧
      x^((q-1)/2) ≠ 1 := by
  rw [full_order_test hq large]
  have odd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  constructor
  · rintro ⟨nz,tests⟩
    refine ⟨⟨nz,?_⟩,tests 2 Nat.prime_two (by omega)⟩
    intro d hd
    have data := Nat.mem_primeFactors.mp ((Finset.mem_erase.mp hd).2)
    exact tests d data.1 data.2.1
  · rintro ⟨⟨nz,oddTests⟩,two⟩
    refine ⟨nz,?_⟩
    intro d hd dv
    by_cases h : d = 2
    · simpa [h] using two
    · exact oddTests d (Finset.mem_erase.mpr ⟨h,Nat.mem_primeFactors.mpr ⟨hd,dv,by omega⟩⟩)

/-- The unsigned count minus the quadratic character sum is twice the number of successful prime exponents. -/
theorem signed_witness_count {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    let S := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2, x^((q-1)/d) ≠ 1
    (∑ p ∈ S, jacobiSym ((2^p-1 : ℕ) : ℤ) q) =
      (S.card : ℤ) - 2*((q.primesBelow.filter (fun p => orderOf ((2 : ZMod q)^p-1) = q-1)).card : ℤ) := by
  let S := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2, x^((q-1)/d) ≠ 1
  let P (p : ℕ) := ((2 : ZMod q)^p-1)^((q-1)/2) ≠ 1
  have eq : S.filter P = q.primesBelow.filter (fun p => orderOf ((2 : ZMod q)^p-1) = q-1) := by
    ext p
    simp only [S,P,Finset.mem_filter,survivor_test hq large]
    tauto
  change (∑ p ∈ S, _) = _
  calc
    _ = ∑ p ∈ S, (if P p then (-1:ℤ) else 1) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [S,Finset.mem_filter] at hp
      exact mersenne_sign hq large hp.2.1
    _ = _ := by rw [signed_card,eq]

theorem signed_surplus_iff {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    let S := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2, x^((q-1)/d) ≠ 1
    (∑ p ∈ S, jacobiSym ((2^p-1 : ℕ) : ℤ) q) < (S.card : ℤ) ↔
      ∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1 := by
  dsimp only
  rw [signed_witness_count hq large]
  let F := q.primesBelow.filter (fun p => orderOf ((2 : ZMod q)^p-1) = q-1)
  have yes : F.Nonempty ↔ ∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1 := by
    simp only [Finset.Nonempty,F,Finset.mem_filter,Nat.mem_primesBelow]
    exact exists_congr (fun _ => by tauto)
  rw [← yes,← Finset.card_pos]
  dsimp [F]
  omega

theorem period_divides_mersenne {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    let m := orderOf (2 : ZMod q)
    q ∣ 2^m-1 ∧ q ≤ 2^m-1 := by
  let m := orderOf (2 : ZMod q)
  have div : q ∣ 2^m-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [mersenne_cast,pow_orderOf_eq_one,sub_self]
  have hm : 0 < m := (two_period hq large).1
  have ht : 1 < (2 : ℕ)^m := Nat.one_lt_pow (by omega) (by decide)
  exact ⟨div,Nat.le_of_dvd (Nat.sub_pos_of_lt ht) div⟩

/-- Among prime exponents, a zero Mersenne residue occurs exactly at the period itself. -/
theorem zero_prime_exponent {q p : ℕ} (hq : q.Prime) (large : 5 ≤ q) (hp : p.Prime) :
    (2 : ZMod q)^p-1 = 0 ↔ p = orderOf (2 : ZMod q) := by
  rw [sub_eq_zero,← orderOf_dvd_iff_pow_eq_one,Nat.dvd_prime hp]
  have hm : orderOf (2 : ZMod q) ≠ 1 := by
    intro hm
    have h := (period_divides_mersenne hq large).2
    rw [hm] at h
    norm_num at h
    omega
  tauto

theorem unbounded_least_witness (solution : OMA.R_oeis_a234972_R1.H2) (B C : ℕ) :
    ∃ q : ℕ, q.Prime ∧ C < q ∧ 5 ≤ q ∧ (∀ t : ℕ, q ≠ 2^t+1) ∧ ¬ ((q-1)/2).Prime ∧
      (∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1) ∧
      (∀ p : ℕ, p.Prime → orderOf ((2 : ZMod q)^p-1) = q-1 → B < p) := by
  obtain ⟨q,hq,gt,large,nonF,nonS,blocked⟩ := no_finite_exponents B C
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨p,hp,hpq,good⟩ := solution q hq large nonF nonS
  rw [mersenne_cast] at good
  refine ⟨q,hq,gt,large,nonF,nonS,⟨p,hp,hpq,(full_order_test hq large _).2 good⟩,?_⟩
  intro t ht gen
  by_contra! small
  obtain ⟨nz,test⟩ := (full_order_test hq large _).mp gen
  have sq := blocked t ht.pos small
  rw [mersenne_cast] at sq
  have parity := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have same : (q-1)/2 = q/2 := by omega
  exact test 2 Nat.prime_two (by omega) (same ▸ (ZMod.euler_criterion q nz).mp sq)

/-- Reciprocal powers of two give translated residues differing by multiplication by a signed power of two. -/
theorem reciprocal_residues {q a b : ℕ} (period : orderOf (2 : ZMod q) ∣ a+b) :
    (2 : ZMod q)^a-1 = (-(2 : ZMod q)^a) * ((2 : ZMod q)^b-1) := by
  have prod := (orderOf_dvd_iff_pow_eq_one).mp period
  rw [pow_add] at prod
  linear_combination prod

/-- Subgroup tests agree at reciprocal exponents whenever their even test exponent is a multiple of the period. -/
theorem reciprocal_power_test {q a b k : ℕ} (period : orderOf (2 : ZMod q) ∣ a+b)
    (even : Even k) (mult : orderOf (2 : ZMod q) ∣ k) :
    ((2 : ZMod q)^a-1)^k = ((2 : ZMod q)^b-1)^k := by
  have base : (2 : ZMod q)^k = 1 := orderOf_dvd_iff_pow_eq_one.mp mult
  have minus : (-(2 : ZMod q)^a)^k = 1 := by
    rw [even.neg_pow,← pow_mul,Nat.mul_comm a k,pow_mul,base,one_pow]
  rw [reciprocal_residues period,mul_pow,minus,one_mul]

/-- The quadratic signs are opposite for reciprocal exponents when q is 5 or 7 modulo 8 and a is odd. -/
theorem reciprocal_sign {q a b : ℕ} (hq : q.Prime) (classes : q%8 = 5 ∨ q%8 = 7)
    (odd : Odd a) (period : orderOf (2 : ZMod q) ∣ a+b) :
    jacobiSym ((2^a-1 : ℕ) : ℤ) q = -jacobiSym ((2^b-1 : ℕ) : ℤ) q := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (2 : ZMod q) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  have chi : quadraticChar (ZMod q) (-2) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega : q ≠ 2)]
    omega
  obtain ⟨k,hk⟩ := odd
  have decomp : -(2 : ZMod q)^a = (-2)*(2^k)^2 := by
    rw [hk,pow_add,Nat.mul_comm 2 k,pow_mul]
    ring
  rw [← jacobiSym.legendreSym.to_jacobiSym,← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym,Int.cast_natCast,mersenne_cast]
  rw [reciprocal_residues period,decomp,map_mul,map_mul,chi,quadraticChar_sq_one' (pow_ne_zero k nz)]
  ring

/-- A reciprocal pair yields a generator as soon as one member survives the odd-index tests
    and those tests have exponents divisible by the period. -/
theorem reciprocal_generator {q a b : ℕ} (hq : q.Prime) (classes : q%8 = 5 ∨ q%8 = 7)
    (odd : Odd a) (period : orderOf (2 : ZMod q) ∣ a+b)
    (mult : ∀ d ∈ (q-1).primeFactors.erase 2, orderOf (2 : ZMod q) ∣ (q-1)/d)
    (survives : (2 : ZMod q)^a-1 ≠ 0 ∧ ∀ d ∈ (q-1).primeFactors.erase 2,
      ((2 : ZMod q)^a-1)^((q-1)/d) ≠ 1) :
    orderOf ((2 : ZMod q)^a-1) = q-1 ∨ orderOf ((2 : ZMod q)^b-1) = q-1 := by
  have large : 5 ≤ q := by omega
  have nz : (2 : ZMod q)^b-1 ≠ 0 := by
    intro e
    apply survives.1
    rw [reciprocal_residues period,e,mul_zero]
  have passes (d : ℕ) (hd : d ∈ (q-1).primeFactors.erase 2) :
      ((2 : ZMod q)^b-1)^((q-1)/d) ≠ 1 := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨pd,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have parity := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    have even : 2 ∣ (q-1)/d := by
      have two : 2 ∣ q-1 := by omega
      rw [← Nat.div_mul_cancel dv] at two
      refine (Nat.prime_two.dvd_mul.mp two).resolve_right ?_
      intro h
      rcases (Nat.dvd_prime pd).mp h with e | e <;> omega
    rw [← reciprocal_power_test period (even_iff_two_dvd.mpr even) (mult d hd)]
    exact survives.2 d hd
  have sign := reciprocal_sign hq classes odd period
  rw [mersenne_sign hq large survives.1,mersenne_sign hq large nz] at sign
  by_cases ha : ((2 : ZMod q)^a-1)^((q-1)/2) ≠ 1
  · exact Or.inl ((survivor_test hq large _).mpr ⟨survives,ha⟩)
  · refine Or.inr ((survivor_test hq large _).mpr ⟨⟨nz,passes⟩,?_⟩)
    intro he
    simp [ha,he] at sign

/-- Exact finite statistics at two residual primes. Columns are the nonzero sample, odd-index survivors and signed balance. -/
theorem small_sample_values :
    let C (q : ℕ) := q.primesBelow.filter (fun p => (2 : ZMod q)^p-1 ≠ 0)
    let T (q : ℕ) := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ((q-1).primeFactors.erase 2).filter (fun d => x^((q-1)/d) = 1) = ∅
    let J (q : ℕ) := ∑ p ∈ T q, (if ((2 : ZMod q)^p-1)^((q-1)/2) ≠ 1 then (-1:ℤ) else 1)
    (C 37).card = 11 ∧ (T 37).card = 8 ∧ J 37 = 6 ∧
    (C 43).card = 13 ∧ (T 43).card = 6 ∧ J 43 = 2 := by
  decide +kernel

/-- A fixed fraction of the odd-part Euler-product benchmark cannot simultaneously separate the two statistics.
At 37 the benchmark is 11·(2/3), and at 43 it is 13·(2/3)·(6/7). -/
theorem no_uniform_benchmark :
    let C (q : ℕ) := q.primesBelow.filter (fun p => (2 : ZMod q)^p-1 ≠ 0)
    let T (q : ℕ) := q.primesBelow.filter fun p =>
      let x := (2 : ZMod q)^p-1
      x ≠ 0 ∧ ((q-1).primeFactors.erase 2).filter (fun d => x^((q-1)/d) = 1) = ∅
    let J (q : ℕ) := ∑ p ∈ T q, (if ((2 : ZMod q)^p-1)^((q-1)/2) ≠ 1 then (-1:ℤ) else 1)
    ¬ ∃ c : ℝ, (J 37 : ℝ) < c * (C 37).card * (2/3) ∧
      c * (C 43).card * (2/3) * (6/7) ≤ (T 43).card := by
  obtain ⟨a,_,b,d,e,_⟩ := small_sample_values
  dsimp only at a b d e ⊢
  rw [a,b,d,e]
  rintro ⟨c,lo,hi⟩
  norm_num at lo hi
  linarith

/-- A decidable finite set of subgroup obstructions detects the full multiplicative order. -/
theorem filtered_order_test {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) (x : ZMod q) :
    (x ≠ 0 ∧ (q-1).primeFactors.filter (fun d => x^((q-1)/d) = 1) = ∅) ↔
       orderOf x = q-1 := by
  rw [full_order_test hq large,Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨nz,h⟩
    exact ⟨nz,fun d pd dv => h (Nat.mem_primeFactors.mpr ⟨pd,dv,by omega⟩)⟩
  · rintro ⟨nz,h⟩
    refine ⟨nz,?_⟩
    intro d hd
    have hit := Nat.mem_primeFactors.mp hd
    exact h d hit.1 hit.2.1

set_option maxRecDepth 10000 in
/-- The least successful prime exponent at the modulus 1321 is exactly 53. -/
theorem least_at_1321 :
    IsLeast {p : ℕ | p.Prime ∧ p < 1321 ∧ orderOf ((2 : ZMod 1321)^p-1) = 1320} 53 := by
  let ok (p : ℕ) :=
    let x := (2 : ZMod 1321)^p-1
    x ≠ 0 ∧ (1320 : ℕ).primeFactors.filter (fun d => x^(1320/d) = 1) = ∅
  have check : ok 53 ∧ ∀ p : Fin 53, p.val.Prime → ¬ ok p.val := by decide +kernel
  have test (p : ℕ) : ok p ↔ orderOf ((2 : ZMod 1321)^p-1) = 1320 :=
    filtered_order_test (by decide : Nat.Prime 1321) (by decide) _
  refine ⟨⟨by decide,by decide,(test _).mp check.1⟩,?_⟩
  intro p hp
  by_contra! less
  exact check.2 ⟨p,less⟩ hp.1 ((test p).mpr hp.2.2)

set_option maxHeartbeats 1600000 in
/-- All prime moduli in this initial interval admit a witness. -/
theorem initial_candidates :
    ∀ q : Fin 258, 5 ≤ q.val → q.val.Prime →
      0 < (q.val.primesBelow.filter (fun p =>
        let x := (2 : ZMod q.val)^p-1
        x ≠ 0 ∧ (q.val-1).primeFactors.filter (fun d => x^((q.val-1)/d) = 1) = ∅)).card := by
  decide +kernel

theorem parent_witness_iff {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) :
    (∃ p : ℕ, p.Prime ∧ p < q ∧
      let x : ZMod q := ((2^p-1 : ℕ) : ZMod q)
      x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ q-1 → x^((q-1)/d) ≠ 1) ↔
    ∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1 := by
  simp only [mersenne_cast,full_order_test hq large]

theorem small_witness {q : ℕ} (hq : q.Prime) (large : 5 ≤ q) (small : q ≤ 257) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((2 : ZMod q)^p-1) = q-1 := by
  have h := initial_candidates ⟨q,by omega⟩ large hq
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter,Nat.mem_primesBelow,Finset.filter_eq_empty_iff] at hp
  refine ⟨p,hp.1.2,hp.1.1,(full_order_test hq large _).2 ⟨hp.2.1,?_⟩⟩
  exact fun d hd dv => hp.2.2 (Nat.mem_primeFactors.mpr ⟨hd,dv,by omega⟩)

/-- Both hypotheses are necessary, so the reduction introduces no conjectural numerical margin. -/
theorem necessary (orig : OMA.R_oeis_a234972_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro q hq big hf hs
    dsimp only
    intro covered
    have large : 5 ≤ q := by omega
    exact (covered_period hq large covered).mp ((parent_witness_iff hq large).mp (orig q hq large hf hs))
  · intro q hq big hf hs
    dsimp only
    intro _
    have large : 5 ≤ q := by omega
    exact (signed_surplus_iff hq large).mpr ((parent_witness_iff hq large).mp (orig q hq large hf hs))

theorem main : H1 → H2 → OMA.R_oeis_a234972_R1.H2 := by
  intro first second q hq large hf hs
  apply (parent_witness_iff hq large).mpr
  by_cases small : q ≤ 257
  · exact small_witness hq large small
  have big : 257 < q := by omega
  let m := orderOf (2 : ZMod q)
  by_cases coverage : ∀ r : ℕ, r < m → r.Coprime m → ∃ p : ℕ, p.Prime ∧ p < q ∧ p ≡ r [MOD m]
  · exact (covered_period hq large coverage).mpr (first q hq big hf hs coverage)
  · exact (signed_surplus_iff hq large).mp (second q hq big hf hs coverage)

end OMA.R_oeis_a234972_R1_H2_R1

