import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! The second factorial moment in @CodeWhale44's reduction #87292.
Writing m = r*p*q turns the original sum into short cofactor rotations.
The upper prime's test drops out identically in the upper square-root range.
An incidence bound and Chebyshev show the number of supported prime pairs
is o(2^k), so replacing all rounded endpoints by geometric lengths has
vanishing normalized error. The remaining independent questions concern
the geometric prime sum and the average rotation discrepancy. Credit to
@CodeWhale44 for the minimum-prime argument bounding divisor multiplicity. -/

namespace PairMomentBase396

private def quotientEnd (p : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m/p+1

private def momentPrimes (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun p => Nat.Prime p ∧ 34 < p)

private def momentFaults (m : ℕ) := m.primeFactors.filter
  (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)

end PairMomentBase396

namespace DyadicPair396
open PairMomentBase396 Finset

private def primePairs (b : ℕ) : Finset (ℕ × ℕ) :=
  ((momentPrimes b).product (momentPrimes b)).filter (fun x => x.1 < x.2)

private def pairNumbers (a b p q : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun m => p ∈ momentFaults m ∧ q ∈ momentFaults m)

private theorem prime_of_fault {m p b : ℕ} (hm : m<b) (found : p∈momentFaults m) :
    p∈momentPrimes b := by
  obtain ⟨fp,big,_,_⟩ := Finset.mem_filter.mp found
  obtain ⟨prime,divides,nonzero⟩ := Nat.mem_primeFactors.mp fp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides).trans_lt hm), prime, big⟩

private theorem pair_row {m b : ℕ} (hm : m<b) :
    ((momentFaults m).product (momentFaults m)).filter (fun x => x.1 < x.2) =
      (primePairs b).filter (fun x => x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m) := by
  apply Finset.ext
  intro x
  constructor
  · intro found
    obtain ⟨both,order⟩ := Finset.mem_filter.mp found
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨prime_of_fault hm hp,prime_of_fault hm hq⟩,order⟩,hp,hq⟩
  · intro found
    obtain ⟨pair,hp,hq⟩ := Finset.mem_filter.mp found
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,(Finset.mem_filter.mp pair).2⟩

theorem second_moment_by_pairs (a b : ℕ) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) =
      ∑ x ∈ primePairs b, (pairNumbers a b x.1 x.2).card := by
  calc
    _ = ∑ m ∈ Ico a b, ∑ x ∈ primePairs b,
          if x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m then 1 else 0 := by
      apply sum_congr rfl
      intro m hm
      calc
        _ = (((momentFaults m).product (momentFaults m)).filter (fun x => x.1 < x.2)).card :=
          (Finset.card_product_filter_lt (s:=momentFaults m)).symm
        _ = _ := by rw [pair_row (mem_Ico.mp hm).2,card_filter]
    _ = ∑ x ∈ primePairs b, ∑ m ∈ Ico a b,
          if x.1 ∈ momentFaults m ∧ x.2 ∈ momentFaults m then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [pairNumbers, card_filter]

theorem lt_quotientEnd_iff {d r x : ℕ} (hd : 0<d) :
    r<quotientEnd d x ↔ r*d<x := by
  cases x with
  | zero => simp [quotientEnd]
  | succ k =>
    simp only [quotientEnd, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]

/-- At fixed primes the interval endpoints and the smaller prime's cubic cutoff
leave a single interval of admissible common cofactors. -/
private def cofactorRange (a b p q : ℕ) : Finset ℕ :=
  Ico (quotientEnd (p*q) a) (min (quotientEnd (p*q) b) (quotientEnd (2*q) (p^2)))

private def pairCofactors (a b p q : ℕ) : Finset ℕ :=
  (cofactorRange a b p q).filter
    (fun r => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q)

private theorem mem_cofactorRange {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) :
    r∈cofactorRange a b p q ↔ a≤r*p*q ∧ r*p*q<b ∧ 2*r*q<p^2 := by
  have hpq := Nat.mul_pos hp hq
  have hqq := Nat.mul_pos (show 0<2 by decide) hq
  have lower := not_congr (lt_quotientEnd_iff (r:=r) (x:=a) hpq)
  rw [not_lt,not_lt] at lower
  rw [cofactorRange,mem_Ico,lt_min_iff,lower,lt_quotientEnd_iff hpq,lt_quotientEnd_iff hqq]
  rw [Nat.mul_assoc r p q,show 2*r*q=r*(2*q) by ac_rfl]

private theorem pair_at_cofactor {a b p q r : ℕ} (ha : 0<a)
    (primeP : p.Prime) (primeQ : q.Prime) (big : 34<p) (pq : p<q)
    (found : r∈pairCofactors a b p q) : r*p*q∈pairNumbers a b p q := by
  obtain ⟨interval,digitP,digitQ⟩ := Finset.mem_filter.mp found
  obtain ⟨lo,hi,cube⟩ := (mem_cofactorRange primeP.pos primeQ.pos).mp interval
  have mpos := ha.trans_le lo
  have mP : r*p*q = p*(r*q) := by ac_rfl
  have mQ : r*p*q = q*(r*p) := by ac_rfl
  have twice : 2*(r*p*q) = p*(2*r*q) := by ac_rfl
  have cp : 2*(r*p*q)<p^3 := by
    rw [twice,Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos]
    exact cube
  have cq : 2*(r*p*q)<q^3 := cp.trans (Nat.pow_lt_pow_left pq (by decide))
  apply Finset.mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨lo,hi⟩, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeP, ⟨r*q,mP⟩,Nat.ne_of_gt mpos⟩,big,cp,?_⟩,
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeQ,⟨r*p,mQ⟩,Nat.ne_of_gt mpos⟩,big.trans pq,cq,?_⟩⟩
  · rwa [mP,Nat.mul_div_cancel_left _ primeP.pos]
  · rwa [mQ,Nat.mul_div_cancel_left _ primeQ.pos]

theorem pair_column {a b p q : ℕ} (ha : 0<a) (primeP : p.Prime) (primeQ : q.Prime)
    (big : 34<p) (pq : p<q) :
    (pairNumbers a b p q).card = (pairCofactors a b p q).card := by
  symm
  apply Finset.card_bij (fun r _ => r*p*q)
  · exact fun _ found => pair_at_cofactor ha primeP primeQ big pq found
  · intro r _ s _ equal
    exact Nat.eq_of_mul_eq_mul_right primeP.pos (Nat.eq_of_mul_eq_mul_right primeQ.pos equal)
  · intro m found
    obtain ⟨interval,hp,hq⟩ := Finset.mem_filter.mp found
    obtain ⟨lo,hi⟩ := mem_Ico.mp interval
    have cop := (Nat.coprime_primes primeP primeQ).mpr (Nat.ne_of_lt pq)
    have divP := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    have divQ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
    obtain ⟨r,fac⟩ := cop.mul_dvd_of_dvd_of_dvd divP divQ
    have repr : m=r*p*q := by rw [fac]; ac_rfl
    have cube := (Finset.mem_filter.mp hp).2.2.1
    rw [show 2*m=p*(2*r*q) by rw [repr]; ac_rfl,
      Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos] at cube
    refine ⟨r,Finset.mem_filter.mpr ⟨(mem_cofactorRange primeP.pos primeQ.pos).mpr
      ⟨repr ▸ lo,repr ▸ hi,cube⟩,?_,?_⟩,repr.symm⟩
    · have digit := (Finset.mem_filter.mp hp).2.2.2
      rwa [show m=p*(r*q) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeP.pos] at digit
    · have digit := (Finset.mem_filter.mp hq).2.2.2
      rwa [show m=q*(r*p) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeQ.pos] at digit

/-- Exact two-dimensional rotation formula for the full factorial moment. -/
theorem second_moment_by_cofactors (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) =
      ∑ x ∈ primePairs b, (pairCofactors a b x.1 x.2).card := by
  rw [second_moment_by_pairs]
  apply sum_congr rfl
  intro x found
  obtain ⟨both,order⟩ := Finset.mem_filter.mp found
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  obtain ⟨_,primeP,big⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,primeQ,_⟩ := Finset.mem_filter.mp hq
  exact pair_column ha primeP primeQ big order

theorem large_prime_automatic {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2)
    (hr : r∈cofactorRange a b p q) : 2*((r*p)%q)<q := by
  obtain ⟨_,bound,_⟩ := (mem_cofactorRange hp hq).mp hr
  have twice := (Nat.mul_lt_mul_left (show 0<2 by decide)).mpr bound
  have prod : (2*(r*p))*q < q*q := by
    rw [Nat.mul_assoc 2 (r*p) q,← Nat.pow_two]
    exact twice.trans_le high
  have small := (Nat.mul_lt_mul_right hq).mp prod
  rw [Nat.mod_eq_of_lt (show r*p<q by omega)]
  exact small

private def singleCofactors (a b p q : ℕ) : Finset ℕ :=
  (cofactorRange a b p q).filter (fun r => 2*((r*q)%p)<p)

theorem high_column {a b p q : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2) :
    pairCofactors a b p q = singleCofactors a b p q := by
  apply Finset.ext
  intro r
  constructor
  · intro hit
    obtain ⟨interval,digit,_⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit⟩
  · intro hit
    obtain ⟨interval,digit⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit,large_prime_automatic hp hq high interval⟩

private theorem cofactor_support {a b p q r : ℕ} (ha : 0<a) (hp : 0<p) (hq : 0<q)
    (hr : r ∈ cofactorRange a b p q) : 2*a<p^3 ∧ p*q<b := by
  obtain ⟨lo,hi,cube⟩ := (mem_cofactorRange hp hq).mp hr
  have rp : 0<r := by
    cases r with
    | zero => simp_all
    | succ r => omega
  constructor
  · apply (Nat.mul_le_mul_left 2 lo).trans_lt
    rw [show 2*(r*p*q)=p*(2*r*q) by ac_rfl,Nat.pow_succ',Nat.mul_lt_mul_left hp]
    exact cube
  · rw [Nat.mul_assoc] at hi
    exact (Nat.le_mul_of_pos_left (p*q) rp).trans_lt hi

private def supportedPairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  (primePairs b).filter (fun x => 2*a<x.1^3 ∧ x.1*x.2<b)

private def lowerPairTotal (a b : ℕ) : ℕ :=
  ∑ x ∈ (supportedPairs a b).filter (fun x => x.2^2<2*b), (pairCofactors a b x.1 x.2).card

private def upperPairTotal (a b : ℕ) : ℕ :=
  ∑ x ∈ (supportedPairs a b).filter (fun x => 2*b≤x.2^2), (singleCofactors a b x.1 x.2).card

/-- In the upper square-root band only one rotation survives. Both bands are
restricted to the finite prime-pair support forced by the product and cube. -/
theorem second_moment_bands (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (momentFaults m).card.choose 2) = lowerPairTotal a b + upperPairTotal a b := by
  rw [second_moment_by_cofactors a b ha]
  have trim : (∑ x ∈ primePairs b, (pairCofactors a b x.1 x.2).card) =
      ∑ x ∈ supportedPairs a b, (pairCofactors a b x.1 x.2).card := by
    rw [supportedPairs,sum_filter]
    apply sum_congr rfl
    intro x hx
    obtain ⟨both,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    split
    · rfl
    · rename_i outside
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hit
      exact outside (cofactor_support ha (mem_filter.mp hp).2.1.pos
        (mem_filter.mp hq).2.1.pos (mem_filter.mp hit).1)
  rw [trim,lowerPairTotal,upperPairTotal,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨pair,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨both,_⟩ := Finset.mem_filter.mp pair
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  by_cases high : 2*b≤x.2^2
  · simp [high,Nat.not_lt.mpr high,high_column (a:=a) (mem_filter.mp hp).2.1.pos
      (mem_filter.mp hq).2.1.pos high]
  · simp [high,Nat.lt_of_not_ge high]

end DyadicPair396

namespace DyadicPair396
open Finset PairMomentBase396 Filter Real
open scoped Topology

private def possibleFirst (a b : ℕ) : Finset ℕ :=
  (momentPrimes b).filter (fun p => 2*a<p^3 ∧ p≤b/p)

private theorem first_of_supported {a b : ℕ} {x : ℕ × ℕ} (hx : x∈supportedPairs a b) :
    x.1∈possibleFirst a b ∧ x.2∈Nat.primesLE (b/x.1) := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp hx
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  have pp := (mem_filter.mp hp).2.1
  have qp := (mem_filter.mp hq).2.1
  have qsmall : x.2≤b/x.1 := (Nat.le_div_iff_mul_le pp.pos).mpr
    (by rw [Nat.mul_comm]; exact prod.le)
  exact ⟨mem_filter.mpr ⟨hp,cube,order.le.trans qsmall⟩,Nat.mem_primesLE.mpr ⟨qsmall,qp⟩⟩

theorem support_count_by_first (a b : ℕ) :
    (supportedPairs a b).card ≤ ∑ p ∈ possibleFirst a b, (b/p).primeCounting := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=possibleFirst a b)
    (fun _ hx => (first_of_supported hx).1)]
  apply sum_le_sum
  intro p _
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact eq ▸ (first_of_supported mem).2
  · intro x hx y hy same
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) same

private theorem max_three {a b m : ℕ} (scale : b≤4*a) (hm : 0 < m) (hm' : m≤b) :
    ((possibleFirst a b).filter (fun p=> p∣m)).card ≤ 3 := by
  let F := (possibleFirst a b).filter (fun p=>p∣m)
  by_contra! fail
  have four : 4≤F.card := fail
  have ne : F.Nonempty := card_pos.mp (by omega)
  let q := F.min' ne
  have hq : q∈F := min'_mem F ne
  obtain ⟨first,_⟩ := mem_filter.mp hq
  obtain ⟨prime,cube,_⟩ := mem_filter.mp first
  obtain ⟨_,qp,big⟩ := mem_filter.mp prime
  have sub : F⊆m.primeFactors := by
    intro p hp
    obtain ⟨firstp,dvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp firstp).1).2.1,
      dvd,Nat.ne_of_gt hm⟩
  have div : (∏ p∈F,p)∣m := (prod_dvd_prod_of_subset F m.primeFactors id sub).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏ p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _)
      (fun p hp => min'_le F p hp)
  have fourth := ((Nat.pow_le_pow_right qp.pos four).trans lower).trans (Nat.le_of_dvd hm div)
  have cmp : 2*q^3 ≤ q^4 := by
    calc
      2*q^3 ≤ q*q^3 := Nat.mul_le_mul_right _ (show 2≤q by omega)
      _ = q^4 := Nat.pow_succ'.symm
  omega

/-- Counting multiples by integer instead of by prime bounds the total of the
individual cofactor populations, without a prime reciprocal asymptotic. -/
theorem sum_populations_le {a b : ℕ} (scale : b≤4*a) :
    (∑ p ∈ possibleFirst a b, b/p) ≤ 3*b := by
  calc
    _ = ∑ p ∈ possibleFirst a b, ∑ i ∈ range b, if p∣i+1 then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← Nat.card_multiples b p,card_filter]
    _ = ∑ i ∈ range b, ∑ p ∈ possibleFirst a b, if p∣i+1 then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ range b, 3 := by
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      exact max_three scale (Nat.zero_lt_succ i) (mem_range.mp hi)
    _ = 3*b := by simp [Nat.mul_comm]

private theorem eventually_small_primeCounting (e : ℝ) (he : 0<e) :
    ∀ᶠ t : ℕ in atTop, ((t.primeCounting : ℕ) : ℝ) ≤ e*t := by
  let C : ℝ := log 4 + 1
  have hnat : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have size := hnat.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have logsize := (tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop (C/e))
  filter_upwards [size,logsize,eventually_ge_atTop 2] with t bound far large
  change C/e ≤ log (t:ℝ) at far
  have hlog : 0<log (t:ℝ) := log_pos (by exact_mod_cast (show 1<t by omega))
  have far' : C ≤ e*log (t:ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ he).mp far
  change (⌊(t:ℝ)⌋₊.primeCounting:ℝ) ≤ C*t/log t at bound
  rw [Nat.floor_natCast] at bound
  apply bound.trans
  apply (div_le_iff₀ hlog).mpr
  calc
    C*(t:ℝ) ≤ (e*log t)*t := mul_le_mul_of_nonneg_right far' (by positivity)
    _ = (e*t)*log t := by ring

/-- Endpoint rounding costs at most one unit per supported prime pair. The
number of all such pairs, divided by the dyadic length, tends to zero. -/
theorem support_density_zero :
    Tendsto (fun k : ℕ => ((supportedPairs (2^k-17) (2*2^k)).card:ℝ)/(2:ℝ)^k)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let d := e/7
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_small_primeCounting d hd)
  have hn : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hn.eventually (eventually_ge_atTop (T^3+34))] with k hk
  change T^3+34≤2^k at hk
  let a := 2^k-17
  let b := 2*2^k
  have scale : b≤4*a := by dsimp [a,b]; omega
  have enough : T^3≤2*a := by dsimp [a]; omega
  have term (p : ℕ) (hp : p∈possibleFirst a b) : ((b/p).primeCounting:ℝ) ≤ d*(b/p:ℕ) := by
    obtain ⟨_,cube,lim⟩ := mem_filter.mp hp
    have large : T≤p := by
      by_contra! small
      have := Nat.pow_le_pow_left small.le 3
      omega
    exact hT _ (large.trans lim)
  have sumBound : ((supportedPairs a b).card:ℝ) ≤ d*(3*b) := by
    calc
      _ ≤ ((∑ p ∈ possibleFirst a b, (b/p).primeCounting : ℕ):ℝ) := by
        exact_mod_cast support_count_by_first a b
      _ = ∑ p ∈ possibleFirst a b, ((b/p).primeCounting : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ possibleFirst a b, d*(b/p:ℕ) := sum_le_sum term
      _ = d*↑(∑ p ∈ possibleFirst a b,b/p : ℕ) := by push_cast; exact (mul_sum ..).symm
      _ ≤ d*(3*b) := mul_le_mul_of_nonneg_left (by exact_mod_cast sum_populations_le scale) hd.le
  have hnpos : 0<(2:ℝ)^k := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hnpos).mpr
  change ((supportedPairs a b).card:ℝ) < e*2^k
  apply sumBound.trans_lt
  dsimp [d,b]
  push_cast
  nlinarith

end DyadicPair396

namespace DyadicPair396
open Finset PairMomentBase396 Filter
open scoped Topology

private theorem quotient_error {d : ℕ} (hd : 0<d) (x : ℕ) :
    (x:ℝ)/d ≤ quotientEnd d x ∧ (quotientEnd d x:ℝ) ≤ x/d+1 := by
  have rates : x≤quotientEnd d x*d ∧ quotientEnd d x*d≤x+d := by
    cases x with
    | zero => simp [quotientEnd]
    | succ x =>
      change x+1≤(x/d+1)*d ∧ (x/d+1)*d≤x+1+d
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/d) d]
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      omega
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast rates.1)
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne']
    exact_mod_cast rates.2

/-- Real interval length before rounding the two endpoints to integers. -/
private noncomputable def continuousLength (a b p q : ℕ) : ℝ :=
  max 0 (min ((b:ℝ)/(p*q:ℕ)) ((p^2:ℕ)/(2*q:ℕ)) - (a:ℝ)/(p*q:ℕ))

theorem length_error {a b p q : ℕ} (hp : 0<p) (hq : 0<q) :
    |((cofactorRange a b p q).card:ℝ)-continuousLength a b p q|≤1 := by
  let d := p*q
  let e := 2*q
  let L := quotientEnd d a
  let U := min (quotientEnd d b) (quotientEnd e (p^2))
  let l : ℝ := (a:ℝ)/d
  let u : ℝ := min ((b:ℝ)/d) ((p^2:ℕ)/e)
  have hd := Nat.mul_pos hp hq
  have he := Nat.mul_pos (show 0<2 by decide) hq
  obtain ⟨ll,lu⟩ := quotient_error hd a
  obtain ⟨ba,bb⟩ := quotient_error hd b
  obtain ⟨pa,pb⟩ := quotient_error he (p^2)
  change l≤(L:ℝ) at ll
  change (L:ℝ)≤l+1 at lu
  have ul : u≤(U:ℝ) := by
    dsimp [U,u]
    exact_mod_cast min_le_min ba pa
  have uu : (U:ℝ)≤u+1 := by
    dsimp [U,u]
    rw [Nat.cast_min,←min_add_add_right]
    exact min_le_min bb pb
  rw [cofactorRange,Nat.card_Ico]
  change |((U-L:ℕ):ℝ)-max 0 (u-l)|≤1
  rw [abs_le]
  by_cases valid : L≤U
  · rw [Nat.cast_sub valid]
    have vle : (L:ℝ)≤U := by exact_mod_cast valid
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    have vle : (U:ℝ)≤L := by exact_mod_cast (show U≤L by omega)
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      norm_num

private noncomputable def localWeight (b q : ℕ) : ℝ := if q^2<2*b then 1/4 else 1/2

private noncomputable def latticeWeight (a b : ℕ) : ℝ :=
  ∑ x ∈ supportedPairs a b, localWeight b x.2 * (cofactorRange a b x.1 x.2).card

private noncomputable def primeWeight (a b : ℕ) : ℝ :=
  ∑ x ∈ supportedPairs a b, localWeight b x.2 * continuousLength a b x.1 x.2

theorem total_length_error (a b : ℕ) :
    |latticeWeight a b - primeWeight a b| ≤ (supportedPairs a b).card := by
  rw [latticeWeight,primeWeight,←sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ supportedPairs a b, |localWeight b x.2*(cofactorRange a b x.1 x.2).card -
          localWeight b x.2*continuousLength a b x.1 x.2| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ supportedPairs a b, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨pair,_⟩ := mem_filter.mp hx
      obtain ⟨both,_⟩ := mem_filter.mp pair
      obtain ⟨hp,hq⟩ := mem_product.mp both
      have err := length_error (a:=a) (b:=b) (mem_filter.mp hp).2.1.pos (mem_filter.mp hq).2.1.pos
      rw [←mul_sub,abs_mul]
      have bounds : 0≤localWeight b x.2 ∧ localWeight b x.2≤1 := by
        unfold localWeight
        split <;> norm_num
      rw [abs_of_nonneg bounds.1]
      exact (mul_le_mul_of_nonneg_left err bounds.1).trans (by simpa using bounds.2)
    _ = _ := by simp

theorem weight_error_density_zero :
    Tendsto (fun k : ℕ => (latticeWeight (2^k-17) (2*2^k) -
      primeWeight (2^k-17) (2*2^k))/(2:ℝ)^k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(Metric.tendsto_nhds.mp support_density_zero) e he] with k bound
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at bound
  exact ((div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^k)).mpr
    (total_length_error _ _)).trans_lt bound

end DyadicPair396

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset Filter Topology DyadicPair396

/-- The purely geometric prime sum, with real interval lengths and no
congruence conditions, converges to the two exponent-polygon integrals. -/
def H1 : Prop :=
  let P (b : ℕ) := (range b).filter (fun p => p.Prime ∧ 34<p)
  let S (a b : ℕ) := (((P b).product (P b)).filter (fun x => x.1<x.2)).filter
    (fun x => 2*a<x.1^3 ∧ x.1*x.2<b)
  let w (b q : ℕ) : ℝ := if q^2<2*b then 1/4 else 1/2
  let len (a b p q : ℕ) : ℝ :=
    max 0 (min ((b:ℝ)/(p*q:ℕ)) ((p^2:ℕ)/(2*q:ℕ)) - (a:ℝ)/(p*q:ℕ))
  Tendsto (fun k : ℕ =>
    let a := 2^k-17
    let b := 2*2^k
    (∑ x ∈ S a b, w b x.2 * len a b x.1 x.2)/(2:ℝ)^k) atTop
    (𝓝 (Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ), Real.log (3*(1-v))/v)/2))

/-- The weighted discrepancy of the two rotations vanishes. Above the
square-root boundary only the first rotation remains. -/
def H2 : Prop :=
  let P (b : ℕ) := (range b).filter (fun p => p.Prime ∧ 34<p)
  let S (a b : ℕ) := (((P b).product (P b)).filter (fun x => x.1<x.2)).filter
    (fun x => 2*a<x.1^3 ∧ x.1*x.2<b)
  let Q (d x : ℕ) := match x with | 0 => 0 | t+1 => t/d+1
  let R (a b p q : ℕ) := Ico (Q (p*q) a) (min (Q (p*q) b) (Q (2*q) (p^2)))
  let w (b q : ℕ) : ℝ := if q^2<2*b then 1/4 else 1/2
  Tendsto (fun k : ℕ =>
    let a := 2^k-17
    let b := 2*2^k
    let low := ∑ x ∈ (S a b).filter (fun x => x.2^2<2*b),
      ((R a b x.1 x.2).filter (fun r => 2*((r*x.2)%x.1)<x.1 ∧ 2*((r*x.1)%x.2)<x.2)).card
    let high := ∑ x ∈ (S a b).filter (fun x => 2*b≤x.2^2),
      ((R a b x.1 x.2).filter (fun r => 2*((r*x.2)%x.1)<x.1)).card
    ((low:ℝ)+(high:ℝ) - ∑ x ∈ S a b, w b x.2 * (R a b x.1 x.2).card)/(2:ℝ)^k)
    atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro prime discrepancy
  let c := Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ), Real.log (3*(1-v))/v)/2
  change Tendsto (fun k : ℕ => primeWeight (2^k-17) (2*2^k)/(2:ℝ)^k) atTop (𝓝 c) at prime
  change Tendsto (fun k : ℕ =>
    (((lowerPairTotal (2^k-17) (2*2^k):ℕ):ℝ) + (upperPairTotal (2^k-17) (2*2^k):ℝ) -
      latticeWeight (2^k-17) (2*2^k))/(2:ℝ)^k) atTop (𝓝 0) at discrepancy
  refine ⟨c,?_⟩
  have all := discrepancy.add (weight_error_density_zero.add prime)
  rw [zero_add,zero_add] at all
  apply all.congr'
  filter_upwards [eventually_ge_atTop 5] with k hk
  have h : 17<2^k := (by decide : 17<(2:ℕ)^5).trans_le (Nat.pow_le_pow_right (by decide) hk)
  change _ = ((∑ m ∈ Ico (2^k-17) (2*2^k), (PairMomentBase396.momentFaults m).card.choose 2 : ℕ):ℝ)/(2:ℝ)^k
  rw [second_moment_bands _ _ (by omega),Nat.cast_add]
  ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
