import OMAStatements.S_oeis_a066435
import Mathlib

/-!
The divisor-sum comparison uses disjoint sets of small divisors and scaled
small divisors of the even term. This gives strict lower bounds on the
abundancy of the odd term. Together with prime-power upper bounds it limits
all remaining cases with at most three odd prime factors.
Credit @parton69 (Codex, gpt-6), @jarrettbranch for the formal statement,
@thehalvo for the divisor-pair argument in note #552729, and T. D. Noe and
Donovan Johnson for the earlier numerical work recorded by OEIS.
-/

namespace SumOfDivisorsShifts

open ArithmeticFunction Finset

private def supportedShifts : Finset ℕ := {3,9,15,21}

private def lowerDivisors : Finset ℕ := {2,6,12,18,30,42,54}

private theorem factorBound (d x : ℕ) (hd : 0<d) (hx : d*d<x) (dvd : d ∣ x) :
    sigma 1 d * (x/d+1) ≤ sigma 1 x := by
  obtain ⟨q,rfl⟩ := dvd
  rw [Nat.mul_div_cancel_left _ hd]
  have hq : d<q := by
    by_contra! h
    exact (not_le_of_gt hx) (Nat.mul_le_mul_left d h)
  have hqpos : 0<q := by omega
  have prodPos := Nat.mul_pos hd hqpos
  let F : ℕ ↪ ℕ := ⟨fun a => q*a, fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h⟩
  have map_mem : ∀ a ∈ d.divisors.map F, a ∈ (d*q).divisors := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    change q*b ∈ (d*q).divisors
    rw [Nat.mem_divisors]
    refine ⟨?_,prodPos.ne'⟩
    exact mul_comm q d ▸ Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hb)
  have disj : Disjoint d.divisors (d.divisors.map F) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hbd,rfl⟩ := Finset.mem_map.mp hb
    change q*b ∈ d.divisors at ha
    have low : q≤q*b := Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hbd)
    have high := Nat.divisor_le ha
    omega
  have subset : d.divisors ∪ d.divisors.map F ⊆ (d*q).divisors := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans (dvd_mul_right _ _),prodPos.ne'⟩
    · exact map_mem a h
  have inequality := sum_le_sum_of_subset_of_nonneg (f:=id) subset (fun _ _ _ => Nat.zero_le _)
  rw [sum_union disj,sum_map] at inequality
  simp only [id_eq] at inequality
  change (∑ a ∈ d.divisors, a)+(∑ a ∈ d.divisors, q*a)≤∑ a ∈ (d*q).divisors,a at inequality
  rw [←mul_sum] at inequality
  rw [sigma_one_apply,sigma_one_apply]
  rw [Nat.mul_comm _ (q+1),add_mul,one_mul,add_comm]
  exact inequality

private def hasOffsets (n e o : ℕ) : Prop :=
  (e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
  (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n)

private theorem shiftPos {n : ℕ} (hn : n∈supportedShifts) : 0<n := by
  simp [supportedShifts] at hn
  omega

private theorem constants {n D : ℕ} (hn : n∈supportedShifts) (hD : D∈lowerDivisors) :
    D*sigma 1 n+D*sigma 1 D > n*sigma 1 D ∧
    (D+n)*sigma 1 D > D*sigma 1 n := by
  simp [supportedShifts] at hn
  simp [lowerDivisors] at hD
  rcases hn with rfl | rfl | rfl | rfl <;>
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem lowerRatio {n e o D : ℕ} (hn : n∈supportedShifts) (hD : D∈lowerDivisors)
    (h : hasOffsets n e o) (he : D*D<e) (dvd : D∣e) :
    sigma 1 D*o < D*sigma 1 o := by
  have dpos : 0<D := by simp [lowerDivisors] at hD; omega
  have b := Nat.mul_le_mul_left D (factorBound D e dpos he dvd)
  rw [show D*(sigma 1 D*(e/D+1))=sigma 1 D*(D*(e/D)+D) by ring,
    Nat.mul_div_cancel' dvd] at b
  obtain ⟨c1,c2⟩ := constants hn hD
  rcases h with ⟨heq,hs⟩ | ⟨heq,hs⟩
  · rw [hs, heq] at b
    have exh : sigma 1 D*((o+n)+D)=sigma 1 D*o+(D+n)*sigma 1 D := by ring
    rw [exh,Nat.mul_add] at b
    omega
  · rw [hs,heq,mul_add,mul_add]
    have exh : sigma 1 D*(e+D)=sigma 1 D*e+D*sigma 1 D := by ring
    rw [exh] at b
    have hcm : sigma 1 D*n=n*sigma 1 D := mul_comm ..
    omega

private def factorLimit (p : ℕ) : ℚ := (p:ℚ)/(p-1)

private theorem limitMono {p q : ℕ} (hp : 1<p) (hpq : p≤q) : factorLimit q≤factorLimit p := by
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  rw [factorLimit,factorLimit,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem limitNonnegative {p : ℕ} : 0≤factorLimit p := by
  by_cases hp : 1<p
  · unfold factorLimit
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hp.le))
  · have : p=0 ∨ p=1 := by omega
    rcases this with rfl | rfl <;> norm_num [factorLimit]

private theorem sigmaPowFormula {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sigma 1 (p^a):ℚ)*((p:ℚ)-1)=(p:ℚ)^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul _ _

private theorem upperRatio (o : ℕ) (ho : 0<o) :
    (sigma 1 o:ℚ)/(o:ℚ)≤∏ p∈o.primeFactors,factorLimit p := by
  conv_lhs => rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) ho.ne']
  simp only [mul_one,Nat.cast_prod]
  have factor := Nat.prod_primeFactors_pow_factorization ho.ne'
  have ofactor : (∏ p∈o.primeFactors,(p:ℚ)^o.factorization p) = (o:ℚ) := by exact_mod_cast factor.symm
  rw [←ofactor,←prod_div_distrib]
  apply prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have pd : (0:ℚ)<p := by exact_mod_cast prime.pos
    have pg : (1:ℚ)<p := by exact_mod_cast prime.one_lt
    rw [factorLimit,div_le_div_iff₀ (pow_pos pd _) (by linarith)]
    have f := sigmaPowFormula prime (o.factorization p)
    rw [sigma_one_apply_prime_pow prime,pow_succ] at f
    push_cast at f
    push_cast
    linarith only [f]

private def fastSigma (n : ℕ) : ℕ :=
  ∑ a∈Finset.Icc 1 n.sqrt, if n%a=0 then a+(if a<n/a then n/a else 0) else 0

private theorem fastSigmaEq (n : ℕ) (hn : 0<n) : fastSigma n=sigma 1 n := by
  classical
  let S := n.divisors.filter (fun a => a≤n.sqrt)
  let T := n.divisors.filter (fun a => ¬ a≤n.sqrt)
  let U := S.filter (fun a => a<n/a)
  have hS : S=(Finset.Icc 1 n.sqrt).filter (fun a => n%a=0) := by
    ext a
    simp only [S,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    rw [←Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1.1 hn,h2⟩,h1.1⟩
    · rintro ⟨⟨_,h2⟩,h1⟩
      exact ⟨⟨h1,hn.ne'⟩,h2⟩
  have back {a : ℕ} (h : a∈n.divisors) : n/(n/a)=a := by
    have ha := Nat.pos_of_mem_divisors h
    have qa : 0<n/a := Nat.div_pos (Nat.divisor_le h) ha
    exact Nat.div_eq_of_eq_mul_right qa (by simpa [mul_comm] using (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h)).symm)
  have paired : (∑ a∈U,n/a)=∑ b∈T,b := by
    refine Finset.sum_bij (fun a _ => n/a) ?_ ?_ ?_ (by simp)
    · intro a ha
      obtain ⟨mem,strict⟩ := Finset.mem_filter.mp ha
      obtain ⟨d,low⟩ := Finset.mem_filter.mp mem
      have div := Nat.dvd_of_mem_divisors d
      have af := Nat.div_mul_cancel div
      have big : n<(n/a)*(n/a) := by
        have m := Nat.mul_lt_mul_of_pos_left strict (show 0<n/a by omega)
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd div,hn.ne'⟩,
        Nat.not_le.mpr (Nat.sqrt_lt.mpr big)⟩
    · intro a ha b hb hEq
      have ma : a∈n.divisors := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have mb : b∈n.divisors := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      simpa only [back ma,back mb] using congrArg (fun x => n/x) hEq
    · intro b hb
      obtain ⟨hd,high⟩ := Finset.mem_filter.mp hb
      have div := Nat.dvd_of_mem_divisors hd
      have bv := Nat.div_mul_cancel div
      have bp := Nat.pos_of_mem_divisors hd
      have tiny : n/b<b := by
        have hb2 := Nat.sqrt_lt.mp (Nat.lt_of_not_ge high)
        by_contra! contrary
        have m := Nat.mul_le_mul_right b contrary
        omega
      have hi : n/b≤n.sqrt := by
        apply Nat.le_sqrt.mpr
        exact (Nat.mul_le_mul_left (n/b) tiny.le).trans_eq bv
      refine ⟨n/b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,hi⟩,?_⟩,back hd⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd div,hn.ne'⟩
      · simpa only [back hd] using tiny
  rw [fastSigma,←Finset.sum_filter,←hS,Finset.sum_add_distrib,←Finset.sum_filter]
  change (∑ a∈S,a)+(∑ a∈U,n/a)=sigma 1 n
  rw [paired,sigma_one_apply]
  exact Finset.sum_filter_add_sum_filter_not (s:=n.divisors) (fun a : ℕ => a≤n.sqrt) (fun a : ℕ => a)

private def shifts : List ℕ := [3,9,15,21]

private def checkWindow (lo len : ℕ) : Bool :=
  shifts.all fun n => (List.range' lo len).all fun k =>
    decide (fastSigma (n+k) ≠ fastSigma n+fastSigma k)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window0 : checkWindow 1 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window1 : checkWindow 251 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window2 : checkWindow 501 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window3 : checkWindow 751 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window4 : checkWindow 1001 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window5 : checkWindow 1251 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window6 : checkWindow 1501 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window7 : checkWindow 1751 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window8 : checkWindow 2001 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window9 : checkWindow 2251 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window10 : checkWindow 2501 250=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window11 : checkWindow 2751 250=true := by decide +kernel

private theorem windowSound {lo len : ℕ} (cert : checkWindow lo len=true)
    {n k : ℕ} (hn : n∈shifts) (loK : lo≤k) (hiK : k<lo+len) (n0 : 0<n) (k0 : 0<k) :
    sigma 1 (n+k) ≠ sigma 1 n+sigma 1 k := by
  have h1 := List.all_eq_true.mp cert n hn
  have h2 := List.all_eq_true.mp h1 k (List.mem_range'_1.mpr ⟨loK,hiK⟩)
  exact (fastSigmaEq (n+k) (by omega)) ▸ (fastSigmaEq n n0) ▸ (fastSigmaEq k k0) ▸ of_decide_eq_true h2

private theorem smallWindow {n k : ℕ} (hn : n∈shifts) (k0 : 0<k) (kb : k≤3000) :
    sigma 1 (n+k) ≠ sigma 1 n+sigma 1 k := by
  have n0 : 0<n := by simp [shifts] at hn; omega
  let j := (k-1)/250
  have j11 : j≤11 := by dsimp [j]; omega
  have lo : 250*j+1≤k := by dsimp [j]; omega
  have hi : k<250*(j+1)+1 := by dsimp [j]; omega
  interval_cases j
  · exact windowSound window0 hn (by omega) (by omega) n0 k0
  · exact windowSound window1 hn (by omega) (by omega) n0 k0
  · exact windowSound window2 hn (by omega) (by omega) n0 k0
  · exact windowSound window3 hn (by omega) (by omega) n0 k0
  · exact windowSound window4 hn (by omega) (by omega) n0 k0
  · exact windowSound window5 hn (by omega) (by omega) n0 k0
  · exact windowSound window6 hn (by omega) (by omega) n0 k0
  · exact windowSound window7 hn (by omega) (by omega) n0 k0
  · exact windowSound window8 hn (by omega) (by omega) n0 k0
  · exact windowSound window9 hn (by omega) (by omega) n0 k0
  · exact windowSound window10 hn (by omega) (by omega) n0 k0
  · exact windowSound window11 hn (by omega) (by omega) n0 k0

private def ratio (o : ℕ) : ℚ := (sigma 1 o:ℚ)/(o:ℚ)

private theorem threeSupport {S : Finset ℕ} (hs : S.card=3) :
    ∃ p q r : ℕ, p<q ∧ q<r ∧ S={p,q,r} := by
  obtain ⟨p,q,r,eq⟩ := List.length_eq_three.mp (by simpa using hs : (S.sort).length=3)
  have order := S.sortedLT_sort
  rw [eq] at order
  have hsort := Finset.sort_toFinset S (·≤·)
  rw [eq] at hsort
  have hpair := order.pairwise
  simp at hpair
  exact ⟨p,q,r,by grind,by grind,by simpa using hsort.symm⟩

private theorem twoSupport {S : Finset ℕ} (hs : S.card=2) :
    ∃ p q : ℕ, p<q ∧ S={p,q} := by
  obtain ⟨p,q,eq⟩ := List.length_eq_two.mp (by simpa using hs : (S.sort).length=2)
  have order := S.sortedLT_sort
  have hsort := Finset.sort_toFinset S (·≤·)
  rw [eq] at order hsort
  exact ⟨p,q,by simpa using order.pairwise,by simpa using hsort.symm⟩

private theorem primeJump {p : ℕ} (hp : p.Prime) :
    (3<p → 5≤p) ∧ (5<p → 7≤p) ∧ (7<p → 11≤p) ∧ (13<p → 17≤p) := by
  have screen : ∀ a : Fin 17, a.val.Prime → a.val ∈ ({2,3,5,7,11,13} : Finset ℕ) := by decide +kernel
  constructor
  · intro h; by_contra! hh; have h := screen ⟨p,by omega⟩ hp; simp at h; omega
  constructor
  · intro h; by_contra! hh; have h := screen ⟨p,by omega⟩ hp; simp at h; omega
  constructor
  · intro h; by_contra! hh; have h := screen ⟨p,by omega⟩ hp; simp at h; omega
  · intro h; by_contra! hh; have h := screen ⟨p,by omega⟩ hp; simp at h; omega

private theorem oddPrimeLower {o p : ℕ} (odd : o%2=1) (hm : p∈o.primeFactors) : 3≤p := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  by_contra! lt3
  have two : p=2 := by have := hp.two_le; omega
  rw [two,Nat.dvd_iff_mod_eq_zero,odd] at hd
  omega

private theorem ratioOddThree {o : ℕ} (op : 0<o) (ho : o%2=1) (card : o.primeFactors.card≤3) :
    ratio o ≤ 35/16 := by
  have upper := upperRatio o op
  change ratio o≤_ at upper
  interval_cases count : o.primeFactors.card
  · rw [Finset.card_eq_zero.mp count,prod_empty] at upper
    linarith
  · obtain ⟨p,rel⟩ := Finset.card_eq_one.mp count
    have low := oddPrimeLower ho (show p∈o.primeFactors by simp [rel])
    have lev := limitMono (by decide : 1<3) low
    rw [rel,prod_singleton] at upper
    exact upper.trans (lev.trans (by norm_num [factorLimit]))
  · obtain ⟨p,q,order,rel⟩ := twoSupport count
    have pm : p∈o.primeFactors := by simp [rel]
    have qm : q∈o.primeFactors := by simp [rel]
    have low := oddPrimeLower ho pm
    have lowq := (primeJump (Nat.prime_of_mem_primeFactors qm)).1 (by omega)
    have lev := mul_le_mul (limitMono (by decide : 1<3) low) (limitMono (by decide : 1<5) lowq)
      limitNonnegative (by norm_num [factorLimit])
    simp [rel,order.ne] at upper
    exact upper.trans (lev.trans (by norm_num [factorLimit]))
  · obtain ⟨p,q,r,pq,qr,rel⟩ := threeSupport count
    have pm : p∈o.primeFactors := by simp [rel]
    have qm : q∈o.primeFactors := by simp [rel]
    have rm : r∈o.primeFactors := by simp [rel]
    have lowp := oddPrimeLower ho pm
    have lowq := (primeJump (Nat.prime_of_mem_primeFactors qm)).1 (by omega)
    have lowr := (primeJump (Nat.prime_of_mem_primeFactors rm)).2.1 (by omega)
    have lev1 := mul_le_mul (limitMono (by decide : 1<5) lowq) (limitMono (by decide : 1<7) lowr)
      limitNonnegative (by norm_num [factorLimit])
    have lev2 := mul_le_mul (limitMono (by decide : 1<3) lowp) lev1
      (mul_nonneg limitNonnegative limitNonnegative) (by norm_num [factorLimit])
    simp [rel,pq.ne,qr.ne,(pq.trans qr).ne] at upper
    exact upper.trans (lev2.trans (by norm_num [factorLimit]))

private theorem limitTwo {p q P Q : ℕ} (pP : P≤p) (qQ : Q≤q) (P1 : 1<P) (Q1 : 1<Q) :
    factorLimit p*factorLimit q≤factorLimit P*factorLimit Q :=
  mul_le_mul (limitMono P1 pP) (limitMono Q1 qQ) limitNonnegative limitNonnegative

private theorem limitThree {p q r P Q R : ℕ} (pP : P≤p) (qQ : Q≤q) (rR : R≤r)
    (P1 : 1<P) (Q1 : 1<Q) (R1 : 1<R) :
    factorLimit p*(factorLimit q*factorLimit r)≤factorLimit P*(factorLimit Q*factorLimit R) :=
  mul_le_mul (limitMono P1 pP) (limitTwo qQ rR Q1 R1)
    (mul_nonneg limitNonnegative limitNonnegative) limitNonnegative

private theorem smallNoThree {o : ℕ} (op : 0<o) (ho : o%2=1) (no3 : ¬ 3∣o) (big : 3/2 < ratio o) :
    3≤o.primeFactors.card := by
  by_contra! bound
  have upper := upperRatio o op
  change ratio o≤_ at upper
  have f5 : ∀ p∈o.primeFactors, 5≤p := by
    intro p hp
    have low := oddPrimeLower ho hp
    have n3 : p≠3 := fun eq => no3 (eq ▸ Nat.dvd_of_mem_primeFactors hp)
    exact (primeJump (Nat.prime_of_mem_primeFactors hp)).1 (by omega)
  interval_cases count : o.primeFactors.card
  · rw [Finset.card_eq_zero.mp count,prod_empty] at upper
    linarith
  · obtain ⟨p,rel⟩ := Finset.card_eq_one.mp count
    have low := f5 p (by simp [rel])
    rw [rel,prod_singleton] at upper
    have lev := upper.trans (limitMono (by decide : 1<5) low)
    norm_num [factorLimit] at lev
    linarith
  · obtain ⟨p,q,order,rel⟩ := twoSupport count
    have low := f5 p (by simp [rel])
    have primeq := Nat.prime_of_mem_primeFactors (show q∈o.primeFactors by simp [rel])
    have lowq := (primeJump primeq).2.1 (by omega)
    simp [rel,order.ne] at upper
    have lev := upper.trans (limitTwo low lowq (by decide : 1<5) (by decide : 1<7))
    norm_num [factorLimit] at lev
    linarith

private theorem abundantThree {o : ℕ} (op : 0<o) (ho : o%2=1) (div3 : 3∣o)
    (big : 2<ratio o) (card : o.primeFactors.card≤3) :
    ∃ r∈({7,11,13} : Finset ℕ), o.primeFactors={3,5,r} := by
  have upper := upperRatio o op
  change ratio o≤_ at upper
  have h3 : 3∈o.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,div3,op.ne'⟩
  have hpos := Finset.card_pos.mpr ⟨3,h3⟩
  interval_cases count : o.primeFactors.card
  · obtain ⟨p,rel⟩ := Finset.card_eq_one.mp count
    have low := oddPrimeLower ho (show p∈o.primeFactors by simp [rel])
    rw [rel,prod_singleton] at upper
    have lev := upper.trans (limitMono (by decide : 1<3) low)
    norm_num [factorLimit] at lev
    linarith
  · obtain ⟨p,q,order,rel⟩ := twoSupport count
    have pm : p∈o.primeFactors := by simp [rel]
    have qm : q∈o.primeFactors := by simp [rel]
    have low := oddPrimeLower ho pm
    have lowq := (primeJump (Nat.prime_of_mem_primeFactors qm)).1 (by omega)
    simp [rel,order.ne] at upper
    have lev := upper.trans (limitTwo low lowq (by decide : 1<3) (by decide : 1<5))
    norm_num [factorLimit] at lev
    linarith
  · obtain ⟨p,q,r,pq,qr,rel⟩ := threeSupport count
    have pm : p∈o.primeFactors := by simp [rel]
    have qm : q∈o.primeFactors := by simp [rel]
    have rm : r∈o.primeFactors := by simp [rel]
    have lowp := oddPrimeLower ho pm
    have first : p=3 := by rw [rel] at h3; simp at h3; omega
    subst p
    have primeq := Nat.prime_of_mem_primeFactors qm
    have primer := Nat.prime_of_mem_primeFactors rm
    have lowq := (primeJump primeq).1 pq
    have hprod : ratio o≤factorLimit 3*(factorLimit q*factorLimit r) := by
      simpa [rel,pq.ne,qr.ne,(pq.trans qr).ne] using upper
    have five : q=5 := by
      by_contra! h
      have q7 := (primeJump primeq).2.1 (by omega)
      have r11 := (primeJump primer).2.2.1 (by omega)
      have h := hprod.trans (limitThree (show 3≤3 by decide) q7 r11
        (by decide) (by decide) (by decide))
      norm_num [factorLimit] at h
      linarith
    subst q
    have rlt : r<17 := by
      by_contra! h
      have cap := hprod.trans (limitThree (show 3≤3 by decide) (show 5≤5 by decide) h
        (by decide) (by decide) (by decide))
      norm_num [factorLimit] at cap
      linarith
    have screen : ∀ a : Fin 17, a.val.Prime → 5<a.val → a.val∈({7,11,13}:Finset ℕ) := by decide +kernel
    exact ⟨r,screen ⟨r,rlt⟩ primer qr,rel⟩

private theorem sigmaResidueTwo {m : ℕ} (hm : m%3=2) : 3∣sigma 1 m := by
  have paired (d : ℕ) (hd : d∈m.divisors) : 3∣d+m/d := by
    have hprod := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have hmod : ((m/d)%3)*(d%3)%3=2 := by rw [←Nat.mul_mod,hprod,hm]
    have ha := Nat.mod_lt (m/d) (by decide : 0<3)
    have hb := Nat.mod_lt d (by decide : 0<3)
    interval_cases x : (m/d)%3 <;> interval_cases y : d%3 <;> simp_all <;> omega
  have hsum := Finset.dvd_sum paired
  have hdiv : (∑ d∈m.divisors, m/d)=∑ d∈m.divisors,d := Nat.sum_div_divisors m id
  rw [Finset.sum_add_distrib,hdiv] at hsum
  rw [sigma_one_apply]
  omega

private theorem oddSigmaPrimePow {p : ℕ} (hp : p.Prime) (odd : p%2=1) (a : ℕ) :
    sigma 1 (p^a)%2=(a+1)%2 := by
  rw [sigma_one_apply_prime_pow hp]
  suffices ∀ m : ℕ, (∑ i∈range m,p^i)%2=m%2 by exact this _
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,odd,one_pow]
    omega

private theorem oddSigmaSquare {o : ℕ} (op : 0<o) (odd : o%2=1) (sigOdd : Odd (sigma 1 o)) :
    ∃ s : ℕ, o=s^2 := by
  let f (p : ℕ) := o.factorization p
  have hprod : sigma 1 o = ∏ p∈o.primeFactors, sigma 1 (p^f p) := by
    have h := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) op.ne'
    rw [h]
    apply prod_congr rfl
    intro p hp
    simp [f,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  have factEven (p : ℕ) (hp : p∈o.primeFactors) : f p%2=0 := by
    have factor := Finset.dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hp
    rw [←hprod] at factor
    have oddp : p%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr odd).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have a := oddSigmaPrimePow (Nat.prime_of_mem_primeFactors hp) oddp (f p)
    have b := Nat.odd_iff.mp (sigOdd.of_dvd_nat factor)
    omega
  refine ⟨∏ p∈o.primeFactors, p^(f p/2),?_⟩
  rw [←Finset.prod_pow]
  calc
    o = ∏ p∈o.primeFactors,p^f p := Nat.prod_primeFactors_pow_factorization op.ne'
    _ = ∏ p∈o.primeFactors,(p^(f p/2))^2 := by
      apply prod_congr rfl
      intro p hp
      rw [←pow_mul,show f p/2*2=f p by have := factEven p hp; omega]

private theorem squareModEight (s : ℕ) : s^2%8=0 ∨ s^2%8=1 ∨ s^2%8=4 := by
  have h := Nat.mod_lt s (by decide : 0<8)
  rw [Nat.pow_mod]
  interval_cases sr : s%8 <;> decide

private theorem sigmaTwoPower (a : ℕ) : sigma 1 (2^a)=2^(a+1)-1 := by
  have h := sigmaPowFormula Nat.prime_two a
  norm_num at h
  have hp : 1≤(2:ℕ)^(a+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have rhs : ((2^(a+1)-1:ℕ):ℚ)=(2:ℚ)^(a+1)-1 := by
    rw [Nat.cast_sub hp,Nat.cast_pow]
    norm_num
  exact Nat.cast_injective (R:=ℚ) (h.trans rhs.symm)

private theorem twoModThree (a : ℕ) : 2^a%3 = if a%2=0 then 1 else 2 := by
  rcases Nat.even_or_odd a with ⟨b,hb⟩ | ⟨b,hb⟩
  · rw [hb,←two_mul,pow_mul]
    have hp : ((2^2:ℕ)^b) ≡ 1^b [MOD 3] := (show 2^2 ≡ 1 [MOD 3] by decide).pow b
    rw [one_pow] at hp
    have h0 : (2*b)%2=0 := by omega
    rw [h0,if_pos rfl]
    exact hp
  · rw [hb,pow_succ,pow_mul]
    have hp := ((show 2^2 ≡ 1 [MOD 3] by decide).pow b).mul_right 2
    rw [one_pow,one_mul] at hp
    have h0 : (2*b+1)%2=1 := by omega
    rw [h0,if_neg (by decide : ¬(1:ℕ)=0)]
    exact hp

private theorem powEvenSquare {a : ℕ} (h : a%2=0) : ∃ t : ℕ, a=t+t ∧ 2^a=(2^t)^2 := by
  refine ⟨a/2,by omega,?_⟩
  have e : a=a/2*2 := by omega
  rw [←pow_mul,←e]

private theorem nearPowerCoprime {m : ℕ} (hm : 8 ≤ m) (mev : m%2=0) (m3 : ¬ 3 ∣ m) :
    Nat.Coprime (m - 3) (m + 3) := by
  let g := (m - 3).gcd (m + 3)
  have l : g ∣ m-3 := Nat.gcd_dvd_left _ _
  have r : g ∣ m+3 := Nat.gcd_dvd_right _ _
  have g6 := Nat.dvd_sub r l
  rw [show (m + 3)-(m - 3)=6 by omega] at g6
  have lim := Nat.le_of_dvd (show 0<6 by decide) g6
  have nod2 : ¬2 ∣ g := by
    intro d
    have hh := d.trans l
    rw [Nat.dvd_iff_mod_eq_zero] at hh
    omega
  have nod3 : ¬3 ∣ g := by
    intro d
    have hh := d.trans r
    rw [Nat.dvd_iff_mod_eq_zero] at hh m3
    omega
  change g=1
  interval_cases g <;> norm_num at *

private theorem pureNineOpposite {o a : ℕ} (ho : o%2=1) (eBig : 3000<2^a)
    (aev : a%2=0) (caseEq : 2^a=o+9) (sigEq : sigma 1 (2^a)=sigma 1 o+sigma 1 9) : False := by
  obtain ⟨t,atE,hpow⟩ := powEvenSquare aev
  let m := (2:ℕ)^t
  have t3 : 3≤t := by
    by_contra! h
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show t+t≤4 by omega)
    rw [←atE] at cap
    norm_num at cap
    omega
  have m8 : 8 ∣ m := pow_dvd_pow 2 t3
  have mev : m%2=0 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 2∣8).trans m8)
  have mrem := Nat.dvd_iff_mod_eq_zero.mp m8
  have mpos : 0 < m := by dsimp [m]; positivity
  have mlow := Nat.le_of_dvd mpos m8
  have m3 : ¬3 ∣ m := fun h => (by decide : (3:ℕ)≠1) (Nat.eq_one_of_dvd_coprimes ((show Nat.Coprime 2 3 by decide).pow_left t) h (dvd_refl _))
  have cop := nearPowerCoprime mlow mev m3
  have hh : o=(m - 3)*(m + 3) := by
    have hm : m^2=o+9 := hpow.symm.trans caseEq
    have eq : (m - 3)+3=m := Nat.sub_add_cancel (by omega)
    have aux (q : ℕ) (hq : 3≤q) : (q-3)*(q+3)+9=q^2 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left]
      ring
    have poly := aux m (by omega)
    omega
  have sigMod : sigma 1 o%4=2 := by
    rw [sigmaTwoPower,(by decide : sigma 1 9=13)] at sigEq
    have a2 : 2≤a := by omega
    have dv : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 2≤a+1)
    have hmod := Nat.dvd_iff_mod_eq_zero.mp dv
    omega
  have sigProd : sigma 1 o=sigma 1 (m - 3)*sigma 1 (m + 3) := by
    rw [hh,isMultiplicative_sigma.map_mul_of_coprime cop]
  have oneOdd : Odd (sigma 1 (m - 3)) ∨ Odd (sigma 1 (m + 3)) := by
    rw [Nat.odd_iff,Nat.odd_iff]
    by_contra! h
    have m1 : sigma 1 (m - 3)%2=0 := by omega
    have m2 : sigma 1 (m + 3)%2=0 := by omega
    have f : 4∣sigma 1 (m - 3)*sigma 1 (m + 3) := Nat.mul_dvd_mul
      (Nat.dvd_iff_mod_eq_zero.mpr m1) (Nat.dvd_iff_mod_eq_zero.mpr m2)
    rw [←sigProd,Nat.dvd_iff_mod_eq_zero,sigMod] at f
    omega
  rcases oneOdd with l | r
  · obtain ⟨s,hs⟩ := oddSigmaSquare (by omega) (by omega) l
    have poss := squareModEight s
    omega
  · obtain ⟨s,hs⟩ := oddSigmaSquare (by omega) (by omega) r
    have poss := squareModEight s
    omega

private theorem squareNotTwoModThree (s : ℕ) : s^2%3≠2 := by
  have h := Nat.mod_lt s (by decide : 0<3)
  rw [Nat.pow_mod]
  interval_cases sr : s%3 <;> decide

private theorem powerSize {a : ℕ} (eBig : 3000<2^a) : 3≤a := by
  by_contra! h
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show a≤2 by omega)
  norm_num at cap
  omega

private theorem pureEvenRestriction {n o a : ℕ} (hn : n∈supportedShifts) (oBig : 3000<o)
    (ho : o%2=1) (eBig : 3000<2^a) (both : hasOffsets n (2^a) o) :
    n=9 ∧ o=2^a+9 ∧ a%2=0 := by
  have a3 := powerSize eBig
  have e8 : 8 ∣ 2^a := pow_dvd_pow 2 a3
  have e4 : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 2≤a+1)
  have z8 := Nat.dvd_iff_mod_eq_zero.mp e8
  have z4 := Nat.dvd_iff_mod_eq_zero.mp e4
  have eSig := sigmaTwoPower a
  have squareOfEvenShift (evenShift : sigma 1 n%2=0) : ∃ s, o=s^2 := by
    apply oddSigmaSquare (by omega) ho
    rw [Nat.odd_iff]
    rcases both with ⟨first,eq⟩ | ⟨first,eq⟩ <;> omega
  simp [supportedShifts] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · obtain ⟨s,hs⟩ := squareOfEvenShift (by decide)
    have h := squareModEight s
    rcases both with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
  · have aev : a%2=0 := by
      by_contra h
      have em : 2^a%3=2 := by rw [twoModThree,if_neg h]
      have om : o%3=2 := by rcases both with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
      have z := Nat.dvd_iff_mod_eq_zero.mp (sigmaResidueTwo om)
      have powerMod : 2^(a+1)%3=1 := by rw [twoModThree,if_pos (by omega)]
      have s9 : sigma 1 9=13 := by decide
      rcases both with ⟨_,eq⟩ | ⟨_,eq⟩ <;> omega
    refine ⟨rfl,?_,aev⟩
    rcases both with ⟨eq,sig⟩ | ⟨eq,_⟩
    · exact (pureNineOpposite ho eBig aev eq sig).elim
    · exact eq
  · obtain ⟨s,hs⟩ := squareOfEvenShift (by decide)
    have h := squareModEight s
    have em : 2^a=o+15 := by rcases both with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
    have aev : a%2=0 := by
      by_contra hodd
      have zz : 2^a%3=2 := by rw [twoModThree,if_neg hodd]
      exact squareNotTwoModThree s (by omega)
    obtain ⟨t,_,ht⟩ := powEvenSquare aev
    have eq : (2^t)^2=s^2+15 := ht.symm.trans (em.trans (by rw [hs]))
    have ml : 8<(2:ℕ)^t := by
      by_contra! hcap
      have cap := Nat.pow_le_pow_left hcap 2
      norm_num at cap
      omega
    have ss : s<(2:ℕ)^t := by
      by_contra! hcap
      have cap := Nat.pow_le_pow_left hcap 2
      omega
    have cap := Nat.pow_le_pow_left (show s≤2^t-1 by omega) 2
    have mp : 2^t-1+1=2^t := by omega
    nlinarith only [eq,ml,cap,mp]
  · obtain ⟨s,hs⟩ := squareOfEvenShift (by decide)
    have h := squareModEight s
    rcases both with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega

private theorem shiftDivThree {n : ℕ} (hn : n∈supportedShifts) : 3∣n := by
  simp [supportedShifts] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem shiftOdd {n : ℕ} (hn : n∈supportedShifts) : n%2=1 := by
  simp [supportedShifts] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem dieResidueTwo {n k : ℕ} (hn : n∈supportedShifts) (k2 : k%3=2)
    (hn15 : n≠15) : sigma 1 (n+k) ≠ sigma 1 n+sigma 1 k := by
  intro eq
  have nm := Nat.dvd_iff_mod_eq_zero.mp (shiftDivThree hn)
  have km : (n+k)%3=2 := by omega
  have hleft := sigmaResidueTwo km
  have hright := sigmaResidueTwo k2
  rw [eq] at hleft
  have ds := (Nat.dvd_add_iff_left hright).mpr hleft
  simp [supportedShifts] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact (by decide : ¬3∣sigma 1 3) ds
  · exact (by decide : ¬3∣sigma 1 9) ds
  · exact hn15 rfl
  · exact (by decide : ¬3∣sigma 1 21) ds

private theorem strictRatio {n e o D : ℕ} (hn : n∈supportedShifts) (hD : D∈lowerDivisors)
    (h : hasOffsets n e o) (he : D*D<e) (op : 0<o) (dvd : D∣e) :
    (sigma 1 D:ℚ)/(D:ℚ)<ratio o := by
  have dpos : 0<D := by simp [lowerDivisors] at hD; omega
  have dQ : (0:ℚ)<D := by exact_mod_cast dpos
  have oQ : (0:ℚ)<o := by exact_mod_cast op
  rw [ratio,div_lt_div_iff₀ dQ oQ,mul_comm (sigma 1 o:ℚ) (D:ℚ)]
  exact_mod_cast lowerRatio hn hD h he dvd

private theorem matchThree {n e o : ℕ} (dn : 3∣n) (h : hasOffsets n e o) : 3∣e ↔ 3∣o := by
  rcases h with ⟨eq,_⟩ | ⟨eq,_⟩
  · rw [eq]; exact (Nat.dvd_add_iff_left dn).symm
  · rw [eq]; exact Nat.dvd_add_iff_left dn

private theorem bigRatio {n e o D : ℕ} (hn : n∈supportedShifts) (Dmem : D∈lowerDivisors)
    (h : hasOffsets n e o) (eBig : 3000<e) (oBig : 3000<o) (dv : D∣e) :
    (sigma 1 D:ℚ)/(D:ℚ)<ratio o := by
  have cap : D*D≤3000 := by
    simp [lowerDivisors] at Dmem
    rcases Dmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact strictRatio hn Dmem h (by omega) (by omega) dv

private theorem singleThreeSigma {x : ℕ} (d3 : 3∣x) (n9 : ¬9∣x) : 4∣sigma 1 x := by
  obtain ⟨q,eq⟩ := d3
  have no3 : ¬3∣q := by
    rintro ⟨t,rfl⟩
    apply n9
    refine ⟨t,?_⟩
    rw [eq]
    ring
  have cop := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr no3
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cop,(by decide : sigma 1 3=4)]
  exact dvd_mul_right _ _

private theorem nineForShiftNine {e o : ℕ} (h : hasOffsets 9 e o) (de : 3∣e) : 9∣e := by
  by_contra ds
  have d3o := (matchThree (by decide) h).mp de
  have d9o : ¬9∣o := by
    intro dd
    apply ds
    rcases h with ⟨eq,_⟩ | ⟨eq,_⟩
    · rw [eq]; exact Nat.dvd_add dd (dvd_refl _)
    · exact (Nat.dvd_add_iff_left (dvd_refl (9:ℕ))).mpr (eq ▸ dd)
  have se := singleThreeSigma de ds
  have so := singleThreeSigma d3o d9o
  have eMod := Nat.dvd_iff_mod_eq_zero.mp se
  have oMod := Nat.dvd_iff_mod_eq_zero.mp so
  have c : sigma 1 9=13 := by decide
  rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ <;> omega

private theorem threeDivisibleSupport {n e o : ℕ} (hn : n∈supportedShifts)
    (eBig : 3000<e) (oBig : 3000<o) (he : 2∣e) (ho : o%2=1)
    (h : hasOffsets n e o) (de : 3∣e) (small : o.primeFactors.card≤3) :
    ∃ r∈({7,11,13} : Finset ℕ), o.primeFactors={3,5,r} ∧ n≠15 ∧
      (n=21 → r≠7) ∧ ¬ 12∣e ∧ ¬ 54∣e ∧ (n=9 → 18∣e) ∧ (18∣e → r=7) := by
  have d6 : 6∣e := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd he de
  have d3o : 3∣o := (matchThree (shiftDivThree hn) h).mp de
  have two' : 2<ratio o := by
    have hh := bigRatio hn (show 6∈lowerDivisors by decide) h eBig oBig d6
    norm_num [show sigma 1 6=12 by decide] at hh
    exact hh
  obtain ⟨r,rm,rel⟩ := abundantThree (by omega) ho d3o two' small
  have up := ratioOddThree (by omega : 0<o) ho small
  have barred : ∀ D∈({12,30,42,54}:Finset ℕ), ¬ D∣e := by
    intro D hD dvd
    have hh := bigRatio hn (by simp [lowerDivisors] at hD ⊢; omega : D∈lowerDivisors) h eBig oBig dvd
    simp at hD
    rcases hD with rfl | rfl | rfl | rfl
    · norm_num [show sigma 1 12=28 by decide] at hh; linarith
    · norm_num [show sigma 1 30=72 by decide] at hh; linarith
    · norm_num [show sigma 1 42=96 by decide] at hh; linarith
    · norm_num [show sigma 1 54=120 by decide] at hh; linarith
  have swapDvd : ∀ p : ℕ, p∣o → p∣n → p∣e := by
    intro p po pn
    rcases h with ⟨eq,_⟩ | ⟨eq,_⟩
    · rw [eq]; exact Nat.dvd_add po pn
    · exact (Nat.dvd_add_iff_left pn).mpr (eq ▸ po)
  have n15 : n≠15 := by
    intro e15
    have d5 : 5∣o := Nat.dvd_of_mem_primeFactors (by simp [rel])
    have dv := swapDvd 5 d5 (e15 ▸ by decide)
    exact barred 30 (by decide) ((by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd d6 dv)
  have n21 : n=21 → r≠7 := by
    intro e21 r7
    have d7 : 7∣o := Nat.dvd_of_mem_primeFactors (by simp [rel,r7])
    have dv := swapDvd 7 d7 (e21 ▸ by decide)
    exact barred 42 (by decide) ((by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd d6 dv)
  have for9 : n=9 → 18∣e := by
    rintro rfl
    exact (by decide : Nat.Coprime 2 9).mul_dvd_of_dvd_of_dvd he (nineForShiftNine h de)
  refine ⟨r,rm,rel,n15,n21,barred 12 (by decide),barred 54 (by decide),for9,?_⟩
  intro d18
  have low := bigRatio hn (show 18∈lowerDivisors by decide) h eBig oBig d18
  have upper := upperRatio o (by omega : 0<o)
  change ratio o≤_ at upper
  simp at rm
  rcases rm with rfl | rfl | rfl
  · rfl
  · simp [rel,factorLimit] at upper
    norm_num [show sigma 1 18=39 by decide] at low upper
    linarith
  · simp [rel,factorLimit] at upper
    norm_num [show sigma 1 18=39 by decide] at low upper
    linarith

end SumOfDivisorsShifts

namespace OMA.R_oeis_a066435_R1

open SumOfDivisorsShifts ArithmeticFunction OMA.S_oeis_a066435

private def WithoutThree : Prop := ∀ n e o : ℕ, n∈supportedShifts → 3000 < e → 3000 < o → 2∣e →
  o%2=1 → (¬ 3∣e) → (n=15 ∨ e%3≠2) → 3/2 < ratio o → 3≤o.primeFactors.card →
  (∀ a, e=2^a → n=9 ∧ o=2^a+9 ∧ a%2=0) → ¬ hasOffsets n e o

private def WithThree : Prop := ∀ n e o : ℕ, n∈supportedShifts → 3000 < e → 3000 < o → 2∣e →
  o%2=1 → 3∣e → 2 < ratio o →
  (o.primeFactors.card≤3 → ∃ r∈({7,11,13} : Finset ℕ), o.primeFactors={3,5,r} ∧ n≠15 ∧
      (n=21 → r≠7) ∧ ¬ 12∣e ∧ ¬ 54∣e ∧ (n=9 → 18∣e) ∧ (18∣e → r=7)) → ¬ hasOffsets n e o

private theorem excludeOffsets (h1 : WithoutThree) (h2 : WithThree) {n e o : ℕ} (hn : n∈supportedShifts)
    (eBig : 3000<e) (oBig : 3000<o) (he : 2∣e) (ho : o%2=1)
    (residue : n=15 ∨ e%3≠2) : ¬ hasOffsets n e o := by
  intro h
  by_cases three : 3∣e
  · have d6 : 6∣e := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd he three
    have abund := bigRatio hn (show 6∈lowerDivisors by decide) h eBig oBig d6
    norm_num [show sigma 1 6=12 by decide] at abund
    exact h2 n e o hn eBig oBig he ho three abund
      (threeDivisibleSupport hn eBig oBig he ho h three) h
  · have abund := bigRatio hn (show 2∈lowerDivisors by decide) h eBig oBig he
    norm_num [show sigma 1 2=3 by decide] at abund
    have o3 : ¬3∣o := fun p => three ((matchThree (shiftDivThree hn) h).mpr p)
    have count := smallNoThree (by omega : 0<o) ho o3 abund
    have powerCase : ∀ a, e=2^a → n=9 ∧ o=2^a+9 ∧ a%2=0 := by
      intro a eq
      subst e
      exact pureEvenRestriction hn oBig ho eBig h
    exact h1 n e o hn eBig oBig he ho three residue abund count powerCase h

/-- The branch in which neither term is divisible by three. -/
def H1 : Prop := WithoutThree

/-- The branch in which both terms are divisible by three. -/
def H2 : Prop := WithThree

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066435.main := by
  rintro h1 h2 n hn ⟨k,hk,eq⟩
  change n∈supportedShifts at hn
  unfold Homomorphic at eq
  by_cases small : k≤3000
  · have hh : n∈shifts := by simpa [supportedShifts,shifts] using hn
    exact smallWindow hh (by omega) small eq
  have np := shiftPos hn
  have nodd := shiftOdd hn
  have n3 := Nat.dvd_iff_mod_eq_zero.mp (shiftDivThree hn)
  have res : n=15 ∨ k%3≠2 := by
    by_contra! h
    exact dieResidueTwo hn h.2 h.1 eq
  by_cases ek : k%2=0
  · exact excludeOffsets h1 h2 hn (by omega : 3000<k) (by omega : 3000<n+k)
      (Nat.dvd_iff_mod_eq_zero.mpr ek) (by omega) res (Or.inr ⟨by omega,by simpa only [add_comm (sigma 1 n) (sigma 1 k)] using eq⟩)
  · exact excludeOffsets h1 h2 hn (by omega : 3000<n+k) (by omega : 3000<k)
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by omega) (by omega) (Or.inl ⟨by omega,by simpa only [add_comm (sigma 1 n) (sigma 1 k)] using eq⟩)

end OMA.R_oeis_a066435_R1
