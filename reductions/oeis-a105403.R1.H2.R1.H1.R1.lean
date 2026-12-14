import OMAReductions.R_oeis_a105403_R1_H2_R1
import Mathlib

/-!
Finite prime separators for 3-smooth predecessor pairs, and a proof of
a strict prime separator in `(n, 2*n-1)` for `n ≥ 1024`.

Credit @parton69 (Codex, gpt-6), @baenregod for this reduction branch,
@sobrien032 for the original reduction, Jon E. Schoenfield for the earlier
OEIS search, and the Mathlib contributors for the Bertrand bounds.
-/

namespace LargePrimeSeparator

open Real

private theorem realBound {x : ℝ} (large : 1024≤x) :
    x*(2*x)*((2*x)^√(2*x)*4^(2*x/3))≤4^x := by
  have xp : 0<x := by linarith
  have x2p : 0<2*x := by positivity
  have root : √(2*x)≤(3/2)*√x := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    gcongr
    exact Real.sqrt_le_iff.mpr (by norm_num)
  have pow6 : (2*x)^6≤x^7 := by
    have h : (64:ℝ)≤x := by linarith
    calc
      (2*x)^6 = 64*x^6 := by ring
      _ ≤ x*x^6 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = x^7 := by ring
  have quarter : (2*x)^((3:ℝ)/2) ≤ x^((7:ℝ)/4) := by
    have monotone := Real.rpow_le_rpow (show 0≤(2*x)^6 by positivity) pow6 (show (0:ℝ)≤1/4 by norm_num)
    rw [← Real.rpow_natCast (2*x) 6, ← Real.rpow_natCast x 7,
      ← Real.rpow_mul x2p.le, ← Real.rpow_mul xp.le] at monotone
    convert monotone using 1 <;> norm_num
  have higher : (2*x)^√(2*x)≤x^((7/4)*√x) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) root).trans ?_
    rw [Real.rpow_mul x2p.le,Real.rpow_mul xp.le]
    exact Real.rpow_le_rpow (by positivity) quarter (Real.sqrt_nonneg x)
  have sqrt4 : 4≤√x := by
    have h := Real.sqrt_le_sqrt (show (16:ℝ)≤x by linarith)
    have r : √(16:ℝ)=4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rwa [r] at h
  have eight : 8≤x^(√x/4) := by
    calc
      (8:ℝ) ≤ x := by linarith
      _ = x^(1:ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have scale : 8*(2*x)^√(2*x)≤x^(2*√x) := by
    calc
      _ ≤ x^(√x/4)*x^((7/4)*√x) := mul_le_mul eight higher (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add xp]; congr 1 <;> ring
  have half := Bertrand.real_main_inequality (x:=x/2) (by linarith : (512:ℝ)≤x/2)
  have half' : (x/2)*x^√x*4^(x/3)≤4^(x/2) := by
    simpa only [show 2*(x/2)=x by ring] using half
  have square : (x/2)*(x/2)*x^(2*√x)*4^(2*x/3)≤4^x := by
    calc
      _ = ((x/2)*x^√x*4^(x/3))^2 := by
        rw [show 2*√x=√x+√x by ring, Real.rpow_add xp,
          show 2*x/3=x/3+x/3 by ring, Real.rpow_add (by norm_num : (0:ℝ)<4)]
        ring
      _ ≤ (4^(x/2))^2 := pow_le_pow_left₀ (by positivity) half' 2
      _ = 4^x := by
        rw [pow_two, ← Real.rpow_add (by norm_num : (0:ℝ)<4)]
        congr 1 <;> ring
  calc
    _ = ((x/2)*(x/2))*(8*(2*x)^√(2*x))*4^(2*x/3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by positivity)) (by positivity)).trans square

private theorem integerBound {n : ℕ} (large : 1024≤n) :
    n*(2*n)*((2*n)^(Nat.sqrt (2*n))*4^(2*n/3))≤4^n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast,Nat.cast_ofNat]
  refine le_trans ?_ (realBound (by exact_mod_cast large))
  have nOne : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  gcongr
  · linarith
  · have n2 : 0<2*(n:ℝ) := by positivity
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num
  · exact Nat.cast_div_le.trans (by norm_cast)


open Nat in
private theorem smallProductBound (n : ℕ) (np : 0<n) :
    (∏ p ∈ Finset.range (2*n/3+1),p^n.centralBinom.factorization p) ≤
      (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
  have twice : 0<2*n := Nat.mul_pos (by decide) np
  let S := {p ∈ Finset.range (2*n/3+1) | Nat.Prime p}
  let f (p : ℕ) := p^n.centralBinom.factorization p
  have filtered : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2*n/3+1), f p := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    simp [f,factorization_eq_zero_of_not_prime n.centralBinom h]
  change (∏ p ∈ Finset.range (2*n/3+1),f p)≤_
  rw [←filtered,←Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p≤2*n)).trans ?_
    · exact pow_factorization_choose_le twice
    have card : (Finset.Icc 1 (Nat.sqrt (2*n))).card=Nat.sqrt (2*n) := by simp
    rw [Finset.prod_const]
    refine pow_right_mono₀ twice ((Finset.card_le_card fun p hp => ?_).trans card.le)
    obtain ⟨hp,small⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_lt.le,small⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p≤p)).trans ?_
    · obtain ⟨hp,small⟩ := Finset.mem_filter.mp hp
      refine (pow_right_mono₀ (Finset.mem_filter.mp hp).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp small))
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le

open Nat in
private theorem factorizationWithLast (n : ℕ) (large : 2<n)
    (noInterior : ∀ r : ℕ, r.Prime → n<r → 2*n-1≤r) :
    n.centralBinom = ∏ p ∈ insert (2*n-1) (Finset.range (2*n/3+1)), p^n.centralBinom.factorization p := by
  refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
  apply Finset.prod_subset
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_range] at hp ⊢
    rcases hp with h | h <;> omega
  intro p hmax hout
  simp only [Finset.mem_range,Finset.mem_insert,not_or] at hmax hout
  have high : 2*n/3<p := by omega
  by_cases prime : p.Prime
  · have ple : p≤n := by
      by_contra! low
      have bound := noInterior p prime low
      have equal : p=2*n := by omega
      have dvd : 2∣p := equal ▸ dvd_mul_right 2 n
      rcases (Nat.dvd_prime prime).mp dvd with h | h <;> omega
    have prod := (Nat.div_lt_iff_lt_mul (by decide : 0<(3:ℕ))).mp high
    rw [Nat.mul_comm p 3] at prod
    rw [factorization_centralBinom_of_two_mul_self_lt_three_mul large ple prod,pow_zero]
  · rw [factorization_eq_zero_of_not_prime n.centralBinom prime,pow_zero]

private theorem primeBeforeDoubleMinusOne (n : ℕ) (large : 1024≤n) :
    ∃ r : ℕ, r.Prime ∧ n<r ∧ r<2*n-1 := by
  by_contra! noInterior
  have pos : 0<n := by omega
  have lower := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have upper : n.centralBinom≤(2*n)*((2*n)^Nat.sqrt (2*n)*4^(2*n/3)) := by
    rw [factorizationWithLast n (by omega) noInterior,Finset.prod_insert (by simp; omega)]
    exact Nat.mul_le_mul (Nat.pow_factorization_choose_le (by positivity : 0<2*n)) (smallProductBound n pos)
  exact lower.not_ge ((Nat.mul_le_mul_left n upper).trans (by simpa only [Nat.mul_assoc] using integerBound large))

end LargePrimeSeparator

namespace SmoothPrimeGap

open OMA.S_oeis_a105403 OMA.R_oeis_a105403_R1_H2_R1

private theorem smoothList (L : List ℕ) (only : ∀ r ∈ L, r=2 ∨ r=3) :
    ∃ a b : ℕ, L.prod=2^a*3^b := by
  induction L with
  | nil => exact ⟨0,0,rfl⟩
  | cons r L ih =>
    obtain ⟨a,b,eq⟩ := ih (fun s hs => only s (List.mem_cons_of_mem _ hs))
    rcases only r (List.mem_cons_self ..) with rfl | rfl
    · exact ⟨a+1,b,by simp only [List.prod_cons,eq,pow_succ]; ac_rfl⟩
    · exact ⟨a,b+1,by simp only [List.prod_cons,eq,pow_succ]; ac_rfl⟩

private theorem smooth {m : ℕ} (hm : m ≠ 0) (bound : gpf m≤3) :
    ∃ a b : ℕ, m=2^a*3^b := by
  have factors (r : ℕ) (hr : r ∈ m.primeFactorsList) : r=2 ∨ r=3 := by
    obtain ⟨prime,div⟩ := (Nat.mem_primeFactorsList hm).mp hr
    have below := (Finset.le_sup (f := id) (prime.mem_primeFactors div hm)).trans bound
    change r≤3 at below
    have above := prime.two_le
    omega
  obtain ⟨a,b,eq⟩ := smoothList m.primeFactorsList factors
  exact ⟨a,b,(Nat.prod_primeFactorsList hm).symm.trans eq⟩

private theorem smoothPredecessor {p d : ℕ} (hp : p.Prime) (large : 3≤p)
    (hd : d∣p-1) (support : gpf d=3) (cofactor : gpf ((p-1)/d)≤3) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ p=2^a*3^b+1 := by
  have pd : 0<p-1 := by omega
  have dpos : 0<d := Nat.pos_of_dvd_of_pos hd pd
  have divide := Nat.div_mul_cancel hd
  have dlarge : 1<d := by
    by_contra! small
    have done : d=1 := by omega
    simp [done,gpf] at support
  have three : 3∣d := by
    have mem := Nat.mem_primeFactors.mp (gpf_mem dlarge)
    simpa only [support] using mem.2.1
  have two : 2∣p-1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  obtain ⟨a,b,eq⟩ := smooth dpos.ne' support.le
  obtain ⟨c,e,eq'⟩ := smooth (by
    intro zero
    rw [zero,zero_mul] at divide
    omega) cofactor
  have form : p-1=2^(a+c)*3^(b+e) := by
    conv_lhs => rw [← divide,eq',eq]
    simp only [pow_add]
    ac_rfl
  have hthree := dvd_trans three hd
  rw [form] at two hthree
  have ap : 0<a+c := by
    by_contra! h
    have zero : a+c=0 := by omega
    rw [zero,pow_zero,one_mul] at two
    exact (by decide : ¬ (2:ℕ)∣3) (Nat.prime_two.dvd_of_dvd_pow two)
  have bp : 0<b+e := by
    by_contra! h
    have zero : b+e=0 := by omega
    rw [zero,pow_zero,mul_one] at hthree
    exact (by decide : ¬ (3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow hthree)
  exact ⟨a+c,b+e,ap,bp,by omega⟩

private theorem consecutive (n : ℕ) (hn : 3≤n) :
    let p := prime n
    let q := prime (n+1)
    p.Prime ∧ q.Prime ∧ 5≤p ∧ p<q ∧ q≤2*p ∧
      ∀ r : ℕ, p<r → r<q → ¬ r.Prime := by
  dsimp
  have index : n-1+1=n := by omega
  have qform : prime (n+1)=Nat.nth Nat.Prime ((n-1)+1) := by simp [prime,index]
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have p5 : 5≤prime n := by
    change 5≤Nat.nth Nat.Prime (n-1)
    rw [← Nat.nth_prime_two_eq_five]
    exact mono.monotone (by omega)
  have pq : prime n < prime (n+1) := qform ▸ mono (Nat.lt_succ_self (n-1))
  have gap (r : ℕ) (left : prime n<r) (right : r<prime (n+1)) (hr : r.Prime) : False := by
    rw [qform] at right
    exact left.not_ge (Nat.le_nth_of_lt_nth_succ right hr)
  have bound : prime (n+1)≤2*prime n := by
    obtain ⟨r, hr, left, right⟩ := Nat.exists_prime_lt_and_le_two_mul (prime n) (by omega)
    by_contra! tooFar
    exact gap r left (right.trans_lt tooFar) hr
  exact ⟨Nat.prime_nth_prime _,Nat.prime_nth_prime _,p5,pq,bound,gap⟩

private theorem common_divisor {p q : ℕ} (pos : 0<p) (pq : p<q) :
    (p-1).gcd (q-p) = (p-1).gcd (q-1) := by
  have sub : q-p=(q-1)-(p-1) := by omega
  have bound : p-1≤q-1 := by omega
  rw [sub, Nat.gcd_sub_self_right bound]

private def powerMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e =>
    let v := powerMod m a fuel (e/2)
    if e%2=0 then v*v%m else a*(v*v)%m

private theorem powerMod_eq (m a fuel e : ℕ) (limit : e<2^fuel) :
    powerMod m a fuel e=a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have zero : e=0 := by simpa using limit
    simp [zero,powerMod]
  | succ fuel ih =>
    have half : e/2<2^fuel := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using limit)
    rw [powerMod, ih _ half]
    have exp : e=e%2+2*(e/2) := (Nat.mod_add_div e 2).symm
    have powers : a^e=a^(e%2)*(a^(e/2)*a^(e/2)) := by
      conv_lhs => rw [exp]
      rw [pow_add, Nat.mul_comm 2 (e/2), pow_mul, pow_two]
    rw [powers]
    have parity : e%2=0 ∨ e%2=1 := by omega
    rcases parity with h | h
    · simp [h]
    · simp only [h,if_neg (by decide : ¬ (1:ℕ)=0),pow_one]
      calc
        _ = (a*((a^(e/2)%m*(a^(e/2)%m))%m))%m := (Nat.mul_mod_mod _ _ _).symm
        _ = (a*((a^(e/2)*a^(e/2))%m))%m := by rw [← Nat.mul_mod]
        _ = _ := Nat.mul_mod_mod _ _ _

private theorem divides_prime_factor {q : ℕ} (hq : q.Prime) (fs : List ℕ) :
    q ∣ fs.prod → ∃ r ∈ fs, q ∣ r := by
  induction fs with
  | nil =>
    intro h
    exact (hq.ne_one (Nat.dvd_one.mp h)).elim
  | cons r fs ih =>
    rw [List.prod_cons,Nat.Prime.dvd_mul hq]
    rintro (h | h)
    · exact ⟨r,List.mem_cons_self ..,h⟩
    · obtain ⟨s,hs,ht⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,ht⟩

private structure GapCertificate where
  low : ℕ
  high : ℕ
  middle : ℕ
  generator : ℕ
  exponents : ℕ × ℕ × ℕ × ℕ × ℕ

private def factorsOf (c : GapCertificate) : List ℕ :=
  List.replicate c.exponents.1 2 ++ List.replicate c.exponents.2.1 3 ++
  List.replicate c.exponents.2.2.1 5 ++ List.replicate c.exponents.2.2.2.1 7 ++
  List.replicate c.exponents.2.2.2.2 11

private theorem factorsPrime (c : GapCertificate) : ∀ q ∈ factorsOf c, q.Prime := by
  intro q member
  have : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 := by
    simp only [factorsOf,List.mem_append,List.mem_replicate] at member
    tauto
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private def validCertificate (c : GapCertificate) : Bool :=
  let p := c.middle
  let a := c.generator
  decide (c.low<p ∧ p<c.high ∧ 1<p ∧ p≤2^56 ∧ (factorsOf c).prod=p-1 ∧
    powerMod p a 56 (p-1) = 1 ∧
    ∀ q ∈ (factorsOf c).eraseDups, powerMod p a 56 ((p-1)/q) ≠ 1)

private def separated (p q : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ p<r ∧ r<q

private theorem certificateSound (c : GapCertificate) (h : validCertificate c=true) :
    separated c.low c.high := by
  let p := c.middle
  let a := c.generator
  obtain ⟨lo,hi,big,cap,product,base,proper⟩ := of_decide_eq_true h
  have asZMod (e : ℕ) (limit : e<2^56) :
      (a : ZMod p)^e=1 ↔ powerMod p a 56 e=1 := by
    rw [powerMod_eq _ _ _ _ limit, ← Nat.cast_pow, ← Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt big]
  have full : p-1<2^56 := by omega
  refine ⟨p,lucas_primality p a ((asZMod _ full).2 base) ?_,lo,hi⟩
  intro q hq divides equal
  rw [← product] at divides
  obtain ⟨r,hr,div⟩ := divides_prime_factor hq _ divides
  have qr := (Nat.prime_dvd_prime_iff_eq hq (factorsPrime c r hr)).mp div
  subst q
  have short : (p-1)/r<2^56 := (Nat.div_le_self _ _).trans_lt full
  exact proper r (List.mem_eraseDups.mpr hr) ((asZMod _ short).mp equal)

private instance : Trans separated separated separated where
  trans := by
    rintro p q r ⟨w,prime,left,right⟩ ⟨v,_,middle,upper⟩
    exact ⟨w,prime,left,right.trans (middle.trans upper)⟩

private def chainValid : List ℕ → List GapCertificate → Bool
  | [], [] => true
  | [_], [] => true
  | x::y::xs, c::cs => decide (c.low=x ∧ c.high=y) && validCertificate c && chainValid (y::xs) cs
  | _, _ => false

private theorem chainSound : ∀ (xs : List ℕ) (cs : List GapCertificate),
    chainValid xs cs=true → xs.IsChain separated
  | [], [], _ => by simp
  | [_], [], _ => by simp
  | x::y::xs, c::cs, h => by
    simp only [chainValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.isChain_cons_cons]
    exact ⟨h.1.1.1 ▸ h.1.1.2 ▸ certificateSound c h.1.2, chainSound (y::xs) cs h.2⟩
  | [], _::_, h => by simp [chainValid] at h
  | [_], _::_, h => by simp [chainValid] at h
  | _::_::_, [], h => by simp [chainValid] at h

private theorem separated_of_mem {xs : List ℕ} (chain : xs.IsChain separated)
    {p q : ℕ} (left : p∈xs) (right : q∈xs) (order : p<q) : separated p q := by
  induction xs with
  | nil => simp at left
  | cons x xs ih =>
    have relation := (List.isChain_iff_pairwise (R := separated)).mp chain
    have head := List.pairwise_cons.mp relation
    simp only [List.mem_cons] at left right
    rcases left with rfl | left
    · rcases right with rfl | right
      · omega
      · exact head.1 q right
    rcases right with rfl | right
    · obtain ⟨r,_,first,last⟩ := head.1 p left
      omega
    · exact ih ((List.isChain_iff_pairwise (R := separated)).mpr head.2) left right

private def candidates : List ℕ := [7, 13, 19, 37, 73, 97, 109, 163, 193, 433, 487, 577, 769, 1153, 1297, 1459, 2593, 2917, 3457, 3889, 10369, 12289, 17497, 18433, 39367, 52489, 139969, 147457, 209953, 331777, 472393, 629857, 746497, 786433, 839809, 995329, 1179649, 1492993, 1769473, 1990657, 2654209, 5038849, 5308417, 8503057, 11337409, 14155777, 19131877, 28311553, 57395629, 63700993, 71663617, 86093443, 102036673, 113246209, 120932353, 169869313, 258280327, 483729409, 725594113, 1088391169, 1811939329, 2717908993, 3221225473, 3439853569, 4076863489, 6879707137, 10871635969, 11609505793, 18345885697, 29386561537, 69657034753, 77309411329, 123834728449, 206158430209, 251048476873, 347892350977, 880602513409, 1253826625537, 1410554953729, 1761205026817, 2348273369089, 2380311484417, 2783138807809, 4518872583697, 5566277615617, 6347497291777, 6597069766657, 14281868906497, 17832200896513, 22568879259649, 25048249270273, 29686813949953, 33853318889473, 39582418599937, 44530220924929, 56358560858113, 79164837199873, 84537841287169, 85691213438977, 90275517038593, 126806761930753, 142657607172097, 150289495621633, 270826551115777, 411782264189299, 457019805007873, 474989023199233, 578415690713089, 1141260857376769, 1711891286065153, 1899956092796929, 1952152956156673, 3084883683803137, 3249918613389313, 3799912185593857, 3851755393646593, 4113178245070849, 7312316880125953, 7808611824626689, 12173449145352193, 19499511680335873, 22799473113563137, 30399297484750849, 34665798542819329, 39531097362172609, 51298814505517057, 57711166318706689, 58498535041007617, 59296646043258913, 61628086298345473]

private def separators : List GapCertificate := [
  ⟨7, 13, 11, 2, (1, 0, 1, 0, 0)⟩,
  ⟨13, 19, 17, 3, (4, 0, 0, 0, 0)⟩,
  ⟨19, 37, 23, 5, (1, 0, 0, 0, 1)⟩,
  ⟨37, 73, 41, 6, (3, 0, 1, 0, 0)⟩,
  ⟨73, 97, 89, 3, (3, 0, 0, 0, 1)⟩,
  ⟨97, 109, 101, 2, (2, 0, 2, 0, 0)⟩,
  ⟨109, 163, 113, 3, (4, 0, 0, 1, 0)⟩,
  ⟨163, 193, 181, 2, (2, 2, 1, 0, 0)⟩,
  ⟨193, 433, 197, 2, (2, 0, 0, 2, 0)⟩,
  ⟨433, 487, 449, 3, (6, 0, 0, 1, 0)⟩,
  ⟨487, 577, 491, 2, (1, 0, 1, 2, 0)⟩,
  ⟨577, 769, 601, 7, (3, 1, 2, 0, 0)⟩,
  ⟨769, 1153, 811, 3, (1, 4, 1, 0, 0)⟩,
  ⟨1153, 1297, 1201, 11, (4, 1, 2, 0, 0)⟩,
  ⟨1297, 1459, 1321, 13, (3, 1, 1, 0, 1)⟩,
  ⟨1459, 2593, 1471, 6, (1, 1, 1, 2, 0)⟩,
  ⟨2593, 2917, 2647, 3, (1, 3, 0, 2, 0)⟩,
  ⟨2917, 3457, 2971, 10, (1, 3, 1, 0, 1)⟩,
  ⟨3457, 3889, 3529, 17, (3, 2, 0, 2, 0)⟩,
  ⟨3889, 10369, 4001, 3, (5, 0, 3, 0, 0)⟩,
  ⟨10369, 12289, 10501, 2, (2, 1, 3, 1, 0)⟩,
  ⟨12289, 17497, 12601, 11, (3, 2, 2, 1, 0)⟩,
  ⟨17497, 18433, 17921, 3, (9, 0, 1, 1, 0)⟩,
  ⟨18433, 39367, 18481, 13, (4, 1, 1, 1, 1)⟩,
  ⟨39367, 52489, 40961, 3, (13, 0, 1, 0, 0)⟩,
  ⟨52489, 139969, 52501, 10, (2, 1, 4, 1, 0)⟩,
  ⟨139969, 147457, 141121, 11, (6, 2, 1, 2, 0)⟩,
  ⟨147457, 209953, 148501, 10, (2, 3, 3, 0, 1)⟩,
  ⟨209953, 331777, 211681, 13, (5, 3, 1, 2, 0)⟩,
  ⟨331777, 472393, 332641, 19, (5, 3, 1, 1, 1)⟩,
  ⟨472393, 629857, 473089, 29, (11, 1, 0, 1, 1)⟩,
  ⟨629857, 746497, 635251, 3, (1, 1, 3, 1, 2)⟩,
  ⟨746497, 786433, 748441, 13, (3, 5, 1, 1, 1)⟩,
  ⟨786433, 839809, 806737, 11, (4, 1, 0, 5, 0)⟩,
  ⟨839809, 995329, 846721, 22, (7, 3, 1, 2, 0)⟩,
  ⟨995329, 1179649, 1006237, 2, (2, 3, 0, 1, 3)⟩,
  ⟨1179649, 1492993, 1188001, 7, (5, 3, 3, 0, 1)⟩,
  ⟨1492993, 1769473, 1500283, 19, (1, 7, 0, 3, 0)⟩,
  ⟨1769473, 1990657, 1811041, 13, (5, 1, 1, 3, 1)⟩,
  ⟨1990657, 2654209, 1995841, 37, (6, 4, 1, 1, 1)⟩,
  ⟨2654209, 5038849, 2668051, 2, (1, 2, 2, 2, 2)⟩,
  ⟨5038849, 5308417, 5082001, 29, (4, 1, 3, 1, 2)⟩,
  ⟨5308417, 8503057, 5314411, 2, (1, 12, 1, 0, 0)⟩,
  ⟨8503057, 11337409, 8505001, 11, (3, 5, 4, 1, 0)⟩,
  ⟨11337409, 14155777, 11343751, 3, (1, 1, 6, 0, 2)⟩,
  ⟨14155777, 19131877, 14175001, 17, (3, 4, 5, 1, 0)⟩,
  ⟨19131877, 28311553, 19136251, 17, (1, 7, 4, 1, 0)⟩,
  ⟨28311553, 57395629, 28449793, 5, (10, 4, 0, 3, 0)⟩,
  ⟨57395629, 63700993, 57408751, 7, (1, 8, 4, 1, 0)⟩,
  ⟨63700993, 71663617, 64012033, 5, (8, 6, 0, 3, 0)⟩,
  ⟨71663617, 86093443, 71850241, 26, (8, 6, 1, 1, 1)⟩,
  ⟨86093443, 102036673, 86444821, 6, (2, 6, 1, 2, 2)⟩,
  ⟨102036673, 113246209, 102093751, 3, (1, 3, 6, 0, 2)⟩,
  ⟨113246209, 120932353, 113437501, 2, (2, 1, 7, 0, 2)⟩,
  ⟨120932353, 169869313, 120960001, 11, (10, 3, 4, 1, 0)⟩,
  ⟨169869313, 258280327, 170061121, 7, (6, 12, 1, 0, 0)⟩,
  ⟨258280327, 483729409, 258720001, 13, (8, 1, 4, 2, 1)⟩,
  ⟨483729409, 725594113, 483840001, 22, (12, 3, 4, 1, 0)⟩,
  ⟨725594113, 1088391169, 725760001, 11, (11, 4, 4, 1, 0)⟩,
  ⟨1088391169, 1811939329, 1089000001, 7, (6, 2, 6, 0, 2)⟩,
  ⟨1811939329, 2717908993, 1815341221, 2, (2, 7, 1, 3, 2)⟩,
  ⟨2717908993, 3221225473, 2732083201, 19, (11, 2, 2, 2, 2)⟩,
  ⟨3221225473, 3439853569, 3224862721, 7, (15, 9, 1, 0, 0)⟩,
  ⟨3439853569, 4076863489, 3440640001, 13, (18, 1, 4, 1, 0)⟩,
  ⟨4076863489, 6879707137, 4082400001, 37, (8, 6, 5, 1, 0)⟩,
  ⟨6879707137, 10871635969, 6884147201, 3, (14, 0, 2, 5, 0)⟩,
  ⟨10871635969, 11609505793, 10886400001, 17, (11, 5, 5, 1, 0)⟩,
  ⟨11609505793, 18345885697, 11620840001, 6, (6, 0, 4, 4, 2)⟩,
  ⟨18345885697, 29386561537, 18376875001, 38, (3, 5, 7, 0, 2)⟩,
  ⟨29386561537, 69657034753, 29463089041, 29, (4, 14, 1, 1, 1)⟩,
  ⟨69657034753, 77309411329, 69696000001, 14, (12, 2, 6, 0, 2)⟩,
  ⟨77309411329, 123834728449, 77340608731, 7, (1, 15, 1, 2, 1)⟩,
  ⟨123834728449, 206158430209, 123927293953, 5, (12, 6, 0, 3, 2)⟩,
  ⟨206158430209, 251048476873, 206335937501, 3, (2, 0, 9, 4, 1)⟩,
  ⟨251048476873, 347892350977, 251163281251, 3, (1, 8, 8, 2, 0)⟩,
  ⟨347892350977, 880602513409, 348696351631, 3, (1, 9, 1, 0, 6)⟩,
  ⟨880602513409, 1253826625537, 880622025823, 11, (1, 9, 0, 5, 3)⟩,
  ⟨1253826625537, 1410554953729, 1254528000001, 19, (13, 4, 6, 0, 2)⟩,
  ⟨1410554953729, 1761205026817, 1410877440001, 22, (14, 9, 4, 1, 0)⟩,
  ⟨1761205026817, 2348273369089, 1764000000001, 11, (11, 2, 9, 2, 0)⟩,
  ⟨2348273369089, 2380311484417, 2352000000001, 26, (13, 1, 9, 2, 0)⟩,
  ⟨2380311484417, 2783138807809, 2381847703201, 11, (5, 11, 2, 5, 0)⟩,
  ⟨2783138807809, 4518872583697, 2784261914281, 29, (3, 17, 1, 2, 1)⟩,
  ⟨4518872583697, 5566277615617, 4527259566721, 13, (7, 1, 1, 0, 9)⟩,
  ⟨5566277615617, 6347497291777, 5575680000001, 26, (16, 2, 7, 0, 2)⟩,
  ⟨6347497291777, 6597069766657, 6350400000001, 11, (12, 4, 8, 2, 0)⟩,
  ⟨6597069766657, 14281868906497, 6600000000001, 19, (12, 1, 11, 0, 1)⟩,
  ⟨14281868906497, 17832200896513, 14294353500001, 23, (5, 5, 6, 6, 0)⟩,
  ⟨17832200896513, 22568879259649, 17836277760001, 17, (24, 5, 4, 1, 0)⟩,
  ⟨22568879259649, 25048249270273, 22579200000001, 22, (17, 2, 8, 2, 0)⟩,
  ⟨25048249270273, 29686813949953, 25057087624801, 13, (5, 4, 2, 4, 5)⟩,
  ⟨29686813949953, 33853318889473, 29697289036801, 37, (10, 1, 2, 4, 5)⟩,
  ⟨33853318889473, 39582418599937, 33861058560001, 17, (17, 10, 4, 1, 0)⟩,
  ⟨39582418599937, 44530220924929, 39600425829889, 13, (9, 4, 0, 2, 7)⟩,
  ⟨44530220924929, 56358560858113, 44531207626753, 5, (13, 5, 0, 5, 3)⟩,
  ⟨56358560858113, 79164837199873, 56448000000001, 17, (16, 2, 9, 2, 0)⟩,
  ⟨79164837199873, 84537841287169, 79200000000001, 7, (14, 2, 11, 0, 1)⟩,
  ⟨84537841287169, 85691213438977, 84539714478913, 13, (6, 10, 0, 5, 3)⟩,
  ⟨85691213438977, 90275517038593, 85743552400001, 3, (7, 0, 5, 0, 8)⟩,
  ⟨90275517038593, 126806761930753, 90333779558401, 23, (15, 8, 2, 5, 0)⟩,
  ⟨126806761930753, 142657607172097, 126849465216937, 5, (3, 6, 0, 11, 1)⟩,
  ⟨142657607172097, 150289495621633, 142737408000001, 19, (23, 2, 6, 0, 2)⟩,
  ⟨150289495621633, 270826551115777, 150340106923777, 5, (8, 3, 0, 11, 1)⟩,
  ⟨270826551115777, 411782264189299, 271231583953177, 5, (3, 9, 0, 6, 4)⟩,
  ⟨411782264189299, 457019805007873, 412154265600001, 26, (19, 3, 5, 1, 3)⟩,
  ⟨457019805007873, 474989023199233, 457314759014401, 13, (11, 12, 2, 5, 0)⟩,
  ⟨474989023199233, 578415690713089, 475446510000001, 13, (7, 6, 7, 2, 3)⟩,
  ⟨578415690713089, 1141260857376769, 578759667024001, 13, (7, 1, 3, 7, 4)⟩,
  ⟨1141260857376769, 1711891286065153, 1143345627916801, 19, (9, 1, 2, 5, 6)⟩,
  ⟨1711891286065153, 1899956092796929, 1712651660156251, 2, (1, 13, 11, 0, 1)⟩,
  ⟨1899956092796929, 1952152956156673, 1901592000000001, 41, (12, 2, 9, 4, 1)⟩,
  ⟨1952152956156673, 3084883683803137, 1953916518400001, 3, (26, 0, 5, 1, 3)⟩,
  ⟨3084883683803137, 3249918613389313, 3086718224128001, 3, (11, 0, 3, 7, 4)⟩,
  ⟨3249918613389313, 3799912185593857, 3250828607488001, 3, (21, 0, 3, 1, 6)⟩,
  ⟨3799912185593857, 3851755393646593, 3802314700800001, 34, (14, 9, 5, 3, 1)⟩,
  ⟨3851755393646593, 4113178245070849, 3851997187500001, 13, (5, 3, 10, 3, 3)⟩,
  ⟨4113178245070849, 7312316880125953, 4114118615040001, 11, (16, 15, 4, 1, 0)⟩,
  ⟨7312316880125953, 7808611824626689, 7322623384230001, 19, (4, 10, 4, 1, 6)⟩,
  ⟨7808611824626689, 12173449145352193, 7810001337600001, 19, (11, 5, 5, 3, 4)⟩,
  ⟨12173449145352193, 19499511680335873, 12173718884963329, 23, (10, 12, 0, 5, 3)⟩,
  ⟨19499511680335873, 22799473113563137, 19503969730560001, 26, (23, 12, 4, 1, 0)⟩,
  ⟨22799473113563137, 30399297484750849, 22817388216268801, 41, (11, 3, 2, 1, 9)⟩,
  ⟨30399297484750849, 34665798542819329, 30440580710400001, 19, (34, 4, 5, 1, 0)⟩,
  ⟨34665798542819329, 39531097362172609, 34670954414250001, 17, (4, 7, 6, 8, 1)⟩,
  ⟨39531097362172609, 51298814505517057, 39554605993171501, 2, (2, 8, 3, 7, 4)⟩,
  ⟨51298814505517057, 57711166318706689, 51342984000000001, 19, (12, 5, 9, 4, 1)⟩,
  ⟨57711166318706689, 58498535041007617, 57724360458240001, 17, (42, 1, 4, 1, 0)⟩,
  ⟨58498535041007617, 59296646043258913, 58531258368000001, 21, (19, 10, 6, 0, 2)⟩,
  ⟨59296646043258913, 61628086298345473, 59306243478048001, 13, (8, 8, 3, 10, 0)⟩]

private def divisorRows : List ℕ := [
  0,
  2853730998963096116632460692920304844188932173956370314541730111358219755225257648932322066840691324328816817150930679498227106391124245352547643404741256418888321755511420817216472023240349262545803008646709036552696538082675320560913730978857002952941970732697591622027233602841397568011763712,
  494897067640152813772875482638585668906506075111907974695970020243636513710288668004758569208148317413766819941455299430224023524905421956483018501228025255890757963197309750591217382118627404688975703504355597687903962750873037906206689122126383238254845261755134213405860398008895537152,
  709066781189943079683770434207835314318623350809464142714756930709107289534357845356473912296230628229964004360774959235093128717643490775383015269721260437891286051020758352360132087993889043220901030282285122057272989464254935089436907964427230603245741486081837632103953465344,
  8981007043082662665638862340130001852587771283926991330896596337944558407305726232355982284131565281653953319958857607437392444910655870183872215432957943861682445617578002825499514052047681146691620204493728269534154861826421460796429238581188570694922752247355404189696,
  9840252538498050311038598319003060595434130171362078350153340721529621852698127059443427808136518848097701946472494016758681658964533287259712654450548516706003817052675341526968020472183415844556263935673051842956198118964911945877753273638592656673998486110208,
  95310280625526116339330957805468985327103718162670288139136118954084779328226267613075832296991222229458641917511803541563769961376521485398998825874997071139207053841904549671374315205603139252878316230860804715096216392798776562514213620513710196916224,
  1840221410322088059321082396339520167136583739818477073685708628246736182828310505614168712316016095898575456316583616998557313334596337778010542201427725908611376795674900017943757003487572393628974078978812050111981952502120477471764212166345783320248320,
  36657797206837313816628820125889804758669320371245377033212022746204934108223147949280840390018799455452635076968696405792502971708270252732111344524040858471908197336286454827846872085361552053189250661296980905600233613547502073603543345335307685855232,
  792058881701137009069169741461220479176092719323477678672631282690572744136883628837967707592796279748672934353329604109248172449515331488911291219861136229137746843298001673846477208424115008202353700319736896979152148708561581202443105950760960,
  355058433030715608871300270378033902386122067438743075974824058852843152622745799858500810256968759751077262855470655781289044251982811352613422614307340238614463337331840617661797781646064828644510026992785473497999636055123907318214559457607680,
  1119204130804394777749077824010215402097273279765388331841161618208837552091071315829707504141702432009881997757146794235164566431418430040682682549317015722090772122896656629953231388025559923091922036201183282861189167966768537951797248,
  2653229168706757650630424895250107771860482324113717318255160002189575137399154607620038548459166134456300317349922373706856500940228057797688408539846161255132043881461423814135255973558357302542159982193483805685768621484146688,
  1895163713718646481400799349533092900123185311165895789853972877726384261544500079172067253948698484969797163532850060272440645182461359800330083368372413556782746005279998680624610881822333312727744489531509399754251949146374144,
  16233844241702570048030058701731576342400597031197002608410781308475650917787069518435178717103132023599212748690697935054202456331486768948797167661069626979000941831025251461468865130130241026933283551646165951245201702912,
  26304793648732757300271612085567039783978742715577722093320845849918052862187608242954642274142968065676286293725345942571820997606151103720518884178248469577844920588460988633375759059516771931700739639684890624,
  36820951643962681062368164009475367734416992037532054145596211978793755000121527207412995109824926801901114139877707003531017723409137757850796365303362810809274929370836860712542404629578001203297145492567228416,
  842607929798058148564805897676094309206045129528225022129507892252172783396979830066351879674096175239874733771418872405780442729531570388380396810550378613703825455590216078331891793665291688775834927104,
  151415140258517079347751522851232726575258638368978207905313836103753898688379733403090248559440537873169722734478408174668161920339729023585546039080059305842345834563854700810411845768346262185181184,
  7080907841541016159940457325741079943120503878949516477781027436992895678185130837498773951251690930294225817426218862623572277558222149180872910136097471340165947843354385620407296230299602518016,
  1366352842107062392388025556073947853966712968589215407148644033098518450833033644544183606203498776576963637459847546126262574562772055572219629571068025953772786202452147649920511246336,
  2238903856575638541308863261998673051806454065486109677081268890578547785644086530242462875606344377450102882803274996078467574599332973524608124976876284565278309494397084246528117639741440,
  821595978134710947319625984756484606680467528773391197931585652494935990418882987834566829240210889939857721979336446733039567076358428900784746960523000498352746609413616564174848,
  1271825337319509597392826270427705638848139974557025591385931876527584566708937240510233652234853491599770918371937010594254851413001578370493783569790864587857639883407360,
  261871334293469297980087688080709655616698336421994363716433206406287554537324621482973334265646369098640156809176782781304926971986627261896757100937216,
  70295530291830197127594094814693263090273248495915191548499245738493652100550509184404893970797443794873283421648505451604454263487138898134623395991930139574272,
  491689299308115864761125834872306100080209566713102044306828933956279686107154170795403463454547211072672415298247140892295634281605050639841033379228424339456,
  995110745775973558452983226347811981258324523053083738067544635178351623939878753327275023820282784244824658898535918844568733680766139626593218409267200,
  12356258313025317189773072928517779746398405891633058140654323708982473354463594216271081945588018430372283772558238669426639724752142336,
  1365765177560798758738855754949636409206604032696124448176894523971990787138352622368933335198005242659546623637423928495087948363909045747187712,
  3634193640431831926245318666809366608297872315139569136363037292356523392153037299157848026748201106251918944508303069449775361428553728,
  145210270802815285828206214743551774556351194585494028090932166780678823946470914849698264348955940298643590624067061545347055616,
  50439266106628309652782796245203616982316531104545405325317505906038022839085510679889423558701698125444663505315692544,
  110956050538770614528533278606271996155833043583018708900549304327837089705275475096156040367837276749092018042479575040,
  263036769970589560233441840063979405592981657107338779821689779456080482709632915925718503843767035603275743232,
  187883419080486790245562859929676565113129832006172652016146570108341813928006240318181271822919445343547424768,
  13578452499452938036217838337733911505009008130064068689668210661104269637001044757858502131901574152192,
  2607406723814249218441710277686329276962093553644350303234074404965857220537459993142682976256,
  3650368494846104269033933850294303037118964980292495922565622824594542556359031529914897530880,
  130158815815308877875940833305314714306129428711440877091572643130587407485726271471616,
  9715254386507565147569555456352906516235795358257580386992695281236257267171660398592,
  919099708617756715015419886166941929144565404607874648275785784340571991572480,
  134799752719443362711283820115165282701832940678538839707658567548928,
  703144654635601329404733879527829185166919764805374732926976,
  1908238929428273057746212247965790078672115392340903031996416,
  15339921200756935184768801183399419070617953161445376,
  18119355499767615595171910175927999741820928,
  6968982973194460043892815980693287182794752,
  768975689732307855330516383152009968508083372032,
  3338646880134608231506913009961271296,
  3758019701863545307136,
  135399701236383287877828608,
  360287972068687872,
  26038239232,
  905432793088,
  0]

private def divisorAt (a b : ℕ) : ℕ := (divisorRows[a]?.getD 0 >>> (28*b)) % (2^28)

private def cellValid (a b : ℕ) : Bool :=
  let m := 2^a*3^b+1
  let d := divisorAt a b
  decide (a = 0 ∨ b = 0 ∨ 2^56 < m ∨ m ∈ candidates ∨ (1 < d ∧ d < m ∧ m % d = 0))

private def rowValid (a : ℕ) : Bool := (List.range 36).all (cellValid a)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rowsValid : (List.range 56).all rowValid=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem separatorsValid : chainValid candidates separators=true := by decide +kernel

private theorem listed {p a b : ℕ} (primeP : p.Prime) (ha : 0<a) (hb : 0<b)
    (form : p=2^a*3^b+1) (small : p≤2^56) : p∈candidates := by
  have pow2 : 2^a≤2^a*3^b := Nat.le_mul_of_pos_right _ (by positivity)
  have pow3 : 3^b≤2^a*3^b := Nat.le_mul_of_pos_left _ (by positivity)
  have ab : a<56 := by
    by_contra! h
    have big := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have bb : b<36 := by
    by_contra! h
    have big := Nat.pow_le_pow_right (by decide : 0<3) h
    have explicit : (2:ℕ)^56 < 3^36 := by decide
    omega
  have row := List.all_eq_true.mp rowsValid a (List.mem_range.mpr ab)
  have check : cellValid a b=true := List.all_eq_true.mp row b (List.mem_range.mpr bb)
  have verified := of_decide_eq_true check
  rcases verified with h | h | large | mem | ⟨gt,ltd,mod⟩
  · omega
  · omega
  · omega
  · exact form.symm ▸ mem
  · let d := divisorAt a b
    have dvd : d∣p := by rw [form]; exact Nat.dvd_of_mod_eq_zero mod
    rcases (Nat.dvd_prime primeP).mp dvd with one | equal
    · change 1<d at gt
      omega
    · change d<2^a*3^b+1 at ltd
      omega

private theorem finiteSeparators {p q a b c e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (apos : 0<a) (bpos : 0<b) (cpos : 0<c) (epos : 0<e)
    (pf : p=2^a*3^b+1) (qf : q=2^c*3^e+1) (lt : p<q) (cap : q≤2^56) :
    separated p q :=
  separated_of_mem (chainSound candidates separators separatorsValid)
    (listed hp apos bpos pf (lt.le.trans cap)) (listed hq cpos epos qf cap) lt

private theorem aligned {p q a b c e : ℕ} (pf : p=2^a*3^b+1) (qf : q=2^c*3^e+1)
    (p5 : 5≤p) (lt : p<q) (upper : q≤2*p) (ac : a≤c) (be : b≤e) : b=e ∧ c=a+1 ∧ q=2*p-1 := by
  have bEq : b=e := by
    by_contra diff
    have three : 3^b*3≤3^e := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have two : 2^a≤2^c := Nat.pow_le_pow_right (by decide) ac
    have cmp := Nat.mul_le_mul two three
    have pos : 0<2^a*3^b := by positivity
    rw [← Nat.mul_assoc] at cmp
    omega
  subst e
  have alt : a<c := by
    by_contra! h
    have same : a=c := by omega
    rw [same, ← qf] at pf
    omega
  have cEq : c=a+1 := by
    by_contra diff
    have four : 2^a*4≤2^c := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have cmp := Nat.mul_le_mul_right (3^b) four
    rw [Nat.mul_right_comm] at cmp
    have pos : 0<2^a*3^b := by positivity
    omega
  refine ⟨rfl,cEq,?_⟩
  rw [cEq,pow_succ,Nat.mul_right_comm] at qf
  omega

end SmoothPrimeGap

namespace OMA.R_oeis_a105403_R1_H2_R1_H1_R1

open OMA.S_oeis_a105403 OMA.R_oeis_a105403_R1_H2_R1 SmoothPrimeGap LargePrimeSeparator

/-- A larger exponent of two must compensate for a smaller exponent of three. -/
def H1 : Prop := ∀ a b c e : ℕ, 0<a → 0<e → a<c → e<b →
  let p := 2^a*3^b+1
  let q := 2^c*3^e+1
  2^55<p → p<q → q≤2*p → p.Prime → q.Prime → separated p q

/-- A larger exponent of three must compensate for a smaller exponent of two. -/
def H2 : Prop := ∀ a b c e : ℕ, 0<c → 0<b → c<a → b<e →
  let p := 2^a*3^b+1
  let q := 2^c*3^e+1
  2^55<p → p<q → q≤2*p → p.Prime → q.Prime → separated p q

theorem main : H1 → H2 → OMA.R_oeis_a105403_R1_H2_R1.H1 := by
  intro twoTail threeTail n hn
  let p := prime n
  let q := prime (n+1)
  let d := (p-1).gcd (q-p)
  change gpf d=3 → gpf ((p-1)/d)≤3 → gpf ((q-1)/d)≤3 → _
  intro g left right
  obtain ⟨hp,hq,small,pq,upper,noInterior⟩ := consecutive n hn
  change p.Prime at hp
  change q.Prime at hq
  change 5≤p at small
  change p<q at pq
  change q≤2*p at upper
  change ∀ r, p<r → r<q → ¬ Nat.Prime r at noInterior
  have leftD : d∣p-1 := Nat.gcd_dvd_left _ _
  have rightD : d∣q-1 := by
    dsimp [d]
    rw [common_divisor hp.pos pq]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨a,b,apos,bpos,pf⟩ := smoothPredecessor hp (by omega) leftD g left
  obtain ⟨c,e,cpos,epos,qf⟩ := smoothPredecessor hq (by omega) rightD g right
  suffices separated p q by
    obtain ⟨r,hr,lo,hi⟩ := this
    exact (noInterior r lo hi hr).elim
  by_cases low : p≤2^55
  · have cap : q≤2^56 := by omega
    exact finiteSeparators hp hq apos bpos cpos epos pf qf pq cap
  by_cases ac : a≤c
  · by_cases be : b≤e
    · obtain ⟨_,_,doubled⟩ := aligned pf qf small pq upper ac be
      obtain ⟨r,hr,lo,hi⟩ := primeBeforeDoubleMinusOne p (by omega)
      exact ⟨r,hr,lo,doubled.symm ▸ hi⟩
    · have alt : a<c := by
        by_contra! rev
        have same : a=c := by omega
        have le := Nat.pow_le_pow_right (by decide : 0<3) (show e≤b by omega)
        have cmp := Nat.mul_le_mul_left (2^a) le
        rw [←same] at qf
        omega
      rw [pf] at hp
      rw [qf] at hq
      rw [pf,qf] at pq upper ⊢
      exact twoTail a b c e apos epos alt (by omega) (pf ▸ lt_of_not_ge low) pq upper hp hq
  · have blt : b<e := by
      by_contra! rev
      have l2 := Nat.pow_le_pow_right (by decide : 0<2) (show c≤a by omega)
      have l3 := Nat.pow_le_pow_right (by decide : 0<3) rev
      have cmp := Nat.mul_le_mul l2 l3
      omega
    rw [pf] at hp
    rw [qf] at hq
    rw [pf,qf] at pq upper ⊢
    exact threeTail a b c e cpos bpos (by omega) blt (pf ▸ lt_of_not_ge low) pq upper hp hq

end OMA.R_oeis_a105403_R1_H2_R1_H1_R1
