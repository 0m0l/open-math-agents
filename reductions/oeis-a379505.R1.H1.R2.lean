import OMAReductions.R_oeis_a379505_R1
import Mathlib

-- Reduction oeis-a379505.R1.H1.R2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A379505
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d727bce2bce264edbd6c89698217bd965a34169/reductions/oeis-a379505.R1.lean

/-!
# Exchanging binary chains of divisors

Write n = A*m where A is a power of two and m is odd.
I prove the unconditional theorem necessary below. When m > 1,
uniqueness requires m to be a square with at least two distinct
prime factors. Moreover if m is deficient, every prime factor of
m must exceed A.

The key exchange uses the two chains based at m and d, where
m = d*p and d,p > 1. Each chain admits all binary coefficients
from 0 through 2A-1. A proper split of the first chain permits
a carry or a borrow against the second if p ≤ A. The divisor 2
is untouched, ruling out a mere exchange of the two sides.
Deficiency of m forces a proper split of the first chain.

For m a power of a prime p > A, reduction modulo p determines
the entire contribution A of the powers of two and the extra 1.
For even n this contribution can be made with zero or two ones.
The odd case follows by the divisor sum bound.

The three remaining cases still contain difficult questions
about almost perfect and quasiperfect numbers.
-/

namespace OMA.R_oeis_a379505_R1_H1_R2

open Finset OMA.S_oeis_a379505

/-- Odd squares with at least two distinct prime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) →
    2*m ≤ m.divisors.sum id+1 → a m ≠ 1

/-- The odd part is abundant. -/
def H2 : Prop :=
  ∀ k m : ℕ, 0 < k → 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) →
    2*m < m.divisors.sum id → a (2^k*m) ≠ 1

/-- A deficient odd part with no small prime factor. -/
def H3 : Prop :=
  ∀ k m : ℕ, 0 < k → 1 < m → Odd m → IsSquare m →
    (∀ p j : ℕ, p.Prime → m ≠ p^j) →
    2^k < m.minFac → m.divisors.sum id < 2*m →
    2*(2^k*m) ≤ (2*2^k-1)*m.divisors.sum id+1 → a (2^k*m) ≠ 1

/-- Choose the side containing the largest divisor. Any other
balanced choice must either be that side or be its complement. -/
theorem rigid {n : ℕ} (hn : 1 < n) (ha : a n=1) :
    let B := n.divisors.erase 1
    ∃ q : ℕ, ∃ S : Finset ℕ, q ≤ 2 ∧ S ⊆ B ∧ n ∈ S ∧
      2*(q+S.sum id)=n.divisors.sum id+1 ∧
      ∀ (r : ℕ) (T : Finset ℕ), r ≤ 2 → T ⊆ B →
        2*(r+T.sum id)=n.divisors.sum id+1 →
        (r=q ∧ T=S) ∨ (r+q=2 ∧ T=B \ S) := by
  intro B
  have hn' : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  have mem : n ∈ B := mem_erase.mpr ⟨hn',Nat.mem_divisors_self _ hn0⟩
  unfold a at ha
  rw [if_neg hn',card_eq_one] at ha
  obtain ⟨⟨q,A⟩,unique⟩ := ha
  have good : (q,A) ∈ (Finset.product (range 3) (freeDivisors n).powerset).filter
      (fun z => 2*(z.1+n+z.2.sum id)=n.divisors.sum id+1) := by
    rw [unique]
    simp
  obtain ⟨memb,bal⟩ := Finset.mem_filter.mp good
  have hq : q < 3 := mem_range.mp (Finset.mem_product.mp memb).1
  have hA := Finset.mem_powerset.mp (Finset.mem_product.mp memb).2
  dsimp only at bal
  change A ⊆ B.erase n at hA
  have an : n ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
  have main (r : ℕ) (T : Finset ℕ) (hr : r ≤ 2) (ht : T ⊆ B)
      (eq : 2*(r+T.sum id)=n.divisors.sum id+1) (h : n ∈ T) :
      r=q ∧ T=insert n A := by
    have sub : T.erase n ⊆ freeDivisors n := erase_subset_erase n ht
    have chk : (r,T.erase n) ∈ (Finset.product (range 3) (freeDivisors n).powerset).filter
        (fun z => 2*(z.1+n+z.2.sum id)=n.divisors.sum id+1) := by
      apply mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨mem_range.mpr (by omega),mem_powerset.mpr sub⟩,?_⟩
      have er : (T.erase n).sum id+n=T.sum id := sum_erase_add _ id h
      change 2*(r+n+(T.erase n).sum id)=n.divisors.sum id+1
      omega
    rw [unique,mem_singleton,Prod.mk.injEq] at chk
    exact ⟨chk.1,by rw [←chk.2,insert_erase h]⟩
  refine ⟨q,insert n A,by omega,insert_subset mem (hA.trans (erase_subset _ _)),
    mem_insert_self _ _,?_,?_⟩
  · rw [sum_insert an]
    simpa only [id,add_assoc] using bal
  intro r T hr ht he
  by_cases h : n ∈ T
  · exact .inl (main r T hr ht he h)
  have comp := main (2-r) (B \ T) (by omega) sdiff_subset
    (by
      have h₁ : (B \ T).sum id+T.sum id=B.sum id := sum_sdiff ht
      have h₂ : B.sum id+1=n.divisors.sum id :=
        sum_erase_add _ id (Nat.one_mem_divisors.mpr hn0)
      omega) (mem_sdiff.mpr ⟨mem,h⟩)
  right
  refine ⟨by omega,?_⟩
  rw [← comp.2]
  ext i
  simp only [mem_sdiff]
  exact ⟨fun hi => ⟨ht hi,fun w => w.2 hi⟩, fun w => by
    by_contra k
    exact w.2 ⟨w.1,k⟩⟩

private theorem binary_sum (k : ℕ) : (2^k : ℕ).divisors.sum id+1=2*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.sum_divisors_prime_pow (f:=id) Nat.prime_two,Finset.sum_range_succ]
    rw [Nat.sum_divisors_prime_pow (f:=id) Nat.prime_two] at ih
    dsimp only [id] at ih ⊢
    rw [pow_succ]
    omega

private theorem binary (k t : ℕ) (ht : t < 2*2^k) :
    ∃ T ⊆ (2^k : ℕ).divisors, T.sum id=t := by
  induction k generalizing t with
  | zero =>
    norm_num at ht
    interval_cases t
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ k ih =>
    have hp : 0 < 2^(k+1) := by positivity
    have sub : (2^k : ℕ).divisors ⊆ (2^(k+1) : ℕ).divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hi).trans (pow_dvd_pow _ (by omega)),hp.ne'⟩
    by_cases he : t < 2^(k+1)
    · obtain ⟨T,hT,e⟩ := ih t (by rwa [←pow_succ'])
      exact ⟨T,hT.trans sub,e⟩
    obtain ⟨T,hT,e⟩ := ih (t-2^(k+1)) (by rw [←pow_succ']; omega)
    have miss : 2^(k+1) ∉ T := by
      intro h
      have := Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors (hT h))
      rw [pow_succ] at this
      have : 0 < 2^k := by positivity
      omega
    refine ⟨insert (2^(k+1)) T,insert_subset (Nat.mem_divisors_self _ hp.ne') (hT.trans sub),?_⟩
    rw [sum_insert miss,e,id]
    omega

private theorem chains (u k : ℕ) (hu : 0 < u) :
    ∃ U : Finset ℕ,
      (∀ x, x ∈ U ↔ ∃ i ≤ k, u*2^i=x) ∧
      U.sum id+u = u*(2*2^k) ∧
      (∀ S : Finset ℕ, u ∣ (S ∩ U).sum id) ∧
      (∀ j < 2*2^k, ∃ T ⊆ U, T.sum id=u*j) := by
  let f := fun i : ℕ => u*i
  have hf : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hu e
  have each (D : Finset ℕ) : (D.image f).sum id = u*D.sum id := by
    rw [sum_image hf.injOn,Finset.mul_sum]
    rfl
  refine ⟨(2^k : ℕ).divisors.image f,?_,?_,?_,?_⟩
  · intro x
    simp only [mem_image,Nat.mem_divisors_prime_pow Nat.prime_two]
    constructor
    · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
      exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨2^i,⟨i,h,rfl⟩,rfl⟩
  · rw [each,← binary_sum k,mul_add,mul_one]
  · intro S
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact dvd_mul_right _ _
  · intro j hj
    obtain ⟨T,hT,e⟩ := binary _ _ hj
    exact ⟨T.image f,image_mono f hT,(each T).trans (congrArg (u*·) e)⟩

private theorem replace_part {B S W A : Finset ℕ}
    (s : S ⊆ B) (w : W ⊆ B) (sub : A ⊆ W) :
    ∃ T ⊆ B, T.sum id=A.sum id+(S \ W).sum id ∧
      (∀ x ∈ W, x ∈ T ↔ x ∈ A) ∧ (∀ x ∉ W, x ∈ T ↔ x ∈ S) := by
  refine ⟨A ∪ (S \ W),?_,?_,?_,?_⟩
  · exact union_subset (sub.trans w) (sdiff_subset.trans s)
  · apply sum_union
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (sub hx)
  · intro x hx
    simp [hx]
  · intro x hx
    have : x ∉ A := fun h => hx (sub h)
    simp [hx,this]

private theorem exchange {n q u v h p : ℕ} {B S U V : Finset ℕ}
    (su : U ⊆ B) (sv : V ⊆ B) (st : S ⊆ B) (ds : Disjoint U V)
    (two : 2 ∈ B) (keep : 2 ∉ U ∪ V) (q2 : q ≤ 2)
    (bal : 2*(q+S.sum id)=n.divisors.sum id+1)
    (uniq : ∀ (r : ℕ) (T : Finset ℕ), r ≤ 2 → T ⊆ B →
      2*(r+T.sum id)=n.divisors.sum id+1 → (r=q ∧ T=S) ∨ (r+q=2 ∧ T=B \ S))
    (ratio : u=v*p) (pu : 0 < u) (small : 2*p ≤ h)
    (du : u ∣ (S ∩ U).sum id) (dv : v ∣ (S ∩ V).sum id)
    (hu : ∀ j < h, ∃ A ⊆ U, A.sum id=u*j)
    (hv : ∀ j < h, ∃ A ⊆ V, A.sum id=v*j)
    (lo : 0 < (S ∩ U).sum id) (hi : (S ∩ U).sum id+u < u*h)
    (top : (S ∩ V).sum id < v*h) : False := by
  obtain ⟨i,ei⟩ := du
  obtain ⟨j,ej⟩ := dv
  rw [ei] at lo hi
  rw [ej] at top
  have pos : 0 < i := Nat.pos_of_mul_pos_left lo
  have up : i+1 < h := Nat.lt_of_mul_lt_mul_left (by rwa [mul_add,mul_one])
  have vup : j < h := Nat.lt_of_mul_lt_mul_left top
  obtain ⟨i',j',hi',hj',hne,eq⟩ :
      ∃ i' j', i'<h ∧ j'<h ∧ i'≠i ∧ u*i'+v*j'=u*i+v*j := by
    by_cases g : p ≤ j
    · refine ⟨i+1,j-p,up,by omega,by omega,?_⟩
      rw [mul_add,mul_one,← show p+(j-p)=j by omega]
      rw [Nat.add_sub_cancel_left,mul_add,←ratio]
      omega
    · refine ⟨i-1,j+p,by omega,by omega,by omega,?_⟩
      have e : u*(i-1)+u=u*i := by rw [←Nat.mul_succ,show (i-1).succ=i by omega]
      rw [mul_add,←ratio]
      omega
  obtain ⟨A,hA,a⟩ := hu i' hi'
  obtain ⟨C,hC,c⟩ := hv j' hj'
  obtain ⟨T,sub,sm,inside,outside⟩ :=
    replace_part st (union_subset su sv) (union_subset_union hA hC)
  have eqT : T.sum id=S.sum id := by
    rw [sm,sum_union (ds.mono hA hC),a,c,eq,←ei,←ej]
    have sum := sum_inter_add_sum_sdiff S (U ∪ V) id
    rw [inter_union_distrib_left,sum_union (ds.mono inter_subset_right inter_subset_right)] at sum
    exact sum
  rcases uniq q T q2 sub (by rwa [eqT]) with H|H
  · have eqU : S ∩ U = A := by
      rw [←H.2]
      ext x
      by_cases h : x ∈ U
      · rw [mem_inter,inside _ (mem_union_left _ h),mem_union]
        have miss : x ∉ C := fun w => disjoint_left.mp ds h (hC w)
        simp [h,miss]
      · have : x ∉ A := fun w => h (hA w)
        simp [h,this]
    rw [eqU,a] at ei
    exact hne (Nat.eq_of_mul_eq_mul_left pu ei)
  · have e := outside 2 keep
    rw [H.2,mem_sdiff] at e
    tauto

/- If the odd part is deficient and the power of two is at least
one of its proper nontrivial factors, uniqueness is impossible. -/
set_option maxHeartbeats 1300000 in
theorem small_factor {k m p d : ℕ} (hk : 0 < k) (odd : Odd m)
    (hp : 1 < p) (hd : 1 < d) (fac : m=d*p)
    (tiny : p ≤ 2^k) (deficient : m.divisors.sum id < 2*m) :
    a (2^k*m) ≠ 1 := by
  intro ha
  have hm : 1 < m := by rw [fac];exact one_lt_mul_of_lt_of_le hd (by omega)
  have km : 2 ≤ 2^k := le_trans hp tiny
  let n := 2^k*m
  have big : 1 < n := one_lt_mul_of_lt_of_le km (by omega)
  let B := n.divisors.erase 1
  have cp : Nat.Coprime m (2^k) := (Nat.coprime_two_right.mpr odd).pow_right _
  have ddiv : d ∣ m := ⟨p,fac⟩
  have pdiv : p ∣ m := ⟨d,by rw [fac,mul_comm]⟩
  have ex (u : ℕ) (hu : 1 < u) (dv : u ∣ m) {U : Finset ℕ}
      (hu' : ∀ x, x ∈ U ↔ ∃ i ≤ k, u*2^i=x) : U ⊆ B ∧ 2 ∉ U := by
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := (hu' x).mp hx
      have h : u ≤ u*2^i := Nat.le_mul_of_pos_right _ (by positivity)
      refine mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩
      unfold n
      rw [mul_comm u]
      exact mul_dvd_mul (pow_dvd_pow _ hi) dv
    · intro h
      obtain ⟨i,_,eq⟩ := (hu' 2).mp h
      have h2 : u ∣ 2 := ⟨_,eq.symm⟩
      have := Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr odd) dv h2
      omega
  obtain ⟨U,hU,sU,du,au⟩ := chains m k (by omega)
  obtain ⟨V,hV,sV,dv,av⟩ := chains d k (by omega)
  obtain ⟨su,tu⟩ := ex m hm dvd_rfl hU
  obtain ⟨sv,tv⟩ := ex d hd ddiv hV
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := (hU _).mp hx
    obtain ⟨j,hj,t⟩ := (hV _).mp hy
    rw [fac,mul_assoc] at t
    have h : 2^j=p*2^i := Nat.eq_of_mul_eq_mul_left (by omega) t
    have pm : p ∣ 2^k := dvd_trans (show p ∣ 2^j from ⟨_,h⟩) (pow_dvd_pow _ hj)
    exact (ne_of_gt hp) (Nat.eq_one_of_dvd_coprimes cp pdiv pm)
  have two : 2 ∈ B := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr
    ⟨dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') m,by omega⟩⟩
  obtain ⟨q,S,hq,s,top,bal,uniq⟩ := rigid big ha
  have sigma : n.divisors.sum id=(2^k : ℕ).divisors.sum id*m.divisors.sum id :=
    cp.symm.sum_divisors_mul
  have higher : n.divisors.sum id+1 < 2*U.sum id := by
    rw [sigma]
    have e := binary_sum k
    have r := Nat.mul_le_mul_left ((2^k : ℕ).divisors.sum id) deficient
    nlinarith
  have sub : (S ∩ U).sum id ≤ S.sum id := sum_le_sum_of_subset inter_subset_left
  have lo : 0 < (S ∩ U).sum id := by
    have sn : {n} ⊆ S ∩ U := singleton_subset_iff.mpr
      (mem_inter.mpr ⟨top,(hU n).mpr ⟨k,le_rfl,mul_comm _ _⟩⟩)
    have h : n ≤ (S ∩ U).sum id := by
      have hsum : ({n} : Finset ℕ).sum id ≤ (S ∩ U).sum id := sum_le_sum_of_subset sn
      rw [sum_singleton] at hsum
      exact hsum
    omega
  have leV : (S ∩ V).sum id ≤ V.sum id := sum_le_sum_of_subset inter_subset_right
  exact exchange su sv s dis two (by simp [tu,tv]) hq bal uniq fac (by omega)
    (Nat.mul_le_mul_left 2 tiny) (du S) (dv S) au av lo (by omega) (by omega)

/- With just one odd prime, reduction modulo that prime pins down
the contribution of the powers of two. The two copies of one are
indistinguishable, but zero copies and two copies give different sides. -/
set_option maxHeartbeats 1800000 in
theorem large_prime {k m p j : ℕ} (hm : 1 < m)
    (prime : p.Prime) (eq : m=p^j) (large : 2^(k+1) < p) :
    a (2^(k+1)*m) ≠ 1 := by
  intro ha
  let A := 2^(k+1)
  let n := A*m
  have two : 2 ≤ A := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ (Nat.zero_le k))
  have big : 1 < n := one_lt_mul_of_lt_of_le two (by omega)
  have an : A<n := lt_mul_of_one_lt_right (by omega) hm
  have po : Odd p := prime.odd_of_ne_two (by omega)
  let B := n.divisors.erase 1
  obtain ⟨q,S,hq,ss,top,bal,uniq⟩ := rigid big ha
  obtain ⟨U,hU,sumU,_,realize⟩ := chains 2 k (by decide)
  have size : U.sum id+2=2*A := by simpa only [A,pow_succ'] using sumU
  have hu : U ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (hU x).mp hx
    have m2 : 2 ≤ 2*2^i := Nat.le_mul_of_pos_right _ (by positivity)
    refine mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩
    apply dvd_mul_of_dvd_left
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have nu : n ∉ U := by
    intro h
    obtain ⟨i,hi,e⟩ := (hU n).mp h
    have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ hi)
    rw [pow_succ',e] at g
    omega
  have dv (T : Finset ℕ) (ht : T ⊆ B) : p ∣ (T \ U).sum id := by
    apply Finset.dvd_sum
    intro x h
    obtain ⟨mem,miss⟩ := mem_sdiff.mp h
    have xx : x ∈ B := ht mem
    rw [show B=n.divisors.erase 1 from rfl,mem_erase] at xx
    change p ∣ x
    by_contra hp
    have dx : x ∣ A*p^j := by rw [←eq];exact Nat.dvd_of_mem_divisors xx.2
    have da := (prime.coprime_pow_of_not_dvd hp).dvd_of_dvd_mul_right dx
    obtain ⟨r,hr,er⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp da
    cases r with
    | zero => exact xx.1 er
    | succ r => exact miss ((hU x).mpr ⟨r,by omega,by rw [←pow_succ',er]⟩)
  have total : B.sum id+2=n.divisors.sum id+1 := by
    have er : B.sum id+1=n.divisors.sum id := sum_erase_add _ id
      (Nat.one_mem_divisors.mpr (show n≠0 by omega))
    omega
  have dec : (S ∩ U).sum id + (S \ U).sum id=S.sum id :=
    sum_inter_add_sum_sdiff S U id
  have cmp : (B \ U).sum id+U.sum id=B.sum id := sum_sdiff hu
  have cong : 2*(q+(S ∩ U).sum id) ≡ 2*A [MOD p] := by
    have c1 := (Nat.modEq_zero_iff_dvd.mpr (dv S ss)).add_left (q+(S ∩ U).sum id)
    have c2 := (Nat.modEq_zero_iff_dvd.mpr (dv B (by exact Subset.rfl))).add_right (U.sum id+2)
    have z : 2*(q+(S ∩ U).sum id+(S \ U).sum id) = (B \ U).sum id+(U.sum id+2) := by omega
    rw [add_zero] at c1
    rw [zero_add] at c2
    have h := c1.symm.mul_left 2
    rw [z] at h
    exact (h.trans c2).trans (by rw [size])
  have same : q+(S ∩ U).sum id=A := by
    have w := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr po).gcd_eq_one cong
    have bound : (S ∩ U).sum id ≤ U.sum id := sum_le_sum_of_subset inter_subset_right
    exact le_antisymm (w.le_of_lt_add (by omega)) (w.symm.le_of_lt_add (by omega))
  have pa : A=2*2^k := pow_succ' _ _
  have vk : 0<2^k := by positivity
  have alt (r i : ℕ) (hr : r≤2) (hi : i<2*2^k) (e : r+2*i=A) : r=q := by
    obtain ⟨U',sub,e'⟩ := realize i hi
    obtain ⟨T,ht,sm,_,out⟩ := replace_part ss hu sub
    rcases uniq r T hr ht (by omega) with h|h
    · exact h.1
    have he := (out n nu).mpr top
    rw [h.2,mem_sdiff] at he
    exact (he.2 top).elim
  have z := alt 0 (2^k) (by omega) (by omega) (by omega)
  have t := alt 2 (2^k-1) (by omega) (by omega) (by omega)
  omega

/-- Pairing complementary divisors of an odd number. -/
theorem odd_sigma_square {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (h : m.divisors.sum id % 2=1) : IsSquare m := by
  by_contra ns
  let f : ℕ → ℕ := fun i => if i < m/i then 1 else 0
  have ev : m.divisors.card=2*m.divisors.sum f := by
    calc
      _ = ∑ _i ∈ m.divisors, (1:ℕ) := by simp
      _ = ∑ i ∈ m.divisors, (f (m/i) + f i) := by
        apply sum_congr rfl
        intro i hi
        have d := Nat.dvd_of_mem_divisors hi
        have ne : i ≠ m/i := by
          intro eq
          exact ns ⟨i,by simpa only [←eq] using (Nat.mul_div_cancel' d).symm⟩
        simp only [f,Nat.div_div_self d (by omega)]
        split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib,Nat.sum_div_divisors,two_mul]
  have mod : m.divisors.sum id%2=m.divisors.card%2 := by
    rw [sum_nat_mod]
    have eq : (∑ i ∈ m.divisors, id i%2) = ∑ _i ∈ m.divisors, (1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      exact Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hi))
    rw [eq]
    simp
  omega

private theorem need {k m : ℕ} (hm : 1 < m) (odd : Odd m) (ha : a (2^k*m)=1) :
    m.divisors.sum id%2=1 ∧ 2*(2^k*m) ≤ (2*2^k-1)*m.divisors.sum id+1 := by
  let n := 2^k*m
  have big : 1 < n := by
    unfold n
    exact lt_of_lt_of_le hm (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨q,S,_,_,top,eq,_⟩ := rigid big ha
  have le : ({n} : Finset ℕ).sum id ≤ S.sum id :=
    sum_le_sum_of_subset (singleton_subset_iff.mpr top)
  rw [sum_singleton,id] at le
  have sig : n.divisors.sum id=(2^k : ℕ).divisors.sum id*m.divisors.sum id :=
    ((Nat.coprime_two_left.mpr odd).pow_left k).sum_divisors_mul
  rw [sig] at eq
  have e := binary_sum k
  constructor
  · have z : ((2^k : ℕ).divisors.sum id*m.divisors.sum id)%2=1 := by omega
    rw [Nat.mul_mod,show (2^k : ℕ).divisors.sum id%2=1 by omega,one_mul,Nat.mod_mod] at z
    exact z
  · change 2*n ≤ _
    rw [show 2*2^k-1=(2^k : ℕ).divisors.sum id by omega]
    omega

private theorem thin {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (j : ℕ) :
    2*(p^j).divisors.sum id+1 ≤ 3*p^j := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have bound : 3*p^j ≤ p^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ h3
    dsimp only [id] at ih ⊢
    omega

private theorem composite_step {k m : ℕ} (hk : 0 < k) (hm : 1 < m) (odd : Odd m)
    (ha : a (2^k*m)=1) (deficient : m.divisors.sum id < 2*m) (p : ℕ)
    (hp : p.Prime) (dv : p ∣ m) : 2^k < p := by
  by_contra! h
  obtain ⟨d,e⟩ := dv
  have hd : 1 < d := by
    by_contra! h'
    have d1 : d=1 := by
      have h0 : d≠0 := by intro w;rw [w,mul_zero] at e;omega
      omega
    rw [d1,mul_one] at e
    have r := (need hm odd ha).1
    have em : m.divisors.sum id=1+m := by
      have pr : m.Prime := e.symm ▸ hp
      rw [pr.divisors,sum_insert (by simp [ne_of_lt hm]),sum_singleton,id,id]
    have := Nat.odd_iff.mp odd
    omega
  exact small_factor hk odd hp.one_lt hd (e.trans (mul_comm _ _)) h deficient ha

/-- An unconditional restriction on the odd part of a number with
a unique partition, including the case of odd n. -/
theorem necessary {k m : ℕ} (hm : 1 < m) (odd : Odd m) (ha : a (2^k*m)=1) :
    IsSquare m ∧ (∀ p j : ℕ, p.Prime → m≠p^j) ∧
    2*(2^k*m) ≤ (2*2^k-1)*m.divisors.sum id+1 ∧
    (2*m < m.divisors.sum id ∨
      (m.divisors.sum id < 2*m ∧ 2^k < m.minFac)) := by
  obtain ⟨par,limit⟩ := need hm odd ha
  have sq := odd_sigma_square hm odd par
  have multi : ∀ p j : ℕ, p.Prime → m ≠ p^j := by
    intro p j hp eq
    have j0 : j≠0 := by intro g;rw [g,pow_zero] at eq;omega
    have dv : p ∣ m := eq.symm ▸ dvd_pow_self _ j0
    have bound : 2*m.divisors.sum id+1 ≤ 3*m := by
      rw [eq]; exact thin hp (hp.odd_iff.mp (odd.of_dvd_nat dv)) j
    cases k with
    | zero =>
      have h0 : 2*m ≤ m.divisors.sum id+1 := by simpa only [pow_zero,one_mul,mul_one,show (2:ℕ)-1=1 by decide] using limit
      omega
    | succ k =>
      have high := composite_step (by omega) hm odd ha (by omega) p hp dv
      exact large_prime hm hp eq high ha
  refine ⟨sq,multi,limit,?_⟩
  rcases lt_or_ge (2*m) (m.divisors.sum id) with ab|le
  · exact .inl ab
  have defic : m.divisors.sum id < 2*m := by omega
  right
  refine ⟨defic,?_⟩
  have prime := Nat.minFac_prime (show m≠1 by omega)
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [pow_zero]
    exact prime.one_lt
  exact composite_step hk hm odd ha defic _ prime (Nat.minFac_dvd m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379505_R1.H1 := by
  intro h1 h2 h3 n hn ha
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n≠0 by omega)
  by_cases e : m=1
  · exact ⟨k,by rw [e,mul_one]⟩
  have hm : 1 < m := by have := Nat.odd_iff.mp odd;omega
  obtain ⟨sq,multi,limit,rest⟩ := necessary hm odd ha
  exfalso
  cases k with
  | zero =>
    simp only [pow_zero,mul_one,one_mul] at ha limit
    exact h1 m hm odd sq multi (by simpa using limit) ha
  | succ k =>
    rcases rest with ab|⟨defic,big⟩
    · exact h2 _ _ (by omega) hm odd sq multi ab ha
    · exact h3 _ _ (by omega) hm odd sq multi big defic limit ha

end OMA.R_oeis_a379505_R1_H1_R2
