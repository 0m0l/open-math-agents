import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-! A multiplicative weight on prime factors bounds the abundance of the remaining primes. -/
namespace PP77NoSmallSuppliers
open Finset

def ordinary (n : ℕ) : ℚ := 1 + 1 / ((n-1 : ℕ) : ℚ)
def table : ℕ → ℚ
  | 2 => 1
  | 3 => 161/160
  | 5 => 2
  | 7 => 2
  | 11 => 2
  | 13 => 1061333/1048576
  | 17 => 2
  | 19 => 28/27
  | 23 => 2
  | 29 => 263279/262144
  | 31 => 2
  | 37 => 265865/262144
  | 41 => 528315/524288
  | 43 => 2
  | 47 => 1051373/1048576
  | 53 => 1058563/1048576
  | 59 => 2049/2048
  | 61 => 263223/262144
  | 67 => 2
  | 71 => 1056013/1048576
  | 73 => 2049/2048
  | 83 => 2
  | 89 => 1050051/1048576
  | 101 => 2049/2048
  | 103 => 131391/131072
  | 107 => 2049/2048
  | 109 => 2049/2048
  | 113 => 2049/2048
  | 127 => 2049/2048
  | 131 => 526297/524288
  | 137 => 1052417/1048576
  | 149 => 1049457/1048576
  | 151 => 2049/2048
  | 163 => 1050187/1048576
  | 167 => 524681/524288
  | 173 => 32863/32768
  | 179 => 2049/2048
  | 257 => 1501/1500
  | 331 => 2
  | 661 => 2
  | n => ordinary n

def weight (n : ℕ) : ℚ := if n ≤ 661 then max 1 (table n) else ordinary n

def bonus : ℕ → ℚ
  | 37 => 1053195/1048576
  | 47 => 533537/524288
  | 53 => 264641/262144
  | 71 => 1057625/1048576
  | 103 => 1048577/1048576
  | 127 => 1057349/1048576
  | 191 => 1053033/1048576
  | _ => 1

def exceptions : Finset ℕ := {37,47,53,71,103,127,191}
def banned : Finset ℕ := {2,3,5,7,11,17,19,23,31,43,67,83,257,331,661}

def mass (n : ℕ) : ℚ := if n=0 then 0 else (n.primeFactorsList.map weight).prod

theorem weight_ge (n : ℕ) : 1 ≤ weight n := by
  unfold weight
  split
  · exact le_max_left _ _
  · unfold ordinary
    exact le_add_of_nonneg_right (by positivity)

theorem mass_mul (a b : ℕ) : mass (a*b) = mass a * mass b := by
  by_cases ha : a = 0
  · simp [ha,mass]
  by_cases hb : b = 0
  · simp [hb,mass]
  simp only [mass, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  have e := (Nat.perm_primeFactorsList_mul ha hb).map weight
  simpa using e.prod_eq

def Φ : ℕ →* ℚ where
  toFun := mass
  map_one' := by simp [mass]
  map_mul' := mass_mul

theorem prime_weight {p : ℕ} (h : p.Prime) : Φ p = weight p := by
  change mass p = _
  simp [mass, h.ne_zero,Nat.primeFactorsList_prime h]

theorem mass_one_le (n : ℕ) (hn : n ≠ 0) : 1 ≤ Φ n := by
  change 1 ≤ mass n
  rw [mass,if_neg hn]
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (weight_ge p) ih

theorem weight_divisor {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n) : weight p ≤ Φ n := by
  obtain ⟨k,rfl⟩ := h
  rw [map_mul,prime_weight hp]
  have := mass_one_le k (fun h => hn (by simp [h]))
  have := weight_ge p
  nlinarith

def floorCheck (p : ℕ) : Bool := decide (3≤p → (4098:ℚ)/4096 ≤ weight p)

end PP77NoSmallSuppliers

namespace PP77NoSmallSuppliers
open Finset

def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => n
  | f+1,k => if n<k*k then n else if n%k=0 then k else trial n f (k+2)
theorem trial_exact (n f k : ℕ) (h : n < (k+2*f)^2) : trial n f k = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,pow_two] at h
    rw [Nat.minFacAux]
    simp [trial,h]
  | succ f ih =>
    rw [trial,Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> first | rfl | apply ih; convert h using 2 <;> ring

def fastFactor (n : ℕ) := if n%2=0 then 2 else trial n 32 3
theorem fastFactor_eq (n : ℕ) (hn : n≤4097) : fastFactor n = n.minFac := by
  unfold fastFactor Nat.minFac
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · exact trial_exact _ _ _ (by norm_num; omega)

def fastMass : ℕ → ℕ → ℚ
  | 0,_ => 1
  | f+1,n => if n≤1 then 1 else weight (fastFactor n) * fastMass f (n / fastFactor n)

theorem fastMass_eq (f n : ℕ) (hn : 0<n) (small : n≤4097) (bound : n<2^(f+1)) :
    fastMass f n = Φ n := by
  induction f generalizing n with
  | zero =>
    norm_num at bound
    have : n=1 := by omega
    simp [this,fastMass]
  | succ f ih =>
    rw [fastMass]
    split
    · have : n=1 := by omega
      simp [this]
    · rename_i high
      rw [fastFactor_eq n small]
      have hp := Nat.minFac_prime (n:=n) (by omega)
      have hd := Nat.minFac_dvd n
      have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hprod := Nat.mul_div_cancel' hd
      have half : n / n.minFac ≤ n/2 := Nat.div_le_div_left hp.two_le (by decide)
      have lim : n/2 < 2^(f+1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ _ (f+1)] using bound)
      rw [ih _ hpos ((Nat.div_le_self ..).trans small) (lt_of_le_of_lt half lim),← prime_weight hp,← map_mul,hprod]

def quickCheck (q : ℕ) : Bool := decide (2≤q → fastFactor q=q → q ∉ banned →
  (q+1 : ℚ)*weight q ≤ (q : ℚ)*fastMass 13 (q+1)*bonus q)
def segment (s n : ℕ) := (List.range n).all (fun i => quickCheck (s+i))

theorem fromSegment {s q n : ℕ} (h : segment s n = true) (lo : s≤q) (hi : q<s+n)
    (hp : q.Prime) (out : q∉banned) (hsmall : q≤4096) :
    (q+1:ℚ)*weight q ≤ (q:ℚ)*Φ (q+1)*bonus q := by
  have inx : q-s ∈ List.range n := List.mem_range.mpr (by omega)
  have fact := List.all_eq_true.mp h (q-s) inx
  rw [Nat.add_sub_of_le lo] at fact
  have calc0 := of_decide_eq_true fact hp.two_le ((fastFactor_eq q (by omega)).trans (Nat.prime_def_minFac.mp hp).2) out
  rwa [fastMass_eq 13 (q+1) (by omega) (by omega) (by norm_num; omega)] at calc0

end PP77NoSmallSuppliers

namespace PP77NoSmallSuppliers
open Finset

def term (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-2)
def cap (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-4)
def exponent (q : ℕ) := Nat.log 2 (q+1)
def pureTail (q : ℕ) : Prop := 4096 < q ∧ 2 ^ exponent q = q+1
instance (q : ℕ) : Decidable (pureTail q) := inferInstanceAs (Decidable (_ ∧ _))
def tailPrice (q : ℕ) : ℚ := if pureTail q then term (exponent q) else 1

theorem powbig {k : ℕ} (hk : 13 ≤ k) : (8192:ℚ) ≤ 2 ^ k := by
  calc
    _ = (2:ℚ)^13 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

theorem one_term {k : ℕ} (hk : 13 ≤ k) : 1 ≤ term k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-2)).mpr
  linarith

theorem one_cap {k : ℕ} (hk : 13 ≤ k) : 1 ≤ cap k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-4)).mpr
  linarith

theorem pay {k : ℕ} (hk : 13 ≤ k) : term k * cap (k+1) ≤ cap k := by
  have h := powbig hk
  unfold term cap
  rw [pow_succ]
  set x := (2:ℚ)^k
  change 8192 ≤ x at h
  have h1 : 0 < x-2 := by linarith
  have h2 : 0 < 2*x-4 := by linarith
  have h3 : 0 < x-4 := by linarith
  rw [mul_comm x 2]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
  nlinarith

theorem range_pay (N : ℕ) (hn : 13≤N) : (∏ k ∈ Ico 13 N, term k) * cap N ≤ cap 13 := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, mul_assoc]
    have hp : 0 ≤ ∏ k ∈ Ico 13 n, term k := Finset.prod_nonneg fun k hk =>
      (one_term (Finset.mem_Ico.mp hk).1).trans' (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pay hn) hp).trans ih

theorem price_index {q : ℕ} (hp : pureTail q) : 13 ≤ exponent q := by
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show exponent q ≤ 12 by omega)
  have h' := hp.2
  have h'' := hp.1
  norm_num at hpow
  omega

theorem tail_ge (q : ℕ) : 1 ≤ tailPrice q := by
  unfold tailPrice
  split
  · exact one_term (price_index ‹_›)
  · rfl

theorem total_tail (Q : Finset ℕ) : (∏ q ∈ Q,tailPrice q) ≤ (2048:ℚ)/2047 := by
  classical
  let U := Q.filter pureTail
  let K := U.image exponent
  let N := 13+K.sup id+1
  have hN : 13≤N := by dsimp [N]; omega
  have inc : K ⊆ Ico 13 N := by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    have bound := Finset.le_sup (s:=K) (f:=id) hk
    exact Finset.mem_Ico.mpr ⟨price_index (Finset.mem_filter.mp hq).2,by simpa [N] using (show exponent q < 13+K.sup id+1 by dsimp at bound; omega)⟩
  have inj : Set.InjOn exponent (↑U : Set ℕ) := by
    intro a ha b hb he
    have h₁ := (Finset.mem_filter.mp ha).2.2
    have h₂ := (Finset.mem_filter.mp hb).2.2
    rw [he] at h₁
    omega
  calc
    _ = ∏ q ∈ U,term (exponent q) := by simp [U,tailPrice,Finset.prod_filter]
    _ = ∏ k ∈ K,term k := (Finset.prod_image inj).symm
    _ ≤ ∏ k ∈ Ico 13 N,term k := Finset.prod_le_prod_of_subset_of_one_le inc
      (fun k h => (one_term (Finset.mem_Ico.mp (inc h)).1).trans' (by norm_num))
      (fun k h _ => one_term (Finset.mem_Ico.mp h).1)
    _ ≤ (∏ k ∈ Ico 13 N,term k)*cap N := by
      apply le_mul_of_one_le_right (Finset.prod_nonneg (fun k h => (one_term (Finset.mem_Ico.mp h).1).trans' (by norm_num))) (one_cap hN)
    _ ≤ cap 13 := range_pay N hN
    _ = _ := by norm_num [cap]

end PP77NoSmallSuppliers

namespace PP77NoSmallSuppliers
open Finset

theorem floor_ok : (List.range 662).all floorCheck = true := by decide +kernel
theorem small_floor {p : ℕ} (h3 : 3≤p) (h : p≤661) : (4098:ℚ)/4096 ≤ weight p := by
  exact of_decide_eq_true (List.all_eq_true.mp floor_ok p (List.mem_range.mpr (by omega))) h3

theorem proper_ratio {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (h : 2*p≤q+1) :
    ((q:ℚ)+1)/((q:ℚ)-1) ≤ ordinary p := by
  unfold ordinary
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  have hq' : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have hp' : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have h1 := sub_pos.mpr hq'
  have h2 := sub_pos.mpr hp'
  have hv : 2*(p:ℚ)≤q+1 := by exact_mod_cast h
  have eq : 1+1/((p:ℚ)-1)=(p:ℚ)/((p:ℚ)-1) := by field_simp; ring
  rw [eq, div_le_div_iff₀ h1 h2]
  nlinarith

theorem weighted_large {q : ℕ} (h : 4096<q) :
    ((q:ℚ)+1)*weight q = (q:ℚ) * (((q:ℚ)+1)/((q:ℚ)-1)) := by
  rw [weight, if_neg (by omega),ordinary,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have hh : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have hn := ne_of_gt (sub_pos.mpr hh)
  field_simp
  ring

theorem large_bound {q : ℕ} (hq : q.Prime) (big : 4096<q) :
    ((q:ℚ)+1)*weight q ≤ (q:ℚ)*Φ (q+1)*tailPrice q := by
  rw [weighted_large big]
  have qpos : (0:ℚ)≤q := by positivity
  have mass1 := mass_one_le (q+1) (by omega)
  by_cases pure : pureTail q
  · have idx := pure.2
    have r : (2:ℚ)^(exponent q) = (q:ℚ)+1 := by exact_mod_cast idx
    have eq : tailPrice q = ((q:ℚ)+1)/((q:ℚ)-1) := by
      rw [tailPrice,if_pos pure,term,r]; congr 1 <;> ring
    rw [← eq]
    have htail := tail_ge q
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right qpos mass1) (by linarith)
  have fac : ∃ p : ℕ, p.Prime ∧ p∣q+1 ∧ p≠2 := by
    by_contra! no
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (n:=q+1) (by omega) (fun {d} hd h => no d hd h)
    apply pure
    refine ⟨big,?_⟩
    unfold exponent
    conv_lhs => arg 2; rw [hpow, Nat.log_pow (by decide : 1<2)]
    exact hpow.symm
  obtain ⟨p, hp, hd, hn⟩ := fac
  have price := weight_divisor hp (by omega : q+1 ≠ 0) hd
  have hqodd := hq.odd_of_ne_two (by omega)
  have doubled : 2*p ∣ q+1 :=
    (hp.odd_of_ne_two hn).coprime_two_left.mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp hqodd.add_one) hd
  have ratio : ((q:ℚ)+1)/((q:ℚ)-1) ≤ weight p := by
    by_cases small : p≤661
    · apply le_trans _ (small_floor (by have := hp.two_le; omega) small)
      have bound : (4097:ℚ)≤q := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith : (0:ℚ)<(q:ℚ)-1)).mpr
      linarith
    · rw [weight,if_neg small]
      exact proper_ratio hp.two_le hq.two_le (Nat.le_of_dvd (by omega) doubled)
  rw [tailPrice,if_neg pure,mul_one]
  exact mul_le_mul_of_nonneg_left (ratio.trans price) qpos

end PP77NoSmallSuppliers

namespace PP77NoSmallSuppliers
open Finset

theorem one_bonus (q : ℕ) : 1 ≤ bonus q := by unfold bonus; split <;> norm_num
theorem bonus_off {q : ℕ} (h : q ∉ exceptions) : bonus q = 1 := by
  simp only [exceptions, mem_insert, mem_singleton,not_or] at h
  unfold bonus
  split <;> simp_all

theorem total_bonus (Q : Finset ℕ) : (∏ q ∈ Q,bonus q) ≤ ∏ q ∈ exceptions,bonus q := by
  classical
  calc
    _ = ∏ q ∈ Q ∩ exceptions,bonus q := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro q h n
      exact bonus_off (fun he => n (Finset.mem_inter.mpr ⟨h,he⟩))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun q _ => (one_bonus q).trans' (by norm_num)) (fun q _ _ => one_bonus q)

theorem numeric_budget : Φ 1186569 * (∏ q ∈ exceptions,bonus q) * (2048/2047) < (1129:ℚ)/1000 := by
  have fact : (1186569:ℕ)=3^5*19*257 := by decide
  rw [fact, map_mul,map_mul,map_pow,prime_weight (by norm_num : Nat.Prime 3),
    prime_weight (by norm_num : Nat.Prime 19),prime_weight (by norm_num : Nat.Prime 257)]
  decide +kernel

theorem solve (local_bound : ∀ q : ℕ, q.Prime → q∉banned →
      ((q:ℚ)+1)*weight q ≤ (q:ℚ)*Φ (q+1)*bonus q*tailPrice q) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro m Q hm _ hQ equation h23 h31
  have qout (q) (hq : q∈Q) : q∉banned := by
    obtain ⟨_,hn2,hn3,hs⟩ := hQ q hq
    simp only [banned,mem_insert,mem_singleton,not_or] at ⊢
    simp only [mem_insert,mem_singleton,not_or] at hs
    have n23 : q≠23 := fun h => h23 (h ▸ hq)
    have n31 : q≠31 := fun h => h31 (h ▸ hq)
    tauto
  let A : ℚ := ∏ q ∈ Q,((q:ℚ)+1)
  let B : ℚ := ∏ q ∈ Q,(q:ℚ)
  let W : ℚ := ∏ q ∈ Q,weight q
  let P : ℚ := ∏ q ∈ Q,Φ (q+1)
  let J : ℚ := ∏ q ∈ Q,bonus q
  let T : ℚ := ∏ q ∈ Q,tailPrice q
  have bp : 0<B := Finset.prod_pos (fun q h => by exact_mod_cast (hQ q h).1.pos)
  have wp : 0<W := Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) (weight_ge q))
  have jp : 0≤J := Finset.prod_nonneg (fun q _ => (one_bonus q).trans' (by norm_num))
  have tp : 0≤T := Finset.prod_nonneg (fun q _ => (tail_ge q).trans' (by norm_num))
  have cp := mass_one_le 1186569 (by decide)
  have p0 : 0≤P := Finset.prod_nonneg (fun q _ => (mass_one_le (q+1) (by omega)).trans' (by norm_num))
  have per : A*W ≤ B*P*J*T := by
    dsimp [A,W,B,P,J,T]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro q _
      exact mul_nonneg (by positivity) ((weight_ge q).trans' (by norm_num))
    · intro q h
      exact local_bound q (hQ q h).1 (qout q h)
  have ph2 : Φ 2=1 := by rw [prime_weight Nat.prime_two]; decide +kernel
  have phC : Φ 2097152=1 := by rw [show (2097152:ℕ)=2^21 by decide,map_pow,ph2,one_pow]
  have mapped := congrArg Φ equation
  simp only [map_mul,map_prod,map_pow,ph2,one_pow,phC,mul_one,one_mul] at mapped
  have wEq : (∏ q ∈ Q, Φ q) = W := Finset.prod_congr rfl (fun q h => prime_weight (hQ q h).1)
  rw [wEq] at mapped
  change Φ (2^m+1) * P = Φ 1186569*W at mapped
  have pm : P≤Φ 1186569*W := mapped ▸ le_mul_of_one_le_left p0 (mass_one_le _ (by positivity))
  have aw : A*W ≤ (B*(Φ 1186569*J*T))*W := calc
    _ ≤ B*P*J*T := per
    _ ≤ B*(Φ 1186569*W)*J*T := by gcongr
    _ = _ := by ring
  have Aupper := (mul_le_mul_iff_left₀ wp).mp aw
  have jb : J ≤ ∏ q ∈ exceptions, bonus q := total_bonus Q
  have tb : T ≤ (2048:ℚ)/2047 := total_tail Q
  have budget : Φ 1186569*J*T < (1129:ℚ)/1000 :=
    lt_of_le_of_lt (by
      gcongr
      exact mul_nonneg (by linarith) (Finset.prod_nonneg (fun q _ => (one_bonus q).trans' (by norm_num)))) numeric_budget
  have finish : A < B * (1129/1000) := Aupper.trans_lt (mul_lt_mul_of_pos_left budget bp)
  have hratio : (((2:ℚ)^m)+1)*2097152*A = (2:ℚ)^(m+1)*1186569*B := by
    dsimp [A,B]
    have cast := congrArg (fun n : ℕ => (n:ℚ)) equation
    push_cast at cast
    exact cast
  set X := (2:ℚ)^m
  have big : 512 ≤ X := calc
    _ = (2:ℚ)^9 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 9 ≤ m by omega)
  have gap : (X+1)*2097152*(1129/1000) < (X*2)*1186569 := by linarith
  rw [pow_succ] at hratio
  change (X+1)*2097152*A = X*2*1186569*B at hratio
  have bad := mul_lt_mul_of_pos_left finish (show 0 < (X+1)*2097152 by positivity)
  have bad2 := mul_lt_mul_of_pos_right gap bp
  nlinarith only [bad,bad2,hratio]

end PP77NoSmallSuppliers

namespace PP77NoSmallSuppliers

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem everyBlock (i : Fin 65) : segment (64*i.val) (min 64 (4097-64*i.val)) = true := by
  fin_cases i <;> decide +kernel

theorem small_bound {q : ℕ} (h : q≤4096) (hp : q.Prime) (ho : q∉banned) :
    ((q:ℚ)+1)*weight q ≤ (q:ℚ)*Φ (q+1)*bonus q := by
  let i : Fin 65 := ⟨q/64,by omega⟩
  exact fromSegment (everyBlock i) (by dsimp [i]; omega) (by dsimp [i]; omega) hp ho h

end PP77NoSmallSuppliers

open PP77NoSmallSuppliers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  apply solve
  intro q hp out
  have qp : 0 ≤ (q:ℚ) * Φ (q+1) :=
    mul_nonneg (by positivity) ((mass_one_le _ (by omega)).trans' (by norm_num))
  have jb := one_bonus q
  have tb := tail_ge q
  by_cases h : q≤4096
  · exact (small_bound h hp out).trans (le_mul_of_one_le_right (mul_nonneg qp (by linarith)) tb)
  · exact (large_bound hp (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right qp jb) (by linarith))
