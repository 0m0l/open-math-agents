import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-! Multiplicative weights certified on small primes, with a uniform bound for the remaining factors. -/
namespace SupplierBounds
open Finset

structure Prices where
  table : ℕ → ℚ
  rebate : ℕ → ℚ
  exceptions : Finset ℕ
  banned : Finset ℕ
  forced : Finset ℕ



def ordinary (n : ℕ) : ℚ := 1 + 1 / ((n-1 : ℕ) : ℚ)
def weight (cfg : Prices) (n : ℕ) : ℚ := if n ≤ 661 then max 1 (cfg.table n) else ordinary n
def bonus (cfg : Prices) (q : ℕ) : ℚ := if q > 4096 then 1 else if q ∈ cfg.exceptions then
  if q ∈ cfg.forced then max 0 (cfg.rebate q) else max 1 (cfg.rebate q) else 1

theorem bonus_nonneg (cfg : Prices) (q : ℕ) : 0 ≤ bonus cfg q := by
  unfold bonus
  split_ifs <;> first | exact le_max_left _ _ | exact (le_max_left _ _).trans' (by norm_num) | norm_num

theorem bonus_off (cfg : Prices) {q : ℕ} (h : q ∉ cfg.exceptions) : bonus cfg q = 1 := by simp [bonus,h]
theorem bonus_ge (cfg : Prices) {q : ℕ} (h : q ∉ cfg.forced) : 1 ≤ bonus cfg q := by
  unfold bonus
  simp only [if_neg h]
  split_ifs <;> first | exact le_max_left _ _ | rfl
def mass (cfg : Prices) (n : ℕ) : ℚ := if n=0 then 0 else (n.primeFactorsList.map (weight cfg)).prod

theorem weight_ge (cfg : Prices) (n : ℕ) : 1 ≤ weight cfg n := by
  unfold weight
  split
  · exact le_max_left _ _
  · unfold ordinary
    exact le_add_of_nonneg_right (by positivity)

theorem mass_mul (cfg : Prices) (a b : ℕ) : mass cfg (a*b) = mass cfg a * mass cfg b := by
  by_cases ha : a = 0
  · simp [ha,mass]
  by_cases hb : b = 0
  · simp [hb,mass]
  simp only [mass, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  have e := (Nat.perm_primeFactorsList_mul ha hb).map (weight cfg)
  simpa using e.prod_eq

def Φ (cfg : Prices) : ℕ →* ℚ where
  toFun := (mass cfg)
  map_one' := by simp [mass]
  map_mul' := (mass_mul cfg)

theorem prime_weight (cfg : Prices) {p : ℕ} (h : p.Prime) : Φ cfg p = weight cfg p := by
  change mass cfg p = _
  simp [mass, h.ne_zero,Nat.primeFactorsList_prime h]

theorem mass_one_le (cfg : Prices) (n : ℕ) (hn : n ≠ 0) : 1 ≤ Φ cfg n := by
  change 1 ≤ mass cfg n
  rw [mass,if_neg hn]
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (weight_ge cfg p) ih

theorem weight_divisor (cfg : Prices) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n) : weight cfg p ≤ Φ cfg n := by
  obtain ⟨k,rfl⟩ := h
  rw [map_mul,prime_weight cfg hp]
  have := mass_one_le cfg k (fun h => hn (by simp [h]))
  have := weight_ge cfg p
  nlinarith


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

def fastMass (cfg : Prices) : ℕ → ℕ → ℚ
  | 0,_ => 1
  | f+1,n => if n≤1 then 1 else weight cfg (fastFactor n) * fastMass cfg f (n / fastFactor n)

theorem fastMass_eq (cfg : Prices) (f n : ℕ) (hn : 0<n) (small : n≤4097) (bound : n<2^(f+1)) :
    fastMass cfg f n = Φ cfg n := by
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
      rw [ih _ hpos ((Nat.div_le_self ..).trans small) (lt_of_le_of_lt half lim),← prime_weight cfg hp,← map_mul,hprod]

def quickCheck (cfg : Prices) (q : ℕ) : Bool := decide (2≤q → fastFactor q=q → q ∉ cfg.banned →
  (q+1 : ℚ)*weight cfg q ≤ (q : ℚ)*fastMass cfg 13 (q+1)*bonus cfg q)
def segment (cfg : Prices) (s n : ℕ) := (List.range n).all (fun i => quickCheck cfg (s+i))

theorem fromSegment (cfg : Prices) {s q n : ℕ} (h : segment cfg s n = true) (lo : s≤q) (hi : q<s+n)
    (hp : q.Prime) (out : q∉cfg.banned) (hsmall : q≤4096) :
    (q+1:ℚ)*weight cfg q ≤ (q:ℚ)*Φ cfg (q+1)*bonus cfg q := by
  have inx : q-s ∈ List.range n := List.mem_range.mpr (by omega)
  have fact := List.all_eq_true.mp h (q-s) inx
  rw [Nat.add_sub_of_le lo] at fact
  have calc0 := of_decide_eq_true fact hp.two_le ((fastFactor_eq q (by omega)).trans (Nat.prime_def_minFac.mp hp).2) out
  rwa [fastMass_eq cfg 13 (q+1) (by omega) (by omega) (by norm_num; omega)] at calc0

def floorCheck (cfg : Prices) (p : ℕ) : Bool := decide (3≤p → (4098:ℚ)/4096 ≤ weight cfg p)
structure Checked (cfg : Prices) : Prop where
  floor_ok : (List.range 662).all (floorCheck cfg) = true
  small_ok : ∀ i : Fin 65, segment cfg (64*i.val) (min 64 (4097-64*i.val)) = true
  two : weight cfg 2 = 1
  budget : weight cfg 3^5 * weight cfg 19 * weight cfg 257 * (∏ q ∈ cfg.exceptions, bonus cfg q) * (2048/2047) < (113159:ℚ)/100000


theorem small_floor (cfg : Prices) (checks : Checked cfg) {p : ℕ} (h3 : 3≤p) (h : p≤661) : (4098:ℚ)/4096 ≤ weight cfg p := by
  exact of_decide_eq_true (List.all_eq_true.mp checks.floor_ok p (List.mem_range.mpr (by omega))) h3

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

theorem weighted_large (cfg : Prices) {q : ℕ} (h : 4096<q) :
    ((q:ℚ)+1)*weight cfg q = (q:ℚ) * (((q:ℚ)+1)/((q:ℚ)-1)) := by
  rw [weight, if_neg (by omega),ordinary,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have hh : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have hn := ne_of_gt (sub_pos.mpr hh)
  field_simp
  ring

theorem large_bound (cfg : Prices) (checks : Checked cfg) {q : ℕ} (hq : q.Prime) (big : 4096<q) :
    ((q:ℚ)+1)*weight cfg q ≤ (q:ℚ)*Φ cfg (q+1)*tailPrice q := by
  rw [weighted_large cfg big]
  have qpos : (0:ℚ)≤q := by positivity
  have mass1 := mass_one_le cfg (q+1) (by omega)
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
  have price := weight_divisor cfg hp (by omega : q+1 ≠ 0) hd
  have hqodd := hq.odd_of_ne_two (by omega)
  have doubled : 2*p ∣ q+1 :=
    (hp.odd_of_ne_two hn).coprime_two_left.mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp hqodd.add_one) hd
  have ratio : ((q:ℚ)+1)/((q:ℚ)-1) ≤ weight cfg p := by
    by_cases small : p≤661
    · apply le_trans _ (small_floor cfg checks (by have := hp.two_le; omega) small)
      have bound : (4097:ℚ)≤q := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith : (0:ℚ)<(q:ℚ)-1)).mpr
      linarith
    · rw [weight,if_neg small]
      exact proper_ratio hp.two_le hq.two_le (Nat.le_of_dvd (by omega) doubled)
  rw [tailPrice,if_neg pure,mul_one]
  exact mul_le_mul_of_nonneg_left (ratio.trans price) qpos

theorem small_bound (cfg : Prices) (checks : Checked cfg) {q : ℕ} (h : q≤4096) (hp : q.Prime) (ho : q∉cfg.banned) :
    ((q:ℚ)+1)*weight cfg q ≤ (q:ℚ)*Φ cfg (q+1)*bonus cfg q := by
  let i : Fin 65 := ⟨q/64,by omega⟩
  exact fromSegment cfg (checks.small_ok i) (by dsimp [i]; omega) (by dsimp [i]; omega) hp ho h


theorem total_bonus (cfg : Prices) (Q : Finset ℕ) (forced : cfg.forced ⊆ Q) :
    (∏ q ∈ Q,bonus cfg q) ≤ ∏ q ∈ cfg.exceptions,bonus cfg q := by
  classical
  calc
    _ = ∏ q ∈ Q ∩ cfg.exceptions,bonus cfg q := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro q h n
      exact bonus_off cfg (fun he => n (Finset.mem_inter.mpr ⟨h,he⟩))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun q _ => bonus_nonneg cfg q) (fun q he h => bonus_ge cfg (fun hf => h (Finset.mem_inter.mpr ⟨forced hf,he⟩)))
theorem numeric_budget (cfg : Prices) (checks : Checked cfg) : Φ cfg 1186569 * (∏ q ∈ cfg.exceptions,bonus cfg q) * (2048/2047) < (113159:ℚ)/100000 := by
  have fact : (1186569:ℕ)=3^5*19*257 := by decide
  rw [fact, map_mul,map_mul,map_pow,prime_weight cfg (by norm_num : Nat.Prime 3),
    prime_weight cfg (by norm_num : Nat.Prime 19),prime_weight cfg (by norm_num : Nat.Prime 257)]
  exact checks.budget

theorem solve (cfg : Prices) (checks : Checked cfg) (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m) (hQ : ∀ q ∈ Q, q.Prime)
    (equation : (2^m+1)*2097152*(∏ q ∈ Q,(q+1))=2^(m+1)*1186569*(∏ q ∈ Q,q))
    (qout : ∀ q ∈ Q, q ∉ cfg.banned) (hf : cfg.forced ⊆ Q) : False := by
  classical
  have local_bound (q : ℕ) (hp : q.Prime) (out : q∉cfg.banned) :
      ((q:ℚ)+1)*weight cfg q ≤ (q:ℚ)*Φ cfg (q+1)*bonus cfg q*tailPrice q := by
    have qp : 0 ≤ (q:ℚ)*Φ cfg (q+1) := mul_nonneg (by positivity) ((mass_one_le cfg _ (by omega)).trans' (by norm_num))
    by_cases h : q≤4096
    · exact (small_bound cfg checks h hp out).trans (le_mul_of_one_le_right (mul_nonneg qp (bonus_nonneg cfg q)) (tail_ge q))
    · rw [show bonus cfg q=1 by simp [bonus,show q>4096 by omega],mul_one]
      exact large_bound cfg checks hp (by omega)
  let A : ℚ := ∏ q ∈ Q,((q:ℚ)+1)
  let B : ℚ := ∏ q ∈ Q,(q:ℚ)
  let W : ℚ := ∏ q ∈ Q,weight cfg q
  let P : ℚ := ∏ q ∈ Q,Φ cfg (q+1)
  let J : ℚ := ∏ q ∈ Q,bonus cfg q
  let T : ℚ := ∏ q ∈ Q,tailPrice q
  have bp : 0<B := Finset.prod_pos (fun q h => by exact_mod_cast (hQ q h).pos)
  have wp : 0<W := Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) (weight_ge cfg q))
  have jp : 0≤J := Finset.prod_nonneg (fun q _ => bonus_nonneg cfg q)
  have tp : 0≤T := Finset.prod_nonneg (fun q _ => (tail_ge q).trans' (by norm_num))
  have cp := mass_one_le cfg 1186569 (by decide)
  have p0 : 0≤P := Finset.prod_nonneg (fun q _ => (mass_one_le cfg (q+1) (by omega)).trans' (by norm_num))
  have per : A*W ≤ B*P*J*T := by
    dsimp [A,W,B,P,J,T]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro q _
      exact mul_nonneg (by positivity) ((weight_ge cfg q).trans' (by norm_num))
    · intro q h
      exact local_bound q (hQ q h) (qout q h)
  have ph2 : Φ cfg 2=1 := by rw [prime_weight cfg Nat.prime_two]; exact checks.two
  have phC : Φ cfg 2097152=1 := by rw [show (2097152:ℕ)=2^21 by decide,map_pow,ph2,one_pow]
  have mapped := congrArg (Φ cfg) equation
  simp only [map_mul,map_prod,map_pow,ph2,one_pow,phC,mul_one,one_mul] at mapped
  have wEq : (∏ q ∈ Q, Φ cfg q) = W := Finset.prod_congr rfl (fun q h => prime_weight cfg (hQ q h))
  rw [wEq] at mapped
  change Φ cfg (2^m+1) * P = Φ cfg 1186569*W at mapped
  have pm : P≤Φ cfg 1186569*W := mapped ▸ le_mul_of_one_le_left p0 (mass_one_le cfg _ (by positivity))
  have aw : A*W ≤ (B*(Φ cfg 1186569*J*T))*W := calc
    _ ≤ B*P*J*T := per
    _ ≤ B*(Φ cfg 1186569*W)*J*T := by gcongr
    _ = _ := by ring
  have Aupper := (mul_le_mul_iff_left₀ wp).mp aw
  have jb : J ≤ ∏ q ∈ cfg.exceptions, bonus cfg q := total_bonus cfg Q hf
  have tb : T ≤ (2048:ℚ)/2047 := total_tail Q
  have budget : Φ cfg 1186569*J*T < (113159:ℚ)/100000 :=
    lt_of_le_of_lt (by
      gcongr
      exact mul_nonneg (by linarith) (Finset.prod_nonneg (fun q _ => bonus_nonneg cfg q))) (numeric_budget cfg checks)
  have finish : A < B * (113159/100000) := Aupper.trans_lt (mul_lt_mul_of_pos_left budget bp)
  have hratio : (((2:ℚ)^m)+1)*2097152*A = (2:ℚ)^(m+1)*1186569*B := by
    dsimp [A,B]
    have cast := congrArg (fun n : ℕ => (n:ℚ)) equation
    push_cast at cast
    exact cast
  set X := (2:ℚ)^m
  have big : 131072 ≤ X := calc
    _ = (2:ℚ)^17 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 17 ≤ m by omega)
  have gap : (X+1)*2097152*(113159/100000) < (X*2)*1186569 := by linarith
  rw [pow_succ] at hratio
  change (X+1)*2097152*A = X*2*1186569*B at hratio
  have bad := mul_lt_mul_of_pos_left finish (show 0 < (X+1)*2097152 by positivity)
  have bad2 := mul_lt_mul_of_pos_right gap bp
  nlinarith only [bad,bad2,hratio]


def cfg0 : Prices where
  table
    | 2 => 1
    | 3 => 4231209/4194304
    | 5 => 2
    | 7 => 2
    | 11 => 2
    | 13 => 16981319/16777216
    | 17 => 2
    | 19 => 8448285/8388608
    | 23 => 16831145/16777216
    | 29 => 8410831/8388608
    | 31 => 2
    | 37 => 2
    | 41 => 8453037/8388608
    | 43 => 2
    | 47 => 2049/2048
    | 53 => 16905019/16777216
    | 59 => 2049/2048
    | 61 => 16819875/16777216
    | 67 => 2
    | 71 => 8418309/8388608
    | 73 => 2049/2048
    | 79 => 2118945/2097152
    | 83 => 2
    | 89 => 16800813/16777216
    | 97 => 33448997/16777216
    | 101 => 2049/2048
    | 103 => 16818037/16777216
    | 107 => 2049/2048
    | 109 => 33448997/16777216
    | 113 => 2049/2048
    | 127 => 2049/2048
    | 131 => 16817503/16777216
    | 137 => 1052417/1048576
    | 139 => 33448997/16777216
    | 149 => 33448997/16777216
    | 151 => 2049/2048
    | 157 => 1052767/1048576
    | 163 => 4200747/4194304
    | 167 => 2098723/2097152
    | 173 => 8412923/8388608
    | 179 => 2049/2048
    | 181 => 8400211/8388608
    | 191 => 2049/2048
    | 193 => 16798977/16777216
    | 197 => 16819907/16777216
    | 199 => 33448997/16777216
    | 211 => 16825279/16777216
    | 223 => 8398023/8388608
    | 227 => 4203563/4194304
    | 229 => 8411069/8388608
    | 233 => 8393111/8388608
    | 239 => 4196499/4194304
    | 241 => 2049/2048
    | 251 => 2049/2048
    | 257 => 2049/2048
    | 263 => 16809173/16777216
    | 269 => 33448997/16777216
    | 271 => 16816435/16777216
    | 277 => 2049/2048
    | 281 => 8403561/8388608
    | 283 => 2049/2048
    | 293 => 33448997/16777216
    | 307 => 33448997/16777216
    | 311 => 2049/2048
    | 313 => 4197657/4194304
    | 317 => 2049/2048
    | 331 => 2
    | 347 => 2049/2048
    | 349 => 33448997/16777216
    | 353 => 2049/2048
    | 359 => 2049/2048
    | 367 => 2049/2048
    | 373 => 2049/2048
    | 379 => 33448997/16777216
    | 383 => 4199787/4194304
    | 389 => 2049/2048
    | 397 => 2049/2048
    | 401 => 2049/2048
    | 409 => 33448997/16777216
    | 419 => 2049/2048
    | 421 => 2049/2048
    | 431 => 8398351/8388608
    | 433 => 33448997/16777216
    | 439 => 33448997/16777216
    | 443 => 2049/2048
    | 449 => 2049/2048
    | 457 => 2049/2048
    | 461 => 2049/2048
    | 463 => 2049/2048
    | 467 => 16795199/16777216
    | 479 => 2049/2048
    | 487 => 2049/2048
    | 491 => 2049/2048
    | 499 => 33448997/16777216
    | 503 => 33448997/16777216
    | 509 => 2049/2048
    | 521 => 16793333/16777216
    | 523 => 2049/2048
    | 541 => 2049/2048
    | 557 => 2049/2048
    | 563 => 8396065/8388608
    | 569 => 2049/2048
    | 571 => 2049/2048
    | 577 => 33448997/16777216
    | 587 => 33448997/16777216
    | 593 => 33448997/16777216
    | 599 => 2049/2048
    | 601 => 33448997/16777216
    | 613 => 2049/2048
    | 617 => 16790823/16777216
    | 619 => 33448997/16777216
    | 631 => 2049/2048
    | 641 => 2049/2048
    | 643 => 2049/2048
    | 647 => 2049/2048
    | 653 => 2049/2048
    | 659 => 2049/2048
    | 661 => 2
    | n => ordinary n
  rebate
    | 23 => 17409749/16777216
    | 47 => 8496513/8388608
    | 127 => 16917577/16777216
    | 157 => 16777217/16777216
    | 211 => 16777217/16777216
    | 283 => 8392645/8388608
    | 313 => 16777217/16777216
    | 733 => 8407423/8388608
    | 751 => 8406873/8388608
    | _ => 1
  exceptions := {23,47,127,157,211,283,313,733,751}
  banned := {2,3,5,7,11,17,19,31,37,43,67,83,257,331,661}
  forced := ∅

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked0 : Checked cfg0 := by
  constructor
  · decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

def cfg1 : Prices where
  table
    | 2 => 1
    | 3 => 8421505/8388608
    | 5 => 2
    | 7 => 2
    | 11 => 2
    | 13 => 16981319/16777216
    | 17 => 2
    | 19 => 8448285/8388608
    | 23 => 2
    | 29 => 16856999/16777216
    | 31 => 8405555/8388608
    | 37 => 2
    | 41 => 8453037/8388608
    | 43 => 2
    | 47 => 2100131/2097152
    | 53 => 2
    | 59 => 2049/2048
    | 61 => 2099303/2097152
    | 67 => 2
    | 71 => 2049/2048
    | 73 => 2049/2048
    | 79 => 2118945/2097152
    | 83 => 2
    | 89 => 16800813/16777216
    | 97 => 33448997/16777216
    | 101 => 2049/2048
    | 103 => 16818037/16777216
    | 107 => 2049/2048
    | 109 => 33448997/16777216
    | 113 => 2049/2048
    | 127 => 2049/2048
    | 131 => 16817503/16777216
    | 137 => 1052417/1048576
    | 139 => 33448997/16777216
    | 149 => 33448997/16777216
    | 151 => 2049/2048
    | 157 => 1052767/1048576
    | 163 => 4200747/4194304
    | 167 => 2098723/2097152
    | 173 => 8412923/8388608
    | 179 => 2049/2048
    | 181 => 8400211/8388608
    | 191 => 2049/2048
    | 193 => 16798977/16777216
    | 197 => 16819907/16777216
    | 199 => 33448997/16777216
    | 211 => 16825279/16777216
    | 223 => 8398023/8388608
    | 227 => 4203563/4194304
    | 229 => 33448997/16777216
    | 233 => 8393111/8388608
    | 239 => 4196499/4194304
    | 241 => 2049/2048
    | 251 => 2049/2048
    | 257 => 2049/2048
    | 263 => 16809173/16777216
    | 269 => 33448997/16777216
    | 271 => 16816435/16777216
    | 277 => 2049/2048
    | 281 => 8403561/8388608
    | 283 => 2049/2048
    | 293 => 33448997/16777216
    | 307 => 33448997/16777216
    | 311 => 2049/2048
    | 313 => 4197657/4194304
    | 317 => 33448997/16777216
    | 331 => 2
    | 347 => 2049/2048
    | 349 => 33448997/16777216
    | 353 => 2049/2048
    | 359 => 2049/2048
    | 367 => 33448997/16777216
    | 373 => 2049/2048
    | 379 => 33448997/16777216
    | 383 => 4199787/4194304
    | 389 => 2049/2048
    | 397 => 2049/2048
    | 401 => 2049/2048
    | 409 => 33448997/16777216
    | 419 => 2049/2048
    | 421 => 2049/2048
    | 431 => 8398351/8388608
    | 433 => 33448997/16777216
    | 439 => 33448997/16777216
    | 443 => 2049/2048
    | 449 => 2049/2048
    | 457 => 2049/2048
    | 461 => 2049/2048
    | 463 => 2049/2048
    | 467 => 16795199/16777216
    | 479 => 2049/2048
    | 487 => 2049/2048
    | 491 => 2049/2048
    | 499 => 33448997/16777216
    | 503 => 33448997/16777216
    | 509 => 2049/2048
    | 521 => 16793333/16777216
    | 523 => 2049/2048
    | 541 => 2049/2048
    | 557 => 2049/2048
    | 563 => 8396065/8388608
    | 569 => 2049/2048
    | 571 => 2049/2048
    | 577 => 33448997/16777216
    | 587 => 33448997/16777216
    | 593 => 33448997/16777216
    | 599 => 2049/2048
    | 601 => 33448997/16777216
    | 613 => 2049/2048
    | 617 => 16790823/16777216
    | 619 => 33448997/16777216
    | 631 => 2049/2048
    | 641 => 2049/2048
    | 643 => 2049/2048
    | 647 => 2049/2048
    | 653 => 2049/2048
    | 659 => 2049/2048
    | 661 => 2
    | n => ordinary n
  rebate
    | 31 => 4338351/4194304
    | 47 => 17091491/16777216
    | 61 => 17035327/16777216
    | 71 => 16889097/16777216
    | 127 => 16917577/16777216
    | 157 => 16777217/16777216
    | 191 => 8403689/8388608
    | 283 => 4209125/4194304
    | 313 => 16777217/16777216
    | 383 => 16777217/16777216
    | 487 => 16802641/16777216
    | 751 => 8399047/8388608
    | _ => 1
  exceptions := {31,47,61,71,127,157,191,283,313,383,487,751}
  banned := {2,3,5,7,11,17,19,23,37,43,53,67,83,257,331,661}
  forced := ∅

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked1 : Checked cfg1 := by
  constructor
  · decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

def cfg2 : Prices where
  table
    | 2 => 1
    | 3 => 8436645/8388608
    | 5 => 2
    | 7 => 2
    | 11 => 2
    | 13 => 16981319/16777216
    | 17 => 2
    | 19 => 8448285/8388608
    | 23 => 2
    | 29 => 4206687/4194304
    | 31 => 8534871/8388608
    | 37 => 2
    | 41 => 8453037/8388608
    | 43 => 2
    | 47 => 4205489/4194304
    | 53 => 16787115/16777216
    | 59 => 2049/2048
    | 61 => 2099303/2097152
    | 67 => 2
    | 71 => 2
    | 73 => 2049/2048
    | 79 => 2118945/2097152
    | 83 => 2
    | 89 => 16800813/16777216
    | 97 => 33448997/16777216
    | 101 => 2049/2048
    | 103 => 16818037/16777216
    | 107 => 2049/2048
    | 109 => 33448997/16777216
    | 113 => 2049/2048
    | 127 => 2049/2048
    | 131 => 16817503/16777216
    | 137 => 1052417/1048576
    | 139 => 33448997/16777216
    | 149 => 33448997/16777216
    | 151 => 2049/2048
    | 157 => 1052767/1048576
    | 163 => 4200747/4194304
    | 167 => 2098723/2097152
    | 173 => 8412923/8388608
    | 179 => 2049/2048
    | 181 => 8400211/8388608
    | 191 => 2049/2048
    | 193 => 16798977/16777216
    | 197 => 16819907/16777216
    | 199 => 33448997/16777216
    | 211 => 2049/2048
    | 223 => 8398023/8388608
    | 227 => 4203563/4194304
    | 229 => 33448997/16777216
    | 233 => 8393111/8388608
    | 239 => 4196499/4194304
    | 241 => 2049/2048
    | 251 => 2049/2048
    | 257 => 2049/2048
    | 263 => 16809173/16777216
    | 269 => 33448997/16777216
    | 271 => 16816435/16777216
    | 277 => 2049/2048
    | 281 => 8403561/8388608
    | 283 => 2049/2048
    | 293 => 33448997/16777216
    | 307 => 33448997/16777216
    | 311 => 2049/2048
    | 313 => 4197657/4194304
    | 317 => 2049/2048
    | 331 => 2
    | 347 => 2049/2048
    | 349 => 33448997/16777216
    | 353 => 2049/2048
    | 359 => 2049/2048
    | 367 => 33448997/16777216
    | 373 => 2049/2048
    | 379 => 33448997/16777216
    | 383 => 4199787/4194304
    | 389 => 2049/2048
    | 397 => 2049/2048
    | 401 => 2049/2048
    | 409 => 33448997/16777216
    | 419 => 2049/2048
    | 421 => 2049/2048
    | 431 => 8398351/8388608
    | 433 => 33448997/16777216
    | 439 => 33448997/16777216
    | 443 => 2049/2048
    | 449 => 2049/2048
    | 457 => 2049/2048
    | 461 => 2049/2048
    | 463 => 2049/2048
    | 467 => 16795199/16777216
    | 479 => 2049/2048
    | 487 => 2049/2048
    | 491 => 2049/2048
    | 499 => 33448997/16777216
    | 503 => 33448997/16777216
    | 509 => 2049/2048
    | 521 => 16793333/16777216
    | 523 => 2049/2048
    | 541 => 2049/2048
    | 557 => 2049/2048
    | 563 => 8396065/8388608
    | 569 => 2049/2048
    | 571 => 2049/2048
    | 577 => 33448997/16777216
    | 587 => 33448997/16777216
    | 593 => 33448997/16777216
    | 599 => 2049/2048
    | 601 => 33448997/16777216
    | 613 => 2049/2048
    | 617 => 16790823/16777216
    | 619 => 33448997/16777216
    | 631 => 2049/2048
    | 641 => 2049/2048
    | 643 => 2049/2048
    | 647 => 2049/2048
    | 653 => 2049/2048
    | 659 => 2049/2048
    | 661 => 2
    | n => ordinary n
  rebate
    | 31 => 17620379/16777216
    | 47 => 17082051/16777216
    | 53 => 8406677/8388608
    | 61 => 16777217/16777216
    | 127 => 16917577/16777216
    | 157 => 16777217/16777216
    | 211 => 16855015/16777216
    | 313 => 16777217/16777216
    | 421 => 16817067/16777216
    | 487 => 16802641/16777216
    | _ => 1
  exceptions := {31,47,53,61,127,157,211,313,421,487}
  banned := {2,3,5,7,11,17,19,23,37,43,67,71,83,257,331,661}
  forced := ∅

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked2 : Checked cfg2 := by
  constructor
  · decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

def cfg3 : Prices where
  table
    | 2 => 1
    | 3 => 33448997/16777216
    | 5 => 2
    | 7 => 2
    | 11 => 2
    | 13 => 16981319/16777216
    | 17 => 2
    | 19 => 8448285/8388608
    | 23 => 2
    | 29 => 33448997/16777216
    | 31 => 8534871/8388608
    | 37 => 2
    | 41 => 33448997/16777216
    | 43 => 2
    | 47 => 4205489/4194304
    | 53 => 263515/262144
    | 59 => 2049/2048
    | 61 => 2099303/2097152
    | 67 => 2
    | 71 => 2049/2048
    | 73 => 2049/2048
    | 79 => 2118945/2097152
    | 83 => 2
    | 89 => 33448997/16777216
    | 97 => 33448997/16777216
    | 101 => 2049/2048
    | 103 => 16818037/16777216
    | 107 => 2049/2048
    | 109 => 33448997/16777216
    | 113 => 2049/2048
    | 127 => 2049/2048
    | 131 => 33448997/16777216
    | 137 => 33448997/16777216
    | 139 => 33448997/16777216
    | 149 => 33448997/16777216
    | 151 => 2049/2048
    | 157 => 1052767/1048576
    | 163 => 4200747/4194304
    | 167 => 33448997/16777216
    | 173 => 33448997/16777216
    | 179 => 2049/2048
    | 181 => 8400211/8388608
    | 191 => 2049/2048
    | 193 => 16798977/16777216
    | 197 => 33448997/16777216
    | 199 => 33448997/16777216
    | 211 => 2049/2048
    | 223 => 8398023/8388608
    | 227 => 4203563/4194304
    | 229 => 33448997/16777216
    | 233 => 33448997/16777216
    | 239 => 33448997/16777216
    | 241 => 2049/2048
    | 251 => 2049/2048
    | 257 => 2049/2048
    | 263 => 33448997/16777216
    | 269 => 33448997/16777216
    | 271 => 16816435/16777216
    | 277 => 2049/2048
    | 281 => 8403561/8388608
    | 283 => 2049/2048
    | 293 => 33448997/16777216
    | 307 => 33448997/16777216
    | 311 => 2049/2048
    | 313 => 4197657/4194304
    | 317 => 2049/2048
    | 331 => 2
    | 347 => 2049/2048
    | 349 => 33448997/16777216
    | 353 => 2049/2048
    | 359 => 2049/2048
    | 367 => 33448997/16777216
    | 373 => 2049/2048
    | 379 => 33448997/16777216
    | 383 => 4199787/4194304
    | 389 => 2049/2048
    | 397 => 2049/2048
    | 401 => 2049/2048
    | 409 => 33448997/16777216
    | 419 => 2049/2048
    | 421 => 2049/2048
    | 431 => 33448997/16777216
    | 433 => 33448997/16777216
    | 439 => 33448997/16777216
    | 443 => 2049/2048
    | 449 => 2049/2048
    | 457 => 2049/2048
    | 461 => 2049/2048
    | 463 => 2049/2048
    | 467 => 33448997/16777216
    | 479 => 2049/2048
    | 487 => 2049/2048
    | 491 => 2049/2048
    | 499 => 33448997/16777216
    | 503 => 33448997/16777216
    | 509 => 2049/2048
    | 521 => 33448997/16777216
    | 523 => 2049/2048
    | 541 => 2049/2048
    | 557 => 2049/2048
    | 563 => 8396065/8388608
    | 569 => 2049/2048
    | 571 => 2049/2048
    | 577 => 33448997/16777216
    | 587 => 33448997/16777216
    | 593 => 33448997/16777216
    | 599 => 2049/2048
    | 601 => 33448997/16777216
    | 613 => 2049/2048
    | 617 => 16790823/16777216
    | 619 => 33448997/16777216
    | 631 => 2049/2048
    | 641 => 2049/2048
    | 643 => 2049/2048
    | 647 => 2049/2048
    | 653 => 2049/2048
    | 659 => 2049/2048
    | 661 => 2
    | n => ordinary n
  rebate
    | 31 => 17620379/16777216
    | 53 => 135517/1048576
    | 61 => 16777217/16777216
    | 71 => 2141163/8388608
    | 127 => 16917577/16777216
    | 157 => 16777217/16777216
    | 283 => 4209125/4194304
    | 313 => 16777217/16777216
    | 421 => 16817067/16777216
    | 487 => 16802641/16777216
    | _ => 1
  exceptions := {31,53,61,71,127,157,283,313,421,487}
  banned := {2,3,5,7,11,17,19,23,37,43,67,83,257,331,661}
  forced := {53,71}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked3 : Checked cfg3 := by
  constructor
  · decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem case0 (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (equation : (2^m+1)*2097152*(∏ q ∈ Q,(q+1))=2^(m+1)*1186569*(∏ q ∈ Q,q))
    (n31 : 31∉Q) (n37 : 37∉Q)  : False := by
  apply solve cfg0 checked0 m Q hm (fun q h => (hQ q h).1) equation
  · intro q hq
    obtain ⟨_, hn2, hn3, h⟩ := hQ q hq
    change q ∉ ({2,3,5,7,11,17,19,31,37,43,67,83,257,331,661} : Finset ℕ)
    simp only [mem_insert,mem_singleton,not_or] at h ⊢
    have h31 : q≠31 := fun e => n31 (e ▸ hq)
    have h37 : q≠37 := fun e => n37 (e ▸ hq)
    tauto
  · exact Finset.empty_subset _

theorem case1 (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (equation : (2^m+1)*2097152*(∏ q ∈ Q,(q+1))=2^(m+1)*1186569*(∏ q ∈ Q,q))
    (n23 : 23∉Q) (n37 : 37∉Q) (n53 : 53∉Q)  : False := by
  apply solve cfg1 checked1 m Q hm (fun q h => (hQ q h).1) equation
  · intro q hq
    obtain ⟨_, hn2, hn3, h⟩ := hQ q hq
    change q ∉ ({2,3,5,7,11,17,19,23,37,43,53,67,83,257,331,661} : Finset ℕ)
    simp only [mem_insert,mem_singleton,not_or] at h ⊢
    have h23 : q≠23 := fun e => n23 (e ▸ hq)
    have h37 : q≠37 := fun e => n37 (e ▸ hq)
    have h53 : q≠53 := fun e => n53 (e ▸ hq)
    tauto
  · exact Finset.empty_subset _

theorem case2 (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (equation : (2^m+1)*2097152*(∏ q ∈ Q,(q+1))=2^(m+1)*1186569*(∏ q ∈ Q,q))
    (n23 : 23∉Q) (n37 : 37∉Q) (n71 : 71∉Q)  : False := by
  apply solve cfg2 checked2 m Q hm (fun q h => (hQ q h).1) equation
  · intro q hq
    obtain ⟨_, hn2, hn3, h⟩ := hQ q hq
    change q ∉ ({2,3,5,7,11,17,19,23,37,43,67,71,83,257,331,661} : Finset ℕ)
    simp only [mem_insert,mem_singleton,not_or] at h ⊢
    have h23 : q≠23 := fun e => n23 (e ▸ hq)
    have h37 : q≠37 := fun e => n37 (e ▸ hq)
    have h71 : q≠71 := fun e => n71 (e ▸ hq)
    tauto
  · exact Finset.empty_subset _

theorem case3 (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (equation : (2^m+1)*2097152*(∏ q ∈ Q,(q+1))=2^(m+1)*1186569*(∏ q ∈ Q,q))
    (n23 : 23∉Q) (n37 : 37∉Q) (y53 : 53∈Q) (y71 : 71∈Q) : False := by
  apply solve cfg3 checked3 m Q hm (fun q h => (hQ q h).1) equation
  · intro q hq
    obtain ⟨_, hn2, hn3, h⟩ := hQ q hq
    change q ∉ ({2,3,5,7,11,17,19,23,37,43,67,83,257,331,661} : Finset ℕ)
    simp only [mem_insert,mem_singleton,not_or] at h ⊢
    have h23 : q≠23 := fun e => n23 (e ▸ hq)
    have h37 : q≠37 := fun e => n37 (e ▸ hq)
    tauto
  · change ({53,71} : Finset ℕ) ⊆ Q
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
end SupplierBounds

open SupplierBounds

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro m Q hm _ hQ e n37 h
  rcases h with ⟨_,n31⟩ | ⟨_,n23⟩
  · exact case0 m Q hm hQ e n31 n37
  · by_cases y53 : 53∈Q
    · by_cases y71 : 71∈Q
      · exact case3 m Q hm hQ e n23 n37 y53 y71
      · exact case2 m Q hm hQ e n23 n37 y71
    · exact case1 m Q hm hQ e n23 n37 y53
