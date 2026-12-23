import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic
import Mathlib.Data.List.Dedup

/-! Supplier factors of the least remaining prime in a stripped unitary-perfect balance. -/
namespace SupplierSearch
open Finset

structure Node where
  num : ℕ
  den : ℕ
  floor : ℕ
  supplies : List ℕ
  deriving DecidableEq

def banned : Finset ℕ := {2,3,5,7,11,17,19,23,31,37,43,47,67,83,257,331,661}
def upProd (Q : Finset ℕ) : ℕ := ∏ q ∈ Q,(q+1)
def dnProd (Q : Finset ℕ) : ℕ := ∏ q ∈ Q,q

def lowerNum : ℕ := 1186569 * 2^128
def lowerDen : ℕ := 1048576 * (2^128+1)

structure Realizes (s : Node) (Q : Finset ℕ) : Prop where
  primes : ∀ q ∈ Q, q.Prime ∧ s.floor ≤ q ∧ q ∉ banned
  suppliers : ∀ p ∈ s.supplies,p.Prime
  den_pos : 0 < s.den
  lower : lowerNum * s.den * dnProd Q ≤ lowerDen * s.num * upProd Q
  upper : 1048576 * s.num * upProd Q < 1186569 * s.den * dnProd Q
  divides : ∃ k : ℕ, upProd Q ∣ 2^k * s.supplies.prod * dnProd Q

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::ps => (splits ps).map (fun (d,F) => (d,p::F)) ++
      (splits ps).map (fun (d,F) => (p*d,F))

theorem split_exists (F : List ℕ) (hp : ∀ p ∈ F,p.Prime) {d : ℕ} (hd : d ∣ F.prod) :
    ∃ G, (d,G) ∈ splits F ∧ F.prod=d*G.prod ∧ ∀ p ∈ G,p.Prime := by
  induction F generalizing d with
  | nil =>
    have e : d=1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[],by simp [splits],by simp,by simp⟩
  | cons p F ih =>
    have prime := hp p (by simp)
    have primeF : ∀ r ∈ F,r.Prime := fun r hr => hp r (by simp [hr])
    rw [List.prod_cons] at hd
    by_cases h : p∣d
    · obtain ⟨t,rfl⟩ := h
      have hd' := (Nat.mul_dvd_mul_iff_left prime.pos).mp hd
      obtain ⟨G,hG,eq,pg⟩ := ih primeF hd'
      refine ⟨G,?_,?_,pg⟩
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨(t,G),hG,rfl⟩
      · simp [eq,Nat.mul_assoc]
    · have cop : p.Coprime d := prime.coprime_iff_not_dvd.mpr h
      have hd' := cop.symm.dvd_of_dvd_mul_left hd
      obtain ⟨G,hG,eq,pg⟩ := ih primeF hd'
      refine ⟨p::G,?_,?_,?_⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(d,G),hG,rfl⟩
      · simp [eq]; ring
      · simpa [prime] using pg

theorem least_supplies {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {q : ℕ} (hq : q∈Q)
    (least : ∀ p∈Q,q≤p) : ∃ (i d : ℕ) (F : List ℕ),
      q+1=2^i*d ∧ 0 < i ∧ (d,F)∈splits s.supplies ∧ s.supplies.prod=d*F.prod ∧ ∀ p∈F,p.Prime := by
  obtain ⟨i,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n:=q+1) (by omega)
  have qp := (h.primes q hq).1
  have q2 : q ≠ 2 := fun e => (h.primes q hq).2.2 (by simp [banned,e])
  have ip : 0 < i := by
    by_contra! hz
    have z : i=0 := by omega
    simp [z] at eq
    have ev := (qp.odd_of_ne_two q2).add_one
    exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ ev)
  have dpos := odd.pos
  have twice : 2*d≤q+1 := calc
    _ ≤ 2^i*d := Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ip)
    _ = _ := eq.symm
  have dl : d<q := by have := qp.two_le; omega
  have copQ : d.Coprime (dnProd Q) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((h.primes p hp).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos (dl.trans_le (least p hp)))).symm
  obtain ⟨k,hdiv⟩ := h.divides
  have dd : d∣upProd Q := dvd_trans (by rw [eq]; exact dvd_mul_left _ _) (Finset.dvd_prod_of_mem (fun p => p+1) hq)
  have cop2 := odd.coprime_two_left.symm.pow_right k
  have fdiv : d∣s.supplies.prod := by
    have j := copQ.dvd_of_dvd_mul_right (dd.trans hdiv)
    exact cop2.dvd_of_dvd_mul_left j
  obtain ⟨F,mem,pr,sp⟩ := split_exists _ h.suppliers fdiv
  exact ⟨i,d,F,eq,ip,mem,pr,sp⟩

end SupplierSearch

/- Uniform telescoping bound for primes one less than a power of two above a cutoff. -/
namespace SupplierSearch
open Finset
def term (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-2)
def cap (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-4)
def exponent (q : ℕ) := Nat.log 2 (q+1)
def pureTail (q : ℕ) : Prop := 2 ^ exponent q = q+1
instance (q : ℕ) : Decidable (pureTail q) := inferInstanceAs (Decidable (_ = _))
def tailPrice (q : ℕ) : ℚ := if pureTail q then term (exponent q) else 1

theorem powbig {k : ℕ} (hk : 3 ≤ k) : (8:ℚ) ≤ 2 ^ k := by
  calc
    _ = (2:ℚ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

theorem one_term {k : ℕ} (hk : 3 ≤ k) : 1 ≤ term k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-2)).mpr
  linarith

theorem one_cap {k : ℕ} (hk : 3 ≤ k) : 1 ≤ cap k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-4)).mpr
  linarith

theorem pay {k : ℕ} (hk : 3 ≤ k) : term k * cap (k+1) ≤ cap k := by
  have h := powbig hk
  unfold term cap
  rw [pow_succ]
  set x := (2:ℚ)^k
  change 8 ≤ x at h
  have h1 : 0 < x-2 := by linarith
  have h2 : 0 < 2*x-4 := by linarith
  have h3 : 0 < x-4 := by linarith
  rw [mul_comm x 2]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
  nlinarith

theorem range_pay (K N : ℕ) (hk : 3≤K) (hn : K≤N) : (∏ k ∈ Ico K N, term k) * cap N ≤ cap K := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, mul_assoc]
    have hp : 0 ≤ ∏ k ∈ Ico K n, term k := Finset.prod_nonneg fun k hk =>
      (one_term (by have := (Finset.mem_Ico.mp hk).1; omega)).trans' (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pay (by omega)) hp).trans ih

theorem price_index {k q : ℕ} (h : 2^k < q) (hp : pureTail q) : k+1 ≤ exponent q := by
  by_contra! e
  have small := Nat.pow_le_pow_right (n:=2) (by decide) (show exponent q ≤ k by omega)
  change 2 ^ exponent q = q+1 at hp
  omega

theorem tail_ge {k q : ℕ} (hk : 3≤k) (high : 2^k<q) : 1 ≤ tailPrice q := by
  unfold tailPrice
  split
  · exact one_term (by have := price_index high ‹pureTail q›; omega)
  · rfl

theorem total_tail (k : ℕ) (hk : 3≤k) (Q : Finset ℕ) (high : ∀ q∈Q, 2^k<q) : (∏ q ∈ Q,tailPrice q) ≤ cap (k+1) := by
  classical
  let U := Q.filter pureTail
  let K := U.image exponent
  let N := k+1+K.sup id+1
  have hN : k+1≤N := by dsimp [N]; omega
  have inc : K ⊆ Ico (k+1) N := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    have bound := Finset.le_sup (s:=K) (f:=id) hv
    exact Finset.mem_Ico.mpr ⟨price_index (high q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2,by simpa [N] using (show exponent q < k+1+K.sup id+1 by dsimp at bound; omega)⟩
  have inj : Set.InjOn exponent (↑U : Set ℕ) := by
    intro a ha b hb he
    have h₁ : 2 ^ exponent a = a+1 := (Finset.mem_filter.mp ha).2
    have h₂ : 2 ^ exponent b = b+1 := (Finset.mem_filter.mp hb).2
    rw [he] at h₁
    omega
  calc
    _ = ∏ q ∈ U,term (exponent q) := by simp [U,tailPrice,Finset.prod_filter]
    _ = ∏ k ∈ K,term k := (Finset.prod_image inj).symm
    _ ≤ ∏ k ∈ Ico (k+1) N,term k := Finset.prod_le_prod_of_subset_of_one_le inc
      (fun k h => (one_term (by have := (Finset.mem_Ico.mp (inc h)).1; omega)).trans' (by norm_num))
      (fun k h _ => one_term (by have := (Finset.mem_Ico.mp h).1; omega))
    _ ≤ (∏ k ∈ Ico (k+1) N,term k)*cap N := by
      apply le_mul_of_one_le_right (Finset.prod_nonneg (fun k h => (one_term (by have := (Finset.mem_Ico.mp h).1; omega)).trans' (by norm_num))) (one_cap (by omega))
    _ ≤ cap (k+1) := range_pay (k+1) N (by omega) hN

end SupplierSearch

/- A uniform upper bound on the remaining abundance if every remaining prime exceeds a given cutoff. -/
namespace SupplierSearch
open Finset

def lim (b : ℕ) : ℚ := 1 + 2 / (b : ℚ)
def ordinary (n : ℕ) : ℚ := 1 + 1 / ((n-1 : ℕ) : ℚ)
def weight (b p : ℕ) : ℚ := if p=2 then 1 else min (lim b) (ordinary p)
def mass (b : ℕ) (n : ℕ) : ℚ := if n=0 then 0 else (n.primeFactorsList.map (weight b)).prod

theorem weight_ge (b p : ℕ) : 1 ≤ weight b p := by
  unfold weight ordinary lim
  split
  · exact le_rfl
  · exact le_min (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem mass_mul (bound : ℕ) (a b : ℕ) : mass bound (a*b) = mass bound a * mass bound b := by
  by_cases ha : a = 0
  · simp [ha,mass]
  by_cases hb : b = 0
  · simp [hb,mass]
  simp only [mass, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  have e := (Nat.perm_primeFactorsList_mul ha hb).map (weight bound)
  simpa using e.prod_eq

def Φ (b : ℕ) : ℕ →* ℚ where
  toFun := (mass b)
  map_one' := by simp [mass]
  map_mul' := (mass_mul b)

theorem prime_weight (b : ℕ) {p : ℕ} (h : p.Prime) : Φ b p = weight b p := by
  change mass b p = _
  simp [mass, h.ne_zero,Nat.primeFactorsList_prime h]

theorem mass_one_le (b : ℕ) (n : ℕ) (hn : n ≠ 0) : 1 ≤ Φ b n := by
  change 1 ≤ mass b n
  rw [mass,if_neg hn]
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (weight_ge b p) ih

theorem weight_divisor (b : ℕ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n) : weight b p ≤ Φ b n := by
  obtain ⟨k,rfl⟩ := h
  rw [map_mul,prime_weight b hp]
  have := mass_one_le b k (fun h => hn (by simp [h]))
  have := weight_ge b p
  nlinarith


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


theorem weight_max (b p : ℕ) : weight b p ≤ lim b := by
  unfold weight; split
  · unfold lim; exact le_add_of_nonneg_right (by positivity)
  · apply min_le_left

theorem supply_budget (b : ℕ) (F : List ℕ) (h : ∀p∈F,p.Prime) :
    Φ b F.prod ≤ (lim b)^F.length := by
  induction F with
  | nil => simp
  | cons p F ih =>
    simp only [List.prod_cons,List.length_cons,map_mul,pow_succ]
    rw [prime_weight b (h p (by simp)),mul_comm ((lim b)^_)]
    exact mul_le_mul (weight_max b p) (ih (fun q hq => h q (by simp [hq])))
      ((mass_one_le b _ (List.prod_ne_zero (by simpa using (fun h0 => (h 0 (by simp [h0])).ne_zero rfl)))).trans' (by norm_num))
      (by unfold lim; positivity)

theorem local_price {k q : ℕ} (hk : 3≤k) (qp : q.Prime) (big : 2^k<q) :
    ((q:ℚ)+1)*weight (2^k) q ≤ (q:ℚ)*Φ (2^k) (q+1)*tailPrice q := by
  let b : ℕ := 2^k
  have bpos : 0<b := pow_pos (by decide) _
  have b8 : 8≤b := calc
    _ = 2^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have qb : b<q := big
  have qq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have denom := sub_pos.mpr qq
  have algebra : ((q:ℚ)+1)*ordinary q = q*(((q:ℚ)+1)/((q:ℚ)-1)) := by
    unfold ordinary
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    field_simp; ring
  have reduce : ((q:ℚ)+1)*weight b q ≤ q*(((q:ℚ)+1)/((q:ℚ)-1)) := by
    rw [← algebra,weight,if_neg (by omega : q≠2)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  apply reduce.trans
  have mass1 := mass_one_le b (q+1) (by omega)
  by_cases pure : pureTail q
  · have r : (2:ℚ)^(exponent q)=(q:ℚ)+1 := by exact_mod_cast (show 2^(exponent q)=q+1 from pure)
    have eq : tailPrice q=((q:ℚ)+1)/((q:ℚ)-1) := by
      rw [tailPrice,if_pos pure,term,r]; congr 1 <;> ring
    rw [← eq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) mass1) ((tail_ge hk big).trans' (by norm_num))
  have fac : ∃ p : ℕ, p.Prime ∧ p∣q+1 ∧ p≠2 := by
    by_contra! no
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (n:=q+1) (by omega) (fun {d} hd h => no d hd h)
    apply pure
    unfold pureTail exponent
    conv_lhs => arg 2; rw [hpow, Nat.log_pow (by decide : 1<2)]
    exact hpow.symm
  obtain ⟨p,hp,hd,hn⟩ := fac
  have doubled : 2*p ∣ q+1 := (hp.odd_of_ne_two hn).coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (qp.odd_of_ne_two (by omega)).add_one) hd
  have ratio : ((q:ℚ)+1)/((q:ℚ)-1) ≤ weight b p := by
    rw [weight,if_neg hn]
    apply le_min _ (proper_ratio hp.two_le qp.two_le (Nat.le_of_dvd (by omega) doubled))
    unfold lim
    have bp : 0<(b:ℚ) := by exact_mod_cast bpos
    have small : (b:ℚ)+1≤q := by exact_mod_cast qb
    rw [div_le_iff₀ denom]; field_simp; nlinarith
  rw [tailPrice,if_neg pure,mul_one]
  exact mul_le_mul_of_nonneg_left (ratio.trans (weight_divisor b hp (by omega) hd)) (by positivity)

end SupplierSearch

/- A finite cutoff for the least remaining prime. -/
namespace SupplierSearch
open Finset

def budgetOK (s : Node) (k : ℕ) : Prop :=
  (s.num:ℚ) * (lim (2^k))^s.supplies.length * cap (k+1) * lowerDen < (s.den:ℚ) * lowerNum
instance (s : Node) (k : ℕ) : Decidable (budgetOK s k) := inferInstanceAs (Decidable (_ < _))

theorem below_cut {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {k : ℕ} (hk : 3≤k)
    (budget : budgetOK s k) : ∃ q ∈ Q,q≤2^k := by
  classical
  by_contra! high
  let b := 2^k
  let A : ℚ := ∏ q ∈ Q,((q:ℚ)+1)
  let B : ℚ := ∏ q ∈ Q,(q:ℚ)
  let W : ℚ := ∏ q ∈ Q,weight b q
  let P : ℚ := ∏ q ∈ Q,Φ b (q+1)
  let T : ℚ := ∏ q ∈ Q,tailPrice q
  have bp : 0<B := Finset.prod_pos (fun q hq => by exact_mod_cast (h.primes q hq).1.pos)
  have wp : 0<W := Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) (weight_ge b q))
  have tp : 0≤T := Finset.prod_nonneg (fun q hq => (tail_ge hk (high q hq)).trans' (by norm_num))
  have rhs : Φ b (dnProd Q)=W := by
    rw [dnProd,map_prod]; exact Finset.prod_congr rfl (fun q hq => prime_weight b (h.primes q hq).1)
  have lhs : Φ b (upProd Q)=P := by rw [upProd,map_prod]
  have ph2 : Φ b 2=1 := by rw [prime_weight b Nat.prime_two]; simp [weight]
  obtain ⟨j,e⟩ := h.divides
  obtain ⟨D,eq⟩ := e
  have posF : s.supplies.prod ≠ 0 := List.prod_ne_zero (by intro h0; exact (h.suppliers 0 h0).ne_zero rfl)
  have posB : dnProd Q ≠ 0 := (Finset.prod_ne_zero_iff.mpr (fun q hq => (h.primes q hq).1.ne_zero))
  have posD : D≠0 := by intro z; simp [z,pow_ne_zero j (by decide : 2≠0),posF,posB] at eq
  have weighted := congrArg (Φ b) eq
  simp only [map_mul,map_pow,ph2,one_pow,one_mul,lhs,rhs] at weighted
  have p0 : 0≤P := Finset.prod_nonneg (fun q _ => (mass_one_le _ _ (by omega)).trans' (by norm_num))
  have pm : P≤Φ b s.supplies.prod*W := by
    rw [weighted]; exact le_mul_of_one_le_right p0 (mass_one_le _ _ posD)
  have per : A*W ≤ B*P*T := by
    dsimp [A,W,B,P,T]
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun q _ => mul_nonneg (by positivity) ((weight_ge _ _).trans' (by norm_num)))
      (fun q hq => local_price hk (h.primes q hq).1 (high q hq))
  have aw : A*W ≤ (B*(Φ b s.supplies.prod*T))*W := calc
    _ ≤ B*P*T := per
    _ ≤ B*(Φ b s.supplies.prod*W)*T := by gcongr
    _ = _ := by ring
  have upper0 := (mul_le_mul_iff_left₀ wp).mp aw
  have upper : A ≤ B*((lim b)^s.supplies.length * cap (k+1)) := by
    apply upper0.trans
    have sB := supply_budget b s.supplies h.suppliers
    have tB := total_tail k hk Q high
    apply mul_le_mul_of_nonneg_left _ bp.le
    exact mul_le_mul sB tB tp (pow_nonneg (by unfold lim; positivity) _)
  have castA : (upProd Q : ℚ)=A := by simp [upProd,A]
  have castB : (dnProd Q : ℚ)=B := by simp [dnProd,B]
  have low : (lowerNum:ℚ)*s.den*B ≤ (lowerDen:ℚ)*s.num*A := by
    rw [←castA,←castB]; exact_mod_cast h.lower
  change (s.num:ℚ) * (lim b)^s.supplies.length * cap (k+1) * lowerDen < (s.den:ℚ)*lowerNum at budget
  have u := mul_le_mul_of_nonneg_left upper (show 0≤(lowerDen:ℚ)*s.num by positivity)
  have v := mul_lt_mul_of_pos_right budget bp
  nlinarith only [u,v,low]

end SupplierSearch

/- Peeling a prime preserves the stripped balance and both ratio inequalities. -/
namespace SupplierSearch
open Finset

def child (s : Node) (q : ℕ) (F : List ℕ) : Node :=
  ⟨s.num*(q+1),s.den*q,q+1,q::F⟩

theorem peel {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {q i d : ℕ} {F : List ℕ}
    (hq : q∈Q) (least : ∀ r∈Q,q≤r) (eq : q+1=2^i*d)
    (feq : s.supplies.prod=d*F.prod) (fp : ∀ p∈F,p.Prime) :
    Realizes (child s q F) (Q.erase q) := by
  classical
  let R := Q.erase q
  have up : upProd Q=(q+1)*upProd R := (Finset.mul_prod_erase Q (fun r=>r+1) hq).symm
  have dn : dnProd Q=q*dnProd R := (Finset.mul_prod_erase Q id hq).symm
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; simp [e] at eq)
  have qp := (h.primes q hq).1
  constructor
  · intro r hr; obtain ⟨rn,rm⟩ := Finset.mem_erase.mp hr
    have l := least r rm
    exact ⟨(h.primes r rm).1,(show q+1≤r by omega),(h.primes r rm).2.2⟩
  · intro p hp; change p∈q::F at hp; rcases List.mem_cons.mp hp with rfl|mem
    · exact qp
    · exact fp p mem
  · exact Nat.mul_pos h.den_pos qp.pos
  · have u := h.lower; rw [up,dn] at u
    change lowerNum*(s.den*q)*dnProd R ≤ lowerDen*(s.num*(q+1))*upProd R
    simpa only [Nat.mul_assoc] using u
  · have u := h.upper; rw [up,dn] at u
    change 1048576*(s.num*(q+1))*upProd R < 1186569*(s.den*q)*dnProd R
    simpa only [Nat.mul_assoc] using u
  · obtain ⟨k,D,w⟩ := h.divides
    rw [up,dn,feq,eq] at w
    refine ⟨k,2^i*D,?_⟩
    change 2^k*(q*F.prod)*dnProd R=upProd R*(2^i*D)
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^k*(d*F.prod)*(q*dnProd R) := by ring
      _ = (2^i*d*upProd R)*D := w
      _ = _ := by ring

theorem strict_ratio {s : Node} {Q : Finset ℕ} (h : Realizes s Q) :
    1048576*s.num < 1186569*s.den := by
  have dn : 0<dnProd Q := Finset.prod_pos (fun q hq => (h.primes q hq).1.pos)
  have cmp : dnProd Q ≤ upProd Q := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  exact (Nat.mul_lt_mul_right dn).mp ((Nat.mul_le_mul_left _ cmp).trans_lt h.upper)

end SupplierSearch

/- The exact initial supplier state after 23, 37 and the mandatory factor 257 are stripped. -/
namespace SupplierSearch
open Finset

def root : Node := ⟨912,851,3,[3,3,3,3,23,37]⟩

theorem start {m : ℕ} {Q : Finset ℕ} (hm : 128 ≤ m) (hm8 : m%16=8)
    (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ))
    (e : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏ q∈Q,q))
    (y23 : 23∈Q) (y37 : 37∈Q) (n31 : 31∉Q) (n47 : 47∉Q) :
    Realizes root ((Q.erase 23).erase 37) := by
  classical
  let S := Q.erase 23
  let R := S.erase 37
  have y37' : 37∈S := mem_erase.mpr ⟨by decide,y37⟩
  have up1 : upProd Q=24*upProd S := (mul_prod_erase Q (fun q : ℕ=>q+1) y23).symm
  have up2 : upProd S=38*upProd R := (mul_prod_erase S (fun q : ℕ=>q+1) y37').symm
  have dn1 : dnProd Q=23*dnProd S := (mul_prod_erase Q id y23).symm
  have dn2 : dnProd S=37*dnProd R := (mul_prod_erase S id y37').symm
  change (2^m+1)*2097152*upProd Q=2^(m+1)*1186569*dnProd Q at e
  rw [up1,up2,dn1,dn2] at e
  let X : ℕ := 2^m
  let A := 1048576*912*upProd R
  let B := 1186569*851*dnProd R
  have eq : (X+1)*A=X*B := by
    rw [pow_succ] at e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    dsimp [X,A,B]; linarith only [e]
  have xp : 0<X := pow_pos (by decide) _
  have ap : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => Nat.succ_pos i)
  have ab : A<B := (Nat.mul_lt_mul_left xp).mp (by rw [← eq]; simpa [Nat.add_mul] using (Nat.lt_add_of_pos_right ap : X*A<X*A+A))
  have xhi : 2^128≤X := Nat.pow_le_pow_right (by decide) hm
  have low : 2^128*B ≤ (2^128+1)*A := by
    apply (mul_le_mul_iff_right₀ xp).mp
    calc
      _ = 2^128*((X+1)*A) := by rw [eq]; ring
      _ ≤ X*((2^128+1)*A) := by
        have aux := Nat.mul_le_mul_right A xhi
        nlinarith only [aux]
  have div257 : 257∣2^m+1 := by
    have odd : Odd (2*(m/16)+1) := ⟨m/16,by omega⟩
    have h := odd.nat_add_dvd_pow_add_pow (256:ℕ) 1
    rw [one_pow] at h
    rw [show m=8*(2*(m/16)+1) by omega,pow_mul]
    exact h
  obtain ⟨t,ht⟩ := div257
  constructor
  · intro q hq
    obtain ⟨ne37,hs⟩ := mem_erase.mp hq
    obtain ⟨ne23,hq0⟩ := mem_erase.mp hs
    obtain ⟨prime,n2,n3,hb⟩ := hQ q hq0
    refine ⟨prime,(by change 3≤q; have := prime.two_le; omega),?_⟩
    have n31' : q≠31 := fun z => n31 (z ▸ hq0)
    have n47' : q≠47 := fun z => n47 (z ▸ hq0)
    simp only [banned,mem_insert,mem_singleton,not_or] at hb ⊢
    tauto
  · intro p hp
    change p∈[3,3,3,3,23,37] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · decide
  · change lowerNum*851*dnProd R ≤ lowerDen*912*upProd R
    dsimp [A,B] at low; unfold lowerNum lowerDen; linarith only [low]
  · exact ab
  · refine ⟨m+1,t*33554432,?_⟩
    change 2^(m+1)*68931*dnProd R=upProd R*(t*33554432)
    rw [ht] at e
    linarith only [e]

end SupplierSearch

/- Compare the bound by natural-number products without constructing rational powers. -/
namespace SupplierSearch

def fastOK (s : Node) (k : ℕ) : Bool :=
  let b := 2^k
  let n := s.supplies.length
  decide (s.num*(b+2)^n*b*lowerDen < s.den*lowerNum*b^n*(b-2))

theorem fast_sound {s : Node} {k : ℕ} (hk : 3≤k) (ok : fastOK s k=true) : budgetOK s k := by
  let b : ℕ := 2^k
  let n := s.supplies.length
  have b8 : 8≤b := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have r8 : (8:ℚ)≤b := by exact_mod_cast b8
  have bpos : (0:ℚ)<b := by linarith
  have dpos : (0:ℚ)<(b:ℚ)-2 := by linarith
  have lf : lim b=((b:ℚ)+2)/b := by unfold lim; field_simp
  have capid : cap (k+1)=(b:ℚ)/((b:ℚ)-2) := by
    unfold cap; rw [pow_succ]
    have cast : (2:ℚ)^k=b := by dsimp [b]; norm_cast
    rw [cast]; apply (div_eq_div_iff (by linarith : (b:ℚ)*2-4≠0) (ne_of_gt dpos)).mpr; ring
  have h : s.num*(b+2)^n*b*lowerDen < s.den*lowerNum*b^n*(b-2) := of_decide_eq_true ok
  have cast := (show (s.num:ℚ)*((b:ℚ)+2)^n*b*lowerDen < (s.den:ℚ)*lowerNum*(b:ℚ)^n*((b-2:ℕ):ℚ) by exact_mod_cast h)
  rw [Nat.cast_sub (by omega : 2≤b),Nat.cast_ofNat] at cast
  change (s.num:ℚ)*(lim b)^n*cap (k+1)*lowerDen < (s.den:ℚ)*lowerNum
  rw [lf,capid,div_pow]
  field_simp
  linarith only [cast]

end SupplierSearch

/- A finite certificate checks every possible least prime of the remaining set. -/
namespace SupplierSearch
open Finset

def minQ (s : Node) : ℕ := max s.floor (1048576*s.num/(1186569*s.den-1048576*s.num)+1)

theorem minQ_le {s : Node} {R : Finset ℕ} {q : ℕ} {F : List ℕ}
    (parent : 1048576*s.num < 1186569*s.den) (lower : s.floor≤q)
    (rep : Realizes (child s q F) R) : minQ s ≤ q := by
  apply max_le lower
  have ratio := strict_ratio rep
  change 1048576*(s.num*(q+1)) < 1186569*(s.den*q) at ratio
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<1186569*s.den-1048576*s.num)).mpr
  rw [Nat.mul_sub]
  apply Nat.lt_sub_of_add_lt
  linarith only [ratio]

def possible (witness : ℕ → ℕ) (q : ℕ) : Bool :=
  let p := witness q
  !(decide (1<p ∧ p<q ∧ q%p=0))

theorem possible_prime (witness : ℕ → ℕ) {q : ℕ} (h : q.Prime) : possible witness q = true := by
  simp only [possible,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨one,small,div⟩
  rcases h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero div) with e|e <;> omega

def divisors : List ℕ → List ℕ
  | [] => [1]
  | p::F =>
    let tail := divisors F
    let choices := tail ++ tail.map (p*·)
    if p∈F then choices.dedup else choices

theorem divisor_mem (F : List ℕ) {d : ℕ} {G : List ℕ} (mem : (d,G)∈splits F) : d∈divisors F := by
  induction F generalizing d G with
  | nil => simpa [splits,divisors] using (show d=1 from congrArg Prod.fst (by simpa [splits] using mem : (d,G)=(1,[])))
  | cons p F ih =>
    change (d,G)∈_++_ at mem
    suffices j : d ∈ divisors F ++ (divisors F).map (p*·) by
      unfold divisors; split <;> simpa only [List.mem_dedup] using j
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨⟨v,U⟩,hv,e⟩ := List.mem_map.mp l
      cases e; exact List.mem_append_left _ (ih hv)
    · obtain ⟨⟨v,U⟩,hv,e⟩ := List.mem_map.mp r
      cases e; exact List.mem_append_right _ (List.mem_map.mpr ⟨v,ih hv,rfl⟩)

def remainder : List ℕ → ℕ → List ℕ
  | [],_ => []
  | p::F,d => if d%p=0 then remainder F (d/p) else p::remainder F d

theorem remainder_exact (F : List ℕ) (hp : ∀ p ∈ F,p.Prime) {d : ℕ} (hd : d∣F.prod) :
    F.prod=d*(remainder F d).prod ∧ ∀ p∈remainder F d,p.Prime := by
  induction F generalizing d with
  | nil => have := Nat.dvd_one.mp hd; simp [this,remainder]
  | cons p F ih =>
    have prime := hp p (by simp)
    have primeF : ∀ r∈F,r.Prime := fun r hr => hp r (by simp [hr])
    rw [List.prod_cons] at hd ⊢
    by_cases h : p∣d
    · obtain ⟨t,rfl⟩ := h
      have h0 : (p*t)%p=0 := by simp
      rw [remainder,if_pos h0,Nat.mul_div_cancel_left t prime.pos]
      obtain ⟨e,hs⟩ := ih primeF ((Nat.mul_dvd_mul_iff_left prime.pos).mp hd)
      exact ⟨by rw [e,Nat.mul_assoc],hs⟩
    · have h0 : d%p≠0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      rw [remainder,if_neg h0,List.prod_cons]
      obtain ⟨e,hs⟩ := ih primeF ((prime.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
      exact ⟨by rw [e];ring, by simpa [prime] using hs⟩

def kids (witness : ℕ → ℕ) (s : Node) (k : ℕ) : List (ℕ × Node) :=
  let lo := minQ s
  let hi := 2^k
  (divisors s.supplies).flatMap fun d =>
    if hi+1 < 2*d then [] else
    let j := max 1 (Nat.log2 (lo/d))
    let u := Nat.log2 ((hi+1)/d)
    (List.range (u+1-j)).filterMap fun t =>
      let q := 2^(t+j)*d-1
      if lo≤q ∧ q≤hi ∧ q∉banned ∧ possible witness q then
        some (q,child s q (remainder s.supplies d)) else none

theorem next_mem (witness : ℕ → ℕ) {s : Node} {Q : Finset ℕ} (h : Realizes s Q)
    {k : ℕ} (hk : 3≤k) (cut : budgetOK s k) :
    ∃ q n, (q,n) ∈ kids witness s k ∧ Realizes n (Q.erase q) := by
  obtain ⟨r,hr,rb⟩ := below_cut h hk cut
  have ne : Q.Nonempty := ⟨r,hr⟩
  let q := Q.min' ne
  have hq := Q.min'_mem ne
  have least : ∀ p∈Q,q≤p := fun p hp => Q.min'_le p hp
  have small : q≤2^k := (least r hr).trans rb
  obtain ⟨i,d,F,eq,ipos,In,fs,fp⟩ := least_supplies h hq least
  have dr := remainder_exact s.supplies h.suppliers (Dvd.intro F.prod fs.symm)
  have rep := peel h hq least eq dr.1 dr.2
  have lo := minQ_le (strict_ratio h) (h.primes q hq).2.1 rep
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; simp [e] at eq)
  have dlow : minQ s / d ≤ 2^i := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm d,←eq]; exact lo.trans (Nat.le_succ q)
  have jlo : Nat.log 2 (minQ s / d) ≤ i := by simpa only [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) dlow
  have phigh : 2^i ≤ q+1 := by rw [eq]; exact Nat.le_mul_of_pos_right _ dp
  have kpos : 0 < 2^k := pow_pos (by decide) _
  have ilim : i≤k+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]; omega
  have tw : 2*d≤2^k+1 := calc
    _ ≤ 2^i*d := Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ipos)
    _ = q+1 := eq.symm
    _ ≤ _ := Nat.succ_le_succ small
  have ipow : 2^i ≤ (2^k+1)/d := (Nat.le_div_iff_mul_le dp).mpr (by rw [←eq]; exact Nat.succ_le_succ small)
  have ub : i ≤ Nat.log2 ((2^k+1)/d) := by
    rw [Nat.log2_eq_log_two]; simpa only [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) ipow
  have lb : max 1 (Nat.log2 (minQ s/d)) ≤ i := max_le ipos (by simpa [Nat.log2_eq_log_two] using jlo)
  refine ⟨q,child s q (remainder s.supplies d),?_,rep⟩
  apply List.mem_flatMap.mpr
  refine ⟨d,divisor_mem _ In,?_⟩
  simp only [if_neg (not_lt.mpr tw)]
  apply List.mem_filterMap.mpr
  refine ⟨i-max 1 (Nat.log2 (minQ s/d)),List.mem_range.mpr (by omega),?_⟩
  have qeq : 2^i*d-1=q := by omega
  simp only [Nat.sub_add_cancel lb,qeq]
  simp [lo,small,(h.primes q hq).2.2,possible_prime witness (h.primes q hq).1]

end SupplierSearch

/- Each finite subtree may refer to smaller subtrees which have already been checked. -/
namespace SupplierSearch

inductive Certificate where
  | known (i : ℕ)
  | node (k : ℕ) (branches : List (ℕ × Certificate))

def verify (witness : ℕ → ℕ) (stops : List Node) : ℕ → Node → Certificate → Bool
  | 0,_,_ => false
  | _+1,s,.known i => stops[i]? == some s
  | fuel+1,s,.node k edges => decide (3≤k) && fastOK s k &&
      (kids witness s k).all (fun (q,n) =>
        match edges.lookup q with
        | none => false
        | some c => verify witness stops fuel n c)

def EmptyState (s : Node) : Prop := ∀ Q, Realizes s Q → False

theorem verify_sound (witness : ℕ → ℕ) (stops : List Node) (done : ∀ n ∈ stops, EmptyState n)
    (fuel : ℕ) (s : Node) (code : Certificate) (ok : verify witness stops fuel s code = true) : EmptyState s := by
  intro Q h
  induction fuel generalizing s code Q with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    cases code with
    | known i =>
      have eq : stops[i]? = some s := by simpa [verify] using ok
      exact done _ (List.mem_iff_getElem?.mpr ⟨i,eq⟩) Q h
    | node k edges =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨q,n,mem,rep⟩ := next_mem witness h ok.1.1 (fast_sound ok.1.1 ok.1.2)
      have each := List.all_eq_true.mp ok.2 (q,n) mem
      change (match edges.lookup q with | none => false | some c => verify witness stops fuel n c)=true at each
      split at each
      · contradiction
      · exact ih _ _ each _ rep

end SupplierSearch

namespace SupplierSearch
def extraFactor : ℕ → ℕ
  | 35 => 5
  | 91 => 7
  | 95 => 5
  | 105 => 3
  | 141 => 3
  | 143 => 11
  | 145 => 5
  | 161 => 7
  | 215 => 5
  | 221 => 13
  | 253 => 11
  | 255 => 3
  | 273 => 3
  | 287 => 7
  | 323 => 17
  | 437 => 19
  | 551 => 19
  | 665 => 5
  | 851 => 23
  | 861 => 3
  | 1015 => 5
  | 1023 => 3
  | 1131 => 3
  | 1265 => 5
  | 1271 => 31
  | 2185 => 5
  | 3045 => 3
  | 3055 => 5
  | 3367 => 7
  | 4371 => 3
  | 5863 => 11
  | 12255 => 3
  | 24511 => 127
  | 27007 => 113
  | 32761 => 181
  | 41317 => 79
  | 65527 => 7
  | 72447 => 3
  | 106933 => 61
  | 107017 => 103
  | 123223 => 149
  | 143761 => 233
  | 148335 => 3
  | 195583 => 131
  | 277621 => 227
  | 296671 => 241
  | 432127 => 193
  | 560011 => 103
  | 638311 => 431
  | 857503 => 109
  | 1186687 => 523
  | 1501183 => 1103
  | 2096767 => 233
  | 2300191 => 227
  | 2579263 => 61
  | 4160773 => 113
  | 4441951 => 137
  | 6209767 => 103
  | 7138051 => 1447
  | 9273343 => 167
  | 9492487 => 71
  | 9566503 => 541
  | 10212991 => 1433
  | 11915647 => 1217
  | 12419551 => 907
  | 14277631 => 461
  | 16646143 => 113
  | 16775167 => 1531
  | 16777087 => 71
  | 19796407 => 1447
  | 19796863 => 179
  | 28552207 => 181
  | 33288223 => 887
  | 37086583 => 1093
  | 39592831 => 179
  | 67096573 => 397
  | 76545901 => 97
  | 134193151 => 1381
  | 134216671 => 229
  | 147212287 => 3467
  | 200241343 => 461
  | 213773311 => 239
  | 243835183 => 5861
  | 306182143 => 839
  | 536870911 => 233
  | 633485053 => 12841
  | 855093247 => 1277
  | 945276571 => 53
  | 1073545183 => 1483
  | 2147090431 => 7247
  | 4294967293 => 9241
  | _ => 1

def factor (q : ℕ) : ℕ :=
  let p := q.gcd 614889782588491410
  if 1<p ∧ p<q then p else extraFactor q

end SupplierSearch

namespace SupplierSearch

def s5 : Node := ⟨8248098816,7575873469,368,[367,191,127,3,3,3,37]⟩
def tr5 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(431,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done5 : EmptyState s5 :=
  verify_sound factor [] (by simp) 3 s5 tr5 (by decide +kernel)

def s16 : Node := ⟨16496197632,15191411197,384,[383,367,127,3,3,3,37]⟩
def tr16 : Certificate := .node 9 [(431,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done16 : EmptyState s16 :=
  verify_sound factor [] (by simp) 2 s16 tr16 (by decide +kernel)

def s25 : Node := ⟨3093037056,2828050859,192,[191,137,127,3,3,37]⟩
def tr25 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done25 : EmptyState s25 :=
  verify_sound factor [] (by simp) 3 s25 tr25 (by decide +kernel)

def s2 : Node := ⟨22413312,20642707,192,[191,127,3,3,3,23,37]⟩
def tr2 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(367,.known 0),(431,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done2 : EmptyState s2 :=
  verify_sound factor [s5] (by simp [done5]) 3 s2 tr2 (by decide +kernel)

def s24 : Node := ⟨16109568,14806549,138,[137,127,3,3,3,37]⟩
def tr24 : Certificate := .node 9 [(191,.known 0),(383,.node 9 [(443,.node 9 [])]),(431,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done24 : EmptyState s24 :=
  verify_sound factor [s25] (by simp [done25]) 3 s24 tr24 (by decide +kernel)

def s15 : Node := ⟨42958848,39664259,368,[367,127,3,3,3,3,37]⟩
def tr15 : Certificate := .node 9 [(383,.known 0),(431,.node 9 [(443,.node 8 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done15 : EmptyState s15 :=
  verify_sound factor [s16] (by simp [done16]) 3 s15 tr15 (by decide +kernel)

def s12 : Node := ⟨44826624,41393491,384,[383,127,3,3,3,23,37]⟩
def tr12 : Certificate := .node 9 [(431,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done12 : EmptyState s12 :=
  verify_sound factor [] (by simp) 2 s12 tr12 (by decide +kernel)

def s37 : Node := ⟨64438272,59652547,368,[367,191,3,3,3,37]⟩
def tr37 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(431,.node 8 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done37 : EmptyState s37 :=
  verify_sound factor [] (by simp) 3 s37 tr37 (by decide +kernel)

def s57 : Node := ⟨435895526227968,394271182947167,734,[733,191,127,71,3,37]⟩
def tr57 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done57 : EmptyState s57 :=
  verify_sound factor [] (by simp) 2 s57 tr57 (by decide +kernel)

def s52 : Node := ⟨228043436064768,206010727242517,384,[383,367,191,127,71,37]⟩
def tr52 : Certificate := .node 10 [(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done52 : EmptyState s52 :=
  verify_sound factor [] (by simp) 2 s52 tr52 (by decide +kernel)

def s69 : Node := ⟨123794329448742912,111578744774048261,734,[733,283,191,127,3,37]⟩
def tr69 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done69 : EmptyState s69 :=
  verify_sound factor [] (by simp) 2 s69 tr69 (by decide +kernel)

def s64 : Node := ⟨64764335842394112,58301035809632311,384,[383,367,283,191,127,37]⟩
def tr64 : Certificate := .node 10 [(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done64 : EmptyState s64 :=
  verify_sound factor [] (by simp) 2 s64 tr64 (by decide +kernel)

def s63 : Node := ⟨168657124589568,152222025612617,368,[367,283,191,127,3,37]⟩
def tr63 : Certificate := .node 10 [(383,.known 0),(443,.node 10 [(733,.node 10 [])]),(887,.node 10 []),(733,.known 1),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done63 : EmptyState s63 :=
  verify_sound factor [s64,s69] (by simp [done64,done69]) 3 s63 tr63 (by decide +kernel)

def s51 : Node := ⟨593863114752,537887016299,368,[367,191,127,71,3,37]⟩
def tr51 : Certificate := .node 10 [(383,.known 0),(443,.node 10 [(733,.node 10 [])]),(887,.node 9 []),(733,.known 1),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done51 : EmptyState s51 :=
  verify_sound factor [s52,s57] (by simp [done52,done57]) 3 s51 tr51 (by decide +kernel)

def s61 : Node := ⟨458307403776,414773911751,284,[283,191,127,3,23,37]⟩
def tr61 : Certificate := .node 10 [(383,.node 10 []),(367,.known 0),(443,.node 10 []),(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done61 : EmptyState s61 :=
  verify_sound factor [s63] (by simp [done63]) 2 s61 tr61 (by decide +kernel)

def s83 : Node := ⟨871791052455936,790606612925471,734,[733,383,127,71,3,37]⟩
def tr83 : Certificate := .node 10 [(887,.node 9 []),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done83 : EmptyState s83 :=
  verify_sound factor [] (by simp) 2 s83 tr83 (by decide +kernel)

def s100 : Node := ⟨180515828662272,162736870014179,548,[547,283,127,3,37]⟩
def tr100 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done100 : EmptyState s100 :=
  verify_sound factor [] (by simp) 2 s100 tr100 (by decide +kernel)

def s96 : Node := ⟨126492843442176,113945559808831,384,[383,283,137,127,37]⟩
def tr96 : Certificate := .node 10 [(547,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done96 : EmptyState s96 :=
  verify_sound factor [] (by simp) 2 s96 tr96 (by decide +kernel)

def s95 : Node := ⟨329408446464,297507989057,284,[283,137,127,3,37]⟩
def tr95 : Certificate := .node 10 [(383,.known 0),(443,.node 9 []),(887,.node 9 []),(547,.known 1),(761,.node 9 []),(821,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done95 : EmptyState s95 :=
  verify_sound factor [s96,s100] (by simp [done96,done100]) 2 s95 tr95 (by decide +kernel)

def s89 : Node := ⟨222698668032,200791610989,192,[191,137,127,71,37]⟩
def tr89 : Certificate := .node 10 [(283,.node 10 [(547,.node 10 [])]),(547,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done89 : EmptyState s89 :=
  verify_sound factor [] (by simp) 3 s89 tr89 (by decide +kernel)

def s116 : Node := ⟨247588658897485824,223741671457908293,734,[733,383,283,127,3,37]⟩
def tr116 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done116 : EmptyState s116 :=
  verify_sound factor [] (by simp) 2 s116 tr116 (by decide +kernel)

def s112 : Node := ⟨337314249179136,305241025181321,384,[383,367,283,127,3,37]⟩
def tr112 : Certificate := .node 10 [(443,.node 10 [(733,.node 10 [])]),(887,.node 10 []),(733,.known 0),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done112 : EmptyState s112 :=
  verify_sound factor [s116] (by simp [done116]) 3 s112 tr112 (by decide +kernel)

def s122 : Node := ⟨644762132545536,584181909811771,734,[733,283,127,3,3,37]⟩
def tr122 : Certificate := .node 10 [(887,.node 9 []),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done122 : EmptyState s122 :=
  verify_sound factor [] (by simp) 2 s122 tr122 (by decide +kernel)

def s107 : Node := ⟨916614807552,831719414663,384,[383,283,127,3,23,37]⟩
def tr107 : Certificate := .node 10 [(443,.node 9 []),(887,.node 9 []),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done107 : EmptyState s107 :=
  verify_sound factor [] (by simp) 2 s107 tr107 (by decide +kernel)

def s79 : Node := ⟨3093037056,2816162389,368,[367,127,71,3,3,37]⟩
def tr79 : Certificate := .node 9 [(383,.node 10 [(443,.node 9 []),(887,.node 9 []),(733,.known 0),(761,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done79 : EmptyState s79 :=
  verify_sound factor [s83] (by simp [done83]) 3 s79 tr79 (by decide +kernel)

def s106 : Node := ⟨2387017728,2171591161,284,[283,127,3,3,23,37]⟩
def tr106 : Certificate := .node 9 [(383,.known 0),(367,.node 10 [(383,.known 1),(443,.node 9 []),(887,.node 9 []),(733,.known 2),(761,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done106 : EmptyState s106 :=
  verify_sound factor [s107,s112,s122] (by simp [done107,done112,done122]) 3 s106 tr106 (by decide +kernel)

def s88 : Node := ⟨1159888896,1051264979,138,[137,127,71,3,37]⟩
def tr88 : Certificate := .node 9 [(191,.known 0),(383,.node 10 [(547,.node 10 [])]),(283,.known 1),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done88 : EmptyState s88 :=
  verify_sound factor [s89,s95] (by simp [done89,done95]) 3 s88 tr88 (by decide +kernel)

def s49 : Node := ⟨1613758464,1465632197,192,[191,127,71,3,23,37]⟩
def tr49 : Certificate := .node 9 [(383,.node 10 []),(367,.known 0),(283,.known 1),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done49 : EmptyState s49 :=
  verify_sound factor [s51,s61] (by simp [done51,done61]) 2 s49 tr49 (by decide +kernel)

def s133 : Node := ⟨3580526592,3265936313,284,[283,191,3,23,37]⟩
def tr133 : Certificate := .node 9 [(383,.node 9 []),(367,.node 9 [(383,.node 9 []),(443,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done133 : EmptyState s133 :=
  verify_sound factor [] (by simp) 3 s133 tr133 (by decide +kernel)

def s154 : Node := ⟨16875214268792832,15038783088703741,384,[383,367,191,127,73,71]⟩
def tr154 : Certificate := .node 11 [(733,.node 11 [(1531,.node 12 [(3061,.node 12 [])])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done154 : EmptyState s154 :=
  verify_sound factor [] (by simp) 4 s154 tr154 (by decide +kernel)

def s173 : Node := ⟨5389177167722913195884544,4776153721585689069156769,1532,[1531,733,283,191,127,73]⟩
def tr173 : Certificate := .node 13 [(8191,.node 13 []),(3061,.node 13 [(8191,.node 13 []),(6121,.node 13 [(8191,.node 13 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done173 : EmptyState s173 :=
  verify_sound factor [] (by simp) 4 s173 tr173 (by decide +kernel)

def s171 : Node := ⟨4792560852337164288,4255975614103158703,384,[383,367,283,191,127,73]⟩
def tr171 : Certificate := .node 12 [(733,.node 12 [(1531,.known 0)]),(1531,.node 12 [(3061,.node 12 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done171 : EmptyState s171 :=
  verify_sound factor [s173] (by simp [done173]) 3 s171 tr171 (by decide +kernel)

def s181 : Node := ⟨9160780379206975488,8145248368505523053,734,[733,283,191,127,73,3]⟩
def tr181 : Certificate := .node 12 [(761,.node 12 []),(1523,.node 12 []),(1697,.node 12 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done181 : EmptyState s181 :=
  verify_sound factor [] (by simp) 2 s181 tr181 (by decide +kernel)

def s165 : Node := ⟨13023263185698816,11596663798646209,384,[383,283,191,127,73,23]⟩
def tr165 : Certificate := .node 11 [(1471,.node 11 [(1531,.node 12 [(3061,.node 12 [])])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done165 : EmptyState s165 :=
  verify_sound factor [] (by simp) 4 s165 tr165 (by decide +kernel)

def s170 : Node := ⟨12480627219628032,11112207869721041,368,[367,283,191,127,73,3]⟩
def tr170 : Certificate := .node 11 [(383,.known 0),(733,.known 1),(761,.node 11 []),(1523,.node 11 []),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done170 : EmptyState s170 :=
  verify_sound factor [s171,s181] (by simp [done171,done181]) 2 s170 tr170 (by decide +kernel)

def s188 : Node := ⟨49922508878512128,44539666965557633,1472,[1471,283,191,127,73,3]⟩
def tr188 : Certificate := .node 11 [(1523,.node 11 []),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done188 : EmptyState s188 :=
  verify_sound factor [] (by simp) 2 s188 tr188 (by decide +kernel)

def s153 : Node := ⟨43945870491648,39265752189827,368,[367,191,127,73,71,3]⟩
def tr153 : Certificate := .node 11 [(383,.known 0),(733,.node 11 [(761,.node 11 []),(1523,.node 11 [])]),(761,.node 11 []),(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done153 : EmptyState s153 :=
  verify_sound factor [s154] (by simp [done154]) 3 s153 tr153 (by decide +kernel)

def s164 : Node := ⟨33914747879424,30278495557823,284,[283,191,127,73,3,23]⟩
def tr164 : Certificate := .node 11 [(383,.known 0),(367,.known 1),(1471,.known 2),(1103,.node 11 []),(761,.node 11 [(1471,.node 11 [])]),(1523,.node 11 []),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done164 : EmptyState s164 :=
  verify_sound factor [s165,s170,s188] (by simp [done165,done170,done188]) 3 s164 tr164 (by decide +kernel)

def s201 : Node := ⟨64512537881739264,57714282743559383,734,[733,383,127,73,71,3]⟩
def tr201 : Certificate := .node 11 [(761,.node 11 [(1531,.node 11 [])]),(1523,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done201 : EmptyState s201 :=
  verify_sound factor [] (by simp) 3 s201 tr201 (by decide +kernel)

def s200 : Node := ⟨87891740983296,78737084234051,384,[383,367,127,73,71,3]⟩
def tr200 : Certificate := .node 11 [(733,.known 0),(761,.node 10 []),(1523,.node 10 []),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done200 : EmptyState s200 :=
  verify_sound factor [s201] (by simp [done201]) 2 s200 tr200 (by decide +kernel)

def s225 : Node := ⟨450420597248299999594231818432282624,398066650426384617843383601834575143,149504,[149503,131071,8191,1093,283,191,127]⟩
def tr225 : Certificate := .node 18 [(262111,.node 18 []),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done225 : EmptyState s225 :=
  verify_sound factor [] (by simp) 3 s225 tr225 (by decide +kernel)

def s248 : Node := ⟨14284829574660135466371832929772014028652257210269696,12623709511048868402023805990737511630662321607449009,892352,[892351,618637,524287,131071,16381,127]⟩
def tr248 : Certificate := .node 21 [(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done248 : EmptyState s248 :=
  verify_sound factor [] (by simp) 3 s248 tr248 (by decide +kernel)

def s241 : Node := ⟨14997492614162666038348219795965276247151345664,13253513505881382611111839738755381223818936181,579584,[579583,524287,131071,16381,1093,191,127,73]⟩
def tr241 : Certificate := .node 21 [(892351,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done241 : EmptyState s241 :=
  verify_sound factor [] (by simp) 3 s241 tr241 (by decide +kernel)

def s247 : Node := ⟨16008065846952923808510355700185592713023848448,14146574062279157419024359238391072157326345359,618638,[618637,524287,131071,16381,191,127,73]⟩
def tr247 : Certificate := .node 21 [(892351,.known 0),(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done247 : EmptyState s247 :=
  verify_sound factor [s248] (by simp [done248]) 3 s247 tr247 (by decide +kernel)

def s265 : Node := ⟨2509520567358270473133466528586849815803981060021166276608,2217684983975645937113422117120096567256127283326141064621,1048574,[1048573,618637,149503,131071,16381,191,127]⟩
def tr265 : Certificate := .node 22 [(4194271,.node 22 []),(1237273,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done265 : EmptyState s265 :=
  verify_sound factor [] (by simp) 3 s265 tr265 (by decide +kernel)

def s258 : Node := ⟨2242185135787775223397212252375992660054114782150656,1981440029669784344509053376463145759104602415868043,579584,[579583,524287,149503,131071,16381,1093,191,127]⟩
def tr258 : Certificate := .node 22 [(4194271,.node 22 []),(1048573,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done258 : EmptyState s258 :=
  verify_sound factor [] (by simp) 3 s258 tr258 (by decide +kernel)

def s263 : Node := ⟨2393269876382849921067532218600546852967917438369792,2114955262032920871616398779217180460736760610206577,618638,[618637,524287,149503,131071,16381,191,127]⟩
def tr263 : Certificate := .node 22 [(4194271,.node 22 []),(1048573,.known 0),(1237273,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done263 : EmptyState s263 :=
  verify_sound factor [s265] (by simp [done265]) 3 s263 tr263 (by decide +kernel)

def s273 : Node := ⟨4056525087948477903286682241612784561898850474786816,3584792025009247647834549367593752988030342969020833,1048574,[1048573,149503,131071,16381,1093,283,191,127]⟩
def tr273 : Certificate := .node 22 [(4194271,.node 22 []),(2474551,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done273 : EmptyState s273 :=
  verify_sound factor [] (by simp) 3 s273 tr273 (by decide +kernel)

def s292 : Node := ⟨13774498280616131124221055407137824884330140862385244842224327382035840496700489728,12172589113448461071609179309365193512557358764919729079654756740695319019271619957,4636664,[4636663,4194271,1048573,776221,149503,16381,1093]⟩
def tr292 : Certificate := .node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(33554167,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done292 : EmptyState s292 :=
  verify_sound factor [] (by simp) 3 s292 tr292 (by decide +kernel)

def s289 : Node := ⟨2970777757589536598774691331340339710690733868657561738832990137313344356352,2625290885589153464810614726445547910761976612257506978543568238773298602739,4194272,[4194271,1048573,776221,579583,149503,16381,1093]⟩
def tr289 : Certificate := .node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(4636663,.known 0),(33554167,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done289 : EmptyState s289 :=
  verify_sound factor [s292] (by simp [done292]) 3 s289 tr289 (by decide +kernel)

def s284 : Node := ⟨2833159850987661909197339750308838203780309132839038292798591360565248,2503679653766741528544617042824436554023398096515461468627905008781743,4194272,[4194271,776221,579583,524287,149503,16381,1093]⟩
def tr284 : Certificate := .node 24 [(16777183,.node 24 []),(4636663,.node 24 [(16777183,.node 24 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done284 : EmptyState s284 :=
  verify_sound factor [] (by simp) 3 s284 tr284 (by decide +kernel)

def s302 : Node := ⟨11332639403950647636789359001235352815121236531356153171194365442260992,10014728291485101284735030843334612615366044523010330322090860848909421,4194272,[4194271,3104887,579583,524287,149503,16381,1093]⟩
def tr302 : Certificate := .node 23 [(4636663,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done302 : EmptyState s302 :=
  verify_sound factor [] (by simp) 3 s302 tr302 (by decide +kernel)

def s313 : Node := ⟨11883111030358146395098765325361358842762935474630246955331960549253377425408,10501173688787407109438465496487904753932219403626511096825780232923498306233,4194272,[4194271,3104887,1048573,579583,149503,16381,1093]⟩
def tr313 : Certificate := .node 24 [(4636663,.node 24 [(6209773,.node 24 [])]),(6209773,.node 24 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done313 : EmptyState s313 :=
  verify_sound factor [] (by simp) 3 s313 tr313 (by decide +kernel)

def s312 : Node := ⟨2833176062582051520525794542023349664199874370243571936996923554136064,2503694608380671422861914620320886455341636104015813736600658429778023,3104888,[3104887,1048573,579583,149503,131071,16381,1093]⟩
def tr312 : Certificate := .node 23 [(4194271,.known 0),(4636663,.node 24 [(6209773,.node 24 [])]),(6209773,.node 24 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done312 : EmptyState s312 :=
  verify_sound factor [s313] (by simp [done313]) 3 s312 tr312 (by decide +kernel)

def s283 : Node := ⟨675483099567138685616321437977517481884891855568508263841398784,596928442097981157761293212294683999680373084265528257145974833,776222,[776221,579583,524287,149503,131071,16381,1093]⟩
def tr283 : Certificate := .node 23 [(4194271,.known 0),(1048573,.node 24 [(4194271,.known 1),(4636663,.node 25 [(33548287,.node 25 [])])]),(4636663,.node 24 [(16777183,.node 24 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done283 : EmptyState s283 :=
  verify_sound factor [s284,s289] (by simp [done284,done289]) 4 s283 tr283 (by decide +kernel)

def s301 : Node := ⟨2701932398268554742465285751910069927539567422274033055365595136,2387716075447938696554188044438380976185383472601157703470009651,3104888,[3104887,579583,524287,149503,131071,16381,1093]⟩
def tr301 : Certificate := .node 23 [(4194271,.known 0),(4636663,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done301 : EmptyState s301 :=
  verify_sound factor [s302] (by simp [done302]) 3 s301 tr301 (by decide +kernel)

def s309 : Node := ⟨912488973058626114863336307790602966741432982524191512543100928,806372215278904328196779663904318081573221860897293117785174929,1048574,[1048573,579583,388111,149503,131071,16381,1093]⟩
def tr309 : Certificate := .node 23 [(4194271,.node 23 [(4636663,.node 24 [])]),(3104887,.known 0),(4636663,.node 23 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done309 : EmptyState s309 :=
  verify_sound factor [s312] (by simp [done312]) 3 s309 tr309 (by decide +kernel)

def s333 : Node := ⟨131621434092387915597188842195165159466100149637740993416767928961302604951261985235795968,116314422526722686397825579612315728278360419282806323397745474047512164603002767247151871,33548288,[33548287,4194271,1237273,1048573,776221,149503]⟩
def tr333 : Certificate := .node 28 [(99356287,.node 28 []),(33554167,.node 29 [(99356287,.node 29 []),(397425151,.node 29 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done333 : EmptyState s333 :=
  verify_sound factor [] (by simp) 3 s333 tr333 (by decide +kernel)

def s332 : Node := ⟨3923342797474133869280865902759781943749265227416105209802894531050365519434612736,3467074862174712121600294513168905711291918400567108639488671181557262956615423233,4194272,[4194271,1237273,1048573,776221,149503,16381]⟩
def tr332 : Certificate := .node 27 [(33548287,.known 0),(99356287,.node 28 []),(33554167,.node 28 [(99356287,.node 28 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done332 : EmptyState s332 :=
  verify_sound factor [s333] (by simp [done333]) 3 s332 tr332 (by decide +kernel)

def s327 : Node := ⟨756020858496626540999681014265508101311148116864312531039462266765312,668099575423075295746431325175992660993467995024126778568925420181751,1048574,[1048573,776221,618637,149503,131071,16381]⟩
def tr327 : Certificate := .node 24 [(4194271,.node 24 []),(1237273,.node 26 [(33548287,.node 26 [(67108351,.node 26 [])]),(4194271,.known 0),(67108351,.node 26 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done327 : EmptyState s327 :=
  verify_sound factor [s332] (by simp [done332]) 4 s327 tr327 (by decide +kernel)

def s356 : Node := ⟨1205074001607214310968819908794574581165761180622522194075045072994304,1064930691107860571144138492767492721332418379053757128060578187661163,1237274,[1237273,1048573,388111,149503,131071,16381]⟩
def tr356 : Certificate := .node 24 [(4194271,.node 24 []),(3104887,.node 24 [(4194271,.node 24 [(6209773,.node 24 [])]),(6209773,.node 24 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done356 : EmptyState s356 :=
  verify_sound factor [] (by simp) 4 s356 tr356 (by decide +kernel)

def s325 : Node := ⟨720999050612190022830702472372486921582213670055058137088524288,637151228787194878893917090346587849385276938300077132034608387,776222,[776221,618637,524287,149503,131071,16381]⟩
def tr325 : Certificate := .node 23 [(4194271,.node 23 []),(1048573,.known 0),(1237273,.node 24 [(4194271,.node 24 [(16777183,.node 24 [])]),(16777183,.node 24 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done325 : EmptyState s325 :=
  verify_sound factor [s327] (by simp [done327]) 4 s325 tr325 (by decide +kernel)

def s350 : Node := ⟨973975046438553069868775961342899455711314697166934885946884096,860707936815771920299027371297597798814342816058991934731120931,1048574,[1048573,618637,388111,149503,131071,16381]⟩
def tr350 : Certificate := .node 23 [(4194271,.node 23 []),(3104887,.node 23 [(4194271,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])]),(1237273,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done350 : EmptyState s350 :=
  verify_sound factor [s356] (by simp [done356]) 4 s350 tr350 (by decide +kernel)

def s362 : Node := ⟨1149250316722724682253059782899990445276881918321951711634128896,1015599954517101404617645593361161045852237640158345797632189831,1237274,[1237273,524287,388111,149503,131071,16381]⟩
def tr362 : Certificate := .node 23 [(4194271,.node 23 []),(3104887,.node 23 [(4194271,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done362 : EmptyState s362 :=
  verify_sound factor [] (by simp) 4 s362 tr362 (by decide +kernel)

def s376 : Node := ⟨1222073100095090409899943123871323942776143911082591969842561024,1079954117556944210815763242702897920741029060699775116213426323,1048574,[1048573,776221,149503,131071,16381,1093,283]⟩
def tr376 : Certificate := .node 23 [(4194271,.node 23 []),(2474551,.node 23 [(4194271,.node 23 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done376 : EmptyState s376 :=
  verify_sound factor [] (by simp) 3 s376 tr376 (by decide +kernel)

def s384 : Node := ⟨3895900185754212279475103845371597822845258788667739543787536384,3442835921154740536288451031334760013794569076569287887858033113,2474552,[2474551,1048573,388111,149503,131071,16381]⟩
def tr384 : Certificate := .node 22 [(4194271,.node 22 []),(3104887,.node 23 [(4194271,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done384 : EmptyState s384 :=
  verify_sound factor [] (by simp) 4 s384 tr384 (by decide +kernel)

def s323 : Node := ⟨928856758262700648565362064425495440199084372840576712704,820837401702858952403912146600759125797004897187884806047,618638,[618637,524287,388111,149503,131071,16381]⟩
def tr323 : Certificate := .node 22 [(4194271,.node 23 []),(776221,.known 0),(3104887,.node 23 [(4194271,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])]),(1048573,.known 1),(1237273,.known 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done323 : EmptyState s323 :=
  verify_sound factor [s325,s350,s362] (by simp [done325,done350,done362]) 4 s323 tr323 (by decide +kernel)

def s382 : Node := ⟨1574386064933859656000400818156821041887686655470460731392,1391297217618364113848714789606179065937444440049644516463,1048574,[1048573,388111,149503,131071,16381,1093,283]⟩
def tr382 : Certificate := .node 22 [(4194271,.node 22 []),(2474551,.known 0),(3104887,.node 23 [(4194271,.node 23 [(6209773,.node 23 [])]),(6209773,.node 23 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done382 : EmptyState s382 :=
  verify_sound factor [s384] (by simp [done384]) 4 s382 tr382 (by decide +kernel)

def s280 : Node := ⟨870218957420865017503138841694151263278922596330055401472,769018671355169671731753214992487963711846348224962036773,579584,[579583,524287,388111,149503,131071,16381,1093]⟩
def tr280 : Certificate := .node 23 [(4194271,.node 23 [(4636663,.node 23 [])]),(776221,.known 0),(3104887,.known 1),(1048573,.known 2),(4636663,.node 23 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done280 : EmptyState s280 :=
  verify_sound factor [s283,s301,s309] (by simp [done283,done301,done309]) 3 s280 tr280 (by decide +kernel)

def s368 : Node := ⟨3715427033050802594261448257701981760796337491362306850816,3283353587356093029563464853028601741409104637034605971981,2474552,[2474551,524287,388111,149503,131071,16381]⟩
def tr368 : Certificate := .node 22 [(4194271,.node 22 []),(3104887,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done368 : EmptyState s368 :=
  verify_sound factor [] (by simp) 3 s368 tr368 (by decide +kernel)

def s372 : Node := ⟨1165461951273911435816588170097030770147022442939260338176,1029927451457308371296765454291592402952421110118012876751,776222,[776221,524287,149503,131071,16381,1093,283]⟩
def tr372 : Certificate := .node 23 [(4194271,.node 23 []),(2474551,.node 23 [(4194271,.node 23 [])]),(1048573,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done372 : EmptyState s372 :=
  verify_sound factor [s376] (by simp [done376]) 3 s372 tr372 (by decide +kernel)

def s402 : Node := ⟨1375196553444271131192593521828626483120372142896763109376,1215271843069148918233557365234285514203626903394661954301,776222,[776221,618637,149503,131071,16381]⟩
def tr402 : Certificate := .node 22 [(4194271,.node 22 []),(1237273,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done402 : EmptyState s402 :=
  verify_sound factor [] (by simp) 3 s402 tr402 (by decide +kernel)

def s408 : Node := ⟨2192021020360421528345222059059124842218173824924376891392,1937106879470788718044974590941909766696938203995799624313,1237274,[1237273,388111,149503,131071,16381]⟩
def tr408 : Certificate := .node 22 [(4194271,.node 22 []),(3104887,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done408 : EmptyState s408 :=
  verify_sound factor [] (by simp) 3 s408 tr408 (by decide +kernel)

def s394 : Node := ⟨1659810938684206042295720752132704283292622749958144,1466789509095532927064285811001394205295661247036379,579584,[579583,388111,149503,131071,16381,1093]⟩
def tr394 : Certificate := .node 22 [(4194271,.node 22 []),(776221,.node 22 [(4194271,.node 22 [])]),(3104887,.node 22 [(4194271,.node 22 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done394 : EmptyState s394 :=
  verify_sound factor [] (by simp) 3 s394 tr394 (by decide +kernel)

def s279 : Node := ⟨1501454418032355995857613118537004581353043901022208,1326848219073315938755541855079407028349427688915931,524288,[524287,388111,149503,131071,16381,1093,283]⟩
def tr279 : Certificate := .node 22 [(579583,.known 0),(4194271,.node 22 []),(618637,.known 1),(2474551,.known 2),(776221,.known 3),(3104887,.node 22 [(4194271,.node 22 [])]),(1048573,.known 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done279 : EmptyState s279 :=
  verify_sound factor [s280,s323,s368,s372,s382] (by simp [done280,done323,done368,done372,done382]) 3 s279 tr279 (by decide +kernel)

def s400 : Node := ⟨1771653667951012894755100373126021271131676431351808,1565626082094080059974617235599507761582882843152481,618638,[618637,388111,149503,131071,16381]⟩
def tr400 : Certificate := .node 22 [(4194271,.node 22 []),(776221,.known 0),(3104887,.node 22 [(4194271,.node 22 [])]),(1237273,.known 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done400 : EmptyState s400 :=
  verify_sound factor [s402,s408] (by simp [done402,done408]) 3 s400 tr400 (by decide +kernel)

def s428 : Node := ⟨5248065537099889296069480357824932915734515177253163903327532696469504,4637742833699629184380872933463874042166067131864453031828504834342513,3459374,[3459373,1048573,149503,131071,16381,1093,127]⟩
def tr428 : Certificate := .node 24 [(4194271,.node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(33554167,.node 25 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done428 : EmptyState s428 :=
  verify_sound factor [] (by simp) 4 s428 tr428 (by decide +kernel)

def s419 : Node := ⟨1446780504144028714777398745859483719740396880191295586304,1278529051547863862421582712016519786199106722032987962297,1729688,[1729687,524287,149503,131071,16381,1093,127]⟩
def tr419 : Certificate := .node 23 [(4194271,.node 23 []),(3459373,.node 23 [(4194271,.node 24 [(16777183,.node 24 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done419 : EmptyState s419 :=
  verify_sound factor [] (by simp) 4 s419 tr419 (by decide +kernel)

def s417 : Node := ⟨836440158077080210290756914460575386856124850372608,739167867682340135771143976925605491744521825066031,524288,[524287,216211,149503,131071,16381,1093,127]⟩
def tr417 : Certificate := .node 23 [(4194271,.node 23 []),(1729687,.known 0),(1048573,.node 23 [(4194271,.node 24 []),(1729687,.node 24 [(4194271,.node 24 []),(3459373,.known 1)])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done417 : EmptyState s417 :=
  verify_sound factor [s419,s428] (by simp [done419,done428]) 4 s417 tr417 (by decide +kernel)

def s416 : Node := ⟨1595382991937790318089975193902159475052118016,1409853510925008889732425135327798499189416913,216212,[216211,149503,131071,16381,1093,127]⟩
def tr416 : Certificate := .node 22 [(524287,.known 0),(4194271,.node 22 []),(1729687,.node 22 [(4194271,.node 22 []),(3459373,.node 22 [(4194271,.node 22 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done416 : EmptyState s416 :=
  verify_sound factor [s417] (by simp [done417]) 4 s416 tr416 (by decide +kernel)

def s278 : Node := ⟨2863797031464302055087305295061120188432777216,2530766963654097734171440175093807453454744613,388112,[388111,149503,131071,16381,1093,283]⟩
def tr278 : Certificate := .node 21 [(524287,.known 0),(579583,.known 1),(618637,.known 2),(776221,.node 22 [(4194271,.node 22 []),(2474551,.node 22 [(4194271,.node 22 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done278 : EmptyState s278 :=
  verify_sound factor [s279,s394,s400] (by simp [done279,done394,done400]) 4 s278 tr278 (by decide +kernel)

def s257 : Node := ⟨3868611169024291946287703339595283272233385984,3418733864985315898687596731552074093105909621,524288,[524287,149503,131071,16381,1093,283,191,127]⟩
def tr257 : Certificate := .node 22 [(579583,.known 0),(4194271,.node 22 []),(618637,.known 1),(2474551,.node 22 [(4194271,.node 22 [])]),(1048573,.known 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done257 : EmptyState s257 :=
  verify_sound factor [s258,s263,s273] (by simp [done258,done263,done273]) 3 s257 tr257 (by decide +kernel)

def s447 : Node := ⟨3571207393665033866592958232443003507163064302567424,3155916767831670391137887229414949114361462407103233,618638,[618637,524287,223087,131071,16381,127]⟩
def tr447 : Certificate := .node 21 [(1048573,.node 21 [(1237273,.node 22 [(4194271,.node 22 [])])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done447 : EmptyState s447 :=
  verify_sound factor [] (by simp) 4 s447 tr447 (by decide +kernel)

def s443 : Node := ⟨5772693228778435638601182327052336757785755648,5101403194169877312766432058565764922501341509,524288,[524287,223087,131071,16381,1093,283,127]⟩
def tr443 : Certificate := .node 21 [(579583,.node 21 [(1048573,.node 22 [(4194271,.node 22 [])])]),(618637,.known 0),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done443 : EmptyState s443 :=
  verify_sound factor [s447] (by simp [done447]) 4 s443 tr443 (by decide +kernel)

def s464 : Node := ⟨4822607091530594651853478651892169584641305049062621315072,4261795608029236061443028503418579221723155644368856357629,776222,[776221,618637,524287,131071,16381,73]⟩
def tr464 : Certificate := .node 21 [(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done464 : EmptyState s464 :=
  verify_sound factor [] (by simp) 3 s464 tr464 (by decide +kernel)

def s459 : Node := ⟨5820706853467900641475404281451675294834403068346368,5143834380281129286581227232848089762157591140144091,579584,[579583,524287,388111,131071,16381,1093,73]⟩
def tr459 : Certificate := .node 21 [(776221,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done459 : EmptyState s459 :=
  verify_sound factor [] (by simp) 3 s459 tr459 (by decide +kernel)

def s463 : Node := ⟨6212922451992593165168571171510430759037111868850176,5490441005885226065054963088371197406052085223626849,618638,[618637,524287,388111,131071,16381,73]⟩
def tr463 : Certificate := .node 21 [(776221,.known 0),(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done463 : EmptyState s463 :=
  verify_sound factor [s464] (by simp [done464]) 3 s463 tr463 (by decide +kernel)

def s458 : Node := ⟨10042904658285771590443152815556805044366999552,8875060828701202910681002087445783886272701477,524288,[524287,388111,131071,16381,1093,283,73]⟩
def tr458 : Certificate := .node 21 [(579583,.known 0),(618637,.known 1),(776221,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done458 : EmptyState s458 :=
  verify_sound factor [s459,s463] (by simp [done459,done463]) 3 s458 tr458 (by decide +kernel)

def s476 : Node := ⟨11850209144578157739960806220074521558832381952,10472205120258991859525342204500964941057255327,618638,[618637,388111,131071,16381,73]⟩
def tr476 : Certificate := .node 20 [(776221,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done476 : EmptyState s476 :=
  verify_sound factor [] (by simp) 3 s476 tr476 (by decide +kernel)

def s480 : Node := ⟨10671172623727728476094119180103271317504,9430269030889071722523461972855384167471,216212,[216211,131071,16381,1093,127,73]⟩
def tr480 : Certificate := .node 21 [(524287,.node 21 [(1729687,.node 21 []),(1048573,.node 21 [(1729687,.node 21 [])])]),(1729687,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done480 : EmptyState s480 :=
  verify_sound factor [] (by simp) 4 s480 tr480 (by decide +kernel)

def s240 : Node := ⟨25876305443495103450661543099818622058496,22867326173958488449647142408861856237707,524288,[524287,131071,16381,1093,283,191,127,73]⟩
def tr240 : Certificate := .node 21 [(579583,.known 0),(892351,.node 21 [(1048573,.node 21 [])]),(618637,.known 1),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done240 : EmptyState s240 :=
  verify_sound factor [s241,s247] (by simp [done241,done247]) 3 s240 tr240 (by decide +kernel)

def s256 : Node := ⟨7378790224121650593352705649557653946368,6520729800634606424892466781652175417483,149504,[149503,131071,16381,1093,283,191,127]⟩
def tr256 : Certificate := .node 21 [(524287,.known 0),(579583,.node 21 []),(388111,.known 1),(216211,.known 2),(618637,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done256 : EmptyState s256 :=
  verify_sound factor [s257,s278,s416] (by simp [done257,done278,done416]) 3 s256 tr256 (by decide +kernel)

def s442 : Node := ⟨11010538537556525494768490461449311748096,9730172966657340946402317926185018744507,223088,[223087,131071,16381,1093,283,127]⟩
def tr442 : Certificate := .node 21 [(524287,.known 0),(579583,.node 21 []),(618637,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done442 : EmptyState s442 :=
  verify_sound factor [s443] (by simp [done443]) 3 s442 tr442 (by decide +kernel)

def s457 : Node := ⟨19155320469447653942953401213754282082304,16927867425095802319494860806096248593371,388112,[388111,131071,16381,1093,283,73]⟩
def tr457 : Certificate := .node 20 [(524287,.known 0),(579583,.node 21 [(776221,.node 21 [])]),(618637,.known 1),(776221,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done457 : EmptyState s457 :=
  verify_sound factor [s458,s476] (by simp [done458,done476]) 3 s457 tr457 (by decide +kernel)

def s489 : Node := ⟨114421788132954910570894010894510469414912,101117054923525284854100752559722449846411,579584,[579583,524287,16381,1093,191,127,73]⟩
def tr489 : Certificate := .node 20 [(892351,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done489 : EmptyState s489 :=
  verify_sound factor [] (by simp) 3 s489 tr489 (by decide +kernel)

def s495 : Node := ⟨122131850028632536380846829987988225654784,107930618231944193750138163578450398313329,618638,[618637,524287,16381,191,127,73]⟩
def tr495 : Certificate := .node 20 [(892351,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done495 : EmptyState s495 :=
  verify_sound factor [] (by simp) 3 s495 tr495 (by decide +kernel)

def s504 : Node := ⟨18259200106680678719082124470524191688292827136,16135951217530352798226905869469069899037625487,618638,[618637,524287,149503,16381,191,127]⟩
def tr504 : Certificate := .node 20 [(1048573,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done504 : EmptyState s504 :=
  verify_sound factor [] (by simp) 3 s504 tr504 (by decide +kernel)

def s516 : Node := ⟨5500786213777084524770374087314505932481488571587052437504,4861115187853872167709997561219399023317720459141054329597,776222,[776221,618637,524287,149503,16381]⟩
def tr516 : Certificate := .node 21 [(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done516 : EmptyState s516 :=
  verify_sound factor [] (by simp) 3 s516 tr516 (by decide +kernel)

def s511 : Node := ⟨6639243754736824169182883008530817133170490999832576,5867191608785846386551969657609142859304089754598363,579584,[579583,524287,388111,149503,16381,1093]⟩
def tr511 : Certificate := .node 21 [(776221,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done511 : EmptyState s511 :=
  verify_sound factor [] (by simp) 3 s511 tr511 (by decide +kernel)

def s515 : Node := ⟨7086614671804051579020401492504085084526705725407232,6262540162986922754872642663905510187585391865385057,618638,[618637,524287,388111,149503,16381]⟩
def tr515 : Certificate := .node 21 [(776221,.known 0),(1048573,.node 21 [(1237273,.node 21 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done515 : EmptyState s515 :=
  verify_sound factor [s516] (by simp [done516]) 3 s515 tr515 (by decide +kernel)

def s510 : Node := ⟨11455188125857208220349221180244480753731108864,10123125779717221496406847091114030016933018661,524288,[524287,388111,149503,16381,1093,283]⟩
def tr510 : Certificate := .node 21 [(579583,.known 0),(618637,.known 1),(776221,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done510 : EmptyState s510 :=
  verify_sound factor [s511,s515] (by simp [done511,done515]) 3 s510 tr510 (by decide +kernel)

def s509 : Node := ⟨21849037410463730278681223259438478000128,19308366943519907028796912933401038013403,388112,[388111,149503,16381,1093,283]⟩
def tr509 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 [(776221,.node 20 [])]),(618637,.node 20 [(776221,.node 20 [])]),(776221,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done509 : EmptyState s509 :=
  verify_sound factor [s510] (by simp [done510]) 3 s509 tr509 (by decide +kernel)

def s531 : Node := ⟨12171806273939440293044854689805293846528,10756410731016082045093309239479354694703,216212,[216211,149503,16381,1093,127]⟩
def tr531 : Certificate := .node 20 [(524287,.node 21 [(1729687,.node 21 []),(1048573,.node 21 [(1729687,.node 21 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done531 : EmptyState s531 :=
  verify_sound factor [] (by simp) 4 s531 tr531 (by decide +kernel)

def s501 : Node := ⟨29515160896486602373410822598230615785472,26083068451337945836131537346568455975051,524288,[524287,149503,16381,1093,283,191,127]⟩
def tr501 : Certificate := .node 21 [(579583,.node 21 [(1048573,.node 21 [])]),(618637,.known 0),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done501 : EmptyState s501 :=
  verify_sound factor [s504] (by simp [done504]) 3 s501 tr501 (by decide +kernel)

def s547 : Node := ⟨4530695326526312676757105983348178573654900707021876853125018550272,4003796337672052304107163089842894285215051728547161796712768878179,33548288,[33548287,16777183,4194271,74167,1093,283,191]⟩
def tr547 : Certificate := .node 26 [(55350271,.node 25 []),(33554167,.node 26 [(55350271,.node 25 []),(56663587,.node 25 [])]),(56663587,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done547 : EmptyState s547 :=
  verify_sound factor [] (by simp) 3 s547 tr547 (by decide +kernel)

def s546 : Node := ⟨135049971149833716604468936934969038469411634567518821023744,119344285378029951398328119997390456484858727020761501077917,16777184,[16777183,4194271,74167,16381,1093,283,191]⟩
def tr546 : Certificate := .node 25 [(33548287,.known 0),(33554167,.node 26 [(55350271,.node 25 []),(56663587,.node 25 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done546 : EmptyState s546 :=
  verify_sound factor [s547] (by simp [done547]) 3 s546 tr546 (by decide +kernel)

def s579 : Node := ⟨765160295466242713083587444217527554070546062961832392881482946557309070718258459859822570675352016781312,676175365553975661578917348472058553525590418410889540119447206099776289100336383233843128712200235446211,316742528,[316742527,113327173,33554167,33548287,16777183]⟩
def tr579 : Certificate := .node 31 [(2147483647,.node 32 []),(1073733343,.node 31 [(2147483647,.node 32 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done579 : EmptyState s579 :=
  verify_sound factor [] (by simp) 3 s579 tr579 (by decide +kernel)

def s577 : Node := ⟨2415716955653781714729470885000727007112054314859267628505771560165451071724282190043714529787904,2134779222601755846883539413297850444710224902672729955581389947361808757370734695293515571125693,113327174,[113327173,33554167,33548287,16777183,2474551]⟩
def tr577 : Certificate := .node 31 [(2147483647,.node 31 []),(316742527,.known 0),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done577 : EmptyState s577 :=
  verify_sound factor [s579] (by simp [done579]) 3 s577 tr577 (by decide +kernel)

def s571 : Node := ⟨376190580931079811860797688605745352873295079281427482708192718108931609373704192,332441205618009416596771785931981026367496760904943206149425726263992635636145043,33554168,[33554167,33548287,16777183,2474551,74167,191]⟩
def tr571 : Certificate := .node 29 [(316742527,.node 29 []),(56663587,.node 30 [(316742527,.node 30 [(1073733343,.node 30 [])]),(1073733343,.node 30 []),(113327173,.known 0)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done571 : EmptyState s571 :=
  verify_sound factor [s577] (by simp [done577]) 4 s571 tr571 (by decide +kernel)

def s570 : Node := ⟨11211441181646340086894650125306201985794881854362399410654220903612678144,9907598231182714701180684531133823896373191469928107771217378940266722629,33548288,[33548287,16777183,4194271,2474551,74167,191]⟩
def tr570 : Certificate := .node 28 [(33554167,.known 0),(56663587,.node 28 [(113327173,.node 29 [(316742527,.node 29 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done570 : EmptyState s570 :=
  verify_sound factor [s571] (by simp [done571]) 4 s570 tr570 (by decide +kernel)

def s588 : Node := ⟨11213406208122447615234425333589164158638887304217356268915800356457283584,9909334733484586458818949114510109752175923644177218531289711640537492589,33554168,[33554167,16777183,2474551,74167,16381,191]⟩
def tr588 : Certificate := .node 28 [(56663587,.node 28 [(113327173,.node 29 [(316742527,.node 29 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done588 : EmptyState s588 :=
  verify_sound factor [] (by simp) 4 s588 tr588 (by decide +kernel)

def s563 : Node := ⟨668255243647941161454428235710248036010982644904079219173743394816,590540034711591016273750160031861361729987177819310176876379004763,33548288,[33548287,4194271,2474551,524287,74167,191]⟩
def tr563 : Certificate := .node 27 [(33554167,.node 28 [(56663587,.node 28 [(113327173,.node 28 [])])]),(56663587,.node 27 [(113327173,.node 27 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done563 : EmptyState s563 :=
  verify_sound factor [] (by simp) 4 s563 tr563 (by decide +kernel)

def s569 : Node := ⟨334188176208763323091021816830301504082559499142322833601947762688,295323520726489394262684247667662551485063647807952393253860590267,16777184,[16777183,4194271,2474551,74167,16381,191]⟩
def tr569 : Certificate := .node 28 [(33548287,.known 0),(33554167,.known 1),(56663587,.node 28 [(113327173,.node 28 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done569 : EmptyState s569 :=
  verify_sound factor [s570,s588] (by simp [done570,done588]) 3 s569 tr569 (by decide +kernel)

def s601 : Node := ⟨2673036269857162360212845071875691892608510333703298071907167895552,2362174077731914485540081823786260805840440798872583047499167063899,33548288,[33548287,16777183,2474551,131071,74167,191]⟩
def tr601 : Certificate := .node 26 [(67108351,.node 26 []),(56663587,.node 26 [(67108351,.node 26 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done601 : EmptyState s601 :=
  verify_sound factor [] (by simp) 3 s601 tr601 (by decide +kernel)

def s562 : Node := ⟨19919205523928409147269399729436209561900227066850004959232,17602688170385302125075720260526606372778055041060969130149,4194272,[4194271,2474551,524287,74167,16381,191]⟩
def tr562 : Certificate := .node 27 [(33548287,.known 0),(16777183,.known 1),(33554167,.node 27 [(56663587,.node 27 [(113327173,.node 27 [])])]),(56663587,.node 27 [(113327173,.node 27 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done562 : EmptyState s562 :=
  verify_sound factor [s563,s569] (by simp [done563,done569]) 4 s562 tr562 (by decide +kernel)

def s558 : Node := ⟨159325681226191615959677444789047547705771739387450127024128,140796823741620657385693523387463843354420154973131249000453,33548288,[33548287,2474551,524287,131071,74167,191]⟩
def tr558 : Certificate := .node 26 [(67108351,.node 26 []),(56663587,.node 26 [(67108351,.node 26 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done558 : EmptyState s558 :=
  verify_sound factor [] (by simp) 3 s558 tr558 (by decide +kernel)

def s600 : Node := ⟨79677278013625087521987562282632481651776398655672029282304,70411168168792477706539288393063431400847405379374006413477,16777184,[16777183,2474551,131071,74167,16381,191]⟩
def tr600 : Certificate := .node 26 [(33548287,.known 0),(67108351,.node 26 []),(56663587,.node 26 [(67108351,.node 26 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done600 : EmptyState s600 :=
  verify_sound factor [s601] (by simp [done601]) 3 s600 tr600 (by decide +kernel)

def s543 : Node := ⟨8049620910746029643858524585232482308676571382153216,7113487727828322037038525478168203594420989925469699,4194272,[4194271,524287,74167,16381,1093,283,191]⟩
def tr543 : Certificate := .node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(16777183,.known 0),(33554167,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done543 : EmptyState s543 :=
  verify_sound factor [s546] (by simp [done546]) 3 s543 tr543 (by decide +kernel)

def s557 : Node := ⟨4749144910947217812118384246285460161358211166765056,4196840921911174105124757141473835708941566971009019,2474552,[2474551,524287,131071,74167,16381,191]⟩
def tr557 : Certificate := .node 26 [(33548287,.known 0),(4194271,.known 1),(67108351,.node 26 []),(16777183,.known 2),(56663587,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done557 : EmptyState s557 :=
  verify_sound factor [s558,s562,s600] (by simp [done558,done562,done600]) 2 s557 tr557 (by decide +kernel)

def s615 : Node := ⟨41259838514892351751207401158600992989888849868789049720832,36461511453962279467891410541038431428069580772213695080933,4636664,[4636663,4194271,74167,16381,1093,191]⟩
def tr615 : Certificate := .node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(33554167,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done615 : EmptyState s615 :=
  verify_sound factor [] (by simp) 3 s615 tr615 (by decide +kernel)

def s612 : Node := ⟨8898604366176274957859228350081220677169803520114688,7863739817615013096248619004883130697242732709324291,4194272,[4194271,579583,74167,16381,1093,191]⟩
def tr612 : Certificate := .node 25 [(33548287,.node 25 [(33554167,.node 25 [])]),(4636663,.known 0),(33554167,.node 25 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done612 : EmptyState s612 :=
  verify_sound factor [s615] (by simp [done615]) 3 s612 tr612 (by decide +kernel)

def s636 : Node := ⟨239582515905487303779468259552017073865406486960359158027081316760413011968,211720076053444391205827521929339854982403054103334526711187975528450652217,607576064,[607576063,33554167,1237273,16381,191]⟩
def tr636 : Certificate := .node 31 [(2147483647,.node 31 []),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done636 : EmptyState s636 :=
  verify_sound factor [] (by simp) 3 s636 tr636 (by decide +kernel)

def s631 : Node := ⟨394256037869101883219416733222084726575590391631626945411669819392,348405717936670241704700140088378885486714253807892973588621790799,33548288,[33548287,4194271,1237273,74167,191]⟩
def tr631 : Certificate := .node 30 [(607576063,.node 31 [(2147483647,.node 31 [])]),(906617407,.node 30 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done631 : EmptyState s631 :=
  verify_sound factor [] (by simp) 3 s631 tr631 (by decide +kernel)

def s635 : Node := ⟨394325139025699511064787864243475322071618817031539869923317645312,348466782921045378981343315247328720029582623802831624575025391559,33554168,[33554167,1237273,74167,16381,191]⟩
def tr635 : Certificate := .node 30 [(607576063,.known 0),(906617407,.node 30 [(1073733343,.node 30 [])]),(1073733343,.node 30 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done635 : EmptyState s635 :=
  verify_sound factor [s636] (by simp [done636]) 3 s635 tr635 (by decide +kernel)

def s626 : Node := ⟨93998681503989699099013305103265769739203940905984863502336,83067049777343963159438228976711062658257955627543612129169,33548288,[33548287,1237273,131071,74167,191]⟩
def tr626 : Certificate := .node 26 [(67108351,.node 26 []),(56663587,.node 26 [(67108351,.node 26 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done626 : EmptyState s626 :=
  verify_sound factor [] (by simp) 3 s626 tr626 (by decide +kernel)

def s630 : Node := ⟨11751897380548953294410037651461819052453299304919134633984,10385201424343074259043394379223561712307822268478058912177,4194272,[4194271,1237273,74167,16381,191]⟩
def tr630 : Certificate := .node 29 [(33548287,.known 0),(33554167,.known 1),(56663587,.node 29 [(113327173,.node 30 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done630 : EmptyState s630 :=
  verify_sound factor [s631,s635] (by simp [done631,done635]) 3 s630 tr630 (by decide +kernel)

def s623 : Node := ⟨2264568763230904489573661921637277680091004928,2001211089493079684021880480793440708414328519,618638,[618637,131071,74167,16381,191]⟩
def tr623 : Certificate := .node 24 [(4194271,.node 24 []),(1237273,.node 26 [(33548287,.known 0),(4194271,.known 1),(67108351,.node 26 []),(56663587,.node 26 [(67108351,.node 26 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done623 : EmptyState s623 :=
  verify_sound factor [s626,s630] (by simp [done626,done630]) 4 s623 tr623 (by decide +kernel)

def s541 : Node := ⟨1919193822133144832728665328627347560834531328,1696000980343979212844979611038057291582015069,524288,[524287,131071,74167,16381,1093,283,191]⟩
def tr541 : Certificate := .node 25 [(33548287,.node 25 []),(4194271,.known 0),(2474551,.known 1),(16777183,.node 25 [(33548287,.node 25 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done541 : EmptyState s541 :=
  verify_sound factor [s543,s557] (by simp [done543,done557]) 3 s541 tr541 (by decide +kernel)

def s611 : Node := ⟨2121608795561249951805516750006013123891298304,1874876424917467921421534041287062923984342621,579584,[579583,131071,74167,16381,1093,191]⟩
def tr611 : Certificate := .node 24 [(4194271,.known 0),(4636663,.node 25 [(33548287,.node 25 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done611 : EmptyState s611 :=
  verify_sound factor [s612] (by simp [done612]) 3 s611 tr611 (by decide +kernel)

def s653 : Node := ⟨9058275052923617958294647686549110720364019712,8004890162408605017866497178122930691704671943,618638,[618637,524287,74167,16381,191]⟩
def tr653 : Certificate := .node 21 [(1048573,.node 21 [(1237273,.node 22 [])]),(1237273,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done653 : EmptyState s653 :=
  verify_sound factor [] (by simp) 3 s653 tr653 (by decide +kernel)

def s660 : Node := ⟨3165838124626552662459794525399597708306546688,2797675061311442573783871998246365748870757529,524288,[524287,216211,74167,16381,1093]⟩
def tr660 : Certificate := .node 22 [(1729687,.node 22 [(3459373,.node 22 [])]),(1048573,.node 23 [(1729687,.node 23 [(3459373,.node 23 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done660 : EmptyState s660 :=
  verify_sound factor [] (by simp) 4 s660 tr660 (by decide +kernel)

def s540 : Node := ⟨3660571712747850099046068818335242387456,3234871321135140129060952514630454868387,131072,[131071,74167,16381,1093,283,191]⟩
def tr540 : Certificate := .node 23 [(524287,.known 0),(579583,.known 1),(4194271,.node 23 []),(618637,.known 2),(2474551,.node 23 [(4194271,.node 23 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done540 : EmptyState s540 :=
  verify_sound factor [s541,s611,s623] (by simp [done541,done611,done623]) 3 s540 tr540 (by decide +kernel)

def s650 : Node := ⟨14642286850991400396184275273340969549824,12939559325434148002570970016541090642339,524288,[524287,74167,16381,1093,283,191]⟩
def tr650 : Certificate := .node 21 [(579583,.node 21 [(1048573,.node 22 [])]),(618637,.known 0),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done650 : EmptyState s650 :=
  verify_sound factor [s653] (by simp [done653]) 3 s650 tr650 (by decide +kernel)

def s670 : Node := ⟨44042154150226101979073961845797246992384,38920914574313748371237207761944022113979,524288,[524287,223087,16381,1093,283,127]⟩
def tr670 : Certificate := .node 20 [(579583,.node 20 [(1048573,.node 20 [])]),(618637,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done670 : EmptyState s670 :=
  verify_sound factor [] (by simp) 3 s670 tr670 (by decide +kernel)

def s681 : Node := ⟨44408469035857396251490816356290247305560326144,39244641303424321830009897176706439732340419621,579584,[579583,524287,388111,16381,1093,73]⟩
def tr681 : Certificate := .node 20 [(776221,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done681 : EmptyState s681 :=
  verify_sound factor [] (by simp) 3 s681 tr681 (by decide +kernel)

def s685 : Node := ⟨47400836578312630959843224880298086235329527808,41889060172618092980559872804595962539784431519,618638,[618637,524287,388111,16381,73]⟩
def tr685 : Certificate := .node 20 [(776221,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done685 : EmptyState s685 :=
  verify_sound factor [] (by simp) 3 s685 tr685 (by decide +kernel)

def s680 : Node := ⟨76621281877790615771813604855017128329216,67711857151476702784605306188598422887387,524288,[524287,388111,16381,1093,283,73]⟩
def tr680 : Certificate := .node 20 [(579583,.known 0),(618637,.known 1),(776221,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done680 : EmptyState s680 :=
  verify_sound factor [s681,s685] (by simp [done681,done685]) 3 s680 tr680 (by decide +kernel)

def s708 : Node := ⟨2296555022315332599089613738010307541468338422370863669051392,2029475935305279616818382923144630158581862037451015483821859,36803072,[36803071,33548287,524287,131071,1093,191,73]⟩
def tr708 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done708 : EmptyState s708 :=
  verify_sound factor [] (by simp) 3 s708 tr708 (by decide +kernel)

def s733 : Node := ⟨323206376855918968687999276123389037027966963678331117131594865452706168832,285618842855744313979671840599495122339230783814046672591695319589625860763,36803072,[36803071,33554167,33548287,524287,1093,191,73]⟩
def tr733 : Certificate := .node 29 [(38273023,.node 30 [(1073733343,.node 30 [])]),(57110527,.node 29 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done733 : EmptyState s733 :=
  verify_sound factor [] (by simp) 3 s733 tr733 (by decide +kernel)

def s727 : Node := ⟨9632376426556574691048792392151968632569490731474287102919520026624,8512172060648810443712455761440751079865305069681708164344992369789,36803072,[36803071,33548287,4194271,524287,1093,191,73]⟩
def tr727 : Certificate := .node 28 [(38273023,.node 29 []),(57110527,.node 28 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done727 : EmptyState s727 :=
  verify_sound factor [] (by simp) 2 s727 tr727 (by decide +kernel)

def s752 : Node := ⟨129462016900831619889105158431410096794999230631320186415385372598832660781755006976,114406128305182107021079524269133789992543314649770843201448423409451281100885458757,878673344,[878673343,33554167,33548287,16777183,1093,73]⟩
def tr752 : Certificate := .node 31 [(2147483647,.node 31 []),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done752 : EmptyState s752 :=
  verify_sound factor [] (by simp) 3 s752 tr752 (by decide +kernel)

def s750 : Node := ⟨147338049782504406881273455851427418281849267788098720809021574915140091904,130203253821917876278488084586325944785767006760976522763873608726799944699,33554168,[33554167,33548287,16777183,71881,1093,191,73]⟩
def tr750 : Certificate := .node 31 [(2147483647,.node 31 []),(878673343,.known 0),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done750 : EmptyState s750 :=
  verify_sound factor [s752] (by simp [done752]) 3 s750 tr750 (by decide +kernel)

def s775 : Node := ⟨26564295696172133421795818685615618649987562999929868605492520862182803992423131993516015616,23474979637198927266917771855677628212933426604942300791382478033525637424740337993870992603,1073733344,[1073733343,153064063,36803071,16777183,1093,191]⟩
def tr775 : Certificate := .node 31 [(2147483647,.node 32 []),(1224512503,.node 32 [(2147483647,.node 32 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done775 : EmptyState s775 :=
  verify_sound factor [] (by simp) 3 s775 tr775 (by decide +kernel)

def s773 : Node := ⟨24740123648588241497132661166211877136217130460959093215505581674646032034209726464,21862951160303985518421003207756051041188004352531595725422562418764001654683026821,153064064,[153064063,36803071,33554167,16777183,1093,191]⟩
def tr773 : Certificate := .node 31 [(2147483647,.node 32 []),(1073733343,.known 0),(1224512503,.node 31 [(2147483647,.node 32 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done773 : EmptyState s773 :=
  verify_sound factor [s775] (by simp [done775]) 3 s773 tr773 (by decide +kernel)

def s764 : Node := ⟨168088240909312151626716216528385055420987675747755869267993113485998292992,148540285475711495580019595832073285002074494068922504394986193956603954171,38273024,[38273023,33554167,16777183,71881,16381,1093,191]⟩
def tr764 : Certificate := .node 30 [(878673343,.node 30 [(1073733343,.node 30 [])]),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done764 : EmptyState s764 :=
  verify_sound factor [] (by simp) 3 s764 tr764 (by decide +kernel)

def s771 : Node := ⟨161632475984619364981271248398395309405982650904650573079684998267431550976,142835298709560489835037262846969187281981429909720844960339007979711094267,36803072,[36803071,33554167,16777183,16381,1093,191,73]⟩
def tr771 : Certificate := .node 31 [(2147483647,.node 31 []),(153064063,.known 0),(1073733343,.node 31 [(2147483647,.node 31 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done771 : EmptyState s771 :=
  verify_sound factor [s773] (by simp [done773]) 3 s771 tr771 (by decide +kernel)

def s744 : Node := ⟨4391050607558035916172126689340871699809372945504079278884863868928,3880389992155605480490339235252835952856973226633119003188891821597,33548288,[33548287,16777183,4194271,71881,1093,191,73]⟩
def tr744 : Certificate := .node 29 [(38273023,.node 30 [(878673343,.node 30 [])]),(57110527,.node 30 []),(36803071,.node 31 [(2147483647,.node 31 [])]),(33554167,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done744 : EmptyState s744 :=
  verify_sound factor [s750] (by simp [done750]) 3 s744 tr744 (by decide +kernel)

def s758 : Node := ⟨4817061057351187041242424738363213458488455172086238975726800863232,4256857239506511660236931611116115243808062048142063695407458870301,36803072,[36803071,16777183,4194271,16381,1093,191,73]⟩
def tr758 : Certificate := .node 29 [(38273023,.node 30 []),(57110527,.node 29 []),(153064063,.node 29 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done758 : EmptyState s758 :=
  verify_sound factor [] (by simp) 2 s758 tr758 (by decide +kernel)

def s763 : Node := ⟨4391820225893625537054929773210108911722984725423208504977111646208,3881070107153842945199797670334880132203680228471174184359207631877,33554168,[33554167,16777183,71881,16381,1093,191,73]⟩
def tr763 : Certificate := .node 29 [(38273023,.known 0),(57110527,.node 30 [(1073733343,.node 30 [])]),(36803071,.known 1),(153064063,.node 29 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done763 : EmptyState s763 :=
  verify_sound factor [s764,s771] (by simp [done764,done771]) 3 s763 tr763 (by decide +kernel)

def s787 : Node := ⟨9634064690750209628819189704207530262884561014807405884067612196864,8513663986949447343754744932267186170764271326701320773597034018149,36803072,[36803071,33554167,524287,16381,1093,191,73]⟩
def tr787 : Certificate := .node 28 [(38273023,.node 29 []),(57110527,.node 28 []),(153064063,.node 28 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done787 : EmptyState s787 :=
  verify_sound factor [] (by simp) 2 s787 tr787 (by decide +kernel)

def s724 : Node := ⟨261727510859869923115352772511815552586737616128194056814592,231289722008492455526672101940643787032481747778105478326659,33548288,[33548287,4194271,524287,71881,1093,191,73]⟩
def tr724 : Certificate := .node 28 [(38273023,.node 28 []),(57110527,.node 28 []),(36803071,.known 0),(33554167,.node 28 [(38273023,.node 29 []),(57110527,.node 28 []),(36803071,.known 1)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done724 : EmptyState s724 :=
  verify_sound factor [s727,s733] (by simp [done727,done733]) 3 s724 tr724 (by decide +kernel)

def s737 : Node := ⟨287119760822268328298862594483270461746646825360336929947648,253728962693350347328090276604607295742560717621192049666947,36803072,[36803071,4194271,524287,16381,1093,191,73]⟩
def tr737 : Certificate := .node 28 [(38273023,.node 28 []),(57110527,.node 28 []),(153064063,.node 28 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done737 : EmptyState s737 :=
  verify_sound factor [] (by simp) 2 s737 tr737 (by decide +kernel)

def s741 : Node := ⟨130887472039051170544742154632178896872751686926739131334656,115665816026779712492931136402071317467177183342717886108131,16777184,[16777183,4194271,71881,16381,1093,191,73]⟩
def tr741 : Certificate := .node 28 [(38273023,.node 29 []),(57110527,.node 28 []),(33548287,.known 0),(36803071,.known 1),(153064063,.node 28 []),(33554167,.known 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done741 : EmptyState s741 :=
  verify_sound factor [s744,s758,s763] (by simp [done744,done758,done763]) 2 s741 tr741 (by decide +kernel)

def s784 : Node := ⟨261773383774871011550861561344866272654754500244093913792512,231330260101105349163789753639504327526479280131305367793819,33554168,[33554167,524287,71881,16381,1093,191,73]⟩
def tr784 : Certificate := .node 28 [(38273023,.node 28 []),(57110527,.node 28 []),(36803071,.known 0),(153064063,.node 28 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done784 : EmptyState s784 :=
  verify_sound factor [s787] (by simp [done787]) 2 s784 tr784 (by decide +kernel)

def s803 : Node := ⟨38529726175508441036124682171526723519801943886385696014590309040128,34048889160712836997531888065672395637846919883068540307912867843197,36803072,[36803071,33548287,16777183,131071,1093,191,73]⟩
def tr803 : Certificate := .node 26 [(38273023,.node 27 [(67108351,.node 27 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(67108351,.node 27 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done803 : EmptyState s803 :=
  verify_sound factor [] (by simp) 3 s803 tr803 (by decide +kernel)

def s798 : Node := ⟨1046916033952503775666462902105746050759076413142514190516224,925164347309843708356074091362440803862452670948805883832707,33548288,[33548287,16777183,131071,71881,1093,191,73]⟩
def tr798 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(36803071,.known 0),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done798 : EmptyState s798 :=
  verify_sound factor [s803] (by simp [done803]) 3 s798 tr798 (by decide +kernel)

def s810 : Node := ⟨1148485614989010498423188753224209936429600934819258020397056,1014921839696698582479990351390292912357847656515772036524931,36803072,[36803071,16777183,131071,16381,1093,191,73]⟩
def tr810 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done810 : EmptyState s810 :=
  verify_sound factor [] (by simp) 3 s810 tr810 (by decide +kernel)

def s703 : Node := ⟨62401177334200052623042275873337626311964893103783936,55144200746325751370541412784401338643230670545156829,33548288,[33548287,524287,131071,71881,1093,191,73]⟩
def tr703 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(36803071,.known 0),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done703 : EmptyState s703 :=
  verify_sound factor [s708] (by simp [done708]) 3 s703 tr703 (by decide +kernel)

def s715 : Node := ⟨68455207679012788941409282584265031392014353232297984,60494174719122905345908806704337248533192232361998557,36803072,[36803071,524287,131071,16381,1093,191,73]⟩
def tr715 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done715 : EmptyState s715 :=
  verify_sound factor [] (by simp) 3 s715 tr715 (by decide +kernel)

def s793 : Node := ⟨31206243190487209829200908913913760689042505332686848,27577096479168778672844729489837761429143987916545661,16777184,[16777183,131071,71881,16381,1093,191,73]⟩
def tr793 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(33548287,.known 0),(36803071,.known 1),(67108351,.node 26 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done793 : EmptyState s793 :=
  verify_sound factor [s798,s810] (by simp [done798,done810]) 3 s793 tr793 (by decide +kernel)

def s721 : Node := ⟨7801516156647693113739597457605453744368046921744384,6894233437566945088036003207574913945158563469368957,4194272,[4194271,524287,71881,16381,1093,191,73]⟩
def tr721 : Certificate := .node 27 [(38273023,.node 28 []),(57110527,.node 27 []),(33548287,.known 0),(36803071,.known 1),(16777183,.known 2),(33554167,.known 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done721 : EmptyState s721 :=
  verify_sound factor [s724,s737,s741,s784] (by simp [done724,done737,done741,done784]) 2 s721 tr721 (by decide +kernel)

def s698 : Node := ⟨1860040587889315026240453041101162190808809472,1643726272710310108249086243491399088222616867,524288,[524287,131071,71881,16381,1093,191,73]⟩
def tr698 : Certificate := .node 26 [(38273023,.node 26 [(67108351,.node 26 [])]),(57110527,.node 26 [(67108351,.node 26 [])]),(33548287,.known 0),(36803071,.known 1),(4194271,.known 2),(67108351,.node 26 []),(16777183,.known 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done698 : EmptyState s698 :=
  verify_sound factor [s703,s715,s721,s793] (by simp [done703,done715,done721,done793]) 3 s698 tr698 (by decide +kernel)

def s825 : Node := ⟨2121608795561249951805516750006013123891298304,1874877043350622884646971036008687183942640931,524288,[524287,149503,71881,16381,1093,191]⟩
def tr825 : Certificate := .node 24 [(1048573,.node 26 [(33548287,.node 26 [(36803071,.node 26 [])]),(36803071,.node 26 [])]),(16777183,.node 24 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done825 : EmptyState s825 :=
  verify_sound factor [] (by simp) 4 s825 tr825 (by decide +kernel)

def s697 : Node := ⟨3547745872286443760376840669824909574144,3135165038824746957771385221245995205341,131072,[131071,71881,16381,1093,191,73]⟩
def tr697 : Certificate := .node 23 [(524287,.known 0),(892351,.node 24 [(4194271,.node 24 [])]),(4194271,.node 23 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done697 : EmptyState s697 :=
  verify_sound factor [s698] (by simp [done698]) 3 s697 tr697 (by decide +kernel)

def s820 : Node := ⟨14190983489145775041507362679299638296576,12540731914079469205614409316259119776477,524288,[524287,71881,16381,1093,191,73]⟩
def tr820 : Certificate := .node 21 [(892351,.node 21 [(1048573,.node 21 [])]),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done820 : EmptyState s820 :=
  verify_sound factor [] (by simp) 3 s820 tr820 (by decide +kernel)

def s239 : Node := ⟨49355135809889037038157545280110592,43616046504983889453004065347532661,131072,[131071,16381,1093,283,191,127,73]⟩
def tr239 : Certificate := .node 20 [(524287,.known 0),(149503,.known 1),(579583,.node 21 [(892351,.node 21 [])]),(223087,.known 2),(892351,.node 20 []),(388111,.known 3),(216211,.known 4),(618637,.node 20 [(892351,.node 20 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done239 : EmptyState s239 :=
  verify_sound factor [s240,s256,s442,s457,s480] (by simp [done240,done256,done442,done457,done480]) 3 s239 tr239 (by decide +kernel)

def s539 : Node := ⟨27927945806486893455856848284418048,24680297862495442386652673090389597,74168,[74167,16381,1093,283,191]⟩
def tr539 : Certificate := .node 21 [(131071,.known 0),(524287,.known 1),(579583,.node 21 []),(216211,.node 21 [(524287,.known 2),(1729687,.node 21 [])]),(618637,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done539 : EmptyState s539 :=
  verify_sound factor [s540,s650,s660] (by simp [done540,done650,done660]) 3 s539 tr539 (by decide +kernel)

def s696 : Node := ⟨27067152956286954958929753645514752,23919593493791509622810425046318371,71882,[71881,16381,1093,191,73]⟩
def tr696 : Certificate := .node 21 [(131071,.known 0),(524287,.known 1),(149503,.node 22 [(524287,.known 2)]),(223087,.node 21 [(524287,.node 22 [(1048573,.node 23 [])])]),(892351,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done696 : EmptyState s696 :=
  verify_sound factor [s697,s820,s825] (by simp [done697,done820,done825]) 4 s696 tr696 (by decide +kernel)

def s679 : Node := ⟨146143497233945113700511178693804032,129150364497835541954321404476171301,388112,[388111,16381,1093,283,73]⟩
def tr679 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 [(776221,.node 20 [])]),(618637,.node 19 []),(776221,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done679 : EmptyState s679 :=
  verify_sound factor [s680] (by simp [done680]) 3 s679 tr679 (by decide +kernel)

def s488 : Node := ⟨197420543239556148152630181120442368,174465184319632019666037051741894517,524288,[524287,16381,1093,283,191,127,73]⟩
def tr488 : Certificate := .node 20 [(579583,.known 0),(892351,.node 20 [(1048573,.node 20 [])]),(618637,.known 1),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done488 : EmptyState s488 :=
  verify_sound factor [s489,s495] (by simp [done489,done495]) 3 s488 tr488 (by decide +kernel)

def s500 : Node := ⟨56295701783154682871648450085126144,49749599840045520556739986584768373,149504,[149503,16381,1093,283,191,127]⟩
def tr500 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 []),(388111,.known 1),(216211,.known 2),(618637,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done500 : EmptyState s500 :=
  verify_sound factor [s501,s509,s531] (by simp [done501,done509,done531]) 2 s500 tr500 (by decide +kernel)

def s669 : Node := ⟨84003742504551128347537921611399168,74235894794861875978685734649045317,223088,[223087,16381,1093,283,127]⟩
def tr669 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 []),(618637,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done669 : EmptyState s669 :=
  verify_sound factor [s670] (by simp [done670]) 2 s669 tr669 (by decide +kernel)

def s835 : Node := ⟨81414586057493045624497369232965632,71947791890571306563034248406248401,216212,[216211,16381,1093,127,73]⟩
def tr835 : Certificate := .node 20 [(524287,.node 20 [(1048573,.node 20 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done835 : EmptyState s835 :=
  verify_sound factor [] (by simp) 3 s835 tr835 (by decide +kernel)

def s844 : Node := ⟨16974942501025769361680667284628748148863401984,15001122880931976985081778926577347125989066341,579584,[579583,524287,131071,18541,8191,1093,191]⟩
def tr844 : Certificate := .node 20 [(1048447,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done844 : EmptyState s844 :=
  verify_sound factor [] (by simp) 3 s844 tr844 (by decide +kernel)

def s850 : Node := ⟨18118761868770669836247040373143771217487986688,16011942475350580410605618987791274578413269599,618638,[618637,524287,131071,18541,8191,191]⟩
def tr850 : Certificate := .node 20 [(1048447,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done850 : EmptyState s850 :=
  verify_sound factor [] (by simp) 3 s850 tr850 (by decide +kernel)

def s869 : Node := ⟨2489606243506572415904323626356256496707524174263911186432,2200106393460235386702249623935764875904175754312706067069,618638,[618637,524287,524221,131071,18541,191]⟩
def tr869 : Certificate := .node 20 [(1048573,.node 21 [(1237273,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done869 : EmptyState s869 :=
  verify_sound factor [] (by simp) 3 s869 tr869 (by decide +kernel)

def s866 : Node := ⟨4024334495305125802010745583614741572143198727307264,3556376992420814446439914883745661633404041068207537,524288,[524287,524221,131071,18541,1093,283,191]⟩
def tr866 : Certificate := .node 20 [(579583,.node 21 [(1048573,.node 21 [])]),(618637,.known 0),(1048573,.node 21 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done866 : EmptyState s866 :=
  verify_sound factor [s869] (by simp [done869]) 3 s866 tr866 (by decide +kernel)

def s858 : Node := ⟨7676775288532579330914661314509390243338125312,6784117752666937124685800232622618386909416197,524288,[524287,262111,131071,18541,1093,283,191]⟩
def tr858 : Certificate := .node 20 [(579583,.node 20 [(1048573,.node 21 [])]),(618637,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done858 : EmptyState s858 :=
  verify_sound factor [] (by simp) 3 s858 tr858 (by decide +kernel)

def s887 : Node := ⟨1659601993367980689819998405694027909843874517876736,1466616234826148106436399218232634506329398065178461,524222,[524221,216211,131071,18541,1093]⟩
def tr887 : Certificate := .node 20 [(524287,.node 21 [(1729687,.node 21 []),(1048573,.node 21 [(1729687,.node 21 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done887 : EmptyState s887 :=
  verify_sound factor [] (by simp) 4 s887 tr887 (by decide +kernel)

def s882 : Node := ⟨3165838124626552662459794525399597708306546688,2797705995803579227914179741430874585965457441,262112,[262111,216211,131071,18541,1093]⟩
def tr882 : Certificate := .node 20 [(524287,.node 21 [(1729687,.node 21 []),(1048573,.node 21 [(1729687,.node 21 [])])]),(524221,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done882 : EmptyState s882 :=
  verify_sound factor [s887] (by simp [done887]) 4 s882 tr882 (by decide +kernel)

def s857 : Node := ⟨14642286850991400396184275273340969549824,12939702400911975930522405157142211015931,262112,[262111,131071,18541,1093,283,191]⟩
def tr857 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 []),(524221,.node 20 [(524287,.known 1),(579583,.node 20 []),(618637,.node 20 [])]),(618637,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done857 : EmptyState s857 :=
  verify_sound factor [s858,s866] (by simp [done858,done866]) 3 s857 tr857 (by decide +kernel)

def s877 : Node := ⟨12078188425659842595759806973353366913024,10673745076717799817307094099182692012031,216212,[216211,131071,18541,8191,1093]⟩
def tr877 : Certificate := .node 20 [(524287,.node 20 [(1048447,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]),(262111,.known 0),(1048447,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done877 : EmptyState s877 :=
  verify_sound factor [s882] (by simp [done882]) 4 s877 tr877 (by decide +kernel)

def s843 : Node := ⟨29288148915473459173615329761740745342976,25882613673851677818503611953037523747227,524288,[524287,131071,18541,8191,1093,283,191]⟩
def tr843 : Certificate := .node 20 [(579583,.known 0),(1048447,.node 20 [(1048573,.node 20 [])]),(618637,.known 1),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done843 : EmptyState s843 :=
  verify_sound factor [s844,s850] (by simp [done844,done850]) 3 s843 tr843 (by decide +kernel)

def s903 : Node := ⟨30703235590401655593954052609365398957391347712,27133210187004100422213265205466210171617223247,524288,[524287,524221,18541,1093,283,191]⟩
def tr903 : Certificate := .node 20 [(579583,.node 20 [(1048573,.node 20 [])]),(618637,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done903 : EmptyState s903 :=
  verify_sound factor [] (by simp) 3 s903 tr903 (by decide +kernel)

def s897 : Node := ⟨58569147403965601584737101093363878199296,51759105772191690951360714670847238419707,524288,[524287,262111,18541,1093,283,191]⟩
def tr897 : Certificate := .node 20 [(579583,.node 20 [(1048573,.node 20 [])]),(618637,.node 19 []),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done897 : EmptyState s897 :=
  verify_sound factor [] (by simp) 3 s897 tr897 (by decide +kernel)

def s911 : Node := ⟨24153428074848576831510883525082379976704,21344965673593542644171325017974033813471,262112,[262111,216211,18541,1093]⟩
def tr911 : Certificate := .node 19 [(524287,.node 20 [(1048573,.node 20 [])]),(524221,.node 19 [(524287,.node 20 [(1048573,.node 20 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done911 : EmptyState s911 :=
  verify_sound factor [] (by simp) 4 s911 tr911 (by decide +kernel)

def s842 : Node := ⟨55862710791537206980925235293847552,49367261965014730135409826970795621,131072,[131071,18541,8191,1093,283,191]⟩
def tr842 : Certificate := .node 20 [(524287,.known 0),(579583,.node 20 [(1048447,.node 20 [])]),(262111,.known 1),(1048447,.node 20 []),(216211,.known 2),(618637,.node 20 [(1048447,.node 20 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done842 : EmptyState s842 :=
  verify_sound factor [s843,s857,s877] (by simp [done843,done857,done877]) 3 s842 tr842 (by decide +kernel)

def s918 : Node := ⟨223450843166148827923700941175390208,197477035659308963375920426996548127,131072,[131071,74167,8191,1093,283,191]⟩
def tr918 : Certificate := .node 18 [(262111,.node 18 []),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done918 : EmptyState s918 :=
  verify_sound factor [] (by simp) 3 s918 tr918 (by decide +kernel)

def s929 : Node := ⟨32377133371402300570832571572549339578368,28613428899298952715200256683471095853983,149504,[149503,131071,71881,8191,1093,191]⟩
def tr929 : Certificate := .node 18 [(262111,.node 19 [(524287,.node 19 []),(524221,.node 19 [(524287,.node 19 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done929 : EmptyState s929 :=
  verify_sound factor [] (by simp) 4 s929 tr929 (by decide +kernel)

def s928 : Node := ⟨216563659643904514734271802577518592,191390332630776323653707662611928161,131072,[131071,71881,8191,1093,191,73]⟩
def tr928 : Certificate := .node 18 [(149503,.known 0),(262111,.node 18 []),(223087,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done928 : EmptyState s928 :=
  verify_sound factor [s929] (by simp [done929]) 3 s928 tr928 (by decide +kernel)

def s224 : Node := ⟨3012766195207486084614671302656,2662599750014278093706371121881,131072,[131071,8191,1093,283,191,127,73]⟩
def tr224 : Certificate := .node 18 [(149503,.known 0),(262111,.node 18 []),(223087,.node 18 [(262111,.node 18 [])]),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done224 : EmptyState s224 :=
  verify_sound factor [s225] (by simp [done225]) 3 s224 tr224 (by decide +kernel)

def s238 : Node := ⟨376549803237068458848247873536,332766565487284673596783921291,16382,[16381,1093,283,191,127,73]⟩
def tr238 : Certificate := .node 20 [(131071,.known 0),(524287,.known 1),(149503,.known 2),(579583,.node 20 [(892351,.node 20 [])]),(74167,.known 3),(223087,.known 4),(892351,.node 20 []),(388111,.known 5),(71881,.known 6),(216211,.known 7),(618637,.node 20 [(892351,.node 19 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done238 : EmptyState s238 :=
  verify_sound factor [s239,s488,s500,s539,s669,s679,s696,s835] (by simp [done239,done488,done500,done539,done669,done679,done696,done835]) 3 s238 tr238 (by decide +kernel)

def s841 : Node := ⟨426198660213754325721170313216,376645192033437832437456241051,18542,[18541,8191,1093,283,191]⟩
def tr841 : Certificate := .node 19 [(131071,.known 0),(524287,.node 19 []),(262111,.node 19 [(524287,.known 1),(524221,.node 19 [(524287,.known 2)])]),(216211,.node 19 [(524287,.node 19 []),(262111,.known 3)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done841 : EmptyState s841 :=
  verify_sound factor [s842,s897,s903,s911] (by simp [done842,done897,done903,done911]) 4 s841 tr841 (by decide +kernel)

def s927 : Node := ⟨1652249600554691427110838337536,1460203497575942227141836581791,71882,[71881,8191,1093,191,73]⟩
def tr927 : Certificate := .node 18 [(131071,.known 0),(149503,.node 18 [(262111,.node 18 [])]),(262111,.node 18 []),(223087,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done927 : EmptyState s927 :=
  verify_sound factor [s928] (by simp [done928]) 3 s927 tr927 (by decide +kernel)

def s234 : Node := ⟨3436436441408538815263609454592,3037030696541451715813441583833,149504,[149503,8191,1093,283,191,127]⟩
def tr234 : Certificate := .node 18 [(262111,.node 18 []),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done234 : EmptyState s234 :=
  verify_sound factor [] (by simp) 3 s234 tr234 (by decide +kernel)

def s917 : Node := ⟨1704794640855017302884681252864,1506641710670620986914881453537,74168,[74167,8191,1093,283,191]⟩
def tr917 : Certificate := .node 18 [(131071,.known 0),(262111,.node 18 []),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done917 : EmptyState s917 :=
  verify_sound factor [s918] (by simp [done918]) 3 s917 tr917 (by decide +kernel)

def s223 : Node := ⟨22985581933650864293019648,20314178956552388352163111,8192,[8191,1093,283,191,127,73]⟩
def tr223 : Certificate := .node 18 [(131071,.known 0),(149503,.known 1),(16381,.known 2),(262111,.node 18 []),(18541,.known 3),(74167,.known 4),(223087,.node 18 [(262111,.node 18 [])]),(71881,.known 5),(216211,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done223 : EmptyState s223 :=
  verify_sound factor [s224,s234,s238,s841,s917,s927] (by simp [done224,done234,done238,done841,done917,done927]) 3 s223 tr223 (by decide +kernel)

def s944 : Node := ⟨26217929393070517084225536,23171209130883770525486503,9344,[9343,1093,283,191,127]⟩
def tr944 : Certificate := .node 17 [(131071,.node 18 [(216211,.node 18 [])]),(71881,.node 17 [(131071,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done944 : EmptyState s944 :=
  verify_sound factor [] (by simp) 3 s944 tr944 (by decide +kernel)

def s217 : Node := ⟨21010586776646128238592,18585708102975652655227,8192,[8191,547,283,191,127,73]⟩
def tr217 : Certificate := .node 14 [(9343,.node 14 [(16381,.node 15 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done217 : EmptyState s217 :=
  verify_sound factor [] (by simp) 3 s217 tr217 (by decide +kernel)

def s215 : Node := ⟨4680235207360512,4148153891421751,284,[283,191,137,127,73]⟩
def tr215 : Certificate := .node 12 [(547,.node 14 [(8191,.known 0),(9343,.node 14 []),(1093,.node 16 [(8191,.known 1),(9343,.known 2),(18541,.node 16 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done215 : EmptyState s215 :=
  verify_sound factor [s217,s223,s944] (by simp [done217,done223,done944]) 4 s215 tr215 (by decide +kernel)

def s953 : Node := ⟨18061752772067328,16077597698679967,548,[547,383,127,73,71]⟩
def tr953 : Certificate := .node 11 [(1531,.node 11 []),(1093,.node 11 [(1531,.node 12 [(3061,.node 12 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done953 : EmptyState s953 :=
  verify_sound factor [] (by simp) 4 s953 tr953 (by decide +kernel)

def s975 : Node := ⟨12336035365294176778283564153244380823552,10917216662777036897812036464043130414839,9344,[9343,8191,6121,1093,283,127]⟩
def tr975 : Certificate := .node 14 [(12241,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done975 : EmptyState s975 :=
  verify_sound factor [] (by simp) 3 s975 tr975 (by decide +kernel)

def s973 : Node := ⟨161158357454249980067992068685824,142655544120882590490318771306103,6122,[6121,1093,283,127,73]⟩
def tr973 : Certificate := .node 13 [(8191,.node 14 [(9343,.known 0),(12241,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done973 : EmptyState s973 :=
  verify_sound factor [s975] (by simp [done975]) 4 s973 tr973 (by decide +kernel)

def s967 : Node := ⟨5611714339270230540288,4973106442557988712473,1094,[1093,383,283,127,73]⟩
def tr967 : Certificate := .node 13 [(8191,.node 13 []),(1531,.node 13 [(8191,.node 13 []),(3061,.node 13 [(8191,.node 13 []),(6121,.known 0)])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done967 : EmptyState s967 :=
  verify_sound factor [s973] (by simp [done973]) 4 s967 tr967 (by decide +kernel)

def s961 : Node := ⟨5129537787267121152,4549960148726430661,548,[547,383,283,127,73]⟩
def tr961 : Certificate := .node 12 [(1531,.node 12 [(3061,.node 13 [(8191,.node 13 []),(6121,.node 13 [(8191,.node 13 [])])])]),(1093,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done961 : EmptyState s961 :=
  verify_sound factor [s967] (by simp [done967]) 5 s961 tr961 (by decide +kernel)

def s988 : Node := ⟨14613839425182892032,12984612121561328231,1094,[1093,283,127,73,3]⟩
def tr988 : Certificate := .node 12 [(1523,.node 12 []),(1697,.node 12 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done988 : EmptyState s988 :=
  verify_sound factor [] (by simp) 2 s988 tr988 (by decide +kernel)

def s984 : Node := ⟨13358171321008128,11879791511035067,548,[547,283,127,73,3]⟩
def tr984 : Certificate := .node 11 [(761,.node 11 [(1093,.node 12 [])]),(1523,.node 11 []),(1093,.known 0),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done984 : EmptyState s984 :=
  verify_sound factor [s988] (by simp [done988]) 3 s984 tr984 (by decide +kernel)

def s960 : Node := ⟨9360470414721024,8318025866044663,384,[383,283,137,127,73]⟩
def tr960 : Certificate := .node 12 [(547,.known 0),(1531,.node 12 [(3061,.node 12 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done960 : EmptyState s960 :=
  verify_sound factor [s961] (by simp [done961]) 3 s960 tr960 (by decide +kernel)

def s996 : Node := ⟨47035814510592,41978061876449,548,[547,127,73,71,3]⟩
def tr996 : Certificate := .node 11 [(761,.node 11 [(1093,.node 11 [])]),(1523,.node 11 []),(1093,.node 11 [(1523,.node 11 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done996 : EmptyState s996 :=
  verify_sound factor [] (by simp) 3 s996 tr996 (by decide +kernel)

def s959 : Node := ⟨24376225038336,21718083201161,284,[283,137,127,73,3]⟩
def tr959 : Certificate := .node 11 [(383,.known 0),(547,.known 1),(761,.node 11 []),(1523,.node 11 []),(821,.node 11 []),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done959 : EmptyState s959 :=
  verify_sound factor [s960,s984] (by simp [done960,done984]) 2 s959 tr959 (by decide +kernel)

def s214 : Node := ⟨16479701434368,14657787602197,192,[191,137,127,73,71]⟩
def tr214 : Certificate := .node 11 [(283,.known 0),(547,.node 12 [(1093,.node 12 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done214 : EmptyState s214 :=
  verify_sound factor [s215] (by simp [done215]) 3 s214 tr214 (by decide +kernel)

def s1007 : Node := ⟨99845017757024256,89312525904756929,1472,[1471,383,283,127,73,3]⟩
def tr1007 : Certificate := .node 11 [(1523,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [(1697,.node 11 [])]),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1007 : EmptyState s1007 :=
  verify_sound factor [] (by simp) 3 s1007 tr1007 (by decide +kernel)

def s1014 : Node := ⟨51686075768242176,46204508642773639,762,[761,383,283,73,23]⟩
def tr1014 : Certificate := .node 11 [(1471,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1014 : EmptyState s1014 :=
  verify_sound factor [] (by simp) 3 s1014 tr1014 (by decide +kernel)

def s1025 : Node := ⟨13961029297911430643712,12429521074501179401029,762,[761,733,383,283,73]⟩
def tr1025 : Certificate := .node 11 [(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1025 : EmptyState s1025 :=
  verify_sound factor [] (by simp) 2 s1025 tr1025 (by decide +kernel)

def s1024 : Node := ⟨18321560758413950976,16333142016427305389,734,[733,383,283,127,73,3]⟩
def tr1024 : Certificate := .node 11 [(761,.known 0),(1523,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [(1697,.node 11 [])]),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1024 : EmptyState s1024 :=
  verify_sound factor [s1025] (by simp [done1025]) 3 s1024 tr1024 (by decide +kernel)

def s1032 : Node := ⟨19020475882713120768,16957054671897925513,762,[761,383,367,283,73]⟩
def tr1032 : Certificate := .node 11 [(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1032 : EmptyState s1032 :=
  verify_sound factor [] (by simp) 2 s1032 tr1032 (by decide +kernel)

def s1042 : Node := ⟨36356847129977683968,32453057635773314363,762,[761,733,283,73,3]⟩
def tr1042 : Certificate := .node 11 [(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1042 : EmptyState s1042 :=
  verify_sound factor [] (by simp) 2 s1042 tr1042 (by decide +kernel)

def s1023 : Node := ⟨24961254439256064,22282594838236433,384,[383,367,283,127,73,3]⟩
def tr1023 : Certificate := .node 11 [(733,.known 0),(761,.known 1),(1523,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [(1697,.node 11 [])]),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1023 : EmptyState s1023 :=
  verify_sound factor [s1024,s1032] (by simp [done1024,done1032]) 3 s1023 tr1023 (by decide +kernel)

def s1040 : Node := ⟨47712397808369664,42645279416259283,734,[733,283,127,73,3,3]⟩
def tr1040 : Certificate := .node 11 [(1151,.node 11 []),(761,.known 0),(1523,.node 11 [(1697,.node 10 [])]),(1697,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1040 : EmptyState s1040 :=
  verify_sound factor [s1042] (by simp [done1042]) 3 s1040 tr1040 (by decide +kernel)

def s1006 : Node := ⟨67829495758848,60715517270399,384,[383,283,127,73,3,23]⟩
def tr1006 : Certificate := .node 11 [(1471,.known 0),(1103,.node 10 []),(761,.known 1),(1523,.node 10 []),(1531,.node 11 [(1697,.node 11 [])]),(1697,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1006 : EmptyState s1006 :=
  verify_sound factor [s1007,s1014] (by simp [done1007,done1014]) 3 s1006 tr1006 (by decide +kernel)

def s1022 : Node := ⟨65003266768896,58179098794351,368,[367,283,127,73,3,3]⟩
def tr1022 : Certificate := .node 11 [(383,.known 0),(1151,.node 10 []),(733,.known 1),(761,.node 11 [(1697,.node 10 [])]),(1523,.node 10 []),(1697,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1022 : EmptyState s1022 :=
  verify_sound factor [s1023,s1040] (by simp [done1023,done1040]) 3 s1022 tr1022 (by decide +kernel)

def s148 : Node := ⟨119418126336,106991150381,192,[191,127,73,71,3,23]⟩
def tr148 : Certificate := .node 10 [(383,.node 11 [(1471,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]),(367,.known 0),(283,.known 1),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done148 : EmptyState s148 :=
  verify_sound factor [s153,s164] (by simp [done153,done164]) 4 s148 tr148 (by decide +kernel)

def s213 : Node := ⟨85831778304,76742343467,138,[137,127,73,71,3]⟩
def tr213 : Certificate := .node 11 [(191,.known 0),(383,.node 11 [(547,.known 1),(1531,.node 11 [])]),(283,.known 2),(547,.known 3),(761,.node 10 []),(1523,.node 10 []),(821,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done213 : EmptyState s213 :=
  verify_sound factor [s214,s953,s959,s996] (by simp [done214,done953,done959,done996]) 3 s213 tr213 (by decide +kernel)

def s199 : Node := ⟨228884742144,205579854397,368,[367,127,73,71,3,3]⟩
def tr199 : Certificate := .node 10 [(383,.known 0),(733,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done199 : EmptyState s199 :=
  verify_sound factor [s200] (by simp [done200]) 3 s199 tr199 (by decide +kernel)

def s1005 : Node := ⟨176639311872,158526154753,284,[283,127,73,3,3,23]⟩
def tr1005 : Certificate := .node 10 [(383,.known 0),(367,.known 1),(827,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1005 : EmptyState s1005 :=
  verify_sound factor [s1006,s1022] (by simp [done1006,done1022]) 2 s1005 tr1005 (by decide +kernel)

def s1063 : Node := ⟨97504900153344,87497699761583,368,[367,283,191,73,3]⟩
def tr1063 : Certificate := .node 10 [(383,.node 10 [(733,.node 11 [(1531,.node 11 [])])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1063 : EmptyState s1063 :=
  verify_sound factor [] (by simp) 4 s1063 tr1063 (by decide +kernel)

def s1057 : Node := ⟨343327113216,309179151101,368,[367,191,73,71,3]⟩
def tr1057 : Certificate := .node 10 [(383,.node 10 [(733,.node 10 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1057 : EmptyState s1057 :=
  verify_sound factor [] (by simp) 3 s1057 tr1057 (by decide +kernel)

def s1073 : Node := ⟨128747667456,115415650411,192,[191,137,73,71]⟩
def tr1073 : Certificate := .node 10 [(283,.node 10 [(547,.node 11 [(1093,.node 11 [])])]),(547,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1073 : EmptyState s1073 :=
  verify_sound factor [] (by simp) 4 s1073 tr1073 (by decide +kernel)

def s1080 : Node := ⟨190439258112,171008529143,284,[283,137,73,3]⟩
def tr1080 : Certificate := .node 10 [(383,.node 10 [(547,.node 10 [])]),(547,.node 10 []),(821,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1080 : EmptyState s1080 :=
  verify_sound factor [] (by simp) 3 s1080 tr1080 (by decide +kernel)

def s1087 : Node := ⟨507838021632,458103140113,368,[367,283,73,3,3]⟩
def tr1087 : Certificate := .node 10 [(383,.node 10 [(733,.node 10 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1087 : EmptyState s1087 :=
  verify_sound factor [] (by simp) 3 s1087 tr1087 (by decide +kernel)

def s147 : Node := ⟨621969408,560163091,128,[127,73,71,3,3,23]⟩
def tr147 : Certificate := .node 10 [(191,.known 0),(383,.node 10 [(761,.node 10 [])]),(367,.known 1),(137,.known 2),(283,.known 3),(827,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done147 : EmptyState s147 :=
  verify_sound factor [s148,s199,s213,s1005] (by simp [done148,done199,done213,done1005]) 3 s147 tr147 (by decide +kernel)

def s1055 : Node := ⟨932954112,842450003,192,[191,73,71,3,23]⟩
def tr1055 : Certificate := .node 10 [(383,.node 10 []),(367,.known 0),(283,.node 10 [(383,.node 10 []),(367,.known 1)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1055 : EmptyState s1055 :=
  verify_sound factor [s1057,s1063] (by simp [done1057,done1063]) 3 s1055 tr1055 (by decide +kernel)

def s1069 : Node := ⟨1788162048,1618739011,368,[367,73,71,3,3]⟩
def tr1069 : Certificate := .node 9 [(383,.node 10 [(733,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1069 : EmptyState s1069 :=
  verify_sound factor [] (by simp) 3 s1069 tr1069 (by decide +kernel)

def s1072 : Node := ⟨670560768,604270421,138,[137,73,71,3]⟩
def tr1072 : Certificate := .node 9 [(191,.known 0),(383,.node 10 [(547,.node 10 [])]),(283,.known 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1072 : EmptyState s1072 :=
  verify_sound factor [s1073,s1080] (by simp [done1073,done1080]) 3 s1072 tr1072 (by decide +kernel)

def s1096 : Node := ⟨2573503488,2342582591,284,[283,137,3,37]⟩
def tr1096 : Certificate := .node 9 [(383,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1096 : EmptyState s1096 :=
  verify_sound factor [] (by simp) 2 s1096 tr1096 (by decide +kernel)

def s1103 : Node := ⟨6862675968,6275385481,368,[367,283,3,3,37]⟩
def tr1103 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1103 : EmptyState s1103 :=
  verify_sound factor [] (by simp) 3 s1103 tr1103 (by decide +kernel)

def s128 : Node := ⟨12607488,11540411,192,[191,71,3,23,37]⟩
def tr128 : Certificate := .node 9 [(383,.node 9 []),(367,.node 9 [(383,.node 9 []),(443,.node 9 [])]),(283,.known 0),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done128 : EmptyState s128 :=
  verify_sound factor [s133] (by simp [done133]) 3 s128 tr128 (by decide +kernel)

def s146 : Node := ⟨4859136,4410733,74,[73,71,3,3,23]⟩
def tr146 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.node 9 []),(367,.known 2),(137,.known 3),(283,.node 10 [(383,.node 10 []),(367,.known 4),(827,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done146 : EmptyState s146 :=
  verify_sound factor [s147,s1055,s1069,s1072,s1087] (by simp [done147,done1055,done1069,done1072,done1087]) 3 s146 tr146 (by decide +kernel)

def s1092 : Node := ⟨9061632,8277677,138,[137,71,3,37]⟩
def tr1092 : Certificate := .node 9 [(191,.node 9 [(283,.node 9 [])]),(383,.node 9 []),(283,.known 0),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1092 : EmptyState s1092 :=
  verify_sound factor [s1096] (by simp [done1096]) 3 s1092 tr1092 (by decide +kernel)

def s48 : Node := ⟨8404992,7673467,128,[127,71,3,3,23,37]⟩
def tr48 : Certificate := .node 9 [(191,.known 0),(383,.node 9 [(443,.node 9 [])]),(367,.known 1),(137,.known 2),(283,.known 3),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done48 : EmptyState s48 :=
  verify_sound factor [s49,s79,s88,s106] (by simp [done49,done79,done88,done106]) 3 s48 tr48 (by decide +kernel)

def s142 : Node := ⟨24164352,22174507,368,[367,71,3,3,37]⟩
def tr142 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done142 : EmptyState s142 :=
  verify_sound factor [] (by simp) 3 s142 tr142 (by decide +kernel)

def s1100 : Node := ⟨18648576,17099143,284,[283,3,3,23,37]⟩
def tr1100 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(367,.known 0),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1100 : EmptyState s1100 :=
  verify_sound factor [s1103] (by simp [done1103]) 3 s1100 tr1100 (by decide +kernel)

def s1120 : Node := ⟨256587595776,230847392381,212,[211,191,127,23,37]⟩
def tr1120 : Certificate := .node 10 [(367,.node 10 [(421,.node 10 [(733,.node 11 [])]),(733,.node 10 [])]),(421,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1120 : EmptyState s1120 :=
  verify_sound factor [] (by simp) 4 s1120 tr1120 (by decide +kernel)

def s1146 : Node := ⟨152331864681480192,136881180073455421,734,[733,421,127,3,37]⟩
def tr1146 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1146 : EmptyState s1146 :=
  verify_sound factor [] (by simp) 2 s1146 tr1146 (by decide +kernel)

def s1142 : Node := ⟨207536600383488,186741036935137,422,[421,367,127,3,37]⟩
def tr1142 : Certificate := .node 10 [(443,.node 10 [(733,.node 10 [])]),(887,.node 10 []),(733,.known 0),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1142 : EmptyState s1142 :=
  verify_sound factor [s1146] (by simp [done1146]) 3 s1142 tr1142 (by decide +kernel)

def s1135 : Node := ⟨188848470491136,169885551416051,384,[383,367,211,127,37]⟩
def tr1135 : Certificate := .node 10 [(421,.node 10 [(733,.node 10 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1135 : EmptyState s1135 :=
  verify_sound factor [] (by simp) 3 s1135 tr1135 (by decide +kernel)

def s1150 : Node := ⟨360975982657536,325133444355001,734,[733,211,127,3,37]⟩
def tr1150 : Certificate := .node 10 [(887,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1150 : EmptyState s1150 :=
  verify_sound factor [] (by simp) 2 s1150 tr1150 (by decide +kernel)

def s1134 : Node := ⟨491792891904,443565408397,368,[367,211,127,3,37]⟩
def tr1134 : Certificate := .node 10 [(383,.known 0),(443,.node 10 [(733,.node 10 [])]),(887,.node 10 []),(421,.known 1),(733,.known 2),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1134 : EmptyState s1134 :=
  verify_sound factor [s1135,s1142,s1150] (by simp [done1135,done1142,done1150]) 3 s1134 tr1134 (by decide +kernel)

def s1156 : Node := ⟨563958153216,508831163311,422,[421,127,3,23,37]⟩
def tr1156 : Certificate := .node 10 [(443,.node 10 []),(887,.node 9 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1156 : EmptyState s1156 :=
  verify_sound factor [] (by simp) 2 s1156 tr1156 (by decide +kernel)

def s1131 : Node := ⟨1336393728,1208625091,212,[211,127,3,23,37]⟩
def tr1131 : Certificate := .node 10 [(383,.node 10 [(421,.node 10 [])]),(367,.known 0),(443,.node 9 []),(887,.node 9 []),(421,.known 1),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1131 : EmptyState s1131 :=
  verify_sound factor [s1134,s1156] (by simp [done1134,done1156]) 3 s1131 tr1131 (by decide +kernel)

def s1161 : Node := ⟨869916672,784747097,138,[137,127,53,37]⟩
def tr1161 : Certificate := .node 9 [(211,.node 10 [(547,.node 10 []),(421,.node 10 [(547,.node 10 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1161 : EmptyState s1161 :=
  verify_sound factor [] (by simp) 4 s1161 tr1161 (by decide +kernel)

def s1127 : Node := ⟨2319777792,2102205727,368,[367,127,53,3,37]⟩
def tr1127 : Certificate := .node 9 [(383,.node 10 [(733,.node 10 [])]),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1127 : EmptyState s1127 :=
  verify_sound factor [] (by simp) 3 s1127 tr1127 (by decide +kernel)

def s1117 : Node := ⟨1210318848,1094063471,192,[191,127,53,23,37]⟩
def tr1117 : Certificate := .node 10 [(367,.node 10 [(733,.node 10 [])]),(211,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1117 : EmptyState s1117 :=
  verify_sound factor [s1120] (by simp [done1120]) 3 s1117 tr1117 (by decide +kernel)

def s1189 : Node := ⟨534857351216819953729536,473300727856038704205323,9344,[9343,8191,367,211,191,127]⟩
def tr1189 : Certificate := .node 14 [(11743,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1189 : EmptyState s1189 :=
  verify_sound factor [] (by simp) 3 s1189 tr1189 (by decide +kernel)

def s1213 : Node := ⟨5234653392177951614120627997553864822751232,4626021860306804791647360007474901239226579,388112,[388111,149503,131071,16381,733,211]⟩
def tr1213 : Certificate := .node 19 [(524287,.node 20 [(776221,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1213 : EmptyState s1213 :=
  verify_sound factor [] (by simp) 4 s1213 tr1213 (by decide +kernel)

def s1208 : Node := ⟨13487481428499895942719184146725339136,11919326842853732029361084863543937789,149504,[149503,131071,16381,733,211,191,127]⟩
def tr1208 : Certificate := .node 19 [(524287,.node 20 [(744727,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]),(388111,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1208 : EmptyState s1208 :=
  verify_sound factor [s1213] (by simp [done1213]) 4 s1208 tr1208 (by decide +kernel)

def s1238 : Node := ⟨2534919293120958853800651240011740320104448,2240159694394285278675142959715954552063733,524288,[524287,131071,53593,16381,733,191,73]⟩
def tr1238 : Certificate := .node 20 [(892351,.node 20 [(1048573,.node 20 [])]),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1238 : EmptyState s1238 :=
  verify_sound factor [] (by simp) 3 s1238 tr1238 (by decide +kernel)

def s1242 : Node := ⟨722848079679023423154091955159597825654784,638792483489060060649548621091910257925877,149504,[149503,131071,53593,16381,733,191]⟩
def tr1242 : Certificate := .node 20 [(524287,.node 21 [(1048573,.node 21 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1242 : EmptyState s1242 :=
  verify_sound factor [] (by simp) 3 s1242 tr1242 (by decide +kernel)

def s1237 : Node := ⟨4834974848024289805985739212058525696,4272773680053644814147867407957768459,131072,[131071,53593,16381,733,191,73]⟩
def tr1237 : Certificate := .node 20 [(524287,.known 0),(149503,.known 1),(223087,.node 20 [(524287,.node 20 [(1048573,.node 21 [])])]),(892351,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1237 : EmptyState s1237 :=
  verify_sound factor [s1238,s1242] (by simp [done1238,done1242]) 4 s1237 tr1237 (by decide +kernel)

def s1249 : Node := ⟨19339899392097159223942956848234102784,17091192516989153044343470025527802123,524288,[524287,53593,16381,733,191,73]⟩
def tr1249 : Certificate := .node 20 [(892351,.node 19 []),(1048573,.node 20 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1249 : EmptyState s1249 :=
  verify_sound factor [] (by simp) 2 s1249 tr1249 (by decide +kernel)

def s1252 : Node := ⟨5514893186027705559952483788754255872,4873637063034996762438286280656363787,149504,[149503,53593,16381,733,191]⟩
def tr1252 : Certificate := .node 20 [(524287,.node 20 [(1048573,.node 20 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1252 : EmptyState s1252 :=
  verify_sound factor [] (by simp) 3 s1252 tr1252 (by decide +kernel)

def s1206 : Node := ⟨90214853304927600216176049782784,79726338888542250184685824789763,131072,[131071,16381,733,211,191,127,73]⟩
def tr1206 : Certificate := .node 19 [(524287,.node 19 []),(149503,.known 0),(223087,.node 19 [(524287,.node 19 [])]),(388111,.node 19 [(524287,.node 19 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1206 : EmptyState s1206 :=
  verify_sound factor [s1208] (by simp [done1208]) 3 s1206 tr1206 (by decide +kernel)

def s1227 : Node := ⟨51048700255736314795176279146496,45113437574646665314582123941851,74168,[74167,16381,733,211,191]⟩
def tr1227 : Certificate := .node 19 [(131071,.node 20 [(524287,.node 20 [(1048573,.node 20 [])])]),(524287,.node 19 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1227 : EmptyState s1227 :=
  verify_sound factor [] (by simp) 4 s1227 tr1227 (by decide +kernel)

def s1223 : Node := ⟨102901317050933043996575806783488,90937940832478061732656994022659,149504,[149503,16381,733,211,191,127]⟩
def tr1223 : Certificate := .node 19 [(524287,.node 19 []),(388111,.node 19 [(524287,.node 19 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1223 : EmptyState s1223 :=
  verify_sound factor [] (by simp) 3 s1223 tr1223 (by decide +kernel)

def s1236 : Node := ⟨36887930664247816512952722259968,32598924857929250666797898909429,53594,[53593,16381,733,191,73]⟩
def tr1236 : Certificate := .node 19 [(131071,.known 0),(524287,.known 1),(149503,.known 2),(223087,.node 19 [(524287,.node 20 [(1048573,.node 20 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1236 : EmptyState s1236 :=
  verify_sound factor [s1237,s1249,s1252] (by simp [done1237,done1249,done1252]) 4 s1236 tr1236 (by decide +kernel)

def s1259 : Node := ⟨102109865094614061970964248264704,90239060456166403801615278519443,131072,[131071,18541,8191,733,211,191]⟩
def tr1259 : Certificate := .node 19 [(524287,.node 19 []),(262111,.node 19 [(524287,.node 19 []),(524221,.node 19 [(524287,.node 19 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1259 : EmptyState s1259 :=
  verify_sound factor [] (by simp) 4 s1259 tr1259 (by decide +kernel)

def s1270 : Node := ⟨295139473081692699669499402518528,260837169895222807774120469321639,131072,[131071,53593,8191,733,191,73]⟩
def tr1270 : Certificate := .node 18 [(149503,.node 18 [(262111,.node 18 [])]),(262111,.node 18 []),(223087,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1270 : EmptyState s1270 :=
  verify_sound factor [] (by simp) 3 s1270 tr1270 (by decide +kernel)

def s1198 : Node := ⟨5506949902632621182772314112,4867000725751922970800673023,131072,[131071,8191,733,211,191,127,73]⟩
def tr1198 : Certificate := .node 18 [(149503,.node 18 [(262111,.node 18 [])]),(262111,.node 18 []),(223087,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1198 : EmptyState s1198 :=
  verify_sound factor [] (by simp) 3 s1198 tr1198 (by decide +kernel)

def s1205 : Node := ⟨688284708442135621766479872,608268334631934220267533053,16382,[16381,733,211,191,127,73]⟩
def tr1205 : Certificate := .node 19 [(131071,.known 0),(524287,.node 19 []),(149503,.known 1),(74167,.known 2),(223087,.node 19 [(524287,.node 19 [])]),(388111,.node 19 [(524287,.node 19 [])]),(53593,.known 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1205 : EmptyState s1205 :=
  verify_sound factor [s1206,s1223,s1227,s1236] (by simp [done1206,done1223,done1227,done1236]) 3 s1205 tr1205 (by decide +kernel)

def s1269 : Node := ⟨2251735481885472867351527424,1990044860382714771186002009,53594,[53593,8191,733,191,73]⟩
def tr1269 : Certificate := .node 18 [(131071,.known 0),(149503,.node 18 [(262111,.node 18 [])]),(262111,.node 18 []),(223087,.node 17 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1269 : EmptyState s1269 :=
  verify_sound factor [s1270] (by simp [done1270]) 3 s1269 tr1269 (by decide +kernel)

def s1266 : Node := ⟨3116145785358095152922492928,2754009985632541683327154871,74168,[74167,8191,733,211,191]⟩
def tr1266 : Certificate := .node 17 [(131071,.node 18 [(262111,.node 18 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1266 : EmptyState s1266 :=
  verify_sound factor [] (by simp) 3 s1266 tr1266 (by decide +kernel)

def s1197 : Node := ⟨42014693471013040029696,37132552019530811322113,8192,[8191,733,211,191,127,73]⟩
def tr1197 : Certificate := .node 17 [(131071,.known 0),(9343,.node 25 []),(16381,.known 1),(18541,.node 18 [(131071,.known 2),(262111,.node 18 [])]),(74167,.known 3),(53593,.known 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1197 : EmptyState s1197 :=
  verify_sound factor [s1198,s1205,s1259,s1266,s1269] (by simp [done1198,done1205,done1259,done1266,done1269]) 3 s1197 tr1197 (by decide +kernel)

def s1280 : Node := ⟨47923009740374248783872,42354954647598140664449,9344,[9343,733,211,191,127]⟩
def tr1280 : Certificate := .node 17 [(131071,.node 17 []),(53593,.node 17 [(131071,.node 17 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1280 : EmptyState s1280 :=
  verify_sound factor [] (by simp) 3 s1280 tr1280 (by decide +kernel)

def s1188 : Node := ⟨57240726799745286144,50658324719687327861,8192,[8191,367,211,191,127,73]⟩
def tr1188 : Certificate := .node 14 [(9343,.known 0),(11743,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1188 : EmptyState s1188 :=
  verify_sound factor [s1189] (by simp [done1189]) 3 s1188 tr1188 (by decide +kernel)

def s1289 : Node := ⟨11794720072994390016,10436205010676596583,1472,[1471,421,191,127,73]⟩
def tr1289 : Certificate := .node 14 [(8191,.node 14 [(9343,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]),(9343,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1289 : EmptyState s1289 :=
  verify_sound factor [] (by simp) 4 s1289 tr1289 (by decide +kernel)

def s1187 : Node := ⟨6987393408172032,6184632489279371,368,[367,211,191,127,73]⟩
def tr1187 : Certificate := .node 13 [(8191,.known 0),(733,.node 16 [(8191,.known 1),(9343,.known 2),(18541,.node 16 []),(53593,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1187 : EmptyState s1187 :=
  verify_sound factor [s1188,s1197,s1280] (by simp [done1188,done1197,done1280]) 3 s1187 tr1187 (by decide +kernel)

def s1186 : Node := ⟨18987482087424,16851859643813,212,[211,191,127,73,23]⟩
def tr1186 : Certificate := .node 12 [(367,.known 0),(1471,.node 12 []),(421,.node 13 [(8191,.node 13 []),(1471,.known 1)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1186 : EmptyState s1186 :=
  verify_sound factor [s1187,s1289] (by simp [done1187,done1289]) 3 s1186 tr1186 (by decide +kernel)

def s1300 : Node := ⟨65918805737472,58775569921193,384,[383,367,127,73,53]⟩
def tr1300 : Certificate := .node 11 [(733,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1300 : EmptyState s1300 :=
  verify_sound factor [] (by simp) 3 s1300 tr1300 (by decide +kernel)

def s1315 : Node := ⟨23589440145988780032,20927049838163018279,1472,[1471,421,383,127,73]⟩
def tr1315 : Certificate := .node 12 [(1531,.node 12 [(3061,.node 13 [(8191,.node 13 []),(6121,.node 13 [(8191,.node 13 [])])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1315 : EmptyState s1315 :=
  verify_sound factor [] (by simp) 5 s1315 tr1315 (by decide +kernel)

def s1311 : Node := ⟨55899147265376256,49707956860244699,1472,[1471,383,211,127,73]⟩
def tr1311 : Certificate := .node 11 [(1531,.node 12 [(3061,.node 12 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1311 : EmptyState s1311 :=
  verify_sound factor [] (by simp) 3 s1311 tr1311 (by decide +kernel)

def s1338 : Node := ⟨28679673452678340014674027836072596506411008,25348214639142223032481553036681274145036463,98048,[98047,53887,16381,9343,733,127]⟩
def tr1338 : Certificate := .node 17 [(131071,.node 17 []),(107773,.node 17 [(131071,.node 17 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1338 : EmptyState s1338 :=
  verify_sound factor [] (by simp) 3 s1338 tr1338 (by decide +kernel)

def s1336 : Node := ⟨292506460638445863400314415756288720896,258531261937052872933200944819130357329,53888,[53887,16381,9343,733,383,127]⟩
def tr1336 : Certificate := .node 17 [(131071,.node 17 []),(98047,.known 0),(107773,.node 17 [(131071,.node 17 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1336 : EmptyState s1336 :=
  verify_sound factor [s1338] (by simp [done1338]) 3 s1336 tr1336 (by decide +kernel)

def s1330 : Node := ⟨331341989649415094055632633856,292879280883872698205953566107,9344,[9343,8191,733,421,383,127]⟩
def tr1330 : Certificate := .node 16 [(53887,.node 16 []),(16381,.node 17 [(131071,.node 17 []),(98047,.node 17 [(131071,.node 17 [])]),(53887,.known 0)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1330 : EmptyState s1330 :=
  verify_sound factor [s1336] (by simp [done1336]) 4 s1330 tr1330 (by decide +kernel)

def s1345 : Node := ⟨580912293925162464770909011968,513502675817052196223025298769,16382,[16381,733,421,383,127,73]⟩
def tr1345 : Certificate := .node 16 [(53887,.node 16 []),(18541,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1345 : EmptyState s1345 :=
  verify_sound factor [] (by simp) 3 s1345 tr1345 (by decide +kernel)

def s1329 : Node := ⟨35460401289535005785063424,31347455943901605288018149,8192,[8191,733,421,383,127,73]⟩
def tr1329 : Certificate := .node 16 [(9343,.known 0),(53887,.node 16 []),(16381,.known 1),(18541,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1329 : EmptyState s1329 :=
  verify_sound factor [s1330,s1345] (by simp [done1330,done1345]) 3 s1329 tr1329 (by decide +kernel)

def s1356 : Node := ⟨691574833982157934731919884288,611730121464132470604795238349,9344,[9343,8191,1531,421,367,127]⟩
def tr1356 : Certificate := .node 14 [(11743,.node 14 [(16381,.node 15 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1356 : EmptyState s1356 :=
  verify_sound factor [] (by simp) 3 s1356 tr1356 (by decide +kernel)

def s1368 : Node := ⟨2117602141653367596149138685689856,1872505901801709492521278224586289,9344,[9343,8191,3061,421,367,127]⟩
def tr1368 : Certificate := .node 15 [(11743,.node 15 [(16381,.node 15 [])]),(16381,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1368 : EmptyState s1368 :=
  verify_sound factor [] (by simp) 3 s1368 tr1368 (by decide +kernel)

def s1372 : Node := ⟨2661506801324609273242239375507456,2353509237381726915410186256161489,11744,[11743,8191,3061,421,127,73]⟩
def tr1372 : Certificate := .node 15 [(16381,.node 15 [(18541,.node 15 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1372 : EmptyState s1372 :=
  verify_sound factor [] (by simp) 3 s1372 tr1372 (by decide +kernel)

def s1391 : Node := ⟨747515023864227251511815884125925760415499333102731264,660710331226700100093244243932772782955821607134710267,24482,[24481,16381,11743,9343,421,127]⟩
def tr1391 : Certificate := .node 17 [(131071,.node 17 []),(53887,.node 17 [(131071,.node 17 []),(107773,.node 17 [(131071,.node 17 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1391 : EmptyState s1391 :=
  verify_sound factor [] (by simp) 4 s1391 tr1391 (by decide +kernel)

def s1387 : Node := ⟨1863829196211594461916558470649760137646964736,1647561115480281579210549195381394055732397047,12242,[12241,11743,9343,8191,421,127]⟩
def tr1387 : Certificate := .node 16 [(53887,.node 16 []),(16381,.node 16 [(53887,.node 16 []),(24481,.known 0)]),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1387 : EmptyState s1387 :=
  verify_sound factor [s1391] (by simp [done1391]) 3 s1387 tr1387 (by decide +kernel)

def s1403 : Node := ⟨2599902068489300108576044011085181418165239808,2298279709842671595763263763053956912795060549,16382,[16381,12241,9343,421,367,127]⟩
def tr1403 : Certificate := .node 16 [(53887,.node 16 []),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1403 : EmptyState s1403 :=
  verify_sound factor [] (by simp) 3 s1403 tr1403 (by decide +kernel)

def s1385 : Node := ⟨152248749894755306479052317484868496785408,134593670082532601847116182941050082160967,11744,[11743,9343,8191,6121,421,127]⟩
def tr1385 : Certificate := .node 16 [(53887,.node 16 []),(12241,.known 0),(16381,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1385 : EmptyState s1385 :=
  verify_sound factor [s1387] (by simp [done1387]) 3 s1385 tr1385 (by decide +kernel)

def s1401 : Node := ⟨158704802129733860858017580947697559404544,140301551177746877221370109459371034295529,12242,[12241,9343,8191,421,367,127]⟩
def tr1401 : Certificate := .node 16 [(53887,.node 16 []),(16381,.known 0),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1401 : EmptyState s1401 :=
  verify_sound factor [s1403] (by simp [done1403]) 3 s1401 tr1401 (by decide +kernel)

def s1416 : Node := ⟨60589417755108894380310417656334610359631831105536,53558542368464743053826296275039028551399376510209,18542,[18541,16381,12241,11743,421]⟩
def tr1416 : Certificate := .node 16 [(53887,.node 16 []),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1416 : EmptyState s1416 :=
  verify_sound factor [] (by simp) 3 s1416 tr1416 (by decide +kernel)

def s1414 : Node := ⟨3267685134025935410436329287905005412556996608,2888654461380979615653216993422093120727003749,16382,[16381,12241,11743,421,127,73]⟩
def tr1414 : Certificate := .node 16 [(53887,.node 16 []),(18541,.known 0),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1414 : EmptyState s1414 :=
  verify_sound factor [s1416] (by simp [done1416]) 3 s1414 tr1414 (by decide +kernel)

def s1422 : Node := ⟨3698536061232382760365670715195617773143195648,3269552674956641417118997391797755237860898389,18542,[18541,12241,11743,8191,421]⟩
def tr1422 : Certificate := .node 16 [(53887,.node 16 []),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1422 : EmptyState s1422 :=
  verify_sound factor [] (by simp) 3 s1422 tr1422 (by decide +kernel)

def s1412 : Node := ⟨199468021854836736078398808930839055826944,176341765544287871048972406655399128302729,12242,[12241,11743,8191,421,127,73]⟩
def tr1412 : Certificate := .node 16 [(53887,.node 16 []),(16381,.known 0),(18541,.known 1),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1412 : EmptyState s1412 :=
  verify_sound factor [s1414,s1422] (by simp [done1414,done1422]) 3 s1412 tr1412 (by decide +kernel)

def s1435 : Node := ⟨5159180667158454902955587334497156876671647744,4560890945113237081991509518439838929694232863,18542,[18541,16381,12241,421,367]⟩
def tr1435 : Certificate := .node 15 [(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1435 : EmptyState s1435 :=
  verify_sound factor [] (by simp) 3 s1435 tr1435 (by decide +kernel)

def s1433 : Node := ⟨278242943973598042441785532008259997663232,245989479807628341620813845986723419971643,16382,[16381,12241,421,367,127,73]⟩
def tr1433 : Certificate := .node 16 [(53887,.node 16 []),(18541,.known 0),(24481,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1433 : EmptyState s1433 :=
  verify_sound factor [s1435] (by simp [done1435]) 3 s1433 tr1433 (by decide +kernel)

def s1411 : Node := ⟨16293744637709257970788989456856645632,14405830042013550449225750073964474169,11744,[11743,8191,6121,421,127,73]⟩
def tr1411 : Certificate := .node 15 [(12241,.known 0),(16381,.node 16 [(53887,.node 16 []),(18541,.node 15 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1411 : EmptyState s1411 :=
  verify_sound factor [s1412] (by simp [done1412]) 3 s1411 tr1411 (by decide +kernel)

def s1432 : Node := ⟨16984674885459531341825511659642290176,15016755986058747428167623831678372503,12242,[12241,8191,421,367,127,73]⟩
def tr1432 : Certificate := .node 15 [(16381,.known 0),(18541,.node 15 [(24481,.node 15 [])]),(24481,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1432 : EmptyState s1432 :=
  verify_sound factor [s1433] (by simp [done1433]) 3 s1432 tr1432 (by decide +kernel)

def s1384 : Node := ⟨12963960311201916423625027033793298432,11461608624928263803722744012692674969,9344,[9343,8191,6121,421,367,127]⟩
def tr1384 : Certificate := .node 15 [(11743,.known 0),(12241,.known 1),(16381,.node 16 [(53887,.node 16 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1384 : EmptyState s1384 :=
  verify_sound factor [s1385,s1401] (by simp [done1385,done1401]) 3 s1384 tr1384 (by decide +kernel)

def s1446 : Node := ⟨1582514686426015188430789432836096,1399292958726439238642747407238759,9344,[9343,6121,421,367,127]⟩
def tr1446 : Certificate := .node 15 [(11743,.node 15 [(12241,.node 15 [(24481,.node 15 [])])]),(12241,.node 15 [(24481,.node 15 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1446 : EmptyState s1446 :=
  verify_sound factor [] (by simp) 4 s1446 tr1446 (by decide +kernel)

def s1452 : Node := ⟨1988982499720368404637327814557696,1758738864853320772704889521909959,11744,[11743,6121,421,127,73]⟩
def tr1452 : Certificate := .node 15 [(12241,.node 15 [(18541,.node 15 [(24481,.node 15 [])]),(24481,.node 15 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1452 : EmptyState s1452 :=
  verify_sound factor [] (by simp) 4 s1452 tr1452 (by decide +kernel)

def s1383 : Node := ⟨1387410136044725644651651009609728,1226758923785536102292919192196583,8192,[8191,6121,421,367,127,73]⟩
def tr1383 : Certificate := .node 15 [(9343,.known 0),(11743,.known 1),(12241,.known 2),(16381,.node 15 [(18541,.node 15 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1383 : EmptyState s1383 :=
  verify_sound factor [s1384,s1411,s1432] (by simp [done1384,done1411,done1432]) 3 s1383 tr1383 (by decide +kernel)

def s1382 : Node := ⟨169361588872647173419390992384,149769127552867305859225881113,6122,[6121,421,367,127,73]⟩
def tr1382 : Certificate := .node 15 [(8191,.known 0),(9343,.known 1),(11743,.known 2),(12241,.node 15 [(18541,.node 15 [(24481,.node 15 [])]),(24481,.node 15 [])]),(18541,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1382 : EmptyState s1382 :=
  verify_sound factor [s1383,s1446,s1452] (by simp [done1383,done1446,done1452]) 4 s1382 tr1382 (by decide +kernel)

def s1367 : Node := ⟨226626941529684032122125287424,200418056491673926203711679823,8192,[8191,3061,421,367,127,73]⟩
def tr1367 : Certificate := .node 15 [(9343,.known 0),(11743,.known 1),(16381,.node 15 [(18541,.node 15 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1367 : EmptyState s1367 :=
  verify_sound factor [s1368,s1372] (by simp [done1368,done1372]) 3 s1367 tr1367 (by decide +kernel)

def s1355 : Node := ⟨74012717677885052946481152,65474699931941824960376243,8192,[8191,1531,421,367,127,73]⟩
def tr1355 : Certificate := .node 14 [(9343,.known 0),(11743,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1355 : EmptyState s1355 :=
  verify_sound factor [s1356] (by simp [done1356]) 3 s1355 tr1355 (by decide +kernel)

def s1366 : Node := ⟨27664421573447757827407872,24468081612950058137432753,3062,[3061,421,367,127,73]⟩
def tr1366 : Certificate := .node 14 [(8191,.known 0),(9343,.node 14 [(11743,.node 15 [])]),(11743,.node 14 []),(6121,.known 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1366 : EmptyState s1366 :=
  verify_sound factor [s1367,s1382] (by simp [done1367,done1382]) 3 s1366 tr1366 (by decide +kernel)

def s1328 : Node := ⟨4328662266788941135872,3827060913673740115739,734,[733,421,383,127,73]⟩
def tr1328 : Certificate := .node 15 [(8191,.known 0),(9343,.node 16 [(53887,.node 16 [])]),(18541,.node 15 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1328 : EmptyState s1328 :=
  verify_sound factor [s1329] (by simp [done1329]) 3 s1328 tr1328 (by decide +kernel)

def s1471 : Node := ⟨22548689261663996812655852708067016704,19955722380219518689141974729937602737,9344,[9343,8191,6121,733,211,127]⟩
def tr1471 : Certificate := .node 14 [(12241,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1471 : EmptyState s1471 :=
  verify_sound factor [] (by simp) 3 s1471 tr1471 (by decide +kernel)

def s1469 : Node := ⟨294576792020196742392969166848,260761925169244026591003731249,6122,[6121,733,211,127,73]⟩
def tr1469 : Certificate := .node 13 [(8191,.node 14 [(9343,.known 0),(12241,.node 14 [(16381,.node 14 [])]),(16381,.node 14 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1469 : EmptyState s1469 :=
  verify_sound factor [s1471] (by simp [done1471]) 4 s1469 tr1469 (by decide +kernel)

def s1326 : Node := ⟨5897360036497195008,5221092651669495383,422,[421,383,367,127,73]⟩
def tr1326 : Certificate := .node 13 [(8191,.node 13 []),(733,.known 0),(1531,.node 14 [(8191,.known 1),(9343,.node 14 [(11743,.node 14 [])]),(11743,.node 14 []),(3061,.known 2)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1326 : EmptyState s1326 :=
  verify_sound factor [s1328,s1355,s1366] (by simp [done1328,done1355,done1366]) 4 s1326 tr1326 (by decide +kernel)

def s1463 : Node := ⟨10257493523196542976,9090405970721472959,734,[733,383,211,127,73]⟩
def tr1463 : Certificate := .node 13 [(8191,.node 13 []),(1531,.node 13 [(8191,.node 13 []),(3061,.node 13 [(8191,.node 13 []),(6121,.known 0)])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1463 : EmptyState s1463 :=
  verify_sound factor [s1469] (by simp [done1469]) 4 s1463 tr1463 (by decide +kernel)

def s1484 : Node := ⟨17179378371318610132992,15218312719386700251359,1524,[1523,733,421,73]⟩
def tr1484 : Certificate := .node 13 [(8191,.node 13 []),(6091,.node 13 [(8191,.node 13 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1484 : EmptyState s1484 :=
  verify_sound factor [] (by simp) 3 s1484 tr1484 (by decide +kernel)

def s1480 : Node := ⟨15357708428378112,13632095696265001,422,[421,367,127,73,3]⟩
def tr1480 : Certificate := .node 12 [(733,.node 12 [(761,.node 13 [(8191,.node 13 [])]),(1523,.known 0)]),(761,.node 12 []),(1523,.node 12 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1480 : EmptyState s1480 :=
  verify_sound factor [s1484] (by simp [done1484]) 4 s1480 tr1480 (by decide +kernel)

def s1490 : Node := ⟨26712222716657664,23734741437915073,734,[733,211,127,73,3]⟩
def tr1490 : Certificate := .node 12 [(761,.node 12 []),(1523,.node 12 []),(2531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1490 : EmptyState s1490 :=
  verify_sound factor [] (by simp) 2 s1490 tr1490 (by decide +kernel)

def s1500 : Node := ⟨61430833713512448,54639816809825113,1472,[1471,421,127,73,3]⟩
def tr1500 : Certificate := .node 11 [(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1500 : EmptyState s1500 :=
  verify_sound factor [] (by simp) 2 s1500 tr1500 (by decide +kernel)

def s1324 : Node := ⟨36392674000896,32380274812981,368,[367,211,127,73,3]⟩
def tr1324 : Certificate := .node 11 [(383,.node 12 [(421,.known 0),(733,.known 1),(1531,.node 12 [(3061,.node 12 [])])]),(421,.known 2),(733,.known 3),(761,.node 11 []),(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1324 : EmptyState s1324 :=
  verify_sound factor [s1326,s1463,s1480,s1490] (by simp [done1326,done1463,done1480,done1490]) 4 s1324 tr1324 (by decide +kernel)

def s1310 : Node := ⟨37974964174848,33791948919269,384,[383,211,127,73,23]⟩
def tr1310 : Certificate := .node 11 [(1471,.known 0),(421,.node 12 [(1471,.known 1),(1531,.node 12 [(3061,.node 12 [])])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1310 : EmptyState s1310 :=
  verify_sound factor [s1311,s1315] (by simp [done1311,done1315]) 4 s1310 tr1310 (by decide +kernel)

def s1499 : Node := ⟨41732903337984,37144674921703,422,[421,127,73,3,23]⟩
def tr1499 : Certificate := .node 11 [(1471,.known 0),(1103,.node 11 []),(761,.node 11 [(1471,.node 11 [])]),(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1499 : EmptyState s1499 :=
  verify_sound factor [s1500] (by simp [done1500]) 3 s1499 tr1499 (by decide +kernel)

def s1496 : Node := ⟨145570696003584,129785788146853,1472,[1471,211,127,73,3]⟩
def tr1496 : Certificate := .node 11 [(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1496 : EmptyState s1496 :=
  verify_sound factor [] (by simp) 2 s1496 tr1496 (by decide +kernel)

def s1514 : Node := ⟨572464508724252606726144,505994311379997495676601,9344,[9343,8191,547,211,127]⟩
def tr1514 : Certificate := .node 16 [(16381,.node 17 [(131071,.node 17 []),(53593,.node 17 [(131071,.node 17 [])])]),(53593,.node 16 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1514 : EmptyState s1514 :=
  verify_sound factor [] (by simp) 4 s1514 tr1514 (by decide +kernel)

def s1513 : Node := ⟨61265465402852376576,54157584435405918407,8192,[8191,547,211,127,73]⟩
def tr1513 : Certificate := .node 16 [(9343,.known 0),(16381,.node 16 [(18541,.node 16 []),(53593,.node 16 [])]),(18541,.node 16 []),(53593,.node 16 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1513 : EmptyState s1513 :=
  verify_sound factor [s1514] (by simp [done1514]) 3 s1513 tr1513 (by decide +kernel)

def s1510 : Node := ⟨13647252750336,12087459535091,212,[211,137,127,73]⟩
def tr1510 : Certificate := .node 13 [(8191,.node 13 []),(547,.node 15 [(8191,.known 0),(9343,.node 15 []),(18541,.node 15 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1510 : EmptyState s1510 :=
  verify_sound factor [s1513] (by simp [done1513]) 3 s1510 tr1510 (by decide +kernel)

def s1299 : Node := ⟨171663556608,153461018071,368,[367,127,73,53,3]⟩
def tr1299 : Certificate := .node 11 [(383,.known 0),(733,.node 11 [(761,.node 11 []),(1523,.node 11 [])]),(761,.node 10 []),(1523,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1299 : EmptyState s1299 :=
  verify_sound factor [s1300] (by simp [done1300]) 3 s1299 tr1299 (by decide +kernel)

def s1181 : Node := ⟨89563594752,79866633383,192,[191,127,73,53,23]⟩
def tr1181 : Certificate := .node 11 [(367,.node 11 [(733,.node 12 [(3391,.node 12 [])])]),(1471,.node 11 []),(211,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1181 : EmptyState s1181 :=
  verify_sound factor [s1186] (by simp [done1186]) 4 s1181 tr1181 (by decide +kernel)

def s1309 : Node := ⟨98893135872,88229631643,212,[211,127,73,3,23]⟩
def tr1309 : Certificate := .node 11 [(383,.known 0),(367,.known 1),(1471,.known 2),(1103,.node 11 []),(421,.known 3),(761,.node 11 [(1471,.node 11 [])]),(1523,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1309 : EmptyState s1309 :=
  verify_sound factor [s1310,s1324,s1496,s1499] (by simp [done1310,done1324,done1496,done1499]) 3 s1309 tr1309 (by decide +kernel)

def s1295 : Node := ⟨179127189504,160151416679,384,[383,127,73,53,23]⟩
def tr1295 : Certificate := .node 11 [(1471,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1295 : EmptyState s1295 :=
  verify_sound factor [] (by simp) 3 s1295 tr1295 (by decide +kernel)

def s1509 : Node := ⟨64373833728,57286538081,138,[137,127,73,53]⟩
def tr1509 : Certificate := .node 11 [(211,.known 0),(547,.node 11 [(1093,.node 12 [(3391,.node 12 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1509 : EmptyState s1509 :=
  verify_sound factor [s1510] (by simp [done1510]) 4 s1509 tr1509 (by decide +kernel)

def s1537 : Node := ⟨148339703808,132691808219,212,[211,191,73,23]⟩
def tr1537 : Certificate := .node 10 [(367,.node 11 [(421,.node 11 [(733,.node 11 [])]),(733,.node 11 [])]),(421,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1537 : EmptyState s1537 :=
  verify_sound factor [] (by simp) 4 s1537 tr1537 (by decide +kernel)

def s1552 : Node := ⟨109178022002688,97650750026549,384,[383,367,211,73]⟩
def tr1552 : Certificate := .node 10 [(421,.node 11 [(733,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1552 : EmptyState s1552 :=
  verify_sound factor [] (by simp) 4 s1552 tr1552 (by decide +kernel)

def s1551 : Node := ⟨284317765632,254962793803,368,[367,211,73,3]⟩
def tr1551 : Certificate := .node 10 [(383,.known 0),(421,.node 10 [(733,.node 10 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1551 : EmptyState s1551 :=
  verify_sound factor [s1552] (by simp [done1552]) 3 s1551 tr1551 (by decide +kernel)

def s1563 : Node := ⟨106619162112,95176846733,212,[211,137,73]⟩
def tr1563 : Certificate := .node 10 [(547,.node 10 []),(421,.node 11 [(547,.node 11 [(1093,.node 11 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1563 : EmptyState s1563 :=
  verify_sound factor [] (by simp) 4 s1563 tr1563 (by decide +kernel)

def s1180 : Node := ⟨466477056,418149913,128,[127,73,53,3,23]⟩
def tr1180 : Certificate := .node 10 [(191,.known 0),(383,.known 1),(367,.known 2),(211,.known 3),(137,.known 4),(317,.node 10 [(367,.node 11 [(733,.node 11 [])])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1180 : EmptyState s1180 :=
  verify_sound factor [s1181,s1295,s1299,s1309,s1509] (by simp [done1181,done1295,done1299,done1309,done1509]) 4 s1180 tr1180 (by decide +kernel)

def s1544 : Node := ⟨1341121536,1208354473,368,[367,73,53,3]⟩
def tr1544 : Certificate := .node 10 [(383,.node 10 [(733,.node 10 [])]),(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1544 : EmptyState s1544 :=
  verify_sound factor [] (by simp) 3 s1544 tr1544 (by decide +kernel)

def s1548 : Node := ⟨772602624,694721509,212,[211,73,3,23]⟩
def tr1548 : Certificate := .node 10 [(383,.node 10 [(421,.node 10 [])]),(367,.known 0),(421,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1548 : EmptyState s1548 :=
  verify_sound factor [s1551] (by simp [done1551]) 3 s1548 tr1548 (by decide +kernel)

def s1534 : Node := ⟨699715584,628871129,192,[191,73,53,23]⟩
def tr1534 : Certificate := .node 10 [(367,.node 10 [(733,.node 10 [])]),(211,.known 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1534 : EmptyState s1534 :=
  verify_sound factor [s1537] (by simp [done1537]) 3 s1534 tr1534 (by decide +kernel)

def s1574 : Node := ⟨3842131968,3492641011,368,[367,211,3,37]⟩
def tr1574 : Certificate := .node 9 [(383,.node 9 [(421,.node 9 [])]),(443,.node 9 []),(421,.node 9 [(443,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1574 : EmptyState s1574 :=
  verify_sound factor [] (by simp) 3 s1574 tr1574 (by decide +kernel)

def s1169 : Node := ⟨9455616,8614673,192,[191,53,23,37]⟩
def tr1169 : Certificate := .node 9 [(367,.node 9 []),(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1169 : EmptyState s1169 :=
  verify_sound factor [] (by simp) 4 s1169 tr1169 (by decide +kernel)

def s1179 : Node := ⟨3644352,3292519,74,[73,53,3,23]⟩
def tr1179 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.node 10 []),(367,.known 2),(211,.known 3),(137,.node 10 [(211,.known 4),(547,.node 10 [])]),(317,.node 9 [(367,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1179 : EmptyState s1179 :=
  verify_sound factor [s1180,s1534,s1544,s1548,s1563] (by simp [done1180,done1534,done1544,done1548,done1563]) 3 s1179 tr1179 (by decide +kernel)

def s1571 : Node := ⟨10440576,9516733,212,[211,3,23,37]⟩
def tr1571 : Certificate := .node 9 [(383,.node 9 [(421,.node 9 [])]),(367,.known 0),(443,.node 9 []),(421,.node 9 [(443,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1571 : EmptyState s1571 :=
  verify_sound factor [s1574] (by simp [done1574]) 3 s1571 tr1571 (by decide +kernel)

def s1116 : Node := ⟨6303744,5728081,128,[127,53,3,23,37]⟩
def tr1116 : Certificate := .node 9 [(191,.known 0),(383,.node 9 []),(367,.known 1),(211,.known 2),(137,.known 3),(443,.node 9 []),(317,.node 9 [(367,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1116 : EmptyState s1116 :=
  verify_sound factor [s1117,s1127,s1131,s1161] (by simp [done1117,done1127,done1131,done1161]) 3 s1116 tr1116 (by decide +kernel)

def s1176 : Node := ⟨18123264,16552801,368,[367,53,3,37]⟩
def tr1176 : Certificate := .node 9 [(383,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1176 : EmptyState s1176 :=
  verify_sound factor [] (by simp) 2 s1176 tr1176 (by decide +kernel)

def s1583 : Node := ⟨6796224,6179111,138,[137,53,37]⟩
def tr1583 : Certificate := .node 9 [(211,.node 9 [(421,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1583 : EmptyState s1583 :=
  verify_sound factor [] (by simp) 3 s1583 tr1583 (by decide +kernel)

def s1593 : Node := ⟨4639555584,4244075713,368,[367,127,107,3,37]⟩
def tr1593 : Certificate := .node 9 [(383,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1593 : EmptyState s1593 :=
  verify_sound factor [] (by simp) 2 s1593 tr1593 (by decide +kernel)

def s1589 : Node := ⟨12607488,11564239,128,[127,107,3,23,37]⟩
def tr1589 : Certificate := .node 9 [(191,.node 9 [(367,.node 9 [])]),(383,.node 9 []),(367,.known 0),(137,.node 9 []),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1589 : EmptyState s1589 :=
  verify_sound factor [s1593] (by simp [done1593]) 3 s1589 tr1589 (by decide +kernel)

def s1608 : Node := ⟨234377975955456,211813846319771,384,[383,367,191,127,73,3,3]⟩
def tr1608 : Certificate := .node 10 [(733,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1608 : EmptyState s1608 :=
  verify_sound factor [] (by simp) 3 s1608 tr1608 (by decide +kernel)

def s1615 : Node := ⟨448003735289856,405377413452721,734,[733,191,127,73,3,3,3]⟩
def tr1615 : Certificate := .node 10 [(863,.node 10 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1615 : EmptyState s1615 :=
  verify_sound factor [] (by simp) 2 s1615 tr1615 (by decide +kernel)

def s1607 : Node := ⟨610359312384,553038763237,368,[367,191,127,73,3,3,3]⟩
def tr1607 : Certificate := .node 10 [(383,.known 0),(431,.node 10 [(733,.node 10 [])]),(863,.node 9 []),(733,.known 1),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1607 : EmptyState s1607 :=
  verify_sound factor [s1608,s1615] (by simp [done1608,done1615]) 3 s1607 tr1607 (by decide +kernel)

def s1604 : Node := ⟨636896673792,577149445013,384,[383,191,127,73,3,3,23]⟩
def tr1604 : Certificate := .node 10 [(827,.node 9 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1604 : EmptyState s1604 :=
  verify_sound factor [] (by simp) 2 s1604 tr1604 (by decide +kernel)

def s1633 : Node := ⟨896007470579712,812877221740273,734,[733,383,127,73,3,3,3]⟩
def tr1633 : Certificate := .node 10 [(863,.node 9 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1633 : EmptyState s1633 :=
  verify_sound factor [] (by simp) 2 s1633 tr1633 (by decide +kernel)

def s1630 : Node := ⟨1220718624768,1108973017381,384,[383,367,127,73,3,3,3]⟩
def tr1630 : Certificate := .node 10 [(431,.node 9 []),(863,.node 9 []),(733,.known 0),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1630 : EmptyState s1630 :=
  verify_sound factor [s1633] (by simp [done1633]) 2 s1630 tr1630 (by decide +kernel)

def s1640 : Node := ⟨2333352787968,2122394834831,734,[733,127,73,3,3,3,3]⟩
def tr1640 : Certificate := .node 10 [(863,.node 9 []),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1640 : EmptyState s1640 :=
  verify_sound factor [] (by simp) 2 s1640 tr1640 (by decide +kernel)

def s1647 : Node := ⟨87891740983296,79069473966781,384,[383,191,137,127,73,3]⟩
def tr1647 : Certificate := .node 10 [(547,.node 10 [(761,.node 10 [])]),(761,.node 10 []),(821,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1647 : EmptyState s1647 :=
  verify_sound factor [] (by simp) 3 s1647 tr1647 (by decide +kernel)

def s1646 : Node := ⟨228884742144,206447712707,192,[191,137,127,73,3,3]⟩
def tr1646 : Certificate := .node 10 [(383,.known 0),(547,.node 10 [(761,.node 10 [])]),(761,.node 10 [(821,.node 10 [])]),(821,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1646 : EmptyState s1646 :=
  verify_sound factor [s1647] (by simp [done1647]) 3 s1646 tr1646 (by decide +kernel)

def s1657 : Node := ⟨457769484288,413976303491,384,[383,137,127,73,3,3]⟩
def tr1657 : Certificate := .node 10 [(547,.node 10 [(761,.node 10 [])]),(761,.node 10 [(821,.node 9 [])]),(821,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1657 : EmptyState s1657 :=
  verify_sound factor [] (by simp) 3 s1657 tr1657 (by decide +kernel)

def s1665 : Node := ⟨653275201536,591240308119,548,[547,127,73,3,3,3]⟩
def tr1665 : Certificate := .node 10 [(863,.node 9 []),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1665 : EmptyState s1665 :=
  verify_sound factor [] (by simp) 2 s1665 tr1665 (by decide +kernel)

def s1603 : Node := ⟨1658585088,1506917611,192,[191,127,73,3,3,3,23]⟩
def tr1603 : Certificate := .node 10 [(383,.known 0),(367,.known 1),(431,.node 9 []),(863,.node 9 []),(827,.node 9 []),(761,.node 10 [(827,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1603 : EmptyState s1603 :=
  verify_sound factor [s1604,s1607] (by simp [done1604,done1607]) 3 s1603 tr1603 (by decide +kernel)

def s1624 : Node := ⟨3317170176,3021724843,384,[383,127,73,3,3,3,23]⟩
def tr1624 : Certificate := .node 10 [(431,.node 9 []),(863,.node 9 []),(827,.node 9 []),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1624 : EmptyState s1624 :=
  verify_sound factor [] (by simp) 2 s1624 tr1624 (by decide +kernel)

def s1629 : Node := ⟨3178954752,2895490907,368,[367,127,73,3,3,3,3]⟩
def tr1629 : Certificate := .node 10 [(383,.known 0),(431,.node 9 []),(863,.node 9 []),(647,.node 9 []),(733,.known 1),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1629 : EmptyState s1629 :=
  verify_sound factor [s1630,s1640] (by simp [done1630,done1640]) 2 s1629 tr1629 (by decide +kernel)

def s1645 : Node := ⟨1192108032,1080878077,138,[137,127,73,3,3,3]⟩
def tr1645 : Certificate := .node 10 [(191,.known 0),(383,.known 1),(431,.node 9 []),(863,.node 9 []),(547,.known 2),(761,.node 9 []),(821,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1645 : EmptyState s1645 :=
  verify_sound factor [s1646,s1657,s1665] (by simp [done1646,done1657,done1665]) 2 s1645 tr1645 (by decide +kernel)

def s1689 : Node := ⟨131837611474944,118660112859767,384,[383,367,127,107,73]⟩
def tr1689 : Certificate := .node 10 [(733,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1689 : EmptyState s1689 :=
  verify_sound factor [] (by simp) 2 s1689 tr1689 (by decide +kernel)

def s1688 : Node := ⟨343327113216,309817527049,368,[367,127,107,73,3]⟩
def tr1688 : Certificate := .node 10 [(383,.known 0),(641,.node 10 [(733,.node 10 [])]),(733,.node 10 [(761,.node 10 [])]),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1688 : EmptyState s1688 :=
  verify_sound factor [s1689] (by simp [done1689]) 3 s1688 tr1688 (by decide +kernel)

def s1684 : Node := ⟨179127189504,161240184377,192,[191,127,107,73,23]⟩
def tr1684 : Certificate := .node 10 [(367,.node 10 [(733,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1684 : EmptyState s1684 :=
  verify_sound factor [] (by simp) 3 s1684 tr1684 (by decide +kernel)

def s1683 : Node := ⟨932954112,844189447,128,[127,107,73,3,23]⟩
def tr1683 : Certificate := .node 9 [(191,.known 0),(383,.node 10 []),(367,.known 1),(137,.node 10 [(547,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1683 : EmptyState s1683 :=
  verify_sound factor [s1684,s1688] (by simp [done1684,done1688]) 3 s1683 tr1683 (by decide +kernel)

def s1698 : Node := ⟨1399431168,1269607751,192,[191,107,73,23]⟩
def tr1698 : Certificate := .node 9 [(367,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1698 : EmptyState s1698 :=
  verify_sound factor [] (by simp) 2 s1698 tr1698 (by decide +kernel)

def s1670 : Node := ⟨12957696,11865493,192,[191,73,3,3,3,23]⟩
def tr1670 : Certificate := .node 9 [(383,.node 9 []),(367,.node 9 [(383,.node 9 []),(431,.node 9 [])]),(431,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1670 : EmptyState s1670 :=
  verify_sound factor [] (by simp) 3 s1670 tr1670 (by decide +kernel)

def s1682 : Node := ⟨7288704,6647161,108,[107,73,3,23]⟩
def tr1682 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.node 9 []),(367,.node 9 [(383,.node 9 [])]),(137,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1682 : EmptyState s1682 :=
  verify_sound factor [s1683,s1698] (by simp [done1683,done1698]) 3 s1682 tr1682 (by decide +kernel)

def s1705 : Node := ⟨9313344,8510851,138,[137,73,3,3,3]⟩
def tr1705 : Certificate := .node 9 [(191,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(431,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1705 : EmptyState s1705 :=
  verify_sound factor [] (by simp) 3 s1705 tr1705 (by decide +kernel)

def s1678 : Node := ⟨24835584,22799141,368,[367,73,3,3,3,3]⟩
def tr1678 : Certificate := .node 9 [(383,.node 9 [(431,.node 9 [])]),(431,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1678 : EmptyState s1678 :=
  verify_sound factor [] (by simp) 3 s1678 tr1678 (by decide +kernel)

def s1109 : Node := ⟨335616,312317,368,[367,3,3,3,3,37]⟩
def tr1109 : Certificate := .node 9 [(383,.node 9 [(431,.node 8 []),(443,.node 8 [])]),(431,.node 8 []),(443,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1109 : EmptyState s1109 :=
  verify_sound factor [] (by simp) 3 s1109 tr1109 (by decide +kernel)

def s1601 : Node := ⟨67488,62123,74,[73,3,3,3,3,23]⟩
def tr1601 : Certificate := .node 9 [(127,.node 9 [(191,.known 0),(383,.known 1),(367,.known 2),(431,.node 9 []),(137,.known 3)]),(191,.known 4),(383,.node 9 [(431,.node 9 [])]),(367,.known 5),(107,.known 6),(431,.node 9 []),(137,.known 7)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1601 : EmptyState s1601 :=
  verify_sound factor [s1603,s1624,s1629,s1645,s1670,s1678,s1682,s1705] (by simp [done1603,done1624,done1629,done1645,done1670,done1678,done1682,done1705]) 3 s1601 tr1601 (by decide +kernel)

def s34 : Node := ⟨175104,162541,192,[191,3,3,3,23,37]⟩
def tr34 : Certificate := .node 9 [(383,.node 9 [(443,.node 9 [])]),(367,.known 0),(431,.node 8 []),(443,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done34 : EmptyState s34 :=
  verify_sound factor [s37] (by simp [done37]) 3 s34 tr34 (by decide +kernel)

def s1710 : Node := ⟨125856,116587,138,[137,3,3,3,37]⟩
def tr1710 : Certificate := .node 8 [(191,.node 9 [(383,.node 9 [(443,.node 9 [])]),(443,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1710 : EmptyState s1710 :=
  verify_sound factor [] (by simp) 4 s1710 tr1710 (by decide +kernel)

def s1 : Node := ⟨116736,108077,128,[127,3,3,3,3,23,37]⟩
def tr1 : Certificate := .node 9 [(191,.known 0),(383,.known 1),(367,.known 2),(431,.node 9 [(443,.node 8 [])]),(137,.known 3),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1 : EmptyState s1 :=
  verify_sound factor [s2,s12,s15,s24] (by simp [done2,done12,done15,done24]) 3 s1 tr1 (by decide +kernel)

def s47 : Node := ⟨65664,60421,72,[71,3,3,23,37]⟩
def tr47 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.node 9 [(443,.node 9 [])]),(367,.known 2),(73,.known 3),(137,.known 4),(283,.known 5),(443,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done47 : EmptyState s47 :=
  verify_sound factor [s48,s128,s142,s146,s1092,s1100] (by simp [done48,done128,done142,done146,done1092,done1100]) 3 s47 tr47 (by decide +kernel)

def s1115 : Node := ⟨49248,45103,54,[53,3,23,37]⟩
def tr1115 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.node 9 []),(367,.known 2),(73,.known 3),(211,.known 4),(137,.known 5),(443,.node 8 []),(317,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done1115 : EmptyState s1115 :=
  verify_sound factor [s1116,s1169,s1176,s1179,s1571,s1583] (by simp [done1116,done1169,done1176,done1179,done1571,done1583]) 2 s1115 tr1115 (by decide +kernel)

def s44 : Node := ⟨350208,325933,384,[383,3,3,3,23,37]⟩
def tr44 : Certificate := .node 9 [(431,.node 8 []),(443,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done44 : EmptyState s44 :=
  verify_sound factor [] (by simp) 2 s44 tr44 (by decide +kernel)

def s0 : Node := ⟨912,851,3,[3,3,3,3,23,37]⟩
def tr0 : Certificate := .node 9 [(127,.known 0),(191,.known 1),(383,.known 2),(71,.known 3),(367,.known 4),(53,.known 5),(107,.node 8 [(127,.known 6),(191,.node 8 []),(137,.node 8 [])]),(431,.node 8 []),(73,.known 7),(137,.known 8),(443,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem done0 : EmptyState s0 :=
  verify_sound factor [s1,s34,s44,s47,s1109,s1115,s1589,s1601,s1710] (by simp [done1,done34,done44,done47,done1109,done1115,done1589,done1601,done1710]) 3 s0 tr0 (by decide +kernel)

end SupplierSearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H3 := by
  intro m Q hm hm8 hQ eq y23 y37 n31 n47
  exact SupplierSearch.done0 _ (SupplierSearch.start hm hm8 hQ eq y23 y37 n31 n47)
