import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2
import Mathlib

/-! Reciprocal mass outside the fixed prime support and the binary component. -/

namespace Least23OrderCover

private theorem dvd_seed_iff {r v : ℕ} (hv : Odd v) :
    r ∣ 1 + 4 ^ v ↔ (-4 : ZMod r) ^ v = 1 := by
  rw [hv.neg_pow (4 : ZMod r)]
  constructor
  · intro h
    have h₀ := (ZMod.natCast_eq_zero_iff (1 + 4 ^ v) r).mpr h
    push_cast at h₀
    linear_combination -h₀
  · intro h
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    linear_combination -h

/-- Every non-five prime of an odd binary seed occurs at a nontrivial divisor
of the index and is one modulo four times that divisor. The order calculation
extends the prime-index argument in Erdos1052.erdos_1052.R2.H2.R5. -/
theorem order_cover {u r : ℕ} (hu : Odd u) (hr : r.Prime) (hr5 : r ≠ 5)
    (hru : r ∣ 1 + 4 ^ u) :
    ∃ d : ℕ, d ∣ u ∧ d ≠ 1 ∧ r ∣ 1 + 4 ^ d ∧ 4 * d ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hu
    rw [pow_succ] at hru
    omega
  let d := orderOf (-4 : ZMod r)
  have hdu : d ∣ u := orderOf_dvd_of_pow_eq_one ((dvd_seed_iff hu).mp hru)
  have hdo : Odd d := hu.of_dvd_nat hdu
  have hd1 : d ≠ 1 := by
    intro h
    have hneg := orderOf_eq_one_iff.mp h
    have hz : ((5 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -hneg
    exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 5 r).mp hz))
  refine ⟨d, hdu, hd1, (dvd_seed_iff hdo).mpr (pow_orderOf_eq_one _), ?_⟩
  have hminus : orderOf (-1 : ZMod r) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod r) r, if_neg hr2]
  have hcop : (orderOf (-1 : ZMod r)).Coprime (orderOf (-4 : ZMod r)) := by
    rw [hminus]
    exact hdo.coprime_two_left
  have hfour : orderOf (4 : ZMod r) = 2 * d := by
    have hm := (Commute.all (-1 : ZMod r) (-4 : ZMod r)).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    simpa only [neg_mul_neg, one_mul, hminus] using hm
  have hsq : (2 : ZMod r) ^ 2 = 4 := by ring
  have hdv : 2 * d ∣ orderOf (2 : ZMod r) := by
    simpa only [hsq, hfour] using (orderOf_pow_dvd (x := (2 : ZMod r)) 2)
  have heven : 2 ∣ orderOf (2 : ZMod r) := (dvd_mul_right 2 d).trans hdv
  have heq := orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) heven
  rw [hsq, hfour] at heq
  have horder : orderOf (2 : ZMod r) = 4 * d := by omega
  have hne : (2 : ZMod r) ≠ 0 := by
    intro hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hne

theorem prime_power_cover {p h r : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hr : r.Prime) (hr5 : r ≠ 5) (hru : r ∣ 1 + 4 ^ (p ^ h)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ r ∣ 1 + 4 ^ (p ^ j) ∧ 4 * p ^ j ∣ r - 1 := by
  obtain ⟨d, hd, hd1, hr', hdiv⟩ := order_cover hpo.pow hr hr5 hru
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hd1 (pow_zero _)
  exact ⟨j, by omega, hj, hr', hdiv⟩

end Least23OrderCover

/- Reciprocal sums of prime divisors in a binary-plus order class.
We apply the multiplicative-order grouping used for Mersenne divisors by
Erdős, Kiss and Pomerance to the plus sign and prime-power indices. -/

namespace Least23Mass
open Finset

def packet (d : ℕ) := (1+4^d).primeFactors.filter (fun r => 4*d ∣ r-1)

private theorem reciprocal_le_harmonic (K : Finset ℕ) (pos : ∀ k ∈ K, 0<k) :
    ∑ k ∈ K, (1:ℝ)/k ≤ (harmonic K.card : ℝ) := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert a K hmax ih =>
    have ha : 0<a := pos a (mem_insert_self _ _)
    have hpos : ∀ k ∈ K, 0<k := fun k hk => pos k (mem_insert_of_mem hk)
    have na : a ∉ K := fun h => lt_irrefl a (hmax a h)
    have sub : K ⊆ Ico 1 a := fun k hk => mem_Ico.mpr ⟨hpos k hk,hmax k hk⟩
    have bound := card_le_card sub
    rw [Nat.card_Ico] at bound
    have lo : (K.card+1 : ℕ) ≤ a := by omega
    have hg := one_div_le_one_div_of_le (by positivity : (0:ℝ)<(K.card+1 : ℕ)) (show ((K.card+1 : ℕ):ℝ) ≤ a by exact_mod_cast lo)
    rw [sum_insert na,card_insert_of_notMem na,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    simpa only [one_div,add_comm] using add_le_add hg (ih hpos)

private theorem packet_card {d : ℕ} (hd : 0<d) : (packet d).card ≤ 2*d := by
  let s := (1+4^d).primeFactors
  have powcard : 2^s.card ≤ ∏ r ∈ s, r := calc
    2^s.card = ∏ _r ∈ s, 2 := by simp
    _ ≤ _ := prod_le_prod' (fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le)
  have prodle : (∏ r ∈ s,r) ≤ 1+4^d := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have sub : (packet d).card ≤ s.card := card_le_card (filter_subset _ _)
  by_contra! big
  have power := Nat.pow_le_pow_right (by decide : 0<2) (show 2*d+1 ≤ s.card by omega)
  rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide] at power
  have two := Nat.one_lt_pow (by omega : d ≠ 0) (by decide : 1<4)
  omega

/-- A single order class has reciprocal mass at most (1+log(2d))/(4d). -/
theorem packet_bound {d : ℕ} (hd : 0<d) :
    ∑ r ∈ packet d, (1:ℝ)/r ≤ (1+Real.log (2*(d:ℝ)))/(4*d) := by
  classical
  let idx (r : ℕ) := (r-1)/(4*d)
  have equation {r : ℕ} (hr : r ∈ packet d) : r=4*d*idx r+1 := by
    obtain ⟨mem,dvd⟩ := mem_filter.mp hr
    have one := (Nat.prime_of_mem_primeFactors mem).two_le
    have := Nat.mul_div_cancel' dvd
    dsimp [idx]
    omega
  have ipos {r : ℕ} (hr : r ∈ packet d) : 0 < idx r := by
    have rk := equation hr
    have low := (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).two_le
    by_contra! h
    have hz : idx r=0 := by omega
    rw [hz, Nat.mul_zero, Nat.zero_add] at rk
    omega
  have inj : Set.InjOn idx (packet d) := by
    intro r hr q hq eq
    rw [equation hr,equation hq,eq]
  let K := (packet d).image idx
  have massK := reciprocal_le_harmonic K (fun k h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact ipos hr)
  have kc : K.card = (packet d).card := card_image_of_injOn inj
  rw [kc] at massK
  have denom : (0:ℝ)<4*d := by positivity
  have mass : ∑ r ∈ packet d,(1:ℝ)/r ≤ (1/(4*(d:ℝ)))*∑ k ∈ K,(1:ℝ)/k := by
    simp only [K,sum_image inj,mul_sum]
    apply sum_le_sum
    intro r hr
    have realEq := congrArg (fun x : ℕ => (x:ℝ)) (equation hr)
    push_cast at realEq
    have kp : (0:ℝ) < idx r := by exact_mod_cast ipos hr
    calc 1/(r:ℝ) ≤ 1/((4*d : ℝ)*idx r) :=
           one_div_le_one_div_of_le (mul_pos denom kp) (by linarith)
         _ = 1/(4*d : ℝ)*(1/(idx r:ℝ)) := by ring
  rcases (packet d).eq_empty_or_nonempty with he | hn
  · rw [he,sum_empty]
    exact div_nonneg (by linarith [Real.log_nonneg (show (1:ℝ)≤2*d by exact_mod_cast (show 1≤2*d by omega))]) denom.le
  have pp : (0:ℝ)<(packet d).card := by exact_mod_cast card_pos.mpr hn
  have ll : ((packet d).card:ℝ) ≤ 2*d := by exact_mod_cast packet_card hd
  have logbound := (harmonic_le_one_add_log (packet d).card).trans (add_le_add (le_refl (1:ℝ)) (Real.log_le_log pp ll))
  calc _ ≤ (1/(4*(d:ℝ)))*(harmonic (packet d).card : ℝ) := mass.trans (mul_le_mul_of_nonneg_left massK (by positivity))
       _ ≤ (1/(4*(d:ℝ)))*(1+Real.log (2*(d:ℝ))) := mul_le_mul_of_nonneg_left logbound (by positivity)
       _ = _ := by ring

end Least23Mass

/- Total binary-seed mass, uniformly over the exponent of a prime-power index. -/
namespace Least23Mass
open Finset

def extraRoots (u : ℕ) := (1 + 4^u).primeFactors.erase 5

private theorem sum_packets {ι : Type*} [DecidableEq ι] {S : Finset ℕ} {I : Finset ι}
    (d : ι → ℕ) (cover : ∀ r ∈ S, ∃ i ∈ I, r ∈ packet (d i)) :
    ∑ r ∈ S, (1:ℝ)/r ≤ ∑ i ∈ I, ∑ r ∈ packet (d i), (1:ℝ)/r := by
  classical
  let f : ℕ → ι → ℝ := fun r i => if r ∈ packet (d i) then 1/(r:ℝ) else 0
  calc _ ≤ ∑ r ∈ S, ∑ i ∈ I, f r i := by
         apply sum_le_sum
         intro r hr
         obtain ⟨i,hi,hri⟩ := cover r hr
         have nonneg (j : ι) (_ : j ∈ I) : 0 ≤ f r j := by dsimp [f]; split_ifs <;> positivity
         simpa only [f,if_pos hri] using (single_le_sum nonneg hi)
       _ = ∑ i ∈ I, ∑ r ∈ S, f r i := sum_comm
       _ ≤ _ := by
         apply sum_le_sum
         intro i _
         change (∑ r ∈ S, if r ∈ packet (d i) then 1/(r:ℝ) else 0) ≤ _
         rw [← sum_filter]
         apply sum_le_sum_of_subset_of_nonneg (fun r hr => (mem_filter.mp hr).2)
         intro r _ _; positivity

/-- All seed primes other than five are covered by the odd-order divisors of u. -/
theorem divisor_bound {u : ℕ} (hu : Odd u) :
    ∑ r ∈ extraRoots u, (1:ℝ)/r ≤
      ∑ d ∈ u.divisors.erase 1, (1+Real.log (2*(d:ℝ)))/(4*d) := by
  have partialBound := sum_packets (S:=extraRoots u) (I:=u.divisors.erase 1) id (by
    intro r hr
    obtain ⟨r5,rm⟩ := mem_erase.mp hr
    have pr := Nat.prime_of_mem_primeFactors rm
    obtain ⟨d,dvd,ne,rd,lattice⟩ := Least23OrderCover.order_cover hu pr r5 (Nat.dvd_of_mem_primeFactors rm)
    exact ⟨d,mem_erase.mpr ⟨ne,Nat.mem_divisors.mpr ⟨dvd,hu.pos.ne'⟩⟩,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rd,by positivity⟩,lattice⟩⟩)
  exact partialBound.trans (sum_le_sum fun d hd => packet_bound (Nat.pos_of_mem_divisors (mem_of_mem_erase hd)))

/-- This estimate is independent of h, including when h is arbitrarily large. -/
theorem prime_power_bound {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : ℕ) :
    ∑ r ∈ extraRoots (p^h), (1:ℝ)/r ≤
      (1+Real.log (2*(p:ℝ)))*(p:ℝ)/(4*((p:ℝ)-1)^2) := by
  let I := Icc 1 h
  have part := sum_packets (S:=extraRoots (p^h)) (I:=I) (fun j => p^j) (by
    intro r hr
    obtain ⟨r5,rm⟩ := mem_erase.mp hr
    have pr := Nat.prime_of_mem_primeFactors rm
    obtain ⟨j,j1,jh,rd,lattice⟩ := Least23OrderCover.prime_power_cover hp ho pr r5 (Nat.dvd_of_mem_primeFactors rm)
    exact ⟨j,mem_Icc.mpr ⟨j1,jh⟩,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rd,by positivity⟩,lattice⟩⟩)
  have p1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have pp : (0:ℝ)<p := by linarith
  have cr : 0 ≤ 1+Real.log (2*(p:ℝ)) := by linarith [Real.log_nonneg (show 1 ≤ 2*(p:ℝ) by linarith)]
  have rn : ‖(p:ℝ)⁻¹‖<1 := by rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ p1
  have geom := hasSum_coe_mul_geometric_of_norm_lt_one rn
  have major (j : ℕ) (hj : j ∈ I) :
      ∑ r ∈ packet (p^j),(1:ℝ)/r ≤ (1+Real.log (2*(p:ℝ)))/4*((j:ℝ)*(p:ℝ)⁻¹^j) := by
    have x := packet_bound (show 0 < p^j from pow_pos hp.pos j)
    push_cast at x
    have jj : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have lc : 0 ≤ 1+Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    have logs : 1+Real.log (2*(p:ℝ)^j) ≤ (j:ℝ)*(1+Real.log (2*p)) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ pp.ne'), Real.log_pow, Real.log_mul (by norm_num) pp.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr jj) lc]
    refine x.trans ?_
    calc _ ≤ (j:ℝ)*(1+Real.log (2*p))/(4*(p:ℝ)^j) := div_le_div_of_nonneg_right logs (by positivity)
         _ = _ := by rw [inv_pow]; ring
  have gsum : ∑ j ∈ I, (j:ℝ)*(p:ℝ)⁻¹^j ≤ (p:ℝ)⁻¹/(1-(p:ℝ)⁻¹)^2 := by
    rw [← geom.tsum_eq]
    exact geom.summable.sum_le_tsum I (fun _ _ => by positivity)
  calc _ ≤ _ := part.trans (sum_le_sum major)
       _ = (1+Real.log (2*(p:ℝ)))/4 * ∑ j ∈ I, (j:ℝ)*(p:ℝ)⁻¹^j := by rw [mul_sum]
       _ ≤ (1+Real.log (2*(p:ℝ)))/4 * ((p:ℝ)⁻¹/(1-(p:ℝ)⁻¹)^2) := mul_le_mul_of_nonneg_left gsum (by positivity)
       _ = _ := by field_simp

/-- A numerical mass bound for all exponents h once the base prime exceeds two million. -/
theorem million_bound {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : ℕ) (large : 2^21 ≤ p) :
    ∑ r ∈ extraRoots (p^h), (1:ℝ)/r ≤ 1/65536 := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ)<p := by linarith
  have big : (2:ℝ)^21 ≤ p := by exact_mod_cast large
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have sp : Real.log (2*(p:ℝ)) = Real.log ((2:ℝ)^22) + Real.log ((p:ℝ)/2^21) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have lh := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)/2^21 by positivity)
  rw [Real.log_pow] at sp
  have upper : 1+Real.log (2*(p:ℝ)) ≤ (p:ℝ)/65536 := by
    have br : (2097152:ℝ) ≤ (p:ℝ) := by exact_mod_cast large
    norm_num at sp lh
    linarith only [sp, lh, l2, br]
  calc _ ≤ _ := prime_power_bound hp ho h
       _ ≤ ((p:ℝ)/65536)*(p:ℝ)/(4*((p:ℝ)-1)^2) := by gcongr
       _ ≤ _ := by
         apply (div_le_iff₀ (show (0:ℝ) < 4*((p:ℝ)-1)^2 from mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))).mpr
         nlinarith [mul_nonneg (sub_nonneg.mpr p2) (show 0 ≤ 3*(p:ℝ)-2 by linarith)]

end Least23Mass

/- A lower bound for the reciprocal mass outside the fixed core and the binary seed. -/

namespace Least23Outside

open Finset OMA.R_Erdos1052_erdos_1052_R1

/-- The binary and repeated prime, together with the eleven mandatory simple primes. -/
def core : Finset ℕ := {2, 3, 5, 7, 13, 23, 103, 367, 733, 823, 4231, 8191, 8461}

private noncomputable def cap (p : ℕ) : ℝ :=
  if p = 2 ∨ p = 23 then 1 + 1 / 2 ^ 24 else 1 + 1 / (p : ℝ)

private theorem cap_one (p : ℕ) : 1 ≤ cap p := by
  unfold cap
  split <;> exact le_add_of_nonneg_right (by positivity)

private theorem core_bound :
    (∏ p ∈ core, cap p) < 2 * (1 - (1 / 65536 + 1 / 20000)) := by
  norm_num [core, cap, prod_insert]

-- The product estimate is the real version of NoFive.prod_bound_by_sum from
-- the proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H1.
private theorem small_product (T : Finset ℕ) {c : ℝ}
    (small : ∑ p ∈ T, (1 : ℝ) / p ≤ c) (hc : c < 1) :
    ∏ p ∈ T, (1 + (1 : ℝ) / p) ≤ 1 / (1 - c) := by
  have main (F : Finset ℕ) :
      (1 - ∑ p ∈ F, (1 : ℝ) / p) * (∏ p ∈ F, (1 + (1 : ℝ) / p)) ≤ 1 := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert p F h ih =>
      have s : 0 ≤ ∑ t ∈ F, (1 : ℝ) / t := sum_nonneg fun _ _ => by positivity
      have x : 0 ≤ (1 : ℝ) / p := by positivity
      have prod : 0 ≤ ∏ t ∈ F, (1 + (1 : ℝ) / t) := prod_nonneg fun _ _ => by positivity
      have step : (1 - (1 / p + ∑ t ∈ F, (1 : ℝ) / t)) * (1 + 1 / p) ≤
          1 - ∑ t ∈ F, (1 : ℝ) / t := by nlinarith [mul_nonneg x s, sq_nonneg ((1 : ℝ) / p)]
      rw [sum_insert h, prod_insert h, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step prod).trans ih
  apply (le_div_iff₀ (by linarith : 0 < 1 - c)).mpr
  calc
    _ = (1 - c) * (∏ p ∈ T, (1 + (1 : ℝ) / p)) := mul_comm ..
    _ ≤ _ := (mul_le_mul_of_nonneg_right (sub_le_sub_left small 1)
      (prod_nonneg fun _ _ => by positivity)).trans (main T)

private theorem abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ n.factorization p) = 2 := by
  have ident (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + (1 : ℝ) / (p : ℝ) ^ n.factorization p =
        (↑(1 + p ^ n.factorization p : ℕ) : ℝ) / ↑(p ^ n.factorization p : ℕ) := by
    have pp : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    push_cast
    field_simp
    ring
  rw [Finset.prod_congr rfl ident, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne']
  push_cast
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn.2
  field_simp

/-- In the one-repeater case, the primes in the displayed difference all have
exponent one. The inequality only needs the two indicated exponent bounds. -/
theorem outside_mass_of_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 24 ≤ n.factorization 2) (h23 : 24 ≤ n.factorization 23) (D : Finset ℕ)
    (seed : ∑ p ∈ D.erase 5, (1 : ℝ) / p ≤ 1 / 65536) :
    1 / 20000 < ∑ p ∈ (n.primeFactors \ core) \ D, (1 : ℝ) / p := by
  let R := n.primeFactors \ core
  let f (p : ℕ) := 1 + (1 : ℝ) / (p : ℝ) ^ n.factorization p
  have ordinary (p : ℕ) (hp : p ∈ n.primeFactors) : f p ≤ 1 + (1 : ℝ) / p := by
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have pos : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    have positive := prime.factorization_pos_of_dvd hn.2.ne' dvd
    have power : (p : ℝ) ≤ (p : ℝ) ^ n.factorization p := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast prime.one_lt.le : (1 : ℝ) ≤ p) positive
    exact add_le_add le_rfl (one_div_le_one_div_of_le pos power)
  have large (p : ℕ) (hp : p.Prime) (he : 24 ≤ n.factorization p) :
      f p ≤ 1 + (1 : ℝ) / 2 ^ 24 := by
    have base : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have power : (2 : ℝ) ^ 24 ≤ (p : ℝ) ^ n.factorization p := calc
      _ ≤ (p : ℝ) ^ 24 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) he
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) power)
  have near : (∏ p ∈ n.primeFactors ∩ core, f p) ≤ ∏ p ∈ core, cap p := by
    apply (prod_le_prod (s := n.primeFactors ∩ core) (fun _ _ => by dsimp [f]; positivity) ?_).trans
      (prod_le_prod_of_subset_of_one_le inter_subset_right
        (fun _ _ => zero_le_one.trans (cap_one _)) (fun _ _ _ => cap_one _))
    intro p hp
    unfold cap
    split_ifs with eq
    · rcases eq with rfl | rfl
      · exact large 2 Nat.prime_two h2
      · exact large 23 (by decide) h23
    · exact ordinary p (mem_inter.mp hp).1
  have far : (∏ p ∈ R, f p) ≤ ∏ p ∈ R, (1 + (1 : ℝ) / p) := by
    exact prod_le_prod (fun _ _ => by dsimp [f]; positivity)
      (fun p hp => ordinary p (mem_sdiff.mp hp).1)
  have need : 2 ≤ (∏ p ∈ core, cap p) * ∏ p ∈ R, (1 + (1 : ℝ) / p) := calc
    2 = ∏ p ∈ n.primeFactors, f p := (abundance hn).symm
    _ = (∏ p ∈ n.primeFactors ∩ core, f p) * ∏ p ∈ R, f p :=
      (prod_inter_mul_prod_sdiff n.primeFactors core f).symm
    _ ≤ _ := mul_le_mul near far (prod_nonneg fun _ _ => by dsimp [f]; positivity)
      (prod_nonneg fun _ _ => zero_le_one.trans (cap_one _))
  by_contra! insufficient
  have small : ∑ p ∈ R, (1 : ℝ) / p ≤ 1 / 65536 + 1 / 20000 := by
    rw [← sum_inter_add_sum_sdiff R D (fun p => (1 : ℝ) / p)]
    have subset : R ∩ D ⊆ D.erase 5 := by
      intro p hp
      obtain ⟨hR, hD⟩ := mem_inter.mp hp
      refine mem_erase.mpr ⟨?_, hD⟩
      rintro rfl
      exact (mem_sdiff.mp hR).2 (by decide)
    exact add_le_add ((sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)).trans seed)
      insufficient
  have bound := small_product R small (by norm_num)
  have limit : (∏ p ∈ core, cap p) * (1 / (1 - (1 / 65536 + 1 / 20000))) < 2 := by
    rw [mul_one_div]
    exact (div_lt_iff₀ (by norm_num)).mpr core_bound
  exact (not_lt_of_ge (need.trans (mul_le_mul_of_nonneg_left bound
    (prod_nonneg fun _ _ => zero_le_one.trans (cap_one _))))) limit

theorem outside_mass {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (ha : padicValNat 2 n = 2 * u) (hu : 12 ≤ u)
    (seed : ∑ p ∈ (1 + 4 ^ u : ℕ).primeFactors.erase 5, (1 : ℝ) / (p : ℝ) ≤ 1 / 65536) :
    1 / 20000 < ∑ p ∈ (n.primeFactors \ core) \ (1 + 4 ^ u).primeFactors, (1 : ℝ) / p := by
  have h2 : 24 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two, ha]; omega
  have rep := ((unique 23).mpr rfl).2.2
  have lower := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 23) hn.2.ne').mp rep
  exact outside_mass_of_exponents hn h2 (by omega) _ seed

end Least23Outside

/- The reciprocal mass that must come from primes outside the binary seed. -/
namespace Least23Gap
open Finset Least23Mass

private theorem log_ratio_decreases {m d : ℝ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (1+Real.log (2*d))/(4*d) ≤ (1+Real.log (2*m))/(4*m) := by
  have mp : 0 < m := by linarith
  have dp : 0 < d := by linarith
  have q1 : 1 ≤ d/m := (le_div_iff₀ mp).mpr (by linarith)
  have logm : 0 ≤ Real.log (2*m) := Real.log_nonneg (by linarith)
  have ds : 2*d = 2*m*(d/m) := by field_simp
  have logd := Real.log_mul (show 2*m≠0 by positivity) (show d/m≠0 by positivity)
  rw [←ds] at logd
  have line := Real.log_le_sub_one_of_pos (div_pos dp mp)
  have high : 1+Real.log (2*d) ≤ (d/m)*(1+Real.log (2*m)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr q1) logm]
  have hh := mul_le_mul_of_nonneg_right high mp.le
  rw [show d/m*(1+Real.log (2*m))*m=d*(1+Real.log (2*m)) by field_simp] at hh
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- A bound for any odd index, using only its least prime and number of divisors. -/
theorem by_divisor_count {u : ℕ} (ho : Odd u) (hu : u ≠ 1) :
    ∑ r ∈ extraRoots u, (1:ℝ)/r ≤
    ((u.divisors.erase 1).card : ℝ) * ((1+Real.log (2*(u.minFac:ℝ)))/(4*u.minFac)) := by
  refine (divisor_bound ho).trans ?_
  calc _ ≤ ∑ _d ∈ u.divisors.erase 1, (1+Real.log (2*(u.minFac:ℝ)))/(4*u.minFac) := by
         apply sum_le_sum
         intro d hd
         obtain ⟨ne,dm⟩ := mem_erase.mp hd
         have dp := Nat.pos_of_mem_divisors dm
         apply log_ratio_decreases
         · exact_mod_cast (Nat.minFac_prime hu).one_lt.le
         · exact_mod_cast Nat.minFac_le_of_dvd (show 2 ≤ d by omega) (Nat.dvd_of_mem_divisors dm)
       _ = _ := by simp

/-- Both sufficient conditions for large outside mass are uniform in the power exponent. -/
theorem gap {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23)
    (he : n.factorization 23 % 32 = 0) (ha : padicValNat 2 n = 2*u)
    (hu : 12 ≤ u) (huo : Odd u)
    (thin : (∃ p h : ℕ, p.Prime ∧ 2^21 ≤ p ∧ u=p^(h+1)) ∨
      ((u.divisors.erase 1).card:ℝ) * ((1+Real.log (2*(u.minFac:ℝ)))/(4*u.minFac)) ≤ 1/65536) :
    1/20000 < ∑ r ∈ (n.primeFactors \ Least23Outside.core) \ (1+4^u).primeFactors, (1:ℝ)/r := by
  apply Least23Outside.outside_mass hn unique he ha hu
  rcases thin with ⟨p,h,pr,big,rfl⟩ | low
  · exact million_bound pr (pr.odd_of_ne_two (by omega)) (h+1) big
  · exact (by_divisor_count huo (by omega)).trans low

end Least23Gap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2.H1 := by
  intro n u
  exact @Least23Gap.gap n u
