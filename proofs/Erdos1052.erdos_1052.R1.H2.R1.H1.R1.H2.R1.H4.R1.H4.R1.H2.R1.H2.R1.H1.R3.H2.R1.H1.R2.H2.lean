import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2
import Mathlib

/-! Upper bound on the least seed index when all outside primes are direct factors. -/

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

end Least23OrderCover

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

end Least23Outside

/- Arithmetic restrictions at a terminal of the ordinary-prime graph in the single-23 case. -/
namespace Least23Terminal

private theorem label_residues {D : ℕ} (labels : D ∣ 733*823*8191*8461) :
    D%3=1 ∧ (D%16=1 → D=1 ∨ D=733*823*8191*8461) := by
  obtain ⟨s,c,hs,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul labels
  obtain ⟨t,b,ht,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  obtain ⟨d,a,hd,ha,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ht
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 733)).mp hd with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 823)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 8191)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 8461)).mp hc with rfl | rfl <;>
    norm_num at *

/- A 23-component terminal has either none or all of the four available
ordinary factors in its shift. -/
theorem repeated_labels {D j p : ℕ} (labels : D ∣ 733*823*8191*8461)
    (shape : p+1=2*23^(2*j)*D) (h64 : p%64=1) :
    D=1 ∨ D=733*823*8191*8461 := by
  have modp : 23^(2*j) % 16 = 1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  rw [mul_assoc] at shape
  have prod : (23^(2*j)*D)%16 = 1 := by omega
  rw [Nat.mul_mod,modp,one_mul,Nat.mod_mod] at prod
  exact (label_residues labels).2 prod

/- The initial dyadic exponent is one, and the 23 exponent is even, at any
ordinary terminal congruent to one modulo twelve. -/
theorem normalize_shift {p i j D : ℕ} (hi : 0 < i) (p4 : p%4=1) (p3 : p%3=1)
    (labels : D ∣ 733*823*8191*8461) (raw : p+1=2^i*23^j*D) :
    i=1 ∧ ∃ k : ℕ, j=2*k := by
  have ii : i=1 := by
    by_contra h
    have hi2 : 2 ≤ i := by omega
    have four : 4 ∣ 2^i := by
      refine ⟨2^(i-2),?_⟩
      calc (2:ℕ)^i = 2^(2+(i-2)) := by congr 1; omega
           _ = 4*2^(i-2) := by rw [pow_add]; rfl
    have d4 : 4 ∣ p+1 := raw ▸ (four.mul_right _).mul_right _
    omega
  refine ⟨ii,?_⟩
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by omega⟩
  · have r : 23^j%3 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have dl := (label_residues labels).1
    rw [ii,pow_one] at raw
    have h : (2*23^j*D)%3=1 := by
      rw [Nat.mul_mod,dl,Nat.mul_mod 2 (23^j),r]
    omega

open Finset

private theorem virtual_label {D : ℕ} (labels : D ∣ 733*823*8191*8461) (non : D ≠ 1) :
    D.minFac ∈ ({733,823,8191,8461}: Finset ℕ) := by
  have pr := Nat.minFac_prime non
  have hd := (Nat.minFac_dvd D).trans labels
  simp only [pr.dvd_mul] at hd
  rcases hd with ((h|h)|h)|h
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by norm_num)).mp h))
  · simp [(Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 823)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 8191)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 8461)).mp h]

/- Collision-free nontrivial labels can occur on at most four different primes. -/
theorem mixed_card (P : Finset ℕ) (D : ℕ → ℕ)
    (labels : ∀ p ∈ P, D p ∣ 733*823*8191*8461)
    (unique : ∀ p ∈ P, ∀ r ∈ P, ∀ l : ℕ, l.Prime → l ∣ D p → l ∣ D r → p=r) :
    (P.filter (fun p => D p ≠ 1)).card ≤ 4 := by
  let f (p : ℕ) := (D p).minFac
  have member : ∀ p ∈ P.filter (fun p => D p ≠ 1), f p ∈ ({733,823,8191,8461}: Finset ℕ) :=
    fun p hp => virtual_label (labels p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have inj : Set.InjOn f (↑(P.filter (fun p => D p ≠ 1)) : Set ℕ) := by
    intro p hp r hr eq
    exact unique p (mem_filter.mp hp).1 r (mem_filter.mp hr).1 (f p)
      (Nat.minFac_prime (mem_filter.mp hp).2) (Nat.minFac_dvd (D p)) (eq ▸ Nat.minFac_dvd (D r))
  have h := card_le_card_of_injOn f member inj
  simpa using h

/- Bound the reciprocal mass of the remaining pure shifts by a geometric series. -/
theorem pure_mass (P : Finset ℕ) (J : ℕ → ℕ)
    (prime : ∀ p ∈ P, p.Prime) (shape : ∀ p ∈ P, p+1=2*23^(2*J p)) :
    ∑ p ∈ P, (1:ℝ)/p ≤ 2/(529:ℝ)^3 := by
  have eq (p : ℕ) (hp : p∈P) : p+1=2*529^(J p) := by
    simpa only [show (529:ℕ)=23^2 by decide, ←pow_mul] using shape p hp
  have big (p : ℕ) (hp : p ∈ P) : 3 ≤ J p := by
    have sh := eq p hp
    have pp := prime p hp
    by_contra! small
    obtain hz|hz|hz : J p=0 ∨ J p=1 ∨ J p=2 := by omega
    · rw [hz] at sh
      norm_num at sh
      exact pp.ne_one (by omega)
    · rw [hz] at sh
      norm_num at sh
      exact (by norm_num : ¬Nat.Prime 1057) ((show p=1057 by omega) ▸ pp)
    · rw [hz] at sh
      norm_num at sh
      exact (by norm_num : ¬Nat.Prime 559681) ((show p=559681 by omega) ▸ pp)
  let k (p : ℕ) := J p - 3
  have Jk (p : ℕ) (hp : p ∈ P) : J p=k p+3 := by
    have := big p hp
    dsimp [k]
    omega
  have inj : Set.InjOn k (↑P : Set ℕ) := by
    intro p hp r hr h
    have a := eq p hp
    have b := eq r hr
    rw [Jk p hp,h,←Jk r hr] at a
    omega
  have per (p : ℕ) (hp : p∈P) : (1:ℝ)/p ≤ ((1:ℝ)/2)^(k p) / 529^3 := by
    have sh := eq p hp
    rw [Jk p hp,pow_add] at sh
    have le := Nat.pow_le_pow_left (by decide : 2≤529) (k p)
    have pos : 0 < 529^(k p) := by positivity
    have denom : 529^3 * 2^(k p) ≤ p := by
      have := Nat.mul_le_mul_left (529^3) le
      omega
    have den : (529:ℝ)^3 * 2^(k p) ≤ p := by exact_mod_cast denom
    calc (1:ℝ)/p ≤ 1/(529^3*2^(k p)) := one_div_le_one_div_of_le (by positivity) den
      _ = _ := by rw [div_pow,one_pow]; ring
  have geom : ∑ n ∈ P.image k, ((1:ℝ)/2)^n ≤ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : 0≤(1:ℝ)/2) (by norm_num)).sum_le_tsum
      (P.image k) (fun i _ => by positivity)
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),show (1-(1:ℝ)/2)⁻¹=2 by norm_num] at h
  calc ∑ p ∈ P,(1:ℝ)/p ≤ ∑ p ∈ P, ((1:ℝ)/2)^(k p) / 529^3 := sum_le_sum per
    _ = (∑ n ∈ P.image k, ((1:ℝ)/2)^n) / 529^3 := by rw [sum_image inj, sum_div]
    _ ≤ 2 / 529^3 := by gcongr

/- Uniform mass for a terminal set whose every prime is received directly
from one of the two exceptional components. The integer N is a lower bound
for direct binary primes. -/
theorem flat_mass (P : Finset ℕ) (J D : ℕ → ℕ) {u N : ℕ} (hN : 0<N)
    (cap : N ≤ 2*(733*823*8191*8461)-1) (prime : ∀ p ∈ P, p.Prime)
    (shape : ∀ p ∈ P, p+1=2*23^(2*J p)*D p)
    (labels : ∀ p ∈ P, D p ∣ 733*823*8191*8461)
    (unique : ∀ p ∈ P, ∀ r ∈ P, ∀ l : ℕ, l.Prime → l ∣ D p → l ∣ D r → p=r)
    (source : ∀ p ∈ P, p ∣ 1+2^(2*u) ∨ p%64=1)
    (large : ∀ p ∈ P, p ∣ 1+2^(2*u) → N≤p) :
    ∑ p ∈ P,(1:ℝ)/p ≤ 4/(N:ℝ) + 2/529^3 := by
  have card := mixed_card P D labels unique
  have mixed : ∀ p ∈ P.filter (fun p => D p ≠ 1), N≤p := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    rcases source p hp with hb | hr
    · exact large p hp hb
    have d := (repeated_labels (labels p hp) (shape p hp) hr).resolve_left hn
    have s := shape p hp
    rw [d] at s
    have yes : 0 < 23^(2*J p) := by positivity
    omega
  have msum : ∑ p ∈ P.filter (fun p => D p ≠ 1),(1:ℝ)/p ≤ 4 / N := by
    calc _ ≤ ∑ p ∈ P.filter (fun p => D p ≠ 1), (1:ℝ)/N :=
             sum_le_sum fun p hp => one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast mixed p hp)
         _ = ((P.filter (fun p => D p ≠ 1)).card:ℝ)/N := by simp [nsmul_eq_mul,div_eq_mul_inv]
         _ ≤ _ := by gcongr; exact_mod_cast card
  have psum := pure_mass (P.filter (fun p => D p=1)) J
    (fun p hp => prime p (mem_filter.mp hp).1) (fun p hp => by
      have h := shape p (mem_filter.mp hp).1
      simpa only [(mem_filter.mp hp).2, mul_one] using h)
  calc ∑ p ∈ P,(1:ℝ)/p
      = (∑ p ∈ P.filter (fun p => D p ≠ 1),(1:ℝ)/p) + ∑ p ∈ P.filter (fun p => D p=1),(1:ℝ)/p := by
        exact (sum_filter_not_add_sum_filter P (fun p => D p=1) (fun p => (1:ℝ)/p)).symm
    _ ≤ 4 / N + 2/529^3 := add_le_add msum psum

/- The weak total mass is supplied directly by the unitary abundance identity. -/
theorem flat_le_7000 {q : ℕ} {m : ℝ} (need : 1 / 20000 < m)
    (upper : 7000 < q → m ≤ 4/(12*7001+1) + 2/529^3) : q≤7000 := by
  by_contra! h
  linarith only [need,upper h]

end Least23Terminal

/- Transfer the flat terminal bound to a unitary perfect number with sole repeater 23. -/

namespace Least23Flat

open Finset OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one)
open Least23Outside (core)

private def labels : Finset ℕ := {733, 823, 8191, 8461}
private def pins : Finset ℕ := {7, 13, 103, 367, 733, 823, 4231, 8191, 8461}
private def donors : Finset ℕ := {5, 13, 103, 823, 733, 8461}
private def D (p : ℕ) : ℕ := ordCompl[23] (ordCompl[2] (p+1))

private theorem donor_prime {r : ℕ} (h : r∈donors) : r.Prime := by
  simp only [donors,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem direct_modulus {p b e k : ℕ} (pr : p.Prime) (p2 : 2 < p)
    (he : 2^k ∣ e) (dv : p ∣ 1+b^e) : 2^(k+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨v,hv⟩ := he
  let y : ZMod p := (b : ZMod p)^v
  have h := (ZMod.natCast_eq_zero_iff (1+b^e) p).mpr dv
  push_cast at h
  have minus : y^(2^k) = -1 := by
    dsimp [y]
    rw [← pow_mul, mul_comm v, ← hv]
    linear_combination h
  have non : (-1 : ZMod p) ≠ 1 := by
    intro eq
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by push_cast; linear_combination -eq)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) hd)
  have period : orderOf y = 2^(k+1) := by
    apply orderOf_eq_prime_pow (show ¬y^(2^k)=1 by rwa [minus])
    rw [pow_succ, pow_mul, minus]
    norm_num
  have nonzero : y≠0 := by
    intro eq
    rw [eq,zero_pow (by positivity : (2:ℕ)^k ≠ 0)] at minus
    exact neg_ne_zero.mpr one_ne_zero minus.symm
  exact period ▸ ZMod.orderOf_dvd_card_sub_one nonzero

private theorem direct_child {n p l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lp : l.Prime) (l2 : l ≠ 2) (mp : p ∈ n.primeFactors)
    (dv : l ∣ 1+p^n.factorization p) : l ∈ n.primeFactors := by
  have d : l ∣ 2*n := prod_eq_two_mul hn ▸ dv.trans (dvd_prod_of_mem _ mp)
  exact Nat.mem_primeFactors.mpr ⟨lp, (lp.dvd_mul.mp d).resolve_left
    (fun h => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp h)), hn.2.ne'⟩

private theorem simple {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (ml : l∈n.primeFactors)
    (l2 : l≠2) (l23 : l≠23) : n.factorization l=1 := by
  obtain ⟨lp,ld,_⟩ := Nat.mem_primeFactors.mp ml
  have pos := lp.factorization_pos_of_dvd hn.2.ne' ld
  by_contra ne
  exact l23 ((rep _).mp ⟨lp,l2,(lp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem collision {n l r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (lp : l.Prime) (l2 : l≠2)
    (l23 : l≠23) (mr : r∈n.primeFactors) (ms : s∈n.primeFactors)
    (dr : l∣1+r^n.factorization r) (ds : l∣1+s^n.factorization s) : r=s := by
  by_contra ne
  have sub : ({r,s}:Finset ℕ) ⊆ n.primeFactors := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro mr ms
  have twice : l^2 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ sub)
    simpa [pow_two,ne] using Nat.mul_dvd_mul dr ds
  have cop := (Nat.coprime_primes lp Nat.prime_two).mpr l2
  exact l23 ((rep _).mp ⟨lp,l2,(cop.pow_left 2).dvd_of_dvd_mul_left twice⟩)

private theorem D_dvd (p : ℕ) : D p ∣ p+1 :=
  (Nat.ordCompl_dvd _ 23).trans (Nat.ordCompl_dvd _ 2)

private theorem D_odd (p : ℕ) : ¬ 2 ∣ D p := fun h =>
  Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0) (h.trans (Nat.ordCompl_dvd _ 23))

private theorem D_no23 (p : ℕ) : ¬ 23 ∣ D p :=
  Nat.not_dvd_ordCompl (by decide) (Nat.ordCompl_pos 2 (by omega : p+1≠0)).ne'

private theorem raw_shift (p : ℕ) :
    p+1 = 2^(p+1).factorization 2 * 23^(ordCompl[2] (p+1)).factorization 23 * D p := by
  rw [mul_assoc]
  calc
    _ = 2 ^ (p+1).factorization 2 * ordCompl[2] (p+1) :=
      (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
    _ = _ := congrArg (fun t : ℕ => 2 ^ (p+1).factorization 2 * t)
      (Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (p+1)) 23).symm

private theorem flat_data {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (he : n.factorization 23 % 32 = 0)
    (delta : padicValNat 2 n = 2*u) (odd_u : Odd u) (n3 : ¬3∣u)
    (given : ∀ p∈pins, p∣n)
    (flat : ∀ q∈n.primeFactors \ core, q∣1+2^padicValNat 2 n ∨ q∣1+23^n.factorization 23) :
    let P := n.primeFactors \ core
    (¬3∣u) ∧ (∀ p∈P, p.Prime) ∧
    (∃ J : ℕ → ℕ, (∀ p∈P, p+1=2*23^(2*J p)*D p)) ∧
    (∀ p∈P, D p ∣ 733*823*8191*8461) ∧
    (∀ p∈P, ∀ r∈P, ∀ l : ℕ, l.Prime → l∣D p → l∣D r → p=r) ∧
    (∀ p∈P, p∣1+2^(2*u) ∨ p%64=1) ∧
    (∀ p∈P, p∣1+2^(2*u) → 12*u.minFac+1≤p) := by
  let P := n.primeFactors \ core
  have ha : padicValNat 2 n % 4=2 := by have := Nat.odd_iff.mp odd_u; omega
  have eq2 := Nat.factorization_def n Nat.prime_two
  have h2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,eq2]; omega
  have h23 : 23∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (dvd_pow_self 23 (by decide : 2≠0)).trans ((rep 23).mpr rfl).2.2,hn.2.ne'⟩
  have d5 : 5∣1+2^n.factorization 2 := by simpa [eq2,Nat.add_comm] using five_dvd_two_pow_add_one ha
  have h5 := direct_child hn (by decide : Nat.Prime 5) (by decide) h2 d5
  have pr (p : ℕ) (h : p∈P) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have out {p t : ℕ} (h : p∈P) (ht : t∈core) : p≠t := fun e => (mem_sdiff.mp h).2 (e ▸ ht)
  have occ (p : ℕ) (h : p∈P) := simple hn rep (mem_sdiff.mp h).1
    (out h (by decide : 2∈core)) (out h (by decide : 23∈core))
  have shift {p l : ℕ} (h : p∈P) (ld : l∣p+1) : l∣1+p^n.factorization p := by
    simpa only [occ p h,pow_one,Nat.add_comm] using ld
  have mod3 (p : ℕ) (h : p∈P) : p%3=1 := by
    have p3 := out h (by decide : 3∈core)
    have ne0 : p%3≠0 := fun bad => p3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (pr p h)).mp (Nat.dvd_of_mod_eq_zero bad)).symm)
    have ne2 : p%3≠2 := by
      intro eq
      apply out h (by decide : 5∈core)
      apply collision hn rep Nat.prime_three (by decide) (by decide) (mem_sdiff.mp h).1 h5
        (shift h (by omega : 3∣p+1))
      rw [simple hn rep h5 (by decide) (by decide)]
      decide
    omega
  have source (p : ℕ) (h : p∈P) : p∣1+2^(2*u) ∨ p%64=1 := by
    rcases flat p h with bd | rd
    · exact Or.inl (delta ▸ bd)
    · have pp := pr p h
      have gt : 2<p := lt_of_le_of_ne pp.two_le (out h (by decide : 2∈core)).symm
      have div := direct_modulus pp gt (show 2^5 ∣ n.factorization 23 by exact Nat.dvd_of_mod_eq_zero he) rd
      norm_num at div
      exact Or.inr (by omega)
  have Dlabel (p : ℕ) (h : p∈P) {l : ℕ} (lp : l.Prime) (ld : l∣D p) : l∈labels := by
    have l2 : l≠2 := fun eq => D_odd p (eq ▸ ld)
    have l23 : l≠23 := fun eq => D_no23 p (eq ▸ ld)
    have pay := shift h (ld.trans (D_dvd p))
    have lm := direct_child hn lp l2 (mem_sdiff.mp h).1 pay
    have frozen : l∈core := by
      by_contra outside
      rcases flat l (mem_sdiff.mpr ⟨lm,outside⟩) with b | z
      · exact out h (by decide : 2∈core) (collision hn rep lp l2 l23 (mem_sdiff.mp h).1 h2 pay (eq2 ▸ b))
      · exact out h (by decide : 23∈core) (collision hn rep lp l2 l23 (mem_sdiff.mp h).1 h23 pay z)
    by_contra unlisted
    have l5 : l≠5 := by
      rintro rfl
      exact out h (by decide : 2∈core) (collision hn rep lp l2 l23 (mem_sdiff.mp h).1 h2 pay d5)
    have table : ∀ t∈core, t≠2 → t≠23 → t≠5 → t∉labels → ∃ r∈donors, t∣1+r := by decide +kernel
    obtain ⟨r,rd,lr⟩ := table _ frozen l2 l23 l5 unlisted
    have rpin : r=5 ∨ r∈pins := (show ∀r∈donors, r=5 ∨ r∈pins by decide) _ rd
    have rm : r∈n.primeFactors := by
      rcases rpin with rfl | pin
      · exact h5
      · exact Nat.mem_primeFactors.mpr ⟨donor_prime rd,given r pin,hn.2.ne'⟩
    have rs := simple hn rep rm ((show ∀r∈donors, r≠2 by decide) _ rd)
      ((show ∀r∈donors, r≠23 by decide) _ rd)
    exact out h ((show donors ⊆ core by decide) rd)
      (collision hn rep lp l2 l23 (mem_sdiff.mp h).1 rm pay (by simpa only [rs,pow_one] using lr))
  have labeldv (p : ℕ) (h : p∈P) : D p ∣ 733*823*8191*8461 := by
    have squarefree : Squarefree (D p) := Nat.squarefree_iff_prime_squarefree.mpr (by
      intro l lp bad
      have ld := (dvd_mul_right l l).trans bad
      have l2 : l≠2 := fun eq => D_odd p (eq ▸ ld)
      have l23 : l≠23 := fun eq => D_no23 p (eq ▸ ld)
      have d : l^2 ∣ 2*n := prod_eq_two_mul hn ▸
        (shift h (by simpa [pow_two] using bad.trans (D_dvd p))).trans
          (dvd_prod_of_mem _ (mem_sdiff.mp h).1)
      exact l23 ((rep _).mp ⟨lp,l2,((Nat.coprime_primes lp Nat.prime_two).mpr l2).pow_left 2
        |>.dvd_of_dvd_mul_left d⟩))
    have subset : (D p).primeFactors ⊆ labels := fun l hl => Dlabel p h
      (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
    rw [←Nat.prod_primeFactors_of_squarefree squarefree]
    exact (show (∏ t∈labels,t)=733*823*8191*8461 by decide) ▸ prod_dvd_prod_of_subset _ _ _ subset
  have unique : ∀ p∈P, ∀ r∈P, ∀ l : ℕ, l.Prime → l∣D p → l∣D r → p=r := by
    intro p hp r hr l lp lp' lr
    exact collision hn rep lp (fun e => D_odd p (e ▸ lp')) (fun e => D_no23 p (e ▸ lp'))
      (mem_sdiff.mp hp).1 (mem_sdiff.mp hr).1 (shift hp (lp'.trans (D_dvd p))) (shift hr (lr.trans (D_dvd r)))
  let J (p : ℕ) := (ordCompl[2] (p+1)).factorization 23 / 2
  refine ⟨n3, pr, ⟨J,?_⟩, labeldv, unique, source, ?_⟩
  · intro p h
    have pp := pr p h
    have gt : 2<p := lt_of_le_of_ne pp.two_le (out h (by decide : 2∈core)).symm
    have p4 : p%4=1 := by
      rcases source p h with b | z
      · have div := direct_modulus pp gt (by exact dvd_mul_right 2 u : 2^1∣2*u) b
        norm_num at div
        omega
      · omega
    have i := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (by omega : 2∣p+1)
    obtain ⟨ii,k,hk⟩ := Least23Terminal.normalize_shift i p4 (mod3 p h) (labeldv p h) (raw_shift p)
    have je : J p=k := by dsimp [J]; omega
    rw [je]
    have raw := raw_shift p
    rw [hk,ii,pow_one] at raw
    exact raw
  · intro p h b
    have bin : p∣1+4^u := by simpa [pow_mul] using b
    obtain ⟨d,du,d1,_,pd⟩ := Least23OrderCover.order_cover odd_u (pr p h) (out h (by decide : 5∈core)) bin
    have minle := Nat.minFac_le_of_dvd (show 2≤d by have := odd_u.of_dvd_nat du; have := this.pos; omega) du
    have co : Nat.Coprime 3 (4*d) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      intro dv
      exact n3 (((Nat.prime_three.dvd_mul.mp dv).resolve_left (by decide)).trans du))
    have md := mod3 p h
    have triple := co.mul_dvd_of_dvd_of_dvd (show 3∣p-1 by omega) pd
    have gt := (pr p h).one_lt
    have le := Nat.le_of_dvd (by omega : 0<p-1) triple
    omega

/-- When every ordinary prime outside the thirteen fixed primes divides one
of the two exceptional components, the least prime factor of u is at most 7000. -/
theorem bound {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (he : n.factorization 23 %32=0)
    (ha : padicValNat 2 n = 2*u) (odd : Odd u) (n3 : ¬3∣u)
    (given : ∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461}:Finset ℕ), p∣n)
    (flat : ∀r∈n.primeFactors, r∉core → r∣1+4^u ∨ r∣1+23^n.factorization 23) :
    u.minFac ≤ 7000 := by
  let P := n.primeFactors \ core
  have data := flat_data hn rep he ha odd n3 given (by
    intro q h
    simpa only [ha,pow_mul,show (2:ℕ)^2=4 by decide] using (flat q (mem_sdiff.mp h).1 (mem_sdiff.mp h).2))
  obtain ⟨_,pr,⟨J,shape⟩,lab,uniq,source,large⟩ := data
  by_contra! big
  have u12 : 12≤u := by have := Nat.minFac_le odd.pos; omega
  have h2 : 24≤n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two,ha]; omega
  have h23 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 23) hn.2.ne').mp
    ((rep 23).mpr rfl).2.2
  have mass : 1/20000 < ∑ p∈P,(1:ℝ)/p := by
    simpa [P] using Least23Outside.outside_mass_of_exponents hn h2 (by omega)
      (∅ : Finset ℕ) (by simp)
  have upper := Least23Terminal.flat_mass P J D (u:=u) (N:=12*7001+1)
    (by decide) (by decide) pr shape lab uniq source (by
      intro p hp b
      have := large p hp b
      omega)
  exact (not_le_of_gt big) (Least23Terminal.flat_le_7000 mass fun _ => by exact_mod_cast upper)

end Least23Flat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2.H2 := by
  intro n u hn rep he ha odd n3 _ _ mandatory _ _ flat
  exact Least23Flat.bound hn rep he ha odd n3 mandatory flat
