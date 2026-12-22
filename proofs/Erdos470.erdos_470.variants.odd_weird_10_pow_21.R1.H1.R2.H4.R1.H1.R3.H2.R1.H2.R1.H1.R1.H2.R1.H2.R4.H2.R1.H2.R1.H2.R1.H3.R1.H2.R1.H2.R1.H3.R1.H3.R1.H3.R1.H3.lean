import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib
-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1
-- Credit: @minimumnz

/-!
# First eight primes 3, 5, 13, 19, 23, 43, 61, 79

Use the divisor excess criterion of Fang (https://arxiv.org/abs/2207.12906).
The squarefree product B = 17657996655 has divisor sum 35197747200.
Proper deficiency applied to B times the ninth prime gives a lower bound
of 298 on that prime. Also 13 occurs only once.

Every excess from 31 to half the full product can be represented by
distinct proper divisors. To extend an interval by a multiplier, use a
representative of the residue from divisors smaller than that multiplier.
The only remaining excesses are 6, 18 and 30. Represent 6 and 18 directly.
For 30, write n = t*c^k with c the largest prime, s the divisor sum of t
and A = 2*t-s. If k = 1 then A divides s-30. Otherwise s < A*c < s+A.
This determines c. The kernel checks the resulting tests on a bounded
set of ninth primes after sieving and pruning by size and deficiency.
-/

namespace OddCover
open Nat Finset

def Rep (s : Finset ℕ) (e : ℕ) := ∃ t ⊆ s, ∑ i ∈ t, i = e

lemma skip {s : Finset ℕ} {e x} (h : Rep s e) : Rep (insert x s) e := by
  obtain ⟨t,u,r⟩ := h
  exact ⟨t, u.trans (subset_insert _ _), r⟩

lemma take_one {s : Finset ℕ} {e x} (h : Rep s (e-x)) (hx : x ≤ e) (hs : x ∉ s) :
    Rep (insert x s) e := by
  obtain ⟨t,u,r⟩ := h
  refine ⟨insert x t, insert_subset_insert x u, ?_⟩
  rw [sum_insert (fun k => hs (u k)),r,Nat.add_sub_of_le hx]

def can : List ℕ → ℕ → Bool
  | [],e => e == 0
  | x::l,e => can l e || (decide (x ≤ e) && can l (e-x))

lemma can_ok {l : List ℕ} (h : l.Nodup) (e : ℕ) (v : can l e) : Rep l.toFinset e := by
  induction l generalizing e with
  | nil =>
    simp [can] at v
    exact ⟨∅,empty_subset _,by simp [v]⟩
  | cons a l ih =>
    rw [List.toFinset_cons]
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp [can] at v
    rcases v with hv|⟨hle,hv⟩
    · exact skip (ih hl e hv)
    · exact take_one (ih hl _ hv) hle (by simpa)

def small : List ℕ := [57, 43, 39, 23, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 187)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 188, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [5885998885, 3531599331, 1358307435, 1177199777, 929368245, 767738985, 452769145, 410651085, 309789415, 289475355, 271661487, 255912995, 223518945, 185873649, 153547797, 136883695, 96491785, 90553829, 82130217, 74506315, 71489865, 61957883, 59056845, 57895071, 51182599, 44703789, 40407315, 31588545, 27376739, 23829955, 22267335, 21613215, 19685615, 19298357, 17854395, 17193765, 15235545, 14901263, 14297973, 13469105, 12585885, 11811369, 11764155, 10529515, 9718215, 8081463, 7422445, 7204405, 6731985, 6317709, 5951465, 5731255, 5198115, 5078515, 4765991, 4453467, 4322643, 4195295, 3937123, 3921385, 3664245, 3570879, 3438753, 3239405, 3108255, 3047109, 2693821, 2517177, 2352831, 2243995, 2105903, 1943643, 1732705, 1662555, 1484489, 1440881, 1373415, 1346397, 1221415, 1190293, 1171965, 1146251, 1039623, 1036085, 1015703, 968145, 939705, 904935, 839059, 784277, 747555, 732849, 662415, 647881, 621651, 554185, 517845, 511485, 457805, 448799, 399855, 390655, 354315, 346541, 332511, 322715, 313235, 301645, 292695, 281865, 274683, 273585, 249185, 244283, 234393, 226005, 220805, 207217, 193629, 192855, 187941, 180987, 172615, 170495, 159315, 149511, 133285, 132483, 118105, 110837, 103569, 102297, 97565, 93955, 91561, 91195, 85215, 79971, 78131, 75335, 72285, 70863, 64543, 64285, 62647, 60329, 58539, 56373, 54717, 53105, 50955, 49837, 45201, 44161, 39345, 38571, 34523, 34099, 31863, 28405, 27255, 26657, 24095, 23621, 22515, 21045, 19513, 18791, 18239, 17385, 17043, 16985, 15405, 15067, 14835, 14457, 13115, 12857, 12255, 11895, 10621, 10191, 9085, 8385, 7869, 7505, 7015, 6555, 5795, 5681, 5451, 5135, 4945, 4819, 4503, 4485, 4209, 4085, 3965, 3705, 3477, 3397, 3081, 2967, 2795, 2623, 2451, 2379, 2185, 1817, 1677, 1501, 1495, 1403, 1311, 1235, 1185, 1159, 1027, 989, 915, 897, 817, 793, 741, 645, 559, 437, 395, 345, 305, 299, 285, 247, 237, 215, 195, 183, 129, 115, 95, 79, 69, 65, 61]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 57 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 188, 31 ≤ i.val → can small i.val = true := by decide +kernel
    have ht : ∀ x ∈ small, x < d := by simp [small];omega
    rw [Finset.filter_true_of_mem (by simpa using ht)]
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    rw [Finset.filter_insert]
    by_cases k : e ≤ H-x
    · have r := ih _ hl hg.2 e ed lo k
      split
      · exact skip r
      · exact r
    · rw [if_pos (show x < d by omega)]
      exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega) (by omega)) (by omega)
        (fun w => hx (List.mem_toFinset.mp (Finset.mem_filter.mp w).1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma initial_low {e d : ℕ} (hd : 57 < d) (he : e ≤ d+30)
    (lo : 31 ≤ e) (hi : e ≤ 17539750514) :
    Rep ((17657996655 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 17539750514 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 17657996655 ∧ x < 17657996655 := by decide +kernel
  refine ⟨t,?_,r⟩
  intro x hx
  obtain ⟨u,v⟩ := Finset.mem_filter.mp (s hx)
  exact Finset.mem_filter.mpr ⟨mem_properDivisors.mpr (check x (List.mem_toFinset.mp u)),v⟩

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

/-- A whole interval with control over the sizes of the summands. -/
def Strong (n H : ℕ) : Prop :=
  ∀ d e : ℕ, 58 ≤ d → 31 ≤ e → e ≤ H → e ≤ d+30 →
    Rep (n.properDivisors.filter (· < d)) e

lemma Strong.covers {n H : ℕ} (h : Strong n H) : Covers n H := by
  intro e lo hi
  obtain ⟨s,u,v⟩ := h (H+54) e (by omega) lo hi (by omega)
  exact ⟨s,u.trans (filter_subset _ _),v⟩

lemma grow_factor {n H m : ℕ} (h : Strong n H) (hm : 58 ≤ m) (mh : 31*m+31 ≤ H) :
    Strong (n*m) (H*m) := by
  intro d e hd lo hi ed
  have pm : 0 < m := by omega
  have up {x : ℕ} (hx : x ∈ n.properDivisors) : x ∈ (n*m).properDivisors := by
    obtain ⟨l,r⟩ := mem_properDivisors.mp hx
    exact mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left l m,r.trans_le (Nat.le_mul_of_pos_right _ pm)⟩
  by_cases k : e ≤ H
  · obtain ⟨t,u,v⟩ := h d e hd lo k ed
    refine ⟨t,?_,v⟩
    intro x hx
    obtain ⟨p,q⟩ := mem_filter.mp (u hx)
    exact mem_filter.mpr ⟨up p,q⟩
  let f := (e-31)/m
  let r := 31+(e-31)%m
  have rem := Nat.mod_lt (e-31) pm
  have eq : e = r+m*f := by
    unfold r f
    have := Nat.mod_add_div (e-31) m
    omega
  have fl : 31 ≤ f := (Nat.le_div_iff_mul_le pm).mpr (by omega)
  have fu : f ≤ H := Nat.div_le_of_le_mul (by rw [Nat.mul_comm];exact (Nat.sub_le e 31).trans hi)
  have rl : 31 ≤ r := by unfold r;omega
  obtain ⟨s,hs,es⟩ := h m r hm rl (by unfold r;omega) (by unfold r;omega)
  obtain ⟨t,ht,et⟩ := h.covers f fl fu
  have dis : Disjoint s (t.image (m * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy0
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy0
    have yp : 0 < y := by
      obtain ⟨dv,lt⟩ := mem_properDivisors.mp (ht hy)
      exact Nat.pos_of_dvd_of_pos dv (by omega)
    exact (not_lt.mpr (Nat.le_mul_of_pos_right m yp)) (mem_filter.mp (hs hx)).2
  refine ⟨s ∪ t.image (m * ·),?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with u|u
    · have a : x ≤ r := es ▸ single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) u
      have := Nat.mul_le_mul_left m fl
      exact mem_filter.mpr ⟨up (mem_filter.mp (hs u)).1,by omega⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp u
      obtain ⟨l,w⟩ := mem_properDivisors.mp (ht hy)
      have a : y ≤ f := et ▸ single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hy
      have := Nat.mul_le_mul_left m a
      rw [Nat.mul_comm n m]
      exact mem_filter.mpr ⟨mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left m l,Nat.mul_lt_mul_of_pos_left w pm⟩,by omega⟩
  · rw [sum_union dis,sum_image,es,←Finset.mul_sum,et,←eq]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pm h

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

def total (n : ℕ) := ∑ x ∈ n.divisors, x

lemma more {n p : ℕ} (hp : p.Prime) (co : n.Coprime p) :
    total (n*p) = total n * (p+1) := by
  unfold total
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime co, sigma_one_apply,
    sigma_one_apply, hp.divisors,sum_insert (by simp [Ne.symm hp.ne_one]),sum_singleton,Nat.add_comm 1]

lemma global_cover {b d : ℕ} (hb : 211 ≤ b) (hd : 211 ≤ d)
    (lim : 17657996655*b*d < 10^21) :
    Covers (17657996655*b*d) (17539750514*b*d) := by
  have du : d ≤ 300000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 17657996655 hb)
    omega
  have bu : b ≤ 300000000 := by
    have := Nat.mul_le_mul_left (17657996655*b) hd
    omega
  have base : Strong 17657996655 17539750514 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have := Nat.mul_le_mul_left 17539750514 hb
  exact (grow_factor first (show 58 ≤ d by omega) (by omega)).covers

lemma finish {n : ℕ} (hn : 0 < n) (pos : 2*n < total n)
    (h : Rep n.properDivisors (total n - 2*n)) : ¬n.Weird := by
  intro w
  obtain ⟨t,s,k⟩ := h
  refine w.2 ⟨hn,n.properDivisors \ t,sdiff_subset,?_⟩
  have q := sum_sdiff (f := fun i => i) s
  unfold total at *
  rw [sum_divisors_eq_sum_properDivisors_add_self] at pos k
  omega

lemma small_rep {n s H : ℕ} (hn : 195 ∣ n) (hp : 195 ≤ n) (odd : Odd n)
    (h : 2*n < s) (hs : 12 ∣ s) (hne : s ≠ 2*n+30)
    (hc : Covers n H) (up : s ≤ 2*n+H) : Rep n.properDivisors (s-2*n) := by
  have sub : ({1,5,13} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    refine mem_properDivisors.mpr ⟨dvd_trans ?_ hn,?_⟩ <;>
      simp only [mem_insert,mem_singleton] at hx <;> rcases hx with rfl|rfl|rfl <;> first | decide | omega
  have key : s-2*n = 6 ∨ s-2*n = 18 ∨ 31 ≤ s-2*n := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨v,hv⟩ := hs
    obtain ⟨w,hw⟩ := odd
    omega
  rcases key with a|a|a
  · rw [a]
    exact ⟨{1,5},Subset.trans (by decide : ({1,5} : Finset ℕ) ⊆ {1,5,13}) sub,by decide⟩
  · rw [a]
    exact ⟨{5,13},Subset.trans (by decide : ({5,13} : Finset ℕ) ⊆ {1,5,13}) sub,by decide⟩
  · exact hc _ a (by omega)

end OddCover

namespace OddCover
open Nat

def band (i : ℕ) := (List.range' (211 + 256*i) 256).filter fun p => Nat.gcd p (210!) == 1

def lastOK (n s b : ℕ) :=
  let A := 2*n-s
  let c := s/A+1
  decide (10^21 ≤ n*b ∨ 2*n ≤ s) ||
    (decide ((s-30)%A ≠ 0) && (decide (10^21 ≤ n*b*b) || decide (A*c^2+30 ≠ s*(c+1))) &&
      (decide (10^21 ≤ n*b*b*b) || decide (A*c^3+30 ≠ s*(c^2+c+1))))

def nextOK (n s a b : ℕ) :=
  decide (b ≤ a) || (lastOK (n*b) (s*(b+1)) b &&
    (decide (10^21 ≤ n*b*b*b) || lastOK (n*b^2) (s*(b^2+b+1)) b) &&
    (decide (10^21 ≤ n*b*b*b*b) || lastOK (n*b^3) (s*(b^3+b^2+b+1)) b))

def top (n s : ℕ) := min (Nat.sqrt (10^21/n)) (3*s/(2*n-s))

def afterA (n s a : ℕ) :=
  let i := (a-211)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 211)/256+1)-i)).all
      (fun j => (band j).all (nextOK n s a))


end OddCover

namespace OddCover
open Nat Finset

def geom (p k : ℕ) := ∑ i ∈ range (k+1), p^i

lemma g1 (p) : geom p 1 = p+1 := by simp [geom,sum_range_succ,add_comm]
lemma g2 (p) : geom p 2 = p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma g3 (p) : geom p 3 = p^3+p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma final_step {n s b c k : ℕ} (lo : 211 ≤ b) (bc : b < c) (hs : 30 < s)
    (h : s < 2*n) (hk : k=1 ∨ k=2 ∨ k=3) (lim : n*c^k < 10^21)
    (eqn : s*geom c k = 2*(n*c^k)+30) :
    (2*n-s)*b < s ∧ lastOK n s b = false := by
  let A := 2*n-s
  have de : A+s=2*n := by unfold A;omega
  have ap : 0 < A := by omega
  have nb : n*b < 10^21 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left n _) lim
    exact bc.le.trans (by simpa using Nat.pow_le_pow_right (by omega : c > 0) (show 1 ≤ k by omega))
  have m := Nat.mul_le_mul_left A (show b+1 ≤ c from bc)
  unfold lastOK
  change _ ∧ (decide _ || _) = false
  rcases hk with rfl|rfl|rfl
  · rw [g1,pow_one] at eqn
    have eq : A*c+30 = s := by linear_combination c*de - eqn
    refine ⟨show A*b < s by linarith,?_⟩
    have dvd : A ∣ s-30 := ⟨c,by omega⟩
    have rem : (s-30)%(2*n-s) = 0 := Nat.mod_eq_zero_of_dvd dvd
    simp [not_le.mpr nb,not_le.mpr h,rem] <;> omega
  · rw [g2] at eqn
    have eq : A*c^2+30 = s*(c+1) := by linear_combination c^2*de - eqn
    have low : s < A*c := by
      by_contra! hh
      linarith only [hs,eq,Nat.mul_le_mul_right c hh]
    have up : A*c < s+A := by
      by_contra! hh
      have r : s+A ≤ A*c := hh
      linarith only [eq,low,Nat.mul_le_mul_right c r]
    have uq : s / A + 1 = c := by
      have u := (Nat.div_lt_iff_lt_mul ap).mpr (show s < c*A by rw [mul_comm];exact low)
      have v := (Nat.le_div_iff_mul_le ap).mpr
        (show (c-1)*A ≤ s by rw [Nat.sub_mul,one_mul,mul_comm];omega)
      omega
    have lim2 : n*b*b < 10^21 := by
      rw [Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul bc.le bc.le)) lim
    refine ⟨show A*b < s by linarith only [m,up],?_⟩
    unfold A at uq eq
    simp [not_le.mpr nb,not_le.mpr h,not_le.mpr lim2,uq,eq] <;> omega

  · rw [g3] at eqn
    have eq : A*c^3+30 = s*(c^2+c+1) := by linear_combination c^3*de - eqn
    have low : s < A*c := by
      by_contra! hh
      linarith only [hs,eq,Nat.mul_le_mul_right (c^2) hh,Nat.zero_le (s*c)]
    have up : A*c < s+A := by
      by_contra! hh
      linarith only [eq,low,Nat.mul_le_mul_right (c^2+c) hh]
    have uq : s / A + 1 = c := by
      have u := (Nat.div_lt_iff_lt_mul ap).mpr (show s < c*A by rw [mul_comm];exact low)
      have v := (Nat.le_div_iff_mul_le ap).mpr
        (show (c-1)*A ≤ s by rw [Nat.sub_mul,one_mul,mul_comm];omega)
      omega
    have lim3 : n*b*b*b < 10^21 := by
      simp only [Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by rw [pow_succ,sq,←Nat.mul_assoc];exact Nat.mul_le_mul (Nat.mul_le_mul bc.le bc.le) bc.le)) lim
    refine ⟨show A*b < s by linarith only [m,up],?_⟩
    unfold A at uq eq
    simp [not_le.mpr nb,not_le.mpr h,not_le.mpr lim3,uq,eq] <;> omega

end OddCover

namespace OddCover
open Nat

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 211 ≤ p) : p ∈ band ((p-211)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-211)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 211 ≤ a) (hab : a < b) (pb : b.Prime)
    (hy : y=1 ∨ y=2 ∨ y=3) (hs : s < 2*n) (hs' : s*geom b y < 2*(n*b^y))
    (hl : n*b^y*b < 10^21) (hbound : (2*(n*b^y)-s*geom b y)*b < s*geom b y)
    (bad : lastOK (n*b^y) (s*geom b y) b = false) :
    afterA n s a = false := by
  have bp : 0 < b := by omega
  have hn : 0 < n := by omega
  have ba : n*b*b < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.mul_le_mul_left n
      (by simpa using Nat.pow_le_pow_right bp (show 1 ≤ y by omega)))) hl
  have na : n*a*a < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left n hab.le) hab.le) ba
  have hlim : (2*n-s)*b < 3*s := by
    have hu := Nat.sub_add_cancel hs.le
    have hv := Nat.sub_add_cancel hs'.le
    have hg : geom b y*(b+1) ≤ b^y*(b+3) := by
      rcases hy with rfl|rfl|rfl
      · rw [g1,pow_one];nlinarith
      · rw [g2];nlinarith [Nat.mul_le_mul_right b (show 3 ≤ b by omega)]
      · rw [g3]
        have q := Nat.mul_le_mul_right b (show 5 ≤ b by omega)
        linarith [Nat.mul_le_mul_right b q]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ b^y)
    have key := congrArg (fun w => w*b) hv
    have key' := congrArg (fun w => b^y*w*b) hu
    linarith only [Nat.mul_le_mul_left s hg,hbound,key,key']
  have reach : b ≤ top n s := by
    apply le_min
    · rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hn]
      rw [Nat.mul_comm _ n,←Nat.mul_assoc];exact ba.le
    · rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm];exact hlim.le
  have f : nextOK n s a b = false := by
    rcases hy with rfl|rfl|rfl
    · rw [g1,pow_one] at bad
      simp [nextOK,hab,bad]
    · rw [sq,←Nat.mul_assoc] at hl
      rw [g2] at bad
      simp [nextOK,hab,bad] <;> omega
    · rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc] at hl
      rw [g3] at bad
      simp [nextOK,hab,bad] <;> omega
  unfold afterA
  have lt : (2*n-s)*a < 3*s :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hab.le) hlim
  rw [Bool.or_eq_false_iff]
  refine ⟨decide_eq_false (by omega),?_⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  have row := List.all_eq_true.mp ok ((b-211)/256)
    (List.mem_range'.mpr ⟨(b-211)/256-(a-211)/256,by omega,by omega⟩)
  exact Bool.false_ne_true (f.symm.trans (List.all_eq_true.mp row b (band_mem pb (by omega))))

end OddCover

namespace OddCover
open Nat

lemma pow_min {x p : ℕ} (l : x=1 ∨ x=2 ∨ x=3) (h : 0 < p) : p ≤ p^x := by
  simpa using Nat.pow_le_pow_right h (show 1 ≤ x by omega)

lemma geom_min {x p : ℕ} (l : x=1 ∨ x=2 ∨ x=3) : 1 ≤ geom p x := by
  rcases l with rfl|rfl|rfl
  · rw [g1];omega
  · rw [g2];omega
  · rw [g3];omega


end OddCover

namespace OddCover
open Nat

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma check {j k l m r : ℕ} (ej : j ∈ [1, 2, 3, 4, 5]) (ek : k ∈ [1, 2, 3, 4, 5]) (el : l ∈ [1, 2, 3, 4]) (em : m ∈ [1, 2, 3, 4]) (er : r ∈ [1, 2, 3, 4]) :
    30 < 336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r ∧ afterA (195*19^j*23^k*43^l*61^m*79^r) (336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r) 211 = true := by
  have ok : ∀ j ∈ [1, 2, 3, 4, 5], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4], ∀ m ∈ [1, 2, 3, 4], ∀ r ∈ [1, 2, 3, 4],
      30 < 336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r ∧ afterA (195*19^j*23^k*43^l*61^m*79^r) (336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r) 211 = true := by
    decide +kernel
  exact ok j ej k ek l el m em r er

end OddCover

namespace OddCover
open Nat ArithmeticFunction
lemma base_total : total 17657996655 = 35197747200 := by
  rw [show 17657996655 = 1*3*5*13*19*23*43*61*79 by decide]
  rw [more (p:=79) (by decide) (by decide),
    more (p:=61) (by decide) (by decide),
    more (p:=43) (by decide) (by decide),
    more (p:=23) (by decide) (by decide),
    more (p:=19) (by decide) (by decide),
    more (p:=13) (by decide) (by decide),
    more (p:=5) (by decide) (by decide),
    more (p:=3) (by decide) (by decide)]
  simp [total]

lemma below {m n : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient) (dv : m ∣ n) (lt : m < n) :
    total m < 2*m := by
  have h := hd m (mem_properDivisors.mpr ⟨dv,lt⟩)
  unfold Deficient at h
  unfold total
  rw [sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma repeated {p t : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 17657996655)
    (pl : p ≤ 13) : 2*(17657996655*p) ≤ total (17657996655*p) := by
  have val := base_total
  rw [← e, more hp co] at val
  have key : total (17657996655*p) = total t * (1+p+p^2) := by
    rw [← e,Nat.mul_assoc,←sq]
    unfold total
    rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),
      sigma_one_apply, sigma_one_apply_prime_pow hp]
    norm_num [Finset.sum_range_succ]
  rw [key]
  have pt : p * (p+1) ≤ 13*14 := Nat.mul_le_mul pl (by omega)
  have h : 118246110 * p * (p+1) ≤ total t * (p+1) := by rw [val];linarith
  apply le_of_mul_le_mul_right _ (by omega : 0 < p+1)
  nlinarith only [h,congrArg (fun x : ℕ => x*p*(p+1)) val]

lemma single {i p t s n : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 17657996655)
    (pl : p ≤ 13) (hi : 1 ≤ i) (div : 2 ≤ i → 17657996655*p ∣ s)
    (hs : s ∣ n) (sl : s < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : i = 1 := by
  by_contra! h
  have d := div (by omega)
  exact (not_lt.mpr (repeated hp co e pl)) (below hd (dvd_trans d hs)
    ((Nat.le_of_dvd (by have := Nat.pos_of_ne_zero (show s ≠ 0 from by
      intro eq;rw [eq,zero_dvd_iff] at hs;omega);omega) d).trans_lt sl))


lemma cop {p : ℕ} (h : p.Prime) (l : 81 ≤ p) : Coprime 17657996655 p := by
  apply Coprime.symm
  rw [h.coprime_iff_not_dvd, show 17657996655 = 3*5*13*19*23*43*61*79 by decide]
  simp only [h.dvd_mul, not_or]
  repeat' constructor
  all_goals exact fun k => by have := Nat.le_of_dvd (by decide) k;omega

lemma begin_case {i j k l m r a w n : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (pa : a.Prime) (ha : 81 ≤ a)
    (hs : 3*5*13^i*19^j*23^k*43^l*61^m*79^r*w ∣ n)
    (sl : 3*5*13^i*19^j*23^k*43^l*61^m*79^r*w < n)
    (hw : a ∣ w) (wp : 0 < w)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    i=1 ∧ 212 ≤ a := by
  have dp : 17657996655 ∣ 3*5*13^i*19^j*23^k*43^l*61^m*79^r := by
    rw [show 17657996655 = 3*5*13^1*19^1*23^1*43^1*61^1*79^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  have sp := dvd_mul_of_dvd_left (dvd_refl (3*5*13^i*19^j*23^k*43^l*61^m*79^r)) w
  have cu := below hd (dvd_trans (Nat.mul_dvd_mul dp hw) hs)
    ((Nat.le_of_dvd (by positivity) (Nat.mul_dvd_mul dp hw)).trans_lt sl)
  rw [more pa (cop pa ha),base_total] at cu
  have hq := (Nat.le_mul_of_pos_right _ wp).trans_lt sl
  refine ⟨single (p:=13) (t:=1358307435) (by decide) (by decide) (by decide)
      (by decide) hi ?_ (dvd_trans sp hs) hq hd,
    by omega⟩
  · intro he
    rw [show 17657996655*13 = 3*5*13^2*19^1*23^1*43^1*61^1*79^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
lemma addpp {p n : ℕ} (i : ℕ) (hp : p.Prime) (h : Coprime n p) :
    total (n*p^i) = total n * geom p i := by
  unfold total geom
  rw [←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (h.pow_right i),
    sigma_one_apply, sigma_one_apply_prime_pow hp]

lemma sig0 (j k l m r : ℕ) :
    total (195*19^j*23^k*43^l*61^m*79^r) = 336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r := by
  have h0 := (show Coprime 195 19 by decide)
  have h1 := ((show Coprime 195 23 by decide).mul_left ((show Coprime 19 23 by decide).pow_left j))
  have h2 := (((show Coprime 195 43 by decide).mul_left ((show Coprime 19 43 by decide).pow_left j)).mul_left ((show Coprime 23 43 by decide).pow_left k))
  have h3 := ((((show Coprime 195 61 by decide).mul_left ((show Coprime 19 61 by decide).pow_left j)).mul_left ((show Coprime 23 61 by decide).pow_left k)).mul_left ((show Coprime 43 61 by decide).pow_left l))
  have h4 := (((((show Coprime 195 79 by decide).mul_left ((show Coprime 19 79 by decide).pow_left j)).mul_left ((show Coprime 23 79 by decide).pow_left k)).mul_left ((show Coprime 43 79 by decide).pow_left l)).mul_left ((show Coprime 61 79 by decide).pow_left m))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 195 = 1*3*5*13 by decide]
  rw [more (p:=13) (by decide) (by decide),
    more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (low : 81 ≤ p) (j k l m r : ℕ) :
    Coprime (195*19^j*23^k*43^l*61^m*79^r) p := by
  have c := cop h low
  rw [show 17657996655 = 195*19*23*43*61*79 by decide] at c
  simp only [coprime_mul_iff_left] at c
  exact ((((c.1.1.1.1.1.mul_left (c.1.1.1.1.2.pow_left j)).mul_left (c.1.1.1.2.pow_left k)).mul_left
    (c.1.1.2.pow_left l)).mul_left (c.1.2.pow_left m)).mul_left (c.2.pow_left r)

end OddCover

namespace OddCover
open Nat
lemma exp_bounds {j k l m r b c y z : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hb : 211 ≤ b) (bc : b < c) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z < 10^21) :
    j ∈ [1, 2, 3, 4, 5] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4] ∧ m ∈ [1, 2, 3, 4] ∧ r ∈ [1, 2, 3, 4] ∧
    (y=1 ∨ y=2 ∨ y=3) ∧ (z=1 ∨ z=2 ∨ z=3) := by
  have hc := hb.trans bc.le
  have bd {d u a w f q g : ℕ} (hd : d ≤ 19^j) (hu : u ≤ 23^k) (ha : a ≤ 43^l) (hw : w ≤ 61^m) (hf : f ≤ 79^r) (hq : q ≤ b^y) (hg : g ≤ c^z) :
      195*d*u*a*w*f*q*g < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 hd) hu) ha) hw) hf) hq) hg) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 23) hk
  have a := lower (by decide : 0 < 43) hl
  have w := lower (by decide : 0 < 61) hm
  have f := lower (by decide : 0 < 79) hr
  have q := hb.trans (lower (by omega) hy)
  have g := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 211 ≤ t) (he : 4 ≤ i) : 211^4 ≤ t^i :=
    (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) he)
  have upj : j < 6 := by
    by_contra! he
    have t := bd (Nat.pow_le_pow_right (by decide : 0 < 19) he) u a w f q g
    norm_num at t
  have upk : k < 6 := by
    by_contra! he
    have t := bd d (Nat.pow_le_pow_right (by decide : 0 < 23) he) a w f q g
    norm_num at t
  have upl : l < 5 := by
    by_contra! he
    have t := bd d u (Nat.pow_le_pow_right (by decide : 0 < 43) he) w f q g
    norm_num at t
  have upm : m < 5 := by
    by_contra! he
    have t := bd d u a (Nat.pow_le_pow_right (by decide : 0 < 61) he) f q g
    norm_num at t
  have upr : r < 5 := by
    by_contra! he
    have t := bd d u a w (Nat.pow_le_pow_right (by decide : 0 < 79) he) q g
    norm_num at t
  have upy : y < 4 := by
    by_contra! he
    have t := bd d u a w f (p4 hb he) g
    norm_num at t
  have upz : z < 4 := by
    by_contra! he
    have t := bd d u a w f q (p4 hc he)
    norm_num at t
  simp only [List.mem_cons,List.not_mem_nil]
  omega

end OddCover

namespace OddCover
open Nat

lemma covered {j k l m r b c y z : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hb : 212 ≤ b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z < 10^21) :
    let n := 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp := pb.pos
  have cp := pc.pos
  let d := c^z*19^(j-1)*23^(k-1)*43^(l-1)*61^(m-1)*79^(r-1)*b^(y-1)
  have dp : 211 ≤ d := by
    have h := ((show 211 ≤ b by omega).trans bc.le).trans (by simpa using Nat.pow_le_pow_right cp hz : c ≤ c^z)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z = 17657996655*b*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hr,←Nat.sub_add_cancel hy]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (by omega) dp lim,
    by linarith only [Nat.zero_le (b*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 211 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3) :
    2*(s*geom c z) ≤ 5*(r*c^z) := by
  have aux : 4*geom c z ≤ 5*c^z := by
    rcases hz with rfl|rfl|rfl
    · rw [g1,pow_one];omega
    · rw [g2];nlinarith
    · rw [g3]
      have hh : 20 ≤ c := by omega
      have m := Nat.mul_le_mul_right c hh
      linarith only [hh,m,Nat.mul_le_mul_right c m]
  linarith only [Nat.mul_le_mul_right (geom c z) hs.le,Nat.mul_le_mul_left r aux]

lemma resolved {j k l m r b c y z : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hb : 212 ≤ b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z < 10^21) :
    let n := 195*19^j*23^k*43^l*61^m*79^r*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ej,ek,el,em,er,ey,ez⟩ := exp_bounds hj hk hl hm hr (by omega) bc hy hz lim
  let P := 195*19^j*23^k*43^l*61^m*79^r
  let S := 336*geom 19 j*geom 23 k*geom 43 l*geom 61 m*geom 79 r
  have hp : 0 < P := by unfold P;positivity
  have bl := pow_min (p:=b) ey (by omega)
  have cl := pow_min (p:=c) ez (by omega)
  have cb := sigcop pb (by omega) j k l m r
  have cc := (sigcop pc (by omega) j k l m r).mul_left
    (((coprime_primes pb pc).mpr bc.ne).pow_left y)
  have bp := pb.pos
  have cp := pc.pos
  have q2 : P < P*b^y := lt_mul_of_one_lt_right hp (by omega)
  have q3 : P*b^y < P*b^y*c^z := lt_mul_of_one_lt_right (by positivity) (by omega)
  have dp := below hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (q2.trans q3)
  have db := below hd (dvd_mul_right _ _) q3
  have st : total P = S := sig0 _ _ _ _ _
  rw [st] at dp
  rw [addpp _ pb cb,st] at db
  obtain ⟨sp,ck⟩ : 30 < S ∧ afterA P S 211 = true := check ej ek el em er
  have sig : total (P*b^y*c^z) = S * geom b y * geom c z := by
    rw [addpp _ pc cc,addpp _ pb cb,st]
  have neq : total (P*b^y*c^z) ≠ 2*(P*b^y*c^z)+30 := by
    rw [sig]
    intro eq
    have lb := sp.trans_le (Nat.le_mul_of_pos_right _ (geom_min (p:=b) ey))
    obtain ⟨lh,bad⟩ := final_step (by omega) bc lb db ez lim eq
    have small := lt_of_le_of_lt (Nat.mul_le_mul_left (P*b^y) (bc.le.trans cl)) lim
    have no := row_step (a:=211) (by decide) (by omega) pb ey dp db small lh bad
    exact Bool.false_ne_true (no.symm.trans ck)
  have div : 195 ∣ P*b^y*c^z := by
    unfold P
    iterate 7 apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have odd : Odd (P*b^y*c^z) := by
    unfold P
    have ob := pb.odd_of_ne_two (by omega)
    have oc := pc.odd_of_ne_two (by omega)
    repeat' apply Odd.mul
    all_goals first | apply Odd.pow | skip
    all_goals first | assumption | decide
  have ds : 12 ∣ total (P*b^y*c^z) := by
    rw [sig]
    unfold S
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  obtain ⟨H,hcov,hH⟩ := covered hj hk hl hm hr hb bc pb pc hy hz lim
  have pos : 0 < P*b^y*c^z := by positivity
  have abun : 2*(P*b^y*c^z) < total (P*b^y*c^z) := abundant_iff_sum_divisors.mp w.1
  apply finish pos abun _ w
  apply small_rep div (Nat.le_of_dvd pos div) odd abun ds neq hcov
  rw [sig]
  have up := small_upper db (by omega : 211 ≤ c) ez
  unfold P at *
  omega

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro xs ys h _
  obtain ⟨h0,hy,hl⟩ := h
  obtain ⟨⟨p0,e0⟩,zs0,⟨_,ep0,_,ee0⟩,h1,rfl⟩ := List.forall₂_cons_left_iff.mp h0
  change 3 = p0 at ep0
  have he0 : 1 = e0 := ee0 rfl
  subst p0 e0
  obtain ⟨⟨p1,e1⟩,zs1,⟨_,ep1,_,ee1⟩,h2,rfl⟩ := List.forall₂_cons_left_iff.mp h1
  change 5 = p1 at ep1
  have he1 : 1 = e1 := ee1 rfl
  subst p1 e1
  obtain ⟨⟨p2,e2⟩,zs2,⟨_,ep2,le2,_⟩,h3,rfl⟩ := List.forall₂_cons_left_iff.mp h2
  change 13 = p2 at ep2
  subst p2
  obtain ⟨⟨p3,e3⟩,zs3,⟨_,ep3,le3,_⟩,h4,rfl⟩ := List.forall₂_cons_left_iff.mp h3
  change 19 = p3 at ep3
  subst p3
  obtain ⟨⟨p4,e4⟩,zs4,⟨_,ep4,le4,_⟩,h5,rfl⟩ := List.forall₂_cons_left_iff.mp h4
  change 23 = p4 at ep4
  subst p4
  obtain ⟨⟨p5,e5⟩,zs5,⟨_,ep5,le5,_⟩,h6,rfl⟩ := List.forall₂_cons_left_iff.mp h5
  change 43 = p5 at ep5
  subst p5
  obtain ⟨⟨p6,e6⟩,zs6,⟨_,ep6,le6,_⟩,h7,rfl⟩ := List.forall₂_cons_left_iff.mp h6
  change 61 = p6 at ep6
  subst p6
  obtain ⟨⟨p7,e7⟩,zs7,⟨_,ep7,le7,_⟩,h8,rfl⟩ := List.forall₂_cons_left_iff.mp h7
  change 79 = p7 at ep7
  subst p7
  cases h8
  obtain _|⟨⟨b,j⟩,ys⟩ := ys
  · simp at hl
  obtain _|⟨⟨c,k⟩,ys⟩ := ys
  · simp at hl
  have ey : ys = [] := by simpa using hl
  subst ys
  obtain ⟨hb,_,pb,_,hj,hc,_,pc,_,hk,_⟩ := hy
  change 81 ≤ b at hb
  change b+2 ≤ c at hc
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← Nat.mul_assoc]
  intro lim w hd
  change 1 ≤ j at hj
  change 1 ≤ k at hk
  have y := pow_le_pow_right₀ (by omega : 1 ≤ c) hk
  rw [pow_one] at y
  have below' (t : ℕ) (ht : 0 < t) : t < t*c^k := lt_mul_of_one_lt_right ht (by omega)
  obtain ⟨rfl,lb⟩ := begin_case le2 le3 le4 le5 le6 le7 pb hb
    (dvd_mul_right _ _) (below' _ (by positivity))
    (dvd_pow_self b (by omega : j ≠ 0)) (by positivity) hd
  exact resolved le3 le4 le5 le6 le7 lb (by omega : b < c) pb pc hj hk lim w hd
