import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 23, 31, 97

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 129. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 104 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two and three A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 128 factorial.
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

def small : List ℕ := [57, 39, 31, 23, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 175)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 176, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [85413835, 51248301, 19710885, 17082767, 13486395, 11140935, 8265855, 6570295, 4495465, 3942177, 3713645, 2755285, 2697279, 2641665, 2228187, 1653171, 1314059, 1037415, 899093, 880555, 856995, 742729, 635835, 586365, 551057, 528333, 435045, 359385, 345805, 285665, 211945, 207483, 203205, 195455, 176111, 171399, 145015, 139035, 127167, 119795, 117273, 114855, 87009, 85215, 71877, 69161, 67735, 57133, 46345, 45105, 42389, 40641, 39091, 38285, 33465, 29003, 28405, 27807, 27645, 23959, 22971, 18915, 17043, 15035, 13547, 11155, 10695, 9269, 9215, 9021, 8835, 7657, 6693, 6555, 6305, 6045, 5681, 5529, 4485, 3783, 3705, 3565, 3007, 2945, 2231, 2185, 2139, 2015, 1843, 1767, 1495, 1455, 1311, 1261, 1235, 1209, 897, 741, 713, 589, 485, 465, 437, 403, 345, 299, 291, 285, 247, 195, 155, 115, 97, 95, 93, 69, 65]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 57 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 176, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
    (lo : 31 ≤ e) (hi : e ≤ 249532544) :
    Rep ((256241505 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 249532544 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 256241505 ∧ x < 256241505 := by decide +kernel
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
  obtain ⟨s,u,v⟩ := h (H+58) e (by omega) lo hi (by omega)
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

lemma global_cover {b c d : ℕ} (hb : 129 ≤ b) (bc : b < c) (hd : 129 ≤ d)
    (lim : 256241505*b*c*d < 10^21) :
    Covers (256241505*b*c*d) (249532544*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 500000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 256241505 hb) hc)
    omega
  have cu : c ≤ 500000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 256241505 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 256241505 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 256241505 249532544 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have second := grow_factor first (show 58 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 249532544 hb) hc
  exact (grow_factor second (show 58 ≤ d by omega) (by omega)).covers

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

def band (i : ℕ) := (List.range' (129 + 256*i) 256).filter fun p => Nat.gcd p (128!) == 1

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
  let i := (a-129)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 129)/256+1)-i)).all
      (fun j => (band j).all (nextOK n s a))

def firstOK (n s a : ℕ) :=
  afterA (n*a) (s*(a+1)) a && (decide (10^21 ≤ n*a*a*a*a) ||
    afterA (n*a^2) (s*(a^2+a+1)) a) && (decide (10^21 ≤ n*a*a*a*a*a) ||
    afterA (n*a^3) (s*(a^3+a^2+a+1)) a)


end OddCover

namespace OddCover
open Nat Finset

def geom (p k : ℕ) := ∑ i ∈ range (k+1), p^i

lemma g1 (p) : geom p 1 = p+1 := by simp [geom,sum_range_succ,add_comm]
lemma g2 (p) : geom p 2 = p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma g3 (p) : geom p 3 = p^3+p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma final_step {n s b c k : ℕ} (lo : 129 ≤ b) (bc : b < c) (hs : 30 < s)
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

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) : p ∈ band ((p-129)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-129)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 129 ≤ a) (hab : a < b) (pb : b.Prime)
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
  have row := List.all_eq_true.mp ok ((b-129)/256)
    (List.mem_range'.mpr ⟨(b-129)/256-(a-129)/256,by omega,by omega⟩)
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

lemma candidate {n s a b c x y z : ℕ}
    (ha : 129 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
    (hx : x=1 ∨ x=2 ∨ x=3) (hy : y=1 ∨ y=2 ∨ y=3) (hz : z=1 ∨ z=2 ∨ z=3)
    (sp : 30 < s)
    (sa : s * geom a x < 2*(n*a^x))
    (sb : s * geom a x * geom b y < 2*(n*a^x*b^y))
    (lim : n*a^x*b^y*c^z < 10^21)
    (eqn : s*geom a x*geom b y*geom c z = 2*(n*a^x*b^y*c^z)+30) :
    firstOK n s a = false := by
  have lc : b ≤ c^z := bc.le.trans (pow_min hz (by omega))
  have ly : a ≤ b^y := ab.le.trans (pow_min hy (by omega))
  have small := lt_of_le_of_lt (Nat.mul_le_mul_left _ lc) lim
  have lb : 30 < s*geom a x*geom b y := by
    exact sp.trans_le ((Nat.le_mul_of_pos_right _ (geom_min hx)).trans
      (Nat.le_mul_of_pos_right _ (geom_min hy)))
  obtain ⟨l,t⟩ := final_step (by omega : 129 ≤ b) bc lb sb hz lim eqn
  have bad := row_step ha ab pb hy sa sb small l t
  rcases hx with rfl|rfl|rfl
  · rw [g1,pow_one] at bad
    simp [firstOK,bad]
  · have low : n*a^2*a*a < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ly) ab.le) small
    rw [sq,←Nat.mul_assoc] at low
    rw [g2] at bad
    simp [firstOK,bad];omega
  · have low : n*a^3*a*a < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ly) ab.le) small
    rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc] at low
    rw [g3] at bad
    simp [firstOK,bad];omega

end OddCover

namespace OddCover
open Nat

def success (n s l h : ℕ) :=
  ∀ a : ℕ, 129 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (128!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (128!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
  simpa [g] using qa

lemma joinSuccess {n s l h m : ℕ} (low : success n s l m) (high : success n s m h) :
    success n s l h := by
  intro a ha al au pa
  rcases lt_or_ge a m with t|t
  · exact low a ha al t pa
  · exact high a ha t au pa

lemma tailSuccess {n s l : ℕ} (h : 10^21 ≤ n*l^3) : success n s l 21000 := by
  intro a _ al _ _ lim
  exact (not_lt.mpr (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left al _))) lim).elim

def prefixes (i j k l m : ℕ) :=
  (15*13^i*19^j*23^k*31^l*97^m,24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 97 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 129 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(256241505,505774080),
  (24855425985,49065246720),
  (2410976320545,4759334092800),
  (233864703092865,461655412162560),
  (7943486655,15694801920),
  (770518205535,1522555937280),
  (74740265936895,147688086067200),
  (246248086305,486554664960),
  (23886064371585,47200767344640),
  (7633690675455,15083210419200),
  (236644410939105,467579538800640),
  (5893554615,11653877760),
  (571674797655,1130545059840),
  (55452455372535,109662989721600),
  (182700193065,361634394240),
  (17721918727305,35082226388160),
  (5663705985015,11211030405120),
  (175574885535465,347542306742400),
  (135551756145,268060262400),
  (13148520346065,26004580761600),
  (4202104440495,8318245017600),
  (407604130728015,806954646758400),
  (130265237655345,257873972428800),
  (3117690391335,6165407109120),
  (302415967959495,598107401902080),
  (96648402131385,191320289354880),
  (71706879000705,141804384583680),
  (4868588595,9634996224),
  (472253093715,934692950016),
  (45808550090355,90665314467840),
  (150926246445,298985976576),
  (14639845905165,29004690605184),
  (4678713639795,9268866367488),
  (453835223060115,899174617915392),
  (145040122833645,287335158485760),
  (111977537685,222006371328),
  (10861821155445,21536883389952),
  (3471303668235,6889135210272),
  (336716455818795,668316412694448),
  (107610413715285,213570129217536),
  (2575483366755,5106547998720),
  (249821886575235,495387263508480),
  (79839984369405,158462567585280),
  (59236117435365,117451005428736),
  (92503183305,183090216960),
  (8972808780585,17761619312640),
  (2867598682455,5681518295040),
  (278157072198135,551165249295360),
  (88895559156105,176132788715520),
  (2127573216015,4218703749120),
  (206374601953455,409257311662080),
  (65954769696465,130911650714880),
  (48934183968345,97037814988800),
  (1757560482795,3478739410944),
  (170483366831115,337473220202496),
  (54484374966645,107949632345856),
  (40423891104285,80155953927168),
  (33393649173105,66096074096640),
  (3331139565,6611189760),
  (323120537805,641352867840),
  (31342692167085,62211295641600),
  (103265326515,205153482240),
  (10016736671955,19901981180160),
  (3201225121965,6359964549120),
  (99237978780915,197159107622400),
  (76616209995,152332830720),
  (7431772369515,14777838996480),
  (2375102509845,4727078153280),
  (73628177805195,146544183152640),
  (1762172829885,3503930572800),
  (170930764498845,339917019955200),
  (54627357726435,108731345587200),
  (40529975087355,80590678640640),
  (63291651735,125943164928),
  (6139290218295,12217772132352),
  (1962041203785,3908173836672),
  (60823277317335,121157324660736),
  (1455707989905,2901940425216),
  (1202541382965,2393250693120),
  (37278782871915,74265560570880),
  (27658451808195,55144484720640),
  (22848286276335,45472093728768),
  (43304814345,85981593600),
  (4200566991465,8341091942400),
  (1342449244695,2668116326400),
  (130217576735415,258834509337600),
  (41615926585545,82714293043200),
  (996010729935,1981159219200),
  (96613040803695,192192660172800),
  (30876332627985,61477847020800),
  (22908246788505,45570244608000),
  (822791472555,1637949358080),
  (79810772837835,158897801502720),
  (25506535649205,50827616017920),
  (18924203868765,37741083125760),
  (15633037978545,31125336883200),
  (562962586485,1117796843520),
  (54607370889045,108437699911680),
  (17451840181035,34686633300480),
  (12948139489155,25755902269440),
  (10696289143215,21294029869056),
  (7318513624305,14531395092480),
  (226873922353455,450927353963520),
  (95140677115965,188908172328960)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6]) (hj : j ∈ [1, 2, 3, 4, 5]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3, 4])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6], ∀ j ∈ [1, 2, 3, 4, 5], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3, 4],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 129 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 129 21000

end OddCover

namespace OddCover
open Nat ArithmeticFunction
lemma below {m n : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient) (dv : m ∣ n) (lt : m < n) :
    total m < 2*m := by
  have h := hd m (mem_properDivisors.mpr ⟨dv,lt⟩)
  unfold Deficient at h
  unfold total
  rw [sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma addpp {p n : ℕ} (i : ℕ) (hp : p.Prime) (h : Coprime n p) :
    total (n*p^i) = total n * geom p i := by
  unfold total geom
  rw [←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (h.pow_right i),
    sigma_one_apply, sigma_one_apply_prime_pow hp]

lemma sig0 (i j k l m : ℕ) :
    total (15*13^i*19^j*23^k*31^l*97^m) = 24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 97 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 23 by decide).mul_left ((show Coprime 13 23 by decide).pow_left i)).mul_left ((show Coprime 19 23 by decide).pow_left j))
  have h3 := ((((show Coprime 15 31 by decide).mul_left ((show Coprime 13 31 by decide).pow_left i)).mul_left ((show Coprime 19 31 by decide).pow_left j)).mul_left ((show Coprime 23 31 by decide).pow_left k))
  have h4 := (((((show Coprime 15 97 by decide).mul_left ((show Coprime 13 97 by decide).pow_left i)).mul_left ((show Coprime 19 97 by decide).pow_left j)).mul_left ((show Coprime 23 97 by decide).pow_left k)).mul_left ((show Coprime 31 97 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 129 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*23^k*31^l*97^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 129 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6] ∧ j ∈ [1, 2, 3, 4, 5] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3, 4] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3) ∧ (y=1 ∨ y=2 ∨ y=3) ∧ (z=1 ∨ z=2 ∨ z=3) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 23^k) (hv : v ≤ 31^l) (hw : w ≤ 97^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      15*o*d*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 ho) hd) hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have o := lower (by decide : 0 < 13) hi
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 23) hk
  have v := lower (by decide : 0 < 31) hl
  have w := lower (by decide : 0 < 97) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 129 ≤ t) (he : 4 ≤ i) : 129^4 ≤ t^i :=
    (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) he)
  have upi : i < 7 := by
    by_contra! he
    have t := bd (Nat.pow_le_pow_right (by decide : 0 < 13) he) d u v w p q r
    norm_num at t
  have upj : j < 6 := by
    by_contra! he
    have t := bd o (Nat.pow_le_pow_right (by decide : 0 < 19) he) u v w p q r
    norm_num at t
  have upk : k < 6 := by
    by_contra! he
    have t := bd o d (Nat.pow_le_pow_right (by decide : 0 < 23) he) v w p q r
    norm_num at t
  have upl : l < 6 := by
    by_contra! he
    have t := bd o d u (Nat.pow_le_pow_right (by decide : 0 < 31) he) w p q r
    norm_num at t
  have upm : m < 5 := by
    by_contra! he
    have t := bd o d u v (Nat.pow_le_pow_right (by decide : 0 < 97) he) p q r
    norm_num at t
  have upx : x < 4 := by
    by_contra! he
    have t := bd o d u v w (p4 ha he) q r
    norm_num at t
  have upy : y < 4 := by
    by_contra! he
    have t := bd o d u v w p (p4 hb he) r
    norm_num at t
  have upz : z < 4 := by
    by_contra! he
    have t := bd o d u v w p q (p4 hc he)
    norm_num at t
  have ua : a < 21000 := by
    by_contra! he
    have t := bd o d u v w (he.trans (lower (by omega) hx)) ((he.trans hab.le).trans (lower (by omega) hy)) ((he.trans (hab.trans hbc).le).trans (lower (by omega) hz))
    norm_num at t
  simp only [List.mem_cons,List.not_mem_nil]
  omega

lemma feasible {n s a : ℕ} (ha : 129 ≤ a) (h : s < 2*n)
    (d : s*(a+1) < 2*(n*a)) (l : n*a^3 < 10^21) : admissible n s := by
  have t : s < (2*n-s)*a := by
    have q := congrArg (fun x => x*a) (Nat.sub_add_cancel h.le)
    linarith
  have u : s / (2*n-s) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm])
  exact ⟨h,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le ha u) _)) l⟩

end OddCover

namespace OddCover
open Nat

lemma covered {i j k l m a b c x y z : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 129 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*23^(k-1)*31^(l-1)*97^(m-1)*b^(y-1)*c^(z-1)
  have dp : 129 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z = 256241505*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 129 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3) :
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

lemma resolved (cert : Certified) {i j k l m a b c x y z : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 129 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*23^k*31^l*97^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*23^k*31^l*97^m
  let S := 24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 97 m
  have hp : 0 < P := by unfold P;positivity
  have al := pow_min (p:=a) ex (by omega)
  have bl := pow_min (p:=b) ey (by omega)
  have cl := pow_min (p:=c) ez (by omega)
  have ca := sigcop pa (by omega) i j k l m
  have cb := (sigcop pb (by omega) i j k l m).mul_left (((coprime_primes pa pb).mpr ab.ne).pow_left x)
  have cc := ((sigcop pc (by omega) i j k l m).mul_left
    (((coprime_primes pa pc).mpr (ab.trans bc).ne).pow_left x)).mul_left
    (((coprime_primes pb pc).mpr bc.ne).pow_left y)
  have bp := pb.pos
  have cp := pc.pos
  have q1 : P < P*a^x := lt_mul_of_one_lt_right hp (by omega)
  have q2 : P*a^x < P*a^x*b^y := lt_mul_of_one_lt_right (by positivity) (by omega)
  have q3 : P*a^x*b^y < P*a^x*b^y*c^z := lt_mul_of_one_lt_right (by positivity) (by omega)
  have dp := below hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (q1.trans (q2.trans q3))
  have da := below hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (q2.trans q3)
  have db := below hd (dvd_mul_right _ _) q3
  have ua := below hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.mul_dvd_mul_left _ (dvd_pow_self a (by omega))) _) _)
    ((Nat.mul_le_mul_left P al).trans_lt (q2.trans q3))
  have st : total P = S := sig0 _ _ _ _ _
  rw [st] at dp
  rw [more pa ca,st] at ua
  rw [addpp _ pa ca,st] at da
  rw [addpp _ pb cb,addpp _ pa ca,st] at db
  have pl : P*a^3 < 10^21 := by
    rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ al)
      (ab.le.trans bl)) ((ab.trans bc).le.trans cl)) lim
  have hq := include_choice ei ej ek el em (feasible ha dp ua pl)
  have ck : firstOK P S a = true := cert _ hq a ha ha au pa pl
  have sp : 30 < S := by
    change (30 : ℕ) < (prefixes i j k l m).2
    exact (show ∀ q ∈ choices, 30 < q.2 by decide) _ hq
  have sig : total (P*a^x*b^y*c^z) = S * geom a x * geom b y * geom c z := by
    rw [addpp _ pc cc,addpp _ pb cb,addpp _ pa ca,st]
  have neq : total (P*a^x*b^y*c^z) ≠ 2*(P*a^x*b^y*c^z)+30 := by
    rw [sig]
    intro eq
    have bad := candidate ha ab bc pb ex ey ez sp da db lim eq
    exact Bool.false_ne_true (bad.symm.trans ck)
  have div : 195 ∣ P*a^x*b^y*c^z := by
    unfold P
    iterate 7 apply dvd_mul_of_dvd_left
    rw [show 195 = 15*13^1 by decide]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hi)
  have odd : Odd (P*a^x*b^y*c^z) := by
    unfold P
    have oa := pa.odd_of_ne_two (by omega)
    have ob := pb.odd_of_ne_two (by omega)
    have oc := pc.odd_of_ne_two (by omega)
    repeat' apply Odd.mul
    all_goals first | apply Odd.pow | skip
    all_goals first | assumption | decide
  have ds : 12 ∣ total (P*a^x*b^y*c^z) := by
    rw [sig]
    unfold S
    iterate 8 apply dvd_mul_of_dvd_left
    decide
  obtain ⟨H,hcov,hH⟩ := covered hi hj hk hl hm ha ab bc pb pc hx hy hz lim
  have pos : 0 < P*a^x*b^y*c^z := by positivity
  have abun : 2*(P*a^x*b^y*c^z) < total (P*a^x*b^y*c^z) := abundant_iff_sum_divisors.mp w.1
  apply finish pos abun _ w
  apply small_rep div (Nat.le_of_dvd pos div) odd abun ds neq hcov
  rw [sig]
  have up := small_upper db (ha.trans (ab.trans bc).le) ez
  unfold P at *
  omega

end OddCover

namespace OddCover

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_129 : trial 256241505 505774080 129 3931 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3931 : trial 256241505 505774080 3931 7741 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7741 : trial 256241505 505774080 7741 11549 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11549 : trial 256241505 505774080 11549 15359 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_15359 : trial 256241505 505774080 15359 15749 = true := by decide +kernel

lemma row0 : success 256241505 505774080 129 21000 :=
  joinSuccess (certify part0_129) (joinSuccess (certify part0_3931) (joinSuccess (certify part0_7741) (joinSuccess (certify part0_11549) (joinSuccess (certify part0_15359) (tailSuccess (l:=15749) (by decide))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_129 : trial 24855425985 49065246720 129 3433 = true := by decide +kernel

lemma row1 : success 24855425985 49065246720 129 21000 :=
  joinSuccess (certify part1_129) (tailSuccess (l:=3433) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_129 : trial 2410976320545 4759334092800 129 751 = true := by decide +kernel

lemma row2 : success 2410976320545 4759334092800 129 21000 :=
  joinSuccess (certify part2_129) (tailSuccess (l:=751) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_129 : trial 233864703092865 461655412162560 129 163 = true := by decide +kernel

lemma row3 : success 233864703092865 461655412162560 129 21000 :=
  joinSuccess (certify part3_129) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_129 : trial 7943486655 15694801920 129 3931 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_3931 : trial 7943486655 15694801920 3931 5021 = true := by decide +kernel

lemma row4 : success 7943486655 15694801920 129 21000 :=
  joinSuccess (certify part4_129) (joinSuccess (certify part4_3931) (tailSuccess (l:=5021) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_129 : trial 770518205535 1522555937280 129 1091 = true := by decide +kernel

lemma row5 : success 770518205535 1522555937280 129 21000 :=
  joinSuccess (certify part5_129) (tailSuccess (l:=1091) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_129 : trial 74740265936895 147688086067200 129 239 = true := by decide +kernel

lemma row6 : success 74740265936895 147688086067200 129 21000 :=
  joinSuccess (certify part6_129) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_129 : trial 246248086305 486554664960 129 1597 = true := by decide +kernel

lemma row7 : success 246248086305 486554664960 129 21000 :=
  joinSuccess (certify part7_129) (tailSuccess (l:=1597) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_129 : trial 23886064371585 47200767344640 129 349 = true := by decide +kernel

lemma row8 : success 23886064371585 47200767344640 129 21000 :=
  joinSuccess (certify part8_129) (tailSuccess (l:=349) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_129 : trial 7633690675455 15083210419200 129 509 = true := by decide +kernel

lemma row9 : success 7633690675455 15083210419200 129 21000 :=
  joinSuccess (certify part9_129) (tailSuccess (l:=509) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_129 : trial 236644410939105 467579538800640 129 163 = true := by decide +kernel

lemma row10 : success 236644410939105 467579538800640 129 21000 :=
  joinSuccess (certify part10_129) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_129 : trial 5893554615 11653877760 129 3931 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_3931 : trial 5893554615 11653877760 3931 5557 = true := by decide +kernel

lemma row11 : success 5893554615 11653877760 129 21000 :=
  joinSuccess (certify part11_129) (joinSuccess (certify part11_3931) (tailSuccess (l:=5557) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_129 : trial 571674797655 1130545059840 129 1213 = true := by decide +kernel

lemma row12 : success 571674797655 1130545059840 129 21000 :=
  joinSuccess (certify part12_129) (tailSuccess (l:=1213) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_129 : trial 55452455372535 109662989721600 129 263 = true := by decide +kernel

lemma row13 : success 55452455372535 109662989721600 129 21000 :=
  joinSuccess (certify part13_129) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_129 : trial 182700193065 361634394240 129 1777 = true := by decide +kernel

lemma row14 : success 182700193065 361634394240 129 21000 :=
  joinSuccess (certify part14_129) (tailSuccess (l:=1777) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_129 : trial 17721918727305 35082226388160 129 389 = true := by decide +kernel

lemma row15 : success 17721918727305 35082226388160 129 21000 :=
  joinSuccess (certify part15_129) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_129 : trial 5663705985015 11211030405120 129 563 = true := by decide +kernel

lemma row16 : success 5663705985015 11211030405120 129 21000 :=
  joinSuccess (certify part16_129) (tailSuccess (l:=563) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_129 : trial 175574885535465 347542306742400 129 179 = true := by decide +kernel

lemma row17 : success 175574885535465 347542306742400 129 21000 :=
  joinSuccess (certify part17_129) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_129 : trial 135551756145 268060262400 129 1949 = true := by decide +kernel

lemma row18 : success 135551756145 268060262400 129 21000 :=
  joinSuccess (certify part18_129) (tailSuccess (l:=1949) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_129 : trial 13148520346065 26004580761600 129 431 = true := by decide +kernel

lemma row19 : success 13148520346065 26004580761600 129 21000 :=
  joinSuccess (certify part19_129) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_129 : trial 4202104440495 8318245017600 129 631 = true := by decide +kernel

lemma row20 : success 4202104440495 8318245017600 129 21000 :=
  joinSuccess (certify part20_129) (tailSuccess (l:=631) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_129 : trial 407604130728015 806954646758400 129 137 = true := by decide +kernel

lemma row21 : success 407604130728015 806954646758400 129 21000 :=
  joinSuccess (certify part21_129) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_129 : trial 130265237655345 257873972428800 129 199 = true := by decide +kernel

lemma row22 : success 130265237655345 257873972428800 129 21000 :=
  joinSuccess (certify part22_129) (tailSuccess (l:=199) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_129 : trial 3117690391335 6165407109120 129 691 = true := by decide +kernel

lemma row23 : success 3117690391335 6165407109120 129 21000 :=
  joinSuccess (certify part23_129) (tailSuccess (l:=691) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_129 : trial 302415967959495 598107401902080 129 149 = true := by decide +kernel

lemma row24 : success 302415967959495 598107401902080 129 21000 :=
  joinSuccess (certify part24_129) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_129 : trial 96648402131385 191320289354880 129 223 = true := by decide +kernel

lemma row25 : success 96648402131385 191320289354880 129 21000 :=
  joinSuccess (certify part25_129) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_129 : trial 71706879000705 141804384583680 129 241 = true := by decide +kernel

lemma row26 : success 71706879000705 141804384583680 129 21000 :=
  joinSuccess (certify part26_129) (tailSuccess (l:=241) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_129 : trial 4868588595 9634996224 129 3931 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_3931 : trial 4868588595 9634996224 3931 5903 = true := by decide +kernel

lemma row27 : success 4868588595 9634996224 129 21000 :=
  joinSuccess (certify part27_129) (joinSuccess (certify part27_3931) (tailSuccess (l:=5903) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_129 : trial 472253093715 934692950016 129 1289 = true := by decide +kernel

lemma row28 : success 472253093715 934692950016 129 21000 :=
  joinSuccess (certify part28_129) (tailSuccess (l:=1289) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_129 : trial 45808550090355 90665314467840 129 281 = true := by decide +kernel

lemma row29 : success 45808550090355 90665314467840 129 21000 :=
  joinSuccess (certify part29_129) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_129 : trial 150926246445 298985976576 129 1879 = true := by decide +kernel

lemma row30 : success 150926246445 298985976576 129 21000 :=
  joinSuccess (certify part30_129) (tailSuccess (l:=1879) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_129 : trial 14639845905165 29004690605184 129 409 = true := by decide +kernel

lemma row31 : success 14639845905165 29004690605184 129 21000 :=
  joinSuccess (certify part31_129) (tailSuccess (l:=409) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_129 : trial 4678713639795 9268866367488 129 599 = true := by decide +kernel

lemma row32 : success 4678713639795 9268866367488 129 21000 :=
  joinSuccess (certify part32_129) (tailSuccess (l:=599) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_129 : trial 453835223060115 899174617915392 129 131 = true := by decide +kernel

lemma row33 : success 453835223060115 899174617915392 129 21000 :=
  joinSuccess (certify part33_129) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_129 : trial 145040122833645 287335158485760 129 191 = true := by decide +kernel

lemma row34 : success 145040122833645 287335158485760 129 21000 :=
  joinSuccess (certify part34_129) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_129 : trial 111977537685 222006371328 129 2081 = true := by decide +kernel

lemma row35 : success 111977537685 222006371328 129 21000 :=
  joinSuccess (certify part35_129) (tailSuccess (l:=2081) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_129 : trial 10861821155445 21536883389952 129 457 = true := by decide +kernel

lemma row36 : success 10861821155445 21536883389952 129 21000 :=
  joinSuccess (certify part36_129) (tailSuccess (l:=457) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_129 : trial 3471303668235 6889135210272 129 661 = true := by decide +kernel

lemma row37 : success 3471303668235 6889135210272 129 21000 :=
  joinSuccess (certify part37_129) (tailSuccess (l:=661) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_129 : trial 336716455818795 668316412694448 129 149 = true := by decide +kernel

lemma row38 : success 336716455818795 668316412694448 129 21000 :=
  joinSuccess (certify part38_129) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_129 : trial 107610413715285 213570129217536 129 211 = true := by decide +kernel

lemma row39 : success 107610413715285 213570129217536 129 21000 :=
  joinSuccess (certify part39_129) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_129 : trial 2575483366755 5106547998720 129 733 = true := by decide +kernel

lemma row40 : success 2575483366755 5106547998720 129 21000 :=
  joinSuccess (certify part40_129) (tailSuccess (l:=733) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_129 : trial 249821886575235 495387263508480 129 163 = true := by decide +kernel

lemma row41 : success 249821886575235 495387263508480 129 21000 :=
  joinSuccess (certify part41_129) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_129 : trial 79839984369405 158462567585280 129 233 = true := by decide +kernel

lemma row42 : success 79839984369405 158462567585280 129 21000 :=
  joinSuccess (certify part42_129) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_129 : trial 59236117435365 117451005428736 129 257 = true := by decide +kernel

lemma row43 : success 59236117435365 117451005428736 129 21000 :=
  joinSuccess (certify part43_129) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_129 : trial 92503183305 183090216960 129 2213 = true := by decide +kernel

lemma row44 : success 92503183305 183090216960 129 21000 :=
  joinSuccess (certify part44_129) (tailSuccess (l:=2213) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_129 : trial 8972808780585 17761619312640 129 487 = true := by decide +kernel

lemma row45 : success 8972808780585 17761619312640 129 21000 :=
  joinSuccess (certify part45_129) (tailSuccess (l:=487) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_129 : trial 2867598682455 5681518295040 129 709 = true := by decide +kernel

lemma row46 : success 2867598682455 5681518295040 129 21000 :=
  joinSuccess (certify part46_129) (tailSuccess (l:=709) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_129 : trial 278157072198135 551165249295360 129 157 = true := by decide +kernel

lemma row47 : success 278157072198135 551165249295360 129 21000 :=
  joinSuccess (certify part47_129) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_129 : trial 88895559156105 176132788715520 129 227 = true := by decide +kernel

lemma row48 : success 88895559156105 176132788715520 129 21000 :=
  joinSuccess (certify part48_129) (tailSuccess (l:=227) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_129 : trial 2127573216015 4218703749120 129 787 = true := by decide +kernel

lemma row49 : success 2127573216015 4218703749120 129 21000 :=
  joinSuccess (certify part49_129) (tailSuccess (l:=787) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_129 : trial 206374601953455 409257311662080 129 173 = true := by decide +kernel

lemma row50 : success 206374601953455 409257311662080 129 21000 :=
  joinSuccess (certify part50_129) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_129 : trial 65954769696465 130911650714880 129 251 = true := by decide +kernel

lemma row51 : success 65954769696465 130911650714880 129 21000 :=
  joinSuccess (certify part51_129) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_129 : trial 48934183968345 97037814988800 129 277 = true := by decide +kernel

lemma row52 : success 48934183968345 97037814988800 129 21000 :=
  joinSuccess (certify part52_129) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_129 : trial 1757560482795 3478739410944 129 829 = true := by decide +kernel

lemma row53 : success 1757560482795 3478739410944 129 21000 :=
  joinSuccess (certify part53_129) (tailSuccess (l:=829) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_129 : trial 170483366831115 337473220202496 129 181 = true := by decide +kernel

lemma row54 : success 170483366831115 337473220202496 129 21000 :=
  joinSuccess (certify part54_129) (tailSuccess (l:=181) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_129 : trial 54484374966645 107949632345856 129 269 = true := by decide +kernel

lemma row55 : success 54484374966645 107949632345856 129 21000 :=
  joinSuccess (certify part55_129) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_129 : trial 40423891104285 80155953927168 129 293 = true := by decide +kernel

lemma row56 : success 40423891104285 80155953927168 129 21000 :=
  joinSuccess (certify part56_129) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_129 : trial 33393649173105 66096074096640 129 311 = true := by decide +kernel

lemma row57 : success 33393649173105 66096074096640 129 21000 :=
  joinSuccess (certify part57_129) (tailSuccess (l:=311) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_129 : trial 3331139565 6611189760 129 3931 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_3931 : trial 3331139565 6611189760 3931 6701 = true := by decide +kernel

lemma row58 : success 3331139565 6611189760 129 21000 :=
  joinSuccess (certify part58_129) (joinSuccess (certify part58_3931) (tailSuccess (l:=6701) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_129 : trial 323120537805 641352867840 129 1459 = true := by decide +kernel

lemma row59 : success 323120537805 641352867840 129 21000 :=
  joinSuccess (certify part59_129) (tailSuccess (l:=1459) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_129 : trial 31342692167085 62211295641600 129 331 = true := by decide +kernel

lemma row60 : success 31342692167085 62211295641600 129 21000 :=
  joinSuccess (certify part60_129) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_129 : trial 103265326515 205153482240 129 2137 = true := by decide +kernel

lemma row61 : success 103265326515 205153482240 129 21000 :=
  joinSuccess (certify part61_129) (tailSuccess (l:=2137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_129 : trial 10016736671955 19901981180160 129 467 = true := by decide +kernel

lemma row62 : success 10016736671955 19901981180160 129 21000 :=
  joinSuccess (certify part62_129) (tailSuccess (l:=467) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_129 : trial 3201225121965 6359964549120 129 683 = true := by decide +kernel

lemma row63 : success 3201225121965 6359964549120 129 21000 :=
  joinSuccess (certify part63_129) (tailSuccess (l:=683) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_129 : trial 99237978780915 197159107622400 129 223 = true := by decide +kernel

lemma row64 : success 99237978780915 197159107622400 129 21000 :=
  joinSuccess (certify part64_129) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_129 : trial 76616209995 152332830720 129 2357 = true := by decide +kernel

lemma row65 : success 76616209995 152332830720 129 21000 :=
  joinSuccess (certify part65_129) (tailSuccess (l:=2357) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_129 : trial 7431772369515 14777838996480 129 521 = true := by decide +kernel

lemma row66 : success 7431772369515 14777838996480 129 21000 :=
  joinSuccess (certify part66_129) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_129 : trial 2375102509845 4727078153280 129 751 = true := by decide +kernel

lemma row67 : success 2375102509845 4727078153280 129 21000 :=
  joinSuccess (certify part67_129) (tailSuccess (l:=751) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_129 : trial 73628177805195 146544183152640 129 239 = true := by decide +kernel

lemma row68 : success 73628177805195 146544183152640 129 21000 :=
  joinSuccess (certify part68_129) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_129 : trial 1762172829885 3503930572800 129 829 = true := by decide +kernel

lemma row69 : success 1762172829885 3503930572800 129 21000 :=
  joinSuccess (certify part69_129) (tailSuccess (l:=829) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_129 : trial 170930764498845 339917019955200 129 181 = true := by decide +kernel

lemma row70 : success 170930764498845 339917019955200 129 21000 :=
  joinSuccess (certify part70_129) (tailSuccess (l:=181) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_129 : trial 54627357726435 108731345587200 129 269 = true := by decide +kernel

lemma row71 : success 54627357726435 108731345587200 129 21000 :=
  joinSuccess (certify part71_129) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_129 : trial 40529975087355 80590678640640 129 293 = true := by decide +kernel

lemma row72 : success 40529975087355 80590678640640 129 21000 :=
  joinSuccess (certify part72_129) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_129 : trial 63291651735 125943164928 129 2521 = true := by decide +kernel

lemma row73 : success 63291651735 125943164928 129 21000 :=
  joinSuccess (certify part73_129) (tailSuccess (l:=2521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_129 : trial 6139290218295 12217772132352 129 547 = true := by decide +kernel

lemma row74 : success 6139290218295 12217772132352 129 21000 :=
  joinSuccess (certify part74_129) (tailSuccess (l:=547) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_129 : trial 1962041203785 3908173836672 129 809 = true := by decide +kernel

lemma row75 : success 1962041203785 3908173836672 129 21000 :=
  joinSuccess (certify part75_129) (tailSuccess (l:=809) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_129 : trial 60823277317335 121157324660736 129 257 = true := by decide +kernel

lemma row76 : success 60823277317335 121157324660736 129 21000 :=
  joinSuccess (certify part76_129) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_129 : trial 1455707989905 2901940425216 129 883 = true := by decide +kernel

lemma row77 : success 1455707989905 2901940425216 129 21000 :=
  joinSuccess (certify part77_129) (tailSuccess (l:=883) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_129 : trial 1202541382965 2393250693120 129 941 = true := by decide +kernel

lemma row78 : success 1202541382965 2393250693120 129 21000 :=
  joinSuccess (certify part78_129) (tailSuccess (l:=941) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_129 : trial 37278782871915 74265560570880 129 307 = true := by decide +kernel

lemma row79 : success 37278782871915 74265560570880 129 21000 :=
  joinSuccess (certify part79_129) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_129 : trial 27658451808195 55144484720640 129 331 = true := by decide +kernel

lemma row80 : success 27658451808195 55144484720640 129 21000 :=
  joinSuccess (certify part80_129) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_129 : trial 22848286276335 45472093728768 129 353 = true := by decide +kernel

lemma row81 : success 22848286276335 45472093728768 129 21000 :=
  joinSuccess (certify part81_129) (tailSuccess (l:=353) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_129 : trial 43304814345 85981593600 129 2851 = true := by decide +kernel

lemma row82 : success 43304814345 85981593600 129 21000 :=
  joinSuccess (certify part82_129) (tailSuccess (l:=2851) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_129 : trial 4200566991465 8341091942400 129 631 = true := by decide +kernel

lemma row83 : success 4200566991465 8341091942400 129 21000 :=
  joinSuccess (certify part83_129) (tailSuccess (l:=631) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_129 : trial 1342449244695 2668116326400 129 907 = true := by decide +kernel

lemma row84 : success 1342449244695 2668116326400 129 21000 :=
  joinSuccess (certify part84_129) (tailSuccess (l:=907) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_129 : trial 130217576735415 258834509337600 129 199 = true := by decide +kernel

lemma row85 : success 130217576735415 258834509337600 129 21000 :=
  joinSuccess (certify part85_129) (tailSuccess (l:=199) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_129 : trial 41615926585545 82714293043200 129 293 = true := by decide +kernel

lemma row86 : success 41615926585545 82714293043200 129 21000 :=
  joinSuccess (certify part86_129) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_129 : trial 996010729935 1981159219200 129 1009 = true := by decide +kernel

lemma row87 : success 996010729935 1981159219200 129 21000 :=
  joinSuccess (certify part87_129) (tailSuccess (l:=1009) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_129 : trial 96613040803695 192192660172800 129 223 = true := by decide +kernel

lemma row88 : success 96613040803695 192192660172800 129 21000 :=
  joinSuccess (certify part88_129) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_129 : trial 30876332627985 61477847020800 129 331 = true := by decide +kernel

lemma row89 : success 30876332627985 61477847020800 129 21000 :=
  joinSuccess (certify part89_129) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_129 : trial 22908246788505 45570244608000 129 353 = true := by decide +kernel

lemma row90 : success 22908246788505 45570244608000 129 21000 :=
  joinSuccess (certify part90_129) (tailSuccess (l:=353) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_129 : trial 822791472555 1637949358080 129 1069 = true := by decide +kernel

lemma row91 : success 822791472555 1637949358080 129 21000 :=
  joinSuccess (certify part91_129) (tailSuccess (l:=1069) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_129 : trial 79810772837835 158897801502720 129 233 = true := by decide +kernel

lemma row92 : success 79810772837835 158897801502720 129 21000 :=
  joinSuccess (certify part92_129) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_129 : trial 25506535649205 50827616017920 129 347 = true := by decide +kernel

lemma row93 : success 25506535649205 50827616017920 129 21000 :=
  joinSuccess (certify part93_129) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_129 : trial 18924203868765 37741083125760 129 379 = true := by decide +kernel

lemma row94 : success 18924203868765 37741083125760 129 21000 :=
  joinSuccess (certify part94_129) (tailSuccess (l:=379) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_129 : trial 15633037978545 31125336883200 129 401 = true := by decide +kernel

lemma row95 : success 15633037978545 31125336883200 129 21000 :=
  joinSuccess (certify part95_129) (tailSuccess (l:=401) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_129 : trial 562962586485 1117796843520 129 1213 = true := by decide +kernel

lemma row96 : success 562962586485 1117796843520 129 21000 :=
  joinSuccess (certify part96_129) (tailSuccess (l:=1213) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_129 : trial 54607370889045 108437699911680 129 269 = true := by decide +kernel

lemma row97 : success 54607370889045 108437699911680 129 21000 :=
  joinSuccess (certify part97_129) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_129 : trial 17451840181035 34686633300480 129 389 = true := by decide +kernel

lemma row98 : success 17451840181035 34686633300480 129 21000 :=
  joinSuccess (certify part98_129) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_129 : trial 12948139489155 25755902269440 129 431 = true := by decide +kernel

lemma row99 : success 12948139489155 25755902269440 129 21000 :=
  joinSuccess (certify part99_129) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_129 : trial 10696289143215 21294029869056 129 457 = true := by decide +kernel

lemma row100 : success 10696289143215 21294029869056 129 21000 :=
  joinSuccess (certify part100_129) (tailSuccess (l:=457) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part101_129 : trial 7318513624305 14531395092480 129 521 = true := by decide +kernel

lemma row101 : success 7318513624305 14531395092480 129 21000 :=
  joinSuccess (certify part101_129) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part102_129 : trial 226873922353455 450927353963520 129 167 = true := by decide +kernel

lemma row102 : success 226873922353455 450927353963520 129 21000 :=
  joinSuccess (certify part102_129) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part103_129 : trial 95140677115965 188908172328960 129 223 = true := by decide +kernel

lemma row103 : success 95140677115965 188908172328960 129 21000 :=
  joinSuccess (certify part103_129) (tailSuccess (l:=223) (by decide))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  change 31 = p5 at ep5
  subst p5
  obtain ⟨⟨p6,e6⟩,zs6,⟨_,ep6,le6,_⟩,h7,rfl⟩ := List.forall₂_cons_left_iff.mp h6
  change 97 = p6 at ep6
  subst p6
  cases h7
  obtain _|⟨⟨a,i⟩,ys⟩ := ys
  · simp at hl
  obtain _|⟨⟨b,j⟩,ys⟩ := ys
  · simp at hl
  obtain _|⟨⟨c,k⟩,ys⟩ := ys
  · simp at hl
  have ey : ys = [] := by simpa using hl
  subst ys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,_⟩ := hy
  change 129 ≤ a at ha
  change a+2 ≤ b at hb
  change b+2 ≤ c at hc
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← Nat.mul_assoc]
  intro lim w hd
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  change 1 ≤ k at hk
  exact resolved certified le2 le3 le4 le5 le6 ha (by omega : a < b) (by omega : b < c)
    pa pb pc hi hj hk lim w hd
