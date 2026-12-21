import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 23, 31, 53

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
prime 43 and 47 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

Deficiency forces a single factor of 13. For the product B of the seven
primes, B*a must be deficient where a is the eighth prime. Thus a ≥ 211.
Size and deficiency allow 25 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two and three A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 210 factorial.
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

def small : List ℕ := [53,39,31,23,19,15,13,5,3,1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 171)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 172, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [46669415, 28001649, 10769865, 9333883, 7368855, 6087315, 4516395, 3589955, 2641665, 2456285, 2153973, 2029105, 1505465, 1473771, 1217463, 903279, 880555, 717991, 566835, 528333, 491257, 468255, 405821, 347415, 320385, 301093, 237705, 203205, 196365, 188945, 176111, 156085, 139035, 115805, 114855, 113367, 106795, 93651, 85215, 79235, 69483, 67735, 65455, 64077, 47541, 46345, 40641, 39273, 38285, 37789, 31217, 28405, 27807, 24645, 23161, 22971, 21359, 18285, 17043, 15847, 15105, 13547, 13091, 10695, 10335, 9269, 8835, 8215, 7657, 6555, 6095, 6045, 5681, 5035, 4929, 4485, 3705, 3657, 3565, 3445, 3021, 2945, 2185, 2139, 2067, 2015, 1767, 1643, 1495, 1311, 1235, 1219, 1209, 1007, 897, 795, 741, 713, 689, 589, 465, 437, 403, 345, 299, 285, 265, 247, 195, 159, 155, 115, 95, 93, 69, 65, 57]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma initial : Covers 140008245 138683564 := by
  intro e h k
  obtain ⟨t,s,r⟩ := grow_ok big 138683564 (by decide +kernel) (by decide +kernel) e h k
  have check : ∀ x ∈ big ++ small, x ∣ 140008245 ∧ x < 140008245 := by decide +kernel
  exact ⟨t, fun x hx => mem_properDivisors.mpr (check x (List.mem_toFinset.mp (s hx))), r⟩

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 53 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 172, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
lemma initial_low {e d : ℕ} (hd : 53 < d) (he : e ≤ d+30)
    (lo : 31 ≤ e) (hi : e ≤ 138683564) :
    Rep ((140008245 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 138683564 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 140008245 ∧ x < 140008245 := by decide +kernel
  refine ⟨t,?_,r⟩
  intro x hx
  obtain ⟨u,v⟩ := Finset.mem_filter.mp (s hx)
  exact Finset.mem_filter.mpr ⟨mem_properDivisors.mpr (check x (List.mem_toFinset.mp u)),v⟩

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

/-- A whole interval with control over the sizes of the summands. -/
def Strong (n H : ℕ) : Prop :=
  ∀ d e : ℕ, 54 ≤ d → 31 ≤ e → e ≤ H → e ≤ d+30 →
    Rep (n.properDivisors.filter (· < d)) e

lemma Strong.covers {n H : ℕ} (h : Strong n H) : Covers n H := by
  intro e lo hi
  obtain ⟨s,u,v⟩ := h (H+54) e (by omega) lo hi (by omega)
  exact ⟨s,u.trans (filter_subset _ _),v⟩

lemma grow_factor {n H m : ℕ} (h : Strong n H) (hm : 54 ≤ m) (mh : 31*m+31 ≤ H) :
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

lemma global_cover {b c d : ℕ} (hb : 211 ≤ b) (bc : b < c) (hd : 211 ≤ d)
    (lim : 140008245*b*c*d < 10^21) :
    Covers (140008245*b*c*d) (138683564*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 161000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 140008245 hb) hc)
    omega
  have cu : c ≤ 161000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 140008245 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 140008245 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 140008245 138683564 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 54 ≤ b by omega) (by omega)
  have second := grow_factor first (show 54 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 138683564 hb) hc
  exact (grow_factor second (show 54 ≤ d by omega) (by omega)).covers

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

lemma candidate {n s a b c x y z : ℕ}
    (ha : 211 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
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
  obtain ⟨l,t⟩ := final_step (by omega : 211 ≤ b) bc lb sb hz lim eqn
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
  ∀ a : ℕ, 211 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (210!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (210!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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

def prefixes (j k l m : ℕ) :=
  (195*19^j*23^k*31^l*53^m,336*geom 19 j*geom 23 k*geom 31 l*geom 53 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 211 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover

def choices : List (ℕ × ℕ) := [(140008245,278691840),
  (7420436985,14775828480),
  (393283160205,783124070400),
  (20844007490865,41505580892160),
  (4340255595,8648156160),
  (230033546535,458512427520),
  (12191777966355,24301318809600),
  (134547923445,268101550080),
  (7131039942585,14214346997760),
  (4170985626795,8311156761600),
  (3220189635,6421524480),
  (170670050655,340459714560),
  (9045512684715,18044483788800),
  (99825878685,199267931520),
  (3094602239235,6177506549760),
  (74064361605,147706675200),
  (3925411165065,7831189094400),
  (2295995209755,4583522764800),
  (1703480316915,3397265141760),
  (2660156655,5309079552),
  (140988302715,281479532544),
  (82464856305,164747374848),
  (50542976445,100886446080),
  (2678777751585,5348849909760),
  (960316552455,1916856410112)]

lemma include_choice {j k l m : ℕ} (hj : j ∈ [1,2,3,4,5]) (hk : k ∈ [1,2,3,4,5]) (hl : l ∈ [1,2,3,4,5]) (hm : m ∈ [1,2,3,4,5])
    (h : admissible (prefixes j k l m).1 (prefixes j k l m).2) : prefixes j k l m ∈ choices := by
  have t : ∀ r ∈ [1,2,3,4,5], ∀ u ∈ [1,2,3,4,5], ∀ v ∈ [1,2,3,4,5], ∀ w ∈ [1,2,3,4,5],
      let q := prefixes r u v w
      (q.2 < 2*q.1 ∧ q.1 * (max 211 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 211 21000

end OddCover

namespace OddCover
open Nat ArithmeticFunction
lemma base_total : total 140008245 = 278691840 := by
  rw [show 140008245 = 1*3*5*13*19*23*31*53 by decide]
  rw [more (p:=53) (by decide) (by decide), more (p:=31) (by decide) (by decide),
    more (p:=23) (by decide) (by decide), more (p:=19) (by decide) (by decide),
    more (p:=13) (by decide) (by decide), more (p:=5) (by decide) (by decide),
    more (p:=3) (by decide) (by decide)]
  simp [total]

lemma below {m n : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient) (dv : m ∣ n) (lt : m < n) :
    total m < 2*m := by
  have h := hd m (mem_properDivisors.mpr ⟨dv,lt⟩)
  unfold Deficient at h
  unfold total
  rw [sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma repeated {p t : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 140008245)
    (pl : p ≤ 13) : 2*(140008245*p) ≤ total (140008245*p) := by
  have val := base_total
  rw [← e, more hp co] at val
  have key : total (140008245*p) = total t * (1+p+p^2) := by
    rw [← e,Nat.mul_assoc,←sq]
    unfold total
    rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),
      sigma_one_apply, sigma_one_apply_prime_pow hp]
    norm_num [Finset.sum_range_succ]
  rw [key]
  have pt : p * (p+1) ≤ 13*14 := Nat.mul_le_mul pl (by omega)
  have h : 1324650 * p * (p+1) ≤ total t * (p+1) := by rw [val];linarith
  apply le_of_mul_le_mul_right _ (by omega : 0 < p+1)
  nlinarith only [h,congrArg (fun x : ℕ => x*p*(p+1)) val]

lemma single {i p t s n : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 140008245)
    (pl : p ≤ 13) (hi : 1 ≤ i) (div : 2 ≤ i → 140008245*p ∣ s)
    (hs : s ∣ n) (sl : s < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : i = 1 := by
  by_contra! h
  have d := div (by omega)
  exact (not_lt.mpr (repeated hp co e pl)) (below hd (dvd_trans d hs)
    ((Nat.le_of_dvd (by have := Nat.pos_of_ne_zero (show s ≠ 0 from by
      intro eq;rw [eq,zero_dvd_iff] at hs;omega);omega) d).trans_lt sl))


lemma cop {p : ℕ} (h : p.Prime) (l : 55 ≤ p) : Coprime 140008245 p := by
  apply Coprime.symm
  rw [h.coprime_iff_not_dvd, show 140008245 = 3*5*13*19*23*31*53 by decide]
  simp only [h.dvd_mul, not_or]
  repeat' constructor
  all_goals exact fun k => by have := Nat.le_of_dvd (by decide) k;omega

lemma begin_case {i j k l m a w n : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (pa : a.Prime) (ha : 55 ≤ a)
    (hs : 3*5*13^i*19^j*23^k*31^l*53^m*w ∣ n)
    (sl : 3*5*13^i*19^j*23^k*31^l*53^m*w < n)
    (hw : a ∣ w) (wp : 0 < w)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    i=1 ∧ 211 ≤ a := by
  have dp : 140008245 ∣ 3*5*13^i*19^j*23^k*31^l*53^m := by
    rw [show 140008245 = 3*5*13^1*19^1*23^1*31^1*53^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  have sp := dvd_mul_of_dvd_left (dvd_refl (3*5*13^i*19^j*23^k*31^l*53^m)) w
  have cu := below hd (dvd_trans (Nat.mul_dvd_mul dp hw) hs)
    ((Nat.le_of_dvd (by positivity) (Nat.mul_dvd_mul dp hw)).trans_lt sl)
  rw [more pa (cop pa ha),base_total] at cu
  have hq := (Nat.le_mul_of_pos_right _ wp).trans_lt sl
  refine ⟨single (p:=13) (t:=10769865) (by decide) (by decide) (by decide)
      (by decide) hi ?_ (dvd_trans sp hs) hq hd,
    by omega⟩
  · intro he
    rw [show 140008245*13 = 3*5*13^2*19^1*23^1*31^1*53^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
lemma addpp {p n : ℕ} (i : ℕ) (hp : p.Prime) (h : Coprime n p) :
    total (n*p^i) = total n * geom p i := by
  unfold total geom
  rw [←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (h.pow_right i),
    sigma_one_apply, sigma_one_apply_prime_pow hp]

lemma sig0 (j k l m : ℕ) :
    total (195*19^j*23^k*31^l*53^m) = 336*geom 19 j*geom 23 k*geom 31 l*geom 53 m := by
  have h0 : Coprime (195*19^j) 23 :=
    (show Coprime 195 23 by decide).mul_left ((show Coprime 19 23 by decide).pow_left j)
  have h1 : Coprime (195*19^j*23^k) 31 :=
    ((show Coprime 195 31 by decide).mul_left ((show Coprime 19 31 by decide).pow_left j)).mul_left
      ((show Coprime 23 31 by decide).pow_left k)
  have h2 : Coprime (195*19^j*23^k*31^l) 53 :=
    (((show Coprime 195 53 by decide).mul_left ((show Coprime 19 53 by decide).pow_left j)).mul_left
      ((show Coprime 23 53 by decide).pow_left k)).mul_left ((show Coprime 31 53 by decide).pow_left l)
  rw [addpp _ (by decide) h2,addpp _ (by decide) h1,addpp _ (by decide) h0,addpp _ (by decide) (by decide)]
  rw [show 195 = 1*3*5*13 by decide]
  rw [more (p:=13) (by decide) (by decide),
    more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 55 ≤ p) (i j k m : ℕ) :
    Coprime (195*19^i*23^j*31^k*53^m) p := by
  have c := cop h l
  rw [show 140008245 = 195*19*23*31*53 by decide] at c
  simp only [coprime_mul_iff_left] at c
  exact (((c.1.1.1.1.mul_left (c.1.1.1.2.pow_left i)).mul_left (c.1.1.2.pow_left j)).mul_left
    (c.1.2.pow_left k)).mul_left (c.2.pow_left m)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {j k l m a b c x y z : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 211 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z < 10^21) :
    j ∈ [1,2,3,4,5] ∧ k ∈ [1,2,3,4,5] ∧ l ∈ [1,2,3,4,5] ∧ m ∈ [1,2,3,4,5] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3) ∧ (y=1 ∨ y=2 ∨ y=3) ∧ (z=1 ∨ z=2 ∨ z=3) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {d u v w p q r : ℕ} (hd : d ≤ 19^j) (hu : u ≤ 23^k) (hv : v ≤ 31^l) (hw : w ≤ 53^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      195*d*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 hd) hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 23) hk
  have v := lower (by decide : 0 < 31) hl
  have w := lower (by decide : 0 < 53) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 211 ≤ t) (he : 4 ≤ i) : 211^4 ≤ t^i :=
    (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) he)
  have upj : j < 6 := by
    by_contra! he
    have t := bd (Nat.pow_le_pow_right (by decide : 0 < 19) he) u v w p q r
    norm_num at t
  have upk : k < 6 := by
    by_contra! he
    have t := bd d (Nat.pow_le_pow_right (by decide : 0 < 23) he) v w p q r
    norm_num at t
  have upl : l < 6 := by
    by_contra! he
    have t := bd d u (Nat.pow_le_pow_right (by decide : 0 < 31) he) w p q r
    norm_num at t
  have upm : m < 6 := by
    by_contra! he
    have t := bd d u v (Nat.pow_le_pow_right (by decide : 0 < 53) he) p q r
    norm_num at t
  have upx : x < 4 := by
    by_contra! he
    have t := bd d u v w (p4 ha he) q r
    norm_num at t
  have upy : y < 4 := by
    by_contra! he
    have t := bd d u v w p (p4 hb he) r
    norm_num at t
  have upz : z < 4 := by
    by_contra! he
    have t := bd d u v w p q (p4 hc he)
    norm_num at t
  have ua : a < 21000 := by
    by_contra! he
    have t := bd d u v w (he.trans (lower (by omega) hx)) ((he.trans hab.le).trans (lower (by omega) hy)) ((he.trans (hab.trans hbc).le).trans (lower (by omega) hz))
    norm_num at t
  simp only [List.mem_cons,List.not_mem_nil]
  omega

lemma feasible {n s a : ℕ} (ha : 211 ≤ a) (h : s < 2*n)
    (d : s*(a+1) < 2*(n*a)) (l : n*a^3 < 10^21) : admissible n s := by
  have t : s < (2*n-s)*a := by
    have q := congrArg (fun x => x*a) (Nat.sub_add_cancel h.le)
    linarith
  have u : s / (2*n-s) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm])
  exact ⟨h,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le ha u) _)) l⟩

end OddCover

namespace OddCover
open Nat

lemma covered {j k l m a b c x y z : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 211 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z < 10^21) :
    let n := 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*19^(j-1)*23^(k-1)*31^(l-1)*53^(m-1)*b^(y-1)*c^(z-1)
  have dp : 211 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z = 140008245*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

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

lemma resolved (cert : Certified) {j k l m a b c x y z : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 211 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z < 10^21) :
    let n := 195*19^j*23^k*31^l*53^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hj hk hl hm ha ab bc hx hy hz lim
  let P := 195*19^j*23^k*31^l*53^m
  let S := 336*geom 19 j*geom 23 k*geom 31 l*geom 53 m
  have hp : 0 < P := by unfold P;positivity
  have al := pow_min (p:=a) ex (by omega)
  have bl := pow_min (p:=b) ey (by omega)
  have cl := pow_min (p:=c) ez (by omega)
  have ca := sigcop pa (by omega) j k l m
  have cb := (sigcop pb (by omega) j k l m).mul_left (((coprime_primes pa pb).mpr ab.ne).pow_left x)
  have cc := ((sigcop pc (by omega) j k l m).mul_left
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
  have st : total P = S := sig0 _ _ _ _
  rw [st] at dp
  rw [more pa ca,st] at ua
  rw [addpp _ pa ca,st] at da
  rw [addpp _ pb cb,addpp _ pa ca,st] at db
  have pl : P*a^3 < 10^21 := by
    rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ al)
      (ab.le.trans bl)) ((ab.trans bc).le.trans cl)) lim
  have hq := include_choice ej ek el em (feasible ha dp ua pl)
  have ck : firstOK P S a = true := cert _ hq a ha ha au pa pl
  have sp : 30 < S := by
    change (30 : ℕ) < (prefixes j k l m).2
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
    exact dvd_refl _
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
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  obtain ⟨H,hcov,hH⟩ := covered hj hk hl hm ha ab bc pb pc hx hy hz lim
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
lemma part0_211 : trial 140008245 278691840 211 331 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_331 : trial 140008245 278691840 331 4133 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_4133 : trial 140008245 278691840 4133 7937 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7937 : trial 140008245 278691840 7937 11743 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11743 : trial 140008245 278691840 11743 15551 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_15551 : trial 140008245 278691840 15551 19259 = true := by decide +kernel

lemma row0 : success 140008245 278691840 211 21000 :=
  joinSuccess (certify part0_211) (joinSuccess (certify part0_331) (joinSuccess (certify part0_4133) (joinSuccess (certify part0_7937) (joinSuccess (certify part0_11743) (joinSuccess (certify part0_15551) (tailSuccess (l:=19259) (by decide)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_211 : trial 7420436985 14775828480 211 4013 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_4013 : trial 7420436985 14775828480 4013 5147 = true := by decide +kernel

lemma row1 : success 7420436985 14775828480 211 21000 :=
  joinSuccess (certify part1_211) (joinSuccess (certify part1_4013) (tailSuccess (l:=5147) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_211 : trial 393283160205 783124070400 211 1367 = true := by decide +kernel

lemma row2 : success 393283160205 783124070400 211 21000 :=
  joinSuccess (certify part2_211) (tailSuccess (l:=1367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_211 : trial 20844007490865 41505580892160 211 367 = true := by decide +kernel

lemma row3 : success 20844007490865 41505580892160 211 21000 :=
  joinSuccess (certify part3_211) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_211 : trial 4340255595 8648156160 211 4013 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_4013 : trial 4340255595 8648156160 4013 6131 = true := by decide +kernel

lemma row4 : success 4340255595 8648156160 211 21000 :=
  joinSuccess (certify part4_211) (joinSuccess (certify part4_4013) (tailSuccess (l:=6131) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_211 : trial 230033546535 458512427520 211 1637 = true := by decide +kernel

lemma row5 : success 230033546535 458512427520 211 21000 :=
  joinSuccess (certify part5_211) (tailSuccess (l:=1637) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_211 : trial 12191777966355 24301318809600 211 439 = true := by decide +kernel

lemma row6 : success 12191777966355 24301318809600 211 21000 :=
  joinSuccess (certify part6_211) (tailSuccess (l:=439) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_211 : trial 134547923445 268101550080 211 1973 = true := by decide +kernel

lemma row7 : success 134547923445 268101550080 211 21000 :=
  joinSuccess (certify part7_211) (tailSuccess (l:=1973) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_211 : trial 7131039942585 14214346997760 211 521 = true := by decide +kernel

lemma row8 : success 7131039942585 14214346997760 211 21000 :=
  joinSuccess (certify part8_211) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_211 : trial 4170985626795 8311156761600 211 631 = true := by decide +kernel

lemma row9 : success 4170985626795 8311156761600 211 21000 :=
  joinSuccess (certify part9_211) (tailSuccess (l:=631) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_211 : trial 3220189635 6421524480 211 701 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_701 : trial 3220189635 6421524480 701 4507 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_4507 : trial 3220189635 6421524480 4507 6779 = true := by decide +kernel

lemma row10 : success 3220189635 6421524480 211 21000 :=
  joinSuccess (certify part10_211) (joinSuccess (certify part10_701) (joinSuccess (certify part10_4507) (tailSuccess (l:=6779) (by decide))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_211 : trial 170670050655 340459714560 211 1811 = true := by decide +kernel

lemma row11 : success 170670050655 340459714560 211 21000 :=
  joinSuccess (certify part11_211) (tailSuccess (l:=1811) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_211 : trial 9045512684715 18044483788800 211 487 = true := by decide +kernel

lemma row12 : success 9045512684715 18044483788800 211 21000 :=
  joinSuccess (certify part12_211) (tailSuccess (l:=487) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_211 : trial 99825878685 199267931520 211 1543 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_1543 : trial 99825878685 199267931520 1543 2161 = true := by decide +kernel

lemma row13 : success 99825878685 199267931520 211 21000 :=
  joinSuccess (certify part13_211) (joinSuccess (certify part13_1543) (tailSuccess (l:=2161) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_211 : trial 3094602239235 6177506549760 211 691 = true := by decide +kernel

lemma row14 : success 3094602239235 6177506549760 211 21000 :=
  joinSuccess (certify part14_211) (tailSuccess (l:=691) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_211 : trial 74064361605 147706675200 211 2383 = true := by decide +kernel

lemma row15 : success 74064361605 147706675200 211 21000 :=
  joinSuccess (certify part15_211) (tailSuccess (l:=2383) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_211 : trial 3925411165065 7831189094400 211 641 = true := by decide +kernel

lemma row16 : success 3925411165065 7831189094400 211 21000 :=
  joinSuccess (certify part16_211) (tailSuccess (l:=641) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_211 : trial 2295995209755 4583522764800 211 761 = true := by decide +kernel

lemma row17 : success 2295995209755 4583522764800 211 21000 :=
  joinSuccess (certify part17_211) (tailSuccess (l:=761) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_211 : trial 1703480316915 3397265141760 211 839 = true := by decide +kernel

lemma row18 : success 1703480316915 3397265141760 211 21000 :=
  joinSuccess (certify part18_211) (tailSuccess (l:=839) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_211 : trial 2660156655 5309079552 211 673 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_673 : trial 2660156655 5309079552 673 4481 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_4481 : trial 2660156655 5309079552 4481 7219 = true := by decide +kernel

lemma row19 : success 2660156655 5309079552 211 21000 :=
  joinSuccess (certify part19_211) (joinSuccess (certify part19_673) (joinSuccess (certify part19_4481) (tailSuccess (l:=7219) (by decide))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_211 : trial 140988302715 281479532544 211 1931 = true := by decide +kernel

lemma row20 : success 140988302715 281479532544 211 21000 :=
  joinSuccess (certify part20_211) (tailSuccess (l:=1931) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_211 : trial 82464856305 164747374848 211 2309 = true := by decide +kernel

lemma row21 : success 82464856305 164747374848 211 21000 :=
  joinSuccess (certify part21_211) (tailSuccess (l:=2309) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_211 : trial 50542976445 100886446080 211 1193 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_1193 : trial 50542976445 100886446080 1193 2707 = true := by decide +kernel

lemma row22 : success 50542976445 100886446080 211 21000 :=
  joinSuccess (certify part22_211) (joinSuccess (certify part22_1193) (tailSuccess (l:=2707) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_211 : trial 2678777751585 5348849909760 211 727 = true := by decide +kernel

lemma row23 : success 2678777751585 5348849909760 211 21000 :=
  joinSuccess (certify part23_211) (tailSuccess (l:=727) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_211 : trial 960316552455 1916856410112 211 1019 = true := by decide +kernel

lemma row24 : success 960316552455 1916856410112 211 21000 :=
  joinSuccess (certify part24_211) (tailSuccess (l:=1019) (by decide))

lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  change 53 = p6 at ep6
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
  change 55 ≤ a at ha
  change a+2 ≤ b at hb
  change b+2 ≤ c at hc
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← Nat.mul_assoc]
  intro lim w hd
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  change 1 ≤ k at hk
  have x := pow_le_pow_right₀ (by omega : 1 ≤ b) hj
  have y := pow_le_pow_right₀ (by omega : 1 ≤ c) hk
  rw [pow_one] at x y
  have below' (t : ℕ) (ht : 0 < t) : t < t*b^j*c^k :=
    (lt_mul_of_one_lt_right ht (by omega : 1 < b^j)).trans_le
      (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨rfl,la⟩ := begin_case le2 le3 le4 le5 le6 pa ha
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (below' _ (by positivity))
    (dvd_pow_self a (by omega : i ≠ 0)) (by positivity) hd
  exact resolved certified le3 le4 le5 le6 la (by omega : a < b) (by omega : b < c)
    pa pb pc hi hj hk lim w hd
