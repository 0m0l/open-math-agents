import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 47, 53, 59

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 61. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 151 exponent patterns for the first seven primes.

Small excesses 6, 18 and 42 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two through four A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 60 factorial.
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

def small : List ℕ := [57, 53, 47, 39, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 202)
  | x::l,h => decide (x ≤ h ∧ x+49 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 50 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 203, 50 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [181506715, 108904029, 41886165, 36301343, 28658955, 13962055, 11585535, 10273965, 9552985, 9229155, 8377233, 5731791, 3861845, 3424655, 3076385, 2792411, 2317107, 2204535, 2054793, 1910597, 1845831, 891195, 790305, 772369, 734845, 709935, 684931, 615277, 609765, 540735, 485745, 440907, 297065, 263435, 236645, 218595, 203255, 196365, 180245, 178239, 174135, 161915, 158061, 146969, 141987, 121953, 108147, 97149, 72865, 65455, 59413, 58045, 52687, 47329, 46905, 43719, 41595, 40651, 39273, 37365, 36049, 34827, 32383, 16815, 15635, 15105, 14573, 13865, 13395, 13091, 12455, 11609, 11505, 10335, 9381, 9165, 8319, 7473, 5605, 5035, 4465, 3835, 3705, 3445, 3363, 3127, 3055, 3021, 2773, 2679, 2491, 2301, 2067, 1833, 1235, 1121, 1007, 893, 885, 795, 767, 741, 705, 689, 611, 295, 285, 265, 247, 235, 195, 177, 159, 141, 95, 65, 59]

def Covers (n H : ℕ) := ∀ e : ℕ, 50 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 57 < d) (ed : e ≤ d+49) (lo : 50 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 203, 50 ≤ i.val → can small i.val = true := by decide +kernel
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
lemma initial_low {e d : ℕ} (hd : 57 < d) (he : e ≤ d+49)
    (lo : 50 ≤ e) (hi : e ≤ 500574205) :
    Rep ((544520145 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 500574205 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 544520145 ∧ x < 544520145 := by decide +kernel
  refine ⟨t,?_,r⟩
  intro x hx
  obtain ⟨u,v⟩ := Finset.mem_filter.mp (s hx)
  exact Finset.mem_filter.mpr ⟨mem_properDivisors.mpr (check x (List.mem_toFinset.mp u)),v⟩

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

/-- A whole interval with control over the sizes of the summands. -/
def Strong (n H : ℕ) : Prop :=
  ∀ d e : ℕ, 58 ≤ d → 50 ≤ e → e ≤ H → e ≤ d+49 →
    Rep (n.properDivisors.filter (· < d)) e

lemma Strong.covers {n H : ℕ} (h : Strong n H) : Covers n H := by
  intro e lo hi
  obtain ⟨s,u,v⟩ := h (H+58) e (by omega) lo hi (by omega)
  exact ⟨s,u.trans (filter_subset _ _),v⟩

lemma grow_factor {n H m : ℕ} (h : Strong n H) (hm : 58 ≤ m) (mh : 50*m+50 ≤ H) :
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
  let f := (e-50)/m
  let r := 50+(e-50)%m
  have rem := Nat.mod_lt (e-50) pm
  have eq : e = r+m*f := by
    unfold r f
    have := Nat.mod_add_div (e-50) m
    omega
  have fl : 50 ≤ f := (Nat.le_div_iff_mul_le pm).mpr (by omega)
  have fu : f ≤ H := Nat.div_le_of_le_mul (by rw [Nat.mul_comm];exact (Nat.sub_le e 50).trans hi)
  have rl : 50 ≤ r := by unfold r;omega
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

lemma global_cover {b c d : ℕ} (hb : 61 ≤ b) (bc : b < c) (hd : 61 ≤ d)
    (lim : 544520145*b*c*d < 10^21) :
    Covers (544520145*b*c*d) (500574205*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 520000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 544520145 hb) hc)
    omega
  have cu : c ≤ 520000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 544520145 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 544520145 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 544520145 500574205 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have hbl := Nat.mul_le_mul_left 500574205 hb
  have second := grow_factor first (show 58 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 500574205 hb) hc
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
  have key : s-2*n = 6 ∨ s-2*n = 18 ∨ s-2*n = 42 ∨ 50 ≤ s-2*n := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨v,hv⟩ := hs
    obtain ⟨w,hw⟩ := odd
    omega
  rcases key with a|a|a|a
  · rw [a]
    exact ⟨{1,5},Subset.trans (by decide : ({1,5} : Finset ℕ) ⊆ {1,5,13}) sub,by decide⟩
  · rw [a]
    exact ⟨{5,13},Subset.trans (by decide : ({5,13} : Finset ℕ) ⊆ {1,5,13}) sub,by decide⟩
  · rw [a]
    refine ⟨{3,39},?_,by decide⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact mem_properDivisors.mpr ⟨dvd_trans (by decide) hn,by omega⟩
  · exact hc _ a (by omega)

end OddCover

namespace OddCover
open Nat

def band (i : ℕ) := (List.range' (61 + 256*i) 256).filter fun p => Nat.gcd p (60!) == 1

def lastOK (n s b : ℕ) :=
  let A := 2*n-s
  let c := s/A+1
  decide (10^21 ≤ n*b ∨ 2*n ≤ s) ||
    (decide ((s-30)%A ≠ 0) && (decide (10^21 ≤ n*b*b) || decide (A*c^2+30 ≠ s*(c+1))) &&
      (decide (10^21 ≤ n*b*b*b) || decide (A*c^3+30 ≠ s*(c^2+c+1))) &&
      (decide (10^21 ≤ n*b*b*b*b) || decide (A*c^4+30 ≠ s*(c^3+c^2+c+1))))

def nextOK (n s a b : ℕ) :=
  decide (b ≤ a) || (lastOK (n*b) (s*(b+1)) b &&
    (decide (10^21 ≤ n*b*b*b) || lastOK (n*b^2) (s*(b^2+b+1)) b) &&
    (decide (10^21 ≤ n*b*b*b*b) || lastOK (n*b^3) (s*(b^3+b^2+b+1)) b) &&
    (decide (10^21 ≤ n*b*b*b*b*b) || lastOK (n*b^4) (s*(b^4+b^3+b^2+b+1)) b))

def top (n s : ℕ) := min (Nat.sqrt (10^21/n)) (3*s/(2*n-s))

def afterA (n s a : ℕ) :=
  let i := (a-61)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 61)/256+1)-i)).all
      (fun j => (band j).all (nextOK n s a))


def firstOK (n s a : ℕ) :=
  afterA (n*a) (s*(a+1)) a && (decide (10^21 ≤ n*a*a*a*a) ||
    afterA (n*a^2) (s*(a^2+a+1)) a) && (decide (10^21 ≤ n*a*a*a*a*a) ||
    afterA (n*a^3) (s*(a^3+a^2+a+1)) a) && (decide (10^21 ≤ n*a*a*a*a*a*a) ||
    afterA (n*a^4) (s*(a^4+a^3+a^2+a+1)) a)

end OddCover

namespace OddCover
open Nat Finset

def geom (p k : ℕ) := ∑ i ∈ range (k+1), p^i

lemma g1 (p) : geom p 1 = p+1 := by simp [geom,sum_range_succ,add_comm]
lemma g2 (p) : geom p 2 = p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma g3 (p) : geom p 3 = p^3+p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma g4 (p) : geom p 4 = p^4+p^3+p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma final_step {n s b c k : ℕ} (lo : 61 ≤ b) (bc : b < c) (hs : 30 < s)
    (h : s < 2*n) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (lim : n*c^k < 10^21)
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
  rcases hk with rfl|rfl|rfl|rfl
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

  · rw [g4] at eqn
    have eq : A*c^4+30 = s*(c^3+c^2+c+1) := by linear_combination c^4*de - eqn
    have low : s < A*c := by
      by_contra! hh
      linarith only [hs,eq,Nat.mul_le_mul_right (c^3) hh,Nat.zero_le (s*c^2),Nat.zero_le (s*c)]
    have up : A*c < s+A := by
      by_contra! hh
      linarith only [eq,low,Nat.mul_le_mul_right (c^3+c^2+c) hh]
    have uq : s / A + 1 = c := by
      have u := (Nat.div_lt_iff_lt_mul ap).mpr (show s < c*A by rw [mul_comm];exact low)
      have v := (Nat.le_div_iff_mul_le ap).mpr
        (show (c-1)*A ≤ s by rw [Nat.sub_mul,one_mul,mul_comm];omega)
      omega
    have lim4 : n*b*b*b*b < 10^21 := by
      have w := lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_left bc.le 4)) lim
      simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using w
    refine ⟨show A*b < s by linarith only [m,up],?_⟩
    unfold A at uq eq
    simp [not_le.mpr nb,not_le.mpr h,not_le.mpr lim4,uq,eq] <;> omega

end OddCover

namespace OddCover
open Nat

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 61 ≤ p) : p ∈ band ((p-61)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-61)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 61 ≤ a) (hab : a < b) (pb : b.Prime)
    (hy : y=1 ∨ y=2 ∨ y=3 ∨ y=4) (hs : s < 2*n) (hs' : s*geom b y < 2*(n*b^y))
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
      rcases hy with rfl|rfl|rfl|rfl
      · rw [g1,pow_one];nlinarith
      · rw [g2];nlinarith [Nat.mul_le_mul_right b (show 3 ≤ b by omega)]
      · rw [g3]
        have q := Nat.mul_le_mul_right b (show 5 ≤ b by omega)
        linarith [Nat.mul_le_mul_right b q]
      · rw [g4]
        have q := Nat.mul_le_mul_right b (show 8 ≤ b by omega)
        have z := Nat.mul_le_mul_right b q
        linarith [Nat.mul_le_mul_right b z]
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
    rcases hy with rfl|rfl|rfl|rfl
    · rw [g1,pow_one] at bad
      simp [nextOK,hab,bad]
    · rw [sq,←Nat.mul_assoc] at hl
      rw [g2] at bad
      simp [nextOK,hab,bad] <;> omega
    · rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc] at hl
      rw [g3] at bad
      simp [nextOK,hab,bad] <;> omega
    · rw [show n*b^4*b=n*b*b*b*b*b by ring] at hl
      rw [g4] at bad
      simp [nextOK,hab,bad] <;> omega
  unfold afterA
  have lt : (2*n-s)*a < 3*s :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hab.le) hlim
  rw [Bool.or_eq_false_iff]
  refine ⟨decide_eq_false (by omega),?_⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  have row := List.all_eq_true.mp ok ((b-61)/256)
    (List.mem_range'.mpr ⟨(b-61)/256-(a-61)/256,by omega,by omega⟩)
  exact Bool.false_ne_true (f.symm.trans (List.all_eq_true.mp row b (band_mem pb (by omega))))

end OddCover

namespace OddCover
open Nat

lemma pow_min {x p : ℕ} (l : x=1 ∨ x=2 ∨ x=3 ∨ x=4) (h : 0 < p) : p ≤ p^x := by
  simpa using Nat.pow_le_pow_right h (show 1 ≤ x by omega)

lemma geom_min {x p : ℕ} (l : x=1 ∨ x=2 ∨ x=3 ∨ x=4) : 1 ≤ geom p x := by
  rcases l with rfl|rfl|rfl|rfl
  · rw [g1];omega
  · rw [g2];omega
  · rw [g3];omega

  · rw [g4];omega

lemma candidate {n s a b c x y z : ℕ}
    (ha : 61 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
    (hx : x=1 ∨ x=2 ∨ x=3 ∨ x=4) (hy : y=1 ∨ y=2 ∨ y=3 ∨ y=4) (hz : z=1 ∨ z=2 ∨ z=3 ∨ z=4)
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
  obtain ⟨l,t⟩ := final_step (by omega : 61 ≤ b) bc lb sb hz lim eqn
  have bad := row_step ha ab pb hy sa sb small l t
  rcases hx with rfl|rfl|rfl|rfl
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
  · have low : n*a^4*a*a < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ly) ab.le) small
    rw [show n*a^4*a*a=n*a*a*a*a*a*a by ring] at low
    rw [g4] at bad
    simp [firstOK,bad];omega

end OddCover

namespace OddCover
open Nat

def success (n s l h : ℕ) :=
  ∀ a : ℕ, 61 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (60!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (60!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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
  (15*13^i*19^j*47^k*53^l*59^m,24*geom 13 i*geom 19 j*geom 47 k*geom 53 l*geom 59 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 61 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(544520145,1045094400),
  (32126688555,61677987840),
  (1895474624745,3639018700800),
  (111833002859955,214702120765440),
  (28859567685,55409356800),
  (1702714493415,3270075540480),
  (100460155111485,192935380377600),
  (1529557087305,2936715264000),
  (90243868150995,173315145830400),
  (81066525627165,155645928345600),
  (4296525858239745,8249234221670400),
  (25592446815,49141209600),
  (1509954362085,2900150386560),
  (89087307363015,171109691827200),
  (1356399681195,2605394131200),
  (80027581190505,153761676976320),
  (71889183103335,138086798976000),
  (4241461803096765,8149422586233600),
  (3810126704476755,7318601255750400),
  (1202845000305,2309658624000),
  (70967855017995,136308353126400),
  (4187103446061705,8042231328768000),
  (63750785016165,122454678528000),
  (3761296315953735,7226866944460800),
  (3378791605856745,6490140733440000),
  (56533715014335,108553977100800),
  (3335489185845765,6406493881898880),
  (2996286895759755,5755371045177600),
  (2657084605673745,5102036945510400),
  (10345882755,19909048320),
  (610407082545,1174965668352),
  (36014017870155,69323306250240),
  (2124827054339145,4090075400581632),
  (548331786015,1055548247040),
  (32351575374885,62294939046144),
  (1908742947118215,3675418996193280),
  (29061584658795,55944425779200),
  (1714633494868905,3301653528069120),
  (1540263986916135,2965054934983680),
  (486256489485,936140042880),
  (28689132879615,55247864863968),
  (1692658839897285,3259639629308160),
  (25771593942705,49632758199360),
  (1520524042619595,2929159946398896),
  (1365894478963365,2630553520492800),
  (22854055005795,43998996787200),
  (1348389245341905,2596674127057920),
  (1211264915307135,2332761625958400),
  (1074140585272365,2067953263770240),
  (196571772345,378324172800),
  (11597734568355,22327431598080),
  (684266339532945,1317324769689600),
  (10418303934285,20058187161600),
  (614679932122815,1183767345653760),
  (552170108517105,1063090925568000),
  (9238873300215,17789117875200),
  (545093524712685,1049854439934720),
  (489660284911395,943152675494400),
  (434227045110105,836096421888000),
  (3734863674555,7188211537920),
  (220356956798745,424224284262912),
  (197947774751415,381108326538240),
  (175538592704085,337995696689280),
  (70962409816545,136576071475200),
  (4186782179176155,8060264484894720),
  (3761007720276885,7241060974694400),
  (3335233261377615,6421920694156800),
  (1348285786514355,2594945410283520),
  (7078761885,13660876800),
  (417646951215,806219412480),
  (24641170121685,47567173017600),
  (1453829037179415,2806463435719680),
  (375174379905,724279449600),
  (22135288414395,42744558850560),
  (1305982016449305,2521941043507200),
  (19884242134965,38387063808000),
  (1173170285962935,2265476549068800),
  (1053864833153145,2034514634803200),
  (332701808595,642345811200),
  (19629406707105,37909108624320),
  (1158134995719195,2236648114598400),
  (17633195855535,34056223286400),
  (1040358555476565,2009884777619040),
  (934559380343355,1804991729472000),
  (15636985003965,30190537728000),
  (922582115233935,1781744901580800),
  (828760205210145,1600657583616000),
  (734938295186355,1418955557817600),
  (134496475815,260239703040),
  (7935292073085,15358479807744),
  (468182232312015,906154645985280),
  (7128313218195,13797523514880),
  (420570479873505,814283846103168),
  (377800600564335,731273565542400),
  (6321334363305,12236687703360),
  (372958727434995,722168519293296),
  (335030721255165,648771053605920),
  (297102715075335,575129743718400),
  (2555433040485,4945237401600),
  (150770549388615,291851427317760),
  (135437951145705,262189160755200),
  (120105352902795,232529183654400),
  (48553227769215,93960193674240),
  (2864640438383685,5545217430008064),
  (2573321071768395,4981630268321280),
  (2282001705153105,4418086606724160),
  (922511327615085,1785244362854400),
  (92023904505,177666048000),
  (5429410365795,10485257932800),
  (320335211581905,618633179136000),
  (4877266938765,9419590656000),
  (287758749387135,555912841881600),
  (258495147754545,499241594880000),
  (4325123511735,8354005632000),
  (255182287192365,493025565715200),
  (229231546121955,442917002304000),
  (203280805051545,392641966080000),
  (1748454185595,3384538214400),
  (103158796950105,199744163619840),
  (92668071836535,179443201996800),
  (82177346722965,159143807289600),
  (4355399376317145,8437568893891200),
  (3862335295979355,7479829453824000),
  (33220629526305,64315109376000),
  (1960017142051995,3795663371673600),
  (1760693364894165,3409891817472000),
  (1561369587736335,3024150038784000),
  (631191960999795,1221995961446400),
  (1196310758565,2309733273600),
  (70582334755335,136312758696960),
  (4164357750564765,8042491258675200),
  (63404470203945,122458636339200),
  (3740863742032755,7227100521285120),
  (3360436920809085,6490350498816000),
  (56226605652555,108605583302400),
  (3317369733500745,6409539507896640),
  (2980010099585415,5758107129532800),
  (2642650465670085,5104510534656000),
  (22729904412735,44000418862080),
  (1341064360351365,2596758053177088),
  (1204684933874955,2332837022261760),
  (1068305507398545,2068936361910720),
  (431868183841965,836123445043200),
  (15552039861345,30026607206400),
  (917570351819355,1772070268631040),
  (824258112651285,1591966230220800),
  (730945873483215,1411876093017600),
  (295488757365555,572006867281920),
  (202176518197485,390345968332800),
  (3841353845752215,7436090696739840),
  (2628294736567305,5074497662976000)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6, 7]) (hj : j ∈ [1, 2, 3, 4, 5, 6]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3, 4])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7], ∀ j ∈ [1, 2, 3, 4, 5, 6], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3, 4],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 61 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 61 21000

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
    total (15*13^i*19^j*47^k*53^l*59^m) = 24*geom 13 i*geom 19 j*geom 47 k*geom 53 l*geom 59 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 47 by decide).mul_left ((show Coprime 13 47 by decide).pow_left i)).mul_left ((show Coprime 19 47 by decide).pow_left j))
  have h3 := ((((show Coprime 15 53 by decide).mul_left ((show Coprime 13 53 by decide).pow_left i)).mul_left ((show Coprime 19 53 by decide).pow_left j)).mul_left ((show Coprime 47 53 by decide).pow_left k))
  have h4 := (((((show Coprime 15 59 by decide).mul_left ((show Coprime 13 59 by decide).pow_left i)).mul_left ((show Coprime 19 59 by decide).pow_left j)).mul_left ((show Coprime 47 59 by decide).pow_left k)).mul_left ((show Coprime 53 59 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 61 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*47^k*53^l*59^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 61 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6, 7] ∧ j ∈ [1, 2, 3, 4, 5, 6] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3, 4] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3 ∨ x=4) ∧ (y=1 ∨ y=2 ∨ y=3 ∨ y=4) ∧ (z=1 ∨ z=2 ∨ z=3 ∨ z=4) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 47^k) (hv : v ≤ 53^l) (hw : w ≤ 59^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      15*o*d*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 ho) hd) hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have o := lower (by decide : 0 < 13) hi
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 47) hk
  have v := lower (by decide : 0 < 53) hl
  have w := lower (by decide : 0 < 59) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 61 ≤ t) (he : 5 ≤ i) : 61^5 ≤ t^i :=
    (Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right (by omega) he)
  have upi : i < 8 := by
    by_contra! he
    have t := bd (Nat.pow_le_pow_right (by decide : 0 < 13) he) d u v w p q r
    norm_num at t
  have upj : j < 7 := by
    by_contra! he
    have t := bd o (Nat.pow_le_pow_right (by decide : 0 < 19) he) u v w p q r
    norm_num at t
  have upk : k < 6 := by
    by_contra! he
    have t := bd o d (Nat.pow_le_pow_right (by decide : 0 < 47) he) v w p q r
    norm_num at t
  have upl : l < 6 := by
    by_contra! he
    have t := bd o d u (Nat.pow_le_pow_right (by decide : 0 < 53) he) w p q r
    norm_num at t
  have upm : m < 5 := by
    by_contra! he
    have t := bd o d u v (Nat.pow_le_pow_right (by decide : 0 < 59) he) p q r
    norm_num at t
  have upx : x < 5 := by
    by_contra! he
    have t := bd o d u v w (p4 ha he) q r
    norm_num at t
  have upy : y < 5 := by
    by_contra! he
    have t := bd o d u v w p (p4 hb he) r
    norm_num at t
  have upz : z < 5 := by
    by_contra! he
    have t := bd o d u v w p q (p4 hc he)
    norm_num at t
  have ua : a < 21000 := by
    by_contra! he
    have t := bd o d u v w (he.trans (lower (by omega) hx)) ((he.trans hab.le).trans (lower (by omega) hy)) ((he.trans (hab.trans hbc).le).trans (lower (by omega) hz))
    norm_num at t
  simp only [List.mem_cons,List.not_mem_nil]
  omega

lemma feasible {n s a : ℕ} (ha : 61 ≤ a) (h : s < 2*n)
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
    (ha : 61 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*47^(k-1)*53^(l-1)*59^(m-1)*b^(y-1)*c^(z-1)
  have dp : 61 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z = 544520145*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 61 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3 ∨ z=4) :
    2*(s*geom c z) ≤ 5*(r*c^z) := by
  have aux : 4*geom c z ≤ 5*c^z := by
    rcases hz with rfl|rfl|rfl|rfl
    · rw [g1,pow_one];omega
    · rw [g2];nlinarith
    · rw [g3]
      have hh : 20 ≤ c := by omega
      have m := Nat.mul_le_mul_right c hh
      linarith only [hh,m,Nat.mul_le_mul_right c m]
    · rw [g4]
      have hh : 20 ≤ c := by omega
      have m := Nat.mul_le_mul_right c hh
      have w := Nat.mul_le_mul_right c m
      linarith only [hh,m,w,Nat.mul_le_mul_right c w]
  linarith only [Nat.mul_le_mul_right (geom c z) hs.le,Nat.mul_le_mul_left r aux]

set_option maxRecDepth 6000 in
lemma resolved (cert : Certified) {i j k l m a b c x y z : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 61 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*47^k*53^l*59^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*47^k*53^l*59^m
  let S := 24*geom 13 i*geom 19 j*geom 47 k*geom 53 l*geom 59 m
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
    exact (show ∀ q ∈ choices, 30 < q.2 by decide +kernel) _ hq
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
lemma part0_61 : trial 544520145 1045094400 61 3863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3863 : trial 544520145 1045094400 3863 7669 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7669 : trial 544520145 1045094400 7669 11471 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11471 : trial 544520145 1045094400 11471 12251 = true := by decide +kernel

lemma row0 : success 544520145 1045094400 61 21000 :=
  joinSuccess (certify part0_61) (joinSuccess (certify part0_3863) (joinSuccess (certify part0_7669) (joinSuccess (certify part0_11471) (tailSuccess (l:=12251) (by decide)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_61 : trial 32126688555 61677987840 61 3163 = true := by decide +kernel

lemma row1 : success 32126688555 61677987840 61 21000 :=
  joinSuccess (certify part1_61) (tailSuccess (l:=3163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_61 : trial 1895474624745 3639018700800 61 809 = true := by decide +kernel

lemma row2 : success 1895474624745 3639018700800 61 21000 :=
  joinSuccess (certify part2_61) (tailSuccess (l:=809) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_61 : trial 111833002859955 214702120765440 61 211 = true := by decide +kernel

lemma row3 : success 111833002859955 214702120765440 61 21000 :=
  joinSuccess (certify part3_61) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_61 : trial 28859567685 55409356800 61 3271 = true := by decide +kernel

lemma row4 : success 28859567685 55409356800 61 21000 :=
  joinSuccess (certify part4_61) (tailSuccess (l:=3271) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_61 : trial 1702714493415 3270075540480 61 839 = true := by decide +kernel

lemma row5 : success 1702714493415 3270075540480 61 21000 :=
  joinSuccess (certify part5_61) (tailSuccess (l:=839) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_61 : trial 100460155111485 192935380377600 61 223 = true := by decide +kernel

lemma row6 : success 100460155111485 192935380377600 61 21000 :=
  joinSuccess (certify part6_61) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_61 : trial 1529557087305 2936715264000 61 877 = true := by decide +kernel

lemma row7 : success 1529557087305 2936715264000 61 21000 :=
  joinSuccess (certify part7_61) (tailSuccess (l:=877) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_61 : trial 90243868150995 173315145830400 61 223 = true := by decide +kernel

lemma row8 : success 90243868150995 173315145830400 61 21000 :=
  joinSuccess (certify part8_61) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_61 : trial 81066525627165 155645928345600 61 233 = true := by decide +kernel

lemma row9 : success 81066525627165 155645928345600 61 21000 :=
  joinSuccess (certify part9_61) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_61 : trial 4296525858239745 8249234221670400 61 67 = true := by decide +kernel

lemma row10 : success 4296525858239745 8249234221670400 61 21000 :=
  joinSuccess (certify part10_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_61 : trial 25592446815 49141209600 61 3407 = true := by decide +kernel

lemma row11 : success 25592446815 49141209600 61 21000 :=
  joinSuccess (certify part11_61) (tailSuccess (l:=3407) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_61 : trial 1509954362085 2900150386560 61 877 = true := by decide +kernel

lemma row12 : success 1509954362085 2900150386560 61 21000 :=
  joinSuccess (certify part12_61) (tailSuccess (l:=877) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_61 : trial 89087307363015 171109691827200 61 227 = true := by decide +kernel

lemma row13 : success 89087307363015 171109691827200 61 21000 :=
  joinSuccess (certify part13_61) (tailSuccess (l:=227) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_61 : trial 1356399681195 2605394131200 61 907 = true := by decide +kernel

lemma row14 : success 1356399681195 2605394131200 61 21000 :=
  joinSuccess (certify part14_61) (tailSuccess (l:=907) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_61 : trial 80027581190505 153761676976320 61 233 = true := by decide +kernel

lemma row15 : success 80027581190505 153761676976320 61 21000 :=
  joinSuccess (certify part15_61) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_61 : trial 71889183103335 138086798976000 61 241 = true := by decide +kernel

lemma row16 : success 71889183103335 138086798976000 61 21000 :=
  joinSuccess (certify part16_61) (tailSuccess (l:=241) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_61 : trial 4241461803096765 8149422586233600 61 67 = true := by decide +kernel

lemma row17 : success 4241461803096765 8149422586233600 61 21000 :=
  joinSuccess (certify part17_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_61 : trial 3810126704476755 7318601255750400 61 67 = true := by decide +kernel

lemma row18 : success 3810126704476755 7318601255750400 61 21000 :=
  joinSuccess (certify part18_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_61 : trial 1202845000305 2309658624000 61 941 = true := by decide +kernel

lemma row19 : success 1202845000305 2309658624000 61 21000 :=
  joinSuccess (certify part19_61) (tailSuccess (l:=941) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_61 : trial 70967855017995 136308353126400 61 251 = true := by decide +kernel

lemma row20 : success 70967855017995 136308353126400 61 21000 :=
  joinSuccess (certify part20_61) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_61 : trial 4187103446061705 8042231328768000 61 67 = true := by decide +kernel

lemma row21 : success 4187103446061705 8042231328768000 61 21000 :=
  joinSuccess (certify part21_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_61 : trial 63750785016165 122454678528000 61 251 = true := by decide +kernel

lemma row22 : success 63750785016165 122454678528000 61 21000 :=
  joinSuccess (certify part22_61) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_61 : trial 3761296315953735 7226866944460800 61 67 = true := by decide +kernel

lemma row23 : success 3761296315953735 7226866944460800 61 21000 :=
  joinSuccess (certify part23_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_61 : trial 3378791605856745 6490140733440000 61 67 = true := by decide +kernel

lemma row24 : success 3378791605856745 6490140733440000 61 21000 :=
  joinSuccess (certify part24_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_61 : trial 56533715014335 108553977100800 61 263 = true := by decide +kernel

lemma row25 : success 56533715014335 108553977100800 61 21000 :=
  joinSuccess (certify part25_61) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_61 : trial 3335489185845765 6406493881898880 61 67 = true := by decide +kernel

lemma row26 : success 3335489185845765 6406493881898880 61 21000 :=
  joinSuccess (certify part26_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_61 : trial 2996286895759755 5755371045177600 61 71 = true := by decide +kernel

lemma row27 : success 2996286895759755 5755371045177600 61 21000 :=
  joinSuccess (certify part27_61) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_61 : trial 2657084605673745 5102036945510400 61 73 = true := by decide +kernel

lemma row28 : success 2657084605673745 5102036945510400 61 21000 :=
  joinSuccess (certify part28_61) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_61 : trial 10345882755 19909048320 61 3863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_3863 : trial 10345882755 19909048320 3863 4591 = true := by decide +kernel

lemma row29 : success 10345882755 19909048320 61 21000 :=
  joinSuccess (certify part29_61) (joinSuccess (certify part29_3863) (tailSuccess (l:=4591) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_61 : trial 610407082545 1174965668352 61 1181 = true := by decide +kernel

lemma row30 : success 610407082545 1174965668352 61 21000 :=
  joinSuccess (certify part30_61) (tailSuccess (l:=1181) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_61 : trial 36014017870155 69323306250240 61 307 = true := by decide +kernel

lemma row31 : success 36014017870155 69323306250240 61 21000 :=
  joinSuccess (certify part31_61) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_61 : trial 2124827054339145 4090075400581632 61 79 = true := by decide +kernel

lemma row32 : success 2124827054339145 4090075400581632 61 21000 :=
  joinSuccess (certify part32_61) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_61 : trial 548331786015 1055548247040 61 1223 = true := by decide +kernel

lemma row33 : success 548331786015 1055548247040 61 21000 :=
  joinSuccess (certify part33_61) (tailSuccess (l:=1223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_61 : trial 32351575374885 62294939046144 61 317 = true := by decide +kernel

lemma row34 : success 32351575374885 62294939046144 61 21000 :=
  joinSuccess (certify part34_61) (tailSuccess (l:=317) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_61 : trial 1908742947118215 3675418996193280 61 83 = true := by decide +kernel

lemma row35 : success 1908742947118215 3675418996193280 61 21000 :=
  joinSuccess (certify part35_61) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_61 : trial 29061584658795 55944425779200 61 331 = true := by decide +kernel

lemma row36 : success 29061584658795 55944425779200 61 21000 :=
  joinSuccess (certify part36_61) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_61 : trial 1714633494868905 3301653528069120 61 89 = true := by decide +kernel

lemma row37 : success 1714633494868905 3301653528069120 61 21000 :=
  joinSuccess (certify part37_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_61 : trial 1540263986916135 2965054934983680 61 89 = true := by decide +kernel

lemma row38 : success 1540263986916135 2965054934983680 61 21000 :=
  joinSuccess (certify part38_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_61 : trial 486256489485 936140042880 61 1277 = true := by decide +kernel

lemma row39 : success 486256489485 936140042880 61 21000 :=
  joinSuccess (certify part39_61) (tailSuccess (l:=1277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_61 : trial 28689132879615 55247864863968 61 331 = true := by decide +kernel

lemma row40 : success 28689132879615 55247864863968 61 21000 :=
  joinSuccess (certify part40_61) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_61 : trial 1692658839897285 3259639629308160 61 89 = true := by decide +kernel

lemma row41 : success 1692658839897285 3259639629308160 61 21000 :=
  joinSuccess (certify part41_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_61 : trial 25771593942705 49632758199360 61 347 = true := by decide +kernel

lemma row42 : success 25771593942705 49632758199360 61 21000 :=
  joinSuccess (certify part42_61) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_61 : trial 1520524042619595 2929159946398896 61 89 = true := by decide +kernel

lemma row43 : success 1520524042619595 2929159946398896 61 21000 :=
  joinSuccess (certify part43_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_61 : trial 1365894478963365 2630553520492800 61 97 = true := by decide +kernel

lemma row44 : success 1365894478963365 2630553520492800 61 21000 :=
  joinSuccess (certify part44_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_61 : trial 22854055005795 43998996787200 61 353 = true := by decide +kernel

lemma row45 : success 22854055005795 43998996787200 61 21000 :=
  joinSuccess (certify part45_61) (tailSuccess (l:=353) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_61 : trial 1348389245341905 2596674127057920 61 97 = true := by decide +kernel

lemma row46 : success 1348389245341905 2596674127057920 61 21000 :=
  joinSuccess (certify part46_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_61 : trial 1211264915307135 2332761625958400 61 97 = true := by decide +kernel

lemma row47 : success 1211264915307135 2332761625958400 61 21000 :=
  joinSuccess (certify part47_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_61 : trial 1074140585272365 2067953263770240 61 101 = true := by decide +kernel

lemma row48 : success 1074140585272365 2067953263770240 61 21000 :=
  joinSuccess (certify part48_61) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_61 : trial 196571772345 378324172800 61 1721 = true := by decide +kernel

lemma row49 : success 196571772345 378324172800 61 21000 :=
  joinSuccess (certify part49_61) (tailSuccess (l:=1721) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_61 : trial 11597734568355 22327431598080 61 443 = true := by decide +kernel

lemma row50 : success 11597734568355 22327431598080 61 21000 :=
  joinSuccess (certify part50_61) (tailSuccess (l:=443) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_61 : trial 684266339532945 1317324769689600 61 127 = true := by decide +kernel

lemma row51 : success 684266339532945 1317324769689600 61 21000 :=
  joinSuccess (certify part51_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_61 : trial 10418303934285 20058187161600 61 461 = true := by decide +kernel

lemma row52 : success 10418303934285 20058187161600 61 21000 :=
  joinSuccess (certify part52_61) (tailSuccess (l:=461) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_61 : trial 614679932122815 1183767345653760 61 127 = true := by decide +kernel

lemma row53 : success 614679932122815 1183767345653760 61 21000 :=
  joinSuccess (certify part53_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_61 : trial 552170108517105 1063090925568000 61 127 = true := by decide +kernel

lemma row54 : success 552170108517105 1063090925568000 61 21000 :=
  joinSuccess (certify part54_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_61 : trial 9238873300215 17789117875200 61 479 = true := by decide +kernel

lemma row55 : success 9238873300215 17789117875200 61 21000 :=
  joinSuccess (certify part55_61) (tailSuccess (l:=479) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_61 : trial 545093524712685 1049854439934720 61 127 = true := by decide +kernel

lemma row56 : success 545093524712685 1049854439934720 61 21000 :=
  joinSuccess (certify part56_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_61 : trial 489660284911395 943152675494400 61 127 = true := by decide +kernel

lemma row57 : success 489660284911395 943152675494400 61 21000 :=
  joinSuccess (certify part57_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_61 : trial 434227045110105 836096421888000 61 137 = true := by decide +kernel

lemma row58 : success 434227045110105 836096421888000 61 21000 :=
  joinSuccess (certify part58_61) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_61 : trial 3734863674555 7188211537920 61 647 = true := by decide +kernel

lemma row59 : success 3734863674555 7188211537920 61 21000 :=
  joinSuccess (certify part59_61) (tailSuccess (l:=647) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_61 : trial 220356956798745 424224284262912 61 167 = true := by decide +kernel

lemma row60 : success 220356956798745 424224284262912 61 21000 :=
  joinSuccess (certify part60_61) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_61 : trial 197947774751415 381108326538240 61 173 = true := by decide +kernel

lemma row61 : success 197947774751415 381108326538240 61 21000 :=
  joinSuccess (certify part61_61) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_61 : trial 175538592704085 337995696689280 61 179 = true := by decide +kernel

lemma row62 : success 175538592704085 337995696689280 61 21000 :=
  joinSuccess (certify part62_61) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_61 : trial 70962409816545 136576071475200 61 251 = true := by decide +kernel

lemma row63 : success 70962409816545 136576071475200 61 21000 :=
  joinSuccess (certify part63_61) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_61 : trial 4186782179176155 8060264484894720 61 67 = true := by decide +kernel

lemma row64 : success 4186782179176155 8060264484894720 61 21000 :=
  joinSuccess (certify part64_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_61 : trial 3761007720276885 7241060974694400 61 67 = true := by decide +kernel

lemma row65 : success 3761007720276885 7241060974694400 61 21000 :=
  joinSuccess (certify part65_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_61 : trial 3335233261377615 6421920694156800 61 67 = true := by decide +kernel

lemma row66 : success 3335233261377615 6421920694156800 61 21000 :=
  joinSuccess (certify part66_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_61 : trial 1348285786514355 2594945410283520 61 97 = true := by decide +kernel

lemma row67 : success 1348285786514355 2594945410283520 61 21000 :=
  joinSuccess (certify part67_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_61 : trial 7078761885 13660876800 61 3863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_3863 : trial 7078761885 13660876800 3863 5209 = true := by decide +kernel

lemma row68 : success 7078761885 13660876800 61 21000 :=
  joinSuccess (certify part68_61) (joinSuccess (certify part68_3863) (tailSuccess (l:=5209) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_61 : trial 417646951215 806219412480 61 1361 = true := by decide +kernel

lemma row69 : success 417646951215 806219412480 61 21000 :=
  joinSuccess (certify part69_61) (tailSuccess (l:=1361) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_61 : trial 24641170121685 47567173017600 61 347 = true := by decide +kernel

lemma row70 : success 24641170121685 47567173017600 61 21000 :=
  joinSuccess (certify part70_61) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_61 : trial 1453829037179415 2806463435719680 61 89 = true := by decide +kernel

lemma row71 : success 1453829037179415 2806463435719680 61 21000 :=
  joinSuccess (certify part71_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_61 : trial 375174379905 724279449600 61 1399 = true := by decide +kernel

lemma row72 : success 375174379905 724279449600 61 21000 :=
  joinSuccess (certify part72_61) (tailSuccess (l:=1399) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_61 : trial 22135288414395 42744558850560 61 359 = true := by decide +kernel

lemma row73 : success 22135288414395 42744558850560 61 21000 :=
  joinSuccess (certify part73_61) (tailSuccess (l:=359) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_61 : trial 1305982016449305 2521941043507200 61 97 = true := by decide +kernel

lemma row74 : success 1305982016449305 2521941043507200 61 21000 :=
  joinSuccess (certify part74_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_61 : trial 19884242134965 38387063808000 61 373 = true := by decide +kernel

lemma row75 : success 19884242134965 38387063808000 61 21000 :=
  joinSuccess (certify part75_61) (tailSuccess (l:=373) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_61 : trial 1173170285962935 2265476549068800 61 97 = true := by decide +kernel

lemma row76 : success 1173170285962935 2265476549068800 61 21000 :=
  joinSuccess (certify part76_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_61 : trial 1053864833153145 2034514634803200 61 101 = true := by decide +kernel

lemma row77 : success 1053864833153145 2034514634803200 61 21000 :=
  joinSuccess (certify part77_61) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_61 : trial 332701808595 642345811200 61 1447 = true := by decide +kernel

lemma row78 : success 332701808595 642345811200 61 21000 :=
  joinSuccess (certify part78_61) (tailSuccess (l:=1447) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_61 : trial 19629406707105 37909108624320 61 373 = true := by decide +kernel

lemma row79 : success 19629406707105 37909108624320 61 21000 :=
  joinSuccess (certify part79_61) (tailSuccess (l:=373) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_61 : trial 1158134995719195 2236648114598400 61 97 = true := by decide +kernel

lemma row80 : success 1158134995719195 2236648114598400 61 21000 :=
  joinSuccess (certify part80_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_61 : trial 17633195855535 34056223286400 61 389 = true := by decide +kernel

lemma row81 : success 17633195855535 34056223286400 61 21000 :=
  joinSuccess (certify part81_61) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_61 : trial 1040358555476565 2009884777619040 61 101 = true := by decide +kernel

lemma row82 : success 1040358555476565 2009884777619040 61 21000 :=
  joinSuccess (certify part82_61) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_61 : trial 934559380343355 1804991729472000 61 103 = true := by decide +kernel

lemma row83 : success 934559380343355 1804991729472000 61 21000 :=
  joinSuccess (certify part83_61) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_61 : trial 15636985003965 30190537728000 61 401 = true := by decide +kernel

lemma row84 : success 15636985003965 30190537728000 61 21000 :=
  joinSuccess (certify part84_61) (tailSuccess (l:=401) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_61 : trial 922582115233935 1781744901580800 61 103 = true := by decide +kernel

lemma row85 : success 922582115233935 1781744901580800 61 21000 :=
  joinSuccess (certify part85_61) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_61 : trial 828760205210145 1600657583616000 61 107 = true := by decide +kernel

lemma row86 : success 828760205210145 1600657583616000 61 21000 :=
  joinSuccess (certify part86_61) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_61 : trial 734938295186355 1418955557817600 61 113 = true := by decide +kernel

lemma row87 : success 734938295186355 1418955557817600 61 21000 :=
  joinSuccess (certify part87_61) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_61 : trial 134496475815 260239703040 61 1973 = true := by decide +kernel

lemma row88 : success 134496475815 260239703040 61 21000 :=
  joinSuccess (certify part88_61) (tailSuccess (l:=1973) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_61 : trial 7935292073085 15358479807744 61 503 = true := by decide +kernel

lemma row89 : success 7935292073085 15358479807744 61 21000 :=
  joinSuccess (certify part89_61) (tailSuccess (l:=503) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_61 : trial 468182232312015 906154645985280 61 131 = true := by decide +kernel

lemma row90 : success 468182232312015 906154645985280 61 21000 :=
  joinSuccess (certify part90_61) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_61 : trial 7128313218195 13797523514880 61 521 = true := by decide +kernel

lemma row91 : success 7128313218195 13797523514880 61 21000 :=
  joinSuccess (certify part91_61) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_61 : trial 420570479873505 814283846103168 61 137 = true := by decide +kernel

lemma row92 : success 420570479873505 814283846103168 61 21000 :=
  joinSuccess (certify part92_61) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_61 : trial 377800600564335 731273565542400 61 139 = true := by decide +kernel

lemma row93 : success 377800600564335 731273565542400 61 21000 :=
  joinSuccess (certify part93_61) (tailSuccess (l:=139) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_61 : trial 6321334363305 12236687703360 61 541 = true := by decide +kernel

lemma row94 : success 6321334363305 12236687703360 61 21000 :=
  joinSuccess (certify part94_61) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_61 : trial 372958727434995 722168519293296 61 139 = true := by decide +kernel

lemma row95 : success 372958727434995 722168519293296 61 21000 :=
  joinSuccess (certify part95_61) (tailSuccess (l:=139) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_61 : trial 335030721255165 648771053605920 61 149 = true := by decide +kernel

lemma row96 : success 335030721255165 648771053605920 61 21000 :=
  joinSuccess (certify part96_61) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_61 : trial 297102715075335 575129743718400 61 151 = true := by decide +kernel

lemma row97 : success 297102715075335 575129743718400 61 21000 :=
  joinSuccess (certify part97_61) (tailSuccess (l:=151) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_61 : trial 2555433040485 4945237401600 61 733 = true := by decide +kernel

lemma row98 : success 2555433040485 4945237401600 61 21000 :=
  joinSuccess (certify part98_61) (tailSuccess (l:=733) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_61 : trial 150770549388615 291851427317760 61 191 = true := by decide +kernel

lemma row99 : success 150770549388615 291851427317760 61 21000 :=
  joinSuccess (certify part99_61) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_61 : trial 135437951145705 262189160755200 61 197 = true := by decide +kernel

lemma row100 : success 135437951145705 262189160755200 61 21000 :=
  joinSuccess (certify part100_61) (tailSuccess (l:=197) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part101_61 : trial 120105352902795 232529183654400 61 211 = true := by decide +kernel

lemma row101 : success 120105352902795 232529183654400 61 21000 :=
  joinSuccess (certify part101_61) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part102_61 : trial 48553227769215 93960193674240 61 277 = true := by decide +kernel

lemma row102 : success 48553227769215 93960193674240 61 21000 :=
  joinSuccess (certify part102_61) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part103_61 : trial 2864640438383685 5545217430008064 61 71 = true := by decide +kernel

lemma row103 : success 2864640438383685 5545217430008064 61 21000 :=
  joinSuccess (certify part103_61) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part104_61 : trial 2573321071768395 4981630268321280 61 73 = true := by decide +kernel

lemma row104 : success 2573321071768395 4981630268321280 61 21000 :=
  joinSuccess (certify part104_61) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part105_61 : trial 2282001705153105 4418086606724160 61 79 = true := by decide +kernel

lemma row105 : success 2282001705153105 4418086606724160 61 21000 :=
  joinSuccess (certify part105_61) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part106_61 : trial 922511327615085 1785244362854400 61 103 = true := by decide +kernel

lemma row106 : success 922511327615085 1785244362854400 61 21000 :=
  joinSuccess (certify part106_61) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part107_61 : trial 92023904505 177666048000 61 2221 = true := by decide +kernel

lemma row107 : success 92023904505 177666048000 61 21000 :=
  joinSuccess (certify part107_61) (tailSuccess (l:=2221) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part108_61 : trial 5429410365795 10485257932800 61 569 = true := by decide +kernel

lemma row108 : success 5429410365795 10485257932800 61 21000 :=
  joinSuccess (certify part108_61) (tailSuccess (l:=569) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part109_61 : trial 320335211581905 618633179136000 61 149 = true := by decide +kernel

lemma row109 : success 320335211581905 618633179136000 61 21000 :=
  joinSuccess (certify part109_61) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part110_61 : trial 4877266938765 9419590656000 61 593 = true := by decide +kernel

lemma row110 : success 4877266938765 9419590656000 61 21000 :=
  joinSuccess (certify part110_61) (tailSuccess (l:=593) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part111_61 : trial 287758749387135 555912841881600 61 157 = true := by decide +kernel

lemma row111 : success 287758749387135 555912841881600 61 21000 :=
  joinSuccess (certify part111_61) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part112_61 : trial 258495147754545 499241594880000 61 157 = true := by decide +kernel

lemma row112 : success 258495147754545 499241594880000 61 21000 :=
  joinSuccess (certify part112_61) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part113_61 : trial 4325123511735 8354005632000 61 617 = true := by decide +kernel

lemma row113 : success 4325123511735 8354005632000 61 21000 :=
  joinSuccess (certify part113_61) (tailSuccess (l:=617) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part114_61 : trial 255182287192365 493025565715200 61 163 = true := by decide +kernel

lemma row114 : success 255182287192365 493025565715200 61 21000 :=
  joinSuccess (certify part114_61) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part115_61 : trial 229231546121955 442917002304000 61 167 = true := by decide +kernel

lemma row115 : success 229231546121955 442917002304000 61 21000 :=
  joinSuccess (certify part115_61) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part116_61 : trial 203280805051545 392641966080000 61 173 = true := by decide +kernel

lemma row116 : success 203280805051545 392641966080000 61 21000 :=
  joinSuccess (certify part116_61) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part117_61 : trial 1748454185595 3384538214400 61 839 = true := by decide +kernel

lemma row117 : success 1748454185595 3384538214400 61 21000 :=
  joinSuccess (certify part117_61) (tailSuccess (l:=839) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part118_61 : trial 103158796950105 199744163619840 61 223 = true := by decide +kernel

lemma row118 : success 103158796950105 199744163619840 61 21000 :=
  joinSuccess (certify part118_61) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part119_61 : trial 92668071836535 179443201996800 61 223 = true := by decide +kernel

lemma row119 : success 92668071836535 179443201996800 61 21000 :=
  joinSuccess (certify part119_61) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part120_61 : trial 82177346722965 159143807289600 61 233 = true := by decide +kernel

lemma row120 : success 82177346722965 159143807289600 61 21000 :=
  joinSuccess (certify part120_61) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part121_61 : trial 4355399376317145 8437568893891200 61 67 = true := by decide +kernel

lemma row121 : success 4355399376317145 8437568893891200 61 21000 :=
  joinSuccess (certify part121_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part122_61 : trial 3862335295979355 7479829453824000 61 67 = true := by decide +kernel

lemma row122 : success 3862335295979355 7479829453824000 61 21000 :=
  joinSuccess (certify part122_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part123_61 : trial 33220629526305 64315109376000 61 313 = true := by decide +kernel

lemma row123 : success 33220629526305 64315109376000 61 21000 :=
  joinSuccess (certify part123_61) (tailSuccess (l:=313) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part124_61 : trial 1960017142051995 3795663371673600 61 83 = true := by decide +kernel

lemma row124 : success 1960017142051995 3795663371673600 61 21000 :=
  joinSuccess (certify part124_61) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part125_61 : trial 1760693364894165 3409891817472000 61 83 = true := by decide +kernel

lemma row125 : success 1760693364894165 3409891817472000 61 21000 :=
  joinSuccess (certify part125_61) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part126_61 : trial 1561369587736335 3024150038784000 61 89 = true := by decide +kernel

lemma row126 : success 1561369587736335 3024150038784000 61 21000 :=
  joinSuccess (certify part126_61) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part127_61 : trial 631191960999795 1221995961446400 61 127 = true := by decide +kernel

lemma row127 : success 631191960999795 1221995961446400 61 21000 :=
  joinSuccess (certify part127_61) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part128_61 : trial 1196310758565 2309733273600 61 947 = true := by decide +kernel

lemma row128 : success 1196310758565 2309733273600 61 21000 :=
  joinSuccess (certify part128_61) (tailSuccess (l:=947) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part129_61 : trial 70582334755335 136312758696960 61 251 = true := by decide +kernel

lemma row129 : success 70582334755335 136312758696960 61 21000 :=
  joinSuccess (certify part129_61) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part130_61 : trial 4164357750564765 8042491258675200 61 67 = true := by decide +kernel

lemma row130 : success 4164357750564765 8042491258675200 61 21000 :=
  joinSuccess (certify part130_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part131_61 : trial 63404470203945 122458636339200 61 251 = true := by decide +kernel

lemma row131 : success 63404470203945 122458636339200 61 21000 :=
  joinSuccess (certify part131_61) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part132_61 : trial 3740863742032755 7227100521285120 61 67 = true := by decide +kernel

lemma row132 : success 3740863742032755 7227100521285120 61 21000 :=
  joinSuccess (certify part132_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part133_61 : trial 3360436920809085 6490350498816000 61 67 = true := by decide +kernel

lemma row133 : success 3360436920809085 6490350498816000 61 21000 :=
  joinSuccess (certify part133_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part134_61 : trial 56226605652555 108605583302400 61 263 = true := by decide +kernel

lemma row134 : success 56226605652555 108605583302400 61 21000 :=
  joinSuccess (certify part134_61) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part135_61 : trial 3317369733500745 6409539507896640 61 71 = true := by decide +kernel

lemma row135 : success 3317369733500745 6409539507896640 61 21000 :=
  joinSuccess (certify part135_61) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part136_61 : trial 2980010099585415 5758107129532800 61 71 = true := by decide +kernel

lemma row136 : success 2980010099585415 5758107129532800 61 21000 :=
  joinSuccess (certify part136_61) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part137_61 : trial 2642650465670085 5104510534656000 61 73 = true := by decide +kernel

lemma row137 : success 2642650465670085 5104510534656000 61 21000 :=
  joinSuccess (certify part137_61) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part138_61 : trial 22729904412735 44000418862080 61 359 = true := by decide +kernel

lemma row138 : success 22729904412735 44000418862080 61 21000 :=
  joinSuccess (certify part138_61) (tailSuccess (l:=359) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part139_61 : trial 1341064360351365 2596758053177088 61 97 = true := by decide +kernel

lemma row139 : success 1341064360351365 2596758053177088 61 21000 :=
  joinSuccess (certify part139_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part140_61 : trial 1204684933874955 2332837022261760 61 97 = true := by decide +kernel

lemma row140 : success 1204684933874955 2332837022261760 61 21000 :=
  joinSuccess (certify part140_61) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part141_61 : trial 1068305507398545 2068936361910720 61 101 = true := by decide +kernel

lemma row141 : success 1068305507398545 2068936361910720 61 21000 :=
  joinSuccess (certify part141_61) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part142_61 : trial 431868183841965 836123445043200 61 137 = true := by decide +kernel

lemma row142 : success 431868183841965 836123445043200 61 21000 :=
  joinSuccess (certify part142_61) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part143_61 : trial 15552039861345 30026607206400 61 401 = true := by decide +kernel

lemma row143 : success 15552039861345 30026607206400 61 21000 :=
  joinSuccess (certify part143_61) (tailSuccess (l:=401) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part144_61 : trial 917570351819355 1772070268631040 61 103 = true := by decide +kernel

lemma row144 : success 917570351819355 1772070268631040 61 21000 :=
  joinSuccess (certify part144_61) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part145_61 : trial 824258112651285 1591966230220800 61 107 = true := by decide +kernel

lemma row145 : success 824258112651285 1591966230220800 61 21000 :=
  joinSuccess (certify part145_61) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part146_61 : trial 730945873483215 1411876093017600 61 113 = true := by decide +kernel

lemma row146 : success 730945873483215 1411876093017600 61 21000 :=
  joinSuccess (certify part146_61) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part147_61 : trial 295488757365555 572006867281920 61 151 = true := by decide +kernel

lemma row147 : success 295488757365555 572006867281920 61 21000 :=
  joinSuccess (certify part147_61) (tailSuccess (l:=151) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part148_61 : trial 202176518197485 390345968332800 61 173 = true := by decide +kernel

lemma row148 : success 202176518197485 390345968332800 61 21000 :=
  joinSuccess (certify part148_61) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part149_61 : trial 3841353845752215 7436090696739840 61 67 = true := by decide +kernel

lemma row149 : success 3841353845752215 7436090696739840 61 21000 :=
  joinSuccess (certify part149_61) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part150_61 : trial 2628294736567305 5074497662976000 61 73 = true := by decide +kernel

lemma row150 : success 2628294736567305 5074497662976000 61 21000 :=
  joinSuccess (certify part150_61) (tailSuccess (l:=73) (by decide))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  change 47 = p4 at ep4
  subst p4
  obtain ⟨⟨p5,e5⟩,zs5,⟨_,ep5,le5,_⟩,h6,rfl⟩ := List.forall₂_cons_left_iff.mp h5
  change 53 = p5 at ep5
  subst p5
  obtain ⟨⟨p6,e6⟩,zs6,⟨_,ep6,le6,_⟩,h7,rfl⟩ := List.forall₂_cons_left_iff.mp h6
  change 59 = p6 at ep6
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
  change 61 ≤ a at ha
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
