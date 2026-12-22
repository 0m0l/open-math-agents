import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 43, 47, 59

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 69. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 149 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two through four A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 68 factorial.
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

def small : List ℕ := [57, 47, 43, 39, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 211)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 212, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [147260165, 88356099, 33983115, 29452033, 23251605, 11327705, 10273965, 9399585, 7750535, 7487805, 6796623, 4650321, 3424655, 3133195, 2495935, 2265541, 2054793, 1879917, 1788585, 1550107, 1497561, 790305, 723045, 684931, 626639, 596195, 575985, 540735, 499187, 494715, 394095, 357717, 263435, 241015, 218595, 191995, 180245, 174135, 164905, 159315, 158061, 144609, 131365, 119239, 115197, 108147, 98943, 78819, 72865, 58045, 53105, 52687, 48203, 43719, 41595, 38399, 38055, 36049, 34827, 32981, 31863, 30315, 26273, 16815, 14573, 13865, 13395, 12685, 12255, 11609, 11505, 10621, 10105, 9165, 8385, 8319, 7611, 6063, 5605, 4465, 4085, 3835, 3705, 3363, 3055, 2795, 2773, 2679, 2537, 2451, 2301, 2021, 1833, 1677, 1235, 1121, 893, 885, 817, 767, 741, 705, 645, 611, 559, 295, 285, 247, 235, 215, 195, 177, 141, 129, 95, 65, 59]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 57 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 212, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
    (lo : 31 ≤ e) (hi : e ≤ 409777874) :
    Rep ((441780495 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 409777874 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 441780495 ∧ x < 441780495 := by decide +kernel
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

lemma global_cover {b c d : ℕ} (hb : 69 ≤ b) (bc : b < c) (hd : 69 ≤ d)
    (lim : 441780495*b*c*d < 10^21) :
    Covers (441780495*b*c*d) (409777874*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 520000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 441780495 hb) hc)
    omega
  have cu : c ≤ 520000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 441780495 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 441780495 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 441780495 409777874 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have hbl := Nat.mul_le_mul_left 409777874 hb
  have second := grow_factor first (show 58 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 409777874 hb) hc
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

def band (i : ℕ) := (List.range' (69 + 256*i) 256).filter fun p => Nat.gcd p (68!) == 1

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
  let i := (a-69)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 69)/256+1)-i)).all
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

lemma final_step {n s b c k : ℕ} (lo : 69 ≤ b) (bc : b < c) (hs : 30 < s)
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

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 69 ≤ p) : p ∈ band ((p-69)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-69)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 69 ≤ a) (hab : a < b) (pb : b.Prime)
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
  have row := List.all_eq_true.mp ok ((b-69)/256)
    (List.mem_range'.mpr ⟨(b-69)/256-(a-69)/256,by omega,by omega⟩)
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
    (ha : 69 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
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
  obtain ⟨l,t⟩ := final_step (by omega : 69 ≤ b) bc lb sb hz lim eqn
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
  ∀ a : ℕ, 69 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (68!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (68!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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
  (15*13^i*19^j*43^k*47^l*59^m,24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 59 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 69 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(441780495,851558400),
  (26065049205,50256138240),
  (1537837903095,2965126348800),
  (90732436282605,174942468771840),
  (20763683265,40040985600),
  (1225057312635,2363085500160),
  (72278381445465,139422711859200),
  (975893113455,1881944064000),
  (57577693693845,111066065510400),
  (45866976332385,88451388748800),
  (2706151603610715,5220106125991680),
  (2155747887622095,4157215288934400),
  (18996561285,36636364800),
  (1120797115815,2162156129280),
  (66127029833085,127567822233600),
  (892838380395,1722672403200),
  (52677464443305,101666382995520),
  (41963403878565,80966366208000),
  (2475840828835335,4778365045708800),
  (1972279982292555,3805419975033600),
  (816852135255,1575383040000),
  (48194275980045,92973855744000),
  (2843462282822655,5485483745280000),
  (38392050356985,74075823360000),
  (2265130971062115,4371708175296000),
  (1804426366778295,3481596518400000),
  (35124641815965,67741490073600),
  (2072353867141935,3997876939176960),
  (1650858165350355,3185261314502400),
  (1510359598086495,2912884092518400),
  (8393829405,16222187520),
  (495235934895,957379433472),
  (29218920158805,56485656944640),
  (1723916289369495,3332654030103552),
  (394509982035,762780775680),
  (23276088940065,45016778778048),
  (1373289247463835,2656002660917760),
  (18541969155645,35851034419200),
  (1093976180183055,2115808547973120),
  (871472550315315,1684998955664640),
  (360934664415,697922749440),
  (21295145200485,41189074262784),
  (1256413566828615,2430167013550080),
  (16963929227505,32816909280960),
  (1000871824422795,1936744596064656),
  (797304673692735,1542409276262400),
  (15520190569845,30011046912000),
  (915691243620855,1771151951923200),
  (729448956782715,1411144435008000),
  (667368194503335,1290475385902080),
  (159482758695,308264140800),
  (9409482763005,18192722042880),
  (555159483017295,1073375738265600),
  (7495689658665,14494836787200),
  (442245689861235,855436951057920),
  (352297413957255,681263751168000),
  (6857758623885,13262364057600),
  (404607758809215,782700518799360),
  (322314655322595,623607409958400),
  (294883620827055,570288660480000),
  (3030172415205,5857061253120),
  (178780172497095,345664231621632),
  (142418103514635,275403901006080),
  (130297413853815,251986748912640),
  (57573275888895,111284206387200),
  (2705943966778065,5232676121164800),
  (2475650863222485,4787750061158400),
  (1093892241889005,2114399963934720),
  (5743146435,11131084800),
  (338845639665,656919521280),
  (19991892740235,38758437273600),
  (1179521671673865,2286747984660480),
  (269927882445,523392883200),
  (15925745064255,30888903323520),
  (939618958791045,1822454019302400),
  (12686610474915,24599697408000),
  (748510018019985,1451792142028800),
  (596270692321005,1156186010073600),
  (246955296705,478889625600),
  (14570362505595,28262469404160),
  (859651387830105,1667493676339200),
  (11606898945135,22517789270400),
  (684807037762965,1328924863441440),
  (545524250421345,1058346072576000),
  (10619077758315,20592506880000),
  (626525587740585,1215301114368000),
  (499096654640805,968276833920000),
  (456620343607545,885478048819200),
  (109119782265,212047165440),
  (6438067153635,12514316880384),
  (379845962064465,738348230062080),
  (5128629766455,9970634424960),
  (302589156220845,588433608313056),
  (241045599023385,468624235622400),
  (4692150637395,9122847367680),
  (276836887606305,538400042149248),
  (220531079957565,428963885601120),
  (201762477407985,392287256064000),
  (2073275863035,4029452697600),
  (122323275919065,237804866703360),
  (97443965562645,189468223718400),
  (89150862110505,173358044467200),
  (39392241397665,76560157808640),
  (2324142242462235,4518325313339904),
  (1851435345690255,3599922420293760),
  (1693866380099595,3293826789358080),
  (748452586555635,1454643554918400),
  (74660903655,144764928000),
  (4404993315645,8543543500800),
  (259894605623055,504071479296000),
  (3509062471785,6806967552000),
  (207034685835315,401724535027200),
  (164925936173895,319930490880000),
  (3210418857165,6228182016000),
  (189414712572735,367566541977600),
  (150889686286755,292854308544000),
  (138048010858095,267815116800000),
  (1418557169445,2757771878400),
  (83694872997255,162754503690240),
  (66672186963915,129672731865600),
  (60997958286135,118646867404800),
  (2866904039448345,5578874577763200),
  (2622912206303805,5101877975040000),
  (26952586219455,52404903936000),
  (1590202586947845,3092762747289600),
  (1266771552314385,2464122253824000),
  (1158961207436565,2254601889792000),
  (512099138169645,995700413030400),
  (970591747515,1882004889600),
  (57264913103385,111069655234560),
  (45617812133205,88493438246400),
  (2691450915859095,5222587747175040),
  (2144037170260635,4159230806016000),
  (41735445143145,80968983091200),
  (2462391263445555,4778519485432320),
  (1961565921727815,3807229059100800),
  (1794624141155235,3481709045760000),
  (18441243202785,35852193146880),
  (1088033348964315,2115876932218368),
  (866738430530895,1685799998593920),
  (792973457719755,1542459127887360),
  (350383620852915,681285770035200),
  (12617692717695,24466124390400),
  (744443870344005,1443909107773440),
  (593031557731665,1150417557273600),
  (542560786860885,1052599397068800),
  (239736161636205,466079669637120),
  (164030005330035,318059677900800),
  (2132390069290455,4134775873536000)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6, 7]) (hj : j ∈ [1, 2, 3, 4, 5, 6]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3, 4])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7], ∀ j ∈ [1, 2, 3, 4, 5, 6], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3, 4],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 69 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 69 21000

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
    total (15*13^i*19^j*43^k*47^l*59^m) = 24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 59 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 43 by decide).mul_left ((show Coprime 13 43 by decide).pow_left i)).mul_left ((show Coprime 19 43 by decide).pow_left j))
  have h3 := ((((show Coprime 15 47 by decide).mul_left ((show Coprime 13 47 by decide).pow_left i)).mul_left ((show Coprime 19 47 by decide).pow_left j)).mul_left ((show Coprime 43 47 by decide).pow_left k))
  have h4 := (((((show Coprime 15 59 by decide).mul_left ((show Coprime 13 59 by decide).pow_left i)).mul_left ((show Coprime 19 59 by decide).pow_left j)).mul_left ((show Coprime 43 59 by decide).pow_left k)).mul_left ((show Coprime 47 59 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 69 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*43^k*47^l*59^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 69 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6, 7] ∧ j ∈ [1, 2, 3, 4, 5, 6] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3, 4] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3 ∨ x=4) ∧ (y=1 ∨ y=2 ∨ y=3 ∨ y=4) ∧ (z=1 ∨ z=2 ∨ z=3 ∨ z=4) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 43^k) (hv : v ≤ 47^l) (hw : w ≤ 59^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      15*o*d*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 ho) hd) hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have o := lower (by decide : 0 < 13) hi
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 43) hk
  have v := lower (by decide : 0 < 47) hl
  have w := lower (by decide : 0 < 59) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 69 ≤ t) (he : 5 ≤ i) : 69^5 ≤ t^i :=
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
    have t := bd o d (Nat.pow_le_pow_right (by decide : 0 < 43) he) v w p q r
    norm_num at t
  have upl : l < 6 := by
    by_contra! he
    have t := bd o d u (Nat.pow_le_pow_right (by decide : 0 < 47) he) w p q r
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

lemma feasible {n s a : ℕ} (ha : 69 ≤ a) (h : s < 2*n)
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
    (ha : 69 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*43^(k-1)*47^(l-1)*59^(m-1)*b^(y-1)*c^(z-1)
  have dp : 69 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z = 441780495*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 69 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3 ∨ z=4) :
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
    (ha : 69 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*47^l*59^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*43^k*47^l*59^m
  let S := 24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 59 m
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
lemma part0_69 : trial 441780495 851558400 69 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3877 : trial 441780495 851558400 3877 7681 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7681 : trial 441780495 851558400 7681 11483 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11483 : trial 441780495 851558400 11483 13147 = true := by decide +kernel

lemma row0 : success 441780495 851558400 69 21000 :=
  joinSuccess (certify part0_69) (joinSuccess (certify part0_3877) (joinSuccess (certify part0_7681) (joinSuccess (certify part0_11483) (tailSuccess (l:=13147) (by decide)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_69 : trial 26065049205 50256138240 69 3373 = true := by decide +kernel

lemma row1 : success 26065049205 50256138240 69 21000 :=
  joinSuccess (certify part1_69) (tailSuccess (l:=3373) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_69 : trial 1537837903095 2965126348800 69 877 = true := by decide +kernel

lemma row2 : success 1537837903095 2965126348800 69 21000 :=
  joinSuccess (certify part2_69) (tailSuccess (l:=877) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_69 : trial 90732436282605 174942468771840 69 223 = true := by decide +kernel

lemma row3 : success 90732436282605 174942468771840 69 21000 :=
  joinSuccess (certify part3_69) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_69 : trial 20763683265 40040985600 69 3643 = true := by decide +kernel

lemma row4 : success 20763683265 40040985600 69 21000 :=
  joinSuccess (certify part4_69) (tailSuccess (l:=3643) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_69 : trial 1225057312635 2363085500160 69 937 = true := by decide +kernel

lemma row5 : success 1225057312635 2363085500160 69 21000 :=
  joinSuccess (certify part5_69) (tailSuccess (l:=937) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_69 : trial 72278381445465 139422711859200 69 241 = true := by decide +kernel

lemma row6 : success 72278381445465 139422711859200 69 21000 :=
  joinSuccess (certify part6_69) (tailSuccess (l:=241) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_69 : trial 975893113455 1881944064000 69 1009 = true := by decide +kernel

lemma row7 : success 975893113455 1881944064000 69 21000 :=
  joinSuccess (certify part7_69) (tailSuccess (l:=1009) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_69 : trial 57577693693845 111066065510400 69 263 = true := by decide +kernel

lemma row8 : success 57577693693845 111066065510400 69 21000 :=
  joinSuccess (certify part8_69) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_69 : trial 45866976332385 88451388748800 69 281 = true := by decide +kernel

lemma row9 : success 45866976332385 88451388748800 69 21000 :=
  joinSuccess (certify part9_69) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_69 : trial 2706151603610715 5220106125991680 69 73 = true := by decide +kernel

lemma row10 : success 2706151603610715 5220106125991680 69 21000 :=
  joinSuccess (certify part10_69) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_69 : trial 2155747887622095 4157215288934400 69 79 = true := by decide +kernel

lemma row11 : success 2155747887622095 4157215288934400 69 21000 :=
  joinSuccess (certify part11_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_69 : trial 18996561285 36636364800 69 3761 = true := by decide +kernel

lemma row12 : success 18996561285 36636364800 69 21000 :=
  joinSuccess (certify part12_69) (tailSuccess (l:=3761) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_69 : trial 1120797115815 2162156129280 69 967 = true := by decide +kernel

lemma row13 : success 1120797115815 2162156129280 69 21000 :=
  joinSuccess (certify part13_69) (tailSuccess (l:=967) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_69 : trial 66127029833085 127567822233600 69 251 = true := by decide +kernel

lemma row14 : success 66127029833085 127567822233600 69 21000 :=
  joinSuccess (certify part14_69) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_69 : trial 892838380395 1722672403200 69 1039 = true := by decide +kernel

lemma row15 : success 892838380395 1722672403200 69 21000 :=
  joinSuccess (certify part15_69) (tailSuccess (l:=1039) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_69 : trial 52677464443305 101666382995520 69 269 = true := by decide +kernel

lemma row16 : success 52677464443305 101666382995520 69 21000 :=
  joinSuccess (certify part16_69) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_69 : trial 41963403878565 80966366208000 69 293 = true := by decide +kernel

lemma row17 : success 41963403878565 80966366208000 69 21000 :=
  joinSuccess (certify part17_69) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_69 : trial 2475840828835335 4778365045708800 69 79 = true := by decide +kernel

lemma row18 : success 2475840828835335 4778365045708800 69 21000 :=
  joinSuccess (certify part18_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_69 : trial 1972279982292555 3805419975033600 69 83 = true := by decide +kernel

lemma row19 : success 1972279982292555 3805419975033600 69 21000 :=
  joinSuccess (certify part19_69) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_69 : trial 816852135255 1575383040000 69 1087 = true := by decide +kernel

lemma row20 : success 816852135255 1575383040000 69 21000 :=
  joinSuccess (certify part20_69) (tailSuccess (l:=1087) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_69 : trial 48194275980045 92973855744000 69 277 = true := by decide +kernel

lemma row21 : success 48194275980045 92973855744000 69 21000 :=
  joinSuccess (certify part21_69) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_69 : trial 2843462282822655 5485483745280000 69 71 = true := by decide +kernel

lemma row22 : success 2843462282822655 5485483745280000 69 21000 :=
  joinSuccess (certify part22_69) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_69 : trial 38392050356985 74075823360000 69 307 = true := by decide +kernel

lemma row23 : success 38392050356985 74075823360000 69 21000 :=
  joinSuccess (certify part23_69) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_69 : trial 2265130971062115 4371708175296000 69 79 = true := by decide +kernel

lemma row24 : success 2265130971062115 4371708175296000 69 21000 :=
  joinSuccess (certify part24_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_69 : trial 1804426366778295 3481596518400000 69 83 = true := by decide +kernel

lemma row25 : success 1804426366778295 3481596518400000 69 21000 :=
  joinSuccess (certify part25_69) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_69 : trial 35124641815965 67741490073600 69 307 = true := by decide +kernel

lemma row26 : success 35124641815965 67741490073600 69 21000 :=
  joinSuccess (certify part26_69) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_69 : trial 2072353867141935 3997876939176960 69 79 = true := by decide +kernel

lemma row27 : success 2072353867141935 3997876939176960 69 21000 :=
  joinSuccess (certify part27_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_69 : trial 1650858165350355 3185261314502400 69 89 = true := by decide +kernel

lemma row28 : success 1650858165350355 3185261314502400 69 21000 :=
  joinSuccess (certify part28_69) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_69 : trial 1510359598086495 2912884092518400 69 89 = true := by decide +kernel

lemma row29 : success 1510359598086495 2912884092518400 69 21000 :=
  joinSuccess (certify part29_69) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_69 : trial 8393829405 16222187520 69 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_3877 : trial 8393829405 16222187520 3877 4931 = true := by decide +kernel

lemma row30 : success 8393829405 16222187520 69 21000 :=
  joinSuccess (certify part30_69) (joinSuccess (certify part30_3877) (tailSuccess (l:=4931) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_69 : trial 495235934895 957379433472 69 1277 = true := by decide +kernel

lemma row31 : success 495235934895 957379433472 69 21000 :=
  joinSuccess (certify part31_69) (tailSuccess (l:=1277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_69 : trial 29218920158805 56485656944640 69 331 = true := by decide +kernel

lemma row32 : success 29218920158805 56485656944640 69 21000 :=
  joinSuccess (certify part32_69) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_69 : trial 1723916289369495 3332654030103552 69 89 = true := by decide +kernel

lemma row33 : success 1723916289369495 3332654030103552 69 21000 :=
  joinSuccess (certify part33_69) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_69 : trial 394509982035 762780775680 69 1367 = true := by decide +kernel

lemma row34 : success 394509982035 762780775680 69 21000 :=
  joinSuccess (certify part34_69) (tailSuccess (l:=1367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_69 : trial 23276088940065 45016778778048 69 353 = true := by decide +kernel

lemma row35 : success 23276088940065 45016778778048 69 21000 :=
  joinSuccess (certify part35_69) (tailSuccess (l:=353) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_69 : trial 1373289247463835 2656002660917760 69 97 = true := by decide +kernel

lemma row36 : success 1373289247463835 2656002660917760 69 21000 :=
  joinSuccess (certify part36_69) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_69 : trial 18541969155645 35851034419200 69 379 = true := by decide +kernel

lemma row37 : success 18541969155645 35851034419200 69 21000 :=
  joinSuccess (certify part37_69) (tailSuccess (l:=379) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_69 : trial 1093976180183055 2115808547973120 69 101 = true := by decide +kernel

lemma row38 : success 1093976180183055 2115808547973120 69 21000 :=
  joinSuccess (certify part38_69) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_69 : trial 871472550315315 1684998955664640 69 107 = true := by decide +kernel

lemma row39 : success 871472550315315 1684998955664640 69 21000 :=
  joinSuccess (certify part39_69) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_69 : trial 360934664415 697922749440 69 1409 = true := by decide +kernel

lemma row40 : success 360934664415 697922749440 69 21000 :=
  joinSuccess (certify part40_69) (tailSuccess (l:=1409) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_69 : trial 21295145200485 41189074262784 69 367 = true := by decide +kernel

lemma row41 : success 21295145200485 41189074262784 69 21000 :=
  joinSuccess (certify part41_69) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_69 : trial 1256413566828615 2430167013550080 69 97 = true := by decide +kernel

lemma row42 : success 1256413566828615 2430167013550080 69 21000 :=
  joinSuccess (certify part42_69) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_69 : trial 16963929227505 32816909280960 69 397 = true := by decide +kernel

lemma row43 : success 16963929227505 32816909280960 69 21000 :=
  joinSuccess (certify part43_69) (tailSuccess (l:=397) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_69 : trial 1000871824422795 1936744596064656 69 101 = true := by decide +kernel

lemma row44 : success 1000871824422795 1936744596064656 69 21000 :=
  joinSuccess (certify part44_69) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_69 : trial 797304673692735 1542409276262400 69 109 = true := by decide +kernel

lemma row45 : success 797304673692735 1542409276262400 69 21000 :=
  joinSuccess (certify part45_69) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_69 : trial 15520190569845 30011046912000 69 401 = true := by decide +kernel

lemma row46 : success 15520190569845 30011046912000 69 21000 :=
  joinSuccess (certify part46_69) (tailSuccess (l:=401) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_69 : trial 915691243620855 1771151951923200 69 103 = true := by decide +kernel

lemma row47 : success 915691243620855 1771151951923200 69 21000 :=
  joinSuccess (certify part47_69) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_69 : trial 729448956782715 1411144435008000 69 113 = true := by decide +kernel

lemma row48 : success 729448956782715 1411144435008000 69 21000 :=
  joinSuccess (certify part48_69) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_69 : trial 667368194503335 1290475385902080 69 127 = true := by decide +kernel

lemma row49 : success 667368194503335 1290475385902080 69 21000 :=
  joinSuccess (certify part49_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_69 : trial 159482758695 308264140800 69 1847 = true := by decide +kernel

lemma row50 : success 159482758695 308264140800 69 21000 :=
  joinSuccess (certify part50_69) (tailSuccess (l:=1847) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_69 : trial 9409482763005 18192722042880 69 479 = true := by decide +kernel

lemma row51 : success 9409482763005 18192722042880 69 21000 :=
  joinSuccess (certify part51_69) (tailSuccess (l:=479) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_69 : trial 555159483017295 1073375738265600 69 127 = true := by decide +kernel

lemma row52 : success 555159483017295 1073375738265600 69 21000 :=
  joinSuccess (certify part52_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_69 : trial 7495689658665 14494836787200 69 521 = true := by decide +kernel

lemma row53 : success 7495689658665 14494836787200 69 21000 :=
  joinSuccess (certify part53_69) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_69 : trial 442245689861235 855436951057920 69 137 = true := by decide +kernel

lemma row54 : success 442245689861235 855436951057920 69 21000 :=
  joinSuccess (certify part54_69) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_69 : trial 352297413957255 681263751168000 69 149 = true := by decide +kernel

lemma row55 : success 352297413957255 681263751168000 69 21000 :=
  joinSuccess (certify part55_69) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_69 : trial 6857758623885 13262364057600 69 541 = true := by decide +kernel

lemma row56 : success 6857758623885 13262364057600 69 21000 :=
  joinSuccess (certify part56_69) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_69 : trial 404607758809215 782700518799360 69 137 = true := by decide +kernel

lemma row57 : success 404607758809215 782700518799360 69 21000 :=
  joinSuccess (certify part57_69) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_69 : trial 322314655322595 623607409958400 69 149 = true := by decide +kernel

lemma row58 : success 322314655322595 623607409958400 69 21000 :=
  joinSuccess (certify part58_69) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_69 : trial 294883620827055 570288660480000 69 151 = true := by decide +kernel

lemma row59 : success 294883620827055 570288660480000 69 21000 :=
  joinSuccess (certify part59_69) (tailSuccess (l:=151) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_69 : trial 3030172415205 5857061253120 69 701 = true := by decide +kernel

lemma row60 : success 3030172415205 5857061253120 69 21000 :=
  joinSuccess (certify part60_69) (tailSuccess (l:=701) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_69 : trial 178780172497095 345664231621632 69 179 = true := by decide +kernel

lemma row61 : success 178780172497095 345664231621632 69 21000 :=
  joinSuccess (certify part61_69) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_69 : trial 142418103514635 275403901006080 69 193 = true := by decide +kernel

lemma row62 : success 142418103514635 275403901006080 69 21000 :=
  joinSuccess (certify part62_69) (tailSuccess (l:=193) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_69 : trial 130297413853815 251986748912640 69 199 = true := by decide +kernel

lemma row63 : success 130297413853815 251986748912640 69 21000 :=
  joinSuccess (certify part63_69) (tailSuccess (l:=199) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_69 : trial 57573275888895 111284206387200 69 263 = true := by decide +kernel

lemma row64 : success 57573275888895 111284206387200 69 21000 :=
  joinSuccess (certify part64_69) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_69 : trial 2705943966778065 5232676121164800 69 73 = true := by decide +kernel

lemma row65 : success 2705943966778065 5232676121164800 69 21000 :=
  joinSuccess (certify part65_69) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_69 : trial 2475650863222485 4787750061158400 69 79 = true := by decide +kernel

lemma row66 : success 2475650863222485 4787750061158400 69 21000 :=
  joinSuccess (certify part66_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_69 : trial 1093892241889005 2114399963934720 69 101 = true := by decide +kernel

lemma row67 : success 1093892241889005 2114399963934720 69 21000 :=
  joinSuccess (certify part67_69) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_69 : trial 5743146435 11131084800 69 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_3877 : trial 5743146435 11131084800 3877 5591 = true := by decide +kernel

lemma row68 : success 5743146435 11131084800 69 21000 :=
  joinSuccess (certify part68_69) (joinSuccess (certify part68_3877) (tailSuccess (l:=5591) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_69 : trial 338845639665 656919521280 69 1439 = true := by decide +kernel

lemma row69 : success 338845639665 656919521280 69 21000 :=
  joinSuccess (certify part69_69) (tailSuccess (l:=1439) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_69 : trial 19991892740235 38758437273600 69 373 = true := by decide +kernel

lemma row70 : success 19991892740235 38758437273600 69 21000 :=
  joinSuccess (certify part70_69) (tailSuccess (l:=373) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_69 : trial 1179521671673865 2286747984660480 69 97 = true := by decide +kernel

lemma row71 : success 1179521671673865 2286747984660480 69 21000 :=
  joinSuccess (certify part71_69) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_69 : trial 269927882445 523392883200 69 1549 = true := by decide +kernel

lemma row72 : success 269927882445 523392883200 69 21000 :=
  joinSuccess (certify part72_69) (tailSuccess (l:=1549) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_69 : trial 15925745064255 30888903323520 69 401 = true := by decide +kernel

lemma row73 : success 15925745064255 30888903323520 69 21000 :=
  joinSuccess (certify part73_69) (tailSuccess (l:=401) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_69 : trial 939618958791045 1822454019302400 69 103 = true := by decide +kernel

lemma row74 : success 939618958791045 1822454019302400 69 21000 :=
  joinSuccess (certify part74_69) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_69 : trial 12686610474915 24599697408000 69 431 = true := by decide +kernel

lemma row75 : success 12686610474915 24599697408000 69 21000 :=
  joinSuccess (certify part75_69) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_69 : trial 748510018019985 1451792142028800 69 113 = true := by decide +kernel

lemma row76 : success 748510018019985 1451792142028800 69 21000 :=
  joinSuccess (certify part76_69) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_69 : trial 596270692321005 1156186010073600 69 127 = true := by decide +kernel

lemma row77 : success 596270692321005 1156186010073600 69 21000 :=
  joinSuccess (certify part77_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_69 : trial 246955296705 478889625600 69 1597 = true := by decide +kernel

lemma row78 : success 246955296705 478889625600 69 21000 :=
  joinSuccess (certify part78_69) (tailSuccess (l:=1597) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_69 : trial 14570362505595 28262469404160 69 419 = true := by decide +kernel

lemma row79 : success 14570362505595 28262469404160 69 21000 :=
  joinSuccess (certify part79_69) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_69 : trial 859651387830105 1667493676339200 69 107 = true := by decide +kernel

lemma row80 : success 859651387830105 1667493676339200 69 21000 :=
  joinSuccess (certify part80_69) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_69 : trial 11606898945135 22517789270400 69 443 = true := by decide +kernel

lemma row81 : success 11606898945135 22517789270400 69 21000 :=
  joinSuccess (certify part81_69) (tailSuccess (l:=443) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_69 : trial 684807037762965 1328924863441440 69 127 = true := by decide +kernel

lemma row82 : success 684807037762965 1328924863441440 69 21000 :=
  joinSuccess (certify part82_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_69 : trial 545524250421345 1058346072576000 69 127 = true := by decide +kernel

lemma row83 : success 545524250421345 1058346072576000 69 21000 :=
  joinSuccess (certify part83_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_69 : trial 10619077758315 20592506880000 69 457 = true := by decide +kernel

lemma row84 : success 10619077758315 20592506880000 69 21000 :=
  joinSuccess (certify part84_69) (tailSuccess (l:=457) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_69 : trial 626525587740585 1215301114368000 69 127 = true := by decide +kernel

lemma row85 : success 626525587740585 1215301114368000 69 21000 :=
  joinSuccess (certify part85_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_69 : trial 499096654640805 968276833920000 69 127 = true := by decide +kernel

lemma row86 : success 499096654640805 968276833920000 69 21000 :=
  joinSuccess (certify part86_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_69 : trial 456620343607545 885478048819200 69 131 = true := by decide +kernel

lemma row87 : success 456620343607545 885478048819200 69 21000 :=
  joinSuccess (certify part87_69) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_69 : trial 109119782265 212047165440 69 2099 = true := by decide +kernel

lemma row88 : success 109119782265 212047165440 69 21000 :=
  joinSuccess (certify part88_69) (tailSuccess (l:=2099) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_69 : trial 6438067153635 12514316880384 69 541 = true := by decide +kernel

lemma row89 : success 6438067153635 12514316880384 69 21000 :=
  joinSuccess (certify part89_69) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_69 : trial 379845962064465 738348230062080 69 139 = true := by decide +kernel

lemma row90 : success 379845962064465 738348230062080 69 21000 :=
  joinSuccess (certify part90_69) (tailSuccess (l:=139) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_69 : trial 5128629766455 9970634424960 69 587 = true := by decide +kernel

lemma row91 : success 5128629766455 9970634424960 69 21000 :=
  joinSuccess (certify part91_69) (tailSuccess (l:=587) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_69 : trial 302589156220845 588433608313056 69 149 = true := by decide +kernel

lemma row92 : success 302589156220845 588433608313056 69 21000 :=
  joinSuccess (certify part92_69) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_69 : trial 241045599023385 468624235622400 69 163 = true := by decide +kernel

lemma row93 : success 241045599023385 468624235622400 69 21000 :=
  joinSuccess (certify part93_69) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_69 : trial 4692150637395 9122847367680 69 599 = true := by decide +kernel

lemma row94 : success 4692150637395 9122847367680 69 21000 :=
  joinSuccess (certify part94_69) (tailSuccess (l:=599) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_69 : trial 276836887606305 538400042149248 69 157 = true := by decide +kernel

lemma row95 : success 276836887606305 538400042149248 69 21000 :=
  joinSuccess (certify part95_69) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_69 : trial 220531079957565 428963885601120 69 167 = true := by decide +kernel

lemma row96 : success 220531079957565 428963885601120 69 21000 :=
  joinSuccess (certify part96_69) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_69 : trial 201762477407985 392287256064000 69 173 = true := by decide +kernel

lemma row97 : success 201762477407985 392287256064000 69 21000 :=
  joinSuccess (certify part97_69) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_69 : trial 2073275863035 4029452697600 69 787 = true := by decide +kernel

lemma row98 : success 2073275863035 4029452697600 69 21000 :=
  joinSuccess (certify part98_69) (tailSuccess (l:=787) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_69 : trial 122323275919065 237804866703360 69 211 = true := by decide +kernel

lemma row99 : success 122323275919065 237804866703360 69 21000 :=
  joinSuccess (certify part99_69) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_69 : trial 97443965562645 189468223718400 69 223 = true := by decide +kernel

lemma row100 : success 97443965562645 189468223718400 69 21000 :=
  joinSuccess (certify part100_69) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part101_69 : trial 89150862110505 173358044467200 69 227 = true := by decide +kernel

lemma row101 : success 89150862110505 173358044467200 69 21000 :=
  joinSuccess (certify part101_69) (tailSuccess (l:=227) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part102_69 : trial 39392241397665 76560157808640 69 307 = true := by decide +kernel

lemma row102 : success 39392241397665 76560157808640 69 21000 :=
  joinSuccess (certify part102_69) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part103_69 : trial 2324142242462235 4518325313339904 69 79 = true := by decide +kernel

lemma row103 : success 2324142242462235 4518325313339904 69 21000 :=
  joinSuccess (certify part103_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part104_69 : trial 1851435345690255 3599922420293760 69 83 = true := by decide +kernel

lemma row104 : success 1851435345690255 3599922420293760 69 21000 :=
  joinSuccess (certify part104_69) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part105_69 : trial 1693866380099595 3293826789358080 69 89 = true := by decide +kernel

lemma row105 : success 1693866380099595 3293826789358080 69 21000 :=
  joinSuccess (certify part105_69) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part106_69 : trial 748452586555635 1454643554918400 69 113 = true := by decide +kernel

lemma row106 : success 748452586555635 1454643554918400 69 21000 :=
  joinSuccess (certify part106_69) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part107_69 : trial 74660903655 144764928000 69 2377 = true := by decide +kernel

lemma row107 : success 74660903655 144764928000 69 21000 :=
  joinSuccess (certify part107_69) (tailSuccess (l:=2377) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part108_69 : trial 4404993315645 8543543500800 69 613 = true := by decide +kernel

lemma row108 : success 4404993315645 8543543500800 69 21000 :=
  joinSuccess (certify part108_69) (tailSuccess (l:=613) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part109_69 : trial 259894605623055 504071479296000 69 157 = true := by decide +kernel

lemma row109 : success 259894605623055 504071479296000 69 21000 :=
  joinSuccess (certify part109_69) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part110_69 : trial 3509062471785 6806967552000 69 659 = true := by decide +kernel

lemma row110 : success 3509062471785 6806967552000 69 21000 :=
  joinSuccess (certify part110_69) (tailSuccess (l:=659) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part111_69 : trial 207034685835315 401724535027200 69 173 = true := by decide +kernel

lemma row111 : success 207034685835315 401724535027200 69 21000 :=
  joinSuccess (certify part111_69) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part112_69 : trial 164925936173895 319930490880000 69 191 = true := by decide +kernel

lemma row112 : success 164925936173895 319930490880000 69 21000 :=
  joinSuccess (certify part112_69) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part113_69 : trial 3210418857165 6228182016000 69 683 = true := by decide +kernel

lemma row113 : success 3210418857165 6228182016000 69 21000 :=
  joinSuccess (certify part113_69) (tailSuccess (l:=683) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part114_69 : trial 189414712572735 367566541977600 69 179 = true := by decide +kernel

lemma row114 : success 189414712572735 367566541977600 69 21000 :=
  joinSuccess (certify part114_69) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part115_69 : trial 150889686286755 292854308544000 69 191 = true := by decide +kernel

lemma row115 : success 150889686286755 292854308544000 69 21000 :=
  joinSuccess (certify part115_69) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part116_69 : trial 138048010858095 267815116800000 69 197 = true := by decide +kernel

lemma row116 : success 138048010858095 267815116800000 69 21000 :=
  joinSuccess (certify part116_69) (tailSuccess (l:=197) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part117_69 : trial 1418557169445 2757771878400 69 907 = true := by decide +kernel

lemma row117 : success 1418557169445 2757771878400 69 21000 :=
  joinSuccess (certify part117_69) (tailSuccess (l:=907) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part118_69 : trial 83694872997255 162754503690240 69 229 = true := by decide +kernel

lemma row118 : success 83694872997255 162754503690240 69 21000 :=
  joinSuccess (certify part118_69) (tailSuccess (l:=229) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part119_69 : trial 66672186963915 129672731865600 69 251 = true := by decide +kernel

lemma row119 : success 66672186963915 129672731865600 69 21000 :=
  joinSuccess (certify part119_69) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part120_69 : trial 60997958286135 118646867404800 69 257 = true := by decide +kernel

lemma row120 : success 60997958286135 118646867404800 69 21000 :=
  joinSuccess (certify part120_69) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part121_69 : trial 2866904039448345 5578874577763200 69 71 = true := by decide +kernel

lemma row121 : success 2866904039448345 5578874577763200 69 21000 :=
  joinSuccess (certify part121_69) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part122_69 : trial 2622912206303805 5101877975040000 69 73 = true := by decide +kernel

lemma row122 : success 2622912206303805 5101877975040000 69 21000 :=
  joinSuccess (certify part122_69) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part123_69 : trial 26952586219455 52404903936000 69 337 = true := by decide +kernel

lemma row123 : success 26952586219455 52404903936000 69 21000 :=
  joinSuccess (certify part123_69) (tailSuccess (l:=337) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part124_69 : trial 1590202586947845 3092762747289600 69 89 = true := by decide +kernel

lemma row124 : success 1590202586947845 3092762747289600 69 21000 :=
  joinSuccess (certify part124_69) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part125_69 : trial 1266771552314385 2464122253824000 69 97 = true := by decide +kernel

lemma row125 : success 1266771552314385 2464122253824000 69 21000 :=
  joinSuccess (certify part125_69) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part126_69 : trial 1158961207436565 2254601889792000 69 97 = true := by decide +kernel

lemma row126 : success 1158961207436565 2254601889792000 69 21000 :=
  joinSuccess (certify part126_69) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part127_69 : trial 512099138169645 995700413030400 69 127 = true := by decide +kernel

lemma row127 : success 512099138169645 995700413030400 69 21000 :=
  joinSuccess (certify part127_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part128_69 : trial 970591747515 1882004889600 69 1013 = true := by decide +kernel

lemma row128 : success 970591747515 1882004889600 69 21000 :=
  joinSuccess (certify part128_69) (tailSuccess (l:=1013) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part129_69 : trial 57264913103385 111069655234560 69 263 = true := by decide +kernel

lemma row129 : success 57264913103385 111069655234560 69 21000 :=
  joinSuccess (certify part129_69) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part130_69 : trial 45617812133205 88493438246400 69 281 = true := by decide +kernel

lemma row130 : success 45617812133205 88493438246400 69 21000 :=
  joinSuccess (certify part130_69) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part131_69 : trial 2691450915859095 5222587747175040 69 73 = true := by decide +kernel

lemma row131 : success 2691450915859095 5222587747175040 69 21000 :=
  joinSuccess (certify part131_69) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part132_69 : trial 2144037170260635 4159230806016000 69 79 = true := by decide +kernel

lemma row132 : success 2144037170260635 4159230806016000 69 21000 :=
  joinSuccess (certify part132_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part133_69 : trial 41735445143145 80968983091200 69 293 = true := by decide +kernel

lemma row133 : success 41735445143145 80968983091200 69 21000 :=
  joinSuccess (certify part133_69) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part134_69 : trial 2462391263445555 4778519485432320 69 79 = true := by decide +kernel

lemma row134 : success 2462391263445555 4778519485432320 69 21000 :=
  joinSuccess (certify part134_69) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part135_69 : trial 1961565921727815 3807229059100800 69 83 = true := by decide +kernel

lemma row135 : success 1961565921727815 3807229059100800 69 21000 :=
  joinSuccess (certify part135_69) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part136_69 : trial 1794624141155235 3481709045760000 69 83 = true := by decide +kernel

lemma row136 : success 1794624141155235 3481709045760000 69 21000 :=
  joinSuccess (certify part136_69) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part137_69 : trial 18441243202785 35852193146880 69 379 = true := by decide +kernel

lemma row137 : success 18441243202785 35852193146880 69 21000 :=
  joinSuccess (certify part137_69) (tailSuccess (l:=379) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part138_69 : trial 1088033348964315 2115876932218368 69 101 = true := by decide +kernel

lemma row138 : success 1088033348964315 2115876932218368 69 21000 :=
  joinSuccess (certify part138_69) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part139_69 : trial 866738430530895 1685799998593920 69 107 = true := by decide +kernel

lemma row139 : success 866738430530895 1685799998593920 69 21000 :=
  joinSuccess (certify part139_69) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part140_69 : trial 792973457719755 1542459127887360 69 109 = true := by decide +kernel

lemma row140 : success 792973457719755 1542459127887360 69 21000 :=
  joinSuccess (certify part140_69) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part141_69 : trial 350383620852915 681285770035200 69 149 = true := by decide +kernel

lemma row141 : success 350383620852915 681285770035200 69 21000 :=
  joinSuccess (certify part141_69) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part142_69 : trial 12617692717695 24466124390400 69 431 = true := by decide +kernel

lemma row142 : success 12617692717695 24466124390400 69 21000 :=
  joinSuccess (certify part142_69) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part143_69 : trial 744443870344005 1443909107773440 69 113 = true := by decide +kernel

lemma row143 : success 744443870344005 1443909107773440 69 21000 :=
  joinSuccess (certify part143_69) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part144_69 : trial 593031557731665 1150417557273600 69 127 = true := by decide +kernel

lemma row144 : success 593031557731665 1150417557273600 69 21000 :=
  joinSuccess (certify part144_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part145_69 : trial 542560786860885 1052599397068800 69 127 = true := by decide +kernel

lemma row145 : success 542560786860885 1052599397068800 69 21000 :=
  joinSuccess (certify part145_69) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part146_69 : trial 239736161636205 466079669637120 69 163 = true := by decide +kernel

lemma row146 : success 239736161636205 466079669637120 69 21000 :=
  joinSuccess (certify part146_69) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part147_69 : trial 164030005330035 318059677900800 69 191 = true := by decide +kernel

lemma row147 : success 164030005330035 318059677900800 69 21000 :=
  joinSuccess (certify part147_69) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part148_69 : trial 2132390069290455 4134775873536000 69 79 = true := by decide +kernel

lemma row148 : success 2132390069290455 4134775873536000 69 21000 :=
  joinSuccess (certify part148_69) (tailSuccess (l:=79) (by decide))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  change 43 = p4 at ep4
  subst p4
  obtain ⟨⟨p5,e5⟩,zs5,⟨_,ep5,le5,_⟩,h6,rfl⟩ := List.forall₂_cons_left_iff.mp h5
  change 47 = p5 at ep5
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
  change 69 ≤ a at ha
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
