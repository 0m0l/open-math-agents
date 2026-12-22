import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 43, 47, 53

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 73. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 152 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two through four A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 72 factorial.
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

def small : List ℕ := [53, 47, 43, 39, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 207)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 208, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [132284555, 79370733, 30527205, 26456911, 20887035, 10175735, 9229155, 8443695, 7487805, 6962345, 6105441, 4177407, 3076385, 2814565, 2495935, 2035147, 1845831, 1688739, 1606695, 1497561, 1392469, 709935, 649515, 615277, 575985, 562913, 535565, 499187, 485745, 444405, 394095, 321339, 236645, 216505, 196365, 191995, 174135, 161915, 159315, 148135, 141987, 131365, 129903, 115197, 107113, 97149, 88881, 78819, 65455, 58045, 53105, 47329, 43301, 39273, 38399, 37365, 34827, 34185, 32383, 31863, 30315, 29627, 26273, 15105, 13395, 13091, 12455, 12255, 11609, 11395, 10621, 10335, 10105, 9165, 8385, 7473, 6837, 6063, 5035, 4465, 4085, 3705, 3445, 3055, 3021, 2795, 2679, 2491, 2451, 2279, 2067, 2021, 1833, 1677, 1235, 1007, 893, 817, 795, 741, 705, 689, 645, 611, 559, 285, 265, 247, 235, 215, 195, 159, 141, 129, 95, 65, 57]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 53 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 208, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
    (lo : 31 ≤ e) (hi : e ≤ 369548864) :
    Rep ((396853665 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 369548864 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 396853665 ∧ x < 396853665 := by decide +kernel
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

lemma global_cover {b c d : ℕ} (hb : 73 ≤ b) (bc : b < c) (hd : 73 ≤ d)
    (lim : 396853665*b*c*d < 10^21) :
    Covers (396853665*b*c*d) (369548864*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 520000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 396853665 hb) hc)
    omega
  have cu : c ≤ 520000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 396853665 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 396853665 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 396853665 369548864 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 54 ≤ b by omega) (by omega)
  have hbl := Nat.mul_le_mul_left 369548864 hb
  have second := grow_factor first (show 54 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 369548864 hb) hc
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

def band (i : ℕ) := (List.range' (73 + 256*i) 256).filter fun p => Nat.gcd p (72!) == 1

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
  let i := (a-73)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 73)/256+1)-i)).all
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

lemma final_step {n s b c k : ℕ} (lo : 73 ≤ b) (bc : b < c) (hs : 30 < s)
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

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 73 ≤ p) : p ∈ band ((p-73)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-73)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 73 ≤ a) (hab : a < b) (pb : b.Prime)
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
  have row := List.all_eq_true.mp ok ((b-73)/256)
    (List.mem_range'.mpr ⟨(b-73)/256-(a-73)/256,by omega,by omega⟩)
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
    (ha : 73 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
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
  obtain ⟨l,t⟩ := final_step (by omega : 73 ≤ b) bc lb sb hz lim eqn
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
  ∀ a : ℕ, 73 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (72!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (72!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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
  (15*13^i*19^j*43^k*47^l*53^m,24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 53 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 73 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(396853665,766402560),
  (21033244245,40633528320),
  (1114761944985,2153591193600),
  (59082383084205,114140347453440),
  (18652122255,36036887040),
  (988562479515,1910622362880),
  (52393811414295,101263652582400),
  (876649745985,1693749657600),
  (46462436537205,89800097587200),
  (2462509136471865,4759436537856000),
  (41202538061295,79606249873920),
  (2183734517248635,4220605433130240),
  (1936519288880865,3741493760040960),
  (17064707595,32972728320),
  (904429502535,1748165207040),
  (47934763634355,92653366579200),
  (2540542472620815,4910629039303680),
  (802041256965,1550405162880),
  (42508186619145,82200184839360),
  (2252933890814685,4356638507692800),
  (37695939077355,72869729587200),
  (1997884771099815,3863445107558400),
  (1771709136635685,3424877977530240),
  (733782426585,1417844736000),
  (38890468609005,75172027392000),
  (2061194836277265,3984143708160000),
  (34487774049495,66668241024000),
  (1827852024623235,3534651371328000),
  (1620925380326265,3133436866560000),
  (31552644343155,60967341066240),
  (1672290150187215,3232398101345280),
  (1482974284128285,2866735183052160),
  (1356763706755665,2621595683266560),
  (7540219635,14599968768),
  (399631640655,774068714496),
  (21180476954715,41025912238080),
  (1122565278599895,2174373618988032),
  (354390322845,686502698112),
  (18782687110785,36397356012864),
  (995482416871605,1929072581694720),
  (16656345173715,32265930977280),
  (882786294206895,1710691859036160),
  (782848223164605,1516499060098176),
  (324229444305,628130474496),
  (17184160548165,33302547194112),
  (910760509052745,1765046633333760),
  (15238783882335,29535218352864),
  (807655545763755,1565913521189808),
  (716222842469745,1388168348636160),
  (13941866105115,27009942220800),
  (738918903571095,1432027121817600),
  (655267706940405,1270029991507200),
  (599500242519945,1161427847311872),
  (143264173065,277437726720),
  (7593001172445,14709337251840),
  (402429062139585,779600012083200),
  (6733416134055,13045353108480),
  (356871055104915,691645295362560),
  (316470558300585,613137376051200),
  (6160359441795,11936127651840),
  (326499050415135,632835804948480),
  (289536893764365,561246668962560),
  (264895455997185,513259794432000),
  (2722019288235,5271355127808),
  (144267022276455,279479439461376),
  (127934906547045,247863510905472),
  (117046829394105,226788074021376),
  (51718366476465,100155785748480),
  (2430763224393855,4709408509048320),
  (2223889758487995,4308975055042560),
  (982648963052835,1902959967541248),
  (5159097645,10017976320),
  (273432175185,531138263040),
  (14491905284805,28150513459200),
  (768070980094665,1491977398855680),
  (242477589315,471053594880),
  (12851312233695,24974563743360),
  (681119548385835,1323660601612800),
  (11396446697805,22139727667200),
  (604011674983665,1173815561318400),
  (535632994796835,1040567409066240),
  (221841198735,431000663040),
  (11757583532955,22851016634880),
  (623151927246615,1211111863142400),
  (10426536340545,20266010343360),
  (552606426048885,1074473844685920),
  (490047208005615,952511465318400),
  (9539171545605,18533256192000),
  (505576091917065,982605786624000),
  (448341062643435,871449150528000),
  (410184376461015,796930243937280),
  (98022855255,190842448896),
  (5195211328515,10118183910912),
  (275346200411295,536267281397760),
  (4607074196985,8973570982464),
  (244174932440205,475765439311008),
  (216532487258295,421761812060160),
  (4214982775965,8210562630912),
  (223394087126145,435311866894464),
  (198104190470355,386067497041008),
  (181244259366495,353058530457600),
  (1862434249845,3626507427840),
  (98709015241785,192272051220480),
  (87534409742715,170521401346560),
  (80084672743335,156022240020480),
  (35386250747055,68904142027776),
  (1875471289593915,3653195530102272),
  (1663153785111585,3239930178264384),
  (1521608782123365,2964444110422272),
  (672338764194045,1309179199426560),
  (67068269385,130288435200),
  (3554618277405,6907699814400),
  (188394768702465,366110502912000),
  (3152208661095,6126270796800),
  (167067059038035,324805801689600),
  (148153807071465,287937441792000),
  (2883935583555,5605363814400),
  (152848585928415,297188085196800),
  (135544972427085,263568877689600),
  (124009230092865,241033605120000),
  (1274297118315,2481994690560),
  (67537747270695,131591681464320),
  (59891964560805,116705458679040),
  (54794776087545,106782180664320),
  (2356175371764435,4591690177536000),
  (24211645247985,47164413542400),
  (1283217198143205,2500587332812800),
  (1137947326655295,2217710028441600),
  (1041100745663355,2029141700812800),
  (460021259711715,896130371727360),
  (871887502005,1693804400640),
  (46210037606265,89802999982080),
  (2449131993132045,4759590365798400),
  (40978712594235,79644094421760),
  (2171871767494455,4222611894990720),
  (1925999491929045,3743307725414400),
  (37491162586215,72872084782080),
  (1987031617069395,3863569976501760),
  (1762084641552105,3426506153190720),
  (1612119991207245,3133538141184000),
  (16565862538095,32266973832192),
  (877990714519035,1710747149658624),
  (778595539290465,1517219998734528),
  (712332089138085,1388213215098624),
  (314751388223805,613157193031680),
  (11334537526065,22019511951360),
  (600730488881445,1167441902161920),
  (532723263725055,1035375801546240),
  (487385113620795,947339457361920),
  (215356212995235,419471702673408),
  (147348987838845,286253710110720),
  (1915536841904985,3721298286182400)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6, 7]) (hj : j ∈ [1, 2, 3, 4, 5, 6]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3, 4])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7], ∀ j ∈ [1, 2, 3, 4, 5, 6], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3, 4],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 73 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 73 21000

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
    total (15*13^i*19^j*43^k*47^l*53^m) = 24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 53 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 43 by decide).mul_left ((show Coprime 13 43 by decide).pow_left i)).mul_left ((show Coprime 19 43 by decide).pow_left j))
  have h3 := ((((show Coprime 15 47 by decide).mul_left ((show Coprime 13 47 by decide).pow_left i)).mul_left ((show Coprime 19 47 by decide).pow_left j)).mul_left ((show Coprime 43 47 by decide).pow_left k))
  have h4 := (((((show Coprime 15 53 by decide).mul_left ((show Coprime 13 53 by decide).pow_left i)).mul_left ((show Coprime 19 53 by decide).pow_left j)).mul_left ((show Coprime 43 53 by decide).pow_left k)).mul_left ((show Coprime 47 53 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 73 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*43^k*47^l*53^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 73 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6, 7] ∧ j ∈ [1, 2, 3, 4, 5, 6] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3, 4] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3 ∨ x=4) ∧ (y=1 ∨ y=2 ∨ y=3 ∨ y=4) ∧ (z=1 ∨ z=2 ∨ z=3 ∨ z=4) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 43^k) (hv : v ≤ 47^l) (hw : w ≤ 53^m)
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
  have w := lower (by decide : 0 < 53) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 73 ≤ t) (he : 5 ≤ i) : 73^5 ≤ t^i :=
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
    have t := bd o d u v (Nat.pow_le_pow_right (by decide : 0 < 53) he) p q r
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

lemma feasible {n s a : ℕ} (ha : 73 ≤ a) (h : s < 2*n)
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
    (ha : 73 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*43^(k-1)*47^(l-1)*53^(m-1)*b^(y-1)*c^(z-1)
  have dp : 73 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z = 396853665*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 73 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3 ∨ z=4) :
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
    (ha : 73 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*47^l*53^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*43^k*47^l*53^m
  let S := 24*geom 13 i*geom 19 j*geom 43 k*geom 47 l*geom 53 m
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
lemma part0_73 : trial 396853665 766402560 73 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3877 : trial 396853665 766402560 3877 7681 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7681 : trial 396853665 766402560 7681 11483 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11483 : trial 396853665 766402560 11483 13613 = true := by decide +kernel

lemma row0 : success 396853665 766402560 73 21000 :=
  joinSuccess (certify part0_73) (joinSuccess (certify part0_3877) (joinSuccess (certify part0_7681) (joinSuccess (certify part0_11483) (tailSuccess (l:=13613) (by decide)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_73 : trial 21033244245 40633528320 73 3623 = true := by decide +kernel

lemma row1 : success 21033244245 40633528320 73 21000 :=
  joinSuccess (certify part1_73) (tailSuccess (l:=3623) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_73 : trial 1114761944985 2153591193600 73 967 = true := by decide +kernel

lemma row2 : success 1114761944985 2153591193600 73 21000 :=
  joinSuccess (certify part2_73) (tailSuccess (l:=967) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_73 : trial 59082383084205 114140347453440 73 257 = true := by decide +kernel

lemma row3 : success 59082383084205 114140347453440 73 21000 :=
  joinSuccess (certify part3_73) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_73 : trial 18652122255 36036887040 73 3779 = true := by decide +kernel

lemma row4 : success 18652122255 36036887040 73 21000 :=
  joinSuccess (certify part4_73) (tailSuccess (l:=3779) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_73 : trial 988562479515 1910622362880 73 1009 = true := by decide +kernel

lemma row5 : success 988562479515 1910622362880 73 21000 :=
  joinSuccess (certify part5_73) (tailSuccess (l:=1009) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_73 : trial 52393811414295 101263652582400 73 269 = true := by decide +kernel

lemma row6 : success 52393811414295 101263652582400 73 21000 :=
  joinSuccess (certify part6_73) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_73 : trial 876649745985 1693749657600 73 1049 = true := by decide +kernel

lemma row7 : success 876649745985 1693749657600 73 21000 :=
  joinSuccess (certify part7_73) (tailSuccess (l:=1049) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_73 : trial 46462436537205 89800097587200 73 281 = true := by decide +kernel

lemma row8 : success 46462436537205 89800097587200 73 21000 :=
  joinSuccess (certify part8_73) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_73 : trial 2462509136471865 4759436537856000 73 79 = true := by decide +kernel

lemma row9 : success 2462509136471865 4759436537856000 73 21000 :=
  joinSuccess (certify part9_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_73 : trial 41202538061295 79606249873920 73 293 = true := by decide +kernel

lemma row10 : success 41202538061295 79606249873920 73 21000 :=
  joinSuccess (certify part10_73) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_73 : trial 2183734517248635 4220605433130240 73 79 = true := by decide +kernel

lemma row11 : success 2183734517248635 4220605433130240 73 21000 :=
  joinSuccess (certify part11_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_73 : trial 1936519288880865 3741493760040960 73 83 = true := by decide +kernel

lemma row12 : success 1936519288880865 3741493760040960 73 21000 :=
  joinSuccess (certify part12_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_73 : trial 17064707595 32972728320 73 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_3877 : trial 17064707595 32972728320 3877 3889 = true := by decide +kernel

lemma row13 : success 17064707595 32972728320 73 21000 :=
  joinSuccess (certify part13_73) (joinSuccess (certify part13_3877) (tailSuccess (l:=3889) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_73 : trial 904429502535 1748165207040 73 1039 = true := by decide +kernel

lemma row14 : success 904429502535 1748165207040 73 21000 :=
  joinSuccess (certify part14_73) (tailSuccess (l:=1039) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_73 : trial 47934763634355 92653366579200 73 277 = true := by decide +kernel

lemma row15 : success 47934763634355 92653366579200 73 21000 :=
  joinSuccess (certify part15_73) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_73 : trial 2540542472620815 4910629039303680 73 79 = true := by decide +kernel

lemma row16 : success 2540542472620815 4910629039303680 73 21000 :=
  joinSuccess (certify part16_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_73 : trial 802041256965 1550405162880 73 1087 = true := by decide +kernel

lemma row17 : success 802041256965 1550405162880 73 21000 :=
  joinSuccess (certify part17_73) (tailSuccess (l:=1087) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_73 : trial 42508186619145 82200184839360 73 293 = true := by decide +kernel

lemma row18 : success 42508186619145 82200184839360 73 21000 :=
  joinSuccess (certify part18_73) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_73 : trial 2252933890814685 4356638507692800 73 79 = true := by decide +kernel

lemma row19 : success 2252933890814685 4356638507692800 73 21000 :=
  joinSuccess (certify part19_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_73 : trial 37695939077355 72869729587200 73 307 = true := by decide +kernel

lemma row20 : success 37695939077355 72869729587200 73 21000 :=
  joinSuccess (certify part20_73) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_73 : trial 1997884771099815 3863445107558400 73 83 = true := by decide +kernel

lemma row21 : success 1997884771099815 3863445107558400 73 21000 :=
  joinSuccess (certify part21_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_73 : trial 1771709136635685 3424877977530240 73 83 = true := by decide +kernel

lemma row22 : success 1771709136635685 3424877977530240 73 21000 :=
  joinSuccess (certify part22_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_73 : trial 733782426585 1417844736000 73 1109 = true := by decide +kernel

lemma row23 : success 733782426585 1417844736000 73 21000 :=
  joinSuccess (certify part23_73) (tailSuccess (l:=1109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_73 : trial 38890468609005 75172027392000 73 307 = true := by decide +kernel

lemma row24 : success 38890468609005 75172027392000 73 21000 :=
  joinSuccess (certify part24_73) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_73 : trial 2061194836277265 3984143708160000 73 79 = true := by decide +kernel

lemma row25 : success 2061194836277265 3984143708160000 73 21000 :=
  joinSuccess (certify part25_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_73 : trial 34487774049495 66668241024000 73 311 = true := by decide +kernel

lemma row26 : success 34487774049495 66668241024000 73 21000 :=
  joinSuccess (certify part26_73) (tailSuccess (l:=311) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_73 : trial 1827852024623235 3534651371328000 73 83 = true := by decide +kernel

lemma row27 : success 1827852024623235 3534651371328000 73 21000 :=
  joinSuccess (certify part27_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_73 : trial 1620925380326265 3133436866560000 73 89 = true := by decide +kernel

lemma row28 : success 1620925380326265 3133436866560000 73 21000 :=
  joinSuccess (certify part28_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_73 : trial 31552644343155 60967341066240 73 317 = true := by decide +kernel

lemma row29 : success 31552644343155 60967341066240 73 21000 :=
  joinSuccess (certify part29_73) (tailSuccess (l:=317) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_73 : trial 1672290150187215 3232398101345280 73 89 = true := by decide +kernel

lemma row30 : success 1672290150187215 3232398101345280 73 21000 :=
  joinSuccess (certify part30_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_73 : trial 1482974284128285 2866735183052160 73 89 = true := by decide +kernel

lemma row31 : success 1482974284128285 2866735183052160 73 21000 :=
  joinSuccess (certify part31_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_73 : trial 1356763706755665 2621595683266560 73 97 = true := by decide +kernel

lemma row32 : success 1356763706755665 2621595683266560 73 21000 :=
  joinSuccess (certify part32_73) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_73 : trial 7540219635 14599968768 73 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_3877 : trial 7540219635 14599968768 3877 5101 = true := by decide +kernel

lemma row33 : success 7540219635 14599968768 73 21000 :=
  joinSuccess (certify part33_73) (joinSuccess (certify part33_3877) (tailSuccess (l:=5101) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_73 : trial 399631640655 774068714496 73 1361 = true := by decide +kernel

lemma row34 : success 399631640655 774068714496 73 21000 :=
  joinSuccess (certify part34_73) (tailSuccess (l:=1361) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_73 : trial 21180476954715 41025912238080 73 367 = true := by decide +kernel

lemma row35 : success 21180476954715 41025912238080 73 21000 :=
  joinSuccess (certify part35_73) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_73 : trial 1122565278599895 2174373618988032 73 97 = true := by decide +kernel

lemma row36 : success 1122565278599895 2174373618988032 73 21000 :=
  joinSuccess (certify part36_73) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_73 : trial 354390322845 686502698112 73 1423 = true := by decide +kernel

lemma row37 : success 354390322845 686502698112 73 21000 :=
  joinSuccess (certify part37_73) (tailSuccess (l:=1423) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_73 : trial 18782687110785 36397356012864 73 379 = true := by decide +kernel

lemma row38 : success 18782687110785 36397356012864 73 21000 :=
  joinSuccess (certify part38_73) (tailSuccess (l:=379) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_73 : trial 995482416871605 1929072581694720 73 101 = true := by decide +kernel

lemma row39 : success 995482416871605 1929072581694720 73 21000 :=
  joinSuccess (certify part39_73) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_73 : trial 16656345173715 32265930977280 73 397 = true := by decide +kernel

lemma row40 : success 16656345173715 32265930977280 73 21000 :=
  joinSuccess (certify part40_73) (tailSuccess (l:=397) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_73 : trial 882786294206895 1710691859036160 73 107 = true := by decide +kernel

lemma row41 : success 882786294206895 1710691859036160 73 21000 :=
  joinSuccess (certify part41_73) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_73 : trial 782848223164605 1516499060098176 73 109 = true := by decide +kernel

lemma row42 : success 782848223164605 1516499060098176 73 21000 :=
  joinSuccess (certify part42_73) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_73 : trial 324229444305 628130474496 73 1459 = true := by decide +kernel

lemma row43 : success 324229444305 628130474496 73 21000 :=
  joinSuccess (certify part43_73) (tailSuccess (l:=1459) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_73 : trial 17184160548165 33302547194112 73 389 = true := by decide +kernel

lemma row44 : success 17184160548165 33302547194112 73 21000 :=
  joinSuccess (certify part44_73) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_73 : trial 910760509052745 1765046633333760 73 107 = true := by decide +kernel

lemma row45 : success 910760509052745 1765046633333760 73 21000 :=
  joinSuccess (certify part45_73) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_73 : trial 15238783882335 29535218352864 73 409 = true := by decide +kernel

lemma row46 : success 15238783882335 29535218352864 73 21000 :=
  joinSuccess (certify part46_73) (tailSuccess (l:=409) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_73 : trial 807655545763755 1565913521189808 73 109 = true := by decide +kernel

lemma row47 : success 807655545763755 1565913521189808 73 21000 :=
  joinSuccess (certify part47_73) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_73 : trial 716222842469745 1388168348636160 73 113 = true := by decide +kernel

lemma row48 : success 716222842469745 1388168348636160 73 21000 :=
  joinSuccess (certify part48_73) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_73 : trial 13941866105115 27009942220800 73 419 = true := by decide +kernel

lemma row49 : success 13941866105115 27009942220800 73 21000 :=
  joinSuccess (certify part49_73) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_73 : trial 738918903571095 1432027121817600 73 113 = true := by decide +kernel

lemma row50 : success 738918903571095 1432027121817600 73 21000 :=
  joinSuccess (certify part50_73) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_73 : trial 655267706940405 1270029991507200 73 127 = true := by decide +kernel

lemma row51 : success 655267706940405 1270029991507200 73 21000 :=
  joinSuccess (certify part51_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_73 : trial 599500242519945 1161427847311872 73 127 = true := by decide +kernel

lemma row52 : success 599500242519945 1161427847311872 73 21000 :=
  joinSuccess (certify part52_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_73 : trial 143264173065 277437726720 73 1913 = true := by decide +kernel

lemma row53 : success 143264173065 277437726720 73 21000 :=
  joinSuccess (certify part53_73) (tailSuccess (l:=1913) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_73 : trial 7593001172445 14709337251840 73 509 = true := by decide +kernel

lemma row54 : success 7593001172445 14709337251840 73 21000 :=
  joinSuccess (certify part54_73) (tailSuccess (l:=509) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_73 : trial 402429062139585 779600012083200 73 137 = true := by decide +kernel

lemma row55 : success 402429062139585 779600012083200 73 21000 :=
  joinSuccess (certify part55_73) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_73 : trial 6733416134055 13045353108480 73 541 = true := by decide +kernel

lemma row56 : success 6733416134055 13045353108480 73 21000 :=
  joinSuccess (certify part56_73) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_73 : trial 356871055104915 691645295362560 73 149 = true := by decide +kernel

lemma row57 : success 356871055104915 691645295362560 73 21000 :=
  joinSuccess (certify part57_73) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_73 : trial 316470558300585 613137376051200 73 149 = true := by decide +kernel

lemma row58 : success 316470558300585 613137376051200 73 21000 :=
  joinSuccess (certify part58_73) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_73 : trial 6160359441795 11936127651840 73 547 = true := by decide +kernel

lemma row59 : success 6160359441795 11936127651840 73 21000 :=
  joinSuccess (certify part59_73) (tailSuccess (l:=547) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_73 : trial 326499050415135 632835804948480 73 149 = true := by decide +kernel

lemma row60 : success 326499050415135 632835804948480 73 21000 :=
  joinSuccess (certify part60_73) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_73 : trial 289536893764365 561246668962560 73 157 = true := by decide +kernel

lemma row61 : success 289536893764365 561246668962560 73 21000 :=
  joinSuccess (certify part61_73) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_73 : trial 264895455997185 513259794432000 73 157 = true := by decide +kernel

lemma row62 : success 264895455997185 513259794432000 73 21000 :=
  joinSuccess (certify part62_73) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_73 : trial 2722019288235 5271355127808 73 719 = true := by decide +kernel

lemma row63 : success 2722019288235 5271355127808 73 21000 :=
  joinSuccess (certify part63_73) (tailSuccess (l:=719) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_73 : trial 144267022276455 279479439461376 73 191 = true := by decide +kernel

lemma row64 : success 144267022276455 279479439461376 73 21000 :=
  joinSuccess (certify part64_73) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_73 : trial 127934906547045 247863510905472 73 199 = true := by decide +kernel

lemma row65 : success 127934906547045 247863510905472 73 21000 :=
  joinSuccess (certify part65_73) (tailSuccess (l:=199) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_73 : trial 117046829394105 226788074021376 73 211 = true := by decide +kernel

lemma row66 : success 117046829394105 226788074021376 73 21000 :=
  joinSuccess (certify part66_73) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_73 : trial 51718366476465 100155785748480 73 269 = true := by decide +kernel

lemma row67 : success 51718366476465 100155785748480 73 21000 :=
  joinSuccess (certify part67_73) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_73 : trial 2430763224393855 4709408509048320 73 79 = true := by decide +kernel

lemma row68 : success 2430763224393855 4709408509048320 73 21000 :=
  joinSuccess (certify part68_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_73 : trial 2223889758487995 4308975055042560 73 79 = true := by decide +kernel

lemma row69 : success 2223889758487995 4308975055042560 73 21000 :=
  joinSuccess (certify part69_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_73 : trial 982648963052835 1902959967541248 73 101 = true := by decide +kernel

lemma row70 : success 982648963052835 1902959967541248 73 21000 :=
  joinSuccess (certify part70_73) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_73 : trial 5159097645 10017976320 73 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_3877 : trial 5159097645 10017976320 3877 5791 = true := by decide +kernel

lemma row71 : success 5159097645 10017976320 73 21000 :=
  joinSuccess (certify part71_73) (joinSuccess (certify part71_3877) (tailSuccess (l:=5791) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_73 : trial 273432175185 531138263040 73 1543 = true := by decide +kernel

lemma row72 : success 273432175185 531138263040 73 21000 :=
  joinSuccess (certify part72_73) (tailSuccess (l:=1543) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_73 : trial 14491905284805 28150513459200 73 419 = true := by decide +kernel

lemma row73 : success 14491905284805 28150513459200 73 21000 :=
  joinSuccess (certify part73_73) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_73 : trial 768070980094665 1491977398855680 73 113 = true := by decide +kernel

lemma row74 : success 768070980094665 1491977398855680 73 21000 :=
  joinSuccess (certify part74_73) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_73 : trial 242477589315 471053594880 73 1607 = true := by decide +kernel

lemma row75 : success 242477589315 471053594880 73 21000 :=
  joinSuccess (certify part75_73) (tailSuccess (l:=1607) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_73 : trial 12851312233695 24974563743360 73 431 = true := by decide +kernel

lemma row76 : success 12851312233695 24974563743360 73 21000 :=
  joinSuccess (certify part76_73) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_73 : trial 681119548385835 1323660601612800 73 127 = true := by decide +kernel

lemma row77 : success 681119548385835 1323660601612800 73 21000 :=
  joinSuccess (certify part77_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_73 : trial 11396446697805 22139727667200 73 449 = true := by decide +kernel

lemma row78 : success 11396446697805 22139727667200 73 21000 :=
  joinSuccess (certify part78_73) (tailSuccess (l:=449) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_73 : trial 604011674983665 1173815561318400 73 127 = true := by decide +kernel

lemma row79 : success 604011674983665 1173815561318400 73 21000 :=
  joinSuccess (certify part79_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_73 : trial 535632994796835 1040567409066240 73 127 = true := by decide +kernel

lemma row80 : success 535632994796835 1040567409066240 73 21000 :=
  joinSuccess (certify part80_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_73 : trial 221841198735 431000663040 73 1657 = true := by decide +kernel

lemma row81 : success 221841198735 431000663040 73 21000 :=
  joinSuccess (certify part81_73) (tailSuccess (l:=1657) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_73 : trial 11757583532955 22851016634880 73 443 = true := by decide +kernel

lemma row82 : success 11757583532955 22851016634880 73 21000 :=
  joinSuccess (certify part82_73) (tailSuccess (l:=443) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_73 : trial 623151927246615 1211111863142400 73 127 = true := by decide +kernel

lemma row83 : success 623151927246615 1211111863142400 73 21000 :=
  joinSuccess (certify part83_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_73 : trial 10426536340545 20266010343360 73 461 = true := by decide +kernel

lemma row84 : success 10426536340545 20266010343360 73 21000 :=
  joinSuccess (certify part84_73) (tailSuccess (l:=461) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_73 : trial 552606426048885 1074473844685920 73 127 = true := by decide +kernel

lemma row85 : success 552606426048885 1074473844685920 73 21000 :=
  joinSuccess (certify part85_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_73 : trial 490047208005615 952511465318400 73 127 = true := by decide +kernel

lemma row86 : success 490047208005615 952511465318400 73 21000 :=
  joinSuccess (certify part86_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_73 : trial 9539171545605 18533256192000 73 479 = true := by decide +kernel

lemma row87 : success 9539171545605 18533256192000 73 21000 :=
  joinSuccess (certify part87_73) (tailSuccess (l:=479) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_73 : trial 505576091917065 982605786624000 73 127 = true := by decide +kernel

lemma row88 : success 505576091917065 982605786624000 73 21000 :=
  joinSuccess (certify part88_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_73 : trial 448341062643435 871449150528000 73 131 = true := by decide +kernel

lemma row89 : success 448341062643435 871449150528000 73 21000 :=
  joinSuccess (certify part89_73) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_73 : trial 410184376461015 796930243937280 73 137 = true := by decide +kernel

lemma row90 : success 410184376461015 796930243937280 73 21000 :=
  joinSuccess (certify part90_73) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_73 : trial 98022855255 190842448896 73 2179 = true := by decide +kernel

lemma row91 : success 98022855255 190842448896 73 21000 :=
  joinSuccess (certify part91_73) (tailSuccess (l:=2179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_73 : trial 5195211328515 10118183910912 73 587 = true := by decide +kernel

lemma row92 : success 5195211328515 10118183910912 73 21000 :=
  joinSuccess (certify part92_73) (tailSuccess (l:=587) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_73 : trial 275346200411295 536267281397760 73 157 = true := by decide +kernel

lemma row93 : success 275346200411295 536267281397760 73 21000 :=
  joinSuccess (certify part93_73) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_73 : trial 4607074196985 8973570982464 73 601 = true := by decide +kernel

lemma row94 : success 4607074196985 8973570982464 73 21000 :=
  joinSuccess (certify part94_73) (tailSuccess (l:=601) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_73 : trial 244174932440205 475765439311008 73 163 = true := by decide +kernel

lemma row95 : success 244174932440205 475765439311008 73 21000 :=
  joinSuccess (certify part95_73) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_73 : trial 216532487258295 421761812060160 73 167 = true := by decide +kernel

lemma row96 : success 216532487258295 421761812060160 73 21000 :=
  joinSuccess (certify part96_73) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_73 : trial 4214982775965 8210562630912 73 631 = true := by decide +kernel

lemma row97 : success 4214982775965 8210562630912 73 21000 :=
  joinSuccess (certify part97_73) (tailSuccess (l:=631) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_73 : trial 223394087126145 435311866894464 73 167 = true := by decide +kernel

lemma row98 : success 223394087126145 435311866894464 73 21000 :=
  joinSuccess (certify part98_73) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_73 : trial 198104190470355 386067497041008 73 173 = true := by decide +kernel

lemma row99 : success 198104190470355 386067497041008 73 21000 :=
  joinSuccess (certify part99_73) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_73 : trial 181244259366495 353058530457600 73 179 = true := by decide +kernel

lemma row100 : success 181244259366495 353058530457600 73 21000 :=
  joinSuccess (certify part100_73) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part101_73 : trial 1862434249845 3626507427840 73 821 = true := by decide +kernel

lemma row101 : success 1862434249845 3626507427840 73 21000 :=
  joinSuccess (certify part101_73) (tailSuccess (l:=821) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part102_73 : trial 98709015241785 192272051220480 73 223 = true := by decide +kernel

lemma row102 : success 98709015241785 192272051220480 73 21000 :=
  joinSuccess (certify part102_73) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part103_73 : trial 87534409742715 170521401346560 73 227 = true := by decide +kernel

lemma row103 : success 87534409742715 170521401346560 73 21000 :=
  joinSuccess (certify part103_73) (tailSuccess (l:=227) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part104_73 : trial 80084672743335 156022240020480 73 233 = true := by decide +kernel

lemma row104 : success 80084672743335 156022240020480 73 21000 :=
  joinSuccess (certify part104_73) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part105_73 : trial 35386250747055 68904142027776 73 307 = true := by decide +kernel

lemma row105 : success 35386250747055 68904142027776 73 21000 :=
  joinSuccess (certify part105_73) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part106_73 : trial 1875471289593915 3653195530102272 73 83 = true := by decide +kernel

lemma row106 : success 1875471289593915 3653195530102272 73 21000 :=
  joinSuccess (certify part106_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part107_73 : trial 1663153785111585 3239930178264384 73 89 = true := by decide +kernel

lemma row107 : success 1663153785111585 3239930178264384 73 21000 :=
  joinSuccess (certify part107_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part108_73 : trial 1521608782123365 2964444110422272 73 89 = true := by decide +kernel

lemma row108 : success 1521608782123365 2964444110422272 73 21000 :=
  joinSuccess (certify part108_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part109_73 : trial 672338764194045 1309179199426560 73 127 = true := by decide +kernel

lemma row109 : success 672338764194045 1309179199426560 73 21000 :=
  joinSuccess (certify part109_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part110_73 : trial 67068269385 130288435200 73 2467 = true := by decide +kernel

lemma row110 : success 67068269385 130288435200 73 21000 :=
  joinSuccess (certify part110_73) (tailSuccess (l:=2467) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part111_73 : trial 3554618277405 6907699814400 73 659 = true := by decide +kernel

lemma row111 : success 3554618277405 6907699814400 73 21000 :=
  joinSuccess (certify part111_73) (tailSuccess (l:=659) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part112_73 : trial 188394768702465 366110502912000 73 179 = true := by decide +kernel

lemma row112 : success 188394768702465 366110502912000 73 21000 :=
  joinSuccess (certify part112_73) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part113_73 : trial 3152208661095 6126270796800 73 683 = true := by decide +kernel

lemma row113 : success 3152208661095 6126270796800 73 21000 :=
  joinSuccess (certify part113_73) (tailSuccess (l:=683) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part114_73 : trial 167067059038035 324805801689600 73 191 = true := by decide +kernel

lemma row114 : success 167067059038035 324805801689600 73 21000 :=
  joinSuccess (certify part114_73) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part115_73 : trial 148153807071465 287937441792000 73 191 = true := by decide +kernel

lemma row115 : success 148153807071465 287937441792000 73 21000 :=
  joinSuccess (certify part115_73) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part116_73 : trial 2883935583555 5605363814400 73 709 = true := by decide +kernel

lemma row116 : success 2883935583555 5605363814400 73 21000 :=
  joinSuccess (certify part116_73) (tailSuccess (l:=709) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part117_73 : trial 152848585928415 297188085196800 73 191 = true := by decide +kernel

lemma row117 : success 152848585928415 297188085196800 73 21000 :=
  joinSuccess (certify part117_73) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part118_73 : trial 135544972427085 263568877689600 73 197 = true := by decide +kernel

lemma row118 : success 135544972427085 263568877689600 73 21000 :=
  joinSuccess (certify part118_73) (tailSuccess (l:=197) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part119_73 : trial 124009230092865 241033605120000 73 211 = true := by decide +kernel

lemma row119 : success 124009230092865 241033605120000 73 21000 :=
  joinSuccess (certify part119_73) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part120_73 : trial 1274297118315 2481994690560 73 929 = true := by decide +kernel

lemma row120 : success 1274297118315 2481994690560 73 21000 :=
  joinSuccess (certify part120_73) (tailSuccess (l:=929) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part121_73 : trial 67537747270695 131591681464320 73 251 = true := by decide +kernel

lemma row121 : success 67537747270695 131591681464320 73 21000 :=
  joinSuccess (certify part121_73) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part122_73 : trial 59891964560805 116705458679040 73 257 = true := by decide +kernel

lemma row122 : success 59891964560805 116705458679040 73 21000 :=
  joinSuccess (certify part122_73) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part123_73 : trial 54794776087545 106782180664320 73 269 = true := by decide +kernel

lemma row123 : success 54794776087545 106782180664320 73 21000 :=
  joinSuccess (certify part123_73) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part124_73 : trial 2356175371764435 4591690177536000 73 79 = true := by decide +kernel

lemma row124 : success 2356175371764435 4591690177536000 73 21000 :=
  joinSuccess (certify part124_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part125_73 : trial 24211645247985 47164413542400 73 347 = true := by decide +kernel

lemma row125 : success 24211645247985 47164413542400 73 21000 :=
  joinSuccess (certify part125_73) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part126_73 : trial 1283217198143205 2500587332812800 73 97 = true := by decide +kernel

lemma row126 : success 1283217198143205 2500587332812800 73 21000 :=
  joinSuccess (certify part126_73) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part127_73 : trial 1137947326655295 2217710028441600 73 97 = true := by decide +kernel

lemma row127 : success 1137947326655295 2217710028441600 73 21000 :=
  joinSuccess (certify part127_73) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part128_73 : trial 1041100745663355 2029141700812800 73 101 = true := by decide +kernel

lemma row128 : success 1041100745663355 2029141700812800 73 21000 :=
  joinSuccess (certify part128_73) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part129_73 : trial 460021259711715 896130371727360 73 131 = true := by decide +kernel

lemma row129 : success 460021259711715 896130371727360 73 21000 :=
  joinSuccess (certify part129_73) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part130_73 : trial 871887502005 1693804400640 73 1049 = true := by decide +kernel

lemma row130 : success 871887502005 1693804400640 73 21000 :=
  joinSuccess (certify part130_73) (tailSuccess (l:=1049) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part131_73 : trial 46210037606265 89802999982080 73 281 = true := by decide +kernel

lemma row131 : success 46210037606265 89802999982080 73 21000 :=
  joinSuccess (certify part131_73) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part132_73 : trial 2449131993132045 4759590365798400 73 79 = true := by decide +kernel

lemma row132 : success 2449131993132045 4759590365798400 73 21000 :=
  joinSuccess (certify part132_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part133_73 : trial 40978712594235 79644094421760 73 293 = true := by decide +kernel

lemma row133 : success 40978712594235 79644094421760 73 21000 :=
  joinSuccess (certify part133_73) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part134_73 : trial 2171871767494455 4222611894990720 73 79 = true := by decide +kernel

lemma row134 : success 2171871767494455 4222611894990720 73 21000 :=
  joinSuccess (certify part134_73) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part135_73 : trial 1925999491929045 3743307725414400 73 83 = true := by decide +kernel

lemma row135 : success 1925999491929045 3743307725414400 73 21000 :=
  joinSuccess (certify part135_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part136_73 : trial 37491162586215 72872084782080 73 307 = true := by decide +kernel

lemma row136 : success 37491162586215 72872084782080 73 21000 :=
  joinSuccess (certify part136_73) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part137_73 : trial 1987031617069395 3863569976501760 73 83 = true := by decide +kernel

lemma row137 : success 1987031617069395 3863569976501760 73 21000 :=
  joinSuccess (certify part137_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part138_73 : trial 1762084641552105 3426506153190720 73 83 = true := by decide +kernel

lemma row138 : success 1762084641552105 3426506153190720 73 21000 :=
  joinSuccess (certify part138_73) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part139_73 : trial 1612119991207245 3133538141184000 73 89 = true := by decide +kernel

lemma row139 : success 1612119991207245 3133538141184000 73 21000 :=
  joinSuccess (certify part139_73) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part140_73 : trial 16565862538095 32266973832192 73 397 = true := by decide +kernel

lemma row140 : success 16565862538095 32266973832192 73 21000 :=
  joinSuccess (certify part140_73) (tailSuccess (l:=397) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part141_73 : trial 877990714519035 1710747149658624 73 107 = true := by decide +kernel

lemma row141 : success 877990714519035 1710747149658624 73 21000 :=
  joinSuccess (certify part141_73) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part142_73 : trial 778595539290465 1517219998734528 73 109 = true := by decide +kernel

lemma row142 : success 778595539290465 1517219998734528 73 21000 :=
  joinSuccess (certify part142_73) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part143_73 : trial 712332089138085 1388213215098624 73 113 = true := by decide +kernel

lemma row143 : success 712332089138085 1388213215098624 73 21000 :=
  joinSuccess (certify part143_73) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part144_73 : trial 314751388223805 613157193031680 73 149 = true := by decide +kernel

lemma row144 : success 314751388223805 613157193031680 73 21000 :=
  joinSuccess (certify part144_73) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part145_73 : trial 11334537526065 22019511951360 73 449 = true := by decide +kernel

lemma row145 : success 11334537526065 22019511951360 73 21000 :=
  joinSuccess (certify part145_73) (tailSuccess (l:=449) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part146_73 : trial 600730488881445 1167441902161920 73 127 = true := by decide +kernel

lemma row146 : success 600730488881445 1167441902161920 73 21000 :=
  joinSuccess (certify part146_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part147_73 : trial 532723263725055 1035375801546240 73 127 = true := by decide +kernel

lemma row147 : success 532723263725055 1035375801546240 73 21000 :=
  joinSuccess (certify part147_73) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part148_73 : trial 487385113620795 947339457361920 73 131 = true := by decide +kernel

lemma row148 : success 487385113620795 947339457361920 73 21000 :=
  joinSuccess (certify part148_73) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part149_73 : trial 215356212995235 419471702673408 73 167 = true := by decide +kernel

lemma row149 : success 215356212995235 419471702673408 73 21000 :=
  joinSuccess (certify part149_73) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part150_73 : trial 147348987838845 286253710110720 73 191 = true := by decide +kernel

lemma row150 : success 147348987838845 286253710110720 73 21000 :=
  joinSuccess (certify part150_73) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part151_73 : trial 1915536841904985 3721298286182400 73 83 = true := by decide +kernel

lemma row151 : success 1915536841904985 3721298286182400 73 21000 :=
  joinSuccess (certify part151_73) (tailSuccess (l:=83) (by decide))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact row151

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  change 73 ≤ a at ha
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
