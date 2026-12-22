import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 43, 53, 59

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 63. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 152 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two through four A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 62 factorial.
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

def small : List ℕ := [57, 53, 43, 39, 19, 15, 13, 5, 3, 1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 217)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 218, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [166059335, 99635601, 38321385, 33211867, 26219895, 12773795, 11585535, 9399585, 8739965, 8443695, 7664277, 5243979, 3861845, 3133195, 2814565, 2554759, 2317107, 2016915, 1879917, 1747993, 1688739, 891195, 772369, 723045, 672305, 649515, 626639, 609765, 562913, 494715, 444405, 403383, 297065, 241015, 218595, 216505, 203255, 196365, 178239, 164905, 159315, 148135, 144609, 134461, 129903, 121953, 98943, 88881, 72865, 65455, 59413, 53105, 48203, 46905, 43719, 43301, 40651, 39273, 38055, 34185, 32981, 31863, 29627, 16815, 15635, 15105, 14573, 13091, 12685, 12255, 11505, 11395, 10621, 10335, 9381, 8385, 7611, 6837, 5605, 5035, 4085, 3835, 3705, 3445, 3363, 3127, 3021, 2795, 2537, 2451, 2301, 2279, 2067, 1677, 1235, 1121, 1007, 885, 817, 795, 767, 741, 689, 645, 559, 295, 285, 265, 247, 215, 195, 177, 159, 129, 95, 65, 59]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 57 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 218, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
    (lo : 31 ≤ e) (hi : e ≤ 459825164) :
    Rep ((498178005 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 459825164 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 498178005 ∧ x < 498178005 := by decide +kernel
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

lemma global_cover {b c d : ℕ} (hb : 63 ≤ b) (bc : b < c) (hd : 63 ≤ d)
    (lim : 498178005*b*c*d < 10^21) :
    Covers (498178005*b*c*d) (459825164*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 520000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 498178005 hb) hc)
    omega
  have cu : c ≤ 520000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 498178005 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 498178005 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 498178005 459825164 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have hbl := Nat.mul_le_mul_left 459825164 hb
  have second := grow_factor first (show 58 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 459825164 hb) hc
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

def band (i : ℕ) := (List.range' (63 + 256*i) 256).filter fun p => Nat.gcd p (62!) == 1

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
  let i := (a-63)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 63)/256+1)-i)).all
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

lemma final_step {n s b c k : ℕ} (lo : 63 ≤ b) (bc : b < c) (hs : 30 < s)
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

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 63 ≤ p) : p ∈ band ((p-63)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-63)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 63 ≤ a) (hab : a < b) (pb : b.Prime)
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
  have row := List.all_eq_true.mp ok ((b-63)/256)
    (List.mem_range'.mpr ⟨(b-63)/256-(a-63)/256,by omega,by omega⟩)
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
    (ha : 63 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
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
  obtain ⟨l,t⟩ := final_step (by omega : 63 ≤ b) bc lb sb hz lim eqn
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
  ∀ a : ℕ, 63 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (62!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (62!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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
  (15*13^i*19^j*43^k*53^l*59^m,24*geom 13 i*geom 19 j*geom 43 k*geom 53 l*geom 59 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 63 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(498178005,958003200),
  (29392502295,56538155520),
  (1734157635405,3335767142400),
  (102315300488895,196810277368320),
  (26403434265,50791910400),
  (1557802621635,2997569245440),
  (91910354676465,176857432012800),
  (1399382016045,2691988992000),
  (82563538946655,158872217011200),
  (74167246850385,142675434316800),
  (3930864083070405,7561798036531200),
  (21421654215,41215910400),
  (1263877598685,2432425645440),
  (74568778322415,143513800012800),
  (1135347673395,2185206508800),
  (66985512730305,128963604127680),
  (3952145251087995,7608889063641600),
  (60173426689935,115816708224000),
  (3550232174706165,6835116063686400),
  (3189191614566555,6138286299129600),
  (921131131245,1772305920000),
  (54346736743455,104595587712000),
  (3206457467863845,6171169213440000),
  (48819949955985,93965034240000),
  (2880377047403115,5545503104064000),
  (2587457347667205,4980179635200000),
  (39608638643535,76209176332800),
  (2336909679968565,4497611556574080),
  (2099257848107355,4040497626681600),
  (1703171461672005,3276994604083200),
  (9465382095,18249960960),
  (558457543605,1077051862656),
  (32948995072695,63546364062720),
  (1943990709289005,3749235783866496),
  (501665251035,967585893120),
  (29598249811065,57103694125632),
  (1746296738852835,3369134079843840),
  (26588258304855,51282390297600),
  (1568707239986445,3026515734063360),
  (1409177690157315,2717967023735040),
  (407011430085,785163093120),
  (24013674375015,46337708545632),
  (1416806788125885,2733937890243840),
  (21571605794505,41628183992640),
  (1272724741875795,2456756658632304),
  (1143295107108765,2206308291667200),
  (17501491493655,33762427776000),
  (1032587998125645,1992545945913600),
  (927579049163715,1790033902272000),
  (752564134227165,1451784809139840),
  (179842259805,346797158400),
  (10610693328495,20466812298240),
  (626030906381205,1207547705548800),
  (9531639769665,18386671564800),
  (562366746410235,1085120066849280),
  (505176907792245,974500015104000),
  (7733217171615,14920159564800),
  (456259813125285,880538083649280),
  (409860510095595,791044756185600),
  (332528338379445,641574743040000),
  (3417002936295,6589193909760),
  (201603173241405,388872260574336),
  (181101155623635,349349299326720),
  (146931126260685,283485092526720),
  (64923055789605,125194732185600),
  (3830460291586695,7388575777820160),
  (3440921956849065,6637639226803200),
  (2791691398953015,5386218818803200),
  (1233538060002495,2378699959426560),
  (6476314065,12522470400),
  (382102529835,739034461440),
  (22544049260265,43603241932800),
  (1330098906355635,2572591482743040),
  (343244645445,663922828800),
  (20251434081255,39182512279680),
  (1194834610794045,2311779289881600),
  (18191966208585,35188141824000),
  (1073326006306515,2076686836646400),
  (964174209055005,1864971748569600),
  (278481504795,538750828800),
  (16430408782905,31795278079680),
  (969394118191395,1875930385881600),
  (14759519754135,28563770793600),
  (870811665493965,1685738539668960),
  (782254546969155,1513889828928000),
  (11974704706185,23166570240000),
  (706507577664915,1367213753664000),
  (634659349427805,1228257233280000),
  (514912302365955,996162804921600),
  (123049967235,238553061120),
  (7259948066865,14078606490432),
  (428336935945035,830641758819840),
  (6521648263455,12647729888640),
  (384777247543845,746426858927904),
  (345647357963115,670334101747200),
  (5291148591105,10263203288640),
  (312177766875195,605700047417904),
  (280430875328565,544139833618080),
  (227519389417515,441323163072000),
  (2337949377465,4533134284800),
  (137939013270435,267530475041280),
  (123911317005645,240340064025600),
  (100531823230995,195027800025600),
  (44421038171835,86130177534720),
  (2620841252138265,5083115977507392),
  (2354315023107255,4566494412627840),
  (1910104641388905,3705555138027840),
  (843999725264865,1636473999283200),
  (84192082845,162860544000),
  (4967332887855,9611486438400),
  (293072640383445,567080414208000),
  (4462180390785,8634624768000),
  (263268643056315,509586771724800),
  (236495560711605,457638128640000),
  (3620259562335,7006704768000),
  (213595314177765,413512359724800),
  (191873756803755,371485106496000),
  (155671161180405,301292006400000),
  (1599649574055,3102493363200),
  (94379324869245,183098816651520),
  (84781427424915,164489601830400),
  (68784931684365,133477725830400),
  (3645601379271345,7076791278748800),
  (2957752062427695,5739612721920000),
  (30393341907045,58955516928000),
  (1793207172515655,3479358090700800),
  (1610847121073385,3125734166016000),
  (1306913702002935,2536427126016000),
  (577473496233855,1120162964659200),
  (1094497076985,2117255500800),
  (64575327542115,124953362138880),
  (3809944324984785,7372283653785600),
  (58008345080205,112253749977600),
  (3422492359732095,6624842144511360),
  (3074442289250865,5949487957248000),
  (47063374310355,91090105977600),
  (2776739084310945,5375834421111360),
  (2494358838448815,4829462470627200),
  (2023725095345265,3916922676480000),
  (20795444462715,40333717290240),
  (1226931223300185,2380361548745664),
  (1102158556523895,2138433937073280),
  (894204111896745,1735266518873280),
  (395113444791585,766446491289600),
  (14228462000805,27524389939200),
  (839479258047495,1624397746245120),
  (754108486042665,1459302377702400),
  (611823866034615,1184174321702400),
  (270340778015295,524339628341760),
  (184970006010465,357817137638400),
  (3514430114198835,6816416472011520),
  (2404610078136045,4651622857728000)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6, 7]) (hj : j ∈ [1, 2, 3, 4, 5, 6]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3, 4])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7], ∀ j ∈ [1, 2, 3, 4, 5, 6], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3, 4],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 63 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 63 21000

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
    total (15*13^i*19^j*43^k*53^l*59^m) = 24*geom 13 i*geom 19 j*geom 43 k*geom 53 l*geom 59 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 43 by decide).mul_left ((show Coprime 13 43 by decide).pow_left i)).mul_left ((show Coprime 19 43 by decide).pow_left j))
  have h3 := ((((show Coprime 15 53 by decide).mul_left ((show Coprime 13 53 by decide).pow_left i)).mul_left ((show Coprime 19 53 by decide).pow_left j)).mul_left ((show Coprime 43 53 by decide).pow_left k))
  have h4 := (((((show Coprime 15 59 by decide).mul_left ((show Coprime 13 59 by decide).pow_left i)).mul_left ((show Coprime 19 59 by decide).pow_left j)).mul_left ((show Coprime 43 59 by decide).pow_left k)).mul_left ((show Coprime 53 59 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 63 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*43^k*53^l*59^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 63 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6, 7] ∧ j ∈ [1, 2, 3, 4, 5, 6] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3, 4] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3 ∨ x=4) ∧ (y=1 ∨ y=2 ∨ y=3 ∨ y=4) ∧ (z=1 ∨ z=2 ∨ z=3 ∨ z=4) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 43^k) (hv : v ≤ 53^l) (hw : w ≤ 59^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      15*o*d*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 ho) hd) hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have o := lower (by decide : 0 < 13) hi
  have d := lower (by decide : 0 < 19) hj
  have u := lower (by decide : 0 < 43) hk
  have v := lower (by decide : 0 < 53) hl
  have w := lower (by decide : 0 < 59) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 63 ≤ t) (he : 5 ≤ i) : 63^5 ≤ t^i :=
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

lemma feasible {n s a : ℕ} (ha : 63 ≤ a) (h : s < 2*n)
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
    (ha : 63 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*43^(k-1)*53^(l-1)*59^(m-1)*b^(y-1)*c^(z-1)
  have dp : 63 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z = 498178005*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 63 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3 ∨ z=4) :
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
    (ha : 63 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*43^k*53^l*59^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*43^k*53^l*59^m
  let S := 24*geom 13 i*geom 19 j*geom 43 k*geom 53 l*geom 59 m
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
lemma part0_63 : trial 498178005 958003200 63 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3877 : trial 498178005 958003200 3877 7681 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7681 : trial 498178005 958003200 7681 11483 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11483 : trial 498178005 958003200 11483 12619 = true := by decide +kernel

lemma row0 : success 498178005 958003200 63 21000 :=
  joinSuccess (certify part0_63) (joinSuccess (certify part0_3877) (joinSuccess (certify part0_7681) (joinSuccess (certify part0_11483) (tailSuccess (l:=12619) (by decide)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_63 : trial 29392502295 56538155520 63 3251 = true := by decide +kernel

lemma row1 : success 29392502295 56538155520 63 21000 :=
  joinSuccess (certify part1_63) (tailSuccess (l:=3251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_63 : trial 1734157635405 3335767142400 63 839 = true := by decide +kernel

lemma row2 : success 1734157635405 3335767142400 63 21000 :=
  joinSuccess (certify part2_63) (tailSuccess (l:=839) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_63 : trial 102315300488895 196810277368320 63 223 = true := by decide +kernel

lemma row3 : success 102315300488895 196810277368320 63 21000 :=
  joinSuccess (certify part3_63) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_63 : trial 26403434265 50791910400 63 3359 = true := by decide +kernel

lemma row4 : success 26403434265 50791910400 63 21000 :=
  joinSuccess (certify part4_63) (tailSuccess (l:=3359) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_63 : trial 1557802621635 2997569245440 63 863 = true := by decide +kernel

lemma row5 : success 1557802621635 2997569245440 63 21000 :=
  joinSuccess (certify part5_63) (tailSuccess (l:=863) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_63 : trial 91910354676465 176857432012800 63 223 = true := by decide +kernel

lemma row6 : success 91910354676465 176857432012800 63 21000 :=
  joinSuccess (certify part6_63) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_63 : trial 1399382016045 2691988992000 63 907 = true := by decide +kernel

lemma row7 : success 1399382016045 2691988992000 63 21000 :=
  joinSuccess (certify part7_63) (tailSuccess (l:=907) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_63 : trial 82563538946655 158872217011200 63 233 = true := by decide +kernel

lemma row8 : success 82563538946655 158872217011200 63 21000 :=
  joinSuccess (certify part8_63) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_63 : trial 74167246850385 142675434316800 63 239 = true := by decide +kernel

lemma row9 : success 74167246850385 142675434316800 63 21000 :=
  joinSuccess (certify part9_63) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_63 : trial 3930864083070405 7561798036531200 63 67 = true := by decide +kernel

lemma row10 : success 3930864083070405 7561798036531200 63 21000 :=
  joinSuccess (certify part10_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_63 : trial 21421654215 41215910400 63 3607 = true := by decide +kernel

lemma row11 : success 21421654215 41215910400 63 21000 :=
  joinSuccess (certify part11_63) (tailSuccess (l:=3607) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_63 : trial 1263877598685 2432425645440 63 929 = true := by decide +kernel

lemma row12 : success 1263877598685 2432425645440 63 21000 :=
  joinSuccess (certify part12_63) (tailSuccess (l:=929) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_63 : trial 74568778322415 143513800012800 63 239 = true := by decide +kernel

lemma row13 : success 74568778322415 143513800012800 63 21000 :=
  joinSuccess (certify part13_63) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_63 : trial 1135347673395 2185206508800 63 967 = true := by decide +kernel

lemma row14 : success 1135347673395 2185206508800 63 21000 :=
  joinSuccess (certify part14_63) (tailSuccess (l:=967) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_63 : trial 66985512730305 128963604127680 63 251 = true := by decide +kernel

lemma row15 : success 66985512730305 128963604127680 63 21000 :=
  joinSuccess (certify part15_63) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_63 : trial 3952145251087995 7608889063641600 63 67 = true := by decide +kernel

lemma row16 : success 3952145251087995 7608889063641600 63 21000 :=
  joinSuccess (certify part16_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_63 : trial 60173426689935 115816708224000 63 257 = true := by decide +kernel

lemma row17 : success 60173426689935 115816708224000 63 21000 :=
  joinSuccess (certify part17_63) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_63 : trial 3550232174706165 6835116063686400 63 67 = true := by decide +kernel

lemma row18 : success 3550232174706165 6835116063686400 63 21000 :=
  joinSuccess (certify part18_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_63 : trial 3189191614566555 6138286299129600 63 71 = true := by decide +kernel

lemma row19 : success 3189191614566555 6138286299129600 63 21000 :=
  joinSuccess (certify part19_63) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_63 : trial 921131131245 1772305920000 63 1031 = true := by decide +kernel

lemma row20 : success 921131131245 1772305920000 63 21000 :=
  joinSuccess (certify part20_63) (tailSuccess (l:=1031) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_63 : trial 54346736743455 104595587712000 63 269 = true := by decide +kernel

lemma row21 : success 54346736743455 104595587712000 63 21000 :=
  joinSuccess (certify part21_63) (tailSuccess (l:=269) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_63 : trial 3206457467863845 6171169213440000 63 71 = true := by decide +kernel

lemma row22 : success 3206457467863845 6171169213440000 63 21000 :=
  joinSuccess (certify part22_63) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_63 : trial 48819949955985 93965034240000 63 277 = true := by decide +kernel

lemma row23 : success 48819949955985 93965034240000 63 21000 :=
  joinSuccess (certify part23_63) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_63 : trial 2880377047403115 5545503104064000 63 71 = true := by decide +kernel

lemma row24 : success 2880377047403115 5545503104064000 63 21000 :=
  joinSuccess (certify part24_63) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_63 : trial 2587457347667205 4980179635200000 63 73 = true := by decide +kernel

lemma row25 : success 2587457347667205 4980179635200000 63 21000 :=
  joinSuccess (certify part25_63) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_63 : trial 39608638643535 76209176332800 63 307 = true := by decide +kernel

lemma row26 : success 39608638643535 76209176332800 63 21000 :=
  joinSuccess (certify part26_63) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_63 : trial 2336909679968565 4497611556574080 63 79 = true := by decide +kernel

lemma row27 : success 2336909679968565 4497611556574080 63 21000 :=
  joinSuccess (certify part27_63) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_63 : trial 2099257848107355 4040497626681600 63 79 = true := by decide +kernel

lemma row28 : success 2099257848107355 4040497626681600 63 21000 :=
  joinSuccess (certify part28_63) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_63 : trial 1703171461672005 3276994604083200 63 89 = true := by decide +kernel

lemma row29 : success 1703171461672005 3276994604083200 63 21000 :=
  joinSuccess (certify part29_63) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_63 : trial 9465382095 18249960960 63 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_3877 : trial 9465382095 18249960960 3877 4729 = true := by decide +kernel

lemma row30 : success 9465382095 18249960960 63 21000 :=
  joinSuccess (certify part30_63) (joinSuccess (certify part30_3877) (tailSuccess (l:=4729) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_63 : trial 558457543605 1077051862656 63 1217 = true := by decide +kernel

lemma row31 : success 558457543605 1077051862656 63 21000 :=
  joinSuccess (certify part31_63) (tailSuccess (l:=1217) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_63 : trial 32948995072695 63546364062720 63 313 = true := by decide +kernel

lemma row32 : success 32948995072695 63546364062720 63 21000 :=
  joinSuccess (certify part32_63) (tailSuccess (l:=313) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_63 : trial 1943990709289005 3749235783866496 63 83 = true := by decide +kernel

lemma row33 : success 1943990709289005 3749235783866496 63 21000 :=
  joinSuccess (certify part33_63) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_63 : trial 501665251035 967585893120 63 1259 = true := by decide +kernel

lemma row34 : success 501665251035 967585893120 63 21000 :=
  joinSuccess (certify part34_63) (tailSuccess (l:=1259) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_63 : trial 29598249811065 57103694125632 63 331 = true := by decide +kernel

lemma row35 : success 29598249811065 57103694125632 63 21000 :=
  joinSuccess (certify part35_63) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_63 : trial 1746296738852835 3369134079843840 63 89 = true := by decide +kernel

lemma row36 : success 1746296738852835 3369134079843840 63 21000 :=
  joinSuccess (certify part36_63) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_63 : trial 26588258304855 51282390297600 63 337 = true := by decide +kernel

lemma row37 : success 26588258304855 51282390297600 63 21000 :=
  joinSuccess (certify part37_63) (tailSuccess (l:=337) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_63 : trial 1568707239986445 3026515734063360 63 89 = true := by decide +kernel

lemma row38 : success 1568707239986445 3026515734063360 63 21000 :=
  joinSuccess (certify part38_63) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_63 : trial 1409177690157315 2717967023735040 63 97 = true := by decide +kernel

lemma row39 : success 1409177690157315 2717967023735040 63 21000 :=
  joinSuccess (certify part39_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_63 : trial 407011430085 785163093120 63 1361 = true := by decide +kernel

lemma row40 : success 407011430085 785163093120 63 21000 :=
  joinSuccess (certify part40_63) (tailSuccess (l:=1361) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_63 : trial 24013674375015 46337708545632 63 347 = true := by decide +kernel

lemma row41 : success 24013674375015 46337708545632 63 21000 :=
  joinSuccess (certify part41_63) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_63 : trial 1416806788125885 2733937890243840 63 97 = true := by decide +kernel

lemma row42 : success 1416806788125885 2733937890243840 63 21000 :=
  joinSuccess (certify part42_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_63 : trial 21571605794505 41628183992640 63 367 = true := by decide +kernel

lemma row43 : success 21571605794505 41628183992640 63 21000 :=
  joinSuccess (certify part43_63) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_63 : trial 1272724741875795 2456756658632304 63 97 = true := by decide +kernel

lemma row44 : success 1272724741875795 2456756658632304 63 21000 :=
  joinSuccess (certify part44_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_63 : trial 1143295107108765 2206308291667200 63 97 = true := by decide +kernel

lemma row45 : success 1143295107108765 2206308291667200 63 21000 :=
  joinSuccess (certify part45_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_63 : trial 17501491493655 33762427776000 63 389 = true := by decide +kernel

lemma row46 : success 17501491493655 33762427776000 63 21000 :=
  joinSuccess (certify part46_63) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_63 : trial 1032587998125645 1992545945913600 63 101 = true := by decide +kernel

lemma row47 : success 1032587998125645 1992545945913600 63 21000 :=
  joinSuccess (certify part47_63) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_63 : trial 927579049163715 1790033902272000 63 103 = true := by decide +kernel

lemma row48 : success 927579049163715 1790033902272000 63 21000 :=
  joinSuccess (certify part48_63) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_63 : trial 752564134227165 1451784809139840 63 113 = true := by decide +kernel

lemma row49 : success 752564134227165 1451784809139840 63 21000 :=
  joinSuccess (certify part49_63) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_63 : trial 179842259805 346797158400 63 1777 = true := by decide +kernel

lemma row50 : success 179842259805 346797158400 63 21000 :=
  joinSuccess (certify part50_63) (tailSuccess (l:=1777) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_63 : trial 10610693328495 20466812298240 63 457 = true := by decide +kernel

lemma row51 : success 10610693328495 20466812298240 63 21000 :=
  joinSuccess (certify part51_63) (tailSuccess (l:=457) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_63 : trial 626030906381205 1207547705548800 63 127 = true := by decide +kernel

lemma row52 : success 626030906381205 1207547705548800 63 21000 :=
  joinSuccess (certify part52_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_63 : trial 9531639769665 18386671564800 63 479 = true := by decide +kernel

lemma row53 : success 9531639769665 18386671564800 63 21000 :=
  joinSuccess (certify part53_63) (tailSuccess (l:=479) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_63 : trial 562366746410235 1085120066849280 63 127 = true := by decide +kernel

lemma row54 : success 562366746410235 1085120066849280 63 21000 :=
  joinSuccess (certify part54_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_63 : trial 505176907792245 974500015104000 63 127 = true := by decide +kernel

lemma row55 : success 505176907792245 974500015104000 63 21000 :=
  joinSuccess (certify part55_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_63 : trial 7733217171615 14920159564800 63 509 = true := by decide +kernel

lemma row56 : success 7733217171615 14920159564800 63 21000 :=
  joinSuccess (certify part56_63) (tailSuccess (l:=509) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_63 : trial 456259813125285 880538083649280 63 131 = true := by decide +kernel

lemma row57 : success 456259813125285 880538083649280 63 21000 :=
  joinSuccess (certify part57_63) (tailSuccess (l:=131) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_63 : trial 409860510095595 791044756185600 63 137 = true := by decide +kernel

lemma row58 : success 409860510095595 791044756185600 63 21000 :=
  joinSuccess (certify part58_63) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_63 : trial 332528338379445 641574743040000 63 149 = true := by decide +kernel

lemma row59 : success 332528338379445 641574743040000 63 21000 :=
  joinSuccess (certify part59_63) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_63 : trial 3417002936295 6589193909760 63 673 = true := by decide +kernel

lemma row60 : success 3417002936295 6589193909760 63 21000 :=
  joinSuccess (certify part60_63) (tailSuccess (l:=673) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_63 : trial 201603173241405 388872260574336 63 173 = true := by decide +kernel

lemma row61 : success 201603173241405 388872260574336 63 21000 :=
  joinSuccess (certify part61_63) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_63 : trial 181101155623635 349349299326720 63 179 = true := by decide +kernel

lemma row62 : success 181101155623635 349349299326720 63 21000 :=
  joinSuccess (certify part62_63) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_63 : trial 146931126260685 283485092526720 63 191 = true := by decide +kernel

lemma row63 : success 146931126260685 283485092526720 63 21000 :=
  joinSuccess (certify part63_63) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_63 : trial 64923055789605 125194732185600 63 251 = true := by decide +kernel

lemma row64 : success 64923055789605 125194732185600 63 21000 :=
  joinSuccess (certify part64_63) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_63 : trial 3830460291586695 7388575777820160 63 67 = true := by decide +kernel

lemma row65 : success 3830460291586695 7388575777820160 63 21000 :=
  joinSuccess (certify part65_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_63 : trial 3440921956849065 6637639226803200 63 67 = true := by decide +kernel

lemma row66 : success 3440921956849065 6637639226803200 63 21000 :=
  joinSuccess (certify part66_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_63 : trial 2791691398953015 5386218818803200 63 73 = true := by decide +kernel

lemma row67 : success 2791691398953015 5386218818803200 63 21000 :=
  joinSuccess (certify part67_63) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_63 : trial 1233538060002495 2378699959426560 63 97 = true := by decide +kernel

lemma row68 : success 1233538060002495 2378699959426560 63 21000 :=
  joinSuccess (certify part68_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_63 : trial 6476314065 12522470400 63 3877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_3877 : trial 6476314065 12522470400 3877 5381 = true := by decide +kernel

lemma row69 : success 6476314065 12522470400 63 21000 :=
  joinSuccess (certify part69_63) (joinSuccess (certify part69_3877) (tailSuccess (l:=5381) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_63 : trial 382102529835 739034461440 63 1381 = true := by decide +kernel

lemma row70 : success 382102529835 739034461440 63 21000 :=
  joinSuccess (certify part70_63) (tailSuccess (l:=1381) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_63 : trial 22544049260265 43603241932800 63 359 = true := by decide +kernel

lemma row71 : success 22544049260265 43603241932800 63 21000 :=
  joinSuccess (certify part71_63) (tailSuccess (l:=359) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_63 : trial 1330098906355635 2572591482743040 63 97 = true := by decide +kernel

lemma row72 : success 1330098906355635 2572591482743040 63 21000 :=
  joinSuccess (certify part72_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_63 : trial 343244645445 663922828800 63 1429 = true := by decide +kernel

lemma row73 : success 343244645445 663922828800 63 21000 :=
  joinSuccess (certify part73_63) (tailSuccess (l:=1429) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_63 : trial 20251434081255 39182512279680 63 367 = true := by decide +kernel

lemma row74 : success 20251434081255 39182512279680 63 21000 :=
  joinSuccess (certify part74_63) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_63 : trial 1194834610794045 2311779289881600 63 97 = true := by decide +kernel

lemma row75 : success 1194834610794045 2311779289881600 63 21000 :=
  joinSuccess (certify part75_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_63 : trial 18191966208585 35188141824000 63 383 = true := by decide +kernel

lemma row76 : success 18191966208585 35188141824000 63 21000 :=
  joinSuccess (certify part76_63) (tailSuccess (l:=383) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_63 : trial 1073326006306515 2076686836646400 63 101 = true := by decide +kernel

lemma row77 : success 1073326006306515 2076686836646400 63 21000 :=
  joinSuccess (certify part77_63) (tailSuccess (l:=101) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_63 : trial 964174209055005 1864971748569600 63 103 = true := by decide +kernel

lemma row78 : success 964174209055005 1864971748569600 63 21000 :=
  joinSuccess (certify part78_63) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_63 : trial 278481504795 538750828800 63 1543 = true := by decide +kernel

lemma row79 : success 278481504795 538750828800 63 21000 :=
  joinSuccess (certify part79_63) (tailSuccess (l:=1543) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_63 : trial 16430408782905 31795278079680 63 397 = true := by decide +kernel

lemma row80 : success 16430408782905 31795278079680 63 21000 :=
  joinSuccess (certify part80_63) (tailSuccess (l:=397) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_63 : trial 969394118191395 1875930385881600 63 103 = true := by decide +kernel

lemma row81 : success 969394118191395 1875930385881600 63 21000 :=
  joinSuccess (certify part81_63) (tailSuccess (l:=103) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_63 : trial 14759519754135 28563770793600 63 409 = true := by decide +kernel

lemma row82 : success 14759519754135 28563770793600 63 21000 :=
  joinSuccess (certify part82_63) (tailSuccess (l:=409) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_63 : trial 870811665493965 1685738539668960 63 107 = true := by decide +kernel

lemma row83 : success 870811665493965 1685738539668960 63 21000 :=
  joinSuccess (certify part83_63) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_63 : trial 782254546969155 1513889828928000 63 109 = true := by decide +kernel

lemma row84 : success 782254546969155 1513889828928000 63 21000 :=
  joinSuccess (certify part84_63) (tailSuccess (l:=109) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_63 : trial 11974704706185 23166570240000 63 439 = true := by decide +kernel

lemma row85 : success 11974704706185 23166570240000 63 21000 :=
  joinSuccess (certify part85_63) (tailSuccess (l:=439) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_63 : trial 706507577664915 1367213753664000 63 113 = true := by decide +kernel

lemma row86 : success 706507577664915 1367213753664000 63 21000 :=
  joinSuccess (certify part86_63) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_63 : trial 634659349427805 1228257233280000 63 127 = true := by decide +kernel

lemma row87 : success 634659349427805 1228257233280000 63 21000 :=
  joinSuccess (certify part87_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_63 : trial 514912302365955 996162804921600 63 127 = true := by decide +kernel

lemma row88 : success 514912302365955 996162804921600 63 21000 :=
  joinSuccess (certify part88_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_63 : trial 123049967235 238553061120 63 2011 = true := by decide +kernel

lemma row89 : success 123049967235 238553061120 63 21000 :=
  joinSuccess (certify part89_63) (tailSuccess (l:=2011) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_63 : trial 7259948066865 14078606490432 63 521 = true := by decide +kernel

lemma row90 : success 7259948066865 14078606490432 63 21000 :=
  joinSuccess (certify part90_63) (tailSuccess (l:=521) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_63 : trial 428336935945035 830641758819840 63 137 = true := by decide +kernel

lemma row91 : success 428336935945035 830641758819840 63 21000 :=
  joinSuccess (certify part91_63) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_63 : trial 6521648263455 12647729888640 63 541 = true := by decide +kernel

lemma row92 : success 6521648263455 12647729888640 63 21000 :=
  joinSuccess (certify part92_63) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_63 : trial 384777247543845 746426858927904 63 139 = true := by decide +kernel

lemma row93 : success 384777247543845 746426858927904 63 21000 :=
  joinSuccess (certify part93_63) (tailSuccess (l:=139) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_63 : trial 345647357963115 670334101747200 63 149 = true := by decide +kernel

lemma row94 : success 345647357963115 670334101747200 63 21000 :=
  joinSuccess (certify part94_63) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_63 : trial 5291148591105 10263203288640 63 577 = true := by decide +kernel

lemma row95 : success 5291148591105 10263203288640 63 21000 :=
  joinSuccess (certify part95_63) (tailSuccess (l:=577) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_63 : trial 312177766875195 605700047417904 63 149 = true := by decide +kernel

lemma row96 : success 312177766875195 605700047417904 63 21000 :=
  joinSuccess (certify part96_63) (tailSuccess (l:=149) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_63 : trial 280430875328565 544139833618080 63 157 = true := by decide +kernel

lemma row97 : success 280430875328565 544139833618080 63 21000 :=
  joinSuccess (certify part97_63) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_63 : trial 227519389417515 441323163072000 63 167 = true := by decide +kernel

lemma row98 : success 227519389417515 441323163072000 63 21000 :=
  joinSuccess (certify part98_63) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_63 : trial 2337949377465 4533134284800 63 757 = true := by decide +kernel

lemma row99 : success 2337949377465 4533134284800 63 21000 :=
  joinSuccess (certify part99_63) (tailSuccess (l:=757) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_63 : trial 137939013270435 267530475041280 63 197 = true := by decide +kernel

lemma row100 : success 137939013270435 267530475041280 63 21000 :=
  joinSuccess (certify part100_63) (tailSuccess (l:=197) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part101_63 : trial 123911317005645 240340064025600 63 211 = true := by decide +kernel

lemma row101 : success 123911317005645 240340064025600 63 21000 :=
  joinSuccess (certify part101_63) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part102_63 : trial 100531823230995 195027800025600 63 223 = true := by decide +kernel

lemma row102 : success 100531823230995 195027800025600 63 21000 :=
  joinSuccess (certify part102_63) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part103_63 : trial 44421038171835 86130177534720 63 283 = true := by decide +kernel

lemma row103 : success 44421038171835 86130177534720 63 21000 :=
  joinSuccess (certify part103_63) (tailSuccess (l:=283) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part104_63 : trial 2620841252138265 5083115977507392 63 73 = true := by decide +kernel

lemma row104 : success 2620841252138265 5083115977507392 63 21000 :=
  joinSuccess (certify part104_63) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part105_63 : trial 2354315023107255 4566494412627840 63 79 = true := by decide +kernel

lemma row105 : success 2354315023107255 4566494412627840 63 21000 :=
  joinSuccess (certify part105_63) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part106_63 : trial 1910104641388905 3705555138027840 63 83 = true := by decide +kernel

lemma row106 : success 1910104641388905 3705555138027840 63 21000 :=
  joinSuccess (certify part106_63) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part107_63 : trial 843999725264865 1636473999283200 63 107 = true := by decide +kernel

lemma row107 : success 843999725264865 1636473999283200 63 21000 :=
  joinSuccess (certify part107_63) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part108_63 : trial 84192082845 162860544000 63 2287 = true := by decide +kernel

lemma row108 : success 84192082845 162860544000 63 21000 :=
  joinSuccess (certify part108_63) (tailSuccess (l:=2287) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part109_63 : trial 4967332887855 9611486438400 63 587 = true := by decide +kernel

lemma row109 : success 4967332887855 9611486438400 63 21000 :=
  joinSuccess (certify part109_63) (tailSuccess (l:=587) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part110_63 : trial 293072640383445 567080414208000 63 151 = true := by decide +kernel

lemma row110 : success 293072640383445 567080414208000 63 21000 :=
  joinSuccess (certify part110_63) (tailSuccess (l:=151) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part111_63 : trial 4462180390785 8634624768000 63 613 = true := by decide +kernel

lemma row111 : success 4462180390785 8634624768000 63 21000 :=
  joinSuccess (certify part111_63) (tailSuccess (l:=613) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part112_63 : trial 263268643056315 509586771724800 63 157 = true := by decide +kernel

lemma row112 : success 263268643056315 509586771724800 63 21000 :=
  joinSuccess (certify part112_63) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part113_63 : trial 236495560711605 457638128640000 63 163 = true := by decide +kernel

lemma row113 : success 236495560711605 457638128640000 63 21000 :=
  joinSuccess (certify part113_63) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part114_63 : trial 3620259562335 7006704768000 63 653 = true := by decide +kernel

lemma row114 : success 3620259562335 7006704768000 63 21000 :=
  joinSuccess (certify part114_63) (tailSuccess (l:=653) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part115_63 : trial 213595314177765 413512359724800 63 173 = true := by decide +kernel

lemma row115 : success 213595314177765 413512359724800 63 21000 :=
  joinSuccess (certify part115_63) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part116_63 : trial 191873756803755 371485106496000 63 179 = true := by decide +kernel

lemma row116 : success 191873756803755 371485106496000 63 21000 :=
  joinSuccess (certify part116_63) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part117_63 : trial 155671161180405 301292006400000 63 191 = true := by decide +kernel

lemma row117 : success 155671161180405 301292006400000 63 21000 :=
  joinSuccess (certify part117_63) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part118_63 : trial 1599649574055 3102493363200 63 857 = true := by decide +kernel

lemma row118 : success 1599649574055 3102493363200 63 21000 :=
  joinSuccess (certify part118_63) (tailSuccess (l:=857) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part119_63 : trial 94379324869245 183098816651520 63 223 = true := by decide +kernel

lemma row119 : success 94379324869245 183098816651520 63 21000 :=
  joinSuccess (certify part119_63) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part120_63 : trial 84781427424915 164489601830400 63 229 = true := by decide +kernel

lemma row120 : success 84781427424915 164489601830400 63 21000 :=
  joinSuccess (certify part120_63) (tailSuccess (l:=229) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part121_63 : trial 68784931684365 133477725830400 63 251 = true := by decide +kernel

lemma row121 : success 68784931684365 133477725830400 63 21000 :=
  joinSuccess (certify part121_63) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part122_63 : trial 3645601379271345 7076791278748800 63 67 = true := by decide +kernel

lemma row122 : success 3645601379271345 7076791278748800 63 21000 :=
  joinSuccess (certify part122_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part123_63 : trial 2957752062427695 5739612721920000 63 71 = true := by decide +kernel

lemma row123 : success 2957752062427695 5739612721920000 63 21000 :=
  joinSuccess (certify part123_63) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part124_63 : trial 30393341907045 58955516928000 63 331 = true := by decide +kernel

lemma row124 : success 30393341907045 58955516928000 63 21000 :=
  joinSuccess (certify part124_63) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part125_63 : trial 1793207172515655 3479358090700800 63 83 = true := by decide +kernel

lemma row125 : success 1793207172515655 3479358090700800 63 21000 :=
  joinSuccess (certify part125_63) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part126_63 : trial 1610847121073385 3125734166016000 63 89 = true := by decide +kernel

lemma row126 : success 1610847121073385 3125734166016000 63 21000 :=
  joinSuccess (certify part126_63) (tailSuccess (l:=89) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part127_63 : trial 1306913702002935 2536427126016000 63 97 = true := by decide +kernel

lemma row127 : success 1306913702002935 2536427126016000 63 21000 :=
  joinSuccess (certify part127_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part128_63 : trial 577473496233855 1120162964659200 63 127 = true := by decide +kernel

lemma row128 : success 577473496233855 1120162964659200 63 21000 :=
  joinSuccess (certify part128_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part129_63 : trial 1094497076985 2117255500800 63 971 = true := by decide +kernel

lemma row129 : success 1094497076985 2117255500800 63 21000 :=
  joinSuccess (certify part129_63) (tailSuccess (l:=971) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part130_63 : trial 64575327542115 124953362138880 63 251 = true := by decide +kernel

lemma row130 : success 64575327542115 124953362138880 63 21000 :=
  joinSuccess (certify part130_63) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part131_63 : trial 3809944324984785 7372283653785600 63 67 = true := by decide +kernel

lemma row131 : success 3809944324984785 7372283653785600 63 21000 :=
  joinSuccess (certify part131_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part132_63 : trial 58008345080205 112253749977600 63 263 = true := by decide +kernel

lemma row132 : success 58008345080205 112253749977600 63 21000 :=
  joinSuccess (certify part132_63) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part133_63 : trial 3422492359732095 6624842144511360 63 67 = true := by decide +kernel

lemma row133 : success 3422492359732095 6624842144511360 63 21000 :=
  joinSuccess (certify part133_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part134_63 : trial 3074442289250865 5949487957248000 63 71 = true := by decide +kernel

lemma row134 : success 3074442289250865 5949487957248000 63 21000 :=
  joinSuccess (certify part134_63) (tailSuccess (l:=71) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part135_63 : trial 47063374310355 91090105977600 63 277 = true := by decide +kernel

lemma row135 : success 47063374310355 91090105977600 63 21000 :=
  joinSuccess (certify part135_63) (tailSuccess (l:=277) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part136_63 : trial 2776739084310945 5375834421111360 63 73 = true := by decide +kernel

lemma row136 : success 2776739084310945 5375834421111360 63 21000 :=
  joinSuccess (certify part136_63) (tailSuccess (l:=73) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part137_63 : trial 2494358838448815 4829462470627200 63 79 = true := by decide +kernel

lemma row137 : success 2494358838448815 4829462470627200 63 21000 :=
  joinSuccess (certify part137_63) (tailSuccess (l:=79) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part138_63 : trial 2023725095345265 3916922676480000 63 83 = true := by decide +kernel

lemma row138 : success 2023725095345265 3916922676480000 63 21000 :=
  joinSuccess (certify part138_63) (tailSuccess (l:=83) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part139_63 : trial 20795444462715 40333717290240 63 367 = true := by decide +kernel

lemma row139 : success 20795444462715 40333717290240 63 21000 :=
  joinSuccess (certify part139_63) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part140_63 : trial 1226931223300185 2380361548745664 63 97 = true := by decide +kernel

lemma row140 : success 1226931223300185 2380361548745664 63 21000 :=
  joinSuccess (certify part140_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part141_63 : trial 1102158556523895 2138433937073280 63 97 = true := by decide +kernel

lemma row141 : success 1102158556523895 2138433937073280 63 21000 :=
  joinSuccess (certify part141_63) (tailSuccess (l:=97) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part142_63 : trial 894204111896745 1735266518873280 63 107 = true := by decide +kernel

lemma row142 : success 894204111896745 1735266518873280 63 21000 :=
  joinSuccess (certify part142_63) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part143_63 : trial 395113444791585 766446491289600 63 137 = true := by decide +kernel

lemma row143 : success 395113444791585 766446491289600 63 21000 :=
  joinSuccess (certify part143_63) (tailSuccess (l:=137) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part144_63 : trial 14228462000805 27524389939200 63 419 = true := by decide +kernel

lemma row144 : success 14228462000805 27524389939200 63 21000 :=
  joinSuccess (certify part144_63) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part145_63 : trial 839479258047495 1624397746245120 63 107 = true := by decide +kernel

lemma row145 : success 839479258047495 1624397746245120 63 21000 :=
  joinSuccess (certify part145_63) (tailSuccess (l:=107) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part146_63 : trial 754108486042665 1459302377702400 63 113 = true := by decide +kernel

lemma row146 : success 754108486042665 1459302377702400 63 21000 :=
  joinSuccess (certify part146_63) (tailSuccess (l:=113) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part147_63 : trial 611823866034615 1184174321702400 63 127 = true := by decide +kernel

lemma row147 : success 611823866034615 1184174321702400 63 21000 :=
  joinSuccess (certify part147_63) (tailSuccess (l:=127) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part148_63 : trial 270340778015295 524339628341760 63 157 = true := by decide +kernel

lemma row148 : success 270340778015295 524339628341760 63 21000 :=
  joinSuccess (certify part148_63) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part149_63 : trial 184970006010465 357817137638400 63 179 = true := by decide +kernel

lemma row149 : success 184970006010465 357817137638400 63 21000 :=
  joinSuccess (certify part149_63) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part150_63 : trial 3514430114198835 6816416472011520 63 67 = true := by decide +kernel

lemma row150 : success 3514430114198835 6816416472011520 63 21000 :=
  joinSuccess (certify part150_63) (tailSuccess (l:=67) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part151_63 : trial 2404610078136045 4651622857728000 63 79 = true := by decide +kernel

lemma row151 : success 2404610078136045 4651622857728000 63 21000 :=
  joinSuccess (certify part151_63) (tailSuccess (l:=79) (by decide))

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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  change 63 ≤ a at ha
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
