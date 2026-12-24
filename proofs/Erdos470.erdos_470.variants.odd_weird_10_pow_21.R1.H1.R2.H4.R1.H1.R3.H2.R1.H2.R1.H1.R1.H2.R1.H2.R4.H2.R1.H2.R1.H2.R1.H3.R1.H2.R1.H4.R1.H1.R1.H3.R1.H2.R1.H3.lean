import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1
-- Credit: @minimumnz

/-!
# First seven primes 3, 5, 13, 19, 23, 31, 109

Following Fang (https://arxiv.org/abs/2207.12906), consider the excess
over twice the number. Extend the calculations of the cases with seventh
primes 43, 47 and 53 by bounding the size of summands in the interval argument.
To grow by a multiplier m, take a representative for the residue modulo m
from divisors strictly below m. This keeps them disjoint from all scaled
summands, even for repeated prime factors.

The eighth prime is at least 151. Allow arbitrary positive exponents
from 13 on. Size and deficiency of the prefix and of its product with the
eighth prime leave 101 exponent patterns for the first seven primes.

Small excesses 6 and 18 have explicit representations. To exclude 30,
let t be the number with all factors of the last prime c removed, s the
divisor sum of t, A = 2*t-s. For exponent one A divides s-30. For
exponents two and three A*c lies strictly between s and s+A, so c is
determined. Check the resulting tests on a bounded set of pairs a,b,
sieved by coprimality with 150 factorial.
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

def big : List ℕ := [95980495, 57588297, 22149345, 19196099, 15154815, 12519195, 9288435, 7383115, 5051605, 4429869, 4173065, 3096145, 3030963, 2641665, 2503839, 1857687, 1476623, 1165755, 1010321, 963015, 880555, 834613, 714495, 658905, 619229, 528333, 488865, 403845, 388585, 321005, 238165, 233151, 219635, 203205, 192603, 176111, 162955, 142899, 139035, 134615, 131781, 114855, 97773, 85215, 80769, 77717, 67735, 64201, 50685, 47633, 46345, 43927, 40641, 38285, 37605, 32591, 31065, 28405, 27807, 26923, 22971, 21255, 17043, 16895, 13547, 12535, 10695, 10355, 10137, 9269, 8835, 7657, 7521, 7085, 6555, 6213, 6045, 5681, 4485, 4251, 3705, 3565, 3379, 2945, 2507, 2185, 2139, 2071, 2015, 1767, 1635, 1495, 1417, 1311, 1235, 1209, 897, 741, 713, 589, 545, 465, 437, 403, 345, 327, 299, 285, 247, 195, 155, 115, 109, 95, 93, 69, 65]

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
    (lo : 31 ≤ e) (hi : e ≤ 279764084) :
    Rep ((287941485 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 279764084 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 287941485 ∧ x < 287941485 := by decide +kernel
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

lemma global_cover {b c d : ℕ} (hb : 151 ≤ b) (bc : b < c) (hd : 151 ≤ d)
    (lim : 287941485*b*c*d < 10^21) :
    Covers (287941485*b*c*d) (279764084*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 161000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 287941485 hb) hc)
    omega
  have cu : c ≤ 161000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 287941485 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 287941485 k.le) (k.le.trans bc.le)) hd
    omega
  have base : Strong 287941485 279764084 := by
    intro d e h l u t
    exact initial_low (by omega) t l u
  have first := grow_factor base (show 58 ≤ b by omega) (by omega)
  have second := grow_factor first (show 58 ≤ c by omega) (by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 279764084 hb) hc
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

def band (i : ℕ) := (List.range' (151 + 256*i) 256).filter fun p => Nat.gcd p (150!) == 1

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
  let i := (a-151)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 151)/256+1)-i)).all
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

lemma final_step {n s b c k : ℕ} (lo : 151 ≤ b) (bc : b < c) (hs : 30 < s)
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

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 151 ≤ p) : p ∈ band ((p-151)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-151)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 151 ≤ a) (hab : a < b) (pb : b.Prime)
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
  have row := List.all_eq_true.mp ok ((b-151)/256)
    (List.mem_range'.mpr ⟨(b-151)/256-(a-151)/256,by omega,by omega⟩)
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
    (ha : 151 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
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
  obtain ⟨l,t⟩ := final_step (by omega : 151 ≤ b) bc lb sb hz lim eqn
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
  ∀ a : ℕ, 151 ≤ a → l ≤ a → a < h → a.Prime → n*a^3 < 10^21 → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (150!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa _
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (150!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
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
  (15*13^i*19^j*23^k*31^l*109^m,24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 109 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 151 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover
open Nat

def choices : List (ℕ × ℕ) := [(287941485,567705600),
  (31385621865,61885071360),
  (3421032783285,6745477939200),
  (8926186035,17616614400),
  (972954277815,1920371120640),
  (106052016281835,209320612300800),
  (276711767085,546132787200),
  (30161582612265,59533438648320),
  (8578064779635,16930134144000),
  (265920008168685,524834176204800),
  (6622654155,13080883200),
  (721869302895,1425935185920),
  (78683754015555,155427054182400),
  (205302278805,405916156800),
  (22377948389745,44248551238080),
  (6364370642955,12583809638400),
  (197295489931605,390098507568000),
  (152321045565,300883968000),
  (16602993966585,32799087820800),
  (4721952412515,9336805632000),
  (146380524787965,289450377216000),
  (3503384047995,6920354918400),
  (108604905487845,214747263561600),
  (80577833103885,159168186777600),
  (5470888215,10814791680),
  (596326815435,1178910609408),
  (64999622882415,128501354741760),
  (169597534665,335596504320),
  (18486131278485,36583069848192),
  (5257523574615,10403829596160),
  (162983230813065,322519055443200),
  (125830428945,249190824960),
  (13715516755005,27164065291776),
  (3900743297295,7732702787040),
  (120923042216145,239721573611520),
  (2894099865735,5731839590400),
  (89717095837785,177866147289600),
  (66564296911905,131832761195520),
  (103946876085,205509427200),
  (11330209493265,22402395832320),
  (3222353158635,6377214412800),
  (99892947917685,197700068966400),
  (2390778149955,4735279718400),
  (260594818345095,516188537303040),
  (74114122648605,146941648761600),
  (54987897448965,108919996416000),
  (1974990645615,3904707502080),
  (215273980372035,425648615067648),
  (61224710014065,121167954673920),
  (45424784849145,89970968693760),
  (37524822266685,74189470924800),
  (3743239305,7420723200),
  (408013084245,808926289920),
  (44473426182705,88173033062400),
  (116040418455,230274316800),
  (12648405611595,25101993934080),
  (3597252972105,7138735718400),
  (111514842135255,221301039168000),
  (86094504015,170985830400),
  (9384300937635,18639009930240),
  (2668929624465,5305904049600),
  (82736818358415,164488368844800),
  (1980173592345,3932983296000),
  (215838921565605,428730933657600),
  (61385381362695,122045387904000),
  (45543992623935,90458925004800),
  (71121546795,141364776960),
  (7752248600655,15410045822976),
  (2204767950645,4386725735040),
  (68347806469995,135992915435520),
  (1635795576285,3257280069120),
  (37623298254555,74923331788800),
  (1351309389105,2686301798400),
  (147292723412445,292831316951040),
  (41890591062255,83359302681600),
  (31080115949415,61896870604800),
  (25674878392995,51040105205760),
  (48662110965,96509952000),
  (5304170095185,10520462131200),
  (1508525439915,2994824448000),
  (164429272950735,326463090508800),
  (46764288637365,92842573824000),
  (1119228552195,2223750144000),
  (121995912189255,242408981606400),
  (34696085118045,69005746656000),
  (25742256700485,51150274560000),
  (924580108335,1838514585600),
  (100779231808515,200414803599360),
  (28661983358385,57051405734400),
  (21265342491705,42362440243200),
  (17567022058365,34936602624000),
  (632607442545,1254669926400),
  (68954211237405,136770428067840),
  (19610830718895,38933976153600),
  (14549971178535,28909686220800),
  (12019541408355,23901462097920),
  (8223896753085,16310749593600),
  (254940799345635,506142948326400),
  (189149625320955,375826855219200),
  (156254038308615,310719779758080),
  (106910657790105,212039785267200)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma include_choice {i j k l m : ℕ} (hi : i ∈ [1, 2, 3, 4, 5, 6]) (hj : j ∈ [1, 2, 3, 4, 5]) (hk : k ∈ [1, 2, 3, 4, 5]) (hl : l ∈ [1, 2, 3, 4, 5]) (hm : m ∈ [1, 2, 3])
    (h : admissible (prefixes i j k l m).1 (prefixes i j k l m).2) : prefixes i j k l m ∈ choices := by
  have t : ∀ i ∈ [1, 2, 3, 4, 5, 6], ∀ j ∈ [1, 2, 3, 4, 5], ∀ k ∈ [1, 2, 3, 4, 5], ∀ l ∈ [1, 2, 3, 4, 5], ∀ m ∈ [1, 2, 3],
      let q := prefixes i j k l m
      (q.2 < 2*q.1 ∧ q.1 * (max 151 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t i hi j hj k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 151 21000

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
    total (15*13^i*19^j*23^k*31^l*109^m) = 24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 109 m := by
  have h0 := (show Coprime 15 13 by decide)
  have h1 := ((show Coprime 15 19 by decide).mul_left ((show Coprime 13 19 by decide).pow_left i))
  have h2 := (((show Coprime 15 23 by decide).mul_left ((show Coprime 13 23 by decide).pow_left i)).mul_left ((show Coprime 19 23 by decide).pow_left j))
  have h3 := ((((show Coprime 15 31 by decide).mul_left ((show Coprime 13 31 by decide).pow_left i)).mul_left ((show Coprime 19 31 by decide).pow_left j)).mul_left ((show Coprime 23 31 by decide).pow_left k))
  have h4 := (((((show Coprime 15 109 by decide).mul_left ((show Coprime 13 109 by decide).pow_left i)).mul_left ((show Coprime 19 109 by decide).pow_left j)).mul_left ((show Coprime 23 109 by decide).pow_left k)).mul_left ((show Coprime 31 109 by decide).pow_left l))
  rw [addpp _ (by decide) h4, addpp _ (by decide) h3, addpp _ (by decide) h2, addpp _ (by decide) h1, addpp _ (by decide) h0]
  rw [show 15 = 1*3*5 by decide]
  rw [more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 151 ≤ p) (i j k l m : ℕ) :
    Coprime (15*13^i*19^j*23^k*31^l*109^m) p := by
  have u {d : ℕ} (hd : 0 < d) (lt : d < p) : Coprime d p :=
    (h.coprime_iff_not_dvd.mpr (fun r => lt.not_ge (Nat.le_of_dvd hd r))).symm
  repeat' apply Coprime.mul_left
  all_goals first | apply Coprime.pow_left | skip
  all_goals exact u (by decide) (by omega)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {i j k l m a b c x y z : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 151 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z < 10^21) :
    i ∈ [1, 2, 3, 4, 5, 6] ∧ j ∈ [1, 2, 3, 4, 5] ∧ k ∈ [1, 2, 3, 4, 5] ∧ l ∈ [1, 2, 3, 4, 5] ∧ m ∈ [1, 2, 3] ∧
    a < 21000 ∧ (x=1 ∨ x=2 ∨ x=3) ∧ (y=1 ∨ y=2 ∨ y=3) ∧ (z=1 ∨ z=2 ∨ z=3) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {o d u v w p q r : ℕ} (ho : o ≤ 13^i) (hd : d ≤ 19^j) (hu : u ≤ 23^k) (hv : v ≤ 31^l) (hw : w ≤ 109^m)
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
  have w := lower (by decide : 0 < 109) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p4 {t i : ℕ} (h : 151 ≤ t) (he : 4 ≤ i) : 151^4 ≤ t^i :=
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
  have upm : m < 4 := by
    by_contra! he
    have t := bd o d u v (Nat.pow_le_pow_right (by decide : 0 < 109) he) p q r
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

lemma feasible {n s a : ℕ} (ha : 151 ≤ a) (h : s < 2*n)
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
    (ha : 151 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*13^(i-1)*19^(j-1)*23^(k-1)*31^(l-1)*109^(m-1)*b^(y-1)*c^(z-1)
  have dp : 151 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z = 287941485*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hi,←Nat.sub_add_cancel hj,←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 151 ≤ c) (hz : z=1 ∨ z=2 ∨ z=3) :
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
    (ha : 151 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z < 10^21) :
    let n := 15*13^i*19^j*23^k*31^l*109^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ei,ej,ek,el,em,au,ex,ey,ez⟩ := exp_bounds hi hj hk hl hm ha ab bc hx hy hz lim
  let P := 15*13^i*19^j*23^k*31^l*109^m
  let S := 24*geom 13 i*geom 19 j*geom 23 k*geom 31 l*geom 109 m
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
lemma part0_151 : trial 287941485 567705600 151 3967 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_3967 : trial 287941485 567705600 3967 7789 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_7789 : trial 287941485 567705600 7789 11593 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_11593 : trial 287941485 567705600 11593 15149 = true := by decide +kernel

lemma row0 : success 287941485 567705600 151 21000 :=
  joinSuccess (certify part0_151) (joinSuccess (certify part0_3967) (joinSuccess (certify part0_7789) (joinSuccess (certify part0_11593) (tailSuccess (l:=15149) (by decide)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_151 : trial 31385621865 61885071360 151 3181 = true := by decide +kernel

lemma row1 : success 31385621865 61885071360 151 21000 :=
  joinSuccess (certify part1_151) (tailSuccess (l:=3181) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_151 : trial 3421032783285 6745477939200 151 673 = true := by decide +kernel

lemma row2 : success 3421032783285 6745477939200 151 21000 :=
  joinSuccess (certify part2_151) (tailSuccess (l:=673) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_151 : trial 8926186035 17616614400 151 3967 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_3967 : trial 8926186035 17616614400 3967 4831 = true := by decide +kernel

lemma row3 : success 8926186035 17616614400 151 21000 :=
  joinSuccess (certify part3_151) (joinSuccess (certify part3_3967) (tailSuccess (l:=4831) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_151 : trial 972954277815 1920371120640 151 1013 = true := by decide +kernel

lemma row4 : success 972954277815 1920371120640 151 21000 :=
  joinSuccess (certify part4_151) (tailSuccess (l:=1013) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_151 : trial 106052016281835 209320612300800 151 223 = true := by decide +kernel

lemma row5 : success 106052016281835 209320612300800 151 21000 :=
  joinSuccess (certify part5_151) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_151 : trial 276711767085 546132787200 151 1543 = true := by decide +kernel

lemma row6 : success 276711767085 546132787200 151 21000 :=
  joinSuccess (certify part6_151) (tailSuccess (l:=1543) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_151 : trial 30161582612265 59533438648320 151 331 = true := by decide +kernel

lemma row7 : success 30161582612265 59533438648320 151 21000 :=
  joinSuccess (certify part7_151) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part8_151 : trial 8578064779635 16930134144000 151 491 = true := by decide +kernel

lemma row8 : success 8578064779635 16930134144000 151 21000 :=
  joinSuccess (certify part8_151) (tailSuccess (l:=491) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part9_151 : trial 265920008168685 524834176204800 151 157 = true := by decide +kernel

lemma row9 : success 265920008168685 524834176204800 151 21000 :=
  joinSuccess (certify part9_151) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_151 : trial 6622654155 13080883200 151 3967 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part10_3967 : trial 6622654155 13080883200 3967 5333 = true := by decide +kernel

lemma row10 : success 6622654155 13080883200 151 21000 :=
  joinSuccess (certify part10_151) (joinSuccess (certify part10_3967) (tailSuccess (l:=5333) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part11_151 : trial 721869302895 1425935185920 151 1117 = true := by decide +kernel

lemma row11 : success 721869302895 1425935185920 151 21000 :=
  joinSuccess (certify part11_151) (tailSuccess (l:=1117) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part12_151 : trial 78683754015555 155427054182400 151 239 = true := by decide +kernel

lemma row12 : success 78683754015555 155427054182400 151 21000 :=
  joinSuccess (certify part12_151) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part13_151 : trial 205302278805 405916156800 151 1697 = true := by decide +kernel

lemma row13 : success 205302278805 405916156800 151 21000 :=
  joinSuccess (certify part13_151) (tailSuccess (l:=1697) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part14_151 : trial 22377948389745 44248551238080 151 359 = true := by decide +kernel

lemma row14 : success 22377948389745 44248551238080 151 21000 :=
  joinSuccess (certify part14_151) (tailSuccess (l:=359) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part15_151 : trial 6364370642955 12583809638400 151 541 = true := by decide +kernel

lemma row15 : success 6364370642955 12583809638400 151 21000 :=
  joinSuccess (certify part15_151) (tailSuccess (l:=541) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part16_151 : trial 197295489931605 390098507568000 151 173 = true := by decide +kernel

lemma row16 : success 197295489931605 390098507568000 151 21000 :=
  joinSuccess (certify part16_151) (tailSuccess (l:=173) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part17_151 : trial 152321045565 300883968000 151 1873 = true := by decide +kernel

lemma row17 : success 152321045565 300883968000 151 21000 :=
  joinSuccess (certify part17_151) (tailSuccess (l:=1873) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part18_151 : trial 16602993966585 32799087820800 151 397 = true := by decide +kernel

lemma row18 : success 16602993966585 32799087820800 151 21000 :=
  joinSuccess (certify part18_151) (tailSuccess (l:=397) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part19_151 : trial 4721952412515 9336805632000 151 599 = true := by decide +kernel

lemma row19 : success 4721952412515 9336805632000 151 21000 :=
  joinSuccess (certify part19_151) (tailSuccess (l:=599) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part20_151 : trial 146380524787965 289450377216000 151 191 = true := by decide +kernel

lemma row20 : success 146380524787965 289450377216000 151 21000 :=
  joinSuccess (certify part20_151) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part21_151 : trial 3503384047995 6920354918400 151 659 = true := by decide +kernel

lemma row21 : success 3503384047995 6920354918400 151 21000 :=
  joinSuccess (certify part21_151) (tailSuccess (l:=659) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part22_151 : trial 108604905487845 214747263561600 151 211 = true := by decide +kernel

lemma row22 : success 108604905487845 214747263561600 151 21000 :=
  joinSuccess (certify part22_151) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part23_151 : trial 80577833103885 159168186777600 151 233 = true := by decide +kernel

lemma row23 : success 80577833103885 159168186777600 151 21000 :=
  joinSuccess (certify part23_151) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_151 : trial 5470888215 10814791680 151 3967 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part24_3967 : trial 5470888215 10814791680 3967 5683 = true := by decide +kernel

lemma row24 : success 5470888215 10814791680 151 21000 :=
  joinSuccess (certify part24_151) (joinSuccess (certify part24_3967) (tailSuccess (l:=5683) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part25_151 : trial 596326815435 1178910609408 151 1193 = true := by decide +kernel

lemma row25 : success 596326815435 1178910609408 151 21000 :=
  joinSuccess (certify part25_151) (tailSuccess (l:=1193) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part26_151 : trial 64999622882415 128501354741760 151 251 = true := by decide +kernel

lemma row26 : success 64999622882415 128501354741760 151 21000 :=
  joinSuccess (certify part26_151) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part27_151 : trial 169597534665 335596504320 151 1811 = true := by decide +kernel

lemma row27 : success 169597534665 335596504320 151 21000 :=
  joinSuccess (certify part27_151) (tailSuccess (l:=1811) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part28_151 : trial 18486131278485 36583069848192 151 379 = true := by decide +kernel

lemma row28 : success 18486131278485 36583069848192 151 21000 :=
  joinSuccess (certify part28_151) (tailSuccess (l:=379) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part29_151 : trial 5257523574615 10403829596160 151 577 = true := by decide +kernel

lemma row29 : success 5257523574615 10403829596160 151 21000 :=
  joinSuccess (certify part29_151) (tailSuccess (l:=577) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part30_151 : trial 162983230813065 322519055443200 151 191 = true := by decide +kernel

lemma row30 : success 162983230813065 322519055443200 151 21000 :=
  joinSuccess (certify part30_151) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part31_151 : trial 125830428945 249190824960 151 1997 = true := by decide +kernel

lemma row31 : success 125830428945 249190824960 151 21000 :=
  joinSuccess (certify part31_151) (tailSuccess (l:=1997) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part32_151 : trial 13715516755005 27164065291776 151 419 = true := by decide +kernel

lemma row32 : success 13715516755005 27164065291776 151 21000 :=
  joinSuccess (certify part32_151) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part33_151 : trial 3900743297295 7732702787040 151 641 = true := by decide +kernel

lemma row33 : success 3900743297295 7732702787040 151 21000 :=
  joinSuccess (certify part33_151) (tailSuccess (l:=641) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part34_151 : trial 120923042216145 239721573611520 151 211 = true := by decide +kernel

lemma row34 : success 120923042216145 239721573611520 151 21000 :=
  joinSuccess (certify part34_151) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part35_151 : trial 2894099865735 5731839590400 151 709 = true := by decide +kernel

lemma row35 : success 2894099865735 5731839590400 151 21000 :=
  joinSuccess (certify part35_151) (tailSuccess (l:=709) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part36_151 : trial 89717095837785 177866147289600 151 227 = true := by decide +kernel

lemma row36 : success 89717095837785 177866147289600 151 21000 :=
  joinSuccess (certify part36_151) (tailSuccess (l:=227) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part37_151 : trial 66564296911905 131832761195520 151 251 = true := by decide +kernel

lemma row37 : success 66564296911905 131832761195520 151 21000 :=
  joinSuccess (certify part37_151) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part38_151 : trial 103946876085 205509427200 151 2129 = true := by decide +kernel

lemma row38 : success 103946876085 205509427200 151 21000 :=
  joinSuccess (certify part38_151) (tailSuccess (l:=2129) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part39_151 : trial 11330209493265 22402395832320 151 449 = true := by decide +kernel

lemma row39 : success 11330209493265 22402395832320 151 21000 :=
  joinSuccess (certify part39_151) (tailSuccess (l:=449) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part40_151 : trial 3222353158635 6377214412800 151 683 = true := by decide +kernel

lemma row40 : success 3222353158635 6377214412800 151 21000 :=
  joinSuccess (certify part40_151) (tailSuccess (l:=683) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part41_151 : trial 99892947917685 197700068966400 151 223 = true := by decide +kernel

lemma row41 : success 99892947917685 197700068966400 151 21000 :=
  joinSuccess (certify part41_151) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part42_151 : trial 2390778149955 4735279718400 151 751 = true := by decide +kernel

lemma row42 : success 2390778149955 4735279718400 151 21000 :=
  joinSuccess (certify part42_151) (tailSuccess (l:=751) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part43_151 : trial 260594818345095 516188537303040 151 157 = true := by decide +kernel

lemma row43 : success 260594818345095 516188537303040 151 21000 :=
  joinSuccess (certify part43_151) (tailSuccess (l:=157) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part44_151 : trial 74114122648605 146941648761600 151 239 = true := by decide +kernel

lemma row44 : success 74114122648605 146941648761600 151 21000 :=
  joinSuccess (certify part44_151) (tailSuccess (l:=239) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part45_151 : trial 54987897448965 108919996416000 151 263 = true := by decide +kernel

lemma row45 : success 54987897448965 108919996416000 151 21000 :=
  joinSuccess (certify part45_151) (tailSuccess (l:=263) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part46_151 : trial 1974990645615 3904707502080 151 809 = true := by decide +kernel

lemma row46 : success 1974990645615 3904707502080 151 21000 :=
  joinSuccess (certify part46_151) (tailSuccess (l:=809) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part47_151 : trial 215273980372035 425648615067648 151 167 = true := by decide +kernel

lemma row47 : success 215273980372035 425648615067648 151 21000 :=
  joinSuccess (certify part47_151) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part48_151 : trial 61224710014065 121167954673920 151 257 = true := by decide +kernel

lemma row48 : success 61224710014065 121167954673920 151 21000 :=
  joinSuccess (certify part48_151) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part49_151 : trial 45424784849145 89970968693760 151 281 = true := by decide +kernel

lemma row49 : success 45424784849145 89970968693760 151 21000 :=
  joinSuccess (certify part49_151) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part50_151 : trial 37524822266685 74189470924800 151 307 = true := by decide +kernel

lemma row50 : success 37524822266685 74189470924800 151 21000 :=
  joinSuccess (certify part50_151) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_151 : trial 3743239305 7420723200 151 3967 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part51_3967 : trial 3743239305 7420723200 3967 6449 = true := by decide +kernel

lemma row51 : success 3743239305 7420723200 151 21000 :=
  joinSuccess (certify part51_151) (joinSuccess (certify part51_3967) (tailSuccess (l:=6449) (by decide)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part52_151 : trial 408013084245 808926289920 151 1361 = true := by decide +kernel

lemma row52 : success 408013084245 808926289920 151 21000 :=
  joinSuccess (certify part52_151) (tailSuccess (l:=1361) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part53_151 : trial 44473426182705 88173033062400 151 283 = true := by decide +kernel

lemma row53 : success 44473426182705 88173033062400 151 21000 :=
  joinSuccess (certify part53_151) (tailSuccess (l:=283) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part54_151 : trial 116040418455 230274316800 151 2053 = true := by decide +kernel

lemma row54 : success 116040418455 230274316800 151 21000 :=
  joinSuccess (certify part54_151) (tailSuccess (l:=2053) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part55_151 : trial 12648405611595 25101993934080 151 431 = true := by decide +kernel

lemma row55 : success 12648405611595 25101993934080 151 21000 :=
  joinSuccess (certify part55_151) (tailSuccess (l:=431) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part56_151 : trial 3597252972105 7138735718400 151 653 = true := by decide +kernel

lemma row56 : success 3597252972105 7138735718400 151 21000 :=
  joinSuccess (certify part56_151) (tailSuccess (l:=653) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part57_151 : trial 111514842135255 221301039168000 151 211 = true := by decide +kernel

lemma row57 : success 111514842135255 221301039168000 151 21000 :=
  joinSuccess (certify part57_151) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part58_151 : trial 86094504015 170985830400 151 2267 = true := by decide +kernel

lemma row58 : success 86094504015 170985830400 151 21000 :=
  joinSuccess (certify part58_151) (tailSuccess (l:=2267) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part59_151 : trial 9384300937635 18639009930240 151 479 = true := by decide +kernel

lemma row59 : success 9384300937635 18639009930240 151 21000 :=
  joinSuccess (certify part59_151) (tailSuccess (l:=479) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part60_151 : trial 2668929624465 5305904049600 151 727 = true := by decide +kernel

lemma row60 : success 2668929624465 5305904049600 151 21000 :=
  joinSuccess (certify part60_151) (tailSuccess (l:=727) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part61_151 : trial 82736818358415 164488368844800 151 233 = true := by decide +kernel

lemma row61 : success 82736818358415 164488368844800 151 21000 :=
  joinSuccess (certify part61_151) (tailSuccess (l:=233) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part62_151 : trial 1980173592345 3932983296000 151 797 = true := by decide +kernel

lemma row62 : success 1980173592345 3932983296000 151 21000 :=
  joinSuccess (certify part62_151) (tailSuccess (l:=797) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part63_151 : trial 215838921565605 428730933657600 151 167 = true := by decide +kernel

lemma row63 : success 215838921565605 428730933657600 151 21000 :=
  joinSuccess (certify part63_151) (tailSuccess (l:=167) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part64_151 : trial 61385381362695 122045387904000 151 257 = true := by decide +kernel

lemma row64 : success 61385381362695 122045387904000 151 21000 :=
  joinSuccess (certify part64_151) (tailSuccess (l:=257) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part65_151 : trial 45543992623935 90458925004800 151 281 = true := by decide +kernel

lemma row65 : success 45543992623935 90458925004800 151 21000 :=
  joinSuccess (certify part65_151) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part66_151 : trial 71121546795 141364776960 151 2417 = true := by decide +kernel

lemma row66 : success 71121546795 141364776960 151 21000 :=
  joinSuccess (certify part66_151) (tailSuccess (l:=2417) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part67_151 : trial 7752248600655 15410045822976 151 509 = true := by decide +kernel

lemma row67 : success 7752248600655 15410045822976 151 21000 :=
  joinSuccess (certify part67_151) (tailSuccess (l:=509) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part68_151 : trial 2204767950645 4386725735040 151 769 = true := by decide +kernel

lemma row68 : success 2204767950645 4386725735040 151 21000 :=
  joinSuccess (certify part68_151) (tailSuccess (l:=769) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part69_151 : trial 68347806469995 135992915435520 151 251 = true := by decide +kernel

lemma row69 : success 68347806469995 135992915435520 151 21000 :=
  joinSuccess (certify part69_151) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part70_151 : trial 1635795576285 3257280069120 151 853 = true := by decide +kernel

lemma row70 : success 1635795576285 3257280069120 151 21000 :=
  joinSuccess (certify part70_151) (tailSuccess (l:=853) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part71_151 : trial 37623298254555 74923331788800 151 307 = true := by decide +kernel

lemma row71 : success 37623298254555 74923331788800 151 21000 :=
  joinSuccess (certify part71_151) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part72_151 : trial 1351309389105 2686301798400 151 907 = true := by decide +kernel

lemma row72 : success 1351309389105 2686301798400 151 21000 :=
  joinSuccess (certify part72_151) (tailSuccess (l:=907) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part73_151 : trial 147292723412445 292831316951040 151 191 = true := by decide +kernel

lemma row73 : success 147292723412445 292831316951040 151 21000 :=
  joinSuccess (certify part73_151) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part74_151 : trial 41890591062255 83359302681600 151 293 = true := by decide +kernel

lemma row74 : success 41890591062255 83359302681600 151 21000 :=
  joinSuccess (certify part74_151) (tailSuccess (l:=293) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part75_151 : trial 31080115949415 61896870604800 151 331 = true := by decide +kernel

lemma row75 : success 31080115949415 61896870604800 151 21000 :=
  joinSuccess (certify part75_151) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part76_151 : trial 25674878392995 51040105205760 151 347 = true := by decide +kernel

lemma row76 : success 25674878392995 51040105205760 151 21000 :=
  joinSuccess (certify part76_151) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part77_151 : trial 48662110965 96509952000 151 2741 = true := by decide +kernel

lemma row77 : success 48662110965 96509952000 151 21000 :=
  joinSuccess (certify part77_151) (tailSuccess (l:=2741) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part78_151 : trial 5304170095185 10520462131200 151 577 = true := by decide +kernel

lemma row78 : success 5304170095185 10520462131200 151 21000 :=
  joinSuccess (certify part78_151) (tailSuccess (l:=577) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part79_151 : trial 1508525439915 2994824448000 151 877 = true := by decide +kernel

lemma row79 : success 1508525439915 2994824448000 151 21000 :=
  joinSuccess (certify part79_151) (tailSuccess (l:=877) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part80_151 : trial 164429272950735 326463090508800 151 191 = true := by decide +kernel

lemma row80 : success 164429272950735 326463090508800 151 21000 :=
  joinSuccess (certify part80_151) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part81_151 : trial 46764288637365 92842573824000 151 281 = true := by decide +kernel

lemma row81 : success 46764288637365 92842573824000 151 21000 :=
  joinSuccess (certify part81_151) (tailSuccess (l:=281) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part82_151 : trial 1119228552195 2223750144000 151 967 = true := by decide +kernel

lemma row82 : success 1119228552195 2223750144000 151 21000 :=
  joinSuccess (certify part82_151) (tailSuccess (l:=967) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part83_151 : trial 121995912189255 242408981606400 151 211 = true := by decide +kernel

lemma row83 : success 121995912189255 242408981606400 151 21000 :=
  joinSuccess (certify part83_151) (tailSuccess (l:=211) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part84_151 : trial 34696085118045 69005746656000 151 307 = true := by decide +kernel

lemma row84 : success 34696085118045 69005746656000 151 21000 :=
  joinSuccess (certify part84_151) (tailSuccess (l:=307) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part85_151 : trial 25742256700485 51150274560000 151 347 = true := by decide +kernel

lemma row85 : success 25742256700485 51150274560000 151 21000 :=
  joinSuccess (certify part85_151) (tailSuccess (l:=347) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part86_151 : trial 924580108335 1838514585600 151 1031 = true := by decide +kernel

lemma row86 : success 924580108335 1838514585600 151 21000 :=
  joinSuccess (certify part86_151) (tailSuccess (l:=1031) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part87_151 : trial 100779231808515 200414803599360 151 223 = true := by decide +kernel

lemma row87 : success 100779231808515 200414803599360 151 21000 :=
  joinSuccess (certify part87_151) (tailSuccess (l:=223) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part88_151 : trial 28661983358385 57051405734400 151 331 = true := by decide +kernel

lemma row88 : success 28661983358385 57051405734400 151 21000 :=
  joinSuccess (certify part88_151) (tailSuccess (l:=331) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part89_151 : trial 21265342491705 42362440243200 151 367 = true := by decide +kernel

lemma row89 : success 21265342491705 42362440243200 151 21000 :=
  joinSuccess (certify part89_151) (tailSuccess (l:=367) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part90_151 : trial 17567022058365 34936602624000 151 389 = true := by decide +kernel

lemma row90 : success 17567022058365 34936602624000 151 21000 :=
  joinSuccess (certify part90_151) (tailSuccess (l:=389) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part91_151 : trial 632607442545 1254669926400 151 1171 = true := by decide +kernel

lemma row91 : success 632607442545 1254669926400 151 21000 :=
  joinSuccess (certify part91_151) (tailSuccess (l:=1171) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part92_151 : trial 68954211237405 136770428067840 151 251 = true := by decide +kernel

lemma row92 : success 68954211237405 136770428067840 151 21000 :=
  joinSuccess (certify part92_151) (tailSuccess (l:=251) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part93_151 : trial 19610830718895 38933976153600 151 373 = true := by decide +kernel

lemma row93 : success 19610830718895 38933976153600 151 21000 :=
  joinSuccess (certify part93_151) (tailSuccess (l:=373) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part94_151 : trial 14549971178535 28909686220800 151 419 = true := by decide +kernel

lemma row94 : success 14549971178535 28909686220800 151 21000 :=
  joinSuccess (certify part94_151) (tailSuccess (l:=419) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part95_151 : trial 12019541408355 23901462097920 151 439 = true := by decide +kernel

lemma row95 : success 12019541408355 23901462097920 151 21000 :=
  joinSuccess (certify part95_151) (tailSuccess (l:=439) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part96_151 : trial 8223896753085 16310749593600 151 499 = true := by decide +kernel

lemma row96 : success 8223896753085 16310749593600 151 21000 :=
  joinSuccess (certify part96_151) (tailSuccess (l:=499) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part97_151 : trial 254940799345635 506142948326400 151 163 = true := by decide +kernel

lemma row97 : success 254940799345635 506142948326400 151 21000 :=
  joinSuccess (certify part97_151) (tailSuccess (l:=163) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part98_151 : trial 189149625320955 375826855219200 151 179 = true := by decide +kernel

lemma row98 : success 189149625320955 375826855219200 151 21000 :=
  joinSuccess (certify part98_151) (tailSuccess (l:=179) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part99_151 : trial 156254038308615 310719779758080 151 191 = true := by decide +kernel

lemma row99 : success 156254038308615 310719779758080 151 21000 :=
  joinSuccess (certify part99_151) (tailSuccess (l:=191) (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part100_151 : trial 106910657790105 212039785267200 151 211 = true := by decide +kernel

lemma row100 : success 106910657790105 212039785267200 151 21000 :=
  joinSuccess (certify part100_151) (tailSuccess (l:=211) (by decide))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  change 109 = p6 at ep6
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
  change 151 ≤ a at ha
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
