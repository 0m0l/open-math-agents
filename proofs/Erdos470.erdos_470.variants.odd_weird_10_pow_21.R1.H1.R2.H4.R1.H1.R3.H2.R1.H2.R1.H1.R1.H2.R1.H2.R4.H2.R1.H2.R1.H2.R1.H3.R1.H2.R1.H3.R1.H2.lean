import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1
-- Credit: @minimumnz

/-!
# The full branch with first seven primes 3, 5, 13, 19, 23, 31, 47

We use Fang's characterization by the excess over twice the number
(https://arxiv.org/abs/2207.12906), extending the interval and sieve
arguments of my branch through 43 (LTS receipt 90192) to repeated factors.

Deficiency rules out extra copies of 13 and 19. With B the product of
the seven primes, B*a is a proper divisor, so a ≥ 420. Size bounds the
remaining exponents, and just eight patterns for the first seven primes
survive an additional deficiency test.

For n = B*b*c*d, with a dividing d and a < b < c the last three primes,
first lift an interval of subset sums to B*b*c. To multiply by the
possibly composite d use a residue correction made from divisors less
than d. These cannot collide with any scaled divisor.

The only remaining excess is 30. Given a prefix of value t and divisor
sum s, put A = 2*t-s. If the final exponent is one then A*c = s-30.
If it is two, A*c^2 + 30 = s*(c+1) forces c = floor(s/A)+1.
This eliminates the largest prime in both cases. The kernel verifies
the remaining prime-pair tests in bounded intervals.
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

def small : List ℕ := [47,39,31,23,19,15,13,5,3,1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 165)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 166, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [41386085, 24831651, 9550635, 8277217, 6534645, 5398185, 4005105, 3183545, 2641665, 2178215, 1910127, 1799395, 1335035, 1306929, 1079637, 880555, 801021, 636709, 528333, 502665, 435643, 415245, 359879, 308085, 284115, 267007, 210795, 203205, 176111, 174135, 167555, 139035, 138415, 114855, 102695, 100533, 94705, 85215, 83049, 70265, 67735, 61617, 58045, 56823, 46345, 42159, 40641, 38285, 34827, 33511, 28405, 27807, 27683, 22971, 21855, 20539, 18941, 17043, 16215, 14053, 13547, 13395, 11609, 10695, 9269, 9165, 8835, 7657, 7285, 6555, 6045, 5681, 5405, 4485, 4465, 4371, 3705, 3565, 3243, 3055, 2945, 2679, 2185, 2139, 2015, 1833, 1767, 1495, 1457, 1311, 1235, 1209, 1081, 897, 893, 741, 713, 705, 611, 589, 465, 437, 403, 345, 299, 285, 247, 235, 195, 155, 141, 115, 95, 93, 69, 65, 57]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma initial : Covers 124158255 123567794 := by
  intro e h k
  obtain ⟨t,s,r⟩ := grow_ok big 123567794 (by decide +kernel) (by decide +kernel) e h k
  have check : ∀ x ∈ big ++ small, x ∣ 124158255 ∧ x < 124158255 := by decide +kernel
  exact ⟨t, fun x hx => mem_properDivisors.mpr (check x (List.mem_toFinset.mp (s hx))), r⟩

lemma grow_low (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (d : ℕ) (hd : 47 < d) (ed : e ≤ d+30) (lo : 31 ≤ e) (hi : e ≤ H) : Rep ((l ++ small).toFinset.filter (· < d)) e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 166, 31 ≤ i.val → can small i.val = true := by decide +kernel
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
lemma initial_low {e d : ℕ} (hd : 47 < d) (he : e ≤ d+30)
    (lo : 31 ≤ e) (hi : e ≤ 123567794) :
    Rep ((124158255 : ℕ).properDivisors.filter (· < d)) e := by
  obtain ⟨t,s,r⟩ := grow_low big 123567794 (by decide +kernel) (by decide +kernel) e d hd he lo hi
  have check : ∀ x ∈ big ++ small, x ∣ 124158255 ∧ x < 124158255 := by decide +kernel
  refine ⟨t,?_,r⟩
  intro x hx
  obtain ⟨u,v⟩ := Finset.mem_filter.mp (s hx)
  exact Finset.mem_filter.mpr ⟨mem_properDivisors.mpr (check x (List.mem_toFinset.mp u)),v⟩

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

lemma combine {n p e f : ℕ} (hp : p.Prime) (co : n.Coprime p)
    (he : Rep n.properDivisors e) (hf : Rep n.properDivisors f) :
    Rep (n*p).properDivisors (e+p*f) := by
  obtain ⟨s,hs,rfl⟩ := he
  obtain ⟨t,ht,rfl⟩ := hf
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · intro x hx
    apply mem_properDivisors.mpr
    rcases mem_union.mp hx with h|h
    · obtain ⟨d,l⟩ := mem_properDivisors.mp (hs h)
      exact ⟨dvd_mul_of_dvd_left d p, l.trans_le (Nat.le_mul_of_pos_right n hp.pos)⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨d,l⟩ := mem_properDivisors.mp (ht hy)
      rw [Nat.mul_comm n]
      exact ⟨Nat.mul_dvd_mul_left p d, Nat.mul_lt_mul_of_pos_left l hp.pos⟩
  · have dis : Disjoint s (t.image (p * ·)) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (hp.coprime_iff_not_dvd.mp co.symm)
        (dvd_trans (dvd_mul_right p y) (mem_properDivisors.mp (hs hx)).1)
    rw [sum_union dis,sum_image,Finset.mul_sum]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h

lemma lift_cover {n H p : ℕ} (hp : p.Prime) (co : n.Coprime p)
    (bound : 31*p+31 ≤ H) (h : Covers n H) : Covers (n*p) (H*p) := by
  intro e he hE
  by_cases k : e ≤ H
  · simpa using combine hp co (h e he k)
      (show Rep n.properDivisors 0 from ⟨∅, empty_subset _, by simp⟩)
  let f := (e-31)/p
  let r := 31 + (e-31)%p
  have rem := Nat.mod_lt (e-31) hp.pos
  have eq : e = r+p*f := by
    unfold r f
    have := Nat.mod_add_div (e-31) p
    omega
  have fl : 31 ≤ f := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have fu : f ≤ H := Nat.div_le_of_le_mul (by rw [Nat.mul_comm];omega)
  rw [eq]
  exact combine hp co (h r (by unfold r;omega) (by unfold r;omega)) (h f fl fu)

def total (n : ℕ) := ∑ x ∈ n.divisors, x

lemma more {n p : ℕ} (hp : p.Prime) (co : n.Coprime p) :
    total (n*p) = total n * (p+1) := by
  unfold total
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime co, sigma_one_apply,
    sigma_one_apply, hp.divisors,sum_insert (by simp [Ne.symm hp.ne_one]),sum_singleton,Nat.add_comm 1]

lemma finish {n H : ℕ} (hn : 0 < n) (h : Covers n H)
    (low : 2*n+31 ≤ total n) (up : total n ≤ 2*n+H) : ¬n.Weird := by
  intro w
  obtain ⟨t,s,k⟩ := h (total n - 2*n) (by omega) (by omega)
  refine w.2 ⟨hn,n.properDivisors \ t,sdiff_subset,?_⟩
  have q := sum_sdiff (f := fun i => i) s
  unfold total at *
  rw [sum_divisors_eq_sum_properDivisors_add_self] at low up k
  omega

lemma expand {b c d : ℕ} (hd : 420 ≤ d) (du : d ≤ 50000000)
    (hb : 420 ≤ b) (hc : 420 ≤ c)
    (cover : Covers (124158255*b*c) (123567794*b*c)) :
    Covers (124158255*b*c*d) (123567794*b*c*d) := by
  let n := 124158255*b*c
  let H := 123567794*b*c
  intro e lo hi
  have pd : 0 < d := by omega
  by_cases k : e ≤ H
  · obtain ⟨t,u,v⟩ := cover e lo k
    refine ⟨t,?_,v⟩
    intro x hx
    obtain ⟨l,r⟩ := mem_properDivisors.mp (u hx)
    exact mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left l _,r.trans_le (Nat.le_mul_of_pos_right _ pd)⟩
  let f := (e-31)/d
  let r := 31+(e-31)%d
  have rem := Nat.mod_lt (e-31) pd
  have eq : e = r+d*f := by
    unfold r f
    have := Nat.mod_add_div (e-31) d
    omega
  have hh : 123567794*420*420 ≤ H := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hc
  have fl : 31 ≤ f := (Nat.le_div_iff_mul_le pd).mpr (by omega)
  have fu : f ≤ H := Nat.div_le_of_le_mul (by rw [Nat.mul_comm];exact (Nat.sub_le e 31).trans hi)
  obtain ⟨s,hs,es⟩ := initial_low (by omega : 47 < d) (by unfold r;omega : r ≤ d+30)
    (by unfold r;omega) (by unfold r;omega)
  obtain ⟨t,ht,et⟩ := cover f fl fu
  have sub : s ⊆ (n*d).properDivisors := by
    intro x hx
    obtain ⟨l,u⟩ := mem_properDivisors.mp (mem_filter.mp (hs hx)).1
    have g : 124158255 ∣ n*d :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    exact mem_properDivisors.mpr ⟨dvd_trans l g,u.trans_le (Nat.le_of_dvd
      (by unfold n;positivity) g)⟩
  have dis : Disjoint s (t.image (d * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy0
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy0
    have yp := Nat.pos_of_dvd_of_pos (mem_properDivisors.mp (ht hy)).1 (by positivity)
    exact (not_lt.mpr (Nat.le_mul_of_pos_right d yp)) (mem_filter.mp (hs hx)).2
  refine ⟨s ∪ t.image (d * ·),union_subset sub ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨l,u⟩ := mem_properDivisors.mp (ht hy)
    rw [Nat.mul_comm _ d]
    exact mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left d l, Nat.mul_lt_mul_of_pos_left u pd⟩
  · rw [sum_union dis,sum_image,es,←Finset.mul_sum,et,←eq]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pd h

lemma cop {p : ℕ} (h : p.Prime) (l : 49 ≤ p) : Coprime 124158255 p := by
  apply Coprime.symm
  rw [h.coprime_iff_not_dvd, show 124158255 = 3*5*13*19*23*31*47 by decide]
  simp only [h.dvd_mul, not_or]
  repeat' constructor
  all_goals exact fun k => by have := Nat.le_of_dvd (by decide) k;omega

lemma global_cover {b c d : ℕ} (hb : 420 ≤ b) (bc : b < c) (hd : 420 ≤ d)
    (pb : b.Prime) (pc : c.Prime) (lim : 124158255*b*c*d < 10^21) :
    Covers (124158255*b*c*d) (123567794*b*c*d) := by
  have hc := hb.trans bc.le
  have du : d ≤ 50000000 := by
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left 124158255 hb) hc)
    omega
  have cu : c ≤ 50000000 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 124158255 hb)) hd
    omega
  have bu : b ≤ 200000 := by
    by_contra! k
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 124158255 k.le) (k.le.trans bc.le)) hd
    omega
  have u := lift_cover pb (cop pb (by omega)) (by omega) initial
  exact expand hd du hb hc (lift_cover pc
    ((cop pc (by omega)).mul_left ((coprime_primes pb pc).mpr bc.ne)) (by omega) u)

end OddCover

namespace OddCover
open Nat

def band (i : ℕ) := (List.range' (420 + 256*i) 256).filter fun p => Nat.gcd p (400!) == 1

def lastOK (n s b : ℕ) :=
  let A := 2*n-s
  let c := s/A+1
  decide (10^21 ≤ n*b ∨ 2*n ≤ s) ||
    (decide ((s-30)%A ≠ 0) && (decide (10^21 ≤ n*b*b) || decide (A*c^2+30 ≠ s*(c+1))))

def nextOK (n s a b : ℕ) :=
  decide (b ≤ a) || (lastOK (n*b) (s*(b+1)) b &&
    (decide (10^21 ≤ n*b*b*b) || lastOK (n*b^2) (s*(b^2+b+1)) b))

def top (n s : ℕ) := min (Nat.sqrt (10^21/n)) (3*s/(2*n-s))

def afterA (n s a : ℕ) :=
  let i := (a-420)/256
  decide (10^21 ≤ n*a*a ∨ 2*n ≤ s ∨ 3*s ≤ (2*n-s)*a) ||
    (List.range' i (((top n s - 420)/256+1)-i)).all
      (fun j => (band j).all (nextOK n s a))

def firstOK (n s a : ℕ) :=
  afterA (n*a) (s*(a+1)) a && (decide (10^21 ≤ n*a*a*a*a) ||
    afterA (n*a^2) (s*(a^2+a+1)) a)


end OddCover

namespace OddCover
open Nat Finset

def geom (p k : ℕ) := ∑ i ∈ range (k+1), p^i

lemma g1 (p) : geom p 1 = p+1 := by simp [geom,sum_range_succ,add_comm]
lemma g2 (p) : geom p 2 = p^2+p+1 := by simp [geom,sum_range_succ];ring

lemma final_step {n s b c k : ℕ} (lo : 420 ≤ b) (bc : b < c) (hs : 30 < s)
    (h : s < 2*n) (hk : k=1 ∨ k=2) (lim : n*c^k < 10^21)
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
  rcases hk with rfl|rfl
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

end OddCover

namespace OddCover
open Nat

lemma band_mem {p : ℕ} (hp : p.Prime) (hl : 420 ≤ p) : p ∈ band ((p-420)/256) := by
  rw [band,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-420)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

lemma row_step {n s a b y : ℕ} (ha : 420 ≤ a) (hab : a < b) (pb : b.Prime)
    (hy : y=1 ∨ y=2) (hs : s < 2*n) (hs' : s*geom b y < 2*(n*b^y))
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
      rcases hy with rfl|rfl
      · rw [g1,pow_one];nlinarith
      · rw [g2];nlinarith [Nat.mul_le_mul_right b (show 3 ≤ b by omega)]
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
    rcases hy with rfl|rfl
    · rw [g1,pow_one] at bad
      simp [nextOK,hab,bad]
    · rw [sq,←Nat.mul_assoc] at hl
      rw [g2] at bad
      simp [nextOK,hab,bad] <;> omega
  unfold afterA
  have lt : (2*n-s)*a < 3*s :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hab.le) hlim
  rw [Bool.or_eq_false_iff]
  refine ⟨decide_eq_false (by omega),?_⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  have row := List.all_eq_true.mp ok ((b-420)/256)
    (List.mem_range'.mpr ⟨(b-420)/256-(a-420)/256,by omega,by omega⟩)
  exact Bool.false_ne_true (f.symm.trans (List.all_eq_true.mp row b (band_mem pb (by omega))))

end OddCover

namespace OddCover
open Nat

lemma pow_min {x p : ℕ} (l : x=1 ∨ x=2) (h : 0 < p) : p ≤ p^x := by
  simpa using Nat.pow_le_pow_right h (show 1 ≤ x by omega)

lemma geom_min {x p : ℕ} (l : x=1 ∨ x=2) : 1 ≤ geom p x := by
  rcases l with rfl|rfl
  · rw [g1];omega
  · rw [g2];omega

lemma candidate {n s a b c x y z : ℕ}
    (ha : 420 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime)
    (hx : x=1 ∨ x=2) (hy : y=1 ∨ y=2) (hz : z=1 ∨ z=2)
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
  obtain ⟨l,t⟩ := final_step (by omega : 420 ≤ b) bc lb sb hz lim eqn
  have bad := row_step ha ab pb hy sa sb small l t
  rcases hx with rfl|rfl
  · rw [g1,pow_one] at bad
    simp [firstOK,bad]
  · have low : n*a^2*a*a < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ly) ab.le) small
    rw [sq,←Nat.mul_assoc] at low
    rw [g2] at bad
    simp [firstOK,bad];omega

end OddCover

namespace OddCover
open Nat

def success (n s l h : ℕ) :=
  ∀ a : ℕ, 420 ≤ a → l ≤ a → a < h → a.Prime → firstOK n s a = true

def trial (n s l h : ℕ) :=
  (List.range' l (h-l)).all fun a => !(a.gcd (400!) == 1) || firstOK n s a

lemma certify {n s l h : ℕ} (ht : trial n s l h = true) : success n s l h := by
  intro a ha al au pa
  have qa := List.all_eq_true.mp ht a (List.mem_range'.mpr ⟨a-l,by omega,by omega⟩)
  have g : a.gcd (400!) = 1 := (pa.coprime_iff_not_dvd.mpr (fun k => by have := pa.dvd_factorial.mp k;omega)).gcd_eq_one
  simpa [g] using qa

lemma joinSuccess {n s l h m : ℕ} (low : success n s l m) (high : success n s m h) :
    success n s l h := by
  intro a ha al au pa
  rcases lt_or_ge a m with t|t
  · exact low a ha al t pa
  · exact high a ha t au pa

def prefixes (k l m : ℕ) :=
  (3705*23^k*31^l*47^m,6720*geom 23 k*geom 31 l*geom 47 m)

def admissible (n s : ℕ) := s < 2*n ∧ n * (max 420 (s/(2*n-s)+1))^3 < 10^21

end OddCover

namespace OddCover

def choices : List (ℕ × ℕ) := [(124158255,247726080),
  (5835437985,11648286720),
  (274265585295,547474636800),
  (3848905905,7687249920),
  (180898577535,361460897280),
  (119316083055,238312488960),
  (2855639865,5708021760),
  (65679716895,131294822400)]

lemma include_choice {k l m : ℕ} (hk : k ∈ [1,2,3,4]) (hl : l ∈ [1,2,3,4]) (hm : m ∈ [1,2,3,4])
    (h : admissible (prefixes k l m).1 (prefixes k l m).2) : prefixes k l m ∈ choices := by
  have t : ∀ u ∈ [1,2,3,4], ∀ v ∈ [1,2,3,4], ∀ w ∈ [1,2,3,4],
      let q := prefixes u v w
      (q.2 < 2*q.1 ∧ q.1 * (max 420 (q.2/(2*q.1-q.2)+1))^3 < 10^21) → q ∈ choices := by
    decide +kernel
  exact t k hk l hl m hm h

def Certified := ∀ q ∈ choices, success q.1 q.2 420 21000

end OddCover

namespace OddCover
open Nat ArithmeticFunction
lemma base_total : total 124158255 = 247726080 := by
  rw [show 124158255 = 1*3*5*13*19*23*31*47 by decide]
  rw [more (p:=47) (by decide) (by decide), more (p:=31) (by decide) (by decide),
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

lemma repeated {p t : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 124158255)
    (pl : p ≤ 19) : 2*(124158255*p) ≤ total (124158255*p) := by
  have val := base_total
  rw [← e, more hp co] at val
  have key : total (124158255*p) = total t * (1+p+p^2) := by
    rw [← e,Nat.mul_assoc,←sq]
    unfold total
    rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),
      sigma_one_apply, sigma_one_apply_prime_pow hp]
    norm_num [Finset.sum_range_succ]
  rw [key]
  have pt : p * (p+1) ≤ 19*20 := Nat.mul_le_mul pl (by omega)
  have h : 590430 * p * (p+1) ≤ total t * (p+1) := by rw [val];linarith
  apply le_of_mul_le_mul_right _ (by omega : 0 < p+1)
  nlinarith only [h,congrArg (fun x : ℕ => x*p*(p+1)) val]

lemma single {i p t s n : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 124158255)
    (pl : p ≤ 19) (hi : 1 ≤ i) (div : 2 ≤ i → 124158255*p ∣ s)
    (hs : s ∣ n) (sl : s < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : i = 1 := by
  by_contra! h
  have d := div (by omega)
  exact (not_lt.mpr (repeated hp co e pl)) (below hd (dvd_trans d hs)
    ((Nat.le_of_dvd (by have := Nat.pos_of_ne_zero (show s ≠ 0 from by
      intro eq;rw [eq,zero_dvd_iff] at hs;omega);omega) d).trans_lt sl))


lemma begin_case {i j k l m a w n : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (pa : a.Prime) (ha : 49 ≤ a)
    (hs : 3*5*13^i*19^j*23^k*31^l*47^m*w ∣ n)
    (sl : 3*5*13^i*19^j*23^k*31^l*47^m*w < n)
    (hw : a ∣ w) (wp : 0 < w)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    i=1 ∧ j=1 ∧ 420 ≤ a := by
  have dp : 124158255 ∣ 3*5*13^i*19^j*23^k*31^l*47^m := by
    rw [show 124158255 = 3*5*13^1*19^1*23^1*31^1*47^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  have sp := dvd_mul_of_dvd_left (dvd_refl (3*5*13^i*19^j*23^k*31^l*47^m)) w
  have cu := below hd (dvd_trans (Nat.mul_dvd_mul dp hw) hs)
    ((Nat.le_of_dvd (by positivity) (Nat.mul_dvd_mul dp hw)).trans_lt sl)
  rw [more pa (cop pa ha),base_total] at cu
  have hq := (Nat.le_mul_of_pos_right _ wp).trans_lt sl
  refine ⟨single (p:=13) (t:=9550635) (by decide) (by decide) (by decide)
      (by decide) hi ?_ (dvd_trans sp hs) hq hd,
    single (p:=19) (t:=6534645) (by decide) (by decide) (by decide)
      (by decide) hj ?_ (dvd_trans sp hs) hq hd,by omega⟩
  · intro he
    rw [show 124158255*13 = 3*5*13^2*19^1*23^1*31^1*47^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  · intro he
    rw [show 124158255*19 = 3*5*13^1*19^2*23^1*31^1*47^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)

lemma addpp {p n : ℕ} (i : ℕ) (hp : p.Prime) (h : Coprime n p) :
    total (n*p^i) = total n * geom p i := by
  unfold total geom
  rw [←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (h.pow_right i),
    sigma_one_apply, sigma_one_apply_prime_pow hp]

lemma sig0 (k l m : ℕ) :
    total (3705*23^k*31^l*47^m) = 6720*geom 23 k*geom 31 l*geom 47 m := by
  have h1 : Coprime (3705*23^k) 31 :=
    (show Coprime 3705 31 by decide).mul_left ((show Coprime 23 31 by decide).pow_left k)
  have h2 : Coprime (3705*23^k*31^l) 47 :=
    ((show Coprime 3705 47 by decide).mul_left ((show Coprime 23 47 by decide).pow_left k)).mul_left
      ((show Coprime 31 47 by decide).pow_left l)
  rw [addpp _ (by decide) h2,addpp _ (by decide) h1,addpp _ (by decide) (by decide)]
  rw [show 3705 = 1*3*5*13*19 by decide]
  rw [more (p:=19) (by decide) (by decide),more (p:=13) (by decide) (by decide),
    more (p:=5) (by decide) (by decide),more (p:=3) (by decide) (by decide)]
  simp [total]

lemma sigcop {p : ℕ} (h : p.Prime) (l : 49 ≤ p) (k i j : ℕ) :
    Coprime (3705*23^k*31^i*47^j) p := by
  have c := cop h l
  rw [show 124158255 = 3705*23*31*47 by decide] at c
  simp only [coprime_mul_iff_left] at c
  exact ((c.1.1.1.mul_left (c.1.1.2.pow_left k)).mul_left (c.1.2.pow_left i)).mul_left
    (c.2.pow_left j)

end OddCover

namespace OddCover
open Nat

lemma exp_bounds {k l m a b c x y z : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 420 ≤ a) (hab : a < b) (hbc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hn : 3705*23^k*31^l*47^m*a^x*b^y*c^z < 10^21) :
    k ∈ [1,2,3,4] ∧ l ∈ [1,2,3,4] ∧ m ∈ [1,2,3,4] ∧
    a < 21000 ∧ (x=1 ∨ x=2) ∧ (y=1 ∨ y=2) ∧ (z=1 ∨ z=2) := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have bd {u v w p q r : ℕ} (hu : u ≤ 23^k) (hv : v ≤ 31^l) (hw : w ≤ 47^m)
      (hp : p ≤ a^x) (hq : q ≤ b^y) (hr : r ≤ c^z) :
      3705*u*v*w*p*q*r < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3705 hu) hv) hw) hp) hq) hr) hn
  have lower {p j : ℕ} (h : 0 < p) (hj : 1 ≤ j) : p ≤ p^j :=
    by simpa using Nat.pow_le_pow_right h hj
  have u := lower (by decide : 0 < 23) hk
  have v := lower (by decide : 0 < 31) hl
  have w := lower (by decide : 0 < 47) hm
  have p := ha.trans (lower (by omega) hx)
  have q := hb.trans (lower (by omega) hy)
  have r := hc.trans (lower (by omega) hz)
  have p3 {t i : ℕ} (h : 420 ≤ t) (he : 3 ≤ i) : 420^3 ≤ t^i :=
    (Nat.pow_le_pow_left h 3).trans (Nat.pow_le_pow_right (by omega) he)
  have upk : k < 5 := by
    by_contra! he
    have t := bd (Nat.pow_le_pow_right (by decide : 0 < 23) he) v w p q r
    norm_num at t
  have upl : l < 5 := by
    by_contra! he
    have t := bd u (Nat.pow_le_pow_right (by decide : 0 < 31) he) w p q r
    norm_num at t
  have upm : m < 5 := by
    by_contra! he
    have t := bd u v (Nat.pow_le_pow_right (by decide : 0 < 47) he) p q r
    norm_num at t
  have upx : x < 3 := by
    by_contra! he
    have t := bd u v w (p3 ha he) q r
    norm_num at t
  have upy : y < 3 := by
    by_contra! he
    have t := bd u v w p (p3 hb he) r
    norm_num at t
  have upz : z < 3 := by
    by_contra! he
    have t := bd u v w p q (p3 hc he)
    norm_num at t
  have ua : a < 21000 := by
    by_contra! he
    have t := bd u v w (he.trans (lower (by omega) hx)) ((he.trans hab.le).trans (lower (by omega) hy)) ((he.trans (hab.trans hbc).le).trans (lower (by omega) hz))
    norm_num at t
  simp only [List.mem_cons,List.not_mem_nil]
  omega

lemma feasible {n s a : ℕ} (ha : 420 ≤ a) (h : s < 2*n)
    (d : s*(a+1) < 2*(n*a)) (l : n*a^3 < 10^21) : admissible n s := by
  have t : s < (2*n-s)*a := by
    have q := congrArg (fun x => x*a) (Nat.sub_add_cancel h.le)
    linarith
  have u : s / (2*n-s) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm])
  exact ⟨h,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le ha u) _)) l⟩

end OddCover

namespace OddCover
open Nat

lemma covered {k l m a b c x y z : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 420 ≤ a) (ab : a < b) (bc : b < c) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 3705*23^k*31^l*47^m*a^x*b^y*c^z < 10^21) :
    let n := 3705*23^k*31^l*47^m*a^x*b^y*c^z
    ∃ H, Covers n H ∧ n ≤ 2*H := by
  dsimp only
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  let d := a^x*23^(k-1)*31^(l-1)*47^(m-1)*b^(y-1)*c^(z-1)
  have dp : 420 ≤ d := by
    have h := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hx : a ≤ a^x)
    unfold d
    exact h.trans (by repeat' first | exact le_rfl | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have f : 3705*23^k*31^l*47^m*a^x*b^y*c^z = 124158255*b*c*d := by
    unfold d
    conv_lhs =>
      rw [←Nat.sub_add_cancel hk,←Nat.sub_add_cancel hl,←Nat.sub_add_cancel hm,
        ←Nat.sub_add_cancel hy,←Nat.sub_add_cancel hz]
      simp only [pow_succ]
    ring
  rw [f] at lim ⊢
  exact ⟨_,global_cover (ha.trans ab.le) bc dp pb pc lim,
    by linarith only [Nat.zero_le (b*c*d)]⟩

lemma small_upper {r s c z : ℕ} (hs : s < 2*r) (hc : 420 ≤ c) (hz : z=1 ∨ z=2) :
    2*(s*geom c z) ≤ 5*(r*c^z) := by
  have aux : 4*geom c z ≤ 5*c^z := by
    rcases hz with rfl|rfl
    · rw [g1,pow_one];omega
    · rw [g2];nlinarith
  linarith only [Nat.mul_le_mul_right (geom c z) hs.le,Nat.mul_le_mul_left r aux]

lemma small_gap {n s : ℕ} (h : 2*n < s) (hn : 30 ∣ 2*n) (hs : 30 ∣ s)
    (hne : s ≠ 2*n+30) : 2*n+31 ≤ s := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hs
  omega

lemma resolved (cert : Certified) {k l m a b c x y z : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (ha : 420 ≤ a) (ab : a < b) (bc : b < c) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (lim : 3705*23^k*31^l*47^m*a^x*b^y*c^z < 10^21) :
    let n := 3705*23^k*31^l*47^m*a^x*b^y*c^z
    n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro w hd
  obtain ⟨ek,el,em,au,ex,ey,ez⟩ := exp_bounds hk hl hm ha ab bc hx hy hz lim
  let P := 3705*23^k*31^l*47^m
  let S := 6720*geom 23 k*geom 31 l*geom 47 m
  have hp : 0 < P := by unfold P;positivity
  have al := pow_min (p:=a) ex (by omega)
  have bl := pow_min (p:=b) ey (by omega)
  have cl := pow_min (p:=c) ez (by omega)
  have ca := sigcop pa (by omega) k l m
  have cb := (sigcop pb (by omega) k l m).mul_left (((coprime_primes pa pb).mpr ab.ne).pow_left x)
  have cc := ((sigcop pc (by omega) k l m).mul_left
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
  have st : total P = S := sig0 _ _ _
  rw [st] at dp
  rw [more pa ca,st] at ua
  rw [addpp _ pa ca,st] at da
  rw [addpp _ pb cb,addpp _ pa ca,st] at db
  have pl : P*a^3 < 10^21 := by
    rw [pow_succ,sq,←Nat.mul_assoc,←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ al)
      (ab.le.trans bl)) ((ab.trans bc).le.trans cl)) lim
  have hq := include_choice ek el em (feasible ha dp ua pl)
  have ck : firstOK P S a = true := cert _ hq a ha ha au pa
  have sp : 30 < S := by
    change (30 : ℕ) < (prefixes k l m).2
    exact (show ∀ q ∈ choices, 30 < q.2 by decide) _ hq
  have sig : total (P*a^x*b^y*c^z) = S * geom a x * geom b y * geom c z := by
    rw [addpp _ pc cc,addpp _ pb cb,addpp _ pa ca,st]
  have neq : total (P*a^x*b^y*c^z) ≠ 2*(P*a^x*b^y*c^z)+30 := by
    rw [sig]
    intro eq
    have bad := candidate ha ab bc pb ex ey ez sp da db lim eq
    exact Bool.false_ne_true (bad.symm.trans ck)
  have ns : 30 ∣ 2*(P*a^x*b^y*c^z) := by
    unfold P
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,
      ← Nat.mul_assoc,← Nat.mul_assoc]
    iterate 6 apply dvd_mul_of_dvd_left
    decide
  have ds : 30 ∣ total (P*a^x*b^y*c^z) := by
    rw [sig]
    unfold S
    repeat' apply dvd_mul_of_dvd_left
    decide
  obtain ⟨H,hcov,hH⟩ := covered hk hl hm ha ab bc pb pc hx hy hz lim
  apply finish (by positivity) hcov (small_gap (abundant_iff_sum_divisors.mp w.1) ns ds neq) _ w
  rw [sig]
  have up := small_upper db (ha.trans (ab.trans bc).le) ez
  unfold P at *
  omega

end OddCover

namespace OddCover

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_420 : trial 124158255 247726080 420 461 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_461 : trial 124158255 247726080 461 691 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_691 : trial 124158255 247726080 691 4493 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_4493 : trial 124158255 247726080 4493 8297 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_8297 : trial 124158255 247726080 8297 12101 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_12101 : trial 124158255 247726080 12101 15907 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_15907 : trial 124158255 247726080 15907 19709 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part0_19709 : trial 124158255 247726080 19709 21000 = true := by decide +kernel

lemma row0 : success 124158255 247726080 420 21000 :=
  joinSuccess (certify part0_420) (joinSuccess (certify part0_461) (joinSuccess (certify part0_691) (joinSuccess (certify part0_4493) (joinSuccess (certify part0_8297) (joinSuccess (certify part0_12101) (joinSuccess (certify part0_15907) (certify part0_19709)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_420 : trial 5835437985 11648286720 420 757 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_757 : trial 5835437985 11648286720 757 4561 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_4561 : trial 5835437985 11648286720 4561 8363 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_8363 : trial 5835437985 11648286720 8363 12197 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_12197 : trial 5835437985 11648286720 12197 16001 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_16001 : trial 5835437985 11648286720 16001 19813 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part1_19813 : trial 5835437985 11648286720 19813 21000 = true := by decide +kernel

lemma row1 : success 5835437985 11648286720 420 21000 :=
  joinSuccess (certify part1_420) (joinSuccess (certify part1_757) (joinSuccess (certify part1_4561) (joinSuccess (certify part1_8363) (joinSuccess (certify part1_12197) (joinSuccess (certify part1_16001) (certify part1_19813))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_420 : trial 274265585295 547474636800 420 4229 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_4229 : trial 274265585295 547474636800 4229 8039 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_8039 : trial 274265585295 547474636800 8039 11863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_11863 : trial 274265585295 547474636800 11863 15667 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_15667 : trial 274265585295 547474636800 15667 19469 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part2_19469 : trial 274265585295 547474636800 19469 21000 = true := by decide +kernel

lemma row2 : success 274265585295 547474636800 420 21000 :=
  joinSuccess (certify part2_420) (joinSuccess (certify part2_4229) (joinSuccess (certify part2_8039) (joinSuccess (certify part2_11863) (joinSuccess (certify part2_15667) (certify part2_19469)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_420 : trial 3848905905 7687249920 420 877 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_877 : trial 3848905905 7687249920 877 1231 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_1231 : trial 3848905905 7687249920 1231 2399 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_2399 : trial 3848905905 7687249920 2399 6203 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_6203 : trial 3848905905 7687249920 6203 10007 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_10007 : trial 3848905905 7687249920 10007 13829 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_13829 : trial 3848905905 7687249920 13829 17657 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part3_17657 : trial 3848905905 7687249920 17657 21000 = true := by decide +kernel

lemma row3 : success 3848905905 7687249920 420 21000 :=
  joinSuccess (certify part3_420) (joinSuccess (certify part3_877) (joinSuccess (certify part3_1231) (joinSuccess (certify part3_2399) (joinSuccess (certify part3_6203) (joinSuccess (certify part3_10007) (joinSuccess (certify part3_13829) (certify part3_17657)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_420 : trial 180898577535 361460897280 420 4229 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_4229 : trial 180898577535 361460897280 4229 8039 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_8039 : trial 180898577535 361460897280 8039 11863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_11863 : trial 180898577535 361460897280 11863 15667 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_15667 : trial 180898577535 361460897280 15667 19469 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part4_19469 : trial 180898577535 361460897280 19469 21000 = true := by decide +kernel

lemma row4 : success 180898577535 361460897280 420 21000 :=
  joinSuccess (certify part4_420) (joinSuccess (certify part4_4229) (joinSuccess (certify part4_8039) (joinSuccess (certify part4_11863) (joinSuccess (certify part4_15667) (certify part4_19469)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_420 : trial 119316083055 238312488960 420 4229 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_4229 : trial 119316083055 238312488960 4229 8039 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_8039 : trial 119316083055 238312488960 8039 11863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_11863 : trial 119316083055 238312488960 11863 15667 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_15667 : trial 119316083055 238312488960 15667 19469 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part5_19469 : trial 119316083055 238312488960 19469 21000 = true := by decide +kernel

lemma row5 : success 119316083055 238312488960 420 21000 :=
  joinSuccess (certify part5_420) (joinSuccess (certify part5_4229) (joinSuccess (certify part5_8039) (joinSuccess (certify part5_11863) (joinSuccess (certify part5_15667) (certify part5_19469)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_420 : trial 2855639865 5708021760 420 1997 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_1997 : trial 2855639865 5708021760 1997 2243 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_2243 : trial 2855639865 5708021760 2243 2521 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_2521 : trial 2855639865 5708021760 2521 2801 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_2801 : trial 2855639865 5708021760 2801 3187 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_3187 : trial 2855639865 5708021760 3187 3581 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_3581 : trial 2855639865 5708021760 3581 4051 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_4051 : trial 2855639865 5708021760 4051 4691 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_4691 : trial 2855639865 5708021760 4691 5701 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_5701 : trial 2855639865 5708021760 5701 9511 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_9511 : trial 2855639865 5708021760 9511 13313 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_13313 : trial 2855639865 5708021760 13313 17117 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_17117 : trial 2855639865 5708021760 17117 20921 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part6_20921 : trial 2855639865 5708021760 20921 21000 = true := by decide +kernel

lemma row6 : success 2855639865 5708021760 420 21000 :=
  joinSuccess (certify part6_420) (joinSuccess (certify part6_1997) (joinSuccess (certify part6_2243) (joinSuccess (certify part6_2521) (joinSuccess (certify part6_2801) (joinSuccess (certify part6_3187) (joinSuccess (certify part6_3581) (joinSuccess (certify part6_4051) (joinSuccess (certify part6_4691) (joinSuccess (certify part6_5701) (joinSuccess (certify part6_9511) (joinSuccess (certify part6_13313) (joinSuccess (certify part6_17117) (certify part6_20921)))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_420 : trial 65679716895 131294822400 420 4229 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_4229 : trial 65679716895 131294822400 4229 8039 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_8039 : trial 65679716895 131294822400 8039 11863 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_11863 : trial 65679716895 131294822400 11863 15667 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_15667 : trial 65679716895 131294822400 15667 19469 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma part7_19469 : trial 65679716895 131294822400 19469 21000 = true := by decide +kernel

lemma row7 : success 65679716895 131294822400 420 21000 :=
  joinSuccess (certify part7_420) (joinSuccess (certify part7_4229) (joinSuccess (certify part7_8039) (joinSuccess (certify part7_11863) (joinSuccess (certify part7_15667) (certify part7_19469)))))

lemma certified : Certified := by
  intro q h
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  change 47 = p6 at ep6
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
  change 49 ≤ a at ha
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
  obtain ⟨rfl,rfl,la⟩ := begin_case le2 le3 le4 le5 le6 pa ha
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (below' _ (by positivity))
    (dvd_pow_self a (by omega : i ≠ 0)) (by positivity) hd
  exact resolved certified le4 le5 le6 la (by omega : a < b) (by omega : b < c)
    pa pb pc hi hj hk lim w hd
