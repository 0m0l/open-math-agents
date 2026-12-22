import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1
-- Credit: @minimumnz

/-!
# All primitive candidates with first seven primes 3, 5, 13, 19, 23, 31, 43

This extends the interval argument of my 3011 case (LTS receipt 90168)
to the full branch with no restriction on the eighth prime except order.
The abundance criterion is as in Fang (https://arxiv.org/abs/2207.12906).

* Write B for the product of the seven primes. Any extra copy of a
  prefix prime would give an abundant proper divisor. Deficiency of B*a
  forces the next prime a to be at least 2250. Size now forces the
  three remaining primes a < b < c to have exponent one.
* Represent the excess over twice the number by a sum of distinct
  proper divisors, then take the complement. For B we can represent
  the whole interval [31,113490614], which grows by lifting three times.
* The only possible smaller positive excess is 30. With D = sigma(B*a)
  and A = 2*B*a-D this would give (A*b-D)*c = D*(b+1)-30. Thus A*b < 3*D.
  This bounds a, while size bounds b. Sieve both coordinates by 256!
  and check the necessary divisibility on the surviving pairs.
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

def small : List ℕ := [43,39,31,23,19,15,13,5,3,1]

def grow : List ℕ → ℕ → Bool
  | [],h => decide (h ≤ 161)
  | x::l,h => decide (x ≤ h ∧ x+30 ≤ h-x) && grow l (h-x)

lemma grow_ok (l : List ℕ) (H : ℕ) (hn : (l ++ small).Nodup) (hg : grow l H)
    (e : ℕ) (lo : 31 ≤ e) (hi : e ≤ H) : Rep (l ++ small).toFinset e := by
  induction l generalizing H e with
  | nil =>
    simp [grow] at hg
    have base : ∀ i : Fin 162, 31 ≤ i.val → can small i.val = true := by decide +kernel
    exact can_ok hn e (base ⟨e,by omega⟩ lo)
  | cons x l ih =>
    rw [List.cons_append, List.toFinset_cons]
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    by_cases k : e ≤ H-x
    · exact skip (ih _ hl hg.2 e lo k)
    · exact take_one (ih _ hl hg.2 (e-x) (by omega) (by omega)) (by omega) (fun w => hx (List.mem_toFinset.mp w))

def big : List ℕ := [37863865, 22718319, 8737815, 7572773, 5978505, 4938765, 3664245, 2912605, 2641665, 1992835, 1747563, 1646255, 1221415, 1195701, 987753, 880555, 732849, 582521, 528333, 459885, 398567, 379905, 329251, 281865, 259935, 244283, 203205, 192855, 176111, 159315, 153295, 139035, 126635, 114855, 93955, 91977, 86645, 85215, 75981, 67735, 64285, 56373, 53105, 51987, 46345, 40641, 38571, 38285, 31863, 30659, 28405, 27807, 25327, 22971, 19995, 18791, 17329, 17043, 14835, 13547, 12857, 12255, 10695, 10621, 9269, 8835, 8385, 7657, 6665, 6555, 6045, 5681, 4945, 4485, 4085, 3999, 3705, 3565, 2967, 2945, 2795, 2451, 2185, 2139, 2015, 1767, 1677, 1495, 1333, 1311, 1235, 1209, 989, 897, 817, 741, 713, 645, 589, 559, 465, 437, 403, 345, 299, 285, 247, 215, 195, 155, 129, 115, 95, 93, 69, 65, 57]

def Covers (n H : ℕ) := ∀ e : ℕ, 31 ≤ e → e ≤ H → Rep n.properDivisors e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma initial : Covers 113591595 113490614 := by
  intro e h k
  obtain ⟨t,s,r⟩ := grow_ok big 113490614 (by decide +kernel) (by decide +kernel) e h k
  have check : ∀ x ∈ big ++ small, x ∣ 113591595 ∧ x < 113591595 := by decide +kernel
  exact ⟨t, fun x hx => mem_properDivisors.mpr (check x (List.mem_toFinset.mp (s hx))), r⟩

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

end OddCover

namespace OddCover
open Nat

def bucket (i : ℕ) :=
  (List.range' (2250 + 256*i) 256).filter fun p => Nat.gcd p (256!) == 1

def pair (A D b : ℕ) := decide ((D*(b+1)-30) % (A*b-D) ≠ 0)

def row (a : ℕ) :=
  let D := 227082240*(a+1)
  let A := 227183190*a-D
  (List.range 256).all fun j =>
    decide (3*D ≤ A*(2250+256*j)) || decide (2250+256*(j+1) ≤ a) ||
    (bucket j).all (pair A D)

def chunk (i : ℕ) := (bucket i).all row

end OddCover

namespace OddCover
open Nat

lemma in_bucket {p : ℕ} (hp : p.Prime) (hl : 2250 ≤ p) :
    p ∈ bucket ((p-2250)/256) := by
  rw [bucket,List.mem_filter,List.mem_range',beq_iff_eq]
  refine ⟨⟨(p-2250)%256,by omega,by omega⟩,?_⟩
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one

def CheckAll := ∀ i : ℕ, i < 27 → chunk i = true

lemma sieve_ok (test : CheckAll) {a b c A D : ℕ} (pa : a.Prime) (pb : b.Prime)
    (ha : 2250 ≤ a) (ab : a < b) (bc : b < c) (bu : b < 65000)
    (d : D = 227082240*(a+1)) (da : A+D=227183190*a)
    (eqn : A*b*c + 30 = D*c + D*(b+1)) : False := by
  have bound : A*b < 3*D := by
    by_contra! k
    have x := Nat.mul_le_mul_right c k
    have y := Nat.mul_le_mul_left D (show b+1 ≤ c from bc)
    linarith only [x,y,eqn,Nat.zero_le (D*c)]
  have au : a < 9000 := by
    by_contra! h
    have z' := Nat.mul_le_mul_left A ab.le
    have step : 681400000 ≤ A := by omega
    have step2 := Nat.mul_le_mul_right a step
    nlinarith only [d, bound, z',step2,h]
  have av := List.all_eq_true.mp (test ((a-2250)/256) (by omega)) a (in_bucket pa ha)
  unfold row at av
  have bv := List.all_eq_true.mp av ((b-2250)/256) (List.mem_range.mpr (by omega))
  have aeq : 227183190*a-D=A := by omega
  rw [←d,aeq] at bv
  simp only [Bool.or_eq_true,decide_eq_true_eq] at bv
  rcases bv with (k|k)|k
  · exact (not_le.mpr bound) (k.trans (Nat.mul_le_mul_left _ (by omega)))
  · omega
  have v := List.all_eq_true.mp k b (in_bucket pb (by omega))
  simp only [pair,decide_eq_true_eq] at v
  apply v
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨c,?_⟩
  rw [Nat.sub_mul]
  omega

end OddCover

namespace OddCover
open Nat Finset ArithmeticFunction

lemma gap {a b c : ℕ} (test : CheckAll) (pa : a.Prime) (pb : b.Prime)
    (ha : 2250 ≤ a) (ab1 : a < b) (bc : b < c) (bound : 113591595*a*b*c < 10^21)
    (ab : 2*(113591595*a*b*c) < 227082240*(a+1)*(b+1)*(c+1)) :
    2*(113591595*a*b*c)+31 ≤ 227082240*(a+1)*(b+1)*(c+1) := by
  have bu : b < 65000 := by
    by_contra! h
    have le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ha) h) (h.trans bc.le)
    omega
  let D := 227082240 * (a+1)
  let A := 227183190*a-D
  have de : A+D=227183190*a := by unfold A D;omega
  by_contra! hu
  have eq : 227082240*(a+1)*(b+1)*(c+1) = 2*(113591595*a*b*c)+30 := by
    have w₁ : 227082240*(a+1)*(b+1)*(c+1) = 30*(7569408*(a+1)*(b+1)*(c+1)) := by ring
    have w₂ : 2*(113591595*a*b*c) = 30*(7572773*a*b*c) := by ring
    exact (show ∀ x y u v : ℕ, x = 30*u → y = 30*v → y < x → x < y+31 → x = y+30 by omega) _ _ _ _ w₁ w₂ ab hu
  have eq' : A*b*c + 30 = D*c+D*(b+1) := by
    change D*(b+1)*(c+1) = _ at eq
    linear_combination (norm := ring) b*c*de - eq
  exact sieve_ok test pa pb ha ab1 bc bu rfl de eq'

lemma base_total : total 113591595 = 227082240 := by
  rw [show 113591595 = 1*3*5*13*19*23*31*43 by decide]
  rw [more (p:=43) (by decide) (by decide), more (p:=31) (by decide) (by decide),
    more (p:=23) (by decide) (by decide), more (p:=19) (by decide) (by decide),
    more (p:=13) (by decide) (by decide), more (p:=5) (by decide) (by decide),
    more (p:=3) (by decide) (by decide)]
  simp [total]

lemma cop {p : ℕ} (h : p.Prime) (l : 45 ≤ p) : Coprime 113591595 p := by
  apply Coprime.symm
  rw [h.coprime_iff_not_dvd, show 113591595 = 3*5*13*19*23*31*43 by decide]
  simp only [h.dvd_mul, not_or]
  repeat' constructor
  all_goals exact fun k => by have := Nat.le_of_dvd (by decide) k;omega

lemma upper {a b c : ℕ} (ha : 2250 ≤ a) (hb : 2250 ≤ b) (hc : 2250 ≤ c) :
    227082240*(a+1)*(b+1)*(c+1) ≤ 2*(113591595*a*b*c)+113490614*a*b*c := by
  have m := Nat.mul_le_mul (Nat.mul_le_mul
    (show 10*(a+1) ≤ 11*a by omega) (show 10*(b+1) ≤ 11*b by omega))
    (show 10*(c+1) ≤ 11*c by omega)
  linarith only [m, Nat.zero_le (a*b*c)]

lemma close_three {a b c : ℕ} (test : CheckAll) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 2250 ≤ a) (ab : a < b) (bc : b < c) (hn : 113591595*a*b*c < 10^21) :
    ¬ (113591595*a*b*c).Weird := by
  have hb := ha.trans ab.le
  have hc := hb.trans bc.le
  have ca := cop pa (by omega)
  have cb := (cop pb (by omega)).mul_left ((coprime_primes pa pb).mpr ab.ne)
  have cc := ((cop pc (by omega)).mul_left ((coprime_primes pa pc).mpr (ab.trans bc).ne)).mul_left
    ((coprime_primes pb pc).mpr bc.ne)
  have cu : c ≤ 2000000 := by
    have := Nat.mul_le_mul_right c (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ha) hb)
    omega
  have st := lift_cover pa ca (by omega) initial
  have st' := lift_cover pb cb (by omega) st
  have big : 2250*2250 ≤ a*b := Nat.mul_le_mul ha hb
  have last := lift_cover pc cc (by rw [Nat.mul_assoc];omega) st'
  have sig : total (113591595*a*b*c) = 227082240*(a+1)*(b+1)*(c+1) := by
    rw [more pc cc,more pb cb,more pa ca,base_total]
  intro w
  have hh := abundant_iff_sum_divisors.mp w.1
  change _ < total _ at hh
  rw [sig] at hh
  exact finish (by positivity) last (sig.symm ▸ gap test pa pb ha ab bc hn hh)
    (by rw [sig]; exact upper ha hb hc) w

lemma exp_bound {a b c i j k : ℕ} (ha : 2250 ≤ a) (hb : 2250 ≤ b) (hc : 2250 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 113591595*a^i*b^j*c^k < 10^21) : i=1 ∧ j=1 ∧ k=1 := by
  have first {p t : ℕ} (h : 2250 ≤ p) (l : 1 ≤ t) : 2250 ≤ p^t :=
    h.trans (by simpa using Nat.pow_le_pow_right (show p > 0 by omega) l)
  have second {p t : ℕ} (h : 2250 ≤ p) (l : 2 ≤ t) : 2250^2 ≤ p^t :=
    (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) l)
  have lim (x y z : ℕ) (hx : x ≤ a^i) (hy : y ≤ b^j) (hz : z ≤ c^k) :
      113591595*x*y*z < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy) hz) hn
  have hx := first ha hi
  have hy := first hb hj
  have hz := first hc hk
  by_cases ii : 2 ≤ i
  · exact False.elim ((by decide : ¬ 113591595*2250^2*2250*2250 < 10^21)
      (lim _ _ _ (second ha ii) hy hz))
  by_cases jj : 2 ≤ j
  · exact False.elim ((by decide : ¬ 113591595*2250*2250^2*2250 < 10^21)
      (lim _ _ _ hx (second hb jj) hz))
  by_cases kk : 2 ≤ k
  · exact False.elim ((by decide : ¬ 113591595*2250*2250*2250^2 < 10^21)
      (lim _ _ _ hx hy (second hc kk)))
  omega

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

lemma repeated {p t : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 113591595)
    (pl : p ≤ 43) : 2*(113591595*p) ≤ total (113591595*p) := by
  have val := base_total
  rw [← e, more hp co] at val
  have key : total (113591595*p) = total t * (1+p+p^2) := by
    rw [← e,Nat.mul_assoc,←sq]
    unfold total
    rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),
      sigma_one_apply, sigma_one_apply_prime_pow hp]
    norm_num [Finset.sum_range_succ]
  rw [key]
  have pt : p * (p+1) ≤ 43*44 := Nat.mul_le_mul pl (by omega)
  have h : 100950 * p * (p+1) ≤ total t * (p+1) := by rw [val];linarith
  apply le_of_mul_le_mul_right _ (by omega : 0 < p+1)
  nlinarith only [h,congrArg (fun x : ℕ => x*p*(p+1)) val]

lemma single {i p t s n : ℕ} (hp : p.Prime) (co : t.Coprime p) (e : t*p = 113591595)
    (pl : p ≤ 43) (hi : 1 ≤ i) (div : 2 ≤ i → 113591595*p ∣ s)
    (hs : s ∣ n) (sl : s < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : i = 1 := by
  by_contra! h
  have d := div (by omega)
  exact (not_lt.mpr (repeated hp co e pl)) (below hd (dvd_trans d hs)
    ((Nat.le_of_dvd (by have := Nat.pos_of_ne_zero (show s ≠ 0 from by
      intro eq;rw [eq,zero_dvd_iff] at hs;omega);omega) d).trans_lt sl))

lemma prefix_once {i j k l m n : ℕ}
    (hi : 1 ≤ i)
    (hj : 1 ≤ j)
    (hk : 1 ≤ k)
    (hl : 1 ≤ l)
    (hm : 1 ≤ m)
    (hs : 3*5*13^i*19^j*23^k*31^l*43^m ∣ n)
    (sl : 3*5*13^i*19^j*23^k*31^l*43^m < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    i=1 ∧ j=1 ∧ k=1 ∧ l=1 ∧ m=1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine single (t:=8737815) (p:=13) (by decide) (by decide) (by decide)
      (by decide) hi ?_ hs sl hd
    intro he
    rw [show 113591595*13 = 3*5*13^2*19^1*23^1*31^1*43^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  · refine single (t:=5978505) (p:=19) (by decide) (by decide) (by decide)
      (by decide) hj ?_ hs sl hd
    intro he
    rw [show 113591595*19 = 3*5*13^1*19^2*23^1*31^1*43^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  · refine single (t:=4938765) (p:=23) (by decide) (by decide) (by decide)
      (by decide) hk ?_ hs sl hd
    intro he
    rw [show 113591595*23 = 3*5*13^1*19^1*23^2*31^1*43^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  · refine single (t:=3664245) (p:=31) (by decide) (by decide) (by decide)
      (by decide) hl ?_ hs sl hd
    intro he
    rw [show 113591595*31 = 3*5*13^1*19^1*23^1*31^2*43^1 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)
  · refine single (t:=2641665) (p:=43) (by decide) (by decide) (by decide)
      (by decide) hm ?_ hs sl hd
    intro he
    rw [show 113591595*43 = 3*5*13^1*19^1*23^1*31^1*43^2 by decide]
    repeat' first | apply Nat.mul_dvd_mul | exact dvd_refl _ | exact pow_dvd_pow _ (by omega)

lemma whole (cert : CheckAll) {i j k l m a b c x y z : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (la : 45 ≤ a) (ab : a < b) (bc : b < c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    let n := 3*5*13^i*19^j*23^k*31^l*43^m*a^x*b^y*c^z
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  dsimp only
  intro hn w hd
  have ax := Nat.pow_le_pow_right pa.pos hx
  have byy := Nat.pow_le_pow_right pb.pos hy
  have cz := Nat.pow_le_pow_right pc.pos hz
  rw [pow_one] at ax byy cz
  have first (s : ℕ) (hs : 0 < s) : s < s*a^x*b^y*c^z :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right hs (by omega : 1 < a^x))
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < b^y)).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := prefix_once hi hj hk hl hm
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) (first _ (by positivity)) hd
  have form : 3*5*13*19*23*31*43 = 113591595 := by decide
  simp only [pow_one,form] at hn hd w
  have dv : 113591595*a ∣ 113591595*a^x*b^y*c^z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (dvd_pow_self a (by omega))) _) _
  have lt : 113591595*a < 113591595*a^x*b^y*c^z := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ax)
      (lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) (by omega))
        (Nat.le_mul_of_pos_right _ (by omega)))
  have h := below hd dv lt
  rw [more pa (cop pa la), base_total] at h
  have ha : 2250 ≤ a := by omega
  obtain ⟨rfl,rfl,rfl⟩ := exp_bound ha (ha.trans ab.le) (ha.trans (ab.trans bc).le) hx hy hz hn
  simp only [pow_one] at hn w
  exact close_three cert pa pb pc ha ab bc hn w

end OddCover

namespace OddCover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block0 : chunk 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block1 : chunk 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block2 : chunk 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block3 : chunk 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block4 : chunk 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block5 : chunk 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block6 : chunk 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block7 : chunk 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block8 : chunk 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block9 : chunk 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block10 : chunk 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block11 : chunk 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block12 : chunk 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block13 : chunk 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block14 : chunk 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block15 : chunk 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block16 : chunk 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block17 : chunk 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block18 : chunk 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block19 : chunk 19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block20 : chunk 20 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block21 : chunk 21 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block22 : chunk 22 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block23 : chunk 23 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block24 : chunk 24 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block25 : chunk 25 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma block26 : chunk 26 = true := by decide +kernel

lemma checked : CheckAll := by
  intro i hi
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  change 43 = p6 at ep6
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
  change 45 ≤ a at ha
  change a+2 ≤ b at hb
  change b+2 ≤ c at hc
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← Nat.mul_assoc]
  exact whole checked le2 le3 le4 le5 le6 pa pb pc ha
    (by omega : a < b) (by omega : b < c) hi hj hk
