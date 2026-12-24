import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1
-- Credit: @minimumnz

/-!
# A fixed prefix in the odd weird number search

Following the abundance criterion in Fang (https://arxiv.org/abs/2207.12906),
we represent the excess by a subset of proper divisors and take its complement.
Here an explicit interval for the first seven primes grows through three
further factors. The size bound forces exponent one. The only possible
positive excess below our interval is 30. It would force a divisibility
in a short range for the penultimate prime, checked by binary subdivision.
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
open Nat Finset

def scan (A D : ℕ) : ℕ → ℕ → Bool
  | 0,b => decide ((D*(b+1)-30) % (A*b-D) ≠ 0)
  | k+1,b => scan A D k b && scan A D k (b+2^k)

lemma scan_ok {A D k b} (h : scan A D k b = true)
    (x : ℕ) (l : b ≤ x) (u : x < b+2^k) : ¬ A*x-D ∣ D*(x+1)-30 := by
  induction k generalizing b with
  | zero =>
    have : x=b := by simp at u;omega
    subst x
    simpa [scan,Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [pow_succ] at u
    by_cases s : x < b+2^k
    · exact ih h.1 l s
    · exact ih h.2 (by omega) (by omega)

def Check (a : ℕ) :=
  let D := 227082240 * (a+1)
  scan (227183190*a-D) D 16 2500 = true

lemma gap {a b c : ℕ} (test : Check a) (ha : 2500 ≤ a) (hb : 2500 ≤ b)
    (bc : b ≤ c) (bound : 113591595*a*b*c < 10^21)
    (ab : 2*(113591595*a*b*c) < 227082240*(a+1)*(b+1)*(c+1)) :
    2*(113591595*a*b*c)+31 ≤ 227082240*(a+1)*(b+1)*(c+1) := by
  have bu : b < 60000 := by
    by_contra! h
    have le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ha) h) (h.trans bc)
    omega
  let D := 227082240 * (a+1)
  let A := 227183190*a-D
  have de : A+D=227183190*a := by unfold A D;omega
  have fail : ¬ A*b-D ∣ D*(b+1)-30 := scan_ok test b hb (by norm_num;omega)
  by_contra! hu
  have eq : 227082240*(a+1)*(b+1)*(c+1) = 2*(113591595*a*b*c)+30 := by
    have w₁ : 227082240*(a+1)*(b+1)*(c+1) = 30*(7569408*(a+1)*(b+1)*(c+1)) := by ring
    have w₂ : 2*(113591595*a*b*c) = 30*(7572773*a*b*c) := by ring
    exact (show ∀ x y u v : ℕ, x = 30*u → y = 30*v → y < x → x < y+31 → x = y+30 by omega) _ _ _ _ w₁ w₂ ab hu
  have eq' : A*b*c + 30 = D*c+D*(b+1) := by
    change D*(b+1)*(c+1) = _ at eq
    linear_combination (norm := ring) b*c*de - eq
  apply fail
  refine ⟨c,?_⟩
  rw [Nat.sub_mul]
  omega

lemma base_total : total 113591595 = 227082240 := by
  rw [show 113591595 = 1*3*5*13*19*23*31*43 by decide]
  rw [more (p:=43) (by decide) (by decide), more (p:=31) (by decide) (by decide),
    more (p:=23) (by decide) (by decide), more (p:=19) (by decide) (by decide),
    more (p:=13) (by decide) (by decide), more (p:=5) (by decide) (by decide),
    more (p:=3) (by decide) (by decide)]
  simp [total]

end OddCover

namespace OddCover
open Nat Finset

lemma cop {p : ℕ} (h : p.Prime) (l : 2500 ≤ p) : Coprime 113591595 p := by
  apply Coprime.symm
  rw [h.coprime_iff_not_dvd, show 113591595 = 3*5*13*19*23*31*43 by decide]
  simp only [h.dvd_mul, not_or]
  repeat' constructor
  all_goals exact fun k => by have := Nat.le_of_dvd (by decide) k;omega

lemma upper {a b c : ℕ} (ha : 2500 ≤ a) (hb : 2500 ≤ b) (hc : 2500 ≤ c) :
    227082240*(a+1)*(b+1)*(c+1) ≤ 2*(113591595*a*b*c)+113490614*a*b*c := by
  have m := Nat.mul_le_mul (Nat.mul_le_mul
    (show 10*(a+1) ≤ 11*a by omega) (show 10*(b+1) ≤ 11*b by omega))
    (show 10*(c+1) ≤ 11*c by omega)
  linarith only [m, Nat.zero_le (a*b*c)]

lemma close_three {a b c : ℕ} (test : Check a) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 2500 ≤ a) (ab : a < b) (bc : b < c) (hn : 113591595*a*b*c < 10^21) :
    ¬ (113591595*a*b*c).Weird := by
  have hb := ha.trans ab.le
  have hc := hb.trans bc.le
  have ca := cop pa ha
  have cb := (cop pb hb).mul_left ((coprime_primes pa pb).mpr ab.ne)
  have cc := ((cop pc hc).mul_left ((coprime_primes pa pc).mpr (ab.trans bc).ne)).mul_left
    ((coprime_primes pb pc).mpr bc.ne)
  have cu : c ≤ 2000000 := by
    have := Nat.mul_le_mul_right c (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ha) hb)
    omega
  have st := lift_cover pa ca (by omega) initial
  have st' := lift_cover pb cb (by omega) st
  have big : 2500*2500 ≤ a*b := Nat.mul_le_mul ha hb
  have last := lift_cover pc cc (by rw [Nat.mul_assoc];omega) st'
  have sig : total (113591595*a*b*c) = 227082240*(a+1)*(b+1)*(c+1) := by
    rw [more pc cc,more pb cb,more pa ca,base_total]
  intro w
  have hh := abundant_iff_sum_divisors.mp w.1
  change _ < total _ at hh
  rw [sig] at hh
  exact finish (by positivity) last (sig.symm ▸ gap test ha hb bc.le hn hh)
    (by rw [sig]; exact upper ha hb hc) w

lemma exp_bound {a b c i j k : ℕ} (ha : 2500 ≤ a) (hb : 2500 ≤ b) (hc : 2500 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 113591595*a^i*b^j*c^k < 10^21) : i=1 ∧ j=1 ∧ k=1 := by
  have first {p t : ℕ} (h : 2500 ≤ p) (l : 1 ≤ t) : 2500 ≤ p^t :=
    h.trans (by simpa using Nat.pow_le_pow_right (show p > 0 by omega) l)
  have second {p t : ℕ} (h : 2500 ≤ p) (l : 2 ≤ t) : 2500^2 ≤ p^t :=
    (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) l)
  have lim (x y z : ℕ) (hx : x ≤ a^i) (hy : y ≤ b^j) (hz : z ≤ c^k) :
      113591595*x*y*z < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy) hz) hn
  have hx := first ha hi
  have hy := first hb hj
  have hz := first hc hk
  by_cases ii : 2 ≤ i
  · exact False.elim ((by decide : ¬ 113591595*2500^2*2500*2500 < 10^21)
      (lim _ _ _ (second ha ii) hy hz))
  by_cases jj : 2 ≤ j
  · exact False.elim ((by decide : ¬ 113591595*2500*2500^2*2500 < 10^21)
      (lim _ _ _ hx (second hb jj) hz))
  by_cases kk : 2 ≤ k
  · exact False.elim ((by decide : ¬ 113591595*2500*2500*2500^2 < 10^21)
      (lim _ _ _ hx hy (second hc kk)))
  omega

end OddCover

namespace OddCover
set_option maxHeartbeats 2000000 in
lemma checked : Check 3011 := by unfold Check; decide +kernel

end OddCover

open OddCover
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  obtain ⟨⟨p2,e2⟩,zs2,⟨_,ep2,_,ee2⟩,h3,rfl⟩ := List.forall₂_cons_left_iff.mp h2
  change 13 = p2 at ep2
  have he2 : 1 = e2 := ee2 rfl
  subst p2 e2
  obtain ⟨⟨p3,e3⟩,zs3,⟨_,ep3,_,ee3⟩,h4,rfl⟩ := List.forall₂_cons_left_iff.mp h3
  change 19 = p3 at ep3
  have he3 : 1 = e3 := ee3 rfl
  subst p3 e3
  obtain ⟨⟨p4,e4⟩,zs4,⟨_,ep4,_,ee4⟩,h5,rfl⟩ := List.forall₂_cons_left_iff.mp h4
  change 23 = p4 at ep4
  have he4 : 1 = e4 := ee4 rfl
  subst p4 e4
  obtain ⟨⟨p5,e5⟩,zs5,⟨_,ep5,_,ee5⟩,h6,rfl⟩ := List.forall₂_cons_left_iff.mp h5
  change 31 = p5 at ep5
  have he5 : 1 = e5 := ee5 rfl
  subst p5 e5
  obtain ⟨⟨p6,e6⟩,zs6,⟨_,ep6,_,ee6⟩,h7,rfl⟩ := List.forall₂_cons_left_iff.mp h6
  change 43 = p6 at ep6
  have he6 : 1 = e6 := ee6 rfl
  subst p6 e6
  obtain ⟨⟨a,i⟩,zs,⟨pa,ea,hi,_⟩,hx,rfl⟩ := List.forall₂_cons_left_iff.mp h7
  change 3011 = a at ea
  subst a
  cases hx
  obtain _|⟨⟨b,j⟩,ys⟩ := ys
  · simp at hl
  obtain _|⟨⟨c,k⟩,ys⟩ := ys
  · simp at hl
  have ey : ys = [] := by simpa using hl
  subst ys
  obtain ⟨hb,_,pb,_,hj,hc,_,pc,_,hk,_⟩ := hy
  change 3013 ≤ b at hb
  change b + 2 ≤ c at hc
  dsimp only
  intro hn hw _
  have form : 3*5*13*19*23*31*43 = 113591595 := by decide
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one,
    ← Nat.mul_assoc,form] at hn hw
  obtain ⟨rfl,rfl,rfl⟩ := exp_bound (by decide : 2500 ≤ 3011) (by omega : 2500 ≤ b) (by omega : 2500 ≤ c) hi hj hk hn
  simp only [pow_one] at hn hw
  exact close_three checked pa pb pc (by decide) (by omega) (by omega) hn hw
