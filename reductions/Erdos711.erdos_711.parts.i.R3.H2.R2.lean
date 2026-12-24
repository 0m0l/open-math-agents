import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib

-- Reduction Erdos711.erdos_711.parts.i.R3.H2.R2 of step Erdos711.erdos_711.parts.i.R3.H2
-- Credit: @vovakirdan

/-!
# A logarithmic saving for all moduli in Erdos 711(i)

Unconditionally, for all sufficiently large n and every starting point
m, a matching exists in the open interval (m,m+L) with

  L^3 * Nat.log 2 n <= C * n^4.

See all_moduli_exact. In particular three_cases proves the requested
inequality with constant one for every j = 1, 2, 3. No hypothesis of
this reduction is used in those theorems.

The starting point is Chen and Korsky, Improved Bounds for Distinct
Multiples in Intervals, arXiv:2607.26450v2, Lemma 2.1. The proof here
obtains the logarithmic saving for all moduli, by grouping them by the
size of the smooth part. Changes to the incidence argument include
variable ratios and expansion by a prescribed multiplicity factor
(also used in my reduction of the prime cofactor step, PR 281032).
The product of gcds on a block gives many candidate outputs which have
few possible smooth labels. This needs no lower-bound sieve. The
harmonic estimate for the rough parts uses the injectivity of
multiplication by a small integer and the elementary primorial bound.

For j >= 4 the remaining claims concern only large families of rough
directions, split into primes and nonprimes. In the coordinate interval
of each direction one may choose any set of density at least one half.
Only a mild expansion of the union is required. The cubic estimate
already proves the analogous assertions for all smaller families.
These last two large-family estimates are open here.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2
namespace Rough
open Nat Finset

lemma sum_filter_card {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α → β → Prop) [∀ x y, Decidable (Q x y)] :
    ((A ×ˢ B).filter fun z => Q z.1 z.2).card =
      ∑ x ∈ A, (B.filter fun y => Q x y).card := by
  rw [← Nat.cast_id (((A ×ˢ B).filter fun z => Q z.1 z.2).card),← sum_boole,sum_product]
  simp only [sum_boole,Nat.cast_id]

lemma mixed_pairs (U : Finset ℕ) (p : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ x ∈ U, f x < p) :
    ((U ×ˢ U).filter fun z => f z.1 = g z.2).card =
      ∑ r ∈ range p, (U.filter fun x => f x=r).card * (U.filter fun y => g y=r).card := by
  rw [sum_filter_card U U (fun x y => f x=g y)]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=U) (t:=range p) (g:=f)
    (fun x hx => mem_range.mpr (hf x hx)) (fun x => (U.filter fun y => f x=g y).card)]
  apply sum_congr rfl
  intro r _
  rw [← smul_eq_mul,← Finset.sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  simp only [eq_comm (a:=r)]

lemma pure_pairs (U : Finset ℕ) {p i : ℕ} (hp : 0 < p) (co : p.Coprime i) :
    ∑ r ∈ range p, ((U.filter fun x => i*x%p = r).card)^2 =
      ((U ×ˢ U).filter fun z => z.1%p=z.2%p).card := by
  have bd (x : ℕ) (_ : x ∈ U) : i*x%p<p := Nat.mod_lt _ hp
  simp_rw [sq]
  rw [← mixed_pairs U p (fun x => i*x%p) _ bd]
  congr 1
  apply Finset.filter_congr
  intro z _
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime co h,fun h =>
    (show z.1 ≡ z.2 [MOD p] from h).mul_left i⟩

/-- Two arbitrary nonzero small coefficients cost no more than equal residues. -/
theorem projection (U : Finset ℕ) {p i j : ℕ} (hp : 0 < p)
    (ip : p.Coprime i) (jp : p.Coprime j) :
    ((U ×ˢ U).filter fun z => i*z.1%p = j*z.2%p).card ≤
    ((U ×ˢ U).filter fun z => z.1%p=z.2%p).card := by
  rw [mixed_pairs U p (fun x => i*x%p) (fun y => j*y%p)
    (fun _ _ => Nat.mod_lt _ hp)]
  have e := Finset.sum_mul_sq_le_sq_mul_sq (range p)
    (fun r => (U.filter fun x => i*x%p = r).card)
    (fun r => (U.filter fun x => j*x%p = r).card)
  rw [pure_pairs U hp ip,pure_pairs U hp jp,← sq] at e
  by_contra! h
  exact (Nat.not_lt_of_ge e) (Nat.pow_lt_pow_left h (by decide))

lemma energy_bound {ι : Type*} (T : Finset ι) (p : ι → ℕ) (U : Finset ℕ) (M : ℕ)
    (shared : ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun d => x % p d = w % p d).card ≤ M) :
    ∑ d ∈ T, ((U ×ˢ U).filter fun z => z.1%p d=z.2%p d).card ≤
      U.card * (T.card + U.card*M) := by
  have row (x : ℕ) (hx : x ∈ U) :
      ∑ w ∈ U, (T.filter fun d => x % p d = w % p d).card ≤ T.card + U.card*M := by
    calc
      _ ≤ ∑ w ∈ U, ((if w=x then T.card else 0)+M) := by
        apply Finset.sum_le_sum
        intro w hw
        by_cases e : w=x
        · rw [if_pos e]
          exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
        · rw [if_neg e,zero_add]
          exact shared x hx w hw (Ne.symm e)
      _ = _ := by simp [sum_add_distrib,hx]
  have sub (d : ι) :
      ((U ×ˢ U).filter fun z => z.1%p d=z.2%p d).card =
        ∑ x ∈ U, ∑ w ∈ U, if x%p d=w%p d then 1 else 0 := by
    rw [sum_filter_card U U (fun x w => x%p d=w%p d)]
    simp only [sum_boole,Nat.cast_id]
  simp_rw [sub]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, (T.card + U.card*M) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [Finset.sum_comm]
      simpa only [sum_boole,Nat.cast_id] using row x hx
    _ = _ := by rw [sum_const,smul_eq_mul]

end Rough


namespace Rough
open Nat Finset
open scoped Classical

/-- Two points in one quotient residue class give a small positive coefficient. -/
lemma offset {m B D K p v u x : ℕ} (p0 : 0 < p) (k0 : 0 < K)
    (kv : K ≤ v) (scale : B ≤ D*K)
    (lo : m < u) (hi : x ≤ m+B*p) (du : p ∣ u) (dx : p ∣ x)
    (lt : u < x) (eq : u/p%v=x/p%v) :
    ∃ i ∈ Icc 1 D, x=u+i*v*p := by
  have cmp : u/p ≤ x/p := Nat.div_le_div_right lt.le
  obtain ⟨i,e⟩ := (Nat.modEq_iff_dvd' cmp).mp eq
  have quot : x/p=u/p+i*v := by rw [Nat.mul_comm i v];omega
  have rep : x=u+i*v*p := by
    have := congrArg (fun t => t*p) quot
    rwa [add_mul,Nat.div_mul_cancel du,Nat.div_mul_cancel dx] at this
  have pos : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,zero_mul,zero_mul,add_zero] at rep
    omega
  have bound : i*v ≤ B := Nat.le_of_mul_le_mul_right (by omega) p0
  have top : i ≤ D := Nat.le_of_mul_le_mul_right
    (bound.trans (scale.trans (Nat.mul_le_mul_left D kv))) (by omega : 0 < v)
  exact ⟨i,mem_Icc.mpr ⟨pos,top⟩,rep⟩

/-- Except for at most two terminal points per class, every member of S
participates as the first point in a bounded-ratio triple. -/
theorem starts (S : Finset ℕ) {m B D K p v : ℕ} (p0 : 0 < p) (k0 : 0 < K)
    (kv : K ≤ v) (vk : v < 2*K) (scale : B ≤ D*K)
    (interval : ∀ u ∈ S, m < u ∧ u ≤ m+B*p ∧ p ∣ u)
    (many : 8*K ≤ S.card) :
    4*K ≤ (S.filter fun u => ∃ i ∈ Icc 1 D, ∃ j ∈ Icc 1 D,
      i<j ∧ u+i*v*p ∈ S ∧ u+j*v*p ∈ S).card := by
  let ok (u : ℕ) := ∃ i ∈ Icc 1 D, ∃ j ∈ Icc 1 D,
      i<j ∧ u+i*v*p ∈ S ∧ u+j*v*p ∈ S
  let later (u : ℕ) := S.filter fun x => u<x ∧ u/p%v=x/p%v
  have small (u : ℕ) (hu : u ∈ S) (bad : ¬ ok u) : (later u).card < 2 := by
    by_contra! h
    obtain ⟨x,hx,w,hw,ne⟩ := Finset.one_lt_card.mp h
    have supply (z : ℕ) (hz : z ∈ later u) : ∃ i ∈ Icc 1 D, z=u+i*v*p := by
      obtain ⟨mem,lt,eq⟩ := mem_filter.mp hz
      exact offset p0 k0 kv scale (interval u hu).1 (interval z mem).2.1
        (interval u hu).2.2 (interval z mem).2.2 lt eq
    obtain ⟨i,hi,ex⟩ := supply x hx
    obtain ⟨j,hj,ew⟩ := supply w hw
    have xmem : u+i*v*p ∈ S := ex ▸ (mem_filter.mp hx).1
    have wmem : u+j*v*p ∈ S := ew ▸ (mem_filter.mp hw).1
    rcases lt_trichotomy i j with ij|ij|ij
    · exact bad ⟨i,hi,j,hj,ij,xmem,wmem⟩
    · subst j
      exact ne (ex.trans ew.symm)
    · exact bad ⟨j,hj,i,hi,ij,wmem,xmem⟩
  have strict (u x : ℕ) (hx : x ∈ S) (lt : u<x) (eq : u/p%v=x/p%v) :
      (later x).card < (later u).card := by
    apply Finset.card_lt_card
    constructor
    · intro w hw
      obtain ⟨mem,e,c⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem,lt.trans e,eq.trans c⟩
    · intro sub
      have q := sub (show x ∈ later u from mem_filter.mpr ⟨hx,lt,eq⟩)
      exact lt_irrefl _ (mem_filter.mp q).2.1
  have bd : (S.filter fun u => ¬ ok u).card ≤ (range v ×ˢ range 2).card := by
    apply Finset.card_le_card_of_injOn (fun u => (u/p%v,(later u).card))
    · intro u hu
      obtain ⟨e,b⟩ := mem_filter.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),mem_range.mpr (small u e b)⟩
    · intro u hu x hx h
      obtain ⟨e,c⟩ := Prod.mk.inj h
      rcases lt_trichotomy u x with lt|lt|lt
      · have := strict u x (mem_filter.mp hx).1 lt e
        omega
      · exact lt
      · have := strict x u (mem_filter.mp hu).1 lt e.symm
        omega
  rw [card_product,card_range,card_range] at bd
  have part := Finset.card_filter_add_card_filter_not (s:=S) ok
  change 4*K ≤ (S.filter ok).card
  omega

end Rough


namespace Rough
open Nat Finset
open scoped Classical

lemma recover {u v u' v' i j q : ℕ} (lt : i < j) (pos : 0 < q)
    (x : u+i*v*q=u'+i*v'*q) (w : u+j*v*q=u'+j*v'*q) :
    u = u' ∧ v = v' := by
  have eq : (j-i)*v*q = (j-i)*v'*q := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
    omega
  have e := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt)
    (Nat.eq_of_mul_eq_mul_right pos eq)
  subst v'
  exact ⟨by omega,rfl⟩

/-- Count a fixed pair of coefficients. The endpoints determine the initial
point and the dilation as soon as the middle prime is fixed. -/
theorem one_ratio {ι : Type*} (T : Finset ι) (p : ι → ℕ) (U : Finset ℕ)
    (M : ℕ) (shared : ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun d => x % p d = w % p d).card ≤ M)
    (W : Finset ((ι × ℕ) × ℕ)) (r i j : ℕ) (hr : 0 < r) (ir : r.Coprime i)
    (lt : i < j) (jr : r.Coprime j)
    (ok : ∀ z ∈ W, z.1.1 ∈ T ∧ 0 < p z.1.1 ∧ 0 < z.1.2 ∧ p z.1.1 ∣ z.2 ∧ r ∣ z.2 ∧
       z.2+i*z.1.2*p z.1.1 ∈ U ∧ z.2+j*z.1.2*p z.1.1 ∈ U) :
    W.card ≤ M * ((U ×ˢ U).filter fun z => z.1%r=z.2%r).card := by
  let f := fun z : (ι × ℕ) × ℕ =>
    (z.2+i*z.1.2*p z.1.1,z.2+j*z.1.2*p z.1.1)
  let C := (U ×ˢ U).filter fun z => j*z.1%r=i*z.2%r
  have maps (z) (hz : z ∈ W) : f z ∈ C := by
    obtain ⟨_,_,_,_,dvd,u,v⟩ := ok z hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨u,v⟩,?_⟩
    change j*(z.2+i*z.1.2*p z.1.1) ≡ i*(z.2+j*z.1.2*p z.1.1) [MOD r]
    have a : j*z.2 ≡ i*z.2 [MOD r] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd j)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd i)).symm
    rw [mul_add,mul_add,show j*(i*z.1.2*p z.1.1)=i*(j*z.1.2*p z.1.1) by ring]
    exact a.add_right _
  have bound (z : ℕ × ℕ) (hz : z ∈ C) : (W.filter fun a => f a=z).card ≤ M := by
    by_cases empty : (W.filter fun a => f a=z) = ∅
    · simp [empty]
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨_,pq,av,_⟩ := ok a ha
    have ne : z.1 ≠ z.2 := by
      rw [← e]
      exact Nat.ne_of_lt (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lt av) pq) a.2)
    obtain ⟨ux,uw⟩ := mem_product.mp (mem_filter.mp hz).1
    apply le_trans _ (shared z.1 ux z.2 uw ne)
    apply Finset.card_le_card_of_injOn (fun b => b.1.1)
    · intro b hb
      obtain ⟨mem,be⟩ := mem_filter.mp hb
      obtain ⟨inT,_,_,dvd,_⟩ := ok b mem
      refine mem_filter.mpr ⟨inT,?_⟩
      rw [← be]
      change (b.2+i*b.1.2*p b.1.1)%p b.1.1 = (b.2+j*b.1.2*p b.1.1)%p b.1.1
      rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
    · rintro ⟨⟨q,v⟩,u⟩ hu ⟨⟨q',v'⟩,u'⟩ hv same
      change q=q' at same
      subst q'
      have first := (mem_filter.mp hu).1
      have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      obtain ⟨e1,e2⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := recover (u:=u) (v:=v) (u':=u') (v':=v') (q:=p q)
        lt (ok _ first).2.1 e1 e2
      rfl
  calc
    _ = ∑ z ∈ C, (W.filter fun a => f a=z).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _z ∈ C, M := Finset.sum_le_sum bound
    _ = M*C.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (projection U hr jr ir)

/-- Sum over all the possible ratios for a fixed first modulus. -/
lemma ratio_sum {ι : Type*} (T : Finset ι) (p : ι → ℕ) (U : Finset ℕ)
    (M : ℕ) (shared : ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun d => x % p d = w % p d).card ≤ M)
    (W : Finset ((ι × ℕ) × ℕ)) (r D : ℕ) (hr : 0 < r) (low : ∀ i ∈ Icc 1 D, r.Coprime i)
    (ok : ∀ z ∈ W, z.1.1 ∈ T ∧ 0 < p z.1.1 ∧ 0 < z.1.2 ∧ p z.1.1 ∣ z.2 ∧ r ∣ z.2 ∧
      ∃ i ∈ Icc 1 D, ∃ j ∈ Icc 1 D, i < j ∧
        z.2+i*z.1.2*p z.1.1 ∈ U ∧ z.2+j*z.1.2*p z.1.1 ∈ U) :
    W.card ≤ D^2 * M * ((U ×ˢ U).filter fun z => z.1%r=z.2%r).card := by
  let E := Icc 1 D ×ˢ Icc 1 D
  let V := fun t : ℕ × ℕ => W.filter fun z =>
      t.1<t.2 ∧ z.2+t.1*z.1.2*p z.1.1 ∈ U ∧ z.2+t.2*z.1.2*p z.1.1 ∈ U
  have sub : W ⊆ E.biUnion V := by
    intro z hz
    obtain ⟨_,_,_,_,_,i,hi,j,hj,h⟩ := ok z hz
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨hz,h⟩⟩
  let b := ((U ×ˢ U).filter fun z => z.1%r=z.2%r).card
  have bound (t : ℕ × ℕ) (ht : t ∈ E) : (V t).card ≤ M*b := by
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    by_cases lt : t.1 < t.2
    · apply one_ratio T p U M shared _ r t.1 t.2 hr (low _ hi) lt (low _ hj)
      intro z hz
      obtain ⟨mem,_,a,c⟩ := mem_filter.mp hz
      obtain ⟨u,v,w,d,e,_⟩ := ok z mem
      exact ⟨u,v,w,d,e,a,c⟩
    · simp [V,lt]
  calc
    _ ≤ (E.biUnion V).card := Finset.card_le_card sub
    _ ≤ ∑ t ∈ E, (V t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ E, M*b := Finset.sum_le_sum bound
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      have h : E.card = D^2 := by simp [E,Nat.card_Icc,sq]
      rw [h,← Nat.mul_assoc]

end Rough


namespace Rough
open Nat Finset
open scoped Classical

/-- Count a family of paths first by their common starting points. -/
theorem aggregate {ι : Type*} (T : Finset ι) (p : ι → ℕ) (U : Finset ℕ)
    (K D M : ℕ) (hp : ∀ i ∈ T, 0 < p i ∧ ∀ t ∈ Icc 1 D, (p i).Coprime t)
    (shared : ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun d => x % p d = w % p d).card ≤ M)
    (P : Finset ((ι × ℕ) × ℕ))
    (ok : ∀ z ∈ P, z.1.1 ∈ T ∧ z.1.2 ∈ Ico K (2*K) ∧ z.2 ∈ U ∧
      0 < z.1.2 ∧ p z.1.1 ∣ z.2 ∧
      ∃ i ∈ Icc 1 D, ∃ j ∈ Icc 1 D, i < j ∧
        z.2+i*z.1.2*p z.1.1 ∈ U ∧ z.2+j*z.1.2*p z.1.1 ∈ U) :
    P.card^2 ≤ U.card*(K*(D^2*M*(U.card*(T.card+U.card*M)))) := by
  let c (u : ℕ) := (P.filter fun z => z.2=u).card
  let F (u : ℕ) := T.filter fun d => p d ∣ u
  let W (d : ι) := P.filter fun z => p d ∣ z.2
  have bound (u : ℕ) : c u ≤ K*(F u).card := by
    have e : (F u ×ˢ Ico K (2*K)).card = K*(F u).card := by
      rw [card_product,Nat.card_Ico,show 2*K-K=K by omega,Nat.mul_comm]
    rw [← e]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨mem,eq⟩ := mem_filter.mp hz
      obtain ⟨a,b,_,_,d,_⟩ := ok z mem
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,eq ▸ d⟩,b⟩
    · intro z hz w hw h
      exact Prod.ext h ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  have inflate : ∑ u ∈ U, (F u).card*c u = ∑ d ∈ T, (W d).card := by
    have point (u : ℕ) : (F u).card*c u =
        ∑ d ∈ T, ((W d).filter fun z => z.2=u).card := by
      rw [← smul_eq_mul,← sum_const]
      unfold F
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      unfold W c
      by_cases good : p d ∣ u
      · rw [if_pos good,filter_filter]
        congr 1
        apply filter_congr
        intro z _
        exact ⟨fun e => ⟨e.symm ▸ good,e⟩,And.right⟩
      · rw [if_neg good,filter_filter,eq_comm,Finset.card_eq_zero]
        exact eq_empty_iff_forall_notMem.mpr fun z hz => by
          obtain ⟨_,dvd,e⟩ := mem_filter.mp hz
          exact good (e ▸ dvd)
    simp_rw [point]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact (card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=U) (s:=W d)
      (by intro z hz; exact (ok z (mem_filter.mp hz).1).2.2.1)).symm
  have upper : ∑ d ∈ T, (W d).card ≤ D^2*M*(U.card*(T.card+U.card*M)) := by
    apply le_trans _ (Nat.mul_le_mul_left (D^2*M) (energy_bound T p U M shared))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    apply ratio_sum T p U M shared (W d) (p d) D (hp d hd).1 (hp d hd).2
    intro z hz
    obtain ⟨mem,div⟩ := mem_filter.mp hz
    obtain ⟨a,_,_,v,q,t⟩ := ok z mem
    exact ⟨a,(hp _ a).1,v,q,div,t⟩
  have total : P.card = ∑ u ∈ U, c u := Finset.card_eq_sum_card_fiberwise
    (f:=Prod.snd) (by intro z hz; exact (ok z hz).2.2.1)
  have cs : P.card^2 ≤ U.card * ∑ u ∈ U, (c u)^2 := by
    rw [total]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => 1) c
  apply cs.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_left K upper)
  rw [← inflate,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ (bound u)

/-- Variable ratios replace exact midpoints. Arbitrary dense subsets of the
short progression for each modulus are allowed. -/
theorem expansion {ι : Type*} (T : Finset ι) (p : ι → ℕ) (U : Finset ℕ)
    (A : ι → Finset ℕ) (K D M B m R : ℕ) (r0 : 0 < R) (k0 : 0 < K) (scale : B ≤ D*K)
    (hp : ∀ i ∈ T, 0 < p i ∧ ∀ t ∈ Icc 1 D, (p i).Coprime t)
    (shared : ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun d => x % p d = w % p d).card ≤ M)
    (members : ∀ i ∈ T, ∀ u ∈ A i, m < u ∧ u ≤ m+B*p i ∧ p i ∣ u)
    (sub : ∀ i ∈ T, A i ⊆ U) (supply : ∀ i ∈ T, 8*K ≤ (A i).card)
    (size : R^3*D^2*M*(M+1)*T.card ≤ 16*K^3) :
    R*T.card ≤ U.card := by
  classical
  let V := T ×ˢ Ico K (2*K)
  let G (q : ι × ℕ) (u : ℕ) := ∃ i ∈ Icc 1 D, ∃ j ∈ Icc 1 D, i<j ∧
      u+i*q.2*p q.1 ∈ A q.1 ∧ u+j*q.2*p q.1 ∈ A q.1
  let P := (V ×ˢ U).filter fun z => z.2 ∈ A z.1.1 ∧ G z.1 z.2
  have low : 4*K^2*T.card ≤ P.card := by
    unfold P
    rw [sum_filter_card V U (fun a x => x ∈ A a.1 ∧ G a x)]
    calc
      _ = ∑ _q ∈ V, 4*K := by
        rw [sum_const,smul_eq_mul]
        unfold V
        rw [card_product,Nat.card_Ico,show 2*K-K=K by omega]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨mem,v⟩ := mem_product.mp hq
        obtain ⟨lo,hi⟩ := mem_Ico.mp v
        apply le_trans (starts (A q.1) (hp q.1 mem).1 k0 lo hi scale
          (members q.1 mem) (supply q.1 mem))
        apply card_le_card
        intro u hu
        exact mem_filter.mpr ⟨sub q.1 mem (mem_filter.mp hu).1,mem_filter.mp hu⟩
  have up : P.card^2 ≤ U.card*(K*(D^2*M*(U.card*(T.card+U.card*M)))) := by
    apply aggregate T p U K D M hp shared
    intro z hz
    obtain ⟨e,c,i,hi,j,hj,lt,a,b⟩ := mem_filter.mp hz
    obtain ⟨v,u⟩ := mem_product.mp e
    obtain ⟨mem,mult⟩ := mem_product.mp v
    exact ⟨mem,mult,u,k0.trans_le (mem_Ico.mp mult).1,(members _ mem _ c).2.2,
      i,hi,j,hj,lt,sub _ mem a,sub _ mem b⟩
  by_contra! h
  have pos : 0 < T.card := by
    by_contra! e
    rw [show T.card=0 by omega,mul_zero] at h
    omega
  have cap : T.card ≤ R*T.card := Nat.le_mul_of_pos_left _ r0
  have cmp : U.card*(K*(D^2*M*(U.card*(T.card+U.card*M)))) <
      (4*K^2*T.card)^2 := by
    let V := K*(D^2*M*(R*T.card*(R*T.card+R*T.card*M)))
    have Vpos : 0 < V := by
      have pk : 0 < 4*K^2*T.card := by positivity
      have ps : 0 < P.card^2 := pow_pos (pk.trans_le low) _
      have hle : P.card^2 ≤ U.card*V := by
        apply up.trans
        unfold V
        gcongr
      exact Nat.pos_of_mul_pos_left (ps.trans_le hle)
    calc
      _ ≤ U.card*V := by unfold V;gcongr
      _ < R*T.card*V := Nat.mul_lt_mul_of_pos_right h Vpos
      _ = K*T.card^2*(R^3*D^2*M*(M+1)*T.card) := by unfold V;ring
      _ ≤ K*T.card^2*(16*K^3) := by gcongr
      _ = _ := by ring
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left low 2) (up.trans_lt cmp)

end Rough


/-
For any positive integer Q the product of the gcds with Q over b consecutive
integers divides Q times the square of b factorial. For each prime remove
one maximal valuation. Every remaining valuation is paid for by a distance
to this distinguished point. A distance occurs at most twice.
-/
namespace Rough
open Nat Finset

lemma sum_inj {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → ℕ) (g : β → ℕ) (e : α → β) (maps : ∀ i ∈ S, e i ∈ T)
    (inj : Set.InjOn e ↑S) (le : ∀ i ∈ S, f i ≤ g (e i)) :
    ∑ i ∈ S, f i ≤ ∑ j ∈ T, g j := by
  calc
    _ ≤ ∑ i ∈ S, g (e i) := sum_le_sum le
    _ = ∑ j ∈ S.image e, g j := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr maps)

lemma distance_cost (b m i p : ℕ) (hi : i ∈ Ioc m (m+b)) (f : ℕ → ℕ)
    (cost : ∀ j ∈ Ioc m (m+b), j ≠ i → f j ≤ (j-i+(i-j)).factorization p) :
    ∑ j ∈ (Ioc m (m+b)).erase i, f j ≤ 2*(b.factorial.factorization p) := by
  have bi := mem_Ioc.mp hi
  let e (j : ℕ) := (if j < i then (0:ℕ) else 1,j-i+(i-j)-1)
  let g (z : ℕ × ℕ) := (z.2+1).factorization p
  have h : ∑ j ∈ (Ioc m (m+b)).erase i, f j ≤ ∑ z ∈ range 2 ×ˢ range b, g z := by
    apply sum_inj _ _ f g e
    · intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      obtain ⟨lo,lt⟩ := mem_Ioc.mp mem
      unfold e
      apply mem_product.mpr
      simp only [mem_range]
      split <;> omega
    · intro j hj k hk he
      obtain ⟨a,d⟩ := Prod.mk.inj he
      have jn := (mem_erase.mp hj).1
      have kn := (mem_erase.mp hk).1
      split_ifs at a <;> omega
    · intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      dsimp only [e,g]
      rw [show j-i+(i-j)-1+1=j-i+(i-j) by omega]
      exact cost j mem ne
  have fac : b.factorial.factorization p = ∑ t ∈ range b,(t+1).factorization p := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod_apply]
    exact fun _ _ => Nat.succ_ne_zero _
  rw [fac]
  rw [Finset.sum_product] at h
  simpa only [g,sum_const,card_range,smul_eq_mul] using h

theorem gcd_product (b m Q : ℕ) (hq : 0 < Q) :
    ∏ j ∈ Ioc m (m+b), j.gcd Q ∣ Q*b.factorial^2 := by
  by_cases hb : b=0
  · simp [hb]
  have pos : 0 < ∏ j ∈ Ioc m (m+b), j.gcd Q :=
    prod_pos (fun _ _ => Nat.gcd_pos_of_pos_right _ hq)
  have fpos := Nat.factorial_pos b
  apply (Nat.factorization_le_iff_dvd pos.ne' (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp];simp
  let f (j : ℕ) := (j.gcd Q).factorization p
  obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image (Ioc m (m+b)) f
    ⟨m+1,mem_Ioc.mpr (by omega)⟩
  have div (j : ℕ) : p^(f j) ∣ j.gcd Q :=
    (hp.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_right j hq).ne').mpr le_rfl
  have c := distance_cost b m i p hi f (by
    intro j hj ne
    apply (hp.pow_dvd_iff_le_factorization (by omega : j-i+(i-j) ≠ 0)).mp
    have d := (div j).trans (Nat.gcd_dvd_left _ _)
    have e := (Nat.pow_dvd_pow p (maxi j hj)).trans ((div i).trans (Nat.gcd_dvd_left _ _))
    exact Nat.dvd_add (Nat.dvd_sub d e) (Nat.dvd_sub e d))
  have top : f i ≤ Q.factorization p :=
    (hp.pow_dvd_iff_le_factorization hq.ne').mp ((div i).trans (Nat.gcd_dvd_right _ _))
  rw [Nat.factorization_prod_apply (fun j _ => (Nat.gcd_pos_of_pos_right j hq).ne'),
    sq,Nat.factorization_mul hq.ne' (by positivity),Nat.factorization_mul fpos.ne' fpos.ne',
    Finsupp.add_apply,Finsupp.add_apply]
  change ∑ j ∈ Ioc m (m+b), f j ≤ _
  rw [← Finset.sum_erase_add _ _ hi]
  omega

end Rough


namespace Rough
open Nat Finset
open scoped Classical

/-- At least half the interval has controlled gcd. -/
theorem one_block (m b Q Z : ℕ) (hq : 0 < Q) (hz : 1 < Z)
    (short : b ≤ Z) (bound : Q ≤ Z^b) :
    b ≤ 2*((Ioc m (m+b)).filter fun j => j.gcd Q ≤ Z^6).card := by
  let I := Ioc m (m+b)
  let A := I.filter fun j => ¬ j.gcd Q ≤ Z^6
  have large : Z^(6*A.card) ≤ ∏ j ∈ I, j.gcd Q := by
    calc
      _ = ∏ _j ∈ A, Z^6 := by rw [prod_const,pow_mul]
      _ ≤ ∏ j ∈ A, j.gcd Q :=
        prod_le_prod' (fun j hj => le_of_not_ge (mem_filter.mp hj).2)
      _ ≤ _ := by
        have sub : A ⊆ I := filter_subset _ _
        rw [← prod_sdiff sub (f:=fun j => j.gcd Q)]
        exact Nat.le_mul_of_pos_left _ (prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ hq)
  have f := (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left short b)
  have top : ∏ j ∈ I, j.gcd Q ≤ Z^(3*b) := by
    apply (Nat.le_of_dvd (by have := Nat.factorial_pos b;positivity) (gcd_product b m Q hq)).trans
    calc
      _ ≤ Z^b * (Z^b)^2 := Nat.mul_le_mul bound (Nat.pow_le_pow_left f _)
      _ = _ := by rw [← pow_mul,← pow_add];congr 1;omega
  have size : 6*A.card ≤ 3*b := by
    by_contra! h
    exact (Nat.not_lt_of_ge (large.trans top)) (Nat.pow_lt_pow_of_lt hz h)
  have part := Finset.card_filter_add_card_filter_not (s:=I) (fun j => j.gcd Q ≤ Z^6)
  have e : I.card=b := by simp [I]
  change b ≤ 2*(I.filter fun j => j.gcd Q ≤ Z^6).card
  unfold A at size
  omega

theorem many_blocks (m B b Q Z : ℕ) (hq : 0 < Q) (hz : 1 < Z)
    (short : b ≤ Z) (bound : Q ≤ Z^b) (dvd : b ∣ B) :
    B ≤ 2*((Ioc m (m+B)).filter fun j => j.gcd Q ≤ Z^6).card := by
  obtain ⟨k,rfl⟩ := dvd
  induction k with
  | zero => simp
  | succ k ih =>
    let t := m+b*k
    let A := (Ioc m t).filter fun j => j.gcd Q ≤ Z^6
    let C := (Ioc t (t+b)).filter fun j => j.gcd Q ≤ Z^6
    have eq : ((Ioc m (m+b*(k+1))).filter fun j => j.gcd Q ≤ Z^6) = A ∪ C := by
      ext z
      simp only [A,C,t,mem_filter,mem_union,mem_Ioc,Nat.mul_succ]
      omega
    have disj : Disjoint A C := by
      rw [disjoint_left]
      intro z a c
      exact Nat.not_lt_of_ge (mem_Ioc.mp (mem_filter.mp a).1).2
        (mem_Ioc.mp (mem_filter.mp c).1).1
    rw [eq,card_union_of_disjoint disj,Nat.mul_succ,Nat.mul_add]
    exact Nat.add_le_add ih (one_block t b Q Z hq hz short bound)

/-- Every Y-smooth positive integer at most Z divides a common number Q
with Q at most Z to the power min(Y,Z). -/
theorem common_multiple (Y Z : ℕ) (hz : 1 < Z) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ Z^(min Y Z) ∧
      ∀ s : ℕ, 0 < s → s ≤ Z → (∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y) → s ∣ Q := by
  let E := Icc 1 (min Y Z)
  let g (t : ℕ) := t^(Nat.log t Z)
  refine ⟨∏ t ∈ E, g t,prod_pos (fun t ht => pow_pos (mem_Icc.mp ht).1 _),?_,?_⟩
  · have size : E.card = min Y Z := by simp [E,Nat.card_Icc]
    calc
      _ ≤ ∏ _t ∈ E, Z := Finset.prod_le_prod' fun t _ => Nat.pow_log_le_self _ (by omega)
      _ = _ := by rw [prod_const,size]
  · intro s hs sz sm
    have sub : s.primeFactors ⊆ E := by
      intro p hp
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨pr.pos,le_min (sm p pr d) ((Nat.le_of_dvd hs d).trans sz)⟩
    calc
      s = ∏ p ∈ s.primeFactors, p^s.factorization p := Nat.prod_primeFactors_pow_factorization hs.ne'
      _ ∣ ∏ t ∈ s.primeFactors, g t := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have pr := Nat.prime_of_mem_primeFactors hp
        have div : p^s.factorization p ∣ s :=
          (pr.pow_dvd_iff_le_factorization hs.ne').mpr le_rfl
        exact Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le pr.one_lt ((Nat.le_of_dvd hs div).trans sz))
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ sub

end Rough


namespace Rough
open Nat Finset

lemma linear_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

/-- A fixed power of the divisor count is at most a constant times n.
The constant is not optimized. -/
theorem divisor_power (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card)^r ≤ C^r*n := by
  refine ⟨r^(2^r), by positivity, ?_⟩
  intro n hn
  let S := n.primeFactors
  let c := fun p : ℕ => if p < 2^r then r else 1
  have one (p : ℕ) (hp : p ∈ S) :
      (n.factorization p+1)^r ≤ (c p)^r*p^n.factorization p := by
    let a := n.factorization p
    have pr := Nat.prime_of_mem_primeFactors hp
    unfold c
    split
    · have h : a+1 ≤ r*(2^(a/r)) := by
        have := Nat.mod_lt a hr
        have := Nat.div_add_mod a r
        apply le_trans _ (Nat.mul_le_mul_left r (linear_pow (a/r)))
        rw [mul_add,mul_one]
        omega
      calc
        _ ≤ (r*2^(a/r))^r := Nat.pow_le_pow_left h _
        _ ≤ _ := by
          rw [mul_pow,← pow_mul]
          apply Nat.mul_le_mul_left
          exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_mul_le_self a r)).trans
            (Nat.pow_le_pow_left pr.two_le _)
    · rename_i h
      rw [one_pow,one_mul]
      calc
        _ ≤ (2^a)^r := Nat.pow_le_pow_left (linear_pow a) r
        _ = (2^r)^a := by rw [← pow_mul,mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _
  have small : ∏ p ∈ S, c p ≤ r^(2^r) := by
    have sub : (S.filter fun p => p < 2^r) ⊆ range (2^r) :=
      fun x hx => mem_range.mpr (mem_filter.mp hx).2
    have size := Finset.card_le_card sub
    rw [card_range] at size
    unfold c
    rw [← prod_filter, prod_const]
    exact Nat.pow_le_pow_right hr size
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (c p)^r*p^n.factorization p := Finset.prod_le_prod' one
    _ = (∏ p ∈ S, c p)^r * n := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow]
      exact congrArg _ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)

theorem overlap_constant :
    ∃ C : ℕ, 0 < C ∧ ∀ j n : ℕ, 0 < n → n ≤ (2^(j+1))^7 →
      n.divisors.card ≤ C*2^(j/12+1) := by
  obtain ⟨C,c0,bound⟩ := divisor_power 128 (by decide)
  refine ⟨C,c0,?_⟩
  intro j n pos h
  have top : n ≤ (2^(j/12+1))^128 := by
    apply h.trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e := (bound n pos).trans (Nat.mul_le_mul_left (C^128) top)
  rw [← mul_pow] at e
  by_contra! contra
  exact Nat.not_lt_of_ge e (Nat.pow_lt_pow_left contra (by decide))

/-- If the smooth part is common-bounded and the rough part is coprime
to Q, every smooth divisor of the output divides a single small integer. -/
lemma factor_into {s t a w Q : ℕ} (ht : t ∣ Q) (ha : t.Coprime a)
    (div : t ∣ s*(a*w)) : t ∣ s*(w.gcd Q) := by
  have d : t ∣ s*w := ha.dvd_of_dvd_mul_left (by rwa [Nat.mul_left_comm] at div)
  obtain ⟨u,v,us,vw,e⟩ := Nat.dvd_mul.mp d
  rw [← e]
  have vq : v ∣ Q := (show v ∣ t from ⟨u,by rw [mul_comm,e]⟩).trans ht
  exact mul_dvd_mul us (Nat.dvd_gcd vw vq)

end Rough


namespace Rough
open Nat Finset
open scoped Classical

lemma rough_le_one {Y : ℕ} (T : Finset ℕ) (data : ∀ a ∈ T, a = 1) :
    T.card ≤ 2^Y := by
  have sub : T ⊆ {1} := by
    intro a ha
    exact mem_singleton.mpr (data a ha)
  exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.two_pow_pos _)

/-- The number of rough divisors of a short nonzero difference is bounded
by a constant depending only on the ratio of the two logarithmic scales. -/
theorem rough_divisors (h r : ℕ) (n : ℕ) (hn : 0 < n) (size : n ≤ 2^(h*r))
    (T : Finset ℕ) (divs : ∀ a ∈ T, a ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p) :
    T.card ≤ 2^r := by
  induction r generalizing n T with
  | zero =>
    apply rough_le_one
    intro a ha
    have d := Nat.le_of_dvd hn (divs a ha).1
    have pos := Nat.pos_of_dvd_of_pos (divs a ha).1 hn
    simp only [mul_zero,pow_zero] at size
    omega
  | succ r ih =>
    by_cases small : ∀ a ∈ T, a = 1
    · exact rough_le_one T small
    push Not at small
    obtain ⟨a,ha,ne⟩ := small
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
    have large := (divs a ha).2 p hp pd
    have pn := pd.trans (divs a ha).1
    obtain ⟨k,hk⟩ := pn
    have kp : 0 < k := by
      by_contra! e
      rw [hk, show k=0 by omega,mul_zero] at hn
      omega
    have ks : k ≤ 2^(h*r) := by
      rw [hk,Nat.mul_succ,pow_add,Nat.mul_comm (2^(h*r))] at size
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right k large.le).trans size) (Nat.two_pow_pos _)
    let A := T.filter fun b => p ∣ b
    let B := T.filter fun b => ¬ p ∣ b
    have e : (A.image (fun b => b/p)).card = A.card := by
      apply Finset.card_image_iff.mpr
      intro b hb c hc eq
      have m := congrArg (fun z => z*p) eq
      rwa [Nat.div_mul_cancel (mem_filter.mp hb).2,Nat.div_mul_cancel (mem_filter.mp hc).2] at m
    have ub : A.card ≤ 2^r := by
      rw [← e]
      apply ih k kp ks
      intro b hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨vT,dvd⟩ := mem_filter.mp hv
      have data := divs v vT
      constructor
      · apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rw [Nat.mul_div_cancel' dvd,← hk]
        exact data.1
      · exact fun q hq qd => data.2 q hq (qd.trans (Nat.div_dvd_of_dvd dvd))
    have vb : B.card ≤ 2^r := by
      apply ih k kp ks
      intro b hb
      obtain ⟨mem,d⟩ := mem_filter.mp hb
      obtain ⟨bk,rest⟩ := divs b mem
      rw [hk] at bk
      exact ⟨(hp.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left bk,rest⟩
    have both : A.card+B.card=T.card := card_filter_add_card_filter_not _
    rw [pow_succ]
    omega

lemma rough_coprime {a s Y : ℕ} (sm : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y)
    (rough : ∀ p : ℕ, p.Prime → p ∣ a → Y < p) : s.Coprime a :=
  Nat.coprime_of_dvd (fun p hp ps pa => (not_lt_of_ge (sm p hp ps)) (rough p hp pa))

lemma rough_small {a Y i : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ a → Y < p)
    (lo : 0 < i) (hi : i ≤ Y) : a.Coprime i :=
  (rough_coprime (fun _ _ d => (Nat.le_of_dvd lo d).trans hi) rough).symm

lemma common_differences (h r : ℕ) (T U : Finset ℕ) (m H : ℕ)
    (rough : ∀ a ∈ T, ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p)
    (sub : U ⊆ Ioc m (m+H)) (bound : H ≤ 2^(h*r)) :
    ∀ x ∈ U, ∀ w ∈ U, x ≠ w →
      (T.filter fun a => x%a=w%a).card ≤ 2^r := by
  intro x hx w hw ne
  have xmem := mem_Ioc.mp (sub hx)
  have wmem := mem_Ioc.mp (sub hw)
  apply rough_divisors h r (x-w+(w-x)) (by omega) (by omega)
  intro a ha
  obtain ⟨mem,e⟩ := mem_filter.mp ha
  refine ⟨?_,rough a mem⟩
  rcases le_total x w with le|le
  · rw [Nat.sub_eq_zero_of_le le,zero_add]
    exact (Nat.modEq_iff_dvd' le).mp e
  · rw [Nat.sub_eq_zero_of_le le,add_zero]
    exact (Nat.modEq_iff_dvd' le).mp e.symm

end Rough


namespace Rough
open Nat Finset
open scoped Classical

lemma harmonic_pow (k : ℕ) :
    ((k:ℚ)+1)/2 ≤ ∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t ∧
    (∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t) ≤ k+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let N := 2^k
    have pos : 0 < N := by unfold N;positivity
    have p : 0 < (N : ℚ) := by exact_mod_cast pos
    have eq : Icc (1:ℕ) (2^(k+1)) = Icc 1 N ∪ Ioc N (N+N) := by
      rw [pow_succ]
      change Icc 1 (N*2) = _
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have disj : Disjoint (Icc 1 N) (Ioc N (N+N)) := by
      rw [disjoint_left]
      exact fun _ a b => (not_lt_of_ge (mem_Icc.mp a).2) (mem_Ioc.mp b).1
    have low : 1/2 ≤ ∑ t ∈ Ioc N (N+N), (1:ℚ)/t := by
      calc
        (1:ℚ)/2 = ∑ _t ∈ Ioc N (N+N), (1:ℚ)/(N+N) := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
          ring
        _ ≤ _ := by
          apply sum_le_sum
          intro t ht
          obtain ⟨le,lt⟩ := mem_Ioc.mp ht
          exact one_div_le_one_div_of_le (by exact_mod_cast (pos.trans le)) (by exact_mod_cast lt)
    have high : (∑ t ∈ Ioc N (N+N), (1:ℚ)/t) ≤ 1 := by
      calc
        _ ≤ ∑ _t ∈ Ioc N (N+N), (1:ℚ)/N := by
          apply sum_le_sum
          intro t ht
          exact one_div_le_one_div_of_le p (by exact_mod_cast (mem_Ioc.mp ht).1.le)
        _ = _ := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
    rw [eq,sum_union disj]
    unfold N at *
    push_cast
    constructor <;> linarith

lemma harmonic_rough (B : Finset ℕ) (h : ℕ)
    (bounds : ∀ b ∈ B, 0 < b ∧ b ≤ 2^(96*h))
    (rough : ∀ b ∈ B, ∀ p : ℕ, p.Prime → p ∣ b → 2^h < p) :
    ∑ b ∈ B, (1:ℚ)/b ≤ 194 := by
  let T := Icc (1:ℕ) (2^h)
  let U := Icc (1:ℕ) (2^(97*h))
  let f := fun a : ℕ × ℕ => a.1*a.2
  have inj : Set.InjOn f ↑(B ×ˢ T) := by
    rintro ⟨b,t⟩ ht ⟨c,u⟩ hu e
    change b*t=c*u at e
    obtain ⟨hb,ht⟩ := mem_product.mp ht
    obtain ⟨hc,hu⟩ := mem_product.mp hu
    obtain ⟨t0,ty⟩ := mem_Icc.mp ht
    obtain ⟨u0,uy⟩ := mem_Icc.mp hu
    have eq : b=c := Nat.dvd_antisymm
      ((rough_small (rough b hb) u0 uy).dvd_of_dvd_mul_right ⟨t,e.symm⟩)
      ((rough_small (rough c hc) t0 ty).dvd_of_dvd_mul_right ⟨u,e⟩)
    have pos := (bounds b hb).1
    subst c
    rw [Nat.eq_of_mul_eq_mul_left pos e]
  have sub : (B ×ˢ T).image f ⊆ U := by
    intro z hz
    obtain ⟨⟨b,t⟩,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨bB,tT⟩ := mem_product.mp mem
    obtain ⟨b0,bn⟩ := bounds b bB
    obtain ⟨t0,ty⟩ := mem_Icc.mp tT
    refine mem_Icc.mpr ⟨Nat.mul_pos b0 t0,?_⟩
    change b*t ≤ 2^(97*h)
    rw [show 97*h=96*h+h by omega,pow_add]
    exact Nat.mul_le_mul bn ty
  let W := ∑ b ∈ B, (1:ℚ)/b
  have w0 : 0 ≤ W := by unfold W;positivity
  have cap : W * (((h:ℚ)+1)/2) ≤ ((97*h:ℕ):ℚ)+1 := by
    calc
      _ ≤ W * ∑ t ∈ T, (1:ℚ)/t := mul_le_mul_of_nonneg_left (harmonic_pow h).1 w0
      _ = ∑ z ∈ (B ×ˢ T).image f,(1:ℚ)/z := by
        rw [sum_image inj,sum_product]
        unfold W
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        simp [f,mul_comm]
      _ ≤ ∑ z ∈ U,(1:ℚ)/z := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := (harmonic_pow _).2
  push_cast at cap
  change W ≤ 194
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<((h:ℚ)+1)/2 by positivity)
  linarith

lemma large_primes (P : Finset ℕ) (X h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ 2^h < p) :
    h * P.card ≤ 2*X := by
  have sub : P ⊆ (range (X+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,le,_⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  have a : 2^(h*P.card) ≤ 2^(2*X) := by
    calc
      _ = ∏ _p ∈ P, (2:ℕ)^h := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ P,p := Finset.prod_le_prod' (fun p hp => (data p hp).2.2.le)
      _ ≤ primorial X := Nat.le_of_dvd (primorial_pos X)
        (Finset.prod_dvd_prod_of_subset _ _ _ sub)
      _ ≤ 4^X := primorial_le_four_pow _
      _ = _ := by rw [pow_mul];rfl
  by_contra! h
  exact Nat.not_lt_of_ge a (Nat.pow_lt_pow_of_lt (by decide) h)

end Rough

namespace Rough
open Nat Finset
open scoped Classical

/-- Count a rough integer larger than one by a prime and its cofactor.
No estimate on the distribution of primes in short intervals is used. -/
theorem count_rough (T : Finset ℕ) {X h : ℕ} (size : X ≤ 2^(96*h))
    (bounds : ∀ b ∈ T, 0 < b ∧ b ≤ X)
    (rough : ∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → 2^h < p) :
    h*T.card ≤ h+388*X := by
  let B := (Icc 1 X).filter fun b => ∀ p : ℕ, p.Prime → p ∣ b → 2^h < p
  let P (b : ℕ) := (Icc 1 (X/b)).filter fun p => p.Prime ∧ 2^h < p
  let A (b : ℕ) := (P b).image (fun p => b*p)
  have f (b : ℕ) (hb : b ∈ B) : 0 < b ∧ b ≤ X := mem_Icc.mp (mem_filter.mp hb).1
  have sub : T ⊆ insert 1 (B.biUnion A) := by
    intro x hx
    by_cases one : x=1
    · simp [one]
    obtain ⟨p,hp,b,rfl⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨gt,le⟩ := bounds _ hx
    have pos : 0 < b := Nat.pos_of_mul_pos_left gt
    have mem : b ∈ B := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,(Nat.le_mul_of_pos_left _ hp.pos).trans le⟩,?_⟩
      exact fun q hq d => rough _ hx q hq (dvd_mul_of_dvd_right d _)
    have pr : p ∈ P b := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
      (Nat.le_div_iff_mul_le pos).mpr le⟩,hp,rough _ hx _ hp (dvd_mul_right _ _)⟩
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,mem,mem_image.mpr ⟨p,pr,Nat.mul_comm _ _⟩⟩)
  have bd : T.card ≤ 1 + ∑ b ∈ B,(P b).card := by
    calc
      _ ≤ (insert 1 (B.biUnion A)).card := card_le_card sub
      _ ≤ (B.biUnion A).card+1 := Finset.card_insert_le _ _
      _ ≤ _ := by
        rw [Nat.add_comm 1]
        exact Nat.add_le_add_right ((Finset.card_biUnion_le).trans
          (Finset.sum_le_sum (fun b _ => card_image_le))) 1
  have hb : ∑ b ∈ B, (1:ℚ)/b ≤ 194 :=
    harmonic_rough B h (fun b m => ⟨(f b m).1,(f b m).2.trans size⟩)
      (fun _ m => (mem_filter.mp m).2)
  have pbd (b : ℕ) (mem : b ∈ B) : (h:ℚ)*(P b).card ≤ (2:ℚ)*X*(1/(b:ℚ)) := by
    have hn : h*(P b).card ≤ 2*(X/b) := by
      apply large_primes
      intro p hp
      obtain ⟨le,pr,g⟩ := mem_filter.mp hp
      exact ⟨pr,(mem_Icc.mp le).2,g⟩
    have hpos : (0:ℚ) < b := by exact_mod_cast (f b mem).1
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ hpos).mpr
    have ar : h*(P b).card*b ≤ 2*X := by
      exact (Nat.mul_le_mul_right _ hn).trans (by
        rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X b))
    exact_mod_cast ar
  have scaled : (h:ℚ) * (∑ b ∈ B, ((P b).card:ℚ)) ≤ 388*X := by
    calc
      _ = ∑ b ∈ B, (h:ℚ)*(P b).card := Finset.mul_sum _ _ _
      _ ≤ ∑ b ∈ B, (2:ℚ)*X*(1/(b:ℚ)) := sum_le_sum pbd
      _ = (2:ℚ)*X*(∑ b ∈ B, (1:ℚ)/b) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(X:ℚ)*194 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have cap : h*(∑ b ∈ B, (P b).card) ≤ 388*X := by exact_mod_cast scaled
  apply (Nat.mul_le_mul_left h bd).trans
  rw [Nat.mul_add,mul_one]
  exact Nat.add_le_add_left cap _

end Rough


/-
For one fixed smooth part s, pass to coordinates v with x=sv.
A positive proportion of the multiples v=aw have controlled gcd(w,Q).
Such x belong to few possible smooth-part classes. Expansion by that
same factor will therefore suffice to combine the different classes.
-/

namespace Rough
open Nat Finset
open scoped Classical

lemma supply_good {m a B b Q Z : ℕ} (a0 : 0 < a) (hq : 0 < Q) (hz : 1 < Z)
    (short : b ≤ Z) (bound : Q ≤ Z^b) (dvd : b ∣ B) :
    B ≤ 2*((Ioc m (m+B*a)).filter fun v => a ∣ v ∧ (v/a).gcd Q ≤ Z^6).card := by
  apply (many_blocks (m/a) B b Q Z hq hz short bound dvd).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun w => w*a)
  · intro w hw
    obtain ⟨le,g⟩ := mem_filter.mp hw
    obtain ⟨lo,hi⟩ := mem_Ioc.mp le
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul a0).mp lo,?_⟩,
      dvd_mul_left _ _,?_⟩
    · have h := Nat.mul_le_mul_right a hi
      rw [add_mul] at h
      exact h.trans (Nat.add_le_add_right (Nat.div_mul_le_self m a) _)
    · rwa [Nat.mul_div_cancel _ a0]
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right a0 e

lemma few_classes (W : Finset ℕ) {Y Z Q R : ℕ}
    (smooth : ∀ t ∈ W, ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y)
    (qdiv : ∀ t ∈ W, t ∣ Q)
    (cap : ∀ n : ℕ, 0 < n → n ≤ Z^7 → n.divisors.card ≤ R)
    {s a w : ℕ} (s0 : 0 < s) (sz : s ≤ Z) (w0 : 0 < w)
    (ra : ∀ p : ℕ, p.Prime → p ∣ a → Y < p)
    (good : w.gcd Q ≤ Z^6) :
    (W.filter fun t => t ∣ s*(a*w)).card ≤ R := by
  have pos := Nat.mul_pos s0 (Nat.gcd_pos_of_pos_left Q w0)
  have size : s*w.gcd Q ≤ Z^7 := by
    rw [pow_succ Z 6,Nat.mul_comm (Z^6)]
    exact Nat.mul_le_mul sz good
  apply le_trans _ (cap _ pos size)
  apply card_le_card
  intro t ht
  obtain ⟨mem,div⟩ := mem_filter.mp ht
  exact Nat.mem_divisors.mpr
    ⟨factor_into (qdiv _ mem) (rough_coprime (smooth _ mem) ra) div,pos.ne'⟩

/-- Uniform expansion for the rough cofactor set of a single smooth part. -/
theorem one_slice (A W U : Finset ℕ) (s m N B h Z K R Q : ℕ)
    (s0 : 0 < s) (sz : s ≤ Z) (hz : 1 < Z) (r0 : 0 < R)
    (smooth : ∀ t ∈ W, ∀ p : ℕ, p.Prime → p ∣ t → p ≤ 2^h)
    (qdiv : ∀ t ∈ W, t ∣ Q) (hq : 0 < Q) (bound : Q ≤ Z^(min (2^h) Z))
    (cap : ∀ n : ℕ, 0 < n → n ≤ Z^7 → n.divisors.card ≤ R)
    (moduli : ∀ a ∈ A, 0 < a ∧ s*a ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p)
    (accept : ∀ a ∈ A, ∀ x ∈ Ioc m (m+B*N), s*a ∣ x → x ∈ U)
    (kd : 0 < K) (bk : B = 16*K) (dvd : min (2^h) Z ∣ B) (large : 16 ≤ 2^h)
    (width : B*N ≤ 2^(h*192))
    (size : R^3 * 16^2 * 2^192 * (2^192+1) * A.card ≤ 16*K^3) :
    R*A.card ≤ (U.filter fun x => s ∣ x ∧ (W.filter fun t => t ∣ x).card ≤ R).card := by
  let root := m/s
  let good := U.filter fun x => s ∣ x ∧ (W.filter fun t => t ∣ x).card ≤ R
  let V := (Ioc root (root+B*N)).filter fun v => s*v ∈ good
  let S := fun a => (Ioc root (root+B*a)).filter fun v => a ∣ v ∧ (v/a).gcd Q ≤ Z^6
  have vc : V.card ≤ good.card := by
    apply Finset.card_le_card_of_injOn (fun v => s*v)
    · intro v hv
      exact (mem_filter.mp hv).2
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left s0 e
  have includeS (a : ℕ) (ha : a ∈ A) : S a ⊆ V := by
    intro v hv
    obtain ⟨i,d,g⟩ := mem_filter.mp hv
    obtain ⟨lo,hi⟩ := mem_Ioc.mp i
    obtain ⟨a0,sa,ra⟩ := moduli _ ha
    have le : a ≤ N := (Nat.le_mul_of_pos_left _ s0).trans sa
    have start : m < s*v := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul s0).mp lo
    have stop : s*v ≤ m+B*N := calc
      _ ≤ s*(root+B*a) := Nat.mul_le_mul_left _ hi
      _ = s*root+B*(s*a) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_left B sa)
    have dv : s*a ∣ s*v := mul_dvd_mul_left s d
    have inU := accept _ ha _ (mem_Ioc.mpr ⟨start,stop⟩) dv
    have e : v=a*(v/a) := (Nat.mul_div_cancel' d).symm
    have pos : 0 < v/a := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt lo) d) a0
    have classes := few_classes W smooth qdiv cap s0 sz pos ra g
    rw [← e] at classes
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left B le) _)⟩,mem_filter.mpr ⟨inU,dvd_mul_right _ _,classes⟩⟩
  have hp (a : ℕ) (ha : a ∈ A) : 0 < a ∧ ∀ t ∈ Icc 1 16, a.Coprime t := by
    refine ⟨(moduli _ ha).1,fun t ht => rough_small (moduli a ha).2.2 (mem_Icc.mp ht).1 ?_⟩
    exact (mem_Icc.mp ht).2.trans large
  have shared := common_differences h 192 A V root (B*N)
    (fun _ ha => (moduli _ ha).2.2) (fun _ hv => (mem_filter.mp hv).1) width
  apply le_trans _ vc
  apply expansion A id V S K 16 (2^192) B root R r0 kd bk.le hp shared _ includeS _ size
  · intro a _ v hv
    obtain ⟨i,e⟩ := mem_filter.mp hv
    exact ⟨(mem_Ioc.mp i).1,(mem_Ioc.mp i).2,e.1⟩
  · intro a ha
    have e := supply_good (m:=root) (moduli a ha).1 hq hz (min_le_right _ _) bound dvd
    change B ≤ 2*(S a).card at e
    omega

end Rough


namespace Rough
open Nat Finset
open scoped Classical

/-- All estimates below are integral. The number h is a logarithmic
scale, and k discretizes the cube root of h. -/
lemma log_scale {h : ℕ} (h0 : 0 < h) :
    let k := Nat.log 2 h / 3
    3*k ≤ h ∧ 2^(3*k) ≤ h ∧ h ≤ 8*2^(3*k) := by
  intro k
  have pow := Nat.pow_log_le_self 2 h0.ne'
  have lg := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  have a : 3*k ≤ Nat.log 2 h := by unfold k; omega
  have b : Nat.log 2 h+1 ≤ 3+3*k := by unfold k;omega
  have c := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) a).trans pow
  have d := lg.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) b)
  rw [pow_add] at d
  exact ⟨le_of_lt ((linear_pow _).trans c),c,d.le⟩

lemma packed_size (A : Finset ℕ) {h k j : ℕ}
    (pk : 2^(3*k) ≤ h) (jh : j ≤ 96*h)
    (bounds : ∀ a ∈ A, 0 < a ∧ 2^j*a ≤ 2^(96*h))
    (rough : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p) :
    2^(3*k+6*(j/12))*A.card ≤ 389*2^(96*h) := by
  let t := j/12
  let X := 2^(96*h-j)
  have size : X ≤ 2^(96*h) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have e : 2^j*X=2^(96*h) := by unfold X;rw [← pow_add,Nat.add_sub_of_le jh]
  have bd (a : ℕ) (ha : a ∈ A) : 0 < a ∧ a ≤ X := by
    refine ⟨(bounds _ ha).1,?_⟩
    exact Nat.le_of_mul_le_mul_left ((bounds _ ha).2.trans_eq e.symm) (Nat.two_pow_pos j)
  have cnt := count_rough A size bd rough
  have small : 2^(6*t)*h ≤ 2^(96*h) := by
    have le : h ≤ 2^h := Nat.le_of_succ_le (by simpa using linear_pow h)
    apply (Nat.mul_le_mul_left (2^(6*t)) le).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold t
    omega
  have short : 2^(6*t)*X ≤ 2^(96*h) := by
    apply le_trans _ e.le
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold t;omega))
  change 2^(3*k+6*t)*_ ≤ _
  rw [pow_add,Nat.mul_comm (2^(3*k)),Nat.mul_assoc]
  apply (Nat.mul_le_mul_left (2^(6*t)) ((Nat.mul_le_mul_right _ pk).trans cnt)).trans
  nlinarith only [small,short]

/-- The factor 2^140 absorbs the fixed cost of repeated rough differences. -/
lemma size_inequality {h k j a : ℕ} (C : ℕ) (kh : 3*k ≤ h) (jh : j ≤ 96*h)
    (mass : 2^(3*k+6*(j/12))*a ≤ 389*2^(96*h)) :
    let K := C*2^140*2^(32*h-k-j/12)
    let R := C*2^(j/12+1)
    R^3*16^2*2^192*(2^192+1)*a ≤ 16*K^3 := by
  intro K R
  let t := j/12
  let e := 32*h-k-t
  have ex : 3*k+3*t+3*e=96*h := by unfold e t; omega
  have coeff : 8*16^2*2^192*(2^192+1)*389 ≤ 16*(2^140)^3 := by decide
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*k+3*t))
  calc
    _ = C^3*(8*16^2*2^192*(2^192+1))*(2^(3*k+6*t)*a) := by
      change 2^(3*k+3*t)*((C*2^(t+1))^3*16^2*2^192*(2^192+1)*a) = _
      rw [pow_add,pow_add (2:ℕ) t 1,pow_add (2:ℕ) (3*k) (6*t)]
      rw [Nat.mul_comm 3 t,Nat.mul_comm 6 t,pow_mul (2:ℕ) t 3,pow_mul (2:ℕ) t 6]
      ring
    _ ≤ C^3*(8*16^2*2^192*(2^192+1))*(389*2^(96*h)) := Nat.mul_le_mul_left _ mass
    _ ≤ C^3*(16*(2^140)^3)*2^(96*h) := by
      rw [← Nat.mul_assoc,Nat.mul_assoc (C^3) (8*16^2*2^192*(2^192+1)) 389]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ coeff)
    _ = 2^(3*k+3*t)*(16*K^3) := by
      rw [← ex,pow_add (2:ℕ) (3*k+3*t) (3*e),Nat.mul_comm 3 e,pow_mul (2:ℕ) e 3]
      change _ = _ * (16 * (C*2^140*2^e)^3)
      ring

lemma scales_ok {h k j C : ℕ}
    (c0 : 0 < C) (big : 150 ≤ h) (small : C ≤ h)
    (kh : 3*k ≤ h) (jh : j ≤ 96*h) :
    let K := C*2^140*2^(32*h-k-j/12)
    0 < K ∧ 16*K ≤ 2^(96*h) ∧ min (2^h) (2^(j+1)) ∣ 16*K ∧ 16 ≤ 2^h := by
  intro K
  let t := 32*h-k-j/12
  have e : h ≤ t := by unfold t;omega
  have upper : C ≤ 2^h := small.trans ((Nat.le_succ h).trans (linear_pow h))
  refine ⟨by unfold K;positivity,?_,?_,?_⟩
  · change 2^4 * (C*2^140*2^t) ≤ _
    calc
      _ ≤ 2^4*(2^h*2^140*2^t) := by gcongr
      _ ≤ _ := by
        rw [← pow_add,← pow_add,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold t
        omega
  · have d : 2^h ∣ 16*K := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ e) _) _
    rcases le_total h (j+1) with a|a
    · rwa [min_eq_left (Nat.pow_le_pow_right (by decide) a)]
    · rw [min_eq_right (Nat.pow_le_pow_right (by decide) a)]
      exact (Nat.pow_dvd_pow _ a).trans d
  · change (2:ℕ)^4 ≤ 2^h
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Rough


namespace Rough
open Nat Finset
open scoped Classical

lemma sum_capped (W U : Finset ℕ) (R : ℕ) :
    ∑ s ∈ W, (U.filter fun x => s ∣ x ∧ (W.filter fun t => t ∣ x).card ≤ R).card ≤ R*U.card := by
  let c (x : ℕ) := (W.filter fun t => t ∣ x).card
  have one (x : ℕ) : ∑ s ∈ W, (if s ∣ x ∧ c x ≤ R then 1 else 0) ≤ R := by
    by_cases h : c x ≤ R
    · simpa only [h,and_true,sum_boole,Nat.cast_id] using
        (show ∑ s ∈ W, (if s ∣ x then 1 else 0) ≤ R by simpa [c] using h)
    · simp [h]
  have e (s : ℕ) : (U.filter fun x => s ∣ x ∧ c x ≤ R).card =
      ∑ x ∈ U, (if s ∣ x ∧ c x ≤ R then 1 else 0) := by
    rw [Finset.sum_boole,Nat.cast_id]
  change ∑ s ∈ W, (U.filter fun x => s ∣ x ∧ c x ≤ R).card ≤ _
  simp_rw [e]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, R := sum_le_sum (fun x _ => one x)
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- Merge the rough matchings for a group of similar smooth parts. -/
theorem one_bin {ι : Type*} (T : Finset ι) (s a : ι → ℕ)
    (inj : Function.Injective (fun i => s i*a i))
    {h j k C : ℕ} (big : 150 ≤ h) (c0 : 0 < C) (small : C ≤ h)
    (cap : ∀ j n : ℕ, 0 < n → n ≤ (2^(j+1))^7 → n.divisors.card ≤ C*2^(j/12+1))
    (kh : 3*k ≤ h) (pk : 2^(3*k) ≤ h) (jh : j ≤ 96*h)
    (smooth : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ s i → p ≤ 2^h)
    (rough : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ a i → 2^h < p)
    (bounds : ∀ i ∈ T, 2^j ≤ s i ∧ s i ≤ 2^(j+1) ∧ 0 < a i ∧ s i*a i ≤ 2^(96*h))
    (m B : ℕ) (bk : B = 16*(C*2^140*2^(32*h-k-j/12)))
    (U : Finset ℕ) (accept : ∀ i ∈ T, ∀ x ∈ Ioc m (m+B*2^(96*h)), s i*a i ∣ x → x ∈ U) :
    T.card ≤ U.card := by
  classical
  let N := 2^(96*h)
  let Y := 2^h
  let Z := 2^(j+1)
  let R := C*2^(j/12+1)
  let K := C*2^140*2^(32*h-k-j/12)
  have r0 : 0 < R := by unfold R;positivity
  have hz : 1 < Z := Nat.one_lt_two_pow (by omega)
  obtain ⟨kd,bigK,dvd,high⟩ := scales_ok c0 big small kh jh
  rw [← bk] at bigK dvd
  have width : B*N ≤ 2^(h*192) := by
    apply (Nat.mul_le_mul_right _ bigK).trans
    unfold N
    rw [← pow_add,show 96*h+96*h=h*192 by omega]
  let W := T.image s
  have smoothW (t : ℕ) (ht : t ∈ W) : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact smooth _ hi
  obtain ⟨Q,hq,bound,q⟩ := common_multiple Y Z hz
  have qdiv (t : ℕ) (ht : t ∈ W) : t ∣ Q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have d := bounds i hi
    exact q _ ((Nat.two_pow_pos j).trans_le d.1) d.2.1 (smooth i hi)
  have one (t : ℕ) (ht : t ∈ W) :
      R*(T.filter fun i => s i=t).card ≤
        (U.filter fun x => t ∣ x ∧ (W.filter fun u => u ∣ x).card ≤ R).card := by
    obtain ⟨it,hT,et⟩ := mem_image.mp ht
    have e : 2^j ≤ t ∧ t ≤ Z := by
      rw [← et];exact ⟨(bounds _ hT).1,(bounds _ hT).2.1⟩
    let J := T.filter fun i => s i=t
    let A := J.image a
    have same : A.card=J.card := by
      apply Finset.card_image_iff.mpr
      intro i hi u hu eq
      apply inj
      change s i*a i = s u*a u
      rw [(mem_filter.mp hi).2,(mem_filter.mp hu).2,eq]
    have data (b : ℕ) (hb : b ∈ A) :
        0 < b ∧ t*b ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ b → Y < p := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨mem,ei⟩ := mem_filter.mp hi
      have u := bounds i mem
      exact ⟨u.2.2.1,by rw [← ei];exact u.2.2.2,rough _ mem⟩
    have cnt := packed_size A pk jh
      (fun b hb => ⟨(data b hb).1,(Nat.mul_le_mul_right b e.1).trans (data b hb).2.1⟩)
      (fun b hb => (data b hb).2.2)
    have size := size_inequality C kh jh cnt
    have main := one_slice A W U t m N B h Z K R Q
      ((Nat.two_pow_pos j).trans_le e.1) e.2 hz r0 smoothW qdiv hq bound (cap j) data
      (by
        intro b hb x hx hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        obtain ⟨mem,ei⟩ := mem_filter.mp hi
        exact accept i mem x hx (by rwa [ei]))
      kd bk dvd high width size
    rw [same] at main
    exact main
  have total := (Finset.sum_le_sum one).trans (sum_capped W U R)
  rw [← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise
    (f:=s) (s:=T) (t:=W) (by intro i hi; exact mem_image_of_mem s hi)] at total
  exact Nat.le_of_mul_le_mul_left total r0

end Rough


namespace Rough
open Nat Finset
open scoped Classical

/-- Each power occurs twelve times. Charge one term to the difference
of two consecutive values of an integral potential. -/
lemma dyadic_sum (R t : ℕ) (bound : t ≤ 12*R) :
    ∑ j ∈ range t, 2^(R-j/12) ≤ 24*2^R := by
  let V := fun j : ℕ => (24-j%12)*2^(R-j/12)
  have step (j : ℕ) (hj : j < t) : V j = 2^(R-j/12) + V (j+1) := by
    unfold V
    by_cases h : j%12=11
    · have eq : R-j/12 = R-(j+1)/12+1 := by omega
      rw [h,show (j+1)%12=0 by omega,eq,pow_succ]
      omega
    · rw [show (j+1)/12=j/12 by omega,
        show 24-j%12=1+(24-(j+1)%12) by omega,add_mul,one_mul]
  have e : ∀ i ≤ t, ∑ j ∈ range i, 2^(R-j/12) + V i = 24*2^R := by
    intro i
    induction i with
    | zero => intro; simp [V]
    | succ i ih =>
      intro hi
      rw [sum_range_succ,Nat.add_assoc,← step i hi]
      exact ih (by omega)
  exact (Nat.le_add_right _ _).trans_eq (e t le_rfl)

lemma cost_bound {C h k : ℕ} (big : 150 ≤ h) (kh : 3*k ≤ h) :
    let N := 2^(96*h)
    let T := 32*h-k
    let B := fun j => 16*(C*2^140*2^(T-j/12))
    1 + (∑ j ∈ range (96*h+1), B j * N) ≤ (384*C*2^140+1)*N*2^T := by
  intro N T B
  have b := dyadic_sum T (96*h+1) (by unfold T;omega)
  have e (j : ℕ) : B j*N=16*(C*2^140)*N*2^(T-j/12) := by unfold B;ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  have pos : 1 ≤ N*2^T := by unfold N;exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  apply (Nat.add_le_add pos (Nat.mul_le_mul_left _ b)).trans
  exact le_of_eq (by ring)

lemma scale_cube (h k C : ℕ) (kh : 3*k ≤ h) (cap : h ≤ 8*2^(3*k)) :
    let N := 2^(96*h)
    (C*N*2^(32*h-k))^3*h ≤ C^3*8*N^4 := by
  intro N
  have e : (2^(32*h-k))^3 * 2^(3*k) = N := by
    rw [← pow_mul,← pow_add,show (32*h-k)*3+3*k=96*h by omega]
  apply (Nat.mul_le_mul_left _ cap).trans
  exact le_of_eq (by
    calc
      _ = C^3 * 8 * N^3 * ((2^(32*h-k))^3*2^(3*k)) := by ring
      _ = _ := by rw [e];ring)

end Rough


namespace Rough
open Nat Finset
open scoped Classical

lemma join_bins {n J : ℕ} (g : Fin n → ℕ) (H : ℕ → ℕ)
    (labels : ∀ i, g i < J)
    (groups : ∀ j < J, ∀ T : Finset (Fin n), (∀ i ∈ T, g i=j) →
      ∀ m : ℕ, ∀ U : Finset ℕ,
        (∀ i ∈ T, ∀ x ∈ Ioc m (m+H j), (i.val+1) ∣ x → x ∈ U) →
          T.card ≤ U.card) (m : ℕ) :
    ∃ a : Fin n → ℕ, Function.Injective a ∧
      ∀ i : Fin n, m < a i ∧ a i < m + (1+∑ j ∈ range J, H j) ∧ (i.val+1) ∣ a i := by
  let t (j : ℕ) := m + ∑ k ∈ range j,H k
  have monotone : Monotone t := by
    intro i j le
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono le)) _
  have succ (j : ℕ) : t (j+1) = t j+H j := by unfold t;rw [sum_range_succ,Nat.add_assoc]
  let L := fun i : Fin n => (Ioc (t (g i)) (t (g i+1))).filter fun x => i.val+1 ∣ x
  have hall (D : Finset (Fin n)) : D.card ≤ (D.biUnion L).card := by
    let U := D.biUnion L
    let V := fun j => U.filter fun x => t j < x ∧ x ≤ t (j+1)
    have one (j : ℕ) (hj : j ∈ range J) : (D.filter fun i => g i=j).card ≤ (V j).card := by
      apply groups j (mem_range.mp hj) _ (fun _ hi => (mem_filter.mp hi).2) (t j)
      intro i hi x hx dvd
      obtain ⟨mem,e⟩ := mem_filter.mp hi
      rw [← succ] at hx
      have ok : x ∈ L i := by unfold L;rw [e];exact mem_filter.mpr ⟨hx,dvd⟩
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem,ok⟩,mem_Ioc.mp hx⟩
    have single (x : ℕ) :
        (∑ j ∈ range J, if t j < x ∧ x ≤ t (j+1) then 1 else 0) ≤ 1 := by
      rw [sum_boole,Nat.cast_id]
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · have := monotone (show i+1 ≤ j by omega)
        omega
      · have := monotone (show j+1 ≤ i by omega)
        omega
    have e (j : ℕ) : (V j).card = ∑ x ∈ U, if t j < x ∧ x ≤ t (j+1) then 1 else 0 :=
      by rw [sum_boole,Nat.cast_id]
    rw [card_eq_sum_card_fiberwise (s:=D) (t:=range J) (f:=g)
      (by intro i _; exact mem_range.mpr (labels i))]
    apply (sum_le_sum one).trans
    simp_rw [e]
    rw [sum_comm]
    exact (sum_le_sum (s:=U) fun x _ => single x).trans (by simp [U])
  obtain ⟨a,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨a,inj,?_⟩
  intro i
  obtain ⟨hx,dvd⟩ := mem_filter.mp (mem i)
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
  have low : m ≤ t (g i) := Nat.le_add_right _ _
  have high : t (g i+1) ≤ t J := monotone (labels i)
  have last : t J < m + (1+∑ j ∈ range J,H j) := by unfold t;omega
  exact ⟨low.trans_lt lo,hi.trans_lt (high.trans_lt last),dvd⟩

/-- Smooth/rough factorization, adapted from firecake in
reductions/Erdos711.erdos_711.parts.i.R1.lean. -/
lemma factor_pair (y d : ℕ) (pos : 0 < d) :
    ∃ s a : ℕ, 0 < s ∧ 0 < a ∧ d=s*a ∧
      (∀ p : ℕ, p.Prime → p ∣ s → p ≤ y) ∧
      (∀ p : ℕ, p.Prime → p ∣ a → y < p) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hr : ∀ p : ℕ, p.Prime → p ∣ d → y < p
    · exact ⟨1,d,by decide,pos,by simp,fun _ hp h => (hp.not_dvd_one h).elim,hr⟩
    push Not at hr
    obtain ⟨p,hp,⟨b,rfl⟩,small⟩ := hr
    have bp : 0 < b := Nat.pos_of_mul_pos_left pos
    have lt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt bp
    obtain ⟨s,a,sp,ap,e,f,g⟩ := ih b lt bp
    refine ⟨p*s,a,Nat.mul_pos hp.pos sp,ap,by rw [e,mul_assoc],?_,g⟩
    intro q pr dvd
    rcases pr.dvd_mul.mp dvd with pq|qs
    · rwa [(Nat.prime_dvd_prime_iff_eq pr hp).mp pq]
    · exact f q pr qs

/-- A matching at every sufficiently large dyadic scale. -/
theorem dyadic {C h k n : ℕ} (big : 150 ≤ h) (c0 : 0 < C) (small : C ≤ h)
    (cap : ∀ j u : ℕ, 0 < u → u ≤ (2^(j+1))^7 → u.divisors.card ≤ C*2^(j/12+1))
    (kh : 3*k ≤ h) (pk : 2^(3*k) ≤ h) (size : n ≤ 2^(96*h)) (m : ℕ) :
    ∃ L : ℕ, (∃ x : Fin n → ℕ, Function.Injective x ∧
      ∀ i : Fin n, m < x i ∧ x i < m+L ∧ (i.val+1) ∣ x i) ∧
      L ≤ (384*C*2^140+1)*2^(96*h)*2^(32*h-k) := by
  let N := 2^(96*h)
  let J := 96*h+1
  let B := fun j => 16*(C*2^140*2^(32*h-k-j/12))
  let H := fun j => B j*N
  choose s a spec using fun i : Fin n => factor_pair (2^h) (i.val+1) (by omega)
  let g := fun i => Nat.log 2 (s i)
  have inj : Function.Injective (fun i => s i*a i) := by
    intro i j eq
    have f := (spec i).2.2.1
    have e := (spec j).2.2.1
    change s i*a i=s j*a j at eq
    exact Fin.ext (by omega)
  have upper (i : Fin n) : s i*a i ≤ N := by
    rw [← (spec i).2.2.1]
    exact i.isLt.trans_le size
  have lo (i : Fin n) : 2^(g i) ≤ s i := Nat.pow_log_le_self _ (spec i).1.ne'
  have labels (i : Fin n) : g i < J := by
    have bound := (lo i).trans ((Nat.le_mul_of_pos_right _ (spec i).2.1).trans (upper i))
    by_contra! e
    exact Nat.not_lt_of_ge bound (Nat.pow_lt_pow_of_lt (by decide) e)
  refine ⟨1+∑ j ∈ range J,H j,join_bins g H labels ?_ m,cost_bound big kh⟩
  intro j hj T mem u U accept
  apply one_bin T s a inj big c0 small cap kh pk (Nat.le_of_lt_succ hj)
    (fun i _ => (spec i).2.2.2.1) (fun i _ => (spec i).2.2.2.2) _ u (B j) rfl
  · intro i hi x hx hd
    exact accept i hi x hx (by rwa [(spec i).2.2.1])
  · intro i hi
    rw [← mem i hi]
    exact ⟨lo i,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s i)).le,(spec i).2.1,upper i⟩

end Rough


/-
For all sufficiently large n, any n moduli 1,...,n have distinct multiples
in every interval of length O(n^(4/3)/(log n)^(1/3)). The exponent and
logarithmic saving are expressed by an inequality in natural numbers.
-/
namespace Rough
open Nat Finset
open scoped Classical

lemma choose_scale (n : ℕ) (pos : 0 < n) :
    let h := Nat.log 2 n/96+1
    n ≤ 2^(96*h) ∧ 2^(96*h) ≤ 2^96*n ∧ Nat.log 2 n ≤ 96*h := by
  intro h
  have one : Nat.log 2 n + 1 ≤ 96*h := by unfold h;omega
  have two : 96*h ≤ 96+Nat.log 2 n := by unfold h;omega
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) one),?_,by omega⟩
  apply (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) two).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pos.ne')

theorem all_moduli :
    ∃ C N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∃ L : ℕ,
      (∃ x : Fin n → ℕ, Function.Injective x ∧
        ∀ i : Fin n, m < x i ∧ x i < m+L ∧ (i.val+1) ∣ x i) ∧
      L^3 * Nat.log 2 n ≤ C*n^4 := by
  obtain ⟨c,c0,cap⟩ := overlap_constant
  let A := 384*c*2^140+1
  refine ⟨96*(A^3*8)*(2^96)^4,2^(96*(150+c)),?_⟩
  intro n hn m
  let h := Nat.log 2 n/96+1
  have pos := (Nat.two_pow_pos _).trans_le hn
  obtain ⟨size,up,logle⟩ := choose_scale n pos
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have big : 150 ≤ h := by unfold h;omega
  have small : c ≤ h := by unfold h;omega
  obtain ⟨kh,pk,high⟩ := log_scale (show 0<h by omega)
  let k := Nat.log 2 h/3
  obtain ⟨L,matchL,bound⟩ := dyadic big c0 small cap kh pk size m
  refine ⟨L,matchL,?_⟩
  have cube : L^3*h ≤ A^3*8*(2^(96*h))^4 :=
    (Nat.mul_le_mul_right h (Nat.pow_le_pow_left bound 3)).trans (scale_cube h k A kh high)
  calc
    _ ≤ L^3*(96*h) := Nat.mul_le_mul_left _ logle
    _ = 96*(L^3*h) := by ring
    _ ≤ 96*(A^3*8*(2^(96*h))^4) := Nat.mul_le_mul_left _ cube
    _ ≤ 96*(A^3*8*(2^96*n)^4) := by gcongr
    _ = _ := by ring

/-- Deducing the exponent j = 3 of the integer formulation, with
constant one as requested in the original problem. -/
theorem exponent_three :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∃ L : ℕ,
      (∃ x : Fin n → ℕ, Function.Injective x ∧
        ∀ i : Fin n, m < x i ∧ x i < m+L ∧ (i.val+1) ∣ x i) ∧ L^3 ≤ n^4 := by
  obtain ⟨C,N,h⟩ := all_moduli
  refine ⟨max N (2^(C+1)),?_⟩
  intro n hn m
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) b
  obtain ⟨L,ok,bound⟩ := h n a m
  exact ⟨L,ok,Nat.le_of_mul_le_mul_right
    (bound.trans (by rw [Nat.mul_comm C];exact Nat.mul_le_mul_left _ (by omega))) (by omega)⟩

end Rough

open Nat Finset Rough
open scoped Classical

theorem all_moduli_exact :
    ∃ C N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∃ L : ℕ,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L^3 * Nat.log 2 n ≤ C*n^4 :=
  Rough.all_moduli

theorem three_cases :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∃ L : ℕ,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L^j ≤ n^(j+1) := by
  intro j j0 j3
  obtain ⟨N,h⟩ := Rough.exponent_three
  refine ⟨max N 1,?_⟩
  intro n hn m
  obtain ⟨lo,hi⟩ := max_le_iff.mp hn
  obtain ⟨L,good,cube⟩ := h n lo m
  refine ⟨L,good,?_⟩
  by_contra! e
  have large := Nat.pow_lt_pow_left e (by decide : (3:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,Nat.mul_comm j 3,pow_mul L] at large
  have upper := Nat.pow_le_pow_left cube j
  rw [← pow_mul n 4 j] at upper
  exact Nat.not_lt_of_ge (upper.trans (Nat.pow_le_pow_right hi (by omega))) large
/-- Only families with more than 2^(160 h) rough prime directions.
The union contains at least half the available multiples per direction. -/
def H1 : Prop :=
  ∀ j : ℕ, 4 ≤ j → ∃ H : ℕ, ∀ h ≥ H,
    let N := 2^(96*j*h)
    let K := 2^(64*h)
    let R := 2^(2*h)
    ∀ m : ℕ, ∀ A U : Finset ℕ,
      2^(160*h) < A.card →
      (∀ a ∈ A, a.Prime ∧ 2^h < a ∧ a ≤ N) →
      U ⊆ Ioc m (m+16*K*N) →
      (∀ a ∈ A, 8*K ≤ (U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x).card) →
      2*R*A.card ≤ U.card

/-- The nonprime family, with 1 allowed, under the same density assumption. -/
def H2 : Prop :=
  ∀ j : ℕ, 4 ≤ j → ∃ H : ℕ, ∀ h ≥ H,
    let N := 2^(96*j*h)
    let K := 2^(64*h)
    let R := 2^(2*h)
    ∀ m : ℕ, ∀ A U : Finset ℕ,
      2^(160*h) < A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ N ∧ ¬ a.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p) →
      U ⊆ Ioc m (m+16*K*N) →
      (∀ a ∈ A, 8*K ≤ (U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x).card) →
      2*R*A.card ≤ U.card

lemma small_bound (h j t : ℕ) (large : 100*j+20 ≤ h) (card : t ≤ 2^(160*h)) :
    (2*2^(2*h))^3*16^2*2^(192*j)*(2^(192*j)+1)*t ≤ 16*(2^(64*h))^3 := by
  have x : 2^(192*j)+1 ≤ 2^(192*j+1) := by
    have := Nat.two_pow_pos (192*j)
    rw [pow_succ]
    omega
  calc
    _ ≤ (2^(2*h+1))^3 * (2^4)^2 * 2^(192*j) * 2^(192*j+1) * 2^(160*h) := by
      rw [pow_succ 2 (2*h),Nat.mul_comm (2^(2*h))]
      change _ ≤ (2*2^(2*h))^3*16^2*2^(192*j)*2^(192*j+1)*2^(160*h)
      gcongr
    _ ≤ 2^4*(2^(64*h))^3 := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma dense_small (j h m : ℕ) (j0 : 4 ≤ j) (large : 100*j+20 ≤ h)
    (A U : Finset ℕ)
    (card : A.card ≤ 2^(160*h))
    (data : ∀ a ∈ A, 0 < a ∧ a ≤ 2^(96*j*h) ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p)
    (sub : U ⊆ Ioc m (m+16*2^(64*h)*2^(96*j*h)))
    (supply : ∀ a ∈ A, 8*2^(64*h) ≤ (U.filter fun x => x ≤ m+16*2^(64*h)*a ∧ a ∣ x).card) :
    2*2^(2*h)*A.card ≤ U.card := by
  let K := 2^(64*h)
  let N := 2^(96*j*h)
  let S := fun a => U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x
  have width : 16*K*N ≤ 2^(h*(192*j)) := by
    change 2^4*2^(64*h)*2^(96*j*h) ≤ _
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [large,j0, Nat.zero_le j, Nat.mul_le_mul_right h j0]
  have high : 16 ≤ 2^h := by
    change (2:ℕ)^4 ≤ 2^h
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rule (a : ℕ) (ha : a ∈ A) : 0 < a ∧ ∀ t ∈ Icc 1 16, a.Coprime t :=
    ⟨(data _ ha).1,fun t ht => rough_small (data _ ha).2.2 (mem_Icc.mp ht).1
      ((mem_Icc.mp ht).2.trans high)⟩
  have shared := common_differences h (192*j) A U m (16*K*N)
    (fun _ ha => (data _ ha).2.2) sub width
  apply expansion A id U S K 16 (2^(192*j)) (16*K) m (2*2^(2*h)) (by positivity)
    (by unfold K;positivity) le_rfl rule shared _ (fun _ _ => filter_subset _ _) supply
    (small_bound h j _ large card)
  intro a _ x hx
  obtain ⟨mem,le,d⟩ := mem_filter.mp hx
  exact ⟨(mem_Ioc.mp (sub mem)).1,le,d⟩

lemma dense_large (j : ℕ) (j0 : 4 ≤ j) (p1 : H1) (p2 : H2) :
    ∃ H : ℕ, ∀ h ≥ H,
      let N := 2^(96*j*h)
      let K := 2^(64*h)
      let R := 2^(2*h)
      ∀ m : ℕ, ∀ A U : Finset ℕ,
        (∀ a ∈ A, 0 < a ∧ a ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p) →
        U ⊆ Ioc m (m+16*K*N) →
        (∀ a ∈ A, 8*K ≤ (U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x).card) →
        R*A.card ≤ U.card := by
  classical
  obtain ⟨H,pr⟩ := p1 j j0
  obtain ⟨G,other⟩ := p2 j j0
  refine ⟨max (max H G) (100*j+20),?_⟩
  intro h big N K R m A U data sub supply
  obtain ⟨both,large⟩ := max_le_iff.mp big
  obtain ⟨ge,ge'⟩ := max_le_iff.mp both
  let P := A.filter Nat.Prime
  let Q := A.filter fun a => ¬a.Prime
  have small (V : Finset ℕ) (incl : V ⊆ A) (bd : V.card ≤ 2^(160*h)) :
      2*R*V.card ≤ U.card :=
    dense_small j h m j0 large V U bd (fun a ha => data a (incl ha)) sub
      (fun a ha => supply a (incl ha))
  have pbd : 2*R*P.card ≤ U.card := by
    rcases le_or_gt P.card (2^(160*h)) with le|gt
    · exact small P (filter_subset _ _) le
    apply pr h ge m P U gt _ sub (fun a ha => supply a (mem_filter.mp ha).1)
    intro a ha
    obtain ⟨mem,hp⟩ := mem_filter.mp ha
    exact ⟨hp,(data a mem).2.2 a hp dvd_rfl,(data a mem).2.1⟩
  have qbd : 2*R*Q.card ≤ U.card := by
    rcases le_or_gt Q.card (2^(160*h)) with le|gt
    · exact small Q (filter_subset _ _) le
    apply other h ge' m Q U gt _ sub (fun a ha => supply a (mem_filter.mp ha).1)
    intro a ha
    obtain ⟨mem,np⟩ := mem_filter.mp ha
    obtain ⟨pos,le,rest⟩ := data a mem
    exact ⟨pos,le,np,rest⟩
  have eq : P.card+Q.card=A.card := card_filter_add_card_filter_not _
  rw [← eq,mul_add]
  rw [Nat.mul_assoc] at pbd qbd
  omega


lemma contracted (A W U : Finset ℕ) (s m N B h Z K R Q : ℕ)
    (s0 : 0 < s) (sz : s ≤ Z) (hz : 1 < Z)
    (smooth : ∀ t ∈ W, ∀ p : ℕ, p.Prime → p ∣ t → p ≤ 2^h)
    (qdiv : ∀ t ∈ W, t ∣ Q) (hq : 0 < Q) (bound : Q ≤ Z^(min (2^h) Z))
    (cap : ∀ n : ℕ, 0 < n → n ≤ Z^7 → n.divisors.card ≤ R)
    (moduli : ∀ a ∈ A, 0 < a ∧ s*a ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p)
    (accept : ∀ a ∈ A, ∀ x ∈ Ioc m (m+B*N), s*a ∣ x → x ∈ U)
    (bk : B = 16*K) (dvd : min (2^h) Z ∣ B) 
    (rule : ∀ V : Finset ℕ, V ⊆ Ioc (m/s) (m/s+B*N) →
      (∀ a ∈ A, 8*K ≤ (V.filter fun v => v ≤ m/s+B*a ∧ a ∣ v).card) →
        R*A.card ≤ V.card) :
    R*A.card ≤ (U.filter fun x => s ∣ x ∧ (W.filter fun t => t ∣ x).card ≤ R).card := by
  let root := m/s
  let good := U.filter fun x => s ∣ x ∧ (W.filter fun t => t ∣ x).card ≤ R
  let V := (Ioc root (root+B*N)).filter fun v => s*v ∈ good
  let S := fun a => (Ioc root (root+B*a)).filter fun v => a ∣ v ∧ (v/a).gcd Q ≤ Z^6
  have vc : V.card ≤ good.card := by
    apply Finset.card_le_card_of_injOn (fun v => s*v)
    · intro v hv
      exact (mem_filter.mp hv).2
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left s0 e
  have includeS (a : ℕ) (ha : a ∈ A) : S a ⊆ V := by
    intro v hv
    obtain ⟨i,d,g⟩ := mem_filter.mp hv
    obtain ⟨lo,hi⟩ := mem_Ioc.mp i
    obtain ⟨a0,sa,ra⟩ := moduli _ ha
    have le : a ≤ N := (Nat.le_mul_of_pos_left _ s0).trans sa
    have start : m < s*v := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul s0).mp lo
    have stop : s*v ≤ m+B*N := calc
      _ ≤ s*(root+B*a) := Nat.mul_le_mul_left _ hi
      _ = s*root+B*(s*a) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_left B sa)
    have dv : s*a ∣ s*v := mul_dvd_mul_left s d
    have inU := accept _ ha _ (mem_Ioc.mpr ⟨start,stop⟩) dv
    have e : v=a*(v/a) := (Nat.mul_div_cancel' d).symm
    have pos : 0 < v/a := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt lo) d) a0
    have classes := few_classes W smooth qdiv cap s0 sz pos ra g
    rw [← e] at classes
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left B le) _)⟩,mem_filter.mpr ⟨inU,dvd_mul_right _ _,classes⟩⟩
  apply le_trans _ vc
  apply rule V (filter_subset _ _)
  intro a ha
  have e := supply_good (m:=root) (moduli a ha).1 hq hz (min_le_right _ _) bound dvd
  change B ≤ 2*(S a).card at e
  apply le_trans (show 8*K ≤ (S a).card by omega)
  apply card_le_card
  intro v hv
  obtain ⟨le,d,_⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨includeS a ha hv,(mem_Ioc.mp le).2,d⟩


lemma transfer (n h N K R : ℕ) (large : 2^h ≤ N) (size : n ≤ N)
    (r0 : 0 < R) (dvd : 2^h ∣ 16*K)
    (cap : ∀ u : ℕ, 0 < u → u ≤ N^7 → u.divisors.card ≤ R)
    (rule : ∀ m : ℕ, ∀ A U : Finset ℕ,
        (∀ a ∈ A, 0 < a ∧ a ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ a → 2^h < p) →
        U ⊆ Ioc m (m+16*K*N) →
        (∀ a ∈ A, 8*K ≤ (U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x).card) →
        R*A.card ≤ U.card)
    (hn : 1 < N) (m : ℕ) :
    ∃ x : Fin n → ℕ, Function.Injective x ∧
      ∀ i : Fin n, m < x i ∧ x i < m+(1+16*K*N) ∧ (i.val+1) ∣ x i := by
  classical
  choose s a spec using fun i : Fin n => factor_pair (2^h) (i.val+1) (by omega)
  have eq (i : Fin n) : i.val+1=s i*a i := (spec i).2.2.1
  have data (i : Fin n) : 0 < a i ∧ s i*a i ≤ N ∧
      ∀ p : ℕ, p.Prime → p ∣ a i → 2^h < p :=
    ⟨(spec i).2.1,by rw [← eq];exact i.isLt.trans_le size,(spec i).2.2.2.2⟩
  have upper (i : Fin n) : s i ≤ N :=
    (Nat.le_mul_of_pos_right _ (data i).1).trans (data i).2.1
  obtain ⟨Q,hq,bound,q⟩ := common_multiple (2^h) N hn
  let L (i : Fin n) := (Ioc m (m+16*K*N)).filter fun x => i.val+1 ∣ x
  have hall (T : Finset (Fin n)) : T.card ≤ (T.biUnion L).card := by
    let W := T.image s
    let U := T.biUnion L
    have smooth (t : ℕ) (ht : t ∈ W) : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ 2^h := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact (spec i).2.2.2.1
    have qdiv (t : ℕ) (ht : t ∈ W) : t ∣ Q := by
      obtain ⟨i,mem,rfl⟩ := mem_image.mp ht
      exact q _ (spec i).1 (upper i) (spec i).2.2.2.1
    have one (t : ℕ) (ht : t ∈ W) :
        R*(T.filter fun i => s i=t).card ≤
          (U.filter fun x => t ∣ x ∧ (W.filter fun u => u ∣ x).card ≤ R).card := by
      obtain ⟨i0,hi0,et⟩ := mem_image.mp ht
      let J := T.filter fun i => s i=t
      let A := J.image a
      have same : A.card=J.card := by
        apply Finset.card_image_iff.mpr
        intro i hi u hu ae
        have d := eq i
        rw [(mem_filter.mp hi).2,ae,← (mem_filter.mp hu).2,← eq] at d
        exact Fin.ext (by omega)
      have info (b : ℕ) (hb : b ∈ A) :
          0 < b ∧ t*b ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ b → 2^h < p := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        rw [← (mem_filter.mp hi).2];exact data i
      have pos : 0 < t := by rw [← et]; exact (spec i0).1
      change R*J.card ≤ _
      rw [← same]
      apply contracted A W U t m N (16*K) h N K R Q pos (by rw [← et];exact upper i0)
        hn smooth qdiv hq bound cap info _ rfl (by rwa [min_eq_left large])
      · intro V sub good
        exact rule _ A V (fun b hb => ⟨(info b hb).1,
          (Nat.le_mul_of_pos_left _ pos).trans (info b hb).2.1,(info b hb).2.2⟩) sub good
      · intro b hb x hx hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        obtain ⟨mem,ei⟩ := mem_filter.mp hi
        exact mem_biUnion.mpr ⟨i,mem,mem_filter.mpr ⟨hx,by rwa [eq,ei]⟩⟩
    have total := (sum_le_sum one).trans (sum_capped W U R)
    rw [← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise
      (f:=s) (s:=T) (t:=W) (by intro i hi; exact mem_image_of_mem s hi)] at total
    exact Nat.le_of_mul_le_mul_left total r0
  obtain ⟨x,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨x,inj,?_⟩
  intro i
  obtain ⟨hx,d⟩ := mem_filter.mp (mem i)
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
  exact ⟨lo,by omega,d⟩


lemma tail_length {n j h : ℕ} (j0 : 4 ≤ j) (big : 100*j+20 ≤ h)
    (low : 96*j*(h-1) ≤ Nat.log 2 n) (pos : 0 < n) :
    (1+16*2^(64*h)*2^(96*j*h))^j ≤ n^(j+1) := by
  let e := 64*h+5+96*j
  have high : 2^(96*j*h) ≤ 2^(96*j)*n := by
    have sc : 96*j*h = 96*j + 96*j*(h-1) := by
      nth_rw 1 [show h=h-1+1 by omega]
      ring
    rw [sc,pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mp low)
  have ex : e*j ≤ 96*j*(h-1) := by
    have b : e ≤ 96*(h-1) := by unfold e;omega
    exact (Nat.mul_le_mul_right j b).trans_eq (by ring)
  have power := (Nat.le_log_iff_pow_le (by decide : 1<2) pos.ne').mp (ex.trans low)
  have first : 1+16*2^(64*h)*2^(96*j*h) ≤ 2^e*n := by
    calc
      _ ≤ 32*2^(64*h)*2^(96*j*h) := by
        have good : 0 < 2^(64*h)*2^(96*j*h) := by positivity
        rw [Nat.mul_assoc 16 _ _,Nat.mul_assoc 32 _ _]
        omega
      _ ≤ 32*2^(64*h)*(2^(96*j)*n) := Nat.mul_le_mul_left _ high
      _ = 2^e*n := by unfold e;rw [pow_add,pow_add];ring
  apply (Nat.pow_le_pow_left first j).trans
  rw [mul_pow,← pow_mul,pow_succ n j,Nat.mul_comm (n^j)]
  exact Nat.mul_le_mul_right _ power

lemma residual (p1 : H1) (p2 : H2) {j : ℕ} (j0 : 4 ≤ j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∃ L : ℕ,
      (∃ x : Fin n → ℕ, Function.Injective x ∧
        ∀ i : Fin n, m < x i ∧ x i < m+L ∧ (i.val+1) ∣ x i) ∧ L^j ≤ n^(j+1) := by
  have r : 0 < 672*j := by omega
  obtain ⟨C,c0,tau⟩ := divisor_power _ r
  obtain ⟨F,rule⟩ := dense_large j j0 p1 p2
  let G := max F (max C (100*j+20))
  refine ⟨2^(96*j*G),?_⟩
  intro n hn m
  have pos := (Nat.two_pow_pos _).trans_le hn
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have base : 0 < 96*j := by omega
  let h := Nat.log 2 n/(96*j)+1
  have ge : G ≤ h := by
    unfold h
    exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le base).mpr (by rwa [Nat.mul_comm G]))
  have low : 96*j*(h-1) ≤ Nat.log 2 n := by
    unfold h
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have top : Nat.log 2 n < 96*j*h := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul base).mp (Nat.lt_succ_self _)
  obtain ⟨hf,both⟩ := max_le_iff.mp ge
  obtain ⟨c,big⟩ := max_le_iff.mp both
  let N := 2^(96*j*h)
  have large : 2^h ≤ N := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ base)
  have size : n ≤ N := ((Nat.log_lt_iff_lt_pow (by decide : 1<2) pos.ne').mp top).le
  have N1 : 1 < N := by
    have h0 : 0 < h := by omega
    exact Nat.one_lt_two_pow (Nat.mul_pos base h0).ne'
  let K := 2^(64*h)
  let R := 2^(2*h)
  have cap (u : ℕ) (u0 : 0 < u) (lim : u ≤ N^7) : u.divisors.card ≤ R := by
    have cs : C ≤ 2^h := c.trans ((Nat.le_succ h).trans (linear_pow h))
    have top' : u ≤ (2^h)^(672*j) := by
      apply lim.trans
      unfold N
      rw [← pow_mul,← pow_mul,show 96*j*h*7=h*(672*j) by ring]
    have bound : u.divisors.card^(672*j) ≤ R^(672*j) := calc
      _ ≤ C^(672*j)*u := tau _ u0
      _ ≤ (2^h)^(672*j)*(2^h)^(672*j) := Nat.mul_le_mul (Nat.pow_le_pow_left cs _) top'
      _ = R^(672*j) := by
        unfold R
        rw [← mul_pow,← pow_add,show h+h=2*h by omega]
    by_contra! e
    exact Nat.not_lt_of_ge bound (Nat.pow_lt_pow_left e r.ne')
  have dvd : 2^h ∣ 16*K := dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega : h ≤ 64*h)) _
  exact ⟨1+16*K*N,transfer n h N K R large size (by unfold R;positivity)
    dvd cap (rule h hf) N1 m,tail_length j0 big low pos⟩

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  intro p1 p2 j j0
  by_cases le : j ≤ 3
  · exact three_cases j j0 le
  · exact residual p1 p2 (j:=j) (by omega)

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2
