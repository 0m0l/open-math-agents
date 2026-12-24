import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Uniformity away from the center

For nonzero offsets u and v, the number of ordered pairs with projected
difference (u,−v) is A(u) B(v) + A(−u) B(−v), independent of u and v.
Comparison with (−u,−v) shows that the two antisymmetric parts have zero
product. The symmetric parts are constant by addition and cancellation.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Uniform
open OMA.S_arxiv_1804_06328 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]



omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma occupied {p : ℕ} (hp : p.Prime) (d : p ∣ N) (hs : IsPrimitive S)
    (i : ZMod p) : ∃ u : ZMod p, u≠0 ∧ 0 < (S.filter fun x => (x.val:ZMod p)-i=u).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have e : ZMod.castHom d (ZMod p) (i.val:ZMod N)=i := by rw [map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨x,hx,n⟩ := split hp d hs (x:=(i.val:ZMod N))
  rw [e,ZMod.castHom_apply,ZMod.cast_eq_val] at n
  exact ⟨_,sub_ne_zero.mpr n,card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩⟩

private lemma uniform {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (d : p*q ∣ N) (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (i : ZMod p) (j : ZMod q) (axis : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j)
    (u : ZMod p) (v : ZMod q) (hu : u≠0) (hv : v≠0) :
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    A u*B v + A (-u)*B (-v) = freq (ZMod.castHom d (ZMod (p*q))) S 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let f := fun x : ZMod N => (x.val:ZMod p)-i
  let g := fun x : ZMod N => (x.val:ZMod q)-j
  let X := fun k => S.filter fun x => f x=k
  let Y := fun l => S.filter fun x => g x=l
  let c := ZMod.castHom d (ZMod (p*q))
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr ne)
  have ex (x : ZMod N) : e (c x)=((x.val:ZMod p),(x.val:ZMod q)) := by
    conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
    rfl
  have formula (x y) : e (c (x-y))=(f x-f y,g x-g y) := by
    rw [map_sub,map_sub,ex,ex]
    ext <;> simp [f,g]
  have ax (x) (hx : x∈S) : f x=0 ∨ g x=0 := by
    simpa only [f,g,sub_eq_zero] using axis x hx
  have dis : Disjoint (X u ×ˢ Y v) (Y (-v) ×ˢ X (-u)) := by
    rw [disjoint_left]
    intro z h k
    simp only [X,Y,mem_product,mem_filter] at h k
    have H := ax z.1 h.1.1
    rw [h.1.2,k.1.2,neg_eq_zero] at H
    exact H.elim hu hv
  have pair (x y) (a : f x=0 ∨ g x=0) (b : f y=0 ∨ g y=0) :
      (f x-f y=u ∧ g x-g y= -v) ↔
      (f x=u ∧ g y=v) ∨ (g x= -v ∧ f y= -u) := by
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b,hu,hv,Ne.symm hu,Ne.symm hv,
      neg_eq_iff_eq_neg,and_comm]
  have set : ((S ×ˢ S).filter fun z => c (z.1-z.2)=e.symm (u,-v)) =
      (X u ×ˢ Y v) ∪ (Y (-v) ×ˢ X (-u)) := by
    ext z
    have iff' : c (z.1-z.2)=e.symm (u,-v) ↔
        f z.1-f z.2=u ∧ g z.1-g z.2= -v := by
      rw [← e.injective.eq_iff,formula,e.apply_symm_apply,Prod.mk.injEq]
    simp only [X,Y,mem_union,mem_product,mem_filter,iff']
    by_cases h : z.1∈S
    · by_cases k : z.2∈S
      · simp only [h,k,true_and,pair _ _ (ax _ h) (ax _ k)]
      · simp [k]
    · simp [h]
  have unit : IsUnit (u,-v) := by
    let r := Units.mk0 _ hu
    let s := Units.mk0 _ (neg_ne_zero.mpr hv)
    exact ⟨⟨(r.val,s.val),((r⁻¹).val,(s⁻¹).val),Prod.ext r.val_inv s.val_inv,Prod.ext r.inv_val s.inv_val⟩,rfl⟩
  change (X u).card*(Y v).card+(X (-u)).card*(Y (-v)).card = freq c S 1
  rw [← equal d orbit _ (unit.map e.symm)]
  change _=((S ×ˢ S).filter fun z => c (z.1-z.2)=e.symm (u,-v)).card
  rw [set,card_union_of_disjoint dis,card_product,card_product,mul_comm (Y (-v)).card]

theorem solve : ∀ (N p q : ℕ) [NeZero N], p.Prime → q.Prime → p≠q → p*q ∣ N →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
      (∀ u u', u≠0 → u'≠0 → A u+A (-u)=A u'+A (-u')) ∧
      (∀ v v', v≠0 → v'≠0 → B v+B (-v)=B v'+B (-v')) ∧
      ((∀ u u', u≠0 → u'≠0 → A u=A u') ∨ (∀ v v', v≠0 → v'≠0 → B v=B v')) := by
  intro N p q _ hp hq ne d S hs orbit i j axis A B
  obtain ⟨x,hx,ax⟩ := occupied hp (dvd_trans (dvd_mul_right p q) d) hs i
  obtain ⟨y,hy,by'⟩ := occupied hq (dvd_trans (dvd_mul_left q p) d) hs j
  change 0<A x at ax
  change 0<B y at by'
  let n := freq (ZMod.castHom d (ZMod (p*q))) S 1
  have E (u v) (hu : u≠0) (hv : v≠0) : A u*B v+A (-u)*B (-v)=n :=
    uniform hp hq ne d orbit i j axis u v hu hv
  have P (u v) (hu : u≠0) (hv : v≠0) : (A u+A (-u))*(B v+B (-v))=2*n := by
    have H := E (-u) v (neg_ne_zero.mpr hu) hv
    rw [neg_neg] at H
    linear_combination E u v hu hv + H
  have U (u u') (hu : u≠0) (hu' : u'≠0) : A u+A (-u)=A u'+A (-u') := by
    exact Nat.eq_of_mul_eq_mul_right (show 0<B y+B (-y) by omega)
      ((P u y hu hy).trans (P u' y hu' hy).symm)
  have V (v v') (hv : v≠0) (hv' : v'≠0) : B v+B (-v)=B v'+B (-v') := by
    exact Nat.eq_of_mul_eq_mul_left (show 0<A x+A (-x) by omega)
      ((P x v hx hv).trans (P x v' hx hv').symm)
  refine ⟨U,V,?_⟩
  by_cases same : ∀ u, u≠0 → A u=A (-u)
  · left
    intro u u' hu hu'
    have h := U u u' hu hu'
    have := same u hu
    have := same u' hu'
    omega
  push Not at same
  obtain ⟨u,hu,fail⟩ := same
  have even (v) (hv : v≠0) : B v=B (-v) := by
    have H := E (-u) v (neg_ne_zero.mpr hu) hv
    rw [neg_neg] at H
    have e : (A u:ℤ)*B v+(A (-u):ℤ)*B (-v)=(A (-u):ℤ)*B v+(A u:ℤ)*B (-v) := by
      exact_mod_cast (E u v hu hv).trans H.symm
    have C : ((A u:ℤ)-A (-u))*((B v:ℤ)-B (-v))=0 := by linear_combination e
    have h := (mul_eq_zero.mp C).resolve_left (sub_ne_zero.mpr (by exact_mod_cast fail))
    exact_mod_cast sub_eq_zero.mp h
  right
  intro v v' hv hv'
  have := V v v' hv hv'
  have := even v hv
  have := even v' hv'
  omega

end Uniform

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := Uniform.solve
