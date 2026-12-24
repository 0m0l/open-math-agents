import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Intersecting triples from zero unit multiplicity

Modulo the largest prime we get three distinct projected values by
lifting the multiplier two. For three such points, a repeated pair of
first coordinates must occur. Two points agreeing in the first two
coordinates force a common center for all three lines.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Axes
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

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

private lemma triple {r : ℕ} (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a,ha⟩ := non
  obtain ⟨b,hb,hb'⟩ := split hr d hs (x:=a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ):ZMod r) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := by
    rw [show f u = ↑(ZMod.unitsMap d u) from rfl,hu]
    rfl
  have v : 0 < nu S (↑u*(a-b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  obtain ⟨⟨c,e⟩,m⟩ := card_pos.mp v
  obtain ⟨m,ce⟩ := mem_filter.mp m
  obtain ⟨hc,he⟩ := mem_product.mp m
  have W : 2*(f a-f b)=f c-f e := by
    change ↑u*(a-b)=c-e at ce
    have H := congrArg f ce
    rwa [map_mul,u2,map_sub,map_sub] at H
  refine ⟨a,ha,b,hb,?_⟩
  by_contra! h
  have alt (x) (hx : x∈S) : f a=f x ∨ f b=f x := by
    by_cases w : f a=f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k|k <;> rcases alt e he with l|l <;> rw [← k,← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x=f y ∨ g x=g y ∨ h x=h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i=x ∧ g i=y) ∨ (f i=x ∧ h i=z) ∨ (g i=y ∧ h i=z) := by
  have twin : ∃ a b, f a=f b ∧ g a=g b ∧ h a ≠ h b := by
    obtain ⟨a,b,c,ab,ac,bc⟩ := tri
    obtain ⟨d,hd⟩ := nonf a
    obtain ⟨e,he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a,b,fac,gac,hab⟩ := twin
  obtain ⟨c,hc⟩ := nonf a
  obtain ⟨d,hd⟩ := nong a
  have cover (i) : f i=f a ∨ g i=g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a,g a,h c,fun i => ?_⟩
  grind

theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
  intro N p q r a b c _ hp hq hr pq qr eq S non hs orbit zero
  have dp : p ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have dr : r ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have big : 5 ≤ r := by
    have := hp.two_le
    by_contra! h
    have v : r=4 := by omega
    rw [v] at hr
    norm_num at hr
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  let h := ZMod.castHom dr (ZMod r)
  have pair (x y : ↥S) : f x=f y ∨ g x=g y ∨ h x=h y := by
    by_contra! w
    have cop {l : ℕ} (hl : l.Prime) (d : l ∣ N)
        (ne : ZMod.castHom d (ZMod l) x ≠ ZMod.castHom d (ZMod l) y) :
        (x.val-y.val).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [← map_sub,← ZMod.natCast_zmod_val (x.val-y.val),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    have hh : (x.val-y.val).val.Coprime N := (congrArg (Nat.Coprime (x.val-y.val).val) eq).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(cop hp dp w.1).pow_right _,(cop hq dq w.2.1).pow_right _⟩,(cop hr dr w.2.2).pow_right _⟩)
    have hu : IsUnit (x.val-y.val) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hh
    have nz : 0 < nu S 1 := by
      rw [← orbit hu.unit 1,mul_one,hu.unit_spec]
      exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩,rfl⟩⟩
    exact nz.ne' zero
  obtain ⟨x,hx,y,hy,z,hz,l,m,n⟩ := triple hr big dr non hs orbit
  have t := center (fun i : ↥S => f i) (fun i => g i) (fun i => h i)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hp dp hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hq dq hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    pair ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,l,m,n⟩
  obtain ⟨u,v,w,cov⟩ := t
  refine ⟨u,v,w,fun i hi => ?_⟩
  simpa only [f,g,h,ZMod.castHom_apply,ZMod.cast_eq_val] using cov ⟨i,hi⟩

end Axes

/-!
# Counts of projected differences

All unit differences in every quotient have equal multiplicity since
units lift from a quotient. Under the two-line condition, the pairs
representing units modulo the product of the two prime powers are
exactly the pairs between the two noncentral parts, in both orders.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Projected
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

private lemma divides (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let g := ZMod.castHom d (ZMod M)
    M.totient ∣ ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))).card := by
  classical
  intro g
  let D := univ.image (fun u : (ZMod M)ˣ => (u:ZMod M))
  have mem (x) : x∈D ↔ IsUnit x := by simp [D,IsUnit]
  let X := (S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))
  have size : D.card = M.totient := by
    unfold D
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  refine ⟨freq g S 1,?_⟩
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=D) (f:=fun z => g (z.1-z.2))
    (fun z hz => (mem _).mpr (mem_filter.mp hz).2), ← size, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  have h := (mem _).mp hy
  rw [← equal d orbit y h]
  unfold freq
  congr 1
  ext z
  simp only [X,mem_filter,g]
  grind

private lemma sep {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have ex (z : ZMod N) : (z.val:ZMod p)=f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,ex,ex,ex,
    map_sub,Ne,sub_eq_zero]

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p^(a+1)*q^(b+1) ∣ N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      (p^(a+1)*q^(b+1)).totient ∣
        2*(S.filter fun x => (x.val : ZMod p)≠i).card*(S.filter fun x => (x.val : ZMod q)≠j).card := by
  intro N p q a b _ hp hq d S orbit i j axis
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let M := p^(a+1)*q^(b+1)
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) d
  have dq : q ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) d
  let g := ZMod.castHom d (ZMod M)
  let A := S.filter fun x => (x.val : ZMod p)≠i
  let B := S.filter fun x => (x.val : ZMod q)≠j
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    intro z h k
    simp only [A,B,mem_product,mem_filter] at h k
    exact (axis z.1 h.1.1).elim h.1.2 k.1.2
  have crit (x y : ZMod N) : IsUnit (g (x-y)) ↔
      (x.val : ZMod p) ≠ (y.val : ZMod p) ∧ (x.val : ZMod q) ≠ (y.val : ZMod q) := by
    have e : g (x-y)=((x-y).val:ZMod M) := by rw [← map_natCast g,ZMod.natCast_zmod_val]
    rw [e,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right,
      ← sep hp dp,← sep hq dq]
    exact and_congr (Nat.coprime_pow_right_iff (by omega) _ _) (Nat.coprime_pow_right_iff (by omega) _ _)
  have D := divides d orbit
  have eq : ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))) = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext z
    simp only [A,B,mem_union,mem_product,mem_filter,crit]
    have := axis z.1
    have := axis z.2
    grind
  have size := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_product,card_product] at size
  change M.totient ∣ 2*A.card*B.card
  rw [show 2*A.card*B.card=A.card*B.card+B.card*A.card by ring,← size]
  exact D

end Projected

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

namespace CubeAxes
open OMA.S_arxiv_1804_06328

theorem solve : ∀ (N p q r e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^(e+1)*r^(f+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) ∧
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) ∧
    (U A ∨ U B) ∧ (U A ∨ U C) ∧ (U B ∨ U C) ∧
    ((p^3*r^(f+1)).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) := by
  intro N p q r e f _ hp hq hr pq pr qr eq S ne ps inv z
  have cen : ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
    rcases lt_or_gt_of_ne pq with h|h
    · exact Axes.solve N p q r 2 e f hp hq hr h qr eq S ne ps inv z
    rcases lt_or_gt_of_ne pr with u|u
    · obtain ⟨j,i,k,c⟩ := Axes.solve N q p r e 2 f hq hp hr h u
        (by rw [eq,mul_comm (p^3)]) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
    · obtain ⟨j,k,i,c⟩ := Axes.solve N q r p e f 2 hq hr hp qr u
        (by rw [eq];ring) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
  obtain ⟨i,j,k,c⟩ := cen
  have a : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j := by
    intro x hx
    specialize c x hx
    tauto
  have b : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=k := by
    intro x hx
    specialize c x hx
    tauto
  have d : ∀ x ∈ S, (x.val : ZMod q)=j ∨ (x.val : ZMod r)=k := by
    intro x hx
    specialize c x hx
    tauto
  have pqN : p*q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0))
      (dvd_pow_self _ (by omega))) _
  have prN : p^3*r^(f+1)∣N := ⟨q^(e+1),eq.trans (mul_right_comm ..)⟩
  have pr' : p*r∣N := dvd_trans (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0))
      (dvd_pow_self _ (by omega : f+1≠0))) prN
  have qrN : q*r ∣ N := by
    rw [eq,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_pow_self _ (by omega))
      (dvd_pow_self _ (by omega))) _
  obtain ⟨opp,_,ab⟩ := Uniform.solve N p q hp hq pq pqN S ps inv i j a
  exact ⟨i,j,k,c,opp,ab,(Uniform.solve N p r hp hr pr pr' S ps inv i k b).2.2,
    (Uniform.solve N q r hq hr qr.ne qrN S ps inv j k d).2.2,
    Projected.solve N p r 2 f hp hr prN S inv i k b⟩

end CubeAxes

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := CubeAxes.solve
