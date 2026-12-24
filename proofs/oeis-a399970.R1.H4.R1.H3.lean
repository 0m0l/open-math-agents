import OMAReductions.R_oeis_a399970_R1_H4_R1
import Mathlib
namespace QuadPair
variable {d x y : ℕ}
private lemma diff (lo : 1 < x) (hx : (x:ZMod d)^2=1) : d ∣ x^2-1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have le : 1 ≤ x^2 := by nlinarith
  rw [Nat.cast_sub le,Nat.cast_pow,hx,Nat.cast_one,sub_self]

private lemma oddlift (lo : 1 < x) (hx : (x:ZMod d)^2=1) (ev : 2∣d) :
    x%2=1 := by
  have z := ev.trans (diff lo hx)
  obtain ⟨k,hk⟩ := z
  have le : 1 ≤ x^2 := by nlinarith
  have e : x^2%2=1 := by omega
  rw [sq,Nat.mul_mod] at e
  have : x%2=0 ∨ x%2=1 := by omega
  rcases this with h|h
  · rw [h] at e;contradiction
  exact h

end QuadPair
namespace QuadPair
theorem half {d x : ℕ} (lo : 1 < x) (hx : (x:ZMod d)^2=1) :
    ∃ a : ZMod d, 2*a=1-x := by
  by_cases ev : 2∣d
  · have ox := oddlift lo hx ev
    obtain ⟨k,hk⟩ : ∃ k, x=2*k+1 := ⟨x/2, by omega⟩
    refine ⟨-(k:ZMod d),?_⟩
    rw [hk]
    push_cast
    ring
  obtain ⟨k,hk⟩ : ∃ k, 2*k=d+1 := ⟨(d+1)/2,by omega⟩
  have u : (2:ZMod d)*k=1 := by simpa using congrArg (fun w : ℕ => (w:ZMod d)) hk
  exact ⟨k*(1-x),by rw [←mul_assoc,u,one_mul]⟩

end QuadPair
namespace QuadCount
open Finset
variable {d : ℕ}

private def closed (S : Finset (ZMod d)) : Prop :=
  (∀ a ∈ S, a^2=1) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)

private def grow (S : Finset (ZMod d)) (u : ZMod d) :=
  S ∪ S.image (fun a => u*a)

private theorem enlarge {S : Finset (ZMod d)} {u : ZMod d}
    (c : closed S) (hu : u^2=1) (out : u ∉ S) :
    closed (grow S u) ∧ (grow S u).card = 2*S.card := by
  have inv (a : ZMod d) : u*(u*a)=a := by rw [←mul_assoc,←sq,hu,one_mul]
  have inj : Function.Injective (fun a => u*a) := by
    intro x y he
    simpa only [inv] using congrArg (fun z => u*z) he
  have disj : Disjoint S (S.image (fun a => u*a)) := by
    apply disjoint_left.mpr
    intro x hx z
    obtain ⟨a,ha,rfl⟩ := mem_image.mp z
    have := c.2 _ hx _ ha
    rw [mul_assoc,←sq,c.1 _ ha,mul_one] at this
    exact out this
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact c.1 _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [mul_pow,hu,c.1 _ hx,mul_one]
  · have mem (a) (ha : a ∈ S) : u*a ∈ grow S u := mem_union_right _ (mem_image_of_mem _ ha)
    intro a ha b hb
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp hb with t|t
      · exact mem_union_left _ (c.2 _ h _ t)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp t
      rw [mul_left_comm]
      exact mem _ (c.2 _ h _ hy)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hb with t|t
    · rw [mul_assoc]
      exact mem _ (c.2 _ hx _ t)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    rw [mul_mul_mul_comm,←sq,hu,one_mul]
    exact mem_union_left _ (c.2 _ hx _ hy)
  · unfold grow
    rw [card_union_of_disjoint disj,card_image_of_injective _ inj,two_mul]

private theorem avoid {S : Finset (ZMod d)} {u v : ZMod d} (hu : u^2=1)
    (a : v ∉ S) (b : u*v ∉ S) : v ∉ grow S u := by
  intro h
  rcases mem_union.mp h with t|t
  · exact a t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  rw [←mul_assoc,←sq,hu,one_mul] at b
  exact b hx

private theorem sep {x y : ℕ} (a : 0 < x) (b : x < y) (c : x+y < d)
    (hx : (x:ZMod d)^2=1) :
    (x:ZMod d)*y ∉ ({1,-1} : Finset (ZMod d)) := by
  simp only [mem_insert,mem_singleton]
  intro h
  rcases h with h|h
  · have eq : (y:ZMod d) = x := by linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega : y < d),ZMod.val_natCast_of_lt (by omega : x < d)] at e
    omega
  · have eq : ((x+y:ℕ):ZMod d)=0 := by
      rw [Nat.cast_add]
      linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    exact (not_le_of_gt c) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp eq))

private lemma mix {x y a b : ZMod d}
    (hx : x^2=1) (hy : y^2=1)
    (ax : 2*a=1-x) (by' : 2*b=1-y) :
    ∃ u : ZMod d, u^2=1 ∧ (1+x)*u=1+x ∧ (1-x)*u=(1-x)*y := by
  let u := 1-2*a*b
  have xx : 4*a^2=4*a := by
    have e := congrArg (fun w : ZMod d => (1-w)^2) ax
    linear_combination e + hx
  have yy : 4*b^2=4*b := by
    have e := congrArg (fun w : ZMod d => (1-w)^2) by'
    linear_combination e + hy
  have uu : u^2=1 := by unfold u;linear_combination b^2*xx+a*yy
  have p : (1+x)*u=1+x := by
    unfold u
    linear_combination -((1+x)*b)*ax + b*hx
  have m : (1-x)*u=(1-x)*y := by
    have eq : (1-x)*a*2=2*(1-x) := by
      linear_combination (1-x)*ax + hx
    unfold u
    linear_combination -(b*eq) - (1-x)*by'
  exact ⟨u,uu,p,m⟩

private def halfOK (S : Finset (ZMod d)) : Prop :=
  ∀ x ∈ S, ∃ t, 2*t=1-x

private lemma halfGrow {S : Finset (ZMod d)} {x : ZMod d} (h : halfOK S)
    (e : ∃ t, 2*t=1-x) : halfOK (grow S x) := by
  intro u hu
  rcases mem_union.mp hu with a|a
  · exact h u a
  obtain ⟨v,hv,rfl⟩ := mem_image.mp a
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := h v hv
  exact ⟨i+x*j,by linear_combination hi + x*hj⟩

private lemma survives {x y F : ZMod d} (hx : x^2=1) (xx : ∃ j,2*j=1-x)
    (fx : F*(1+x)≠0 ∧ F*(1-x)≠0)
    (fy : F*(1+y)≠0 ∧ F*(1-y)≠0)
    (fxy : F*(x+y)≠0 ∧ F*(x-y)≠0) :
    ∀ a ∈ grow (grow {1,-1} x) y, F*a=F → a=1 := by
  intro a ha e
  have n : F*(-1)≠F := by
    intro w
    obtain ⟨j,hj⟩ := xx
    apply fx.2
    linear_combination -(j*w) - F*hj
  have m (v : ZMod d) (p : F*(1+v)≠0 ∧ F*(1-v)≠0) :
      F*(v*1)≠F ∧ F*(v*(-1))≠F := by
    constructor
    · intro w; apply p.2;linear_combination -w
    · intro w; apply p.1;linear_combination -w
  have i : F*(1+y*x)≠0 ∧ F*(1-y*x)≠0 := by
    constructor
    · intro w; apply fxy.1; linear_combination x*w-F*y*hx
    · intro w; apply fxy.2; linear_combination x*w+F*y*hx
  rcases mem_union.mp ha with a1|a1
  · rcases mem_union.mp a1 with a2|a2
    · simp only [mem_insert,mem_singleton] at a2
      rcases a2 with rfl|rfl
      · rfl
      exact (n e).elim
    obtain ⟨b,hb,rfl⟩ := mem_image.mp a2
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact ((m _ fx).1 e).elim
    exact ((m _ fx).2 e).elim
  obtain ⟨b,hb,rfl⟩ := mem_image.mp a1
  rcases mem_union.mp hb with a2|a2
  · simp only [mem_insert,mem_singleton] at a2
    rcases a2 with rfl|rfl
    · exact ((m _ fy).1 e).elim
    exact ((m _ fy).2 e).elim
  obtain ⟨u,hu,rfl⟩ := mem_image.mp a2
  rw [←mul_assoc y] at e
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ((m _ i).1 e).elim
  exact ((m _ i).2 e).elim

private lemma proj {S : Finset (ZMod d)} {F : ZMod d} (c : closed S)
    (a : ∀ t ∈ S, F*t=F → t=1) : Set.InjOn (fun t => F*t) ↑S := by
  intro x hx y hy e
  change F*x=F*y at e
  have t : x*y=1 := a _ (c.2 x hx y hy) (by linear_combination y*e + F*(c.1 y hy))
  linear_combination y*(c.1 x hx) - x*t

private theorem double [NeZero d] {S : Finset (ZMod d)} {z : ZMod d} (c : closed S)
    (t : halfOK S) (hz : z^2=1) (az : ∃ k,2*k=1-z)
    :
    (S.image (fun a => (1+z)*a)).card * (S.image (fun b => (1-z)*b)).card ≤
    ((univ.filter fun v : ZMod d => v^2=1).image (fun v => ((1+z)*v,(1-z)*v))).card := by
  let L := S.image (fun a => (1+z)*a)
  let R := S.image (fun b => (1-z)*b)
  let T := univ.filter fun v : ZMod d => v^2=1
  have sub : L ×ˢ R ⊆ T.image (fun v => ((1+z)*v,(1-z)*v)) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x,hx,ex⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := mem_image.mp hb
    change (1+z)*x=a at ex
    change (1-z)*y=b at ey
    subst a b
    obtain ⟨k,hk⟩ := az
    have xy := c.2 x hx y hy
    obtain ⟨j,hj⟩ := t _ xy
    obtain ⟨u,hu,pu,mu⟩ := mix hz (c.1 _ xy) hk hj
    refine mem_image.mpr ⟨x*u,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext ?_ ?_⟩
    · rw [mul_pow,c.1 _ hx,hu,mul_one]
    · change (1+z)*(x*u)=(1+z)*x
      linear_combination x*pu
    · change (1-z)*(x*u)=(1-z)*y
      linear_combination x*mu+(1-z)*y*(c.1 _ hx)
  rw [← card_product]
  exact card_le_card sub

end QuadCount
namespace QuadFiber
open Finset
theorem multiplicity {d z : ℕ} [NeZero d] (h4 : 4∣d) (lo : 1 < z) (hz : (z:ZMod d)^2=1) :
    2*((univ.filter fun v : ZMod d => v^2=1).image
      (fun v => ((1+(z:ZMod d))*v,(1-(z:ZMod d))*v))).card ≤
    (univ.filter fun v : ZMod d => v^2=1).card := by
  obtain ⟨k,hk⟩ := h4
  let m := 2*k
  have ed : d=2*m := by unfold m;omega
  have hd := NeZero.pos d
  have ev : 2∣d := ⟨m,ed⟩
  have odd := QuadPair.oddlift lo hz ev
  let u := (m:ZMod d)
  have ne : u ≠ 0 := by
    intro e
    have := Nat.le_of_dvd (by omega : 0 < m) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    omega
  have twice : 2*u=0 := by
    change 2*(m:ZMod d)=0
    rw [← Nat.cast_ofNat (R:=ZMod d) (n:=2),←Nat.cast_mul,←ed,ZMod.natCast_self]
  have uu : u^2=0 := by
    have t : u=2*(k:ZMod d) := by simp [u,m]
    linear_combination u*t + (k:ZMod d)*twice
  have zu : (z:ZMod d)*u=u := by
    obtain ⟨r,hr⟩ : ∃ r, z=2*r+1 := ⟨z/2,by omega⟩
    rw [hr]
    push_cast
    linear_combination (r:ZMod d)*twice
  let S := univ.filter fun v : ZMod d => v^2=1
  let F := fun v : ZMod d => ((1+(z:ZMod d))*v,(1-(z:ZMod d))*v)
  change 2*(S.image F).card ≤ S.card
  calc
    _ = ∑ _w ∈ S.image F, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ w ∈ S.image F, (S.filter fun v => F v = w).card := by
      apply sum_le_sum
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have hv' := (mem_filter.mp hv).2
      have h : v+u ∈ S := mem_filter.mpr ⟨mem_univ _, by
        linear_combination hv' + v*twice + uu⟩
      have t : F (v+u) = F v := by
        apply Prod.ext
        · change (1+(z:ZMod d))*(v+u)=(1+(z:ZMod d))*v
          linear_combination zu + twice
        · change (1-(z:ZMod d))*(v+u)=(1-(z:ZMod d))*v
          linear_combination -zu
      have sub : ({v+u,v}:Finset (ZMod d)) ⊆ S.filter fun a => F a = F v := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact mem_filter.mpr ⟨h,t⟩
        · exact mem_filter.mpr ⟨hv,rfl⟩
      simpa [ne] using card_le_card sub
    _ = S.card := by
      simpa using sum_fiberwise_of_maps_to (s:=S) (t:=S.image F) (g:=F)
        (fun v hv => mem_image_of_mem F hv) (fun _ => (1:ℕ))

end QuadFiber
namespace QuadCount
open Finset
variable {d : ℕ}
theorem many :
  ∀ (d x y z : ℕ) [NeZero d], 4∣d → 1<x → x<y → x+y<d → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L Z X → L Z Y → F Z X Y →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card := by
  intro d x y z hd d4 lo xy hi lz hx hy hz
  dsimp only
  intro px py f
  let S : Finset (ZMod d) := {1,-1}
  have c : closed S := by
    constructor
    · intro a ha
      simp only [S,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp
    intro a ha b hb
    simp only [S,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [S]
  have n : (1:ZMod d) ≠ -1 := by
    intro t
    have z : ((2:ℕ):ZMod d)=0 := by push_cast;linear_combination t
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have s : S.card=2 := by simp [S,n]
  have out (u : ℕ) (l : 1 < u) (b : 1+u < d) : (u:ZMod d) ∉ S := by
    simpa [S] using (sep (by decide : 0 < 1) l b (by simp))
  obtain ⟨cx,sx⟩ := enlarge c hx (out x lo (by omega))
  obtain ⟨cy,sy⟩ := enlarge cx hy (avoid hx (out y (by omega) (by omega))
    (sep (by omega) xy (by omega) hx))
  obtain ⟨pp,pm,mp,mm⟩ := f
  have halfx := QuadPair.half lo hx
  have halfy := QuadPair.half (lo.trans xy) hy
  have halfz := QuadPair.half lz hz
  have ok : halfOK S := by
    intro w hw
    simp only [S,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨0,by ring⟩
    exact ⟨1,by ring⟩
  have r := double cy (halfGrow (halfGrow ok halfx) halfy) hz halfz
  let L := grow (grow S (x:ZMod d)) (y:ZMod d)
  change (L.image (fun a => (1+(z:ZMod d))*a)).card *
    (L.image (fun a => (1-(z:ZMod d))*a)).card ≤ _ at r
  have size : L.card=8 := by unfold L;rw [sy,sx,s]
  have projSize (F : ZMod d) (p : (F*(1+x)≠0 ∧ F*(1-x)≠0) ∧ (F*(1+y)≠0 ∧ F*(1-y)≠0))
      (w : F*(x+y)≠0 ∧ F*(x-y)≠0) : (L.image (fun a => F*a)).card=8 := by
    exact (card_image_of_injOn (proj cy (survives hx halfx p.1 p.2 w))).trans size
  have p := fun w => projSize (1+(z:ZMod d)) w ⟨pp,pm⟩
  have m := fun w => projSize (1-(z:ZMod d)) w ⟨mp,mm⟩
  have f' := QuadFiber.multiplicity d4 lz hz
  apply le_trans _ f'
  apply le_trans _ (Nat.mul_le_mul_left 2 r)
  rw [p ⟨⟨px.1,px.2.1⟩,⟨py.1,py.2.1⟩⟩,m ⟨px.2.2,py.2.2⟩]

end QuadCount

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1.H3 := QuadCount.many
