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
namespace QuadSigns
open Finset
variable {d : ℕ}

private theorem factor (h : ¬4∣d) : ∃ m : ZMod d, 4*m=2 := by
  obtain ⟨k,j,e⟩ : ∃ k j : ℕ, 4*k=j*d+2 := by
    by_cases b : 2∣d
    · exact ⟨(d+2)/4,1,by omega⟩
    exact ⟨(d+1)/2,2,by omega⟩
  refine ⟨k,?_⟩
  simpa using congrArg (fun w : ℕ => (w:ZMod d)) e

private theorem elements {I : Type} [DecidableEq I] [NeZero d] (S : Finset I)
    (m : ZMod d) (hm : 4*m=2) (P : I → ZMod d)
    (ne : ∀ i ∈ S, 2*P i ≠ 0)
    (sqP : ∀ i, P i ^ 2 = 8*P i)
    (orth : ∀ i j, i ≠ j → P i * P j = 0) :
    2^S.card ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let U := fun i => 1-m^2*P i
  have two : m^2*8=2 := by linear_combination (2*m+1)*hm
  have sqU (i : I) : U i ^ 2=1 := by
    unfold U
    linear_combination m^4*sqP i+m^2*P i*two
  have same (i : I) : P i*U i= -(P i) := by
    unfold U
    linear_combination -(m^2*sqP i)-P i*two
  have diff (i j : I) (h : i ≠ j) : P i*U j=P i := by
    unfold U
    linear_combination -(m^2*orth i j h)
  let A := fun s : Finset I => ∏ i ∈ s, U i
  have eval (i : I) (s : Finset I) : P i*A s = if i ∈ s then -(P i) else P i := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | @insert j s hj ih =>
      have ins : A (insert j s) = U j*A s := prod_insert hj
      rw [ins,←mul_assoc]
      by_cases h : i=j
      · subst i
        rw [same,neg_mul,ih,if_neg hj,if_pos (mem_insert_self _ _)]
      rw [diff _ _ h,ih]
      simp only [mem_insert,h,false_or]
  have inj : Set.InjOn A ↑S.powerset := by
    intro s hs t ht e
    ext i
    have q : (if i ∈ s then -(P i) else P i) = if i ∈ t then -(P i) else P i := by
      rw [←eval,←eval,e]
    by_cases h : i ∈ s
    · rw [if_pos h] at q
      simp only [h,true_iff]
      by_contra n
      rw [if_neg n] at q
      apply ne _ (mem_powerset.mp hs h)
      linear_combination -q
    rw [if_neg h] at q
    simp only [h,false_iff]
    intro n
    rw [if_pos n] at q
    apply ne _ (mem_powerset.mp ht n)
    linear_combination q
  rw [←card_powerset,←card_image_of_injOn inj]
  apply card_le_card
  intro u hu
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold A
  rw [←prod_pow]
  simp [sqU]

end QuadSigns
namespace QuadSigns
open Finset
variable {d : ℕ}

private def sign (a : ZMod d) (i : Bool) := if i then a else -a
private abbrev Index := Bool × Bool × Bool
private def block (x y z : ZMod d) (i : Index) :=
  (1+sign x i.1)*(1+sign y i.2.1)*(1+sign z i.2.2)

private lemma signs {x : ZMod d} (hx : x^2=1) (i : Bool) :
    (1+sign x i)^2=2*(1+sign x i) := by
  cases i <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;> linear_combination hx

private lemma separated {x : ZMod d} (hx : x^2=1) (i j : Bool) (ne : i≠j) :
    (1+sign x i)*(1+sign x j)=0 := by
  cases i <;> cases j <;> simp_all only [sign,if_true,Bool.false_eq_true,if_false,ne_eq,
    not_true_eq_false,not_false_eq_true] <;> linear_combination -hx

private lemma count [NeZero d] {x y z m : ZMod d} (hm : 4*m=2)
    (hx : x^2=1) (hy : y^2=1) (hz : z^2=1)
    (nz : ∀ i j, 2*block x y z i=0 → 2*block x y z j=0 → i=j) :
    128 ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let P := block x y z
  let S := univ.filter (fun i => 2*P i≠0)
  have size : 7 ≤ S.card := by
    let B := univ.filter (fun i => ¬2*P i≠0)
    have one : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact nz i j (not_not.mp (mem_filter.mp hi).2) (not_not.mp (mem_filter.mp hj).2)
    have all : S.card+B.card=8 := by
      rw [show (8:ℕ)=(univ : Finset Index).card by decide]
      exact card_filter_add_card_filter_not ..
    omega
  have sqP (i : Index) : P i ^ 2 = 8*P i := by
    unfold P block
    rw [mul_pow,mul_pow,signs hx,signs hy,signs hz]
    ring
  have orth (i j : Index) (e : i≠j) : P i*P j=0 := by
    unfold P block
    rw [mul_mul_mul_comm,mul_mul_mul_comm (1+sign x i.1)]
    by_cases h : i.1=j.1
    · by_cases g : i.2.1=j.2.1
      · have u : i.2.2≠j.2.2 := fun w => e (Prod.ext h (Prod.ext g w))
        rw [separated hz _ _ u,mul_zero]
      rw [separated hy _ _ g,mul_zero,zero_mul]
    rw [separated hx _ _ h,zero_mul,zero_mul]
  have r := elements S m hm P (fun _ hi => (mem_filter.mp hi).2) sqP orth
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) size) r

end QuadSigns
namespace QuadSigns
variable {d : ℕ}

private def line (x y : ZMod d) : Prop :=
  ∀ i j, (1+sign x i)*(1+sign y j)≠0
private def side (x y z : ZMod d) : Prop :=
  ∀ i j k, (1+sign x i)*(sign y j+sign z k)≠0
private def opp (x y z : ZMod d) : Prop :=
  ∀ i j k, 1+sign x i*sign y j+sign x i*sign z k+sign y j*sign z k≠0

private lemma halfsign {x : ZMod d} (ax : ∃ t,2*t=1-x) (i : Bool) :
    ∃ t, 2*t=1+sign x i := by
  obtain ⟨t,ht⟩ := ax
  cases i
  · exact ⟨t,by simpa [sign,sub_eq_add_neg] using ht⟩
  exact ⟨1-t,by simp only [sign,if_true];linear_combination -ht⟩

private lemma flip {x : ZMod d} {i j : Bool} (ne : i≠j) : sign x j = -sign x i := by
  cases i <;> cases j <;> simp_all [sign]

private lemma unique {x y z m : ZMod d} (hm : 4*m=2)
    (ax : ∃ t,2*t=1-x) (ay : ∃ t,2*t=1-y) (az : ∃ t,2*t=1-z)
    (lxy : line x y) (lxz : line x z) (lyz : line y z)
    (fx : side x y z) (fy : side y x z) (fz : side z x y) (op : opp x y z) :
    ∀ i j, 2*block x y z i=0 → 2*block x y z j=0 → i=j := by
  have forbid (a b : ZMod d) (nz : a ≠ 0) (e : 2*b=a) (q : 4*a=0) : False := by
    have two : m^2*8=2 := by linear_combination (2*m+1)*hm
    apply nz
    linear_combination m^2*q-b*two+(4*m^2-1)*e
  have mul {a b : ZMod d} (p : ∃ t,2*t=1+a) (nz : (1+a)*b≠0) (q : 4*((1+a)*b)=0) : False := by
    obtain ⟨t,ht⟩ := p
    exact forbid _ (t*b) nz (by linear_combination b*ht) q
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ p q
  change 2*((1+sign x i)*(1+sign y j)*(1+sign z k))=0 at p
  change 2*((1+sign x u)*(1+sign y v)*(1+sign z w))=0 at q
  by_cases a : i=u
  · subst u
    by_cases b : j=v
    · subst v
      by_cases c : k=w
      · rw [c]
      rw [flip c] at q
      exfalso
      apply mul (halfsign ax i) (lxy i j)
      linear_combination p+q
    rw [flip b] at q
    exfalso
    by_cases c : k=w
    · subst w
      apply mul (halfsign ax i) (lxz i k)
      linear_combination p+q
    rw [flip c] at q
    apply mul (halfsign ax i) (fx i j k)
    linear_combination p-q
  rw [flip a] at q
  exfalso
  by_cases b : j=v
  · subst v
    by_cases c : k=w
    · subst w
      apply mul (halfsign ay j) (lyz j k)
      linear_combination p+q
    rw [flip c] at q
    apply mul (halfsign ay j) (fy j i k)
    linear_combination p-q
  rw [flip b] at q
  by_cases c : k=w
  · subst w
    apply mul (halfsign az k) (fz k i j)
    linear_combination p-q
  rw [flip c] at q
  obtain ⟨r,hr⟩ := halfsign ax i
  obtain ⟨s,hs⟩ := az
  obtain ⟨t,ht⟩ : ∃ t,2*t=1-sign z k := by
    cases k
    · exact ⟨1-s,by simp only [sign,Bool.false_eq_true,if_false];linear_combination -hs⟩
    exact ⟨s,by simp only [sign,if_true];exact hs⟩
  apply forbid _ (r*(1+sign y j)-t*(sign x i+sign y j)) (op i j k)
  · linear_combination (1+sign y j)*hr - (sign x i+sign y j)*ht
  linear_combination p+q

end QuadSigns
namespace QuadSigns
theorem many :
  ∀ (d x y z : ℕ) [NeZero d], ¬4∣d → 1<x → 1<y → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L X Y → L X Z → L Y Z →
    F X Y Z → F Y X Z → F Z X Y →
    (1-X*Y-X*Z+Y*Z≠0 ∧ 1-X*Y+X*Z-Y*Z≠0 ∧
      1+X*Y-X*Z-Y*Z≠0 ∧ 1+X*Y+X*Z+Y*Z≠0) →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card := by
  intro d x y z hd n4 lx ly lz hx hy hz
  dsimp only
  intro a b c f g h op
  obtain ⟨m,hm⟩ := factor n4
  apply count hm hx hy hz
  have asLine (u v : ZMod d)
      (w : (1+u)*(1+v)≠0 ∧ (1+u)*(1-v)≠0 ∧ (1-u)*(1+v)≠0 ∧ (1-u)*(1-v)≠0) :
      line u v := by
    intro i j
    cases i <;> cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,←sub_eq_add_neg]
    · exact w.2.2.2
    · exact w.2.2.1
    · exact w.2.1
    exact w.1
  have asSide (u v w : ZMod d)
      (q : (1+u)*(v+w)≠0 ∧ (1+u)*(v-w)≠0 ∧ (1-u)*(v+w)≠0 ∧ (1-u)*(v-w)≠0) :
      side u v w := by
    intro i j k
    cases i <;> cases j <;> cases k <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> intro e
    · apply q.2.2.1;linear_combination -e
    · apply q.2.2.2;linear_combination -e
    · apply q.2.2.2;linear_combination e
    · apply q.2.2.1;linear_combination e
    · apply q.1;linear_combination -e
    · apply q.2.1;linear_combination -e
    · apply q.2.1;linear_combination e
    · apply q.1;linear_combination e
  have o : opp (x:ZMod d) y z := by
    obtain ⟨p,q,r,s⟩ := op
    intro i j k
    cases i <;> cases j <;> cases k <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> intro e
    · apply s;linear_combination e
    · apply r;linear_combination e
    · apply q;linear_combination e
    · apply p;linear_combination e
    · apply p;linear_combination e
    · apply q;linear_combination e
    · apply r;linear_combination e
    · apply s;linear_combination e
  exact unique hm (QuadPair.half lx hx) (QuadPair.half ly hy) (QuadPair.half lz hz)
    (asLine _ _ a) (asLine _ _ b) (asLine _ _ c) (asSide _ _ _ f)
    (asSide _ _ _ g) (asSide _ _ _ h) o

end QuadSigns

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1.H2 := QuadSigns.many
