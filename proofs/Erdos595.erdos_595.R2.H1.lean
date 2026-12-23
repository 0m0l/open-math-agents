import OMAReductions.R_Erdos595_erdos_595_R2

/- SPDX-License-Identifier: Apache-2.0
Erdős 595. Submitted by Toktatop.
Adapted from https://github.com/Toktatop/erdos-595 (review draft 1).
Toktatop directed the project. ChatGPT and Codex developed the argument and Lean proofs.
This file contains all auxiliary results used below. -/
namespace Shift595

/- These three case splits work across Lean versions with different
names for the simplification lemmas for conditional expressions. -/
theorem takeThen {c : Prop} {d : Decidable c} (hc : c)
    {α : Sort _} {t e : α} : ite c t e = t :=
  match d with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

theorem takeElse {c : Prop} {d : Decidable c} (hn : ¬ c)
    {α : Sort _} {t e : α} : ite c t e = e :=
  match d with
  | isTrue hc => absurd hc hn
  | isFalse _ => rfl

theorem takeDependentThen {c : Prop} {d : Decidable c} (hc : c)
    {α : Sort _} {t : c → α} {e : ¬ c → α} : dite c t e = t hc :=
  match d with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

/- 1. ConeFusion -/
/- Palette stabilization by two nested recursions. The hypotheses on
cone intersections and history codes depend on the cardinals. -/
namespace ConeFusion
variable {P A T S : Type}

structure Schedule (S : Type) where
  lt : S → S → Prop
  wf : WellFounded lt
  tr : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ i j, lt i j ∨ i = j ∨ lt j i

def sub (X Y : P → Prop) := ∀ p, X p → Y p

structure Closed (K : (P → Prop) → Prop) (s : Schedule S) : Prop where
  initial : ∀ B, K B → ∀ i (f : ∀ j, s.lt j i → P → Prop),
    (∀ j h, K (f j h) ∧ sub (f j h) B ∧
      ∀ k h', s.lt k j → sub (f j h) (f k h')) →
      K (fun p => B p ∧ ∀ j h, f j h p)
  final : ∀ B, K B → ∀ f : S → P → Prop,
    (∀ i, K (f i) ∧ sub (f i) B ∧ ∀ j, s.lt j i → sub (f i) (f j)) →
      K (fun p => B p ∧ ∀ j, f j p)

variable {K : (P → Prop) → Prop} {s : Schedule S} {B : P → Prop}

structure Move (P T : Type) where
  region : P → Prop
  tag : P → T

def before (B : P → Prop) {i : S}
    (prev : ∀ j, s.lt j i → Move P T) (p : P) :=
  B p ∧ ∀ j h, (prev j h).region p

/-- Play a step in the common region of all preceding moves. -/
theorem play [Nonempty T] (ck : Closed K s) (b : K B)
    (rule : ∀ i : S, (∀ j, s.lt j i → Move P T) → Move P T → Prop)
    (can : ∀ i prev, K (before (s := s) B (i := i) prev) →
      ∃ m, K m.region ∧ sub m.region (before (s := s) B prev) ∧ rule i prev m) :
    ∃ F : S → Move P T, K (fun p => B p ∧ ∀ i, (F i).region p) ∧
      ∀ i, K (F i).region ∧ sub (F i).region
        (fun p => B p ∧ ∀ j, s.lt j i → (F j).region p) ∧
        rule i (fun j _ => F j) (F i) := by
  classical
  have chooseStep : ∀ i prev, ∃ m : Move P T,
      K (before (s := s) B (i := i) prev) →
      K m.region ∧ sub m.region (before (s := s) B prev) ∧ rule i prev m := by
    intro i prev
    by_cases h : K (before (s := s) B (i := i) prev)
    · obtain ⟨m,hm⟩ := can i prev h
      exact ⟨m,fun _ => hm⟩
    · exact ⟨⟨B,fun _ => Classical.choice (inferInstance : Nonempty T)⟩,fun h' => (h h').elim⟩
  let step := fun i prev => Classical.choose (chooseStep i prev)
  let F := s.wf.fix step
  have ok : ∀ i, K (F i).region ∧ sub (F i).region
      (fun p => B p ∧ ∀ j, s.lt j i → (F j).region p) ∧
      rule i (fun j _ => F j) (F i) := by
    intro i
    induction i using s.wf.induction with
    | h i ih =>
      have valid := ck.initial B b i (fun j _ => (F j).region)
        (fun j h => ⟨(ih j h).1,fun p a => ((ih j h).2.1 p a).1,
          fun k _ l p a => ((ih j h).2.1 p a).2 k l⟩)
      have e : F i = step i (fun j _ => F j) := WellFounded.fix_eq s.wf step i
      rw [e]
      exact Classical.choose_spec (chooseStep i (fun j _ => F j)) valid
  exact ⟨F,ck.final B b (fun j => (F j).region)
    (fun i => ⟨(ok i).1,fun p a => ((ok i).2.1 p a).1,
      fun j l p a => ((ok i).2.1 p a).2 j l⟩),ok⟩

def Stable (K : (P → Prop) → Prop) (T : Type) (R : (P → Prop) → A → Prop)
    (B W : P → Prop) :=
  ∀ C, K C → sub C B → ∀ f : P → T,
    ∃ p, C p ∧ W p ∧ ∀ a, R (fun x => B x ∧ W x) a →
      R (fun x => C x ∧ W x ∧ f x = f p) a

variable {R : (P → Prop) → A → Prop} {t : Schedule T}

def Mono (R : (P → Prop) → A → Prop) :=
  ∀ {U V}, sub U V → ∀ a, R U a → R V a

/-- Process all present history codes one by one while shrinking
the same cone. A final point p certifies a loss in its own cell. -/
theorem refineAll [Nonempty T] (ck : Closed K t) (b : K B)
    (mono : Mono R) (bad : ∀ C W, K C → ¬ Stable K T R C W)
    (u : P → T) :
    ∃ C f, K C ∧ sub C B ∧ ∀ p : P, C p → ∃ a : A,
      R (fun x => B x ∧ u x = u p) a ∧
      ¬ R (fun x => C x ∧ u x = u p ∧ (f : P → T) x = f p) a := by
  classical
  let rule := fun (i : T) (prev : ∀ j, t.lt j i → Move P T) (m : Move P T) =>
    ∀ p, m.region p → u p = i → ∃ a,
      R (fun x => before (s := t) B prev x ∧ u x = i) a ∧
      ¬ R (fun x => m.region x ∧ u x = i ∧ m.tag x = m.tag p) a
  have can : ∀ i prev, K (before (s := t) B (i := i) prev) →
      ∃ m, K m.region ∧ sub m.region (before (s := t) B prev) ∧ rule i prev m := by
    intro i prev hk
    have deny := bad _ (fun x => u x = i) hk
    unfold Stable at deny
    obtain ⟨C,h⟩ := Classical.not_forall.mp deny
    obtain ⟨f,no⟩ := Classical.not_forall.mp
      (Classical.not_imp.mp (Classical.not_imp.mp h).2).2
    refine ⟨⟨C,f⟩,(Classical.not_imp.mp h).1,
      (Classical.not_imp.mp (Classical.not_imp.mp h).2).1,?_⟩
    intro p hp he
    have fail := Classical.not_forall.mp
      (fun z => no ⟨p,hp,he,z⟩)
    obtain ⟨a,ha⟩ := fail
    exact ⟨a,Classical.not_imp.mp ha⟩
  obtain ⟨F,k,ok⟩ := play ck b rule can
  refine ⟨_,fun x => (F (u x)).tag x,k,fun _ e => e.1,?_⟩
  intro p h
  obtain ⟨a,ha,miss⟩ := (ok (u p)).2.2 p (h.2 (u p)) rfl
  refine ⟨a,mono (fun x z => ⟨z.1.1,z.2⟩) a ha,fun e => miss (mono ?_ a e)⟩
  intro x z
  exact ⟨z.1.2 (u p),z.2.1,by simpa only [z.2.1] using z.2.2⟩

/-- Complete histories can be encoded in T at every proper stage.
The proof never chooses a nested branch of dense subsets. -/
theorem stabilize [Nonempty T] (ck : Closed K s) (ct : Closed K t)
    (b : K B) (inh : ∀ U, K U → ∃ p, U p) (mono : Mono R)
    (large : ¬ ∃ e : S → A, Function.Injective e)
    (code : ∀ i, ∃ E : ((j : S) → s.lt j i → T) → T, Function.Injective E) :
    ∃ C W, K C ∧ Stable K T R C W := by
  classical
  apply Classical.byContradiction
  intro no
  have bad : ∀ C W, K C → ¬ Stable K T R C W :=
    fun C W h k => no ⟨C,W,h,k⟩
  let rule := fun (i : S) (prev : ∀ j, s.lt j i → Move P T) (m : Move P T) =>
    ∀ p, m.region p → ∃ a : A,
      R (fun x => before (s := s) B prev x ∧
        ∀ j h, (prev j h).tag x = (prev j h).tag p) a ∧
      ¬ R (fun x => m.region x ∧
        (∀ j h, (prev j h).tag x = (prev j h).tag p) ∧ m.tag x = m.tag p) a
  have can : ∀ i prev, K (before (s := s) B (i := i) prev) →
      ∃ m, K m.region ∧ sub m.region (before (s := s) B prev) ∧ rule i prev m := by
    intro i prev hk
    obtain ⟨E,inj⟩ := code i
    let u : P → T := fun p => E (fun j h => (prev j h).tag p)
    obtain ⟨C,f,k,a,drop⟩ := refineAll ct hk mono bad u
    refine ⟨⟨C,f⟩,k,a,?_⟩
    intro p hp
    obtain ⟨d,r,m⟩ := drop p hp
    refine ⟨d,mono ?_ d r,fun z => m (mono ?_ d z)⟩
    · intro x z
      exact ⟨z.1,fun j h => congrFun (congrFun (inj z.2) j) h⟩
    · intro x z
      exact ⟨z.1,congrArg E (funext fun j => funext (z.2.1 j)),z.2.2⟩
  obtain ⟨F,k,ok⟩ := play ck b rule can
  obtain ⟨p,hp⟩ := inh _ k
  have loss (i : S) := (ok i).2.2 p (hp.2 i)
  let e := fun i => Classical.choose (loss i)
  have diff {i j} (ij : s.lt i j) : e i ≠ e j := by
    intro eq
    have old := (Classical.choose_spec (loss i)).2
    have new := (Classical.choose_spec (loss j)).1
    change ¬ R _ (e i) at old
    rw [eq] at old
    apply old
    refine mono ?_ _ new
    intro x z
    exact ⟨z.1.2 i ij,fun l h => z.2 l (s.tr h ij),z.2 i ij⟩
  apply large
  refine ⟨e,?_⟩
  intro i j eq
  rcases s.total i j with h | h | h
  · exact (diff h eq).elim
  · exact h
  · exact (diff h eq.symm).elim


/-- The mask version of the argument. Each possible incoming vector
indexes a step. An attempt to avoid them all leaves a final mask. -/
theorem denseClass (ck : Closed K s) (b : K B)
    (inh : ∀ U, K U → ∃ p, U p) (f : P → S) :
    ∃ C i, K C ∧ ∀ D, K D → sub D C → ∃ p, D p ∧ f p = i := by
  classical
  apply Classical.byContradiction
  intro no
  let rule := fun (i : S) (_ : ∀ j, s.lt j i → Move P Unit) (m : Move P Unit) =>
    ∀ p, m.region p → f p ≠ i
  have can : ∀ i prev, K (before (s := s) B (i := i) prev) →
      ∃ m, K m.region ∧ sub m.region (before (s := s) B prev) ∧ rule i prev m := by
    intro i prev hk
    have deny : ¬ ∀ D, K D → sub D (before (s := s) B (i := i) prev) →
        ∃ p, D p ∧ f p = i := fun h => no ⟨_,i,hk,h⟩
    obtain ⟨D,h⟩ := Classical.not_forall.mp deny
    obtain ⟨k,z⟩ := Classical.not_imp.mp h
    obtain ⟨a,y⟩ := Classical.not_imp.mp z
    exact ⟨⟨D,fun _ => ()⟩,k,a,fun p l eq => y ⟨p,l,eq⟩⟩
  obtain ⟨F,k,ok⟩ := play ck b rule can
  obtain ⟨p,hp⟩ := inh _ k
  exact (ok (f p)).2.2 p (hp.2 (f p)) rfl


end ConeFusion


/- 2. Orders -/
/-
Arbitrary well-orders and successor-sized schedules with no
library beyond Lean core and Std. A stage is built out of choices
from complements of earlier stages. The choice at a given stage
is unique, which forces comparability.
-/
namespace Foundation
open ConeFusion

namespace ChoiceOrder
variable {A : Type}

def Pick (p : A → Prop) (x : A) :=
  ∃ h : ∃ t, ¬ p t, Classical.choose h = x

theorem Pick.out {p : A → Prop} {x : A} (h : Pick p x) : ¬ p x := by
  obtain ⟨e,rfl⟩ := h
  exact Classical.choose_spec e

theorem Pick.same {p : A → Prop} {x y : A}
    (h : Pick p x) (g : Pick p y) : x = y := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := g
  rfl

inductive Stage : (A → Prop) → Prop where
  | make {p : A → Prop} (prev : ∀ x, p x → A → Prop)
      (build : ∀ x hx, Stage (prev x hx))
      (incl : ∀ x hx, sub (prev x hx) p)
      (next : ∀ x hx, Pick (prev x hx) x) : Stage p

def Ahead (p q : A → Prop) :=
  sub p q ∧ ∃ x, Pick p x ∧ q x

def Comparable (p q : A → Prop) :=
  p = q ∨ Ahead p q ∨ Ahead q p

theorem Comparable.symm {p q : A → Prop} (h : Comparable p q) : Comparable q p := by
  rcases h with e|e|e
  · exact .inl e.symm
  · exact .inr (.inr e)
  · exact .inr (.inl e)

theorem dominates {p q r : A → Prop} {x : A}
    (hp : p x) (hq : ¬ q x) (s : sub r p) (e : Pick r x)
    (h : Comparable r q) : Ahead q p := by
  rcases h with rfl|⟨_,y,t,hy⟩|⟨t,y,g,hy⟩
  · exact ⟨s,x,e,hp⟩
  · exact (hq ((t.same e) ▸ hy)).elim
  · exact ⟨fun z hz => s z (t z hz),y,g,s _ hy⟩

theorem compare {p q : A → Prop} (u : Stage p) (v : Stage q) : Comparable p q := by
  classical
  induction u generalizing q with
  | @make p prev build incl next ih =>
    induction v with
    | @make q prior history inside step jh =>
      by_cases hp : ∃ x, p x ∧ ¬ q x
      · obtain ⟨x,a,b⟩ := hp
        exact .inr (.inr (dominates a b (incl x a) (next x a)
          (ih x a (.make prior history inside step))))
      by_cases hq : ∃ x, q x ∧ ¬ p x
      · obtain ⟨x,a,b⟩ := hq
        exact .inr (.inl (dominates a b (inside x a) (step x a) (jh x a).symm))
      refine .inl (funext fun x => propext ⟨?_,?_⟩)
      · exact fun a => Classical.byContradiction fun b => hp ⟨x,a,b⟩
      · exact fun a => Classical.byContradiction fun b => hq ⟨x,a,b⟩

def Chosen (x : A) := ∃ p, Stage p ∧ Pick p x

theorem covered {p : A → Prop} (hp : Stage p) : sub p Chosen := by
  cases hp with
  | make prev build _ next =>
    exact fun x h => ⟨prev x h,build x h,next x h⟩

theorem exhaustive (x : A) : Chosen x := by
  classical
  let prev : ∀ a : A, Chosen a → A → Prop := fun _ h => Classical.choose h
  have data (a : A) (h : Chosen a) : Stage (prev a h) ∧ Pick (prev a h) a :=
    Classical.choose_spec h
  have full : Stage (Chosen (A := A)) := .make prev
    (fun a h => (data a h).1)
    (fun a h => covered (data a h).1)
    (fun a h => (data a h).2)
  apply Classical.byContradiction
  intro bad
  have miss : ∃ a : A, ¬ Chosen a := ⟨x,bad⟩
  exact Classical.choose_spec miss ⟨Chosen,full,miss,rfl⟩

def Lt (x y : A) := ∃ p, Stage p ∧ p x ∧ ¬ p y

theorem trans {x y z : A} (xy : Lt x y) (yz : Lt y z) : Lt x z := by
  obtain ⟨p,hp,a,b⟩ := xy
  obtain ⟨q,hq,c,d⟩ := yz
  rcases compare hp hq with rfl|u|u
  · exact (b c).elim
  · exact ⟨q,hq,u.1 _ a,d⟩
  · exact (b (u.1 _ c)).elim

theorem total (x y : A) : Lt x y ∨ x = y ∨ Lt y x := by
  obtain ⟨p,hp,a⟩ := exhaustive x
  obtain ⟨q,hq,b⟩ := exhaustive y
  rcases compare hp hq with rfl|⟨_,z,c,d⟩|⟨_,z,c,d⟩
  · exact .inr (.inl (a.same b))
  · exact .inl ⟨q,hq,(c.same a) ▸ d,b.out⟩
  · exact .inr (.inr ⟨p,hp,(c.same b) ▸ d,a.out⟩)

theorem earlier {p : A → Prop} {x y : A}
    (hp : Stage p) (e : Pick p x) (h : Lt y x) : p y := by
  obtain ⟨q,hq,c,d⟩ := h
  rcases compare hp hq with rfl|⟨_,z,t,u⟩|u
  · exact c
  · exact (d ((t.same e) ▸ u)).elim
  · exact u.1 y c

theorem accIn {p : A → Prop} (hp : Stage p) : ∀ x, p x → Acc Lt x := by
  induction hp with
  | make _ build _ next ih =>
    intro x h
    exact .intro _ fun y hy => ih x h y (earlier (build x h) (next x h) hy)

theorem wf (A : Type) : WellFounded (Lt (A := A)) := by
  constructor
  intro x
  obtain ⟨p,hp,e⟩ := exhaustive x
  exact .intro _ fun y h => accIn hp y (earlier hp e h)
end ChoiceOrder

noncomputable def wo (A : Type) : Schedule A where
  lt := ChoiceOrder.Lt
  wf := ChoiceOrder.wf A
  tr := ChoiceOrder.trans
  total := ChoiceOrder.total

theorem least {A : Type} (s : Schedule A) (p : A → Prop)
    (h : ∃ a, p a) : ∃ a, p a ∧ ∀ b, s.lt b a → ¬ p b := by
  classical
  obtain ⟨a,ha⟩ := h
  induction a using s.wf.induction with
  | h x ih =>
    by_cases small : ∃ b, s.lt b x ∧ p b
    · obtain ⟨b,ltx,pb⟩ := small
      exact ih b ltx pb
    · exact ⟨x,ha,fun b e hb => small ⟨b,e,hb⟩⟩

theorem diagonal (A : Type) : ¬ ∃ f : (A → Prop) → A, Function.Injective f := by
  rintro ⟨f,inj⟩
  let X : A → Prop := fun a => ∃ p, f p = a ∧ ¬ p a
  have contra : ¬ X (f X) := by
    rintro ⟨p,h,ne⟩
    exact ne (show p (f X) from by
      have eq : p = X := inj h
      rw [eq]
      exact ⟨p,h,ne⟩)
  exact contra ⟨X,rfl,contra⟩

theorem bigger (A : Type) : ∃ (B : Type) (s : Schedule B),
    (¬ ∃ f : B → A, Function.Injective f) ∧
    (∀ b, ∃ f : {x // s.lt x b} → A, Function.Injective f) := by
  classical
  let r := wo (A → Prop)
  let Bad := fun b => ¬ ∃ f : {x // r.lt x b} → A, Function.Injective f
  by_cases h : ∃ b, Bad b
  · obtain ⟨b,no,sm⟩ := least r Bad h
    let B := {x // r.lt x b}
    let s : Schedule B := {
      lt := fun x y => r.lt x.val y.val
      wf := InvImage.wf (@Subtype.val _ (fun x => r.lt x b)) r.wf
      tr := fun u v => r.tr u v
      total := fun x y => (r.total x.val y.val).imp_right
        (fun d => d.imp_left (fun e => Subtype.ext e)) }
    refine ⟨B,s,no,?_⟩
    intro a
    obtain ⟨f,inj⟩ := Classical.byContradiction (sm a.val a.property)
    refine ⟨fun x => f ⟨x.val.val,x.property⟩,?_⟩
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {w // r.lt w a.val} => z.val) (inj he)))
  · exact ⟨A → Prop,r,diagonal A,fun b => Classical.byContradiction
      fun hb => h ⟨b,hb⟩⟩

end Foundation


/- 3. MaskBits -/
/- Prescribing every hit and miss on a list of fresh coordinates in
a dense fiber of a binary assignment on a subset. The cardinal inputs are
smallness of the two domains and closure under a two-term union. -/
namespace MaskBits
variable {U J : Type}

def Box (dom bits : U → Prop) (s : U → Prop) :=
  ∀ x, dom x → (s x ↔ bits x)

def Cylinder (small : (U → Prop) → Prop) (X : (U → Prop) → Prop) :=
  ∃ dom bits, small dom ∧ X = Box dom bits

variable {small : (U → Prop) → Prop} {dom bits : U → Prop} {q : J → U}

theorem inhabited {X : (U → Prop) → Prop} (h : Cylinder small X) :
    ∃ s, X s := by
  obtain ⟨_,bits,_,rfl⟩ := h
  exact ⟨bits,fun _ _ => Iff.rfl⟩

/-- Every list entry is assigned, even when the requested value is
false. None of the already fixed positions can be overwritten. -/
theorem prescribe
    (join : ∀ a b, small a → small b → small (fun x => a x ∨ b x))
    (base : small dom) (list : small (fun x => ∃ j, q j = x))
    (fresh : ∀ j, ¬ dom (q j)) (inj : Function.Injective q)
    (bits : U → Prop) (want : J → Prop) :
    ∃ X, Cylinder small X ∧ ∀ s, X s →
      Box dom bits s ∧ ∀ j, s (q j) ↔ want j := by
  let d (x : U) := dom x ∨ ∃ j, q j = x
  let b (x : U) := (dom x ∧ bits x) ∨ ∃ j, q j = x ∧ want j
  refine ⟨Box d b,⟨d,b,join _ _ base list,rfl⟩,?_⟩
  intro s h
  constructor
  · intro x old
    rw [h x (.inl old)]
    constructor
    · rintro (⟨_,e⟩ | ⟨j,rfl,_⟩)
      · exact e
      · exact (fresh j old).elim
    · exact fun e => .inl ⟨old,e⟩
  · intro j
    rw [h (q j) (.inr ⟨j,rfl⟩)]
    constructor
    · rintro (⟨old,_⟩ | ⟨k,e,v⟩)
      · exact (fresh j old).elim
      · exact inj e ▸ v
    · exact fun v => .inr ⟨j,rfl,v⟩

theorem realize {valid : (U → Prop) → Prop}
    (dense : ∀ X, Cylinder small X → (∀ s, X s → Box dom bits s) →
      ∃ s, X s ∧ valid s)
    (join : ∀ a b, small a → small b → small (fun x => a x ∨ b x))
    (base : small dom) (list : small (fun x => ∃ j, q j = x))
    (fresh : ∀ j, ¬ dom (q j)) (inj : Function.Injective q)
    (want : J → Prop) : ∃ s, valid s ∧ ∀ j, s (q j) ↔ want j := by
  obtain ⟨X,h,inside⟩ := prescribe join base list fresh inj bits want
  obtain ⟨s,t,v⟩ := dense X h (fun s t => (inside s t).1)
  exact ⟨s,v,(inside s t).2⟩

end MaskBits


/- 4. MaskInter -/
/- Closure of assignment cylinders under nested intersections. -/
namespace MaskInter
open MaskBits ConeFusion
variable {U S J : Type} {small : (U → Prop) → Prop}

def Unions (small : (U → Prop) → Prop) (I : Type) :=
  ∀ d : I → U → Prop, (∀ i, small (d i)) → small (fun x => ∃ i, d i x)

theorem chain {X : J → (U → Prop) → Prop} (bound : Unions small J)
    (ok : ∀ i, Cylinder small (X i))
    (lin : ∀ i j, sub (X i) (X j) ∨ sub (X j) (X i)) :
    Cylinder small (fun s => ∀ i, X i s) := by
  classical
  obtain ⟨d,h⟩ := Classical.axiomOfChoice ok
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice h
  let total (x : U) := ∃ i, d i x ∧ b i x
  refine ⟨_,total,bound d (fun i => (hb i).1),?_⟩
  funext s
  apply propext
  constructor
  · intro all x hx
    have atPoint (i) (hi : d i x) : s x ↔ b i x := by
      have e := all i
      rw [(hb i).2] at e
      exact e x hi
    obtain ⟨i,hi⟩ := hx
    constructor
    · exact fun a => ⟨i,hi,(atPoint i hi).mp a⟩
    · rintro ⟨j,hj,a⟩
      exact (atPoint j hj).mpr a
  · intro all i
    rw [(hb i).2]
    intro x hi
    rw [all x ⟨i,hi⟩]
    constructor
    · rintro ⟨j,hj,a⟩
      have both : ∃ t, X i t ∧ X j t := by
        rcases lin i j with ij | ji
        · obtain ⟨t,ht⟩ := MaskBits.inhabited (ok i)
          exact ⟨t,ht,ij t ht⟩
        · obtain ⟨t,ht⟩ := MaskBits.inhabited (ok j)
          exact ⟨t,ji t ht,ht⟩
      obtain ⟨t,ti,tj⟩ := both
      rw [(hb i).2] at ti
      rw [(hb j).2] at tj
      exact (ti x hi).mp ((tj x hj).mpr a)
    · exact fun a => ⟨i,hi,a⟩

theorem withBase {B : (U → Prop) → Prop} {X : J → (U → Prop) → Prop}
    (bound : Unions small (Option J)) (base : Cylinder small B)
    (ok : ∀ i, Cylinder small (X i) ∧ sub (X i) B)
    (lin : ∀ i j, sub (X i) (X j) ∨ sub (X j) (X i)) :
    Cylinder small (fun s => B s ∧ ∀ i, X i s) := by
  let Y : Option J → (U → Prop) → Prop := fun j => Option.elim j B X
  have eq : (fun s => B s ∧ ∀ i, X i s) = (fun s => ∀ i, Y i s) := by
    funext s
    apply propext
    constructor
    · rintro ⟨a,b⟩ (_ | i)
      · exact a
      · exact b i
    · exact fun a => ⟨a none,fun i => a (some i)⟩
  rw [eq]
  apply chain bound
  · rintro (_ | i)
    · exact base
    · exact (ok i).1
  · rintro (_ | i) (_ | j)
    · exact .inl (fun _ x => x)
    · exact .inr (ok j).2
    · exact .inl (ok i).2
    · exact lin i j

theorem closed (s : Schedule S)
    (start : ∀ i, Unions small (Option {j // s.lt j i}))
    (finish : Unions small (Option S)) : Closed (Cylinder small) s := by
  constructor
  · intro B b i f h
    let X (j : {j // s.lt j i}) := f j.val j.property
    have eq : (fun p => B p ∧ ∀ j g, f j g p) = (fun p => B p ∧ ∀ j, X j p) := by
      funext p
      apply propext
      exact ⟨fun a => ⟨a.1,fun j => a.2 _ j.property⟩,
        fun a => ⟨a.1,fun j g => a.2 ⟨j,g⟩⟩⟩
    rw [eq]
    apply withBase (start i) b
    · exact fun j => ⟨(h _ j.property).1,(h _ j.property).2.1⟩
    · rintro ⟨j,hj⟩ ⟨k,hk⟩
      rcases s.total j k with jk | rfl | kj
      · exact .inr ((h k hk).2.2 _ hj jk)
      · exact .inl (fun _ x => x)
      · exact .inl ((h j hj).2.2 _ hk kj)
  · intro B b f h
    apply withBase finish b
    · exact fun j => ⟨(h j).1,(h j).2.1⟩
    · intro j k
      rcases s.total j k with jk | rfl | kj
      · exact .inr ((h k).2.2 _ jk)
      · exact .inl (fun _ x => x)
      · exact .inl ((h j).2.2 _ kj)

end MaskInter


/- 5. Rows -/
/-
For a fixed coloring of all subsets of a rectangle by its first
index type, some row realizes every possible trace in one fixed
color. In fact the color can be chosen to be the row index itself.
-/
namespace Foundation

theorem rowDiagonal {I A : Type} (tag : (A × I → Prop) → A) :
    ∃ d : A, ∀ trace : I → Prop, ∃ S, tag S = d ∧ ∀ j, S (d,j) ↔ trace j := by
  classical
  apply Classical.byContradiction
  intro no
  have fail (d : A) : ∃ t : I → Prop,
      ¬ ∃ S, tag S = d ∧ ∀ j, S (d,j) ↔ t j :=
    Classical.not_forall.mp (fun h => no ⟨d,h⟩)
  let S : A × I → Prop := fun x => Classical.choose (fail x.1) x.2
  exact Classical.choose_spec (fail (tag S)) ⟨S,rfl,fun _ => Iff.rfl⟩

theorem rows (I A : Type) :
    ∃ B : Type, ∀ tag : (B → Prop) → A, ∃ (d : A) (q : I → B),
      ∀ trace : I → Prop, ∃ S, tag S = d ∧ ∀ j, S (q j) ↔ trace j := by
  refine ⟨A × I,?_⟩
  intro tag
  obtain ⟨d,h⟩ := rowDiagonal tag
  exact ⟨d,fun j => (d,j),h⟩

end Foundation


/- 6. MaskPair -/
/- Reading one mask at a time after the incoming color tables have
been fixed. The ordered indices here already lie in the homogeneous
set. A mask records only the positions it hits on the future list. -/
namespace MaskPair
variable {I M D B : Type} [LT I]

def Bounded (B : Type) (s : I → Prop) :=
  ∃ f : I → B, ∀ u v, s u → s v → f u = f v → u = v

def Good (B : Type) (valid : I → M → Prop) (hit : I → M → I → Prop)
    (read : I → M → I → D) (i j z : I) :=
  ∃ m, valid i m ∧ Bounded B (hit i m) ∧ hit i m j ∧ hit i m z ∧
    read i m j = read i m z

variable {valid : I → M → Prop} {hit : I → M → I → Prop} {read : I → M → I → D}

/-- Prescribe the whole small tail before applying pigeonhole to the
stabilized colors read from this one mask. -/
theorem oneGood (i : I) (tail : I → Prop)
    (later : ∀ j, tail j → i < j)
    (small : Bounded B tail)
    (realize : ∀ s : I → Prop, Bounded B s → (∀ j, s j → i < j) →
      ∃ m, valid i m ∧ ∀ j, hit i m j ↔ s j)
    (pigeon : ∀ f : I → D, ∃ j z, tail j ∧ tail z ∧ j < z ∧ f j = f z) :
    ∃ j z, i < j ∧ j < z ∧ Good B valid hit read i j z := by
  obtain ⟨m,vm,trace⟩ := realize tail small later
  obtain ⟨j,z,tj,tz,jz,same⟩ := pigeon (read i m)
  refine ⟨j,z,later j tj,jz,m,vm,?_,(trace j).mpr tj,(trace z).mpr tz,same⟩
  obtain ⟨f,inj⟩ := small
  exact ⟨f,fun u v hu hv e => inj u v ((trace u).mp hu) ((trace v).mp hv) e⟩

theorem allGood {flag : Prop}
    (const : ∀ i j z, i < j → j < z → (Good B valid hit read i j z ↔ flag))
    (one : ∃ i j z, i < j ∧ j < z ∧ Good B valid hit read i j z) :
    ∀ i j z, i < j → j < z → Good B valid hit read i j z := by
  obtain ⟨i,j,z,ij,jz,g⟩ := one
  have flagged := (const _ _ _ ij jz).mp g
  exact fun a b c ab bc => (const _ _ _ ab bc).mpr flagged

/-- The extra index can be in one of three gaps to the right of i. -/
inductive Position where
  | before
  | middle
  | after

def Gap (i j z u : I) : Position → Prop
  | .before => i < u ∧ u < j
  | .middle => j < u ∧ u < z
  | .after => z < u

variable {mark : I → I → I → I → Prop} {bit : Position → Prop}

/-- A positive homogeneous bit would put a whole large gap into one
bounded support. Different positions can use different test triples. -/
theorem noBits
    (small : ∀ i j z, i < j → j < z → Bounded B (mark i j z))
    (room : ∀ p, ∃ i j z : I, i < j ∧ j < z ∧ ¬ Bounded B (fun u => Gap i j z u p))
    (const : ∀ i j z u p, i < j → j < z → Gap i j z u p →
      (mark i j z u ↔ bit p)) : ∀ p, ¬ bit p := by
  intro p yes
  obtain ⟨i,j,z,ij,jz,large⟩ := room p
  obtain ⟨f,inj⟩ := small i j z ij jz
  apply large
  exact ⟨f,fun u v hu hv eq => inj u v ((const i j z u p ij jz hu).mpr yes)
    ((const i j z v p ij jz hv).mpr yes) eq⟩

theorem exactTrace
    (tri : ∀ a b : I, a < b ∨ a = b ∨ b < a)
    (targets : ∀ i j z, i < j → j < z → mark i j z j ∧ mark i j z z)
    (off : ∀ p, ¬ bit p)
    (const : ∀ i j z u p, i < j → j < z → Gap i j z u p →
      (mark i j z u ↔ bit p))
    (i j z u : I) (ij : i < j) (jz : j < z) (iu : i < u) :
    mark i j z u ↔ u = j ∨ u = z := by
  constructor
  · intro edge
    have avoid (p) (g : Gap i j z u p) : False := off p ((const i j z u p ij jz g).mp edge)
    rcases tri u j with uj | eq | ju
    · exact (avoid .before ⟨iu,uj⟩).elim
    · exact .inl eq
    rcases tri u z with uz | eq | zu
    · exact (avoid .middle ⟨ju,uz⟩).elim
    · exact .inr eq
    · exact (avoid .after zu).elim
  · rintro (rfl | rfl)
    · exact (targets _ _ _ ij jz).1
    · exact (targets _ _ _ ij jz).2

end MaskPair


/- 7. MaskShift -/
/-
Working proof 31. Once the positions and masks have been chosen, one
position supplies an entire block of shift vertices. Incoming colors
are fixed on each block. Check the induced cone, its uniform color, and
the chromatic obstruction without assuming that representations are
unique. The last theorem uses an explicit pigeonhole hypothesis.
-/
namespace MaskShift

variable {I V D : Type}

structure Board (I V D : Type) where
  lt : I → I → Prop
  tr : ∀ {i j k}, lt i j → lt j k → lt i k
  irr : ∀ i, ¬ lt i i
  layer : V → I
  hit : V → I → Prop
  color : V → V → D
  live : V → Prop
  read : V → I → D
  stable : ∀ x y, live y → lt (layer x) (layer y) → hit x (layer y) →
    color x y = read x (layer y)

namespace Board
variable (B : Board I V D)

def Arc (x y : V) := B.lt (B.layer x) (B.layer y) ∧ B.hit x (B.layer y)
def Adj (x y : V) := B.Arc x y ∨ B.Arc y x

structure Cone where
  top : I
  apex : V
  site : I → I → V
  label : D
  head : B.layer apex = top
  chosen : B.live apex
  level : ∀ i j, B.lt i j → B.lt j top → B.layer (site i j) = i
  active : ∀ i j, B.lt i j → B.lt j top → B.live (site i j)
  support : ∀ i j, B.lt i j → B.lt j top → ∀ k, B.lt i k →
    (B.lt k top ∨ k = top) → (B.hit (site i j) k ↔ k = j ∨ k = top)
  first : ∀ i j, B.lt i j → B.lt j top → B.read (site i j) j = label
  last : ∀ i j, B.lt i j → B.lt j top → B.read (site i j) top = label

namespace Cone
variable {B} (C : B.Cone) {i j k l : I} {x y w : V}

def Valid (i j : I) := B.lt i j ∧ B.lt j C.top
def Rim (x : V) := ∃ i j, C.Valid i j ∧ C.site i j = x

theorem distinct (a : C.Valid i j) (b : C.Valid k l)
    (e : C.site i j = C.site k l) : i = k ∧ j = l := by
  have eq := (C.level _ _ a.1 a.2).symm.trans
    ((congrArg B.layer e).trans (C.level _ _ b.1 b.2))
  subst k
  have s := (C.support i j a.1 a.2 j a.1 (Or.inl a.2)).mpr (Or.inl rfl)
  rw [e] at s
  rcases (C.support i l b.1 b.2 j a.1 (Or.inl a.2)).mp s with h | h
  · exact ⟨rfl,h⟩
  · exact (B.irr _ (h ▸ a.2)).elim

theorem shift (a : C.Valid i j) (b : C.Valid k l) :
    B.Arc (C.site i j) (C.site k l) ↔ j = k := by
  unfold Arc
  rw [C.level _ _ a.1 a.2, C.level _ _ b.1 b.2]
  have kt := B.tr b.1 b.2
  constructor
  · rintro ⟨ik,e⟩
    rcases (C.support i j a.1 a.2 k ik (Or.inl kt)).mp e with h | h
    · exact h.symm
    · subst k
      exact (B.irr _ kt).elim
  · rintro rfl
    exact ⟨a.1,(C.support _ _ a.1 a.2 _ a.1 (Or.inl a.2)).mpr (Or.inl rfl)⟩

theorem induced (a : C.Valid i j) (b : C.Valid k l) :
    B.Adj (C.site i j) (C.site k l) ↔ j = k ∨ l = i :=
  or_congr (C.shift a b) (C.shift b a)

theorem spoke (a : C.Rim x) : B.Arc x C.apex ∧ B.color x C.apex = C.label := by
  obtain ⟨i,j,h,rfl⟩ := a
  have it := B.tr h.1 h.2
  have e : B.Arc (C.site i j) C.apex := by
    unfold Arc
    rw [C.level _ _ h.1 h.2, C.head]
    exact ⟨it, (C.support i j h.1 h.2 C.top it (Or.inr rfl)).mpr (Or.inr rfl)⟩
  refine ⟨e, (B.stable _ _ C.chosen e.1 e.2).trans ?_⟩
  rw [C.head]
  exact C.last i j h.1 h.2

theorem inside (a : C.Rim x) (b : C.Rim y) (e : B.Arc x y) :
    B.color x y = C.label := by
  obtain ⟨i,j,h,rfl⟩ := a
  obtain ⟨k,l,m,rfl⟩ := b
  refine (B.stable _ _ (C.active k l m.1 m.2) e.1 e.2).trans ?_
  rw [C.level _ _ m.1 m.2, ← (C.shift h m).mp e]
  exact C.first i j h.1 h.2

theorem directedFree (a : C.Rim x) (b : C.Rim y) (c : C.Rim w)
    (xy : B.Arc x y) (yw : B.Arc y w) (xw : B.Arc x w) : False := by
  obtain ⟨i,j,h,rfl⟩ := a
  obtain ⟨k,l,m,rfl⟩ := b
  obtain ⟨r,s,n,rfl⟩ := c
  have eq := ((C.shift h m).mp xy).symm.trans
    (((C.shift h n).mp xw).trans ((C.shift m n).mp yw).symm)
  have kl := m.1
  rw [eq] at kl
  exact B.irr _ kl

theorem free (a : C.Rim x) (b : C.Rim y) (c : C.Rim w)
    (xy : B.Adj x y) (yw : B.Adj y w) (xw : B.Adj x w) : False := by
  rcases xy with xy | xy <;> rcases yw with yw | yw <;> rcases xw with xw | xw
  · exact C.directedFree a b c xy yw xw
  · exact B.irr _ (B.tr (B.tr xy.1 yw.1) xw.1)
  · exact C.directedFree a c b xw yw xy
  · exact C.directedFree c a b xw xy yw
  · exact C.directedFree b a c xy xw yw
  · exact C.directedFree b c a yw xw xy
  · exact B.irr _ (B.tr (B.tr yw.1 xy.1) xw.1)
  · exact C.directedFree c b a yw xy xw

/-- Two equal sets of outgoing colors already yield a monochromatic
shift edge. For countable tags, more than continuum many indices
strictly below the apex suffice for this pigeonhole hypothesis. -/
theorem high {T : Type} (many : ∀ F : I → T → Prop,
    ∃ i j, C.Valid i j ∧ F i = F j) (tag : V → T) :
    ∃ x y, C.Rim x ∧ C.Rim y ∧ B.Arc x y ∧ tag x = tag y := by
  let F (i : I) (t : T) := ∃ j, C.Valid i j ∧ tag (C.site i j) = t
  obtain ⟨i,j,h,eq⟩ := many F
  have s : F j (tag (C.site i j)) := by
    rw [← eq]
    exact ⟨j,h,rfl⟩
  obtain ⟨k,m,e⟩ := s
  exact ⟨C.site i j, C.site j k, ⟨i,j,h,rfl⟩, ⟨j,k,m,rfl⟩, (C.shift h m).mpr rfl, e.symm⟩

end Cone
end Board
end MaskShift


/- 8. BinaryStar -/
/-
Working proof 31. The vertices are actual pairs of visible positions
and binary paths. At a first difference, only a designated star can
cross from the zero side to the one side. This module checks the
unordered four-clique exclusion and nonempty edge palettes.
-/
namespace BinaryStar

variable {I K D : Type}
abbrev Path (K : Type) := K → Bool
abbrev Vertex (I K : Type) := I × Path K

structure System (I K : Type) where
  prior : K → K → Prop
  cmp : ∀ s t, prior s t ∨ s = t ∨ prior t s
  least : ∀ Q : K → Prop, (∃ t, Q t) → ∃ t, Q t ∧ ∀ s, prior s t → ¬ Q s
  graph : I → I → Prop
  symm : ∀ {i j}, graph i j → graph j i
  irr : ∀ i, ¬ graph i i
  center : K → I
  leaf : K → I → Prop
  spoke : ∀ {s i}, leaf s i → graph i (center s)
  free : ∀ {s i j k}, leaf s i → leaf s j → leaf s k →
    graph i j → graph j k → graph i k → False

namespace System
variable (S : System I K) {a b : Vertex I K} {s t : K}

def Same (p q : Path K) (t : K) := ∀ u, S.prior u t → p u = q u

structure Cross (a b : Vertex I K) (s : K) : Prop where
  same : S.Same a.2 b.2 s
  low : a.2 s = false
  high : b.2 s = true
  tail : S.leaf s a.1
  head : b.1 = S.center s

def Arc (a b : Vertex I K) := ∃ s, S.Cross a b s
def Adj (a b : Vertex I K) := S.Arc a b ∨ S.Arc b a

theorem projects (h : S.Adj a b) : S.graph a.1 b.1 := by
  rcases h with ⟨s,e⟩ | ⟨s,e⟩
  · rw [e.head]
    exact S.spoke e.tail
  · rw [e.head]
    exact S.symm (S.spoke e.tail)

theorem change (h : S.Adj a b) : ∃ t, a.2 t ≠ b.2 t := by
  rcases h with ⟨s,e⟩ | ⟨s,e⟩
  · exact ⟨s,by rw [e.low,e.high]; decide⟩
  · exact ⟨s,by rw [e.low,e.high]; decide⟩

theorem key (h : S.Cross a b s) (p : S.Same a.2 b.2 t)
    (d : a.2 t ≠ b.2 t) : s = t := by
  rcases S.cmp s t with e | e | e
  · have eq := p s e
    rw [h.low,h.high] at eq
    contradiction
  · exact e
  · exact (d (h.same _ e)).elim

theorem identify (e : S.Adj a b) (p : S.Same a.2 b.2 t)
    (a0 : a.2 t = false) (b1 : b.2 t = true) : S.Cross a b t := by
  have d : a.2 t ≠ b.2 t := by rw [a0,b1]; decide
  rcases e with ⟨s,h⟩ | ⟨s,h⟩
  · rw [← S.key h p d]
    exact h
  · have r := S.key h (fun u e => (p u e).symm) (Ne.symm d)
    subst s
    have eq := h.low
    rw [b1] at eq
    contradiction

theorem earliest (x : Fin 4 → Vertex I K) (h : S.Adj (x 0) (x 1)) :
    ∃ t, (∀ i j, S.Same (x i).2 (x j).2 t) ∧
      (∃ i, (x i).2 t = false) ∧ ∃ j, (x j).2 t = true := by
  let Q (u : K) := ∃ i j, (x i).2 u ≠ (x j).2 u
  obtain ⟨s,e⟩ := S.change h
  obtain ⟨t,⟨i,j,d⟩,m⟩ := S.least Q ⟨s,0,1,e⟩
  refine ⟨t,?_,?_⟩
  · intro l r u p
    exact Classical.byContradiction (fun g => m u p ⟨l,r,g⟩)
  · cases f : (x i).2 t <;> cases g : (x j).2 t
    · exact (d (f.trans g.symm)).elim
    · exact ⟨⟨i,f⟩,⟨j,g⟩⟩
    · exact ⟨⟨j,g⟩,⟨i,f⟩⟩
    · exact (d (f.trans g.symm)).elim

theorem threeOthers : ∀ r : Fin 4, ∃ i j k : Fin 4,
    i ≠ r ∧ j ≠ r ∧ k ≠ r ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k := by decide

/-- Every pair of paths in a proposed clique agrees before the
first changing coordinate. Its one-side indices must all project
to the same center, so exactly three leaves remain. -/
theorem noFour (x : Fin 4 → Vertex I K)
    (clique : ∀ i j, i ≠ j → S.Adj (x i) (x j)) : False := by
  obtain ⟨t,p,⟨l,lo⟩,⟨r,hi⟩⟩ := S.earliest x (clique 0 1 (by decide))
  have right (j : Fin 4) (hj : (x j).2 t = true) : (x j).1 = S.center t := by
    have ne : l ≠ j := by
      rintro rfl
      rw [lo] at hj
      contradiction
    exact (S.identify (clique _ _ ne) (p _ _) lo hj).head
  have left (i : Fin 4) (ne : i ≠ r) : S.leaf t (x i).1 := by
    have e := clique _ _ ne
    cases h : (x i).2 t with
    | false => exact (S.identify e (p _ _) h hi).tail
    | true =>
      have bad := S.projects e
      rw [right i h,right r hi] at bad
      exact (S.irr _ bad).elim
  obtain ⟨i,j,k,a,b,c,u,v,w⟩ := threeOthers r
  exact S.free (left _ a) (left _ b) (left _ c)
    (S.projects (clique _ _ u)) (S.projects (clique _ _ v)) (S.projects (clique _ _ w))

def Palette (g : Vertex I K → Vertex I K → D) (W : Path K → Prop) (i j : I) (d : D) :=
  ∃ p q, W p ∧ W q ∧ S.Arc (i,p) (j,q) ∧ g (i,p) (j,q) = d

/-- The scheduling input supplies a coordinate in the unfixed tail,
and the density input realizes both bits after the same prefix. -/
theorem nonempty (g : Vertex I K → Vertex I K → D) (W : Path K → Prop)
    (tail : K → Prop) (i j : I)
    (schedule : ∃ t, tail t ∧ S.leaf t i ∧ j = S.center t)
    (dense : ∀ t, tail t → ∃ p q, W p ∧ W q ∧ S.Same p q t ∧
      p t = false ∧ q t = true) :
    ∃ d, S.Palette g W i j d := by
  obtain ⟨u,h,f,r⟩ := schedule
  obtain ⟨p,q,a,b,l,m,n⟩ := dense u h
  exact ⟨g (i,p) (j,q),p,q,a,b,⟨u,l,m,n,f,r⟩,rfl⟩

end System
end BinaryStar


/- 9. StarAssembly -/
/-
Combine the two transfinite recursions with actual first-difference
edges and the induced shift. The cardinal and visible-mask inputs
remain explicit. A palette may be empty. The observed spoke supplies
the member of the common palette used on the base.
-/
namespace StarAssembly
open BinaryStar ConeFusion
variable {I J K D T U : Type}

abbrev Region (K : Type) := Path K → Prop
abbrev Color (I K D : Type) := Vertex I K → Vertex I K → D

/-- Every palette table on the visible graph has a mask realization.
Only the rim and its cone must agree with the visible graph. -/
def Host (S : System I K) (J D : Type) :=
  ∀ F : I → I → D → Prop, ∃ B : MaskShift.Board J I (D → Prop),
    B.color = F ∧ ∃ C : B.Cone,
      (∀ i, C.Rim i → S.graph i C.apex) ∧
      (∀ i j, C.Rim i → C.Rim j → S.graph i j → B.Adj i j) ∧
      (∀ h : J → D → Prop, ∃ i j, C.Valid i j ∧ h i = h j)

/-- Every required star occurs beyond any fixed prefix. -/
def Scheduled (S : System I K) (P : Region K → Prop) :=
  ∀ B, P B → ∀ (w : I) (R : I → Prop), (∀ i, R i → S.graph i w) →
    (∀ i j k, R i → R j → R k → S.graph i j → S.graph j k → S.graph i k → False) →
    ∃ L H, P L ∧ sub L B ∧ P H ∧ sub H B ∧
      ∀ i, R i → ∀ p q, L p → H q → S.Arc (i,p) (w,q)

def Table (S : System I K) (g : Color I K D) (A : Region K)
    (a : I × I × D) : Prop := S.Palette g A a.1 a.2.1 a.2.2

def Triangle (S : System I K) (g : Color I K D) :=
  ∃ x y z, S.Arc x y ∧ S.Arc y z ∧ S.Arc x z ∧ g x y = g x z ∧ g y z = g x z

variable {S : System I K} {P : Region K → Prop}

theorem monotone (g : Color I K D) : Mono (Table S g) := by
  intro A B h a e
  obtain ⟨p,q,hp,hq,f,d⟩ := e
  exact ⟨p,q,h _ hp,h _ hq,f,d⟩

theorem transfer (g : Color I K D) (visible : Host S J D) (sched : Scheduled S P)
    (enc : (I → D) → T) (inj : Function.Injective enc) [Nonempty T]
    {B W : Region K} (b : P B) (ok : Stable P T (Table S g) B W) :
    Triangle S g := by
  let A (p : Path K) := B p ∧ W p
  let F := S.Palette g A
  obtain ⟨V,ve,C,sp,rim,many⟩ := visible F
  have free : ∀ i j k, C.Rim i → C.Rim j → C.Rim k →
      S.graph i j → S.graph j k → S.graph i k → False :=
    fun i j k a f h ij jk ik => C.free a f h (rim _ _ a f ij)
      (rim _ _ f h jk) (rim _ _ a h ik)
  obtain ⟨L,H,l,ls,h,hs,reach⟩ := sched B b C.apex C.Rim sp free
  obtain ⟨r,hr,wr,_⟩ := ok H h hs (fun _ => Classical.choice (inferInstance : Nonempty T))
  let z : Vertex I K := (C.apex,r)
  let f (p : Path K) (i : I) := g (i,p) z
  obtain ⟨u,hu,wu,cell⟩ := ok L l ls (fun p => enc (f p))
  obtain ⟨i,j,a,c,ij,eq⟩ := C.high many (f u)
  have same : F i j = F i C.apex := by
    rw [← ve]
    exact (C.inside a c ij).trans (C.spoke a).2.symm
  have mem : F i j (f u i) := by
    rw [same]
    exact ⟨u,r,⟨ls _ hu,wu⟩,⟨hs _ hr,wr⟩,reach _ a _ _ hu hr,rfl⟩
  obtain ⟨p,q,⟨hp,_,ep⟩,⟨hq,_,eq'⟩,base,d⟩ := cell (i,j,f u i) mem
  have left : g (i,p) z = f u i := congrFun (inj ep) i
  have right : g (j,q) z = f u i := (congrFun (inj eq') j).trans eq.symm
  exact ⟨(i,p),(j,q),z,base,reach _ c _ _ hq hr,reach _ a _ _ hp hr,
    d.trans left.symm,right.trans left.symm⟩

/-- The two schedules model the outer loss stages and the inner
history codes. No assumptions on the given colors are required. -/
theorem arrow (visible : Host S J D) (sched : Scheduled S P)
    {s : Schedule U} {t : Schedule T} [Nonempty T]
    (outer : Closed P s) (inner : Closed P t) (start : ∃ B, P B)
    (points : ∀ B, P B → ∃ p, B p)
    (large : ¬ ∃ e : U → I × I × D, Function.Injective e)
    (code : ∀ i, ∃ E : ((j : U) → s.lt j i → T) → T, Function.Injective E)
    (enc : (I → D) → T) (inj : Function.Injective enc) :
    (∀ x : Fin 4 → Vertex I K, (∀ i j, i ≠ j → S.Adj (x i) (x j)) → False) ∧
    ∀ g : Color I K D, Triangle S g := by
  refine ⟨S.noFour,?_⟩
  intro g
  obtain ⟨B,h⟩ := start
  obtain ⟨C,W,b,ok⟩ := stabilize outer inner h points (monotone (S := S) g) large code
  exact transfer g visible sched enc inj b ok

end StarAssembly


/- 10. StarCylinders -/
/-
Use the same small-domain cylinders for binary paths as for masks.
An occurrence of the required star above the old domain gives two
new cylinders by fixing the common prefix and then the splitting bit.
-/
namespace StarCylinders
open BinaryStar ConeFusion StarAssembly MaskBits MaskInter
variable {K I J D T U : Type}

def bits (p : Path K) (u : K) := p u = true
noncomputable def path (a : K → Prop) : Path K := by
  classical
  exact fun u => decide (a u)

theorem back (a : K → Prop) : bits (path a) = a := by
  classical
  funext u
  simp [bits,path]

theorem forth (p : Path K) : path (bits p) = p := by
  classical
  funext u
  cases h : p u <;> simp [bits,path,h]

def lift (X : Region K) (a : K → Prop) := X (path a)
def Cut (small : (K → Prop) → Prop) (X : Region K) := Cylinder small (lift X)
def Side (d b : K → Prop) (p : Path K) := Box d b (bits p)
variable {small : (K → Prop) → Prop} {S : System I K}

theorem side (d b : K → Prop) (h : small d) : Cut small (Side d b) := by
  refine ⟨d,b,h,?_⟩
  funext a
  unfold lift Side
  rw [back]

theorem points (X : Region K) (h : Cut small X) : ∃ p, X p := by
  obtain ⟨a,t⟩ := MaskBits.inhabited h
  exact ⟨path a,t⟩

theorem close (s : Schedule T)
    (start : ∀ i, Unions small (Option {j // s.lt j i}))
    (finish : Unions small (Option T)) : Closed (Cut small) s := by
  have cl := MaskInter.closed s start finish
  constructor
  · intro B b i f h
    refine cl.initial (lift B) b i (fun j u => lift (f j u)) ?_
    intro j u
    exact ⟨(h j u).1,fun a => (h j u).2.1 (path a),
      fun k v e a => (h j u).2.2 k v e (path a)⟩
  · intro B b f h
    refine cl.final (lift B) b (fun j => lift (f j)) ?_
    intro j
    exact ⟨(h j).1,fun a => (h j).2.1 (path a),
      fun k e a => (h j).2.2 k e (path a)⟩

def Cofinal (S : System I K) (small : (K → Prop) → Prop) :=
  ∀ d, small d → ∀ (w : I) (R : I → Prop), (∀ i, R i → S.graph i w) →
    (∀ i j k, R i → R j → R k → S.graph i j → S.graph j k → S.graph i k → False) →
    ∃ t, (∀ u, d u → S.prior u t) ∧ S.center t = w ∧ ∀ i, R i → S.leaf t i

theorem schedule (cf : Cofinal S small)
    (segment : ∀ t, small (fun u => S.prior u t ∨ u = t)) :
    Scheduled S (Cut small) := by
  intro X hx w R near free
  obtain ⟨d,b,sd,hb⟩ := hx
  obtain ⟨t,earlier,ct,leaf⟩ := cf _ sd w R near free
  have ne (u) (h : S.prior u t) : u ≠ t := by
    rintro rfl
    obtain ⟨z,e,m⟩ := S.least (fun x => x = u) ⟨u,rfl⟩
    exact m _ (e.symm ▸ h) e
  let dom (u : K) := S.prior u t ∨ u = t
  let val (a : Prop) (u : K) := (S.prior u t ∧ b u) ∨ (u = t ∧ a)
  have prior (a : Prop) (p : Path K) (v : Side dom (val a) p)
      (u : K) (l : S.prior u t) : bits p u ↔ b u := by
    rw [v u (Or.inl l)]
    exact ⟨fun h => h.elim And.right (fun e => (ne u l e.1).elim),
      fun h => Or.inl ⟨l,h⟩⟩
  have inside (a : Prop) : sub (Side dom (val a)) X := by
    intro p v
    have h : lift X (bits p) := by
      rw [hb]
      exact fun u e => prior a p v _ (earlier _ e)
    unfold lift at h
    rwa [forth] at h
  refine ⟨Side dom (val False),Side dom (val True),
    side _ _ (segment t),inside _,side _ _ (segment t),inside _,?_⟩
  intro i hi p q hp hq
  refine ⟨t,?_,?_,?_,leaf _ hi,ct.symm⟩
  · intro u e
    have a := (prior _ p hp u e).trans (prior _ q hq u e).symm
    unfold bits at a
    cases l : p u <;> cases r : q u <;> simp_all only [Bool.false_eq_true, iff_true, true_iff]
  · cases e : p t with
    | false => exact e
    | true =>
      have no := (hp t (Or.inr rfl)).mp e
      exact no.elim (fun h => (ne t h.1 rfl).elim) (fun h => h.2.elim)
  · exact (hq t (Or.inr rfl)).mpr (Or.inr ⟨rfl,True.intro⟩)

theorem result (visible : Host S J D) (cf : Cofinal S small)
    (segment : ∀ t, small (fun u => S.prior u t ∨ u = t)) (empty : small (fun _ => False))
    {s : Schedule U} {t : Schedule T} [Nonempty T]
    (startU : ∀ i, Unions small (Option {j // s.lt j i}))
    (endU : Unions small (Option U))
    (startT : ∀ i, Unions small (Option {j // t.lt j i}))
    (endT : Unions small (Option T))
    (large : ¬ ∃ e : U → I × I × D, Function.Injective e)
    (code : ∀ i, ∃ E : ((j : U) → s.lt j i → T) → T, Function.Injective E)
    (enc : (I → D) → T) (inj : Function.Injective enc) :
    (∀ x : Fin 4 → Vertex I K, (∀ i j, i ≠ j → S.Adj (x i) (x j)) → False) ∧
    ∀ g : Color I K D, Triangle S g :=
  arrow visible (schedule cf segment) (close s startU endU) (close t startT endT)
    ⟨_,side _ (fun _ => False) empty⟩ points large code enc inj

end StarCylinders


/- 11. Shared -/
namespace Foundation
open ConeFusion

abbrev Hue := Nat → Prop

def Visible (I J : Type) (E : I → I → Prop) :=
  ∀ F : I → I → Nat → Prop, ∃ B : MaskShift.Board J I (Nat → Prop),
    B.color = F ∧ ∃ C : B.Cone,
      (∀ i, C.Rim i → E i C.apex) ∧
      (∀ i j, C.Rim i → C.Rim j → E i j → B.Adj i j) ∧
      (∀ h : J → Nat → Prop, ∃ i j, C.Valid i j ∧ h i = h j)

def Arrow {V : Type} (G : V → V → Prop) :=
  (∀ ⦃i j⦄, G i j → G j i) ∧ (∀ i, ¬ G i i) ∧
  (∀ x : Fin 4 → V, (∀ i j, i ≠ j → G (x i) (x j)) → False) ∧
  ∀ g : V → V → Nat, ∃ x y z, G x y ∧ G y z ∧ G x z ∧ g x y = g x z ∧ g y z = g x z

def Layers (I V : Type) (r : Schedule I) (E : V → V → Prop) :=
  ∀ F : V → V → Hue, ∃ B : MaskShift.Board I V Hue,
    B.lt = r.lt ∧ B.color = F ∧
    (∀ x y, B.live x → B.live y → (E x y ↔ B.Adj x y)) ∧
    (∀ i (a : I → Prop), ∃ x, B.live x ∧ B.layer x = i ∧
      ∀ j, r.lt i j → (B.hit x j ↔ a j))
end Foundation


/- 12. Ramsey -/
/- An existence version of the finite-arity partition theorem for arity four.
No cardinal bound on the resulting well-order is needed for the application.
The last argument of a coloring is replaced by one fixed point at each
arity. The size of the next type is set before any coloring is given. -/

namespace Foundation
open ConeFusion

namespace Partition

variable {I J A : Type}

/-- At position i, the test may read the entire preceding sequence.
A point x is used as the last argument in all tests. We choose the least
point matching its test value and exceeding the earlier choices below x. -/
theorem uniformLast (J A : Type) (s : Schedule J) :
    ∃ (I : Type) (r : Schedule I),
      ∀ test : (i : J) → (∀ j, s.lt j i → I) → I → A,
        ∃ (f : J → I) (x : I),
          (∀ i j, s.lt i j → r.lt (f i) (f j)) ∧
          ∀ i, test i (fun j _ => f j) (f i) = test i (fun j _ => f j) x := by
  classical
  obtain ⟨I,r,large,_⟩ := bigger ((J → Prop) × (J → A))
  refine ⟨I,r,?_⟩
  intro test
  let ok (x : I) (i : J) (p : ∀ j, s.lt j i → I) (z : I) :=
    (∀ j h, r.lt (p j h) x → r.lt (p j h) z) ∧ test i p z = test i p x
  have minPoint (x : I) (i : J) (p : ∀ j, s.lt j i → I) :=
    Foundation.least r (ok x i p) ⟨x, fun _ _ lt => lt, rfl⟩
  let step := fun x i p => Classical.choose (minPoint x i p)
  let F : I → J → I := fun x => s.wf.fix (step x)
  let pre := fun x (i : J) j (_ : s.lt j i) => F x j
  have info (x : I) (i : J) :
      ok x i (pre x i) (F x i) ∧
      ∀ z, r.lt z (F x i) → ¬ ok x i (pre x i) z := by
    have e : F x i = step x i (pre x i) := WellFounded.fix_eq s.wf (step x) i
    rw [e]
    exact Classical.choose_spec (minPoint x i (pre x i))
  have stop (x : I) (i : J) (h : ¬ r.lt (F x i) x) : F x i = x := by
    rcases r.total (F x i) x with lt | eq | gt
    · exact (h lt).elim
    · exact eq
    · exact ((info x i).2 x gt ⟨fun _ _ l => l,rfl⟩).elim
  -- If two histories agree, the least-element choices agree by induction.
  let hist : I → (J → Prop) × (J → A) :=
    fun x => (fun i => r.lt (F x i) x, fun i => test i (pre x i) x)
  have same {x y : I} (h : hist x = hist y) (i : J) : F x i = F y i := by
    induction i using s.wf.induction with
    | h i ih =>
      have ep : pre x i = pre y i := funext (fun j => funext (ih j))
      have em (z : I) : ok x i (pre x i) z ↔ ok y i (pre y i) z := by
        have bit (j : J) : r.lt (F x j) x = r.lt (F y j) y :=
          congrFun (congrArg Prod.fst h) j
        have testEq : test i (pre x i) x = test i (pre y i) y :=
          congrFun (congrArg Prod.snd h) i
        unfold ok
        rw [testEq]
        refine and_congr ?_ ?_
        · constructor
          · intro a j l b
            change r.lt (F y j) z
            rw [← ih j l]
            exact a j l ((bit j).mpr b)
          · intro a j l b
            change r.lt (F x j) z
            rw [ih j l]
            exact a j l ((bit j).mp b)
        · rw [ep]
      rcases r.total (F x i) (F y i) with lt | eq | gt
      · exact ((info y i).2 _ lt ((em _).mp (info x i).1)).elim
      · exact eq
      · exact ((info x i).2 _ gt ((em _).mpr (info y i).1)).elim
  have free : ∃ x, ∀ i, r.lt (F x i) x := by
    apply Classical.byContradiction
    intro no
    apply large
    refine ⟨hist,?_⟩
    intro x y h
    obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun z => no ⟨x,z⟩)
    have bit : r.lt (F x i) x = r.lt (F y i) y := congrFun (congrArg Prod.fst h) i
    exact (stop x i hi).symm.trans ((same h i).trans (stop y i (fun e => hi (bit.mpr e))))
  obtain ⟨x,freeX⟩ := free
  exact ⟨F x,x,fun i j l => (info x j).1.1 i l (freeX i),fun i => (info x i).1.2⟩

/-- The unary case also follows directly from uniformLast. -/
theorem one (J C : Type) (s : Schedule J) :
    ∃ (I : Type) (r : Schedule I), ∀ c : I → C, ∃ (f : J → I) (d : C),
      (∀ i j, s.lt i j → r.lt (f i) (f j)) ∧ ∀ i, c (f i) = d := by
  obtain ⟨I,r,thin⟩ := uniformLast J C s
  refine ⟨I,r,?_⟩
  intro c
  obtain ⟨f,x,inc,hit⟩ := thin (fun _ _ z => c z)
  exact ⟨f,c x,inc,hit⟩

theorem two (J C : Type) (s : Schedule J) [Nonempty C] :
    ∃ (I : Type) (r : Schedule I), ∀ c : I → I → C, ∃ (f : J → I) (d : C),
      (∀ i j, s.lt i j → r.lt (f i) (f j)) ∧
      ∀ i j, s.lt i j → c (f i) (f j) = d := by
  classical
  obtain ⟨K,t,base⟩ := one J C s
  obtain ⟨I,r,thin⟩ := uniformLast K (K → C) t
  refine ⟨I,r,?_⟩
  intro c
  let a := Classical.choice (inferInstance : Nonempty C)
  let test := fun (j : K) (p : ∀ i, t.lt i j → I) (z : I) (i : K) =>
    if h : t.lt i j then c (p i h) z else a
  obtain ⟨g,x,up,hit⟩ := thin test
  obtain ⟨f,d,inc,h⟩ := base (fun i => c (g i) x)
  refine ⟨fun i => g (f i),d,fun i j l => up _ _ (inc i j l),?_⟩
  intro i j ij
  have eq := congrFun (hit (f j)) (f i)
  simp only [test, takeDependentThen (inc i j ij)] at eq
  exact eq.trans (h i)

theorem three (J C : Type) (s : Schedule J) [Nonempty C] :
    ∃ (I : Type) (r : Schedule I), ∀ c : I → I → I → C, ∃ (f : J → I) (d : C),
      (∀ i j, s.lt i j → r.lt (f i) (f j)) ∧
      ∀ i j k, s.lt i j → s.lt j k → c (f i) (f j) (f k) = d := by
  classical
  obtain ⟨K,t,base⟩ := two J C s
  obtain ⟨I,r,thin⟩ := uniformLast K (K → K → C) t
  refine ⟨I,r,?_⟩
  intro c
  let a := Classical.choice (inferInstance : Nonempty C)
  let test := fun (k : K) (p : ∀ i, t.lt i k → I) (z : I) (i j : K) =>
    if h : t.lt i k ∧ t.lt j k then c (p i h.1) (p j h.2) z else a
  obtain ⟨g,x,up,hit⟩ := thin test
  obtain ⟨f,d,inc,h⟩ := base (fun i j => c (g i) (g j) x)
  refine ⟨fun i => g (f i),d,fun i j l => up _ _ (inc i j l),?_⟩
  intro i j k ij jk
  have good : t.lt (f i) (f k) ∧ t.lt (f j) (f k) :=
    ⟨inc _ _ (s.tr ij jk),inc _ _ jk⟩
  have eq := congrFun (congrFun (hit (f k)) (f i)) (f j)
  simp only [test, takeDependentThen good] at eq
  exact eq.trans (h i j ij)

end Partition

theorem erFour (J C : Type) (s : Schedule J) [Nonempty C] :
    ∃ (I : Type) (r : Schedule I), ∀ c : I → I → I → I → C, ∃ (f : J → I) (d : C),
      (∀ i j, s.lt i j → r.lt (f i) (f j)) ∧
      ∀ i j k l, s.lt i j → s.lt j k → s.lt k l → c (f i) (f j) (f k) (f l) = d := by
  classical
  obtain ⟨K,t,base⟩ := Partition.three J C s
  obtain ⟨I,r,thin⟩ := Partition.uniformLast K (K → K → K → C) t
  refine ⟨I,r,?_⟩
  intro c
  let a := Classical.choice (inferInstance : Nonempty C)
  let test := fun (l : K) (p : ∀ i, t.lt i l → I) (z : I) (i j k : K) =>
    if h : t.lt i l ∧ t.lt j l ∧ t.lt k l then
      c (p i h.1) (p j h.2.1) (p k h.2.2) z
    else a
  obtain ⟨g,x,up,hit⟩ := thin test
  obtain ⟨f,d,inc,h⟩ := base (fun i j k => c (g i) (g j) (g k) x)
  refine ⟨fun i => g (f i),d,fun i j l => up _ _ (inc i j l),?_⟩
  intro i j k l ij jk kl
  have good : t.lt (f i) (f l) ∧ t.lt (f j) (f l) ∧ t.lt (f k) (f l) :=
    ⟨inc _ _ (s.tr ij (s.tr jk kl)),inc _ _ (s.tr jk kl),inc _ _ kl⟩
  have eq := congrFun (congrFun (congrFun (hit (f l)) (f i)) (f j)) (f k)
  simp only [test, takeDependentThen good] at eq
  exact eq.trans (h i j k ij jk)

end Foundation


/- 13. Layers -/
/-
Construct the auxiliary graph before the coloring. The coordinate
type at a layer is obtained by well-founded recursion into Type.
Only vertices in earlier layers with already selected incoming
coordinates need be indexed in a tag. Their masks are arbitrary.
-/
namespace Foundation

open ConeFusion
namespace LayerModel
variable {I : Type}

abbrev Incoming (r : Schedule I) (i : I) (prev : ∀ j, r.lt j i → Type) :=
  ∀ j (h : r.lt j i), (prev j h → Prop) → Hue

def Flex (I A B : Type) :=
  ∀ tag : (B → Prop) → A, ∃ (d : A) (q : I → B),
    ∀ trace : I → Prop, ∃ S, tag S = d ∧ ∀ j, S (q j) ↔ trace j

theorem spaces (r : Schedule I) :
    ∃ B : I → Type, ∀ i, Flex I (Incoming r i (fun j _ => B j)) (B i) := by
  let step : ∀ i, (∀ j, r.lt j i → Type) → Type :=
    fun i prev => Classical.choose (rows I (Incoming r i prev))
  let B : I → Type := r.wf.fix step
  refine ⟨B,?_⟩
  intro i
  have eq : B i = step i (fun j _ => B j) := WellFounded.fix_eq r.wf step i
  rw [eq]
  exact Classical.choose_spec (rows I (Incoming r i (fun j _ => B j)))

structure Vertex (r : Schedule I) (B : I → Type) where
  lvl : I
  look : ∀ j, r.lt j lvl → I → B j
  mask : B lvl → Prop

variable {r : Schedule I} {B : I → Type}
abbrev Query (r : Schedule I) (B : I → Type) (i : I) :=
  ∀ j, r.lt j i → I → B j

abbrev Word (r : Schedule I) (B : I → Type) (i : I) :=
  Incoming r i (fun j _ => B j)

def Arc (x y : Vertex r B) := ∃ h : r.lt x.lvl y.lvl, x.mask (y.look x.lvl h y.lvl)
def E (x y : Vertex r B) := Arc x y ∨ Arc y x

theorem irref (s : Schedule I) (i : I) : ¬ s.lt i i := by
  induction i using s.wf.induction with
  | h i ih => exact fun a => ih i a a

theorem irr (x : Vertex r B) : ¬ E x x := by
  have no : ¬ Arc x x := fun ⟨h,_⟩ => irref r _ h
  exact fun e => e.elim no no

def tag (F : Vertex r B → Vertex r B → Hue) (i : I)
    (prev : Query r B i) (S : B i → Prop) : Word r B i :=
  fun j h M => F ⟨j,fun k l => prev k (r.tr l h),M⟩ ⟨i,prev,S⟩

def good (F : Vertex r B → Vertex r B → Hue) (i : I)
    (prev : Query r B i) (d : Word r B i) (q : I → B i) :=
  ∀ trace : I → Prop, ∃ S, tag F i prev S = d ∧ ∀ j, S (q j) ↔ trace j

theorem select (flex : ∀ i, Flex I (Word r B i) (B i))
    (F : Vertex r B → Vertex r B → Hue) :
    ∃ (q : ∀ i, I → B i) (d : ∀ i, Word r B i),
      ∀ i, good F i (fun j _ => q j) (d i) (q i) := by
  have can (i) (p : Query r B i) : ∃ q, ∃ d, good F i p d q := by
    obtain ⟨d,q,ok⟩ := flex i (tag F i p)
    exact ⟨q,d,ok⟩
  let step := fun i p => Classical.choose (can i p)
  let q : ∀ i, I → B i := r.wf.fix step
  have ex (i) : ∃ d, good F i (fun j _ => q j) d (q i) := by
    have eq : q i = step i (fun j _ => q j) := WellFounded.fix_eq r.wf step i
    rw [eq]
    exact Classical.choose_spec (can i (fun j _ => q j))
  exact ⟨q,fun i => Classical.choose (ex i),fun i => Classical.choose_spec (ex i)⟩

theorem layers (flex : ∀ i, Flex I (Word r B i) (B i)) :
    Layers I (Vertex r B) r E := by
  classical
  intro F
  obtain ⟨q,d,ok⟩ := select flex F
  let live := fun (x : Vertex r B) =>
    x.look = (fun j _ => q j) ∧ tag F x.lvl x.look x.mask = d x.lvl
  let hit := fun (x : Vertex r B) (j : I) => live x ∧ x.mask (q x.lvl j)
  let read := fun (x : Vertex r B) (j : I) =>
    if h : r.lt x.lvl j then d j x.lvl h x.mask else (fun _ => False)
  have stab : ∀ x y, live y → r.lt x.lvl y.lvl → hit x y.lvl →
      F x y = read x y.lvl := by
    rintro ⟨i,p,M⟩ ⟨j,t,S⟩ ⟨ht,e⟩ ij ⟨⟨hp,_⟩,_⟩
    change p = (fun k _ => q k) at hp
    change t = (fun k _ => q k) at ht
    subst p
    subst t
    simp only [read, takeDependentThen ij]
    exact congrArg (fun z : Word r B j => z i ij M) e
  let base : MaskShift.Board I (Vertex r B) Hue := {
    lt := r.lt
    tr := r.tr
    irr := fun _ h => irref r _ h
    layer := Vertex.lvl
    hit := hit
    color := F
    live := live
    read := read
    stable := stab }
  have arc (x y : Vertex r B) (hx : live x) (hy : live y) :
      Arc x y ↔ base.Arc x y := by
    change (∃ h : r.lt x.lvl y.lvl, x.mask (y.look x.lvl h y.lvl)) ↔
      r.lt x.lvl y.lvl ∧ live x ∧ x.mask (q x.lvl y.lvl)
    rw [hy.1]
    exact ⟨fun ⟨l,e⟩ => ⟨l,hx,e⟩,fun ⟨l,_,e⟩ => ⟨l,e⟩⟩
  refine ⟨base,rfl,rfl,fun x y hx hy => or_congr (arc x y hx hy) (arc y x hy hx),?_⟩
  intro i a
  obtain ⟨S,st,hitAll⟩ := ok i a
  let x : Vertex r B := ⟨i,fun j _ => q j,S⟩
  have act : live x := ⟨rfl,st⟩
  exact ⟨x,act,rfl,fun j _ => ⟨fun z => (hitAll j).mp z.2,fun e => ⟨act,(hitAll j).mpr e⟩⟩⟩

end LayerModel
open LayerModel

theorem makeLayers {I : Type} [Nonempty I] (r : Schedule I) :
    ∃ (V : Type) (G : V → V → Prop), Nonempty V ∧
    (∀ ⦃i j⦄, G i j → G j i) ∧ (∀ i, ¬ G i i) ∧ Layers I V r G := by
  obtain ⟨B,h⟩ := spaces r
  let V := Vertex r B
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨a,min⟩ := show ∃ a : I, ∀ b, r.lt b a → False from by
    obtain ⟨a,_,m⟩ := least r (fun _ => True) ⟨i,trivial⟩
    exact ⟨a,fun j l => m j l trivial⟩
  have point : Nonempty V := ⟨⟨a,fun j l => (min j l).elim,fun _ => False⟩⟩
  exact ⟨V,E,point,fun _ _ e => e.symm,irr,layers h⟩

end Foundation


/- 14. Thinning -/
/- A homogeneous four-entry table produces a complete visible
shift cone. The indices of the cone are the original layers,
with comparisons restricted to the homogeneous set. The longer
Ramsey target below gives separate gaps for the three possible
positions of an unwanted hit. -/
namespace Foundation
open ConeFusion MaskShift
namespace Thin

noncomputable section
abbrev A := Hue → Prop
abbrev Wide := A → Prop
abbrev W := Nat × Wide
def less (u v : W) := u.1 < v.1 ∨ (u.1 = v.1 ∧ (wo Wide).lt u.2 v.2)

def blocks : Schedule W where
  lt := less
  wf := by
    refine ⟨?_⟩
    rintro ⟨n,x⟩
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      induction x using (wo Wide).wf.induction with
      | h x jh =>
        constructor
        rintro ⟨m,y⟩ (h|⟨e,h⟩)
        · exact ih m h y
        · change m = n at e
          subst m
          exact jh y h
  tr := by
    intro i j k p q
    rcases p with p|⟨a,p⟩ <;> rcases q with q|⟨b,q⟩
    · exact .inl (Nat.lt_trans p q)
    · exact .inl (b ▸ p)
    · exact .inl (a.symm ▸ q)
    · exact .inr ⟨a.trans b,(wo Wide).tr p q⟩
  total := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    rcases Nat.lt_trichotomy i j with ij|rfl|ji
    · exact .inl (.inl ij)
    · rcases (wo Wide).total x y with xy|e|yx
      · exact .inl (.inr ⟨rfl,xy⟩)
      · exact .inr (.inl (congrArg (fun z => (i,z)) e))
      · exact .inr (.inr (.inr ⟨rfl,yx⟩))
    · exact .inr (.inr (.inl ji))

def edgePoint (n : Nat) : W := (n,fun _ => False)
def item (a : A) : W := (1,fun v => v = a)

theorem injItem : Function.Injective item := by
  intro a b h
  have e : (fun v => v = a) = (fun v => v = b) := congrArg Prod.snd h
  exact (Iff.of_eq (congrFun e a)).mp rfl

theorem many (h : W → Hue) :
    ∃ a b, blocks.lt (item a) (item b) ∧ h (item a) = h (item b) := by
  apply Classical.byContradiction
  intro no
  apply diagonal Hue
  refine ⟨fun a => h (item a),?_⟩
  intro a b e
  rcases blocks.total (item a) (item b) with ab|eq|ba
  · exact (no ⟨a,b,ab,e⟩).elim
  · exact injItem eq
  · exact (no ⟨b,a,ba,e.symm⟩).elim

theorem fullGap (p : MaskPair.Position) :
    ∃ i j k, blocks.lt i j ∧ blocks.lt j k ∧
      ¬ MaskPair.Bounded A (fun u => @MaskPair.Gap W ⟨blocks.lt⟩ i j k u p) := by
  have unbounded (n : Nat) (s : W → Prop) (big : ∀ w : Wide, s (n,w)) :
      ¬ MaskPair.Bounded A s := by
    rintro ⟨f,inj⟩
    exact diagonal A ⟨fun x => f (n,x),fun {x y} e =>
      congrArg Prod.snd (inj _ _ (big x) (big y) e)⟩
  refine ⟨edgePoint 0,edgePoint 2,edgePoint 4,.inl (by decide : 0 < 2),
    .inl (by decide : 2 < 4),?_⟩
  cases p with
  | before => exact unbounded 1 _ (fun _ =>
      ⟨.inl (by decide : 0 < 1),.inl (by decide : 1 < 2)⟩)
  | middle => exact unbounded 3 _ (fun _ =>
      ⟨.inl (by decide : 2 < 3),.inl (by decide : 3 < 4)⟩)
  | after => exact unbounded 5 _ (fun _ => .inl (by decide : 4 < 5))

variable {I V : Type} (B : Board I V Hue)

def Witness (i j k : I) (x : V) :=
  B.live x ∧ B.layer x = i ∧ MaskPair.Bounded A (fun u => B.lt i u ∧ B.hit x u) ∧
    B.hit x j ∧ B.hit x k ∧ B.read x j = B.read x k

def Rich := ∀ i (a : I → Prop), ∃ x, B.live x ∧ B.layer x = i ∧
      ∀ j, B.lt i j → (B.hit x j ↔ a j)

/-- An embedding of all the blocks provides a single good triple.
All off-list hits in the full future, even outside the image, are
prescribed to be absent in that mask. -/
theorem one (rich : Rich B) (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) :
    ∃ i j k, blocks.lt i j ∧ blocks.lt j k ∧ ∃ x, Witness B (f i) (f j) (f k) x := by
  classical
  let tail : I → Prop := fun j => ∃ a, f (item a) = j
  let i := edgePoint 0
  have early (a) : B.lt (f i) (f (item a)) := lt _ _ (.inl (by decide : 0 < 1))
  obtain ⟨x,l,e,trace⟩ := rich (f i) tail
  obtain ⟨a,b,ab,eq⟩ := many (fun j => B.read x (f j))
  refine ⟨i,item a,item b,.inl (by decide : 0 < 1),ab,x,l,e,?_,
    (trace _ (early a)).mpr ⟨a,rfl⟩,(trace _ (early b)).mpr ⟨b,rfl⟩,eq⟩
  let g (j : I) := if h : tail j then Classical.choose h else (fun _ : Hue => False)
  have read (j) (h : tail j) : f (item (g j)) = j := by
    simp [g,h]
    exact Classical.choose_spec h
  refine ⟨g,?_⟩
  intro u v hu hv h
  have left := read u ((trace _ hu.1).mp hu.2)
  have right := read v ((trace _ hv.1).mp hv.2)
  exact left.symm.trans ((congrArg (fun a => f (item a)) h).trans right)

variable [Nonempty V]

def chosen (i j k : I) : V := by
  classical
  exact if h : ∃ x, Witness B i j k x then Classical.choose h else Classical.choice inferInstance

theorem chosenOk (i j k) (h : ∃ x, Witness B i j k x) :
    Witness B i j k (chosen B i j k) := by
  classical
  simp only [chosen, takeDependentThen h]
  exact Classical.choose_spec h

structure Entry where
  good : Prop
  color : Hue
  before : Prop
  middle : Prop
  after : Prop

def Entry.flag (e : Entry) : MaskPair.Position → Prop
  | .before => e.before
  | .middle => e.middle
  | .after => e.after

def table (a b c d : I) : Entry where
  good := ∃ x, Witness B a b c x
  color := B.read (chosen B a b c) b
  before := B.hit (chosen B a c d) b
  middle := B.hit (chosen B a b d) c
  after := B.hit (chosen B a b c) d

def Same (f : W → I) (e : Entry) :=
  ∀ i j k l, blocks.lt i j → blocks.lt j k → blocks.lt k l →
    table B (f i) (f j) (f k) (f l) = e

omit [Nonempty V] in
theorem liftInj (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) :
    Function.Injective f := by
  intro i j eq
  rcases blocks.total i j with ij|h|ji
  · have a := lt _ _ ij
    rw [eq] at a
    exact (B.irr _ a).elim
  · exact h
  · have a := lt _ _ ji
    rw [eq] at a
    exact (B.irr _ a).elim

/-- All triples have a filler. Projection of the homogeneous table
therefore gives both a genuine witness and its common color. -/
theorem every (rich : Rich B) (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) (e : Entry)
    (same : Same B f e) (i j k : W) (ij : blocks.lt i j) (jk : blocks.lt j k) :
    Witness B (f i) (f j) (f k) (chosen B (f i) (f j) (f k)) ∧
    B.read (chosen B (f i) (f j) (f k)) (f j) = e.color := by
  have next (w : W) : blocks.lt w (edgePoint (w.1+1)) := .inl (Nat.lt_succ_self _)
  obtain ⟨a,b,c,ab,bc,good⟩ := one B rich f lt
  have ok : e.good :=
    (Iff.of_eq (congrArg Entry.good (same _ _ _ _ ab bc (next c)))).mp good
  have eq := same _ _ _ _ ij jk (next k)
  exact ⟨chosenOk _ _ _ _ ((Iff.of_eq (congrArg Entry.good eq)).mpr ok),congrArg Entry.color eq⟩

/-- Restricting a bounded support to the homogeneous set preserves
the bound. The three full gaps then exclude every unwanted hit. -/
theorem clean (rich : Rich B) (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) (e : Entry)
    (same : Same B f e) (i j k u : W) (ij : blocks.lt i j)
    (jk : blocks.lt j k) (iu : blocks.lt i u) :
    B.hit (chosen B (f i) (f j) (f k)) (f u) ↔ u = j ∨ u = k := by
  let _ : LT W := ⟨blocks.lt⟩
  let mark (a b c d : W) := a < d ∧ B.hit (chosen B (f a) (f b) (f c)) (f d)
  have ex (a b c : W) (ab : a < b) (bc : b < c) :=
    (every B rich f lt e same a b c ab bc).1
  have small : ∀ a b c, a < b → b < c → MaskPair.Bounded A (mark a b c) := by
    intro a b c ab bc
    obtain ⟨g,inj⟩ := (ex a b c ab bc).2.2.1
    refine ⟨fun x => g (f x),?_⟩
    intro x y hx hy eq
    exact liftInj B f lt (inj _ _ ⟨lt _ _ hx.1,hx.2⟩ ⟨lt _ _ hy.1,hy.2⟩ eq)
  have const : ∀ a b c d p, a < b → b < c → MaskPair.Gap a b c d p →
      (mark a b c d ↔ e.flag p) := by
    intro a b c d p ab bc gap
    cases p with
    | before =>
      obtain ⟨ad,db⟩ := gap
      have eq := Iff.of_eq (congrArg Entry.before (same _ _ _ _ ad db bc))
      exact ⟨fun h => eq.mp h.2,fun h => ⟨ad,eq.mpr h⟩⟩
    | middle =>
      obtain ⟨bd,dc⟩ := gap
      have eq := Iff.of_eq (congrArg Entry.middle (same _ _ _ _ ab bd dc))
      exact ⟨fun h => eq.mp h.2,fun h => ⟨blocks.tr ab bd,eq.mpr h⟩⟩
    | after =>
      have eq := Iff.of_eq (congrArg Entry.after (same _ _ _ _ ab bc gap))
      exact ⟨fun h => eq.mp h.2,fun h => ⟨blocks.tr (blocks.tr ab bc) gap,eq.mpr h⟩⟩
  have targets : ∀ a b c, a < b → b < c → mark a b c b ∧ mark a b c c := by
    intro a b c ab bc
    have t := (ex a b c ab bc).2.2.2
    exact ⟨⟨ab,t.1⟩,⟨blocks.tr ab bc,t.2.1⟩⟩
  have off := MaskPair.noBits small fullGap const
  have result := MaskPair.exactTrace blocks.total targets off const i j k u ij jk iu
  exact ⟨fun hit => result.mp ⟨iu,hit⟩,fun h => (result.mpr h).2⟩

def inSet (f : W → I) (i : I) := ∃ w, f w = i

def subBoard (f : W → I) : Board I V Hue where
  lt i j := B.lt i j ∧ inSet f i ∧ inSet f j
  tr h k := ⟨B.tr h.1 k.1,h.2.1,k.2.2⟩
  irr i h := B.irr i h.1
  layer := B.layer
  color := B.color
  read := B.read
  live := B.live
  hit := B.hit
  stable x y h p q := B.stable x y h p.1 q

omit [Nonempty V] in
theorem recover (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j))
    {i j : W} (h : B.lt (f i) (f j)) : blocks.lt i j := by
  rcases blocks.total i j with ij|rfl|ji
  · exact ij
  · exact (B.irr _ h).elim
  · exact (B.irr _ (B.tr h (lt _ _ ji))).elim

omit [Nonempty V] in
theorem project {f : W → I} {x y : V}
    (h : (subBoard B f).Adj x y) : B.Adj x y := by
  rcases h with p|p
  · exact .inl ⟨p.1.1,p.2⟩
  · exact .inr ⟨p.1.1,p.2⟩

omit [Nonempty V] in
theorem induced {f : W → I} {x y : V} (hx : inSet f (B.layer x)) (hy : inSet f (B.layer y))
    (h : B.Adj x y) : (subBoard B f).Adj x y := by
  rcases h with p|p
  · exact .inl ⟨⟨p.1,hx,hy⟩,p.2⟩
  · exact .inr ⟨⟨p.1,hy,hx⟩,p.2⟩

/-- Only the homogeneous layers are made comparable. No claim is
made that the ambient board has the same adjacency off the cone. -/
theorem cone (rich : Rich B) (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) (e : Entry)
    (same : Same B f e) :
    ∃ C : (subBoard B f).Cone, ∀ h : I → Hue, ∃ i j, C.Valid i j ∧ h i = h j := by
  let z := edgePoint 2
  obtain ⟨w,live,layer,_⟩ := rich (f z) (fun _ => False)
  let R := (subBoard B f).lt
  have realize (i j : I) (ij : R i j) (jz : R j (f z)) :
      Witness B i j (f z) (chosen B i j (f z)) ∧ B.read (chosen B i j (f z)) j = e.color := by
    obtain ⟨a,rfl⟩ := ij.2.1
    obtain ⟨b,rfl⟩ := ij.2.2
    exact every B rich f lt e same a b z (recover B f lt ij.1) (recover B f lt jz.1)
  have sup (i j : I) (ij : R i j) (jz : R j (f z)) (k : I) (ik : R i k)
      (_ : R k (f z) ∨ k = f z) :
      B.hit (chosen B i j (f z)) k ↔ k = j ∨ k = f z := by
    obtain ⟨a,rfl⟩ := ij.2.1
    obtain ⟨b,rfl⟩ := ij.2.2
    obtain ⟨c,rfl⟩ := ik.2.2
    have eq := clean B rich f lt e same a b z c (recover B f lt ij.1) (recover B f lt jz.1)
      (recover B f lt ik.1)
    exact eq.trans (or_congr ⟨congrArg f, fun e => liftInj B f lt e⟩ ⟨congrArg f, fun e => liftInj B f lt e⟩)
  let C : (subBoard B f).Cone := {
    top := f z
    apex := w
    label := e.color
    site := fun i j => chosen B i j (f z)
    head := layer
    chosen := live
    level := fun i j h g => (realize i j h g).1.2.1
    active := fun i j h g => (realize i j h g).1.1
    support := sup
    first := fun i j h g => (realize i j h g).2
    last := fun i j h g => (realize i j h g).1.2.2.2.2.2.symm.trans (realize i j h g).2 }
  refine ⟨C,?_⟩
  intro h
  obtain ⟨a,b,ab,eq⟩ := many (fun i => h (f i))
  refine ⟨f (item a),f (item b),⟨?_,?_⟩,eq⟩
  · exact ⟨lt _ _ ab,⟨_,rfl⟩,⟨_,rfl⟩⟩
  · exact ⟨lt (item b) z (.inl (by decide : 1 < 2)),⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem extract {E : V → V → Prop}
    (agree : ∀ x y, B.live x → B.live y → (E x y ↔ B.Adj x y))
    (rich : Rich B) (f : W → I)
    (lt : ∀ i j, blocks.lt i j → B.lt (f i) (f j)) (e : Entry)
    (same : Same B f e) :
    ∃ C : (subBoard B f).Cone, (∀ i, C.Rim i → E i C.apex) ∧
      (∀ i j, C.Rim i → C.Rim j → E i j → (subBoard B f).Adj i j) ∧
      (∀ h : I → Hue, ∃ i j, C.Valid i j ∧ h i = h j) := by
  obtain ⟨C,high⟩ := cone B rich f lt e same
  have rim (x : V) (m : C.Rim x) : B.live x ∧ inSet f (B.layer x) := by
    obtain ⟨i,j,h,rfl⟩ := m
    have lev : B.layer (C.site i j) = i := C.level i j h.1 h.2
    exact ⟨C.active i j h.1 h.2, lev.symm ▸ h.1.2.1⟩
  refine ⟨C,?_,?_,high⟩
  · intro x a
    exact (agree _ _ (rim x a).1 C.chosen).mpr (project B (Or.inl (C.spoke a).1))
  · intro x y a b edge
    exact induced B (rim x a).2 (rim y b).2 ((agree _ _ (rim x a).1 (rim y b).1).mp edge)
end
end Thin

open Thin

theorem thinning :
    ∃ (I J : Type) (r : Schedule I), Nonempty I ∧
      ∀ (V : Type) [Nonempty V] (E : V → V → Prop), Layers I V r E → Visible V J E := by
  let _ : Nonempty Entry := ⟨⟨False,fun _ => False,False,False,False⟩⟩
  obtain ⟨I,r,er⟩ := erFour W Entry blocks
  obtain ⟨f,_,_⟩ := er (fun _ _ _ _ => Classical.choice inferInstance)
  refine ⟨I,I,r,⟨f (edgePoint 0)⟩,?_⟩
  intro V _ E layers F
  obtain ⟨B,ord,col,agree,rich⟩ := layers F
  obtain ⟨g,e,lt,same⟩ := er (table B)
  rw [← ord] at lt rich
  exact ⟨subBoard B g,col, extract B agree rich g lt e same⟩

end Foundation


/- 15. StarBuild -/
/-
Turn a visible graph into an actual binary star graph. The sizes are
specified by codes, so no additional axioms about cardinal arithmetic
are needed. The index for loss rounds strictly exceeds the table.
The tag space absorbs all histories of tags by prefixing list
codes. The path coordinates then have a cofinal copy of each star.
-/
namespace Foundation
open ConeFusion
namespace StarData
variable {U T W X A I : Type}

/-- A type containing codes for either schedule, a marker, and ordered
pairs. It is not necessary to compute its cardinal. -/
inductive Budget (U T : Type) where
  | start
  | round : U → Budget U T
  | tag : T → Budget U T
  | pair : Budget U T → Budget U T → Budget U T

/-- For an order that is too large to inject into the budget, but has
all proper initial segments coded there, every budget-sized image
has a strict upper bound. -/
theorem bound (r : Schedule W)
    (no : ¬ ∃ e : W → Budget U T, Function.Injective e)
    (initial : ∀ b, ∃ e : {a // r.lt a b} → Budget U T, Function.Injective e)
    (a : X → Budget U T) (inj : Function.Injective a) (f : X → W) :
    ∃ b, ∀ x, r.lt (f x) b := by
  classical
  apply Classical.byContradiction
  intro fail
  have above : ∀ b, ∃ x, ¬ r.lt (f x) b :=
    fun b => Classical.not_forall.mp (fun h => fail ⟨b,h⟩)
  obtain ⟨index,hidx⟩ := Classical.axiomOfChoice above
  obtain ⟨e,he⟩ := Classical.axiomOfChoice initial
  let code := fun (x : X) (w : W) => if h : r.lt w (f x)
    then Budget.pair .start (e (f x) ⟨w,h⟩) else .start
  have unique : ∀ x w z, ¬ r.lt (f x) w → ¬ r.lt (f x) z →
      code x w = code x z → w = z := by
    intro x w z lw lz eq
    unfold code at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val (he _ (Budget.pair.inj eq).2)
    · contradiction
    · contradiction
    · rename_i h k
      rcases r.total w (f x) with l | l | l
      · exact (h l).elim
      · rcases r.total z (f x) with m | m | m
        · exact (k m).elim
        · exact l.trans m.symm
        · exact (lz m).elim
      · exact (lw l).elim
  apply no
  refine ⟨fun w => Budget.pair (a (index w)) (code (index w) w),?_⟩
  intro w z same
  obtain ⟨L,R⟩ := Budget.pair.inj same
  have h := hidx w
  rw [inj L] at h R
  exact unique _ _ _ h (hidx z) R

/-- Only the first coordinate of the fixed locations must be bounded. -/
def limited (r : Schedule W) (p : W × A → Prop) :=
  ∃ b, ∀ x, p x → r.lt x.1 b

theorem unionLimit (r : Schedule W)
    (no : ¬ ∃ e : W → Budget U T, Function.Injective e)
    (initial : ∀ b, ∃ e : {a // r.lt a b} → Budget U T, Function.Injective e)
    (a : X → Budget U T) (inj : Function.Injective a) :
    MaskInter.Unions (limited (A := A) r) (Option X) := by
  intro d small
  obtain ⟨f,h⟩ := Classical.axiomOfChoice small
  let push : Option X → Budget U T := fun v =>
    match v with
    | none => .start
    | some x => .pair .start (a x)
  have pi : Function.Injective push := by
    rintro (_|x) (_|y) eq
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (inj (Budget.pair.inj eq).2)
  obtain ⟨b,bh⟩ := bound r no initial push pi f
  refine ⟨b,?_⟩
  rintro x ⟨v,hv⟩
  exact r.tr (h v x hv) (bh v)

/-- History codes concatenate one earlier position to a list. -/
theorem history (s : Schedule U)
    (initial : ∀ b, ∃ e : {a // s.lt a b} → A, Function.Injective e) (b : U) :
    ∃ E : ((j : U) → s.lt j b → List A → Prop) → List A → Prop,
      Function.Injective E := by
  obtain ⟨f,hf⟩ := initial b
  let E := fun (g : (j : U) → s.lt j b → List A → Prop) (l : List A) =>
    ∃ (j : U) (h : s.lt j b) (t : List A), l = f ⟨j,h⟩ :: t ∧ g j h t
  have atCode (g) (j) (h : s.lt j b) (t) :
      E g (f ⟨j,h⟩ :: t) ↔ g j h t := by
    constructor
    · rintro ⟨k,u,v,eq,y⟩
      obtain ⟨left,right⟩ := List.cons.inj eq
      have jk : j = k := congrArg Subtype.val (hf left)
      subst k v
      exact y
    · intro y
      exact ⟨j,h,t,rfl,y⟩
  refine ⟨E,?_⟩
  intro g h eq
  funext j hj t
  exact propext ((atCode g j hj t).symm.trans
    ((congrFun eq (f ⟨j,hj⟩ :: t)).to_iff.trans (atCode h j hj t)))

/-- An assignment of natural numbers to visible vertices has one
singleton list for each entry of its graph. -/
def encode (g : I → Nat) (l : List (I × I × Nat)) :=
  ∃ i, l = [(i,i,g i)]

theorem encodeInj : Function.Injective (encode (I := I)) := by
  intro g h eq
  funext i
  have k : encode h [(i,i,g i)] := by
    rw [← eq]
    exact ⟨i,rfl⟩
  obtain ⟨j,t⟩ := k
  obtain ⟨a,b⟩ := Prod.mk.inj (List.cons.inj t).1
  subst j
  exact (Prod.mk.inj b).2

/-- The order on the binary coordinates uses one full block of
legal stars at every ordinal of the large clock. -/
def earlier (r : Schedule W) (s : Schedule A) (a b : W × A) :=
  r.lt a.1 b.1 ∨ (a.1 = b.1 ∧ s.lt a.2 b.2)

theorem compare (r : Schedule W) (s : Schedule A) (a b : W × A) :
    earlier r s a b ∨ a = b ∨ earlier r s b a := by
  rcases r.total a.1 b.1 with h|h|h
  · exact .inl (.inl h)
  · rcases s.total a.2 b.2 with z|z|z
    · exact .inl (.inr ⟨h,z⟩)
    · exact .inr (.inl (Prod.ext h z))
    · exact .inr (.inr (.inr ⟨h.symm,z⟩))
  · exact .inr (.inr (.inl h))

theorem first (r : Schedule W) (s : Schedule A) (Q : W × A → Prop)
    (existsQ : ∃ t, Q t) : ∃ t, Q t ∧ ∀ x, earlier r s x t → ¬ Q x := by
  obtain ⟨⟨b,t⟩,h⟩ := existsQ
  obtain ⟨u,hu,low⟩ := least r (fun x => ∃ a, Q (x,a)) ⟨b,t,h⟩
  obtain ⟨a,ok,small⟩ := least s (fun a => Q (u,a)) hu
  refine ⟨(u,a),ok,?_⟩
  rintro ⟨v,c⟩ (l|⟨e,l⟩) hit
  · exact low v l ⟨c,hit⟩
  · change v = u at e
    subst v
    exact small c l hit

structure Star (E : I → I → Prop) where
  center : I
  leaf : I → Prop
  spoke : ∀ i, leaf i → E i center
  free : ∀ i j k, leaf i → leaf j → leaf k → E i j → E j k → E i k → False

noncomputable def system (r : Schedule W) (E : I → I → Prop)
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) :
    BinaryStar.System I (W × Star E) where
  prior := earlier r (wo (Star E))
  cmp := compare r (wo (Star E))
  least := first r (wo (Star E))
  graph := E
  symm := sym
  irr := irr
  center := fun p => p.2.center
  leaf := fun p => p.2.leaf
  spoke := fun {s i} => s.2.spoke i
  free := fun {s i j k} => s.2.free i j k

theorem frequent (r : Schedule W) (E : I → I → Prop)
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) :
    StarCylinders.Cofinal (system r E sym irr) (limited r) := by
  intro d small w R near free
  obtain ⟨b,h⟩ := small
  exact ⟨(b,⟨w,R,near,free⟩),fun u du => .inl (h u du),rfl,fun _ e => e⟩

theorem segment (r : Schedule W)
    (no : ¬ ∃ e : W → Budget U T, Function.Injective e)
    (initial : ∀ b, ∃ e : {a // r.lt a b} → Budget U T, Function.Injective e)
    (s : Schedule A) (b : W × A) :
    limited r (fun a => earlier r s a b ∨ a = b) := by
  obtain ⟨p,h⟩ := bound r no initial (fun _ : Unit => .start)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => b.1)
  have old : r.lt b.1 p := h ()
  refine ⟨p,?_⟩
  rintro a ((e|⟨e,_⟩)|e)
  · exact r.tr e old
  · exact e.symm ▸ old
  · exact e.symm ▸ old

end StarData
open StarData

/-- All schedules, paths, tags and cylinders are provided internally.
The only combinatorial input beyond a simple graph is its visible
shift-cone property. -/
theorem liftGraph (I J : Type) [Nonempty I] (E : I → I → Prop)
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) (vis : Visible I J E) :
    ∃ (V : Type) (G : V → V → Prop), Arrow G := by
  let T := List (I × I × Nat) → Prop
  obtain ⟨U,s,hu,init⟩ := bigger (I × I × Nat)
  let t := wo T
  obtain ⟨W,r,hw,pre⟩ := bigger (Budget U T)
  let S := system r E sym irr
  have emptyD : limited (A := Star E) r (fun _ => False) := by
    obtain ⟨b,_⟩ := bound r hw pre (fun _ : Empty => .start)
      (fun x => nomatch x) (fun x => nomatch x)
    exact ⟨b,fun _ h => h.elim⟩
  have endU : MaskInter.Unions (limited (A := Star E) r) (Option U) :=
    unionLimit r hw pre Budget.round (fun _ _ => Budget.round.inj)
  have endT : MaskInter.Unions (limited (A := Star E) r) (Option T) :=
    unionLimit r hw pre Budget.tag (fun _ _ => Budget.tag.inj)
  have startU (i) :
      MaskInter.Unions (limited (A := Star E) r) (Option {j // s.lt j i}) :=
    unionLimit r hw pre (fun j => Budget.round j.val)
      (fun _ _ h => Subtype.ext (Budget.round.inj h))
  have startT (i) :
      MaskInter.Unions (limited (A := Star E) r) (Option {j // t.lt j i}) :=
    unionLimit r hw pre (fun j => Budget.tag j.val)
      (fun _ _ h => Subtype.ext (Budget.tag.inj h))
  have visible : StarAssembly.Host S J Nat := vis
  obtain ⟨free,hit⟩ := StarCylinders.result (s := s) (t := t)
    visible (frequent r E sym irr) (segment r hw pre (wo (Star E))) emptyD
    startU endU startT endT hu (history s init) encode encodeInj
  refine ⟨_,S.Adj,?_,?_,free,?_⟩
  · intro a b h
    exact h.symm
  · intro x h
    exact S.irr _ (S.projects h)
  · intro g
    obtain ⟨x,y,z,xy,yz,xz,a,b⟩ := hit g
    exact ⟨x,y,z,.inl xy,.inl yz,.inl xz,a,b⟩

end Foundation


/- 16. Conclusion -/
/-
The actual ordered conclusion, starting from the graph arrow property.
A vertex color of the d-neighbors of w is recorded on the later end
of each edge carrying d. Taking a fresh countable edge coloring is
allowed because the graph has the arrow property for all such colorings.
-/
namespace Foundation
open ConeFusion

variable {V : Type} {G : V → V → Prop}

namespace FinalStep

def code (d e : Nat) : Nat := (d + e) * (d + e) + d

theorem codeStrict {d e f k : Nat} (h : d + e < f + k) :
    code d e < code f k := by
  have b : d + e + 1 ≤ f + k := h
  have c := Nat.mul_le_mul b b
  rw [Nat.mul_succ, Nat.succ_mul] at c
  unfold code
  omega

theorem decode {d e f k : Nat} (eq : code d e = code f k) :
    d = f ∧ e = k := by
  have s : d + e = f + k := by
    rcases Nat.lt_trichotomy (d + e) (f + k) with l | t | r
    · exact (Nat.ne_of_lt (codeStrict l) eq).elim
    · exact t
    · exact (Nat.ne_of_lt (codeStrict r) eq.symm).elim
  unfold code at eq
  rw [s] at eq
  omega

theorem strict (s : Schedule V) (x : V) : ¬ s.lt x x := by
  induction x using s.wf.induction with
  | h x ih => exact fun e => ih x e e

/-- Sorting three vertices connected by a symmetric loop-free relation. -/
theorem arrange (s : Schedule V) (R : V → V → Prop)
    (sym : ∀ ⦃x y⦄, R x y → R y x) (irr : ∀ x, ¬ R x x)
    {i j k : V} (ij : R i j) (jk : R j k) (ik : R i k) :
    ∃ x y z, s.lt x y ∧ s.lt y z ∧ R x y ∧ R y z ∧ R x z := by
  suffices first : ∀ a b c, s.lt a b → R a b → R b c → R a c →
      ∃ x y z, s.lt x y ∧ s.lt y z ∧ R x y ∧ R y z ∧ R x z by
    rcases s.total i j with l | t | r
    · exact first i j k l ij jk ik
    · subst j; exact (irr _ ij).elim
    · exact first j i k r (sym ij) ik jk
  intro a b c ab u v w
  rcases s.total b c with bc | e | cb
  · exact ⟨a,b,c,ab,bc,u,v,w⟩
  · subst c; exact (irr _ v).elim
  rcases s.total a c with ac | e | ca
  · exact ⟨a,c,b,ac,cb,w,sym v,u⟩
  · subst c; exact (irr _ w).elim
  · exact ⟨c,a,b,ca,ab,sym w,u,sym v⟩

/-- The order on the vertices may be chosen after obtaining the graph.
The input function need not be symmetric. Only its ascending entries
are read by the conclusion. -/
theorem ordered (a : Arrow G) (s : Schedule V) (g : V → V → Nat) :
    ∃ x y z, s.lt x y ∧ s.lt y z ∧ G x y ∧ G y z ∧ G x z ∧
      g x y = g x z ∧ g y z = g x z := by
  classical
  let c := fun x y => if s.lt x y then g x y else g y x
  have sym : ∀ x y, c x y = c y x := by
    intro x y
    rcases s.total x y with h | e | h
    · have h' : ¬ s.lt y x := fun v => strict s x (s.tr h v)
      simp only [c,takeThen h,takeElse h']
    · rw [e]
    · have h' : ¬ s.lt x y := fun v => strict s y (s.tr h v)
      simp only [c,takeThen h,takeElse h']
  obtain ⟨i,j,k,ij,jk,ik,p,q⟩ := a.2.2.2 c
  let R := fun x y => G x y ∧ c x y = c i k
  have flip : ∀ ⦃x y⦄, R x y → R y x :=
    fun x y e => ⟨a.1 e.1,(sym y x).trans e.2⟩
  obtain ⟨x,y,z,xy,yz,⟨b,h⟩,⟨t,l⟩,⟨u,m⟩⟩ :=
    arrange s R flip (fun x e => a.2.1 x e.1)
      (i:=i) (j:=j) (k:=k) ⟨ij,p⟩ ⟨jk,q⟩ ⟨ik,rfl⟩
  have first := h.trans m.symm
  have last := l.trans m.symm
  simp only [c,takeThen xy,takeThen yz,takeThen (s.tr xy yz)] at first last
  exact ⟨x,y,z,xy,yz,b,t,u,first,last⟩

end FinalStep

/-- For each well-order and labeling, one fixed monochromatic graph
on one predecessor neighborhood has no countable vertex coloring. -/
theorem eachOrder (a : Arrow G) (s : Schedule V) (g : V → V → Nat) :
    ∃ w d, ∀ h : V → Nat, ∃ x y,
      s.lt x y ∧ s.lt y w ∧ G x y ∧ G y w ∧ G x w ∧
      g x y = d ∧ g y w = d ∧ g x w = d ∧ h x = h y := by
  classical
  apply Classical.byContradiction
  intro no
  have miss : ∀ w d, ∃ h : V → Nat, ¬ ∃ x y,
      s.lt x y ∧ s.lt y w ∧ G x y ∧ G y w ∧ G x w ∧
      g x y = d ∧ g y w = d ∧ g x w = d ∧ h x = h y :=
    fun w d => Classical.not_forall.mp (fun v => no ⟨w,d,v⟩)
  let H := fun w d => Classical.choose (miss w d)
  let f := fun x w => FinalStep.code (g x w) (H w (g x w) x)
  obtain ⟨x,y,w,xy,yw,b,t,u,first,last⟩ := FinalStep.ordered a s f
  have e : g x y = g x w := (FinalStep.decode first).1
  obtain ⟨r,k⟩ := FinalStep.decode last
  change H w (g y w) y = H w (g x w) x at k
  rw [r] at k
  exact Classical.choose_spec (miss w (g x w)) ⟨x,y,xy,yw,b,t,u,e,r,rfl,k.symm⟩

theorem finish (a : Arrow G) :
    (¬ ∃ f : V → Nat, Function.Injective f) ∧
    ∃ s : Schedule V, ∀ g : V → V → Nat, ∃ w d, ∀ h : V → Nat, ∃ x y,
      s.lt x y ∧ s.lt y w ∧ G x y ∧ G y w ∧ G x w ∧
      g x y = d ∧ g y w = d ∧ g x w = d ∧ h x = h y := by
  refine ⟨?_,wo V,eachOrder a (wo V)⟩
  rintro ⟨f,inj⟩
  obtain ⟨x,y,_,b,_,_,_,e⟩ := a.2.2.2 (fun i _ => f i)
  exact a.2.1 x ((inj e) ▸ b)

/-- A countable cover by triangle-free subgraphs would contradict Arrow.
The cover may overlap. Only edge membership in a class is required. -/
theorem noCover (a : Arrow G) (R : Nat → V → V → Prop)
    (free : ∀ n x y z, R n x y → R n y z → R n x z → False) :
    ¬ ∀ x y, G x y → ∃ n, R n x y := by
  classical
  intro cover
  let c := fun x y => if e : G x y then Classical.choose (cover x y e) else 0
  have read : ∀ x y, G x y → R (c x y) x y := by
    intro x y e
    unfold c
    rw [takeDependentThen e]
    exact Classical.choose_spec (cover x y e)
  obtain ⟨x,y,z,xy,yz,xz,b,t⟩ := a.2.2.2 c
  have h := read x y xy
  have k := read y z yz
  rw [b] at h
  rw [t] at k
  exact free _ x y z h k (read x z xz)

end Foundation


/- 17. Erdos595 -/
/-
The conclusions below have no parameters. A binary relation G represents
the edges of a simple graph. Symmetry and irreflexivity are both proved.
The final statement uses only the basic types of Lean.
-/

open ConeFusion Foundation

/-- Assemble the auxiliary mask graph, the homogeneous shift graph
and the construction on binary sequences in this order. -/
theorem erdos595_arrow :
    ∃ (V : Type) (G : V → V → Prop), Arrow G := by
  obtain ⟨I,J,r,hI,reduce⟩ := thinning
  let _ : Nonempty I := hI
  obtain ⟨A,E,hA,sym,irr,rich⟩ := makeLayers r
  let _ : Nonempty A := hA
  exact liftGraph A J E (fun {_ _} e => sym e) irr (reduce A E rich)

/-- Theorem 1. The graph admits a well-order; moreover the local
conclusion holds with any well-order of the same graph. In particular
one color and one center work for every proposed vertex coloring h. -/
theorem erdos595_theorem_one :
    ∃ (V : Type) (G : V → V → Prop),
      (¬ ∃ f : V → Nat, Function.Injective f) ∧
      (∀ x y, G x y → G y x) ∧ (∀ x, ¬ G x x) ∧
      (∀ v : Fin 4 → V, (∀ i j, i ≠ j → G (v i) (v j)) → False) ∧
      Nonempty (Schedule V) ∧
      ∀ s : Schedule V, ∀ g : V → V → Nat, ∃ w d, ∀ h : V → Nat, ∃ x y,
        s.lt x y ∧ s.lt y w ∧ G x y ∧ G y w ∧ G x w ∧
        g x y = d ∧ g y w = d ∧ g x w = d ∧ h x = h y := by
  obtain ⟨V,G,a⟩ := erdos595_arrow
  exact ⟨V,G,(finish a).1,fun _ _ e => a.1 e,a.2.1,a.2.2.1,⟨wo V⟩,eachOrder a⟩

/-- The cover formulation of Erdős 595. The first clause even rules
out countability. The last clause excludes any countable cover by
triangle-free relations, allowing overlaps and arbitrary extra edges. -/
theorem cover595 :
    ∃ (V : Type) (G : V → V → Prop),
      (¬ ∃ f : V → Nat, Function.Injective f) ∧
      (∀ x y, G x y → G y x) ∧ (∀ x, ¬ G x x) ∧
      (∀ v : Fin 4 → V, (∀ i j, i ≠ j → G (v i) (v j)) → False) ∧
      ¬ ∃ R : Nat → V → V → Prop,
        (∀ n x y z, R n x y → R n y z → R n x z → False) ∧
        (∀ x y, G x y → ∃ n, R n x y) := by
  obtain ⟨V,G,a⟩ := erdos595_arrow
  refine ⟨V,G,(finish a).1,fun _ _ e => a.1 e,a.2.1,a.2.2.1,?_⟩
  rintro ⟨R,free,cover⟩
  exact noCover a R free cover

open SimpleGraph Set

universe u

theorem fromRelation :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨V, E, unc, sym, irr, k4, noCover⟩ := cover595
  let G : SimpleGraph (ULift.{u} V) :=
    { Adj := fun x y => E x.down y.down
      symm := ⟨fun x y => sym x.down y.down⟩
      loopless := ⟨fun x => irr x.down⟩ }
  refine ⟨ULift.{u} V, ?_, G, ?_, ?_⟩
  · refine ⟨fun h => ?_⟩
    let _ : Finite (ULift.{u} V) := h
    let _ := Fintype.ofFinite (ULift.{u} V)
    let e := Fintype.equivFin (ULift.{u} V)
    exact unc ⟨fun x => (e ⟨x⟩).val,
      fun _ _ he => congrArg ULift.down (e.injective (Fin.ext he))⟩
  · intro s hs
    let e := (Finset.equivFinOfCardEq hs.card_eq).symm
    apply k4 (fun i => (e i).val.down)
    intro i j hij
    have hp : (↑s : Set (ULift.{u} V)).Pairwise G.Adj := hs.isClique
    exact hp (e i).property (e j).property
      (fun he => hij (e.injective (Subtype.ext he)))
  · rintro ⟨H, free, cov⟩
    refine noCover ⟨fun n x y => (H n).Adj ⟨x⟩ ⟨y⟩, ?_, ?_⟩
    · intro n x y z xy yz xz
      exact free n {ULift.up x, ULift.up y, ULift.up z}
        (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    · intro x y h
      have adj : G.Adj ⟨x⟩ ⟨y⟩ := h
      rw [cov] at adj
      exact iSup_adj.mp adj

end Shift595

theorem oma_root_solution : type_of% @Erdos595.erdos_595 := by
  exact Shift595.fromRelation

-- Adapted from the Apache-2.0 merged proof proofs/Erdos595.erdos_595.lean (its credit lines are kept above).

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R2.H1 := by
  have h := oma_root_solution
  unfold OMA.R_Erdos595_erdos_595_R2.H1
  classical
  obtain ⟨V, hV, G, h4, hn⟩ := h
  refine ⟨G.edgeSet, fun a b c => ∃ x y z : V, (a : Sym2 V) = s(x, y) ∧ (b : Sym2 V) = s(y, z) ∧ (c : Sym2 V) = s(z, x), ?_, ?_⟩
  · intro colour
    let C : G.EdgeLabeling ℕ := colour
    have hnot : ¬ ∀ k, (C.labelGraph k).CliqueFree 3 := fun hk =>
      hn ⟨fun k => C.labelGraph k, hk, (SimpleGraph.EdgeLabeling.iSup_labelGraph C).symm⟩
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hk
    obtain ⟨t, ht⟩ := hk
    rw [SimpleGraph.is3Clique_iff] at ht
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := ht
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hxy hxz hyz
    obtain ⟨hxy', cxy⟩ := hxy
    obtain ⟨hxz', cxz⟩ := hxz
    obtain ⟨hyz', cyz⟩ := hyz
    have e1 : (⟨s(z, x), hxz'.symm⟩ : G.edgeSet) = ⟨s(x, z), hxz'⟩ := Subtype.ext Sym2.eq_swap
    refine ⟨⟨s(x, y), hxy'⟩, ⟨s(y, z), hyz'⟩, ⟨s(z, x), hxz'.symm⟩, ⟨x, y, z, rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact cxy.trans cyz.symm
    · rw [e1]
      exact cxy.trans cxz.symm
  · intro S
    obtain ⟨v0⟩ : Nonempty V := inferInstance
    let U : Finset V := insert v0 (S.biUnion (fun a => (a.1 : Sym2 V).toFinset))
    have hv0 : v0 ∈ U := Finset.mem_insert_self _ _
    have hU : ∀ a ∈ S, ∀ v ∈ (a.1 : Sym2 V), v ∈ U := fun a ha v hv =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, Sym2.mem_toFinset.mpr hv⟩)
    let σ : Fin U.card → V := fun i => (U.equivFin.symm i : V)
    have hσ : Function.Injective σ := fun i j hij => U.equivFin.symm.injective (Subtype.ext hij)
    let ρ : V → Fin U.card := fun v => if hv : v ∈ U then U.equivFin ⟨v, hv⟩ else U.equivFin ⟨v0, hv0⟩
    have hρ : ∀ v ∈ U, σ (ρ v) = v := by
      intro v hv
      simp only [σ, ρ, dif_pos hv, Equiv.symm_apply_apply]
    have hK : (G.comap σ).CliqueFree 4 :=
      SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap ⟨σ, hσ⟩ G).isContained h4
    refine ⟨U.card, G.comap σ, hK, fun a => ⟨Sym2.map ρ (a.1 : Sym2 V), ?_⟩, ?_⟩
    · obtain ⟨⟨e, he⟩, ha⟩ := a
      induction e using Sym2.ind with
      | h x y =>
        have hx : σ (ρ x) = x := hρ x (hU _ ha x (Sym2.mem_mk_left x y))
        have hy : σ (ρ y) = y := hρ y (hU _ ha y (Sym2.mem_mk_right x y))
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj]
        rw [hx, hy]
        exact he
    · rintro ⟨⟨a, ha'⟩, haS⟩ ⟨⟨b, hb'⟩, hbS⟩ ⟨⟨c, hc'⟩, hcS⟩ ⟨x, y, z, hax, hby, hcz⟩
      refine ⟨ρ x, ρ y, ρ z, ?_, ?_, ?_⟩
      · dsimp only at hax ⊢
        rw [hax, Sym2.map_mk]
      · dsimp only at hby ⊢
        rw [hby, Sym2.map_mk]
      · dsimp only at hcz ⊢
        rw [hcz, Sym2.map_mk]
