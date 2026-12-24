import OMAStatements.S_mo_289876

open OMA.S_mo_289876 Cardinal
universe u
namespace Aux289
noncomputable section

abbrev F := Formula.{u} aleph0

def idx (n : ℕ) : Fin n ≃ (n : Ordinal.{u}).ToType :=
  Classical.choice (Cardinal.lift_mk_eq'.mp (by simp))

open Classical in
def both {Γ : Type u} (p q : F Γ) : F Γ :=
  .conj ((2 : ℕ) : Ordinal) (by simp) (fun i => if i = idx 2 0 then p else q)

def ex {Γ : Type u} (p : F (Γ ⊕ ((1 : ℕ) : Ordinal.{u}).ToType)) : F Γ :=
  .existsBlock (↑(1 : ℕ)) (by simp) p

variable {Γ : Type u} {D : Type (u+1)} (m : D → D → Prop) (a : Γ → D)

lemma satBoth (p q : F Γ) : (both p q).satisfies m a ↔
    p.satisfies m a ∧ q.satisfies m a := by
  simp only [both, Formula.satisfies]
  constructor
  · intro h
    exact ⟨by simpa using h (idx 2 0), by simpa [show (1 : Fin 2) ≠ 0 by decide] using h (idx 2 1)⟩
  · intro h i
    split <;> tauto

lemma satEx (p : F (Γ ⊕ ((1 : ℕ) : Ordinal.{u}).ToType)) : (ex p).satisfies m a ↔
    ∃ x, p.satisfies m (Sum.elim a (fun _ => x)) := by
  simp only [ex, Formula.satisfies]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w (idx 1 0), ?_⟩
    rwa [show (fun _ : ((1 : ℕ) : Ordinal.{u}).ToType => w (idx 1 0)) = w from
      funext fun i => congrArg w (by obtain ⟨k,rfl⟩ := (idx 1).surjective i; exact congrArg _ (Subsingleton.elim _ _))]
  · rintro ⟨x,h⟩
    exact ⟨_,h⟩

variable {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}

abbrev v (i : Fin 4) := idx.{u} 4 i
abbrev b := idx.{u} 1 0

lemma transfer (e : IsElementary aleph0 M j) (p : F ((↑(4 : ℕ) : Ordinal.{u}).ToType))
    (A B C E : ZFSet.{u}) :
    p.satisfies (fun x y => x ∈ y) (![A,B,C,E] ∘ (idx 4).symm) ↔
    p.satisfies (fun x y : M => x.val ∈ y.val) (j ∘ (![A,B,C,E] ∘ (idx 4).symm)) :=
  e _ (by simp) _ _

variable (e : IsElementary aleph0 M j)
include e
open Formula Sum

lemma memJ (A B : ZFSet.{u}) : A ∈ B ↔ (j A).val ∈ (j B).val := by
  simpa [Formula.satisfies, v] using transfer e (member (v 0) (v 1)) A B A B

lemma unionJ (A B C : ZFSet.{u}) (h : ∀ x ∈ A, x ∈ B ∨ x ∈ C) :
    ∀ x : M, x.val ∈ (j A).val → x.val ∈ (j B).val ∨ x.val ∈ (j C).val := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (both (neg (member (inr b) (inl (v 1)))) (neg (member (inr b) (inl (v 2)))))))) A B C A
  simp only [Formula.satisfies, satEx, satBoth, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply, v, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, not_exists, not_and, not_not] at t
  exact fun x hx => or_iff_not_imp_left.mpr (t.mp (fun y hy => (h y hy).resolve_left) x hx)

lemma interJ (A B C : ZFSet.{u}) (h : ∀ x ∈ A, x ∈ B → x ∈ C) :
    ∀ x : M, x.val ∈ (j A).val → x.val ∈ (j B).val → x.val ∈ (j C).val := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (both (member (inr b) (inl (v 1))) (neg (member (inr b) (inl (v 2)))))))) A B C A
  simp only [Formula.satisfies, satEx, satBoth, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply, v, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, not_exists, not_and, not_not] at t
  exact t.mp h

lemma uniqJ (A B C : ZFSet.{u}) (h : ∀ x ∈ A, B ∈ x → x = C) :
    ∀ x : M, x.val ∈ (j A).val → (j B).val ∈ x.val → x = j C := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (both (member (inl (v 1)) (inr b)) (neg (equal (inr b) (inl (v 2)))))))) A B C A
  simp only [Formula.satisfies, satEx, satBoth, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply, v, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, not_exists, not_and, not_not] at t
  exact t.mp h

lemma coverJ (A B C : ZFSet.{u}) (h : ∀ x ∈ A, x ∉ B → ∃ z ∈ C, x ∈ z) :
    ∀ x : M, x.val ∈ (j A).val → x.val ∉ (j B).val →
      ∃ z : M, z.val ∈ (j C).val ∧ x.val ∈ z.val := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (both (neg (member (inr b) (inl (v 1)))) (neg (ex
      (both (member (inr b) (inl (inl (v 2)))) (member (inl (inr b)) (inr b))))))))) A B C A
  simp only [Formula.satisfies, satEx, satBoth, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply, v, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, not_exists, not_and, not_forall, not_not, exists_prop] at t
  exact t.mp h

lemma emptyJ (x : M) : x.val ∉ (j ∅).val := by
  have t := transfer e (neg (ex (member (inr b) (inl (v 0))))) ∅ ∅ ∅ ∅
  simp [Formula.satisfies, satEx, v] at t
  exact t x x.property

lemma tagJ (A B : ZFSet.{u}) (h : ∀ x ∈ A, ∃ y ∈ B, y ∈ x) :
    ∀ x : M, x.val ∈ (j A).val → ∃ y : M, y.val ∈ (j B).val ∧ y.val ∈ x.val := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (neg (ex (both (member (inr b) (inl (inl (v 1)))) (member (inr b) (inl (inr b))))))))) A B A A
  simp [Formula.satisfies, satEx, satBoth, v] at t
  intro x hx
  obtain ⟨y,hy,hm,hyx⟩ := t.mp h x hx x.property
  exact ⟨⟨y,hm⟩,hy,hyx⟩

lemma singleJ (A B : ZFSet.{u}) (h : ∀ x ∈ A, x = B) :
    ∀ x : M, x.val ∈ (j A).val → x = j B := by
  have t := transfer e (neg (ex (both (member (inr b) (inl (v 0)))
    (neg (equal (inr b) (inl (v 1))))))) A B A A
  simp [Formula.satisfies, satEx, satBoth, v] at t
  exact fun x hx => t.mp h x hx x.property
omit e

structure Measure (κ : Cardinal.{u}) (I : Type u) where
  L : (I → Prop) → Prop
  all : ∀ {p}, (∀ i, p i) → L p
  some : ∀ {p}, L p → ∃ i, p i
  meet : ∀ {p q r}, L p → L q → (∀ i, p i → q i → r i) → L r
  neg : ∀ {p}, ¬ L p → L (fun i => ¬ p i)
  pick : ∀ {o : Ordinal.{u}}, o.card < κ → ∀ p : I → o.ToType → Prop,
    L (fun i => ∃ k, p i k) → ∃ k, L (fun i => p i k)

open Ordinal
def pt {o : Ordinal.{u}} (i : o.ToType) := i.toOrd.val.toZFSet

lemma pt_inj {o : Ordinal.{u}} : Function.Injective (@pt o) :=
  fun _ _ h => ToType.mk.symm.injective (Subtype.ext (toZFSet_injective h))

lemma pts {o : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ o.toZFSet ↔ ∃ i : o.ToType, pt i = x := by
  rw [mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ToType.mk ⟨a,ha⟩, by simp [pt, ToType.toOrd]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,i.toOrd.property,rfl⟩

def code {o : Ordinal.{u}} (p : o.ToType → Prop) :=
  ZFSet.range (fun i : Subtype p => pt i.val)

lemma inCode {o : Ordinal.{u}} {p : o.ToType → Prop} {x : ZFSet.{u}} :
    x ∈ code p ↔ ∃ i, p i ∧ pt i = x := by
  simp [code, ZFSet.mem_range]

lemma derive {κ : Cardinal.{u}} (h : HasEmbedding κ aleph0) :
    ∃ U : Measure κ κ.ord.ToType, ∀ i : κ.ord.ToType, ¬ U.L (fun k => pt k = pt i) := by
  obtain ⟨M,j,tr,⟨moved,fix⟩,e⟩ := h
  let K := κ.ord.toZFSet
  have fixed : ∀ x ∈ K, (j x).val = x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp hx
    exact fix a ha
  obtain ⟨s,hs,hn⟩ : ∃ s ∈ (j K).val, s ∉ K := by
    by_contra! h
    apply moved
    apply ZFSet.ext
    intro x
    refine ⟨h x, fun hx => ?_⟩
    simpa only [fixed x hx] using (memJ e x K).mp hx
  let S : M := ⟨s,tr (j K).property hs⟩
  let L := fun p : κ.ord.ToType → Prop => s ∈ (j (code p)).val
  refine ⟨⟨L,?_,?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    refine interJ e K K (code p) ?_ S hs hs
    intro x hx _
    obtain ⟨i,rfl⟩ := pts.mp hx
    exact inCode.mpr ⟨i,hp i,rfl⟩
  · intro p hp
    by_contra! h
    apply emptyJ e S
    refine interJ e (code p) (code p) ∅ ?_ S hp hp
    intro x hx _
    obtain ⟨i,hi,_⟩ := inCode.mp hx
    exact (h i hi).elim
  · intro p q r hp hq hr
    refine interJ e (code p) (code q) (code r) ?_ S hp hq
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := inCode.mp hx
    obtain ⟨k,hk,hki⟩ := inCode.mp hy
    cases pt_inj hki
    exact inCode.mpr ⟨_,hr _ hi hk,rfl⟩
  · intro p hp
    refine (unionJ e K (code p) (code (fun i => ¬ p i)) ?_ S hs).resolve_left hp
    intro x hx
    obtain ⟨i,rfl⟩ := pts.mp hx
    by_cases h : p i
    · exact Or.inl (inCode.mpr ⟨i,h,rfl⟩)
    · exact Or.inr (inCode.mpr ⟨i,h,rfl⟩)
  · intro o ho p hp
    let B := o.toZFSet
    have hb : B ∈ K := toZFSet_mem_toZFSet_iff.mpr (Cardinal.lt_ord.mpr ho)
    have ns : s ∉ (j B).val := by
      rw [fixed B hb]
      exact fun h => hn ((ZFSet.isOrdinal_toZFSet κ.ord).isTransitive B hb h)
    let T := fun k : o.ToType => insert (pt k) (code (fun i => p i k ∧ pt i ∉ B))
    let C := ZFSet.range T
    have ht (k : o.ToType) : pt k ∈ B := pts.mpr ⟨k,rfl⟩
    obtain ⟨z,hz,hxz⟩ := coverJ e (code (fun i => ∃ k, p i k)) B C (by
      intro x hx hn
      obtain ⟨i,⟨k,hk⟩,rfl⟩ := inCode.mp hx
      exact ⟨T k,ZFSet.mem_range_self k,ZFSet.mem_insert_of_mem _ (inCode.mpr ⟨i,⟨hk,hn⟩,rfl⟩)⟩)
      S hp ns
    obtain ⟨y,hy,hyz⟩ := tagJ e C B (by
      intro x hx
      obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨pt k,ht k,ZFSet.mem_insert _ _⟩) z hz
    rw [fixed B hb] at hy
    obtain ⟨k,hk⟩ := pts.mp hy
    have fy : (j (pt k)).val = y.val :=
      (fixed _ ((ZFSet.isOrdinal_toZFSet κ.ord).isTransitive B hb (ht k))).trans hk
    rw [← fy] at hyz
    have zz := uniqJ e C (pt k) (T k) (by
      intro x hx h
      obtain ⟨l,rfl⟩ := ZFSet.mem_range.mp hx
      rcases ZFSet.mem_insert_iff.mp h with h|h
      · rw [pt_inj h]
      · obtain ⟨i,⟨_,hi⟩,he⟩ := inCode.mp h
        exact (hi (he.symm ▸ ht k)).elim) z hz hyz
    rw [zz] at hxz
    refine ⟨k,(unionJ e (T k) B (code (fun i => p i k)) ?_ S hxz).resolve_left ns⟩
    intro x hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl|h
    · exact Or.inl (ht k)
    · obtain ⟨i,⟨hi,_⟩,rfl⟩ := inCode.mp h
      exact Or.inr (inCode.mpr ⟨i,hi,rfl⟩)
  · intro i hi
    have h := singleJ e (code (fun k : κ.ord.ToType => pt k = pt i)) (pt i) (by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := inCode.mp hx
      exact hk) S hi
    have hh : pt i ∈ K := pts.mpr ⟨i,rfl⟩
    apply hn
    change S.val ∈ K
    rw [h,fixed _ hh]
    exact hh

namespace Measure
variable {κ : Cardinal.{u}} {I : Type u} (U : Measure κ I)
abbrev Fn (I : Type u) := I → ZFSet.{u}
def R (f g : Fn I) := U.L (fun i => f i ∈ g i)
def Eqv (f g : Fn I) := U.L (fun i => f i = g i)

lemma mono {p q : I → Prop} (hp : U.L p) (h : ∀ i, p i → q i) : U.L q :=
  U.meet hp hp (fun i hi _ => h i hi)

lemma every {o : Ordinal.{u}} (ho : o.card < κ) (p : I → o.ToType → Prop) :
    U.L (fun i => ∀ k, p i k) ↔ ∀ k, U.L (fun i => p i k) := by
  refine ⟨fun h k => U.mono h (fun i hi => hi k), fun h => ?_⟩
  by_contra hn
  obtain ⟨k,hk⟩ := U.pick ho (fun i k => ¬ p i k)
    (U.mono (U.neg hn) (fun _ hi => not_forall.mp hi))
  obtain ⟨_,hf⟩ := U.some (U.meet (h k) hk (r := fun _ => False) (fun _ a b => b a))
  exact hf

lemma wf (hκ : aleph0 < κ) : WellFounded U.R := by
  classical
  constructor
  intro f
  by_contra h
  let B := {g : Fn I // ¬ Acc U.R g}
  have nextBad (g : B) : ∃ t : B, U.R t.val g.val := by
    by_contra! hh
    exact g.property (Acc.intro _ (fun t ht => by
      by_contra hn
      exact hh ⟨t,hn⟩ ht))
  let a : ℕ → B := Nat.rec ⟨f,h⟩ (fun _ g => (nextBad g).choose)
  have step (n : ℕ) : U.R (a (n+1)).val (a n).val := (nextBad (a n)).choose_spec
  let E : ℕ ≃ (Ordinal.omega0.{u}).ToType :=
    Classical.choice (Cardinal.lift_mk_eq'.mp (by simp))
  obtain ⟨i,hi⟩ := U.some ((U.every (o := Ordinal.omega0) (by simpa using hκ)
    (fun i k => (a (E.symm k + 1)).val i ∈ (a (E.symm k)).val i)).mpr
      (fun k => step (E.symm k)))
  obtain ⟨x,⟨n,rfl⟩,hm⟩ := ZFSet.mem_wf.has_min (Set.range (fun n => (a n).val i))
    ⟨_,0,rfl⟩
  exact hm _ ⟨n+1,rfl⟩ (by simpa using hi (E n))

abbrev Bounded (f : Fn I) := {g : ∀ i, (insert (∅ : ZFSet) (f i) : ZFSet) //
  U.R (fun i => (g i).val) f}

variable (hκ : aleph0 < κ)
include hκ

def col (f : Fn I) : ZFSet.{u} :=
  (U.wf hκ).fix (C := fun _ => ZFSet.{u}) (fun t rec =>
    ZFSet.range (fun g : U.Bounded t => rec _ g.property)) f

lemma unfoldCol (f : Fn I) (x : ZFSet.{u}) : x ∈ U.col hκ f ↔
    ∃ g : U.Bounded f, U.col hκ (fun i => (g.val i).val) = x := by
  unfold col
  rw [WellFounded.fix_eq, ZFSet.mem_range]

lemma congrCol {f g : Fn I} (h : U.Eqv f g) : U.col hκ f = U.col hκ g := by
  classical
  induction f using (U.wf hκ).induction generalizing g with
  | h f ih =>
    apply ZFSet.ext
    intro x
    have aux (a b : Fn I) (hab : U.Eqv a b)
        (ind : ∀ t, U.R t a → ∀ {w}, U.Eqv t w → U.col hκ t = U.col hκ w)
        (hx : x ∈ U.col hκ a) : x ∈ U.col hκ b := by
      obtain ⟨t,rfl⟩ := (U.unfoldCol hκ a x).mp hx
      let v := fun i => (t.val i).val
      have hv : U.R v b := U.meet t.property hab (fun i hi he => he ▸ hi)
      let w : ∀ i, (insert (∅ : ZFSet) (b i) : ZFSet) := fun i =>
        if hi : v i ∈ b i then ⟨v i,ZFSet.mem_insert_of_mem _ hi⟩ else ⟨∅,ZFSet.mem_insert _ _⟩
      have hw : U.Eqv v (fun i => (w i).val) :=
        U.mono hv (fun i hi => by simp [w,hi])
      exact (U.unfoldCol hκ b _).mpr ⟨⟨w,U.meet hv hw (fun i hi he => he ▸ hi)⟩,
        (ind v t.property hw).symm⟩
    refine ⟨aux f g h ih, aux g f (U.mono h (fun _ hi => hi.symm)) ?_⟩
    intro t ht w hw
    exact ih t (U.meet ht h (fun i hi he => he.symm ▸ hi)) hw

lemma memCol (f : Fn I) (x : ZFSet.{u}) : x ∈ U.col hκ f ↔
    ∃ g, U.R g f ∧ U.col hκ g = x := by
  classical
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := (U.unfoldCol hκ f x).mp hx
    exact ⟨_,t.property,ht⟩
  · rintro ⟨v,hv,rfl⟩
    let w : ∀ i, (insert (∅ : ZFSet) (f i) : ZFSet) := fun i =>
      if hi : v i ∈ f i then ⟨v i,ZFSet.mem_insert_of_mem _ hi⟩ else ⟨∅,ZFSet.mem_insert _ _⟩
    have hw : U.Eqv v (fun i => (w i).val) :=
      U.mono hv (fun i hi => by simp [w,hi])
    exact (U.unfoldCol hκ f _).mpr ⟨⟨w,U.meet hv hw (fun i hi he => he ▸ hi)⟩,
      (U.congrCol hκ hw).symm⟩

omit hκ in
lemma chooseL {A : Type (u+1)} [Nonempty A] (p : I → A → Prop)
    (h : U.L (fun i => ∃ x, p i x)) : ∃ f : I → A, U.L (fun i => p i (f i)) := by
  classical
  exact ⟨fun i => Classical.epsilon (p i), U.mono h (fun i hi => Classical.epsilon_spec hi)⟩

omit hκ in
lemma extR (f g : Fn I) (h : ∀ t, U.R t f ↔ U.R t g) : U.Eqv f g := by
  have sub (a b : Fn I) (hab : ∀ t, U.R t a → U.R t b) :
      U.L (fun i => ∀ x ∈ a i, x ∈ b i) := by
    by_contra hn
    obtain ⟨t,ht⟩ := U.chooseL (fun i x => x ∈ a i ∧ x ∉ b i)
      (U.mono (U.neg hn) (fun i hi => by push Not at hi; exact hi))
    have hb := hab t (U.mono ht (fun i hi => hi.1))
    obtain ⟨_,hf⟩ := U.some (U.meet ht hb (r := fun _ => False) (fun _ a b => a.2 b))
    exact hf
  exact U.meet (sub f g (fun t => (h t).mp)) (sub g f (fun t => (h t).mpr))
    (fun i a b => ZFSet.ext (fun x => ⟨a x,b x⟩))

lemma eqCol (f g : Fn I) : U.col hκ f = U.col hκ g ↔ U.Eqv f g := by
  refine ⟨?_,U.congrCol hκ⟩
  induction f using (U.wf hκ).induction generalizing g with
  | h f ih =>
    intro he
    apply U.extR
    intro t
    constructor
    · intro ht
      have hm := (U.memCol hκ f _).mpr ⟨t,ht,rfl⟩
      rw [he] at hm
      obtain ⟨w,hw,heq⟩ := (U.memCol hκ g _).mp hm
      exact U.meet hw (ih t ht w heq.symm) (fun i hi hi' => hi'.symm ▸ hi)
    · intro ht
      have hm := (U.memCol hκ g _).mpr ⟨t,ht,rfl⟩
      rw [← he] at hm
      obtain ⟨w,hw,heq⟩ := (U.memCol hκ f _).mp hm
      exact U.meet hw (ih w hw t heq) (fun i hi hi' => hi' ▸ hi)

lemma relCol (f g : Fn I) : U.col hκ f ∈ U.col hκ g ↔ U.R f g := by
  rw [U.memCol hκ]
  constructor
  · rintro ⟨t,ht,he⟩
    exact U.meet ht ((U.eqCol hκ t f).mp he) (fun i hi he => he ▸ hi)
  · exact fun h => ⟨_,h,rfl⟩

def model : Set ZFSet.{u} := Set.range (U.col hκ)
def valOf (f : Fn I) : U.model hκ := ⟨_,f,rfl⟩

lemma onto (x : U.model hκ) : ∃ f, U.valOf hκ f = x := by
  obtain ⟨f,h⟩ := x.property
  exact ⟨f,Subtype.ext h⟩

lemma los {Δ : Type u} (p : Formula κ Δ) (a : I → Δ → ZFSet.{u}) :
    p.satisfies (fun x y : U.model hκ => x.val ∈ y.val)
      (fun x => U.valOf hκ (fun i => a i x)) ↔
    U.L (fun i => p.satisfies (fun x y => x ∈ y) (a i)) := by
  classical
  induction p with
  | equal x y =>
    rw [Formula.satisfies, Subtype.ext_iff]
    simp only [Formula.satisfies, valOf, U.eqCol hκ, Eqv]
  | member x y =>
    simp only [Formula.satisfies, valOf, U.relCol hκ, R]
  | neg p ih =>
    simp only [Formula.satisfies, ih]
    refine ⟨fun h => U.neg h, fun h hp => ?_⟩
    obtain ⟨_,hf⟩ := U.some (U.meet h hp (r := fun _ => False) (fun _ a b => a b))
    exact hf
  | conj o ho parts ih =>
    simp only [Formula.satisfies, ih, U.every ho]
  | @existsBlock Δ o ho body ih =>
    simp only [Formula.satisfies]
    have step (w : I → o.ToType → ZFSet.{u}) := ih (fun i => Sum.elim (a i) (w i))
    have aux (w : I → o.ToType → ZFSet.{u}) :
        (fun x => U.valOf hκ (fun i => Sum.elim (a i) (w i) x)) =
        Sum.elim (fun x => U.valOf hκ (fun i => a i x))
          (fun k => U.valOf hκ (fun i => w i k)) := by
      funext x
      cases x <;> rfl
    simp only [aux] at step
    constructor
    · rintro ⟨v,hv⟩
      choose t ht using fun k => U.onto hκ (v k)
      have hh := step (fun i k => t k i)
      simp only [ht] at hh
      exact U.mono (hh.mp hv) (fun i hi => ⟨_,hi⟩)
    · intro h
      obtain ⟨w,hw⟩ := U.chooseL (fun i v =>
        body.satisfies (fun x y => x ∈ y) (Sum.elim (a i) v)) h
      exact ⟨_,(step w).mpr hw⟩

def emb (x : ZFSet.{u}) := U.valOf hκ (fun _ => x)

lemma elementary : IsElementary κ (U.model hκ) (U.emb hκ) := by
  intro o _ p a
  refine Iff.trans ?_ (U.los hκ p (fun _ => a)).symm
  exact ⟨fun h => U.all (fun _ => h),fun h => (U.some h).choose_spec⟩

lemma fixed (o : Ordinal.{u}) (ho : o < κ.ord) :
    (U.emb hκ o.toZFSet).val = o.toZFSet := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    apply ZFSet.ext
    intro x
    change x ∈ U.col hκ (fun _ => o.toZFSet) ↔ _
    rw [U.memCol hκ]
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨k,hk⟩ := U.pick (Cardinal.lt_ord.mp ho) (fun i k => pt k = g i)
        (U.mono hg (fun _ hi => pts.mp hi))
      rw [← U.congrCol hκ (f := fun _ => pt k) (g := g) hk]
      change (U.emb hκ k.toOrd.val.toZFSet).val ∈ _
      rw [ih _ k.toOrd.property (k.toOrd.property.trans ho)]
      exact toZFSet_mem_toZFSet_iff.mpr k.toOrd.property
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp hx
      exact ⟨fun _ => a.toZFSet,U.all (fun _ => toZFSet_mem_toZFSet_iff.mpr ha),
        ih a ha (ha.trans ho)⟩

lemma build (U : Measure κ κ.ord.ToType)
    (hn : ∀ i : κ.ord.ToType, ¬ U.L (fun k => pt k = pt i)) : HasEmbedding κ κ := by
  refine ⟨U.model hκ,U.emb hκ,?_,⟨?_,U.fixed hκ⟩,U.elementary hκ⟩
  · intro x y hy hx
    obtain ⟨f,rfl⟩ := hy
    obtain ⟨g,_,hg⟩ := (U.memCol hκ f x).mp hx
    exact ⟨g,hg⟩
  · intro he
    have hm : U.col hκ pt ∈ (U.emb hκ κ.ord.toZFSet).val :=
      (U.relCol hκ pt (fun _ => κ.ord.toZFSet)).mpr
        (U.all (fun i => pts.mpr ⟨i,rfl⟩))
    rw [he] at hm
    obtain ⟨i,hi⟩ := pts.mp hm
    apply hn i
    apply (U.eqCol hκ pt (fun _ => pt i)).mp
    exact hi.symm.trans (U.fixed hκ _ i.toOrd.property).symm

end Measure

lemma weaken {κ : Cardinal.{u}} (h : κ ≤ aleph0) {Δ : Type u} (p : Formula κ Δ) :
    ∃ q : F Δ, ∀ (T : Type (u+1)) (r : T → T → Prop) (a : Δ → T),
      p.satisfies r a ↔ q.satisfies r a := by
  induction p with
  | equal x y => exact ⟨.equal x y, fun _ _ _ => by simp [Formula.satisfies]⟩
  | member x y => exact ⟨.member x y, fun _ _ _ => by simp [Formula.satisfies]⟩
  | neg p ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.neg q,fun _ _ _ => by simp only [Formula.satisfies,hq]⟩
  | conj o ho parts ih =>
    choose q hq using ih
    exact ⟨.conj o (ho.trans_le h) q,fun _ _ _ => by simp only [Formula.satisfies,hq]⟩
  | existsBlock o ho body ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.existsBlock o (ho.trans_le h) q,fun _ _ _ => by simp only [Formula.satisfies,hq]⟩

end
end Aux289

theorem OMA.solution : type_of% @OMA.S_mo_289876.main := by
  intro κ h
  rcases le_or_gt κ aleph0 with hk | hk
  · obtain ⟨M,j,tr,cp,e⟩ := h
    refine ⟨M,j,tr,cp,?_⟩
    intro o ho p a
    obtain ⟨q,hq⟩ := Aux289.weaken hk p
    rw [hq, hq]
    exact e o (ho.trans_le hk) q a
  · obtain ⟨U,hn⟩ := Aux289.derive h
    exact Aux289.Measure.build hk U hn
