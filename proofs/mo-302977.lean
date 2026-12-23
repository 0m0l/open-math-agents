import OMAStatements.S_mo_302977
import Mathlib

-- Problem: mo-302977
-- Upstream: https://mathoverflow.net/questions/302977
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302977
open OMA.S_mo_302977

lemma closed {K : Type} {A : S_mo_302977.Real → Prop} :
    IsKappaSuslin K A ↔ ∃ F : S_mo_302977.Real → (Nat → K) → Prop,
      IsClosedProd K F ∧ ∀ x, A x ↔ ∃ f, F x f := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨IsBranch T, ?_, h⟩
    intro x f H n
    obtain ⟨y,g,e,b⟩ := H n
    convert b n using 1
    exact funext fun i => Prod.ext (e i).1.symm (e i).2.symm
  · rintro ⟨F,c,h⟩
    let T : S_mo_302977.Tree K := {
      mem := fun n s => ∃ y g, (∀ i : Fin n, (y i.val, g i.val) = s i) ∧ F y g
      prefix_closed := by
        rintro n s ⟨y,g,e,b⟩
        exact ⟨y,g,fun i => e i.castSucc,b⟩ }
    refine ⟨T, fun x => (h x).trans ?_⟩
    constructor
    · rintro ⟨f,b⟩
      exact ⟨f,fun _ => ⟨x,f,fun _ => rfl,b⟩⟩
    · rintro ⟨f,b⟩
      refine ⟨f,c x f fun n => ?_⟩
      obtain ⟨y,g,e,d⟩ := b n
      exact ⟨y,g,fun i => Prod.mk.inj (e i),d⟩

lemma indexed {K : Type} (E : K → S_mo_302977.Real) (A : S_mo_302977.Real → Prop)
    (h : ∀ x, A x → ∃ k, E k = x) : IsKappaSuslin K A := by
  apply closed.mpr
  refine ⟨fun x f => E (f 0) = x ∧ A (E (f 0)), ?_, ?_⟩
  · intro x f H
    constructor
    · funext i
      obtain ⟨y,g,e,rfl,_⟩ := H (i+1)
      rw [← (e ⟨0,by omega⟩).2]
      exact (e ⟨i,by omega⟩).1
    · obtain ⟨y,g,e,_,a⟩ := H 1
      rwa [← show g 0 = f 0 from (e 0).2]
  · intro x
    constructor
    · intro a
      obtain ⟨k,rfl⟩ := h x a
      exact ⟨fun _ => k,rfl,a⟩
    · rintro ⟨f,rfl,a⟩
      exact a

lemma both {K L : Type} {A B : S_mo_302977.Real → Prop}
    (u : IsKappaSuslin K A) (v : IsKappaSuslin L B) :
    IsKappaSuslin (K × L) (fun x => A x ∧ B x) ∧
    IsKappaSuslin (Sum K L) (fun x => A x ∨ B x) := by
  obtain ⟨F,c,h⟩ := closed.mp u
  obtain ⟨G,d,k⟩ := closed.mp v
  constructor
  · apply closed.mpr
    refine ⟨fun x f => F x (Prod.fst ∘ f) ∧ G x (Prod.snd ∘ f), ?_, ?_⟩
    · intro x f H
      constructor
      · apply c
        intro n
        obtain ⟨y,g,e,a,_⟩ := H n
        exact ⟨y,_,fun i => ⟨(e i).1,congrArg Prod.fst (e i).2⟩,a⟩
      · apply d
        intro n
        obtain ⟨y,g,e,_,b⟩ := H n
        exact ⟨y,_,fun i => ⟨(e i).1,congrArg Prod.snd (e i).2⟩,b⟩
    · intro x
      rw [h,k]
      constructor
      · rintro ⟨⟨f,a⟩,g,b⟩
        exact ⟨fun i => (f i,g i),a,b⟩
      · rintro ⟨f,a,b⟩
        exact ⟨⟨_,a⟩,_,b⟩
  · apply closed.mpr
    let P := fun (x : S_mo_302977.Real) (f : Nat → Sum K L) (s : Sum K L) =>
      Sum.elim (fun a => F x (Sum.elim id (fun _ => a) ∘ f))
        (fun b => G x (Sum.elim (fun _ => b) id ∘ f)) s
    refine ⟨fun x f => P x f (f 0), ?_, ?_⟩
    · intro x f H
      cases t : f 0 with
      | inl a =>
        apply c
        intro n
        obtain ⟨y,g,e,b⟩ := H (n+1)
        rw [(e ⟨0,by omega⟩).2,t] at b
        exact ⟨y,Sum.elim id (fun _ => a) ∘ g,fun i =>
          ⟨(e i.castSucc).1,congrArg (Sum.elim id (fun _ => a)) (e i.castSucc).2⟩,b⟩
      | inr a =>
        apply d
        intro n
        obtain ⟨y,g,e,b⟩ := H (n+1)
        rw [(e ⟨0,by omega⟩).2,t] at b
        exact ⟨y,Sum.elim (fun _ => a) id ∘ g,fun i =>
          ⟨(e i.castSucc).1,congrArg (Sum.elim (fun _ => a) id) (e i.castSucc).2⟩,b⟩
    · intro x
      rw [h,k]
      constructor
      · rintro (⟨f,a⟩|⟨f,a⟩)
        · exact ⟨Sum.inl ∘ f,a⟩
        · exact ⟨Sum.inr ∘ f,a⟩
      · rintro ⟨f,a⟩
        cases t : f 0 with
        | inl z => rw [t] at a; exact Or.inl ⟨Sum.elim id (fun _ => z) ∘ f,a⟩
        | inr z => rw [t] at a; exact Or.inr ⟨Sum.elim (fun _ => z) id ∘ f,a⟩

lemma invPair (a b : Nat) : unpair (pair a b) = (a,b) := by
  induction e : pair a b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    cases b with
    | succ b =>
      have p : pair a (b+1) = pair (a+1) b + 1 := by
        unfold pair
        rw [show a + (b+1) = a+1+b by omega]
        omega
      rw [← e,p,unpair,ih _ (by omega) (a+1) b rfl]
    | zero =>
      cases a with
      | zero => subst n; rfl
      | succ a =>
        have p : pair (a+1) 0 = pair 0 a + 1 := by
          simp only [pair,Nat.add_zero,Nat.zero_add]
          rw [show (a+1)*(a+1+1) = a*(a+1)+2*(a+1) by ring]
          omega
        rw [← e,p,unpair,ih _ (by omega) 0 a rfl]

lemma invSeq (l : List Nat) : uncodeSeq (codeSeq l) = l := by
  suffices ∀ f, codeSeq l ≤ f → uncodeSeqAux f (codeSeq l) = l from this _ le_rfl
  induction l with
  | nil => intro f _; cases f <;> rfl
  | cons a l ih =>
    rintro (_|f) h
    · simp [codeSeq] at h
    rw [codeSeq,uncodeSeqAux,invPair]
    exact congrArg (List.cons a) (ih f (by simp only [codeSeq,pair] at h; omega))

def readTree (T : DecTree3) (l : List Nat) : Bool :=
  T.mem l.length fun i =>
    let p := unpair (l.get i)
    (p.1,unpair p.2)

lemma read_ok (T : DecTree3) (n : Nat) (s : Fin n → Nat × Nat × Nat) :
    readTree T (uncodeSeq (codePrefix3 n s)) = T.mem n s := by
  rw [codePrefix3,invSeq]
  let f := fun i => pair (s i).1 (pair (s i).2.1 (s i).2.2)
  change readTree T ((List.finRange n).map f) = _
  generalize e : (List.finRange n).map f = l
  have len : n = l.length := by simp [← e]
  have get : ∀ i : Fin n, l[i.val]'(by omega) = f i := by
    intro i
    subst l
    simp
  subst n
  unfold readTree
  apply congrArg
  funext i
  simp only [List.get_eq_getElem,get,f,invPair]

lemma universal (A) (h : IsSigma12 A) : ∃ c, ∀ x, A x ↔ univSigma12 c x := by
  obtain ⟨T,h⟩ := h
  let c := fun m => if readTree T (uncodeSeq m) then 0 else 1
  refine ⟨c,fun x => (h x).trans ?_⟩
  apply exists_congr
  intro y
  apply not_congr
  apply exists_congr
  intro z
  constructor
  · intro b n
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    simp only [c,read_ok]
    exact if_pos (b i.val)
  · intro b n
    have e := of_decide_eq_true (List.all_eq_true.mp (b n) (Fin.last n) (List.mem_finRange _))
    simpa [c,read_ok] using e

def bad (T : DecTree2) : DecTree3 where
  mem n s := decide (∀ i : Fin n, (s ⟨0,Nat.zero_lt_of_lt i.isLt⟩).2.2 = i.val →
    T.mem i.val (fun j => ((s ⟨j.val,by omega⟩).1,(s ⟨j.val,by omega⟩).2.1)) = false)
  prefix_closed := by
    intro n s h
    apply decide_eq_true
    intro i
    exact of_decide_eq_true h i.castSucc

lemma analytic (A) (h : IsSigma11 A) : IsSigma12 A := by
  obtain ⟨T,h⟩ := h
  refine ⟨bad T,fun x => (h x).trans (exists_congr fun y => ?_)⟩
  constructor
  · rintro b ⟨z,d⟩
    have e := of_decide_eq_true (d (z 0 + 1)) (Fin.last (z 0)) rfl
    exact Bool.noConfusion ((b (z 0)).symm.trans e)
  · intro b n
    apply Bool.eq_true_of_not_eq_false
    intro e
    apply b
    refine ⟨fun _ => n,fun m => decide_eq_true ?_⟩
    intro i hi
    change n = i.val at hi
    subst n
    exact e

def ready : WOrd → Prop
  | .zero => True
  | .succ a => Acc WOrdLt a
  | .lim f => ∀ n, Acc WOrdLt (f n)

lemma below {a b} (h : WOrdLt a b) : ready b → Acc WOrdLt a := by
  induction h with
  | step_succ => exact id
  | step_lim f n => exact fun h => h n
  | trans h _ _ ih => exact fun r => (ih r).inv h

lemma wf : WellFounded WOrdLt := by
  constructor
  intro a
  apply Acc.intro
  suffices ready a from fun _ h => below h this
  induction a with
  | zero => trivial
  | succ a ih => exact Acc.intro a fun _ h => below h ih
  | lim f ih => exact fun n => Acc.intro _ fun _ h => below h (ih n)

variable (T : DecTree3) (x y : S_mo_302977.Real)

def valid (l : List Nat) := T.mem l.length fun i => (x i.val,y i.val,l.get i)
lemma valid_eq (l : List Nat) (n : Nat) (e : l.length = n) :
    valid T x y l = T.mem n (fun i => (x i.val,y i.val,l.get ⟨i.val,by omega⟩)) := by
  subst n
  rfl

lemma step (u : List Nat) (a : Nat) :
    treeStep T x y (u ++ [a]) u ↔ valid T x y (u ++ [a]) = true := by
  rw [valid_eq T x y _ (u.length+1) (by simp)]
  constructor
  · rintro ⟨b,e,h⟩
    have : a = b := by simpa using e
    subst b
    exact h
  · exact fun h => ⟨a,rfl,h⟩


noncomputable def rank (w : WellFounded (treeStep T x y)) : List Nat → WOrd :=
  w.fix fun u recCall => WOrd.lim fun a =>
    if h : valid T x y (u ++ [a]) = true then
      recCall _ ((step T x y u a).mpr h) else WOrd.zero

lemma down (w : WellFounded (treeStep T x y)) (u : List Nat) (a : Nat)
    (h : valid T x y (u ++ [a]) = true) :
    WOrdLt (rank T x y w (u ++ [a])) (rank T x y w u) := by
  unfold rank
  rw [WellFounded.fix_eq w _ u]
  apply (show ∀ (f : Nat → WOrd) (b : WOrd), f a = b → WOrdLt b (.lim f)
    from fun f b e => e ▸ WOrdLt.step_lim f a)
  simp only [h,dif_pos]

lemma reprTree :
    treeProj (shoenfieldTree T) x ↔ ∃ z, WellFounded (treeStep T x z) := by
  constructor
  · rintro ⟨f,b⟩
    let z := fun n => (f n).1
    let r := fun l => (f (codeSeq l)).2
    refine ⟨z,Subrelation.wf ?_ (InvImage.wf r wf)⟩
    rintro v u ⟨a,rfl,h⟩
    have p := (step T x z u a).mp ⟨a,rfl,h⟩
    let n := codeSeq u + codeSeq (u ++ [a]) + (u ++ [a]).length + 1
    have q := b n ⟨codeSeq u,by unfold n; omega⟩
      ⟨codeSeq (u ++ [a]),by unfold n; omega⟩ a
    simp only [invSeq] at q
    apply q trivial (by unfold n; omega)
    change valid T x z (uncodeSeq (codeSeq (u ++ [a]))) = true
    rwa [invSeq]
  · rintro ⟨z,w⟩
    refine ⟨fun i => (z i,rank T x z w (uncodeSeq i)),?_⟩
    intro n i j a e hl h
    change valid T x z (uncodeSeq j.val) = true at h
    change WOrdLt (rank T x z w (uncodeSeq j.val)) (rank T x z w (uncodeSeq i.val))
    rw [e] at h ⊢
    exact down T x z w _ a h

lemma noPath (w : WellFounded (treeStep T x y)) : ¬ ∃ z, IsDecBranch3 T x y z := by
  rintro ⟨z,h⟩
  let f := fun n => List.ofFn fun i : Fin n => z i.val
  have d : ∀ n, treeStep T x y (f (n+1)) (f n) := by
    intro n
    have e : f (n+1) = f n ++ [z n] := by unfold f; rw [List.ofFn_succ',List.concat_eq_append]; rfl
    rw [e,step,← e,valid_eq T x y _ n.succ (by simp [f])]
    simpa only [f,List.get_eq_getElem,List.getElem_ofFn] using h (n+1)
  suffices ∀ l, Acc (treeStep T x y) l → ∀ n, l = f n → False from
    this _ (w.apply (f 0)) 0 rfl
  intro l a
  induction a with
  | intro l _ ih =>
    rintro n rfl
    exact ih _ (d n) (n+1) rfl

lemma enumSus (K A) (h : IsWellOrderedIndexed K A) : IsKappaSuslin K A := by
  obtain ⟨E,e⟩ := h
  exact indexed E A fun x => (e x).mp

lemma allSus (K : Type) (h : ∃ E : K → S_mo_302977.Real, ∀ x, ∃ a, E a = x)
    (A) : IsKappaSuslin K A := by
  obtain ⟨E,e⟩ := h
  exact indexed E A fun x _ => e x

lemma diag : ¬ IsSigma12 diagPi12 := by
  intro h
  obtain ⟨c,e⟩ := universal _ h
  exact iff_not_self (e c).symm

end OMA.Aux_mo_302977

open OMA.Aux_mo_302977 OMA.S_mo_302977

theorem OMA.solution : type_of% @OMA.S_mo_302977.main := by
  refine ⟨⟨fun _ _ => closed,?_,fun _ _ _ _ => both,enumSus,allSus⟩,
    ⟨analytic,?_,universal,diag,fun K s h => diag (s _ (allSus K h _)),
      fun K s A h e => h (s A (enumSus K A e))⟩,
    ⟨wf,fun T x => ⟨reprTree T x,?_⟩⟩,fun T => analytic _ ⟨T,fun _ => Iff.rfl⟩,
    fun s => diag (s _ (allSus _ ⟨id,fun x => ⟨x,rfl⟩⟩ _))⟩
  · intro K L i r e A h
    obtain ⟨F,c,p⟩ := closed.mp h
    apply closed.mpr
    refine ⟨fun x f => F x (r ∘ f),?_,fun x => (p x).trans ?_⟩
    · intro x f H
      apply c
      intro n
      obtain ⟨y,g,d,b⟩ := H n
      exact ⟨y,r ∘ g,fun j => ⟨(d j).1,congrArg r (d j).2⟩,b⟩
    · constructor
      · rintro ⟨f,b⟩
        exact ⟨i ∘ f,by simpa [Function.comp_def,e] using b⟩
      · rintro ⟨f,b⟩
        exact ⟨_,b⟩
  · rintro A ⟨B,⟨T,h⟩,p⟩
    let U : DecTree3 := {
      mem := fun n s => T.mem n fun i => ((s i).1,(s i).2.2)
      prefix_closed := fun n s => T.prefix_closed n (fun i => ((s i).1,(s i).2.2)) }
    refine ⟨U,fun x => ?_⟩
    rw [p,h]
    exact ⟨fun b => ⟨fun _ => 0,b⟩,fun ⟨_,b⟩ => b⟩
  · intro h
    obtain ⟨y,w⟩ := (reprTree T x).mp h
    exact ⟨y,noPath T x y w⟩
