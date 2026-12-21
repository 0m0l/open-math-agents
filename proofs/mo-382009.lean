import OMAStatements.S_mo_382009
import Mathlib

-- Problem: mo-382009
-- Upstream: https://mathoverflow.net/questions/382009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_382009
namespace OMA.Aux_mo_382009

variable {G X : Type} {L : RelLang} (A : GroupAct G X) (M : StructIn L X)

lemma cancelL (g : G) (x : X) : A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.mul_left_inv, A.act_one]

lemma cancelR (g : G) (x : X) : A.act g (A.act (A.inv g) x) = x := by
  rw [← A.act_mul, A.mul_right_inv, A.act_one]

def ident : Iso M M := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

lemma automatic : IsDefUpToIso A M := by
  intro g
  refine ⟨⟨fun x => ⟨A.act g x.val, ?_⟩, fun y => ⟨_, y.property⟩, ?_, ?_, ?_⟩⟩
  · simpa only [actStruct, cancelL] using x.property
  · intro x
    exact Subtype.ext (cancelL A g x.val)
  · intro y
    exact Subtype.ext (cancelR A g y.val)
  · intro k r v
    simp only [actStruct, cancelL]

lemma descent : HasDefCopy A M ↔ HasEquivDescent A M := by
  constructor
  · rintro ⟨N, ⟨e⟩, h⟩
    let f (g : G) (x : Subtype N.Dom) : Subtype N.Dom :=
      ⟨A.act g x.val, ((h g).1 _).mp (by rw [cancelL]; exact x.property)⟩
    have ff (g : G) (x : Subtype N.Dom) :
        f (A.inv g) (f g x) = x := Subtype.ext (cancelL A g x.val)
    have fr (g : G) (x : Subtype N.Dom) :
        f g (f (A.inv g) x) = x := Subtype.ext (cancelR A g x.val)
    let t (g : G) (x : Subtype M.Dom) := e.invFun (f g (e.toFun x))
    have et (g : G) (x : Subtype M.Dom) :
        e.toFun (t g x) = f g (e.toFun x) := e.right_inv _
    have aut (g : G) : ∃ s : Iso M M, s.toFun = t g := by
      refine ⟨⟨t g, t (A.inv g), ?_, ?_, ?_⟩, rfl⟩
      · intro x
        simp only [t, e.right_inv, ff, e.left_inv]
      · intro x
        simp only [t, e.right_inv, fr, e.left_inv]
      · intro k r v
        rw [← e.map_rel r (fun i => t g (v i)), ← e.map_rel r v]
        simp only [et]
        have hr := (h g).2 r (fun i => (f g (e.toFun (v i))).val)
          (fun i => (f g (e.toFun (v i))).property)
        simpa only [f, cancelL] using hr.symm
    choose s hs using aut
    refine ⟨N.Dom, fun g => (h g).1, ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩, s, ?_⟩
    intro g x
    rw [hs]
    exact congrArg Subtype.val (et g x)
  · rintro ⟨D, hd, e, s, hs⟩
    let N : StructIn L X :=
      { Dom := D
        interp := fun {k} r v => ∃ w : Fin k → Subtype M.Dom,
          (∀ i, (e.toFun (w i)).val = v i) ∧ M.interp r (fun i => (w i).val) }
    have rel {k : Nat} (r : L.Rel k) (v : Fin k → Subtype M.Dom) :
        N.interp r (fun i => (e.toFun (v i)).val) ↔ M.interp r (fun i => (v i).val) := by
      constructor
      · rintro ⟨w, hw, hr⟩
        have eq : w = v := funext fun i =>
          Function.LeftInverse.injective e.left_inv (Subtype.ext (hw i))
        subst w
        exact hr
      · exact fun hr => ⟨v, fun _ => rfl, hr⟩
    refine ⟨N, ⟨⟨e.toFun, e.invFun, e.left_inv, e.right_inv, rel⟩⟩, fun g => ⟨hd g, ?_⟩⟩
    intro k r v hv
    let w (i : Fin k) := e.invFun ⟨v i, hv i⟩
    have ew (i : Fin k) : (e.toFun (w i)).val = v i :=
      congrArg Subtype.val (e.right_inv ⟨v i, hv i⟩)
    have hr := (rel r (fun i => (s (A.inv g)).toFun (w i))).trans
      (((s (A.inv g)).map_rel r w).trans (rel r w).symm)
    simpa only [hs, ew] using hr

lemma positive (h : EmbedsInFixed A M) : HasDefCopy A M := by
  obtain ⟨D, hd, ⟨e⟩⟩ := h
  apply (descent A M).mpr
  refine ⟨D, ?_, e, fun _ => ident M, fun g x => (hd _ (e.toFun x).property g).symm⟩
  intro g x
  constructor
  · intro hx
    have he := hd _ hx g
    rw [cancelR] at he
    exact he.symm ▸ hx
  · intro hx
    rw [hd x hx]
    exact hx

lemma rigid (h : IsRigid M) : HasDefCopy A M ↔ EmbedsInFixed A M := by
  refine ⟨?_, positive A M⟩
  intro hc
  obtain ⟨D, _, e, s, hs⟩ := (descent A M).mp hc
  refine ⟨D, ?_, ⟨e⟩⟩
  intro y hy g
  have he := hs g (e.invFun ⟨y, hy⟩)
  rw [h, e.right_inv] at he
  exact he.symm

def flipAct (f : X → X) (hf : Function.Involutive f) : GroupAct Bool X where
  one := false
  mul := Bool.xor
  inv := id
  act b x := if b then f x else x
  mul_one := by intro b; cases b <;> rfl
  one_mul := by intro b; cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_left_inv := by intro b; cases b <;> rfl
  mul_right_inv := by intro b; cases b <;> rfl
  act_one := by intro x; rfl
  act_mul := by
    intro a b x
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exact (hf x).symm

def labels (Y : Type) : StructIn ⟨fun _ => Y⟩ Y where
  Dom _ := True
  interp r v := ∀ i, v i = r

lemma labelsRigid (Y : Type) : IsRigid (labels Y) := by
  intro s x
  have hr := s.map_rel (k := 1) x.val (fun _ => x)
  exact Subtype.ext (hr.mpr (fun _ => rfl) 0)

def smallAct := flipAct Bool.not (by intro b; cases b <;> rfl)

lemma smallNo : ¬ HasDefCopy smallAct (labels Bool) := by
  intro hc
  obtain ⟨D, hd, ⟨e⟩⟩ := (rigid _ _ (labelsRigid Bool)).mp hc
  have hn : ∀ b : Bool, ¬ IsFixed smallAct b := by
    intro b hb
    have he : (!b) = b := hb true
    cases b <;> contradiction
  exact hn _ (hd _ (e.toFun ⟨false, trivial⟩).property)

abbrev World := Nat ⊕ (Bool × Set Nat)

def swap : World → World
  | .inl n => .inl n
  | .inr (b, p) => .inr (!b, p)

def bigAct := flipAct swap (by
  rintro (n | ⟨b, p⟩)
  · rfl
  · cases b <;> rfl)

def index : World → Nat
  | .inl n => n
  | .inr _ => 0

lemma recover (y : World) (h : IsFixed bigAct y) : Sum.inl (index y) = y := by
  have he : swap y = y := h true
  rcases y with n | ⟨b, p⟩
  · rfl
  · cases b <;> simp [swap] at he

lemma bigNo : ¬ HasDefCopy bigAct (labels World) := by
  intro hc
  obtain ⟨D, hd, ⟨e⟩⟩ := (rigid _ _ (labelsRigid World)).mp hc
  let x (p : Set Nat) : Subtype (labels World).Dom := ⟨.inr (false, p), trivial⟩
  apply Function.cantor_injective (fun p => index (e.toFun (x p)).val)
  intro p q hp
  have he := congrArg (Sum.inl (β := Bool × Set Nat)) hp
  rw [recover _ (hd _ (e.toFun (x p)).property),
      recover _ (hd _ (e.toFun (x q)).property)] at he
  have hx : x p = x q := Function.LeftInverse.injective e.left_inv (Subtype.ext he)
  exact (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val hx))).2

lemma countCopy (K : RelLang) (N : StructIn K World) (P : Nat → Prop)
    (h : Nonempty (Bij (Subtype N.Dom) (Subtype P))) : HasDefCopy bigAct N := by
  obtain ⟨e⟩ := h
  let D (y : World) := P (index y) ∧ Sum.inl (index y) = y
  apply positive
  refine ⟨D, ?_, ⟨⟨fun x => ⟨.inl (e.toFun x).val, (e.toFun x).property, rfl⟩,
    fun y => e.invFun ⟨index y.val, y.property.1⟩, ?_, ?_⟩⟩⟩
  · intro y hy g
    rw [← hy.2]
    cases g <;> rfl
  · exact e.left_inv
  · intro y
    apply Subtype.ext
    change Sum.inl (e.toFun (e.invFun ⟨index y.val, y.property.1⟩)).val = y.val
    rw [e.right_inv]
    exact y.property.2

def plain : StructIn ⟨fun _ => Unit⟩ World where
  Dom _ := True
  interp _ _ := True

end OMA.Aux_mo_382009

open OMA.Aux_mo_382009

theorem OMA.solution : type_of% @OMA.S_mo_382009.main := by
  refine ⟨fun _ _ A _ M => ⟨automatic A M, fun h => ⟨M, ⟨ident M⟩, h⟩⟩,
    fun _ _ A _ M => descent A M, fun _ _ A _ M => rigid A M,
    fun _ _ A _ M => positive A M, ?_, ?_, ?_⟩
  · intro G X A L h M
    have hd : IsDefStruct A M := by
      intro g
      constructor
      · intro x
        rw [h]
      · intro k r v _
        simp only [h]
    exact ⟨hd, M, ⟨ident M⟩, hd⟩
  · exact ⟨Bool, Bool, smallAct, _, labels Bool, automatic _ _, labelsRigid _, smallNo⟩
  · refine ⟨Bool, World, bigAct, Sum.inl, ?_, fun _ _ => Sum.inl.inj, countCopy,
      _, labels World, _, plain, fun _ => Iff.rfl, automatic _ _, labelsRigid _, bigNo,
      plain, ⟨ident plain⟩, ?_⟩
    · intro n g
      cases g <;> rfl
    · exact fun _ => ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
