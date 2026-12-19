import OMAStatements.S_mo_425664
import Mathlib

-- Problem: mo-425664
-- Upstream: https://mathoverflow.net/questions/425664
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_425664
open OMA.S_mo_425664

variable (J : IntervalData) (X : PointedType) (k : Nat)

lemma recover (p q : J.I × X.carrier) (hp : ¬ IsSuspBase J X p)
    (h : Quot.mk (SuspRel J X) p = Quot.mk (SuspRel J X) q) : p = q := by
  classical
  let f : SuspCarrier J X → Option (J.I × X.carrier) :=
    Quot.lift (fun r => if IsSuspBase J X r then none else some r) (by
      intro a b hab
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · simp [ha, hb])
  have e := congrArg f h
  change (if IsSuspBase J X p then none else some p) =
    (if IsSuspBase J X q then none else some q) at e
  split_ifs at e
  simp_all

lemma sameTime (t : J.I) (a b : X.carrier) (h₀ : t ≠ J.i0) (h₁ : t ≠ J.i1)
    (h : Quot.mk (SuspRel J X) (t,a) = Quot.mk (SuspRel J X) (t,b)) : a = b := by
  by_cases ha : a = X.pt
  · by_cases hb : b = X.pt
    · exact ha.trans hb.symm
    exact congrArg Prod.snd (recover J X _ _ (by simp [IsSuspBase, h₀, h₁, hb]) h.symm).symm
  exact congrArg Prod.snd (recover J X _ _ (by simp [IsSuspBase, h₀, h₁, ha]) h)

lemma collapse (p : J.I × (ConfStar X k).carrier) (h : IsSuspBase J (ConfStar X k) p)
    (i : Fin k) : suspDiagRaw J X k p i = suspPt J X := by
  apply Quot.sound
  refine Or.inr ⟨?_, Or.inl rfl⟩
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (congrArg (fun x : (ConfStar X k).carrier => x.val i) h))

def raw (p : J.I × (ConfStar X k).carrier) : (ConfStar (ReducedSusp J X) k).carrier := by
  refine ⟨suspDiagRaw J X k p, ?_⟩
  by_cases h : IsSuspBase J (ConfStar X k) p
  · exact Or.inr (collapse J X k p h)
  rcases p.2.property with inj | base
  · exact Or.inl fun i j e => inj i j (sameTime J X p.1 _ _
      (fun a => h (Or.inl a)) (fun a => h (Or.inr (Or.inl a))) e)
  · exact (h (Or.inr (Or.inr (Subtype.ext (funext base))))).elim

def glue : PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k) where
  toFun := Quot.lift (raw J X k) (by
    intro a b hab
    rcases hab with rfl | ⟨ha,hb⟩
    · rfl
    · exact Subtype.ext (funext fun i =>
        (collapse J X k a ha i).trans (collapse J X k b hb i).symm))
  map_pt := rfl

def single (a : X.carrier) : (ConfStar X 1).carrier :=
  ⟨fun _ => a, Or.inl fun _ _ _ => Subsingleton.elim _ _⟩

lemma one (x : (ConfStar X 1).carrier) : single X (x.val 0) = x := by
  apply Subtype.ext
  funext i
  exact congrArg x.val (Subsingleton.elim 0 i)

def pack {Y : Type} (a : Y) : ClassicalConf Y 1 :=
  ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

lemma disjoint (Y : Type) :
    PointedIso (ConfStar (withDisjointPt Y) 1) (withDisjointPt (ClassicalConf Y 1)) := by
  refine ⟨⟨fun x => Option.map pack (x.val 0), rfl⟩,
    ⟨fun y => single (withDisjointPt Y) (Option.map (fun x : ClassicalConf Y 1 => x.val 0) y),
      rfl⟩, ?_, ?_⟩
  · intro x
    change single (withDisjointPt Y) (Option.map (fun z : ClassicalConf Y 1 => z.val 0)
      (Option.map pack (x.val 0))) = x
    refine Eq.trans ?_ (one _ x)
    have aux (a : Option Y) : Option.map (fun z : ClassicalConf Y 1 => z.val 0) (Option.map pack a) = a := by
      cases a <;> rfl
    exact congrArg (single (withDisjointPt Y)) (aux (x.val 0))
  · intro y
    change Option (ClassicalConf Y 1) at y
    cases y with
    | none => rfl
    | some z =>
      change some (pack (z.val 0)) = some z
      exact congrArg some (Subtype.ext (funext fun i =>
        congrArg z.val (Subsingleton.elim 0 i)))

def timeAt (i : Fin 2) : Fin 4 := if i = 0 then 1 else 2

lemma interior (i : Fin 2) : ¬ IsSuspBase I4 S0 (timeAt i, true) := by
  fin_cases i <;> simp [IsSuspBase, I4, S0, timeAt]

lemma distinctTime : Function.Injective timeAt := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def target : (ConfStar (ReducedSusp I4 S0) 2).carrier :=
  ⟨fun i => Quot.mk (SuspRel I4 S0) (timeAt i, true),
    Or.inl fun i j h => distinctTime (congrArg Prod.fst
      (recover I4 S0 _ (timeAt j, true) (interior i) h))⟩

lemma misses (z : (ReducedSusp I4 (ConfStar S0 2)).carrier) :
    (glue I4 S0 2).toFun z ≠ target := by
  refine Quot.inductionOn z ?_
  rintro ⟨t,x⟩ h
  have ht (i : Fin 2) : timeAt i = t := by
    exact congrArg Prod.fst (recover I4 S0 _ (t, x.val i) (interior i)
      (congrArg (fun y : (ConfStar (ReducedSusp I4 S0) 2).carrier => y.val i) h.symm))
  exact (by decide : (0 : Fin 2) ≠ 1) (distinctTime ((ht 0).trans (ht 1).symm))

end OMA.Aux_mo_425664

open OMA.S_mo_425664 OMA.Aux_mo_425664

theorem OMA.solution : type_of% @OMA.S_mo_425664.main := by
  refine ⟨fun J X k => ⟨glue J X k, fun _ _ => rfl⟩, ?_, ?_, disjoint, ⟨?_, ?_⟩,
    ⟨glue I4 S0 2, target, fun _ _ => rfl, misses⟩⟩
  · intro J X k
    exact ⟨⟨fun n => ConfStar (iterSusp J n X) k,
      fun n => glue J (iterSusp J n X) k⟩, fun _ => rfl⟩
  · intro X
    exact ⟨⟨fun x => x.val 0, rfl⟩, ⟨single X, rfl⟩, one X, fun _ => rfl⟩
  · let f : Fin 2 → Option Unit := fun i => if i = 0 then some () else none
    have hf : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    refine ⟨⟨f, Or.inl fun _ _ e => hf e⟩, ?_⟩
    intro h
    have e : some () = none :=
      congrArg (fun x : (ConfStar (withDisjointPt Unit) 2).carrier => x.val 0) h
    contradiction
  · intro x
    exact (by decide : (0 : Fin 2) ≠ 1) (x.property 0 1 (Subsingleton.elim _ _))
