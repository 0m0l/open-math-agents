import OMAStatements.S_mo_446884
import Mathlib

-- Problem: mo-446884
-- Upstream: https://mathoverflow.net/questions/446884
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_446884
open OMA.S_mo_446884

variable {X : SmallGroupoid} {A : AbGrp} {P Q : Twist X A}

theorem secEq {s t : TwistedK0 X A P} (h : ∀ x, s.sec x = t.sec x) : s = t := by
  cases s
  cases t
  cases funext h
  rfl

theorem cancelAut (u : AbAut A) {a b : A.Carrier}
    (h : u.toFun a = u.toFun b) : a = b := by
  rw [← u.left_inv a, ← u.left_inv b, h]

def back (φ : TwistIso P Q) (t : TwistedK0 X A Q) : TwistedK0 X A P where
  sec x := (φ.iso x).invFun (t.sec x)
  flat {x y} γ := by
    apply cancelAut (φ.iso y)
    rw [φ.natural, (φ.iso x).right_inv, (φ.iso y).right_inv, t.flat γ]

theorem loopTest {x y : X.Obj} (p q : X.Hom x y) (a : A.Carrier) :
    (P.act p).toFun a = (P.act q).toFun a ↔
    (P.act (X.comp (X.inv q) p)).toFun a = a := by
  rw [P.act_comp]
  have e : (P.act (X.inv q)).toFun ((P.act q).toFun a) = a := by
    rw [← P.act_comp, X.inv_comp, P.act_id]
  exact ⟨fun h => (congrArg (P.act (X.inv q)).toFun h).trans e,
    fun h => cancelAut _ (h.trans e.symm)⟩

end OMA.Aux_mo_446884

open OMA.S_mo_446884 OMA.Aux_mo_446884

theorem OMA.solution : type_of% @OMA.S_mo_446884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A f g P H τ
    refine ⟨secEq fun x => (τ.iso x).map_zero,
      fun s t => secEq fun x => (τ.iso x).map_add (s.sec x) (t.sec x),
      ⟨back τ, fun s => secEq fun x => (τ.iso x).left_inv (s.sec x),
        fun t => secEq fun x => (τ.iso x).right_inv (t.sec x)⟩,
      fun s => secEq fun x => s.flat (H.path x)⟩
  · intro X Y A f g h P H K
    exact ⟨fun s => secEq fun x => P.act_id (f.obj x) (s.sec x),
      fun s => secEq fun x => P.act_comp (K.path x) (H.path x) (s.sec x)⟩
  · intro X Y A f g P H K
    refine ⟨fun s => secEq fun x =>
      (s.flat (H.path x)).trans (s.flat (K.path x)).symm, ?_, ?_⟩
    · intro he s x
      exact (loopTest (P := P) (H.path x) (K.path x) (s.sec x)).mp
        (congrArg (fun t => t.sec x) (he s))
    · intro he s
      exact secEq fun x =>
        (loopTest (P := P) (H.path x) (K.path x) (s.sec x)).mpr (he s x)
  · let H := OMA.S_mo_446884.Homotopy.refl basepointMap
    let K : OMA.S_mo_446884.Homotopy basepointMap basepointMap :=
      { path := fun _ => 1
        natural := by intros; rfl }
    let s : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) :=
      { sec := fun _ => 1
        flat := by intros; rfl }
    have diff : transportK0 (homotopyTransport H mobiusTwist) s ≠
        transportK0 (homotopyTransport K mobiusTwist) s := by
      intro he
      have bad : (1 : Int) = -1 := congrArg (fun t => t.sec ()) he
      exact (by decide : (1 : Int) ≠ -1) bad
    refine ⟨⟨H, K, s, diff⟩, ?_, ?_⟩
    · rintro ⟨ψ, hψ⟩
      exact diff ((hψ H s).symm.trans (hψ K s))
    · intro t
      have h : -(t.sec () : Int) = t.sec () := t.flat (x := ()) (y := ()) 1
      change (t.sec () : Int) = 0
      exact (fun (n : Int) (hn : -n = n) => show n = 0 by omega) _ h
  · intro X Y A f g P H K hyp s
    apply secEq
    intro x
    change (P.act (H.path x)).toFun (s.sec x) = (P.act (K.path x)).toFun (s.sec x)
    cases hyp with
    | inl h => rw [h (H.path x) (K.path x)]
    | inr ht =>
      cases ht with
      | intro φ => exact cancelAut (φ.iso (g.obj x)) ((φ.natural (H.path x) (s.sec x)).trans (φ.natural (K.path x) (s.sec x)).symm)
