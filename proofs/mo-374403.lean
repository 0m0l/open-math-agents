import OMAStatements.S_mo_374403
import Mathlib

namespace InvConstruction
universe u v
structure Probe (G : Type u) [AddCommGroup G] [TopologicalSpace G] (φ : G →+ G) where
  H : Type v
  [ag : AddCommGroup H]
  [ts : TopologicalSpace H]
  [tg : IsTopologicalAddGroup H]
  [hs : T2Space H]
  τ : H ≃+ H
  ct : Continuous τ
  ci : Continuous τ.symm
  f : G →+ H
  cf : Continuous f
  eqn : ∀ x, f (φ x) = τ (f x)
inductive Expr (G : Type u)
| gen (x : G)
| plus (a b : Expr G)
| minus (a : Expr G)
| fw (a : Expr G)
| bw (a : Expr G)
variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] {φ : G →+ G}
instance (p : Probe.{u,v} G φ) : AddCommGroup p.H := p.ag
def val (p : Probe.{u,v} G φ) : Expr G → p.H
| .gen x => p.f x
| .plus a b => val p a + val p b
| .minus a => -val p a
| .fw a => p.τ (val p a)
| .bw a => p.τ.symm (val p a)
end InvConstruction
universe u v
private theorem invSolve : type_of% @OMA.S_mo_374403.main.{u,v} := by
  classical
  intro G _ _ _ _ _ φ _
  let P := InvConstruction.Probe.{u,v} G φ
  letI (p : P) : AddCommGroup p.H := p.ag
  letI (p : P) : TopologicalSpace p.H := p.ts
  letI (p : P) : IsTopologicalAddGroup p.H := p.tg
  letI (p : P) : T2Space p.H := p.hs
  let V := (p : P) → p.H
  let ev (a : InvConstruction.Expr G) : V := fun p => InvConstruction.val p a
  let S : AddSubgroup V := {
    carrier := Set.range ev
    zero_mem' := ⟨.gen 0, funext fun p => p.f.map_zero⟩
    add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.plus a b,rfl⟩
    neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨.minus a,rfl⟩ }
  let pack (a : InvConstruction.Expr G) : S := ⟨ev a, a, rfl⟩
  have onto : Function.Surjective pack := by rintro ⟨x,a,rfl⟩; exact ⟨a,rfl⟩
  letI : Small.{u} S := small_of_surjective onto
  let L := Shrink.{u} S
  let e : L ≃ S := (equivShrink S).symm
  letI := e.addCommGroup
  let d : L ≃+ S := e.addEquiv
  let k : L →+ V := S.subtype.comp d.toAddMonoidHom
  letI : TopologicalSpace L := TopologicalSpace.induced k inferInstance
  have hk : Topology.IsEmbedding k := ⟨⟨rfl⟩, Subtype.val_injective.comp d.injective⟩
  letI := hk.isInducing.topologicalAddGroup k
  letI := hk.t2Space
  let rep (a : InvConstruction.Expr G) : L := d.symm (pack a)
  have kr (a : InvConstruction.Expr G) : k (rep a) = ev a := congrArg Subtype.val (d.apply_symm_apply _)
  have sur : Function.Surjective rep := d.symm.surjective.comp onto
  let liftOp (op : InvConstruction.Expr G → InvConstruction.Expr G) (t : V → V) (h : ∀ a, ev (op a) = t (ev a)) (x : L) := rep (op (sur x).choose)
  have hop (op : InvConstruction.Expr G → InvConstruction.Expr G) (t : V → V) (h : ∀ a, ev (op a) = t (ev a)) (x : L) : k (liftOp op t h x) = t (k x) := by
    change k (rep (op (sur x).choose)) = _
    rw [kr, h, ← kr, (sur x).choose_spec]
  let T : V ≃+ V := AddEquiv.piCongrRight fun p => p.τ
  let F := liftOp InvConstruction.Expr.fw T (fun _ => rfl)
  let B := liftOp InvConstruction.Expr.bw T.symm (fun _ => rfl)
  have hF (x) : k (F x) = T (k x) := hop InvConstruction.Expr.fw T (fun _ => rfl) x
  have hB (x) : k (B x) = T.symm (k x) := hop InvConstruction.Expr.bw T.symm (fun _ => rfl) x
  let σ : L ≃+ L := { toFun := F, invFun := B, left_inv := fun x => hk.injective (by simp only [hB,hF,T.symm_apply_apply]), right_inv := fun x => hk.injective (by simp only [hF,hB,T.apply_symm_apply]), map_add' := fun x y => hk.injective (by simp only [hF,map_add]) }
  let i : G →+ L := AddMonoidHom.mk' (fun x => rep (.gen x)) (fun x y => hk.injective (by rw [kr,map_add,kr,kr]; exact funext fun p => p.f.map_add x y))
  have ki (x) : k (i x) = ev (.gen x) := kr _
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,σ,i,?_,?_,?_,?_,?_⟩
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun p => (p.ct.comp ((continuous_apply p).comp hk.continuous)).congr (fun x => congrFun (hF x).symm p)
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun p => (p.ci.comp ((continuous_apply p).comp hk.continuous)).congr (fun x => congrFun (hB x).symm p)
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun p => p.cf.congr (fun x => congrFun (ki x).symm p)
  · intro x; apply hk.injective; rw [ki, show σ (i x) = F (i x) from rfl,hF,ki]; exact funext fun p => p.eqn x
  · intro H ag ts tg hs τ ct ci f cf eqn
    let p : P := @InvConstruction.Probe.mk G _ _ φ H ag ts tg hs τ ct ci f cf eqn
    let g : L →+ H := AddMonoidHom.mk' (fun x => k x p) (fun x y => congrFun (k.map_add x y) p)
    refine ⟨g, ⟨(continuous_apply p).comp hk.continuous, fun x => congrFun (ki x) p, fun x => congrFun (hF x) p⟩, ?_⟩
    rintro j ⟨_,ji,js⟩
    ext x
    obtain ⟨a,rfl⟩ := sur x
    change j (rep a) = k (rep a) p
    rw [kr]
    induction a with
    | gen x => exact ji x
    | plus a b ha hb =>
      have h : rep (.plus a b) = rep a + rep b := hk.injective (by rw [kr,map_add,kr,kr]; rfl)
      rw [h,map_add,ha,hb]; rfl
    | minus a ha =>
      have h : rep (.minus a) = -rep a := hk.injective (by rw [kr,map_neg,kr]; rfl)
      rw [h,map_neg,ha]; rfl
    | fw a ha =>
      have h : rep (.fw a) = σ (rep a) := hk.injective (by change k _ = k (F _); rw [kr,hF,kr]; rfl)
      rw [h,js,ha]; rfl
    | bw a ha =>
      have h : σ (rep (.bw a)) = rep a := hk.injective (by change k (F _) = k _; rw [hF,kr,kr]; exact T.apply_symm_apply _)
      apply τ.injective
      rw [← js,h,ha]; exact (τ.apply_symm_apply _).symm

theorem OMA.solution : type_of% @OMA.S_mo_374403.main := invSolve
