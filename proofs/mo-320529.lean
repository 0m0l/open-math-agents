import OMAStatements.S_mo_320529
import Mathlib.Tactic

open OMA.S_mo_320529

namespace OMA.P_mo_320529

theorem faceVal {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (faceIdx i k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold faceIdx
  split <;> rfl

theorem degenVal {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (degenIdx i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  unfold degenIdx
  split <;> rfl

theorem trimBound {n : Nat} (k : Fin (n + 2)) : k.val - 1 < n + 1 := by
  have := k.isLt
  omega

def prepend {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y, p (s y) = y)
    (n : Nat) (v : CechObj p n) : CechObj p (n + 1) :=
  let entry (k : Fin (n + 2)) :=
    if k.val = 0 then s (cechAug v) else v.val ⟨k.val - 1, trimBound k⟩
  have aug (k : Fin (n + 2)) : p (entry k) = cechAug v := by
    dsimp only [entry]
    split
    · exact hs _
    · exact v.property _ _
  ⟨entry, fun a b => (aug a).trans (aug b).symm⟩

def transport {X F : Grpd} {p : GrpdFun X F} (e : EssSurj p)
    {x y : F.Obj} (f : F.Hom x y) :
    F.Hom (p.onObj (e.liftObj x)) (p.onObj (e.liftObj y)) :=
  F.comp (F.inv (e.liftIso y)) (F.comp f (e.liftIso x))

theorem transport_nat {X F : Grpd} {p : GrpdFun X F} (e : EssSurj p)
    {x y : F.Obj} (f : F.Hom x y) :
    F.comp (e.liftIso y) (transport e f) = F.comp f (e.liftIso x) := by
  rw [transport, ← F.comp_assoc, F.comp_inv, F.id_comp]

def reconstruct {X F G : Grpd} {p : GrpdFun X F} (e : EssSurj p)
    (D : DescentData p G) : GrpdFun F G where
  onObj x := D.funX.onObj (e.liftObj x)
  onHom f := D.glue _ _ (transport e f)
  map_id x := by
    simp only [transport, F.id_comp, F.inv_comp, D.glue_id]
  map_comp g f := by
    rw [← D.glue_comp]
    congr 1
    simp only [transport, F.comp_assoc]
    simp only [← F.comp_assoc (e.liftIso _) (F.inv (e.liftIso _)), F.comp_inv, F.id_comp]

theorem glue_onHom {X F G : Grpd} {p : GrpdFun X F} (D : DescentData p G)
    {x y : X.Obj} (f : X.Hom x y) : D.glue x y (p.onHom f) = D.funX.onHom f := by
  have h := D.glue_nat (X.id x) f (F.id (p.onObj x)) (p.onHom f)
    (by rw [p.map_id, F.comp_id])
  simpa only [D.funX.map_id, D.glue_id, G.comp_id] using h

end OMA.P_mo_320529

open OMA.P_mo_320529

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_320529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X F p
    constructor
    · intro n i j hij v
      apply Subtype.ext
      funext k
      change v.val (faceIdx _ (faceIdx i k)) = v.val (faceIdx _ (faceIdx j k))
      refine congrArg v.val ?_
      apply Fin.ext
      simp only [faceVal, Fin.val_mk]
      repeat' first | omega | split
    · intro s hs
      refine ⟨prepend s hs, ?_, ?_, ?_, ?_⟩
      · intro n v
        apply Subtype.ext
        funext k
        have hk : (faceIdx (0 : Fin (n + 2)) k).val = k.val + 1 := by
          rw [faceVal]
          change (if k.val < 0 then _ else _) = _
          rw [if_neg (Nat.not_lt_zero _)]
        change (prepend s hs n v).val (faceIdx 0 k) = v.val k
        simp only [prepend, hk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      · intro n i v
        apply Subtype.ext
        funext k
        have hl := faceVal (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 3)) k
        simp only [Fin.val_mk] at hl
        change (prepend s hs (n + 1) v).val (faceIdx _ k) =
          (prepend s hs n (cechFace i v)).val k
        by_cases hk : k.val = 0
        · rw [if_pos (by omega)] at hl
          simp only [prepend, hl, hk, if_true, cechAug, cechFace]
          exact congrArg s (v.property _ _)
        · have hp : (faceIdx (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 3)) k).val ≠ 0 := by
            split at hl <;> omega
          simp only [prepend, hp, hk, if_false, cechFace]
          refine congrArg v.val ?_
          apply Fin.ext
          simp only [faceVal, Fin.val_mk]
          split <;> split <;> omega
      · intro n i v
        apply Subtype.ext
        funext k
        have hl := degenVal (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 2)) k
        simp only [Fin.val_mk] at hl
        change (prepend s hs n v).val (degenIdx _ k) =
          (prepend s hs (n + 1) (cechDegen i v)).val k
        by_cases hk : k.val = 0
        · rw [if_pos (by omega)] at hl
          simp only [prepend, hl, hk, if_true, cechAug, cechDegen]
          exact congrArg s (v.property _ _)
        · have hp : (degenIdx (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 2)) k).val ≠ 0 := by
            split at hl <;> omega
          simp only [prepend, hp, hk, if_false, cechDegen]
          refine congrArg v.val ?_
          apply Fin.ext
          simp only [degenVal, Fin.val_mk]
          split <;> split <;> omega
      · intro v
        rfl
  · intro X U F p u
    let toPB (n : Nat) (z : Pullback (cechAug (p := p) (n := n)) u) :
        CechObj (pullbackProj p u) n :=
      ⟨fun k => ⟨(z.val.1.val k, z.val.2), (z.val.1.property k 0).trans z.property⟩,
        fun _ _ => rfl⟩
    let fromPB (n : Nat) (w : CechObj (pullbackProj p u) n) :
        Pullback (cechAug (p := p) (n := n)) u :=
      ⟨(⟨fun k => (w.val k).val.1, fun i j =>
        (w.val i).property.trans ((congrArg u (w.property i j)).trans (w.val j).property.symm)⟩,
        (w.val 0).val.2), (w.val 0).property⟩
    refine ⟨toPB, fromPB, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro n w
      apply Subtype.ext
      funext k
      apply Subtype.ext
      exact Prod.ext rfl (w.property 0 k)
    · intros
      rfl
    · intros
      rfl
  · intro X F G p e
    refine ⟨reconstruct e, ?_, ?_⟩
    · intro Φ
      refine ⟨⟨fun x => Φ.onHom (e.liftIso x), ?_⟩⟩
      intro x y f
      change G.comp (Φ.onHom f) (Φ.onHom (e.liftIso x)) =
        G.comp (Φ.onHom (e.liftIso y)) (Φ.onHom (transport e f))
      rw [← Φ.map_comp, ← Φ.map_comp, transport_nat]
    · intro D
      have compat (x y : X.Obj) (f : F.Hom (p.onObj x) (p.onObj y)) :
          G.comp (D.glue x y f) (D.glue _ x (e.liftIso (p.onObj x))) =
            G.comp (D.glue _ y (e.liftIso (p.onObj y))) (D.glue _ _ (transport e f)) := by
        rw [← D.glue_comp, ← D.glue_comp, transport_nat]
      refine ⟨⟨fun x => D.glue _ x (e.liftIso (p.onObj x)), ?_, compat⟩⟩
      intro x y f
      simpa only [restrictToDescent, reconstruct, glue_onHom] using compat x y (p.onHom f)
  · intro G H
    refine ⟨⟨⟨fun _ => (), fun _ => G.one⟩⟩, ?_⟩
    intro D
    refine ⟨D.glue_id (), D.glue_comp () () (), ?_⟩
    let Φ : GrpdFun (deloopGrpd G) H :=
      { onObj := fun _ => D.funX.onObj ()
        onHom := fun g => D.glue () () g
        map_id := fun _ => D.glue_id ()
        map_comp := fun g f => D.glue_comp () () () f g }
    refine ⟨Φ, rfl, fun _ => rfl, ⟨⟨fun x => ?_, ?_, ?_⟩⟩⟩
    · cases x
      exact H.id _
    · intro x y f
      cases x
      cases y
      cases f
      change H.comp (D.funX.onHom (ptGrpd.id ())) (H.id _) =
        H.comp (H.id _) (D.glue () () G.one)
      rw [H.comp_id, H.id_comp]
      exact (D.funX.map_id ()).trans (D.glue_id ()).symm
    · intro x y g
      cases x
      cases y
      change H.comp (D.glue () () g) (H.id _) = H.comp (H.id _) (D.glue () () g)
      rw [H.comp_id, H.id_comp]
