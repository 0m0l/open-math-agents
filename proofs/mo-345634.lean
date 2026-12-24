import OMAStatements.S_mo_345634
import Mathlib

-- Credit: @pankajarm

namespace OMA.X98w4P345634

open OMA.S_mo_345634

theorem cancel_r {K : HomotopyCatWithRel} {P : K.Obj} (w : GProjWitness K P)
    {X Y : K.Obj} (s : K.HomK X Y) (hs : K.IsGQis s) {f g : K.HomK P X}
    (h : K.compK f s = K.compK g s) : f = g := by
  apply (w.postCompEquiv s hs).injective
  change (w.postCompEquiv s hs).toFun f = (w.postCompEquiv s hs).toFun g
  rw [w.postCompEquiv_toFun, w.postCompEquiv_toFun, h]

noncomputable def liftR {K : HomotopyCatWithRel} {P : K.Obj} (w : GProjWitness K P)
    {X Y : K.Obj} (s : K.HomK X Y) (hs : K.IsGQis s) (g : K.HomK P Y) : K.HomK P X :=
  (w.postCompEquiv s hs).invFun g

theorem liftR_spec {K : HomotopyCatWithRel} {P : K.Obj} (w : GProjWitness K P)
    {X Y : K.Obj} (s : K.HomK X Y) (hs : K.IsGQis s) (g : K.HomK P Y) :
    K.compK (liftR w s hs g) s = g := by
  rw [← w.postCompEquiv_toFun s hs]
  exact (w.postCompEquiv s hs).right_inv g

def isoOf {K : HomotopyCatWithRel} {A B : K.Obj} (φ : K.HomK A B) (ψ : K.HomK B A)
    (h1 : K.compK φ ψ = K.idK A) (h2 : K.compK ψ φ = K.idK B) (Y : K.Obj) :
    Equiv (K.HomK A Y) (K.HomK B Y) where
  toFun f := K.compK ψ f
  invFun g := K.compK φ g
  left_inv f := by
    change K.compK φ (K.compK ψ f) = f
    rw [← K.compK_assoc, h1, K.idK_compK]
  right_inv g := by
    change K.compK ψ (K.compK φ g) = g
    rw [← K.compK_assoc, h2, K.idK_compK]

noncomputable def resEquiv {K : HomotopyCatWithRel} {X : K.Obj} (P P' : GProperRes K X)
    (Y : K.Obj) : Equiv (K.HomK P.obj Y) (K.HomK P'.obj Y) := by
  let φ := liftR P.gproj P'.aug P'.aug_gqis P.aug
  let ψ := liftR P'.gproj P.aug P.aug_gqis P'.aug
  have hφ : K.compK φ P'.aug = P.aug := liftR_spec _ _ _ _
  have hψ : K.compK ψ P.aug = P'.aug := liftR_spec _ _ _ _
  refine isoOf φ ψ ?_ ?_ Y
  · apply cancel_r P.gproj P.aug P.aug_gqis
    rw [K.compK_assoc, hψ, hφ, K.idK_compK]
  · apply cancel_r P'.gproj P'.aug P'.aug_gqis
    rw [K.compK_assoc, hφ, hψ, K.idK_compK]

noncomputable def toRes {K : HomotopyCatWithRel} (R : GResAssignment K) (M Z : K.Obj) :
    Equiv (K.HomK (R.res M).obj Z) (K.HomK (R.res M).obj (R.res Z).obj) :=
  ((R.res M).gproj.postCompEquiv (R.res Z).aug (R.res Z).aug_gqis).symm

def selfRes {K : HomotopyCatWithRel} (G : K.Obj) (w : GProjWitness K G) : GProperRes K G where
  obj := G
  gproj := w
  aug := K.idK G
  aug_gqis := K.gqis_id G

theorem locMap_spec (K : HomotopyCatWithRel) (R : GResAssignment K) {X Y : K.Obj}
    (f : K.HomK X Y) : K.compK (relLocMap K R f) (R.res Y).aug = K.compK (R.res X).aug f :=
  liftR_spec _ _ _ _

end OMA.X98w4P345634

open OMA.S_mo_345634 OMA.X98w4P345634 in
theorem OMA.solution : type_of% @OMA.S_mo_345634.main := by
  refine ⟨fun K X Y P P' => ⟨resEquiv P P' Y⟩, fun K R => ⟨?_, ?_, ?_⟩,
    fun K R M N P n => ⟨(resEquiv P (R.res M) _).trans (toRes R M _)⟩,
    fun K R G N w n => ⟨((toRes R G _).symm.trans (resEquiv (R.res G) (selfRes G w) _))⟩, ?_⟩
  · intro X
    apply cancel_r (R.res X).gproj (R.res X).aug (R.res X).aug_gqis
    rw [locMap_spec, K.compK_idK]
    unfold relDerivedId
    rw [K.idK_compK]
  · intro X Y Z f g
    apply cancel_r (R.res X).gproj (R.res Z).aug (R.res Z).aug_gqis
    unfold relDerivedComp
    have e1 := locMap_spec K R f
    have e2 := locMap_spec K R g
    have e3 := locMap_spec K R (K.compK f g)
    erw [e3, K.compK_assoc, e2, ← K.compK_assoc, ← K.compK_assoc (relLocMap K R f), e1]
  · intro X Y s hs
    have hg : K.IsGQis (K.compK (R.res X).aug s) := K.gqis_comp (R.res X).aug_gqis hs
    let v := liftR (R.res Y).gproj _ hg (R.res Y).aug
    have hv : K.compK v (K.compK (R.res X).aug s) = (R.res Y).aug := liftR_spec _ _ _ _
    refine ⟨v, ?_, ?_⟩
    · apply cancel_r (R.res X).gproj _ hg
      unfold relDerivedComp relDerivedId
      erw [K.compK_assoc, hv, ← K.compK_assoc, locMap_spec, K.idK_compK]
    · apply cancel_r (R.res Y).gproj (R.res Y).aug (R.res Y).aug_gqis
      unfold relDerivedComp relDerivedId
      erw [K.compK_assoc, locMap_spec, hv, K.idK_compK]
  · refine ⟨⟨⟨true, Or.inl rfl⟩, ⟨false, Or.inr rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases congrArg Subtype.val h
    · intro n u v
      apply Subtype.ext
      rcases u with ⟨a, ha⟩; rcases v with ⟨b, hb⟩
      change 0 = 0 + (n + 1) ∨ a = false at ha
      change 0 = 0 + (n + 1) ∨ b = false at hb
      have ha' : a = false := ha.resolve_left (by omega)
      have hb' : b = false := hb.resolve_left (by omega)
      simp [ha', hb']
    · intro n
      exact ⟨⟨true, Or.inl (Nat.zero_le _)⟩, ⟨false, Or.inr rfl⟩, fun h => by cases congrArg Subtype.val h⟩
    · intro n u v
      apply Subtype.ext
      rcases u with ⟨a, ha⟩; rcases v with ⟨b, hb⟩
      have ha' : a = false := ha.resolve_left (by omega)
      have hb' : b = false := hb.resolve_left (by omega)
      simp [ha', hb']
    · intro n; exact ⟨true, false, fun h => Bool.noConfusion h⟩
    · intro n; exact ⟨true, false, fun h => Bool.noConfusion h⟩
