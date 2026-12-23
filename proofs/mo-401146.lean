import OMAStatements.S_mo_401146
import Mathlib

-- Problem: mo-401146
-- Upstream: https://mathoverflow.net/questions/401146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_401146
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial OMA.S_mo_401146
noncomputable section
variable (k : Type) [Field k]

def chain : Subring ((k × k) × (ℤ → k[X])) where
  carrier := {x | (∀ i, eval 1 (x.2 i) = eval 0 (x.2 (i+1))) ∧
    ∃ n : ℤ, (∀ i, i < -n → x.2 i = C x.1.1) ∧ (∀ i, n < i → x.2 i = C x.1.2)}
  zero_mem' := by exact ⟨by simp, 0, by simp, by simp⟩
  one_mem' := by exact ⟨by simp, 0, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨h,n,l,r⟩
    exact ⟨by simp [h], n, fun i hi => by simp [l i hi], fun i hi => by simp [r i hi]⟩
  add_mem' := by
    rintro x y ⟨h,n,l,r⟩ ⟨g,m,a,b⟩
    exact ⟨by simp [h,g], max n m, fun i hi => by simp [l i (by omega),a i (by omega)],
      fun i hi => by simp [r i (by omega),b i (by omega)]⟩
  mul_mem' := by
    rintro x y ⟨h,n,l,r⟩ ⟨g,m,a,b⟩
    exact ⟨by simp [h,g], max n m, fun i hi => by simp [l i (by omega),a i (by omega)],
      fun i hi => by simp [r i (by omega),b i (by omega)]⟩

variable {k}
def step (a b : k) (j : ℤ) : chain k :=
  ⟨((a,b), fun i => if i < j then C a else if j < i then C b else C a + X * C (b-a)), by
    constructor
    · intro i
      dsimp
      split_ifs <;> first | omega | simp
    · refine ⟨max j (-j), fun i hi => ?_, fun i hi => ?_⟩
      · exact if_pos (by omega)
      · dsimp
        rw [if_neg (by omega), if_pos (by omega)]⟩

def ends (k : Type) [Field k] : chain k →+* k × k :=
  (RingHom.fst _ _).comp (chain k).subtype

def constMap (k : Type) [Field k] : k →+* chain k where
  toFun a := ⟨((a,a), fun _ => C a), by exact ⟨by simp, 0, by simp, by simp⟩⟩
  map_zero' := by apply Subtype.ext; simp; rfl
  map_one' := by apply Subtype.ext; simp; rfl
  map_add' := by intros; apply Subtype.ext; simp; rfl
  map_mul' := by intros; apply Subtype.ext; simp; rfl

lemma ends_flat : (ends k).Flat := by
  let := (ends k).toAlgebra
  let M := (⊥ : Submonoid (k × k)).comap (ends k).toMonoidHom
  have : IsLocalization M (k × k) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ⟨(step z.1 z.2 0, 1), ?_⟩, ?_⟩
    · have h : algebraMap (chain k) (k × k) y = 1 := y.property
      rw [h]; exact isUnit_one
    · change z * (ends k) 1 = z
      simp
    · intro x y he
      change x.val.1 = y.val.1 at he
      obtain ⟨n,l,r⟩ := x.property.2
      obtain ⟨m,a,b⟩ := y.property.2
      let j := max (max n m) 1
      let c := step (1 : k) 0 (-j-1) + step (0 : k) 1 (j+1)
      have hc : ends k c = 1 := by
        change ((1,0) : k × k) + (0,1) = 1
        exact Prod.ext (add_zero _) (zero_add _)
      refine ⟨⟨c,hc⟩, Subtype.ext (Prod.ext ?_ (funext fun i => ?_))⟩
      · change c.val.1 * x.val.1 = c.val.1 * y.val.1
        rw [he]
      · change c.val.2 i * x.val.2 i = c.val.2 i * y.val.2 i
        by_cases hl : i < -j
        · rw [l i (by omega), a i (by omega), he]
        by_cases hr : j < i
        · rw [r i (by omega), b i (by omega), he]
        have hz : c.val.2 i = 0 := by
          simp [c, step, show ¬ i < -j-1 by omega, le_of_not_gt hl, le_of_not_gt hr]
        simp [hz]
  exact IsLocalization.flat (k × k) M

lemma idem (x : chain k) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  have hd (i : ℤ) : x.val.2 i = 0 ∨ x.val.2 i = 1 := by
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    exact congrArg (fun y : chain k => y.val.2 i) hx.eq
  have adj (i : ℤ) : x.val.2 i = x.val.2 (i+1) := by
    have e := x.property.1 i
    rcases hd i with h|h <;> rcases hd (i+1) with g|g <;> simp_all only [eval_zero,eval_one,
      zero_ne_one,one_ne_zero]
  have same (i : ℤ) : x.val.2 i = x.val.2 0 := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (adj _).symm.trans ih
    | pred i ih => exact (adj _).trans (by simpa using ih)
  obtain ⟨n,l,r⟩ := x.property.2
  have a := (l (-n-1) (by omega)).symm.trans (same _)
  have b := (r (n+1) (by omega)).symm.trans (same _)
  rcases hd 0 with h|h
  · left
    exact Subtype.ext (Prod.ext (Prod.ext (C_injective (by rw [a,h]; exact (map_zero C).symm))
      (C_injective (by rw [b,h]; exact (map_zero C).symm))) (funext fun i => (same i).trans h))
  · right
    exact Subtype.ext (Prod.ext (Prod.ext (C_injective (by rw [a,h]; exact (map_one C).symm))
      (C_injective (by rw [b,h]; exact (map_one C).symm))) (funext fun i => (same i).trans h))

lemma conn : ConnectedSpace (Spec (CommRingCat.of (chain k))) := by
  change ConnectedSpace (PrimeSpectrum (chain k))
  have : Nontrivial (chain k) := (ends k).domain_nontrivial
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr ?_, toNonempty := inferInstance }
  intro s hs
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
  rcases idem e he with rfl|rfl <;> simp

lemma fiber {S B T : Scheme} {X : Variety k} {f : T ⟶ B} {i : base k ⟶ B}
    {a : X.val.left ⟶ T} (h : IsPullback X.val.hom a i f) (j : B ⟶ S) [Mono j] :
    IsFiber (f ≫ j) (i ≫ j) X := by
  have p : IsPullback f (𝟙 T) j (f ≫ j) :=
    (IsPullback.of_horiz_isIso_mono (show CommSq (𝟙 T) f (f ≫ j) j from ⟨by simp⟩)).flip
  have q := h.paste_vert p
  rw [Category.comp_id] at q
  exact ⟨(Over.isoMk (f := X.val) (g := Over.mk (pullback.snd _ _))
    q.flip.isoPullback q.flip.isoPullback_hom_snd).symm⟩

lemma common (U V : Variety k) : InCommonFamily U V := by
  let d := Spec.map (CommRingCat.ofHom (constMap k))
  let e := Spec.map (CommRingCat.ofHom (ends k))
  have ec : IsClosedImmersion e :=
    IsClosedImmersion.spec_of_surjective _ (fun z => ⟨step z.1 z.2 0, rfl⟩)
  have ef : Flat e := Flat.SpecMap_iff.mpr ends_flat
  let j := coprodSpec k k ≫ e
  have jm : Mono j := by unfold j; infer_instance
  let f := coprod.map U.val.hom V.val.hom
  have up := U.property.2.1
  have vp := V.property.2.1
  have us := U.property.1
  have vs := V.property.1
  have fp : IsProper f := IsZariskiLocalAtTarget.coprodMap (P := @IsProper) _ _ up vp
  have localFlat : IsZariskiLocalAtTarget @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  have ff : Flat f := IsZariskiLocalAtTarget.coprodMap (P := @Flat.{0}) U.val.hom V.val.hom inferInstance inferInstance
  refine ⟨Over.mk d, _, f ≫ j, coprod.inl ≫ j, coprod.inr ≫ j, conn,
    ?_, ?_, ?_, ?_, fiber (X := U) (isPullback_inl_inl_coprodMap _ _) j,
    fiber (X := V) (isPullback_inr_inr_coprodMap _ _) j⟩
  · unfold j
    infer_instance
  · unfold j
    infer_instance
  · change (coprod.inl ≫ (coprodSpec k k ≫ e)) ≫ d = _
    rw [← Category.assoc, coprodSpec_inl]
    unfold e d
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact Spec.map_id _
  · change (coprod.inr ≫ (coprodSpec k k ≫ e)) ≫ d = _
    rw [← Category.assoc, coprodSpec_inr]
    unfold e d
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact Spec.map_id _

end
end OMA.Aux_mo_401146

open OMA.Aux_mo_401146
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401146.main) := by
  intro h
  obtain ⟨U,A,_,ha⟩ := h (ZMod 2) 1 (by decide)
  obtain ⟨V,B,_,hb⟩ := h (ZMod 2) 2 (by decide)
  have iso (i : Fin 2) : Nonempty ((A 0).val ≅ (B i).val) := by
    obtain ⟨j,hj,_⟩ := ha _ (common U (B i))
    rwa [Subsingleton.elim j 0] at hj
  obtain ⟨j,_,hj⟩ := hb _ (common V (A 0))
  have eq (i : Fin 2) : i = j := hj i ⟨(iso i).some.symm⟩
  exact absurd ((eq 0).trans (eq 1).symm) (by decide)
