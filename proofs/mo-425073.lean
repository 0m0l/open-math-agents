import OMAStatements.S_mo_425073
import Mathlib

/-!
Colourings are arbitrary functions on the discrete space of components.
For gluing, split a colouring into two restrictions indexed by their common
seam value. Conversely the matching restrictions descend to the quotient.
-/

open OMA.S_mo_425073 in
theorem OMA.solution : type_of% @OMA.S_mo_425073.main := by
  classical
  have count (M : Type) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M] :
      Finite (FieldOn M) ∧ Nat.card (FieldOn M) = 2 ^ Nat.card (ConnectedComponents M) := by
    let e : FieldOn M ≃ (ConnectedComponents M → Bool) :=
      { toFun := fun f => f.continuous.connectedComponentsLift
        invFun := fun g => ⟨fun x => g x,
          (continuous_of_discreteTopology (f := g)).comp ConnectedComponents.continuous_coe⟩
        left_inv := fun _ => rfl
        right_inv := by
          intro g
          funext c
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          rfl }
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  refine ⟨count, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N _ _ _ _ _ _
    rw [(count M).2, (count N).2]
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.eq_iff
  · intro M N A B _ _ e i j a b
    apply Nat.card_congr
    exact
      { toFun := fun f => ⟨⟨fun x => f.val (e x), f.val.continuous.comp e.continuous⟩,
          f.property⟩
        invFun := fun g => ⟨⟨fun y => g.val (e.symm y), g.val.continuous.comp e.symm.continuous⟩,
          fun x => by change g.val (e.symm (e (i x))) = _; rw [e.symm_apply_apply, g.property.1],
          fun y => by change g.val (e.symm (e (j y))) = _; rw [e.symm_apply_apply, g.property.2]⟩
        left_inv := by
          intro f
          apply Subtype.ext
          apply ContinuousMap.ext
          intro y
          exact congrArg f.val (e.apply_symm_apply y)
        right_inv := by
          intro g
          apply Subtype.ext
          apply ContinuousMap.ext
          intro x
          exact congrArg g.val (e.symm_apply_apply x) }
  · intro A T _ _ hT s t a b
    have hc (f : FieldOn (A × T)) (x : A) (u v : T) : f (x,u) = f (x,v) :=
      hT.constant (f := fun z => f (x,z))
        (f.continuous.comp (continuous_const.prodMk continuous_id))
    constructor
    · rintro rfl
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨⟨fun p => a p.1, a.continuous.comp continuous_fst⟩,
        fun _ => rfl, fun _ => rfl⟩, ?_⟩
      intro g
      apply Subtype.ext
      apply ContinuousMap.ext
      rintro ⟨x,u⟩
      exact (hc g.val x u s).trans (g.property.1 x)
    · intro hab
      have hem : IsEmpty (Extends (fun x => (x,s)) (fun x => (x,t)) a b) := by
        refine ⟨fun g => hab (ContinuousMap.ext fun x => ?_)⟩
        exact (g.property.1 x).symm.trans ((hc g.val x s t).trans (g.property.2 x))
      exact Nat.card_eq_zero.mpr (Or.inl hem)
  · intro M N _ _
    constructor
    · intro f g h
      apply ContinuousMap.ext
      rintro (x | y)
      · exact DFunLike.congr_fun (congrArg Prod.fst h) x
      · exact DFunLike.congr_fun (congrArg Prod.snd h) y
    · rintro ⟨f,g⟩
      exact ⟨⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩, rfl⟩
  · intro M N A B D E _ _ i j k l a b d e
    unfold entry
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact
      { toFun := fun f =>
          (⟨⟨fun x => f.val (.inl x), f.val.continuous.comp continuous_inl⟩,
            fun x => f.property.1 (.inl x), fun y => f.property.2 (.inl y)⟩,
           ⟨⟨fun y => f.val (.inr y), f.val.continuous.comp continuous_inr⟩,
            fun x => f.property.1 (.inr x), fun y => f.property.2 (.inr y)⟩)
        invFun := fun p =>
          ⟨⟨Sum.elim p.1.val p.2.val, p.1.val.continuous.sumElim p.2.val.continuous⟩,
            Sum.rec p.1.property.1 p.2.property.1, Sum.rec p.1.property.2 p.2.property.2⟩
        left_inv := by
          intro f
          apply Subtype.ext
          apply ContinuousMap.ext
          rintro (_ | _) <;> rfl
        right_inv := fun _ => rfl }
  · intro M N A B D _ _ _ _ _ _ _ _ i j k l a d
    have fm := (count M).1
    have fn := (count N).1
    let P (b : FieldOn B) := Extends i j a b × Extends k l b d
    have fp (b : FieldOn B) : Finite (P b) := by
      unfold P Extends
      infer_instance
    let Q := Extends (left j k ∘ i) (right j k ∘ l) a d
    have hl : Continuous (left j k) := continuous_quot_mk.comp continuous_inl
    have hr : Continuous (right j k) := continuous_quot_mk.comp continuous_inr
    have glue (y : B) : left j k (j y) = right j k (k y) :=
      Quot.sound ⟨y, rfl, rfl⟩
    let split : Q → Σ b, P b := fun f =>
      ⟨⟨fun y => f.val (left j k (j y)), f.val.continuous.comp (hl.comp j.continuous)⟩,
       ⟨⟨fun x => f.val (left j k x), f.val.continuous.comp hl⟩, f.property.1, fun _ => rfl⟩,
       ⟨⟨fun x => f.val (right j k x), f.val.continuous.comp hr⟩,
        fun y => congrArg f.val (glue y).symm, f.property.2⟩⟩
    have compat (b : FieldOn B) (p : P b) :
        ∀ x y, seam j k x y → Sum.elim p.1.val p.2.val x = Sum.elim p.1.val p.2.val y := by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact (p.1.property.2 z).trans (p.2.property.1 z).symm
    let join : (Σ b, P b) → Q := fun ⟨b,p⟩ =>
      ⟨⟨Quot.lift _ (compat b p), continuous_quot_lift (compat b p)
        (p.1.val.continuous.sumElim p.2.val.continuous)⟩, p.1.property.1, p.2.property.2⟩
    have eqv : Q ≃ (Σ b, P b) :=
      { toFun := split
        invFun := join
        left_inv := by
          intro f
          apply Subtype.ext
          apply ContinuousMap.ext
          intro x
          induction x using Quot.inductionOn with
          | h x => cases x <;> rfl
        right_inv := by
          rintro ⟨b,p⟩
          apply Sigma.ext
          · exact ContinuousMap.ext p.1.property.2
          · have aux (b c : FieldOn B) (p : P b) (q : P c) (h : b = c)
                (h₁ : p.1.val = q.1.val) (h₂ : p.2.val = q.2.val) : HEq p q := by
              subst c
              exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
            exact aux _ _ _ _ (ContinuousMap.ext p.1.property.2) rfl rfl }
    change Nat.card Q = _
    rw [Nat.card_congr eqv, Nat.card_sigma]
    exact Finset.sum_congr rfl fun b _ => Nat.card_prod _ _
