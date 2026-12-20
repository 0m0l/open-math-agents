import OMAStatements.S_mo_448533
import Mathlib

-- Problem: mo-448533
-- Upstream: https://mathoverflow.net/questions/448533
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_448533
open CategoryTheory Set Simplicial unitInterval OMA.S_mo_448533
universe u

lemma path_eq {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    {x y : X} (p : Path x y) : x = y := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1

lemma liftMap (S : SSet.{u}) (X Y : TopCat.{u}) [TotallyDisconnectedSpace Y]
    (f : X ⟶ Y) (g : Y → X) (hg : ∀ y, f (g y) = y)
    (h : SSet.toTop.obj S ⟶ Y) : ∃ k : SSet.toTop.obj S ⟶ X, k ≫ f = h := by
  let a := sSetTopAdj.homEquiv S Y h
  let b : S ⟶ TopCat.toSSet.obj X :=
    { app := fun n => ↾fun s => (X.toSSetObjEquiv n).symm
        (ContinuousMap.const _ (g (((a ≫ (TopCat.toSSetIsoConst Y).hom).app n) s)))
      naturality := by
        intro n m i
        ext s
        have e := ConcreteCategory.congr_hom
          ((a ≫ (TopCat.toSSetIsoConst Y).hom).naturality i) s
        dsimp at e ⊢
        rw [e]
        rfl }
  refine ⟨(sSetTopAdj.homEquiv S X).symm b, (sSetTopAdj.homEquiv S Y).injective ?_⟩
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  change b ≫ TopCat.toSSet.map f = a
  ext n s
  apply (Y.toSSetObjEquiv n).injective
  ext z
  change f (g (((TopCat.toSSetIsoConst Y).hom.app n) (a.app n s))) = _
  rw [hg]
  have e := ConcreteCategory.congr_hom ((TopCat.toSSetIsoConst Y).hom_inv_id_app n) (a.app n s)
  exact congrArg (fun w => Y.toSSetObjEquiv n w z) e

lemma first (S : SSet.{u}) (e : ContinuousMap.HomotopyEquiv ℚ (SSet.toTop.obj S)) : False := by
  let A := WithTopology (ULift.{u} ℚ) ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let f : C(A, ULift.{u} ℚ) := ⟨WithTopology.ofTopology, continuous_of_discreteTopology⟩
  let h := (⟨ULift.up, Homeomorph.ulift.symm.continuous⟩ : C(ℚ, ULift.{u} ℚ)).comp e.invFun
  obtain ⟨k,hk⟩ := liftMap S (TopCat.of A) (TopCat.of (ULift.{u} ℚ))
    (TopCat.ofHom f) (WithTopology.toTopology ⊥) (fun _ => rfl) (TopCat.ofHom h)
  obtain ⟨H⟩ := e.left_inv
  let l : C(ℚ,A) := k.hom.comp e.toFun
  have hl (x : ℚ) : (f (l x)).down = x := by
    have q : f (l x) = h (e.toFun x) := ConcreteCategory.congr_hom hk (e.toFun x)
    rw [q]
    exact path_eq (H.evalAt x)
  have hi : Function.Injective l := Function.LeftInverse.injective
    (show Function.LeftInverse (fun a => (f a).down) l from hl)
  apply not_isOpen_singleton (0 : ℚ)
  have he : l ⁻¹' {l 0} = {(0 : ℚ)} := by ext x; exact hi.eq_iff
  rw [← he]
  exact (isOpen_discrete _).preimage l.continuous

variable {D : Type u} [SmallCategory D]

lemma detect (x y : D) (p : Path (vertex x) (vertex y)) : Zigzag x y := by
  classical
  let B := TopCat.of (ULift.{u} Bool)
  let a : nerve D ⟶ (Functor.const _).obj (↑B : Type u) :=
    { app := fun _ => ↾fun s => ULift.up (decide (Zigzag x (s.obj 0)))
      naturality := by
        intro n m i
        ext s
        let j := i.unop (0 : Fin (m.unop.len + 1))
        have z := Zigzag.of_hom (s.map (homOfLE (show 0 ≤ j from Fin.zero_le _)))
        change ULift.up (decide (Zigzag x (s.obj j))) =
          ULift.up (decide (Zigzag x (s.obj 0)))
        simp only [show Zigzag x (s.obj j) ↔ Zigzag x (s.obj 0) from
          ⟨fun h => h.trans z.symm, fun h => h.trans z⟩] }
  let b := a ≫ (TopCat.toSSetIsoConst B).inv
  let f := (sSetTopAdj.homEquiv (nerve D) B).symm b
  have hf (w : D) : f (vertex w) = ULift.up (decide (Zigzag x w)) := by
    have eq : sSetTopAdj.unit.app (nerve D) ≫ TopCat.toSSet.map f = b := by
      rw [← sSetTopAdj.homEquiv_unit _ _ f]
      exact Equiv.apply_symm_apply _ _
    exact congrArg TopCat.toSSetObj₀Equiv
      (ConcreteCategory.congr_hom (NatTrans.congr_app eq _) (nerveEquiv.symm w))
  have h := path_eq (p.map f.hom.continuous)
  rw [hf, hf] at h
  simpa [Zigzag.refl] using congrArg ULift.down h.symm

lemma edge {x y : D} (f : x ⟶ y) : Joined (vertex x) (vertex y) := by
  let a := sSetTopAdj.unit.app (nerve D)
  let s : nerve D _⦋1⦌ := ComposableArrows.mk₁ f
  let t := a.app _ s
  have face (i : Fin 2) :
      vertex (nerveEquiv ((nerve D).δ i s)) =
      (SSet.toTop.obj (nerve D)).toSSetObjEquiv _ t (stdSimplex.map i.succAbove
        (default : stdSimplex ℝ (Fin 1))) := by
    unfold vertex
    erw [Equiv.symm_apply_apply]
    have eq := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ i).op) s
    exact (congrArg TopCat.toSSetObj₀Equiv eq).trans
      (TopCat.toSSetObjEquiv_δ_apply t i default)
  have ex : vertex x = _ := face 1
  have ey : vertex y = _ := face 0
  rw [ex, ey]
  exact (PathConnectedSpace.joined _ _).map (ContinuousMap.continuous _)

lemma reach {x y : D} (h : Zigzag x y) : Joined (vertex x) (vertex y) := by
  induction h with
  | refl => exact Joined.refl _
  | tail _ z ih =>
    apply ih.trans
    rcases z with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact edge f
    · exact (edge f).symm

lemma impossible : ¬ PathFunctorExists := by
  rintro ⟨one, mul, _, _, left, right, _, _, ident, nat⟩
  let T := TopCat.of I
  let X := TopCat.of (I × I)
  let c (x : I) := ContinuousMap.const I x
  have hc (x : I) : one T x = c x := by
    obtain ⟨e, _, _, _, _, _, _, _, _, _, he⟩ := ident T T (c x) x
    ext1 t
    obtain ⟨s,rfl⟩ := e.surjective t
    exact (he s).symm
  let d := ContinuousMap.id I
  let p := d.prodMk (c 0)
  let q := (c 1).prodMk d
  let r : C(I, I × I) := mul X p q
  have proj (f : C(I × I, I)) : SamePath (f.comp r) (mul T (f.comp p) (f.comp q)) :=
    nat X T f p q rfl
  have both (f : C(I × I, I)) (g : C(I, I))
      (h : SamePath (mul T (f.comp p) (f.comp q)) g) :
      ∃ e : I → I, e 0 = 0 ∧ e 1 = 1 ∧ StrictMono e ∧ ∀ t, f (r t) = g (e t) := by
    obtain ⟨a, _, _, a0, a1, ha, _, _, _, _, ea⟩ := proj f
    obtain ⟨b, _, _, b0, b1, hb, _, _, _, _, eb⟩ := h
    exact ⟨b ∘ a, by simp [a0,b0], by simp [a1,b1], hb.comp ha,
      fun t => (ea t).trans (eb _)⟩
  have h₁ := right T d
  change SamePath (mul T d (one T (1 : I))) d at h₁
  rw [hc] at h₁
  have h₂ := left T d
  change SamePath (mul T (one T (0 : I)) d) d at h₂
  rw [hc] at h₂
  obtain ⟨a, _, a1, ha, ea⟩ := both ContinuousMap.fst d h₁
  obtain ⟨b, b0, _, hb, eb⟩ := both ContinuousMap.snd d h₂
  let F : C(I × I, I) := ⟨fun z => min (σ z.1) z.2,
    (continuous_symm.comp continuous_fst).min continuous_snd⟩
  have fp : F.comp p = c 0 := by
    ext1 t
    exact min_eq_right (show (0 : I) ≤ σ t from bot_le)
  have fq : F.comp q = c 0 := by
    ext1 t
    change min (σ 1) t = 0
    rw [symm_one]
    exact min_eq_left bot_le
  have h₃ := left T (c 0)
  change SamePath (mul T (one T (0 : I)) (c 0)) (c 0) at h₃
  rw [hc] at h₃
  obtain ⟨_, _, _, _, ez⟩ := both F (c 0) (by rw [fp, fq]; exact h₃)
  obtain ⟨t, ht, ht'⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  have z : min (σ (r t).1) (r t).2 = 0 := ez t
  have ax : (r t).1 = a t := ea t
  have by' : (r t).2 = b t := eb t
  rw [ax, by'] at z
  rcases min_choice (σ (a t)) (b t) with e | e
  · exact (ha ht').ne ((symm_eq_zero.mp (e.symm.trans z)).trans a1.symm)
  · exact (hb ht).ne (b0.trans (z.symm.trans e))

end OMA.Aux_mo_448533

open OMA.Aux_mo_448533 in
theorem OMA.solution : type_of% @OMA.S_mo_448533.main := by
  refine ⟨?_, fun _ _ x y => ⟨fun ⟨p⟩ => detect x y p, reach⟩, ?_, impossible⟩
  · intro h
    obtain ⟨D, _, ⟨e⟩⟩ := h (TopCat.of ℚ)
    exact first _ e
  · rintro X ⟨f,h⟩
    obtain ⟨p⟩ := (h 0 1).mp (by decide)
    exact absurd ((h 1 0).mpr ⟨p.symm⟩) (by decide)
