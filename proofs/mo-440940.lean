import OMAStatements.S_mo_440940
import Mathlib

-- Problem: mo-440940
-- Upstream: https://mathoverflow.net/questions/440940
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_440940

namespace OMA.Aux_mo_440940

universe u
variable {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {I : Type u} [Preorder I]
variable (A : Charts f g I)

lemma compat (i : I) (z : A.D.obj i) : f (A.a.app i z) = g (A.b.app i z) := by
  rw [← Scheme.Hom.comp_apply, A.square, Scheme.Hom.comp_apply]

lemma directed (R : Refines A) (H : Transition A) :
    (A.D ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj xi xj e
  change A.D.map fi xi = A.D.map fj xj at e
  let z := A.D.map fi xi
  obtain ⟨l, li, lj, hl⟩ := R i j _ _ (compat A k z)
    (((H fi).2 z).mp ⟨xi, rfl⟩) (((H fj).2 z).mp ⟨xj, e.symm⟩)
  let a := homOfLE li
  let b := homOfLE lj
  obtain ⟨x, hx⟩ := ((H (a ≫ fi)).2 z).mpr hl
  have := (H fi).1
  have := (H fj).1
  refine ⟨l, a, b, x, ?_, ?_⟩
  · change A.D.map a x = xi
    apply (A.D.map fi).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← A.D.map_comp]
    exact hx
  · change A.D.map b x = xj
    apply (A.D.map fj).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← A.D.map_comp, Subsingleton.elim (b ≫ fj) (a ≫ fi)]
    exact hx.trans e

lemma construct (R : Refines A) (H : Transition A) :
    ∃ (c : Cocone A.D) (p : c.pt ⟶ X) (q : c.pt ⟶ Y),
      Glued A c p q ∧ Nonempty (IsColimit c) := by
  have : ∀ {i j : I} (h : i ⟶ j), IsOpenImmersion (A.D.map h) := fun h => (H h).1
  have := directed A R H
  let p := colimit.desc A.D (Cocone.mk X A.a)
  let q := colimit.desc A.D (Cocone.mk Y A.b)
  have hp (i : I) : colimit.ι A.D i ≫ p = A.a.app i := colimit.ι_desc (Cocone.mk X A.a) i
  have hq (i : I) : colimit.ι A.D i ≫ q = A.b.app i := colimit.ι_desc (Cocone.mk Y A.b) i
  refine ⟨colimit.cocone A.D, p, q, ⟨?_, fun i => ⟨hp i, hq i⟩, ?_,
    Scheme.IsLocallyDirected.ι_jointly_surjective A.D⟩, ⟨colimit.isColimit _⟩⟩
  · apply colimit.hom_ext
    intro i
    rw [← Category.assoc, hp, ← Category.assoc, hq, A.square]
  intro i
  refine ⟨inferInstanceAs (IsOpenImmersion (colimit.ι A.D i)), ?_⟩
  intro z
  change z ∈ Set.range (colimit.ι A.D i) ↔ Inside A i (p z) (q z)
  constructor
  · rintro ⟨x, rfl⟩
    rw [← Scheme.Hom.comp_apply, hp, ← Scheme.Hom.comp_apply, hq]
    exact A.lands i x
  · obtain ⟨j, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective A.D z
    rw [← Scheme.Hom.comp_apply, hp, ← Scheme.Hom.comp_apply, hq]
    intro hi
    obtain ⟨k, ki, kj, hk⟩ := R i j _ _ (compat A j x) hi (A.lands j x)
    obtain ⟨y, rfl⟩ := ((H (homOfLE kj)).2 x).mpr hk
    refine ⟨A.D.map (homOfLE ki) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, colimit.w, ← Scheme.Hom.comp_apply, colimit.w]

variable {A} {c : Cocone A.D} {p : c.pt ⟶ X} {q : c.pt ⟶ Y}

lemma converse (G : Glued A c p q) : Transition A := by
  intro i j h
  have := (G.2.2.1 j).1
  have : IsOpenImmersion (A.D.map h ≫ c.ι.app j) := by
    rw [c.w]
    exact (G.2.2.1 i).1
  refine ⟨IsOpenImmersion.of_comp _ (c.ι.app j), fun z => ?_⟩
  rw [← (G.2.1 j).1, ← (G.2.1 j).2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    ← (G.2.2.1 i).2, ← c.w h]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (c.ι.app j).isOpenEmbedding.injective hx⟩

lemma factor (G : Glued A c p q) (i : I) {T : Scheme.{u}} (m : T ⟶ c.pt)
    (h : ∀ t : T, Inside A i ((m ≫ p) t) ((m ≫ q) t)) :
    ∃ l : T ⟶ A.D.obj i, l ≫ c.ι.app i = m := by
  have := (G.2.2.1 i).1
  have sub : Set.range m ⊆ Set.range (c.ι.app i) := by
    rintro _ ⟨t, rfl⟩
    exact ((G.2.2.1 i).2 _).mpr (h t)
  exact ⟨_, IsOpenImmersion.lift_fac (c.ι.app i) m sub⟩

lemma localOfPB (G : Glued A c p q) (P : IsPullback p q f g) : LocalProducts A := by
  intro i T x y e h
  have := (G.2.2.1 i).1
  obtain ⟨l, hl⟩ := factor G i (P.lift x y e) (by rw [P.lift_fst, P.lift_snd]; exact h)
  refine ⟨l, ⟨?_, ?_⟩, ?_⟩
  · rw [← (G.2.1 i).1, ← Category.assoc, hl, P.lift_fst]
  · rw [← (G.2.1 i).2, ← Category.assoc, hl, P.lift_snd]
  · rintro m ⟨hm, hn⟩
    apply (cancel_mono (c.ι.app i)).mp
    rw [hl]
    apply P.hom_ext
    · rw [Category.assoc, (G.2.1 i).1, hm, P.lift_fst]
    · rw [Category.assoc, (G.2.1 i).2, hn, P.lift_snd]

lemma localLift (G : Glued A c p q) (L : LocalProducts A)
    (i : I) {T : Scheme.{u}} (x : T ⟶ X) (y : T ⟶ Y) (e : x ≫ f = y ≫ g)
    (h : ∀ t : T, Inside A i (x t) (y t)) :
    ∃! m : T ⟶ c.pt, m ≫ p = x ∧ m ≫ q = y := by
  obtain ⟨l, ⟨hl, hr⟩, hu⟩ := L i T x y e h
  refine ⟨l ≫ c.ι.app i, ⟨by rw [Category.assoc, (G.2.1 i).1, hl],
    by rw [Category.assoc, (G.2.1 i).2, hr]⟩, ?_⟩
  rintro m ⟨mp, mq⟩
  obtain ⟨n, hn⟩ := factor G i m (by rw [mp, mq]; exact h)
  have he : n = l := hu n ⟨by rw [← (G.2.1 i).1, ← Category.assoc, hn, mp],
    by rw [← (G.2.1 i).2, ← Category.assoc, hn, mq]⟩
  rw [← he, hn]

lemma globalLift (G : Glued A c p q) (L : LocalProducts A) (C : Covers A)
    {T : Scheme.{u}} (x : T ⟶ X) (y : T ⟶ Y) (e : x ≫ f = y ≫ g) :
    ∃! m : T ⟶ c.pt, m ≫ p = x ∧ m ≫ q = y := by
  let U : I → T.Opens := fun i => x ⁻¹ᵁ A.U i ⊓ y ⁻¹ᵁ A.V i
  have hc : TopologicalSpace.IsOpenCover U := by
    apply top_le_iff.mp
    intro t _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact C (x t) (y t) (by rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply])
  let D := T.openCoverOfIsOpenCover U hc
  have inside (i : D.I₀) (t : D.X i) : Inside A i (x (D.f i t)) (y (D.f i t)) := by
    change ↥(U i) at t
    exact t.2
  have loc (i : D.I₀) {S : Scheme.{u}} (a : S ⟶ D.X i) :
      ∃! m : S ⟶ c.pt, m ≫ p = (a ≫ D.f i) ≫ x ∧ m ≫ q = (a ≫ D.f i) ≫ y :=
    localLift G L i _ _ (by rw [Category.assoc, e, ← Category.assoc (a ≫ D.f i)]) (fun t => inside i (a t))
  have base (i : D.I₀) :
      ∃! m : D.X i ⟶ c.pt, m ≫ p = D.f i ≫ x ∧ m ≫ q = D.f i ≫ y :=
    localLift G L i _ _ (by rw [Category.assoc, e, ← Category.assoc]) (inside i)
  choose m hm using fun i => (base i).exists
  have agree (i j : D.I₀) :
      pullback.fst (D.f i) (D.f j) ≫ m i = pullback.snd _ _ ≫ m j := by
    apply (loc i (pullback.fst (D.f i) (D.f j))).unique
    · constructor <;> simp only [Category.assoc, (hm i).1, (hm i).2]
    · rw [pullback.condition]
      constructor <;> simp only [Category.assoc, (hm j).1, (hm j).2]
  refine ⟨D.glueMorphisms m agree, ⟨?_, ?_⟩, ?_⟩
  · apply D.hom_ext
    intro i
    rw [← Category.assoc, D.ι_glueMorphisms, (hm i).1]
  · apply D.hom_ext
    intro i
    rw [← Category.assoc, D.ι_glueMorphisms, (hm i).2]
  · rintro n ⟨np, nq⟩
    apply D.hom_ext
    intro i
    rw [D.ι_glueMorphisms]
    exact (base i).unique ⟨by rw [Category.assoc, np], by rw [Category.assoc, nq]⟩ (hm i)

end OMA.Aux_mo_440940

open OMA.Aux_mo_440940

theorem OMA.solution : type_of% @OMA.S_mo_440940.main := by
  intro X Y Z f g I inst A
  constructor
  · intro R
    refine ⟨construct A R, ?_⟩
    rintro ⟨c, p, q, G, _⟩
    exact converse G
  intro C c p q G
  refine ⟨localOfPB G, fun L => ?_⟩
  have H (s : PullbackCone f g) := globalLift G L C s.fst s.snd s.condition
  choose l hl using fun s => (H s).exists
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk G.1 l
    (fun s => (hl s).1) (fun s => (hl s).2)
    (fun s m a b => (H s).unique ⟨a, b⟩ (hl s)))
