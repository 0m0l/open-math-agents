import OMAStatements.S_mo_169034

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_169034

namespace OMA.S_mo_169034

private theorem map_ext {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    {f g : RelMap r s} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

private theorem site_finite_limits : HasFiniteLimits EqSpace := by
  constructor
  intro J _ _
  constructor
  intro F
  let A := { x : ∀ j, (F.obj j).carrier // ∀ {i j} (f : i ⟶ j), (F.map f).fn (x i) = x j }
  let L : EqSpace :=
    ⟨A, fun x y => ∀ j, (F.obj j).rel (x.1 j) (y.1 j),
      ⟨fun x j => (F.obj j).equiv.refl (x.1 j),
       fun h j => (F.obj j).equiv.symm (h j),
       fun h k j => (F.obj j).equiv.trans (h j) (k j)⟩⟩
  let c : Cone F :=
    { pt := L
      π :=
        { app := fun j => ⟨fun x => x.1 j, fun h => h j⟩
          naturality := by
            intro i j f
            apply map_ext
            intro x
            exact (x.2 f).symm } }
  refine HasLimit.mk ⟨c, ?_⟩
  refine ⟨fun s => ⟨fun x => ⟨fun j => (s.π.app j).fn x, ?_⟩,
      fun h j => (s.π.app j).respects h⟩, ?_, ?_⟩
  · intro i j f
    exact congrArg (fun m : s.pt ⟶ F.obj j => m.fn x) (s.w f)
  · intro s j
    rfl
  · intro s m hm
    apply map_ext
    intro x
    apply Subtype.ext
    funext j
    exact congrArg (fun n : s.pt ⟶ F.obj j => n.fn x) (hm j)

private theorem map_from_point_mem {X : EqSpace} {S : Sieve X}
    (hS : S ∈ topology X) (x : X.carrier) : S (atPoint x) :=
  S.downward_closed (hS (endpoints X.equiv x x (X.equiv.refl x))) (atPoint false)

/-- Relation-preserving maps glue along sieves detecting every related pair. -/
private theorem sections_sheaf {A : Type} (r : A → A → Prop) :
    Presieve.IsSheaf topology (sections r) := by
  intro X S hS a ha
  let hf := map_from_point_mem hS
  let glued : X.carrier → A := fun x => (a (atPoint x) (hf x)).fn ()
  have agreement {Y : EqSpace} (f : Y ⟶ X) (h : S f) (y : Y.carrier) :
      glued (f.fn y) = (a f h).fn y := by
    have eq : atPoint (f.fn y) = atPoint y ≫ f := rfl
    exact congrArg (fun s : RelMap point.rel r => s.fn ())
      (ha (𝟙 point) (atPoint y) (hf (f.fn y)) h (by rw [Category.id_comp, eq]))
  have preserves {x y} (hxy : X.rel x y) : r (glued x) (glued y) := by
    let f : probe ⟶ X := endpoints X.equiv x y hxy
    have ex : glued x = (a f (hS f)).fn false := agreement f (hS f) false
    have ey : glued y = (a f (hS f)).fn true := agreement f (hS f) true
    rw [ex, ey]
    exact (a f (hS f)).respects (show probe.rel false true from trivial)
  refine ⟨⟨glued, preserves⟩, ?_, ?_⟩
  · intro Y f h
    exact map_ext (agreement f h)
  · intro s hs
    apply map_ext
    intro x
    exact congrArg (fun t : RelMap point.rel r => t.fn ()) (hs (atPoint x) (hf x))

private theorem site_subcanonical : topology.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _
    (fun X => sections_sheaf X.rel)

private theorem mono_of_injective {X Y : EqSpace} (f : X ⟶ Y)
    (hf : Function.Injective f.fn) : Mono f where
  right_cancellation _ _ eq := map_ext fun x =>
    hf (congrArg (fun t : _ ⟶ Y => t.fn x) eq)

private theorem images_open : ImagesCoveredByMonos := by
  intro X Y f q
  constructor
  · rintro ⟨g, rfl⟩
    by_cases h : (g ≫ f).fn false = (g ≫ f).fn true
    · let m : point ⟶ Y := atPoint ((g ≫ f).fn false)
      have hm : Mono m := mono_of_injective m (by intro a b _; exact Subsingleton.elim a b)
      let k : probe ⟶ point := ⟨fun _ => (), fun _ => trivial⟩
      refine ⟨point, m, hm, ⟨atPoint (g.fn false), rfl⟩, k, ?_⟩
      apply map_ext
      intro b
      cases b
      · rfl
      · exact h
    · refine ⟨probe, g ≫ f, mono_of_injective _ ?_, ⟨g, rfl⟩, 𝟙 probe, Category.id_comp _⟩
      intro a b e
      cases a <;> cases b
      · rfl
      · exact False.elim (h e)
      · exact False.elim (h e.symm)
      · rfl
  · rintro ⟨Z, m, _, ⟨l, hl⟩, ⟨k, hk⟩⟩
    exact ⟨k ≫ l, by rw [Category.assoc, hl, hk]⟩

private def isInitial_of_empty (Y : EqSpace) (h : IsEmpty Y.carrier) : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun _ => ⟨fun x => (h.false x).elim, fun {x} _ => (h.false x).elim⟩)
    (fun _ _ => map_ext fun x => (h.false x).elim)

private theorem empty_sieve_initial (Y : EqSpace) (h : IsInitial Y) : ⊥ ∈ topology Y := by
  intro f
  let e : EqSpace := indiscrete PEmpty
  exact (h.to e).fn (f.fn false) |>.elim

private theorem sum_cover {I : Type} (A : I → EqSpace) :
    Sieve.ofArrows A (sumInclusion A) ∈ topology (sumSpace A) := by
  intro f
  have he := f.respects (show probe.rel false true from trivial)
  generalize hf : f.fn false = x at he
  generalize hg : f.fn true = y at he
  cases he with
  | same h =>
    let g : probe ⟶ A _ := endpoints (A _).equiv _ _ h
    refine ⟨A _, g, sumInclusion A _, ⟨_⟩, ?_⟩
    apply map_ext
    intro b
    cases b
    · exact hf.symm
    · exact hg.symm

private theorem sum_disjoint {I : Type} (A : I → EqSpace) {i j : I} (hne : i ≠ j)
    {Y : EqSpace} (a : Y ⟶ A i) (b : Y ⟶ A j)
    (eq : a ≫ sumInclusion A i = b ≫ sumInclusion A j) : Nonempty (IsInitial Y) :=
  ⟨isInitial_of_empty Y ⟨fun y => hne (congrArg (fun f : Y ⟶ sumSpace A => (f.fn y).1) eq)⟩⟩

private def site_sum_colimit {I : Type} (A : I → EqSpace) :
    IsColimit (Cofan.mk (sumSpace A) (sumInclusion A)) := by
  refine Cofan.IsColimit.mk _ (fun s => ⟨fun x => (s.inj x.1).fn x.2, ?_⟩) ?_ ?_
  · intro _ _ h
    cases h with
    | same h => exact (s.inj _).respects h
  · intro s i
    rfl
  · intro s m hm
    apply map_ext
    rintro ⟨i, x⟩
    exact congrArg (fun f : A i ⟶ s.pt => f.fn x) (hm i)

private theorem sums_compatible : SumsCompatible site_subcanonical := by
  have := site_subcanonical
  intro I A
  let c : Cofan A := Cofan.mk (sumSpace A) (sumInclusion A)
  have hm (i : I) : Mono (sumInclusion A i) :=
    mono_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have (i : I) : Mono (c.inj i) := hm i
  exact ⟨⟨site_sum_colimit A⟩, sum_cover A, hm, sum_disjoint A,
    ⟨topology.isColimitCofanMkYoneda A (c := c) (sum_cover A) empty_sieve_initial (sum_disjoint A)⟩⟩

private def site_terminal : IsTerminal point :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => (), fun _ => trivial⟩)
    (fun _ _ => map_ext fun _ => Subsingleton.elim _ _)

private theorem summands_represented : SummandsRepresented site_subcanonical := by
  have := site_finite_limits
  have := site_subcanonical
  let Y := topology.yoneda
  have : FinitaryExtensive (Sheaf topology (Type 1)) :=
    finitaryExtensive_of_reflective (sheafificationAdjunction topology (Type 1))
  let A : WalkingPair → EqSpace := fun _ => point
  let i (k : WalkingPair) := Y.map (sumInclusion A k)
  let c := BinaryCofan.mk (i WalkingPair.left) (i WalkingPair.right)
  let T := Y.obj point
  let t : IsTerminal T := site_terminal.isTerminalObj Y point
  obtain ⟨hc₀⟩ := (sums_compatible A).2.2.2.2
  have hc : IsColimit c := by
    let lift (s : BinaryCofan T T) : Cofan (fun _ : WalkingPair => T) :=
      Cofan.mk s.pt fun k => match k with | .left => s.inl | .right => s.inr
    refine BinaryCofan.isColimitMk (fun s => hc₀.desc (lift s))
      (fun s => hc₀.fac (lift s) ⟨WalkingPair.left⟩)
      (fun s => hc₀.fac (lift s) ⟨WalkingPair.right⟩) ?_
    intro s m ha hb
    exact hc₀.uniq (lift s) m (fun ⟨k⟩ => by cases k <;> assumption)
  intro F G X f g h
  obtain ⟨hi⟩ := h
  let a := t.from F
  let b := t.from G
  let d := hi.desc (BinaryCofan.mk (a ≫ c.inl) (b ≫ c.inr))
  have hd₁ : a ≫ c.inl = f ≫ d :=
    (hi.fac (BinaryCofan.mk (a ≫ c.inl) (b ≫ c.inr)) ⟨WalkingPair.left⟩).symm
  have hd₂ : b ≫ c.inr = g ≫ d :=
    (hi.fac (BinaryCofan.mk (a ≫ c.inl) (b ≫ c.inr)) ⟨WalkingPair.right⟩).symm
  have cart : IsPullback f a d c.inl := by
    have hVK := ((BinaryCofan.isVanKampen_iff c).1 (FinitaryExtensive.vanKampen c hc)
      (BinaryCofan.mk f g) a b d hd₁ hd₂).1 ⟨hi⟩
    exact hVK.1
  let d' : X ⟶ sumSpace A := Y.preimage d
  let m := sumInclusion A WalkingPair.left
  have hdm : Y.map d' = d := Functor.map_preimage _ _
  have cart' := (IsPullback.of_hasPullback d' m).map Y
  rw [hdm] at cart'
  exact ⟨pullback d' m, ⟨cart.isoPullback ≪≫ cart'.isoPullback.symm⟩⟩

private theorem bit_group_laws : InternalGroupLaws := by
  constructor
  · intro X g h k
    exact ⟨map_ext (fun _ => add_assoc _ _ _), map_ext (fun _ => zero_add _),
      map_ext (fun _ => add_zero _), map_ext (fun _ => neg_add_cancel _),
      map_ext (fun _ => add_neg_cancel _)⟩
  · intros
    exact ⟨rfl, rfl, rfl⟩

private theorem projection_local : Presheaf.IsLocallySurjective topology projection := by
  constructor
  intro X p f
  let b : probe ⟶ base := f ≫ p
  let i := b.fn false
  let j := b.fn true
  have twists : ∀ i j : Fin 3, twist i i = 0 ∧ twist i j + twist j i = 0 := by decide
  let lift : total.obj (op probe) :=
    ⟨fun a => (b.fn a, if a then twist i j else 0), by
      intro u v _
      cases u <;> cases v
      · change (0 : ZMod 2) = 0 + twist i i
        rw [(twists i i).1, add_zero]
      · change twist i j = 0 + twist i j
        rw [zero_add]
      · change (0 : ZMod 2) = twist i j + twist j i
        exact (twists i j).2.symm
      · change twist i j = twist i j + twist j j
        rw [(twists j j).1, add_zero]⟩
  exact ⟨lift, rfl⟩

private theorem principal {X : EqSpace} (p q : total.obj (op X))
    (hpq : projection.app (op X) p = projection.app (op X) q) :
    ∃! g : X ⟶ bitGroup, translate p g = q := by
  have cover_eq (x : X.carrier) : (p.fn x).1 = (q.fn x).1 :=
    congrArg (fun f : X ⟶ base => f.fn x) hpq
  let g : X ⟶ bitGroup :=
    ⟨fun x => (q.fn x).2 - (p.fn x).2, by
      intro x y h
      symm
      have rp := p.respects h
      have rq := q.respects h
      change (p.fn y).2 = (p.fn x).2 + twist (p.fn x).1 (p.fn y).1 at rp
      change (q.fn y).2 = (q.fn x).2 + twist (q.fn x).1 (q.fn y).1 at rq
      rw [rp, rq, cover_eq x, cover_eq y]
      abel⟩
  refine ⟨g, ?_, ?_⟩
  · apply map_ext
    intro x
    refine Prod.ext (cover_eq x) ?_
    change (p.fn x).2 + ((q.fn x).2 - (p.fn x).2) = (q.fn x).2
    abel
  · intro h hh
    apply map_ext
    intro x
    have he := congrArg (fun z : total.obj (op X) => (z.fn x).2) hh
    change (p.fn x).2 + h.fn x = (q.fn x).2 at he
    change h.fn x = (q.fn x).2 - (p.fn x).2
    rw [← he]
    abel

private theorem total_probe (p q : Vertex) :
    probeRelated total (vertex p) (vertex q) ↔ edge p q := by
  have diagonal (v : Vertex) : edge v v := (vertex v).respects (show point.rel () () from trivial)
  constructor
  · rintro ⟨f, h₀, h₁⟩
    have e₀ : f.fn false = p := congrArg (fun z : total.obj (op point) => z.fn ()) h₀
    have e₁ : f.fn true = q := congrArg (fun z : total.obj (op point) => z.fn ()) h₁
    rw [← e₀, ← e₁]
    exact f.respects (show probe.rel false true from trivial)
  · intro h
    have twists : ∀ i j : Fin 3, twist i j + twist j i = 0 := by decide
    have hs : edge q p := by
      change q.2 = p.2 + twist p.1 q.1 at h
      change p.2 = q.2 + twist q.1 p.1
      rw [h, add_assoc, twists, add_zero]
    refine ⟨⟨fun b => if b then q else p, ?_⟩, rfl, rfl⟩
    intro a b _
    cases a <;> cases b
    · exact diagonal p
    · exact h
    · exact hs
    · exact diagonal q

private theorem representable_probe_transitive (X : EqSpace)
    (p q r : point ⟶ X)
    (hpq : probeRelated (yoneda.obj X) p q)
    (hqr : probeRelated (yoneda.obj X) q r) :
    probeRelated (yoneda.obj X) p r := by
  have recover (u v : point ⟶ X) :
      probeRelated (yoneda.obj X) u v ↔ X.rel (u.fn ()) (v.fn ()) := by
    constructor
    · rintro ⟨f, e₀, e₁⟩
      have h₀ : f.fn false = u.fn () := congrArg (fun z : point ⟶ X => z.fn ()) e₀
      have h₁ : f.fn true = v.fn () := congrArg (fun z : point ⟶ X => z.fn ()) e₁
      rw [← h₀, ← h₁]
      exact f.respects (show probe.rel false true from trivial)
    · intro h
      refine ⟨endpoints X.equiv _ _ h, ?_, ?_⟩
      all_goals
        apply map_ext
        intro u
        cases u
        rfl
  exact (recover p r).2 (X.equiv.trans ((recover p q).1 hpq) ((recover q r).1 hqr))

private theorem map_probe {F G : EqSpaceᵒᵖ ⥤ Type 1} (η : F ⟶ G)
    {p q : F.obj (op point)} (h : probeRelated F p q) :
    probeRelated G (η.app _ p) (η.app _ q) := by
  obtain ⟨a, e₀, e₁⟩ := h
  refine ⟨η.app _ a, ?_, ?_⟩
  · rw [← η.naturality_apply, e₀]
  · rw [← η.naturality_apply, e₁]

private theorem total_not_representable :
    ¬ ∃ X : EqSpace, Nonempty (total ≅ yoneda.obj X) := by
  rintro ⟨X, ⟨η⟩⟩
  let a : Vertex := (0, 0)
  let b : Vertex := (1, 0)
  let c : Vertex := (2, 0)
  have hab : edge a b := by unfold edge a b; decide
  have hbc : edge b c := by unfold edge b c; decide
  have hac : ¬ edge a c := by unfold edge a c; decide
  have H := representable_probe_transitive X _ _ _
    (map_probe η.hom ((total_probe a b).2 hab))
    (map_probe η.hom ((total_probe b c).2 hbc))
  have back := map_probe η.inv H
  have inverse (p : total.obj (op point)) : η.inv.app _ (η.hom.app _ p) = p := by simp
  rw [inverse, inverse] at back
  exact hac ((total_probe a c).1 back)

end OMA.S_mo_169034

theorem OMA.solution : type_of% @OMA.S_mo_169034.main := by
  refine ⟨site_finite_limits, ⟨site_subcanonical, sums_compatible, summands_represented⟩, images_open,
    ⟨site_terminal⟩, bit_group_laws, sections_sheaf edge, projection_local,
    ?_, ?_, principal, total_probe, total_not_representable⟩
  · intros
    rfl
  · intro X p g h
    refine ⟨?_, ?_, rfl⟩
    · apply map_ext
      intro x
      exact Prod.ext rfl (add_zero _)
    · apply map_ext
      intro x
      exact Prod.ext rfl (add_assoc _ _ _)
