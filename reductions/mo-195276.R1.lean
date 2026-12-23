import OMAStatements.S_mo_195276
import Mathlib.Data.Fintype.Card

-- Credit: @bigdegenenergy

namespace OMA.R_mo_195276_R1

open OMA.S_mo_195276

/-- A two-sided inverse up to walking-isomorphism homotopy suffices. -/
def H1 : Prop :=
  ∀ (X Y : SSet) (i : SSetHom X Y),
    (∃ r : SSetHom Y X,
      JoyalHomotopic (r.comp i)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom X X) ∧
      JoyalHomotopic (i.comp r)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom Y Y)) →
    IsJoyalEquiv i

/-- For an inner anodyne map outside the inverse case, extend a specified
homotopy of the restrictions with both of its endpoint maps prescribed. -/
def H2 : Prop :=
  ∀ (X Y : SSet) (i : SSetHom X Y), IsInnerAnodyne i →
    (¬ ∃ r : SSetHom Y X,
      JoyalHomotopic (r.comp i)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom X X) ∧
      JoyalHomotopic (i.comp r)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom Y Y)) →
    ∀ (Q : SSet), IsQuasicat Q → ∀ (f g : SSetHom Y Q)
      (K : SSetHom (prodSSet X walkingIso) Q),
      (∀ {m : Nat} (x : X.obj m), K.toFun (x, constWalkingIso false m) = (f.comp i).toFun x) →
      (∀ {m : Nat} (x : X.obj m), K.toFun (x, constWalkingIso true m) = (g.comp i).toFun x) →
      ∃ L : SSetHom (prodSSet Y walkingIso) Q,
        (∀ {m : Nat} (x : X.obj m) (t : walkingIso.obj m), L.toFun (i.toFun x, t) = K.toFun (x, t)) ∧
        (∀ {m : Nat} (y : Y.obj m), L.toFun (y, constWalkingIso false m) = f.toFun y) ∧
        (∀ {m : Nat} (y : Y.obj m), L.toFun (y, constWalkingIso true m) = g.toFun y)

/-- The finite attachment criterion, and the combinatorial filtration for spines. -/
def H3 : Prop :=
  (∀ (Y : SSet) (S : SubSSet Y),
    InnerHornFiltration S (SubSSet.top Y) → IsInnerAnodyne S.incl) ∧
  (∀ n : Nat, 1 ≤ n →
    InnerHornFiltration (segalSpine n) (SubSSet.top (nerve (posetCat n))))

/-- A homotopy-invariant detector separates a boundary map from every restriction.
The intended detector is the mod-two sum of the triangle labels in a cocycle model. -/
def H4 : Prop :=
  ∃ (Q : SSet) (g : SSetHom (nerveBoundary 3).toSSet Q)
    (detect : SSetHom (nerveBoundary 3).toSSet Q → Bool),
    IsQuasicat Q ∧ detect g = true ∧
    (∀ u v, JoyalHomotopic u v → detect u = detect v) ∧
    (∀ f : SSetHom (nerve (posetCat 3)) Q,
      detect (f.comp (nerveBoundary 3).incl) = false)

theorem homReverse {X Q : SSet} {f g : SSetHom X Q}
    (h : JoyalHomotopic f g) : JoyalHomotopic g f := by
  obtain ⟨K, hf, hg⟩ := h
  let flip (n : Nat) (t : walkingIso.obj n) : walkingIso.obj n :=
    { obj := fun j => !(t.obj j)
      hom := fun _ => PUnit.unit
      hom_id := fun _ => rfl
      hom_comp := fun _ _ => rfl }
  refine ⟨{ toFun := fun {n} p => K.toFun (p.1, flip n p.2), naturality := ?_ }, ?_, ?_⟩
  · intro m n α p
    exact K.naturality α (p.1, flip n p.2)
  · intro n x
    exact hg x
  · intro n x
    exact hf x

private theorem homPost {X Y Z : SSet} {f g : SSetHom X Y} (u : SSetHom Y Z)
    (h : JoyalHomotopic f g) : JoyalHomotopic (u.comp f) (u.comp g) := by
  obtain ⟨K, hf, hg⟩ := h
  exact ⟨u.comp K, fun x => congrArg u.toFun (hf x), fun x => congrArg u.toFun (hg x)⟩

private theorem homPre {X Y Q : SSet} {f g : SSetHom Y Q} (u : SSetHom X Y)
    (h : JoyalHomotopic f g) : JoyalHomotopic (f.comp u) (g.comp u) := by
  obtain ⟨K, hf, hg⟩ := h
  refine ⟨{ toFun := fun p => K.toFun (u.toFun p.1, p.2), naturality := ?_ },
    fun x => hf (u.toFun x), fun x => hg (u.toFun x)⟩
  intro m n α p
  change K.toFun (u.toFun (X.map α p.1), walkingIso.map α p.2) =
    Q.map α (K.toFun (u.toFun p.1, p.2))
  rw [u.naturality α p.1]
  exact K.naturality α (u.toFun p.1, p.2)

private theorem chainPre {X Y Q : SSet} {f g : SSetHom Y Q} (u : SSetHom X Y)
    (h : JoyalEquivRel f g) : JoyalEquivRel (f.comp u) (g.comp u) := by
  induction h with
  | refl => exact .refl (f.comp u)
  | step _ h ih => exact .step ih (homPre u h)

private theorem chainTrans {X Q : SSet} {f g k : SSetHom X Q}
    (h : JoyalEquivRel f g) (h' : JoyalEquivRel g k) : JoyalEquivRel f k := by
  induction h' with
  | refl => exact h
  | step _ hstep ih => exact .step ih hstep

/-- The special case needs no horn filling: compose with the inverse and
transport chains along the resulting endpoint homotopies. -/
theorem walkingInverseCriterion : H1 := by
  intro X Y i hi Q _
  obtain ⟨r, hrX, hrY⟩ := hi
  constructor
  · intro g
    exact ⟨g.comp r, .step (.refl _) (homPost g hrX)⟩
  · intro f g hfg
    have hf : JoyalHomotopic f ((f.comp i).comp r) := homReverse (homPost f hrY)
    have hg : JoyalHomotopic ((g.comp i).comp r) g := homPost g hrY
    exact .step (chainTrans (.step (.refl f) hf) (chainPre r hfg)) hg

private theorem homConstant {X Q : SSet} (f : SSetHom X Q) : JoyalHomotopic f f := by
  refine ⟨{ toFun := fun p => f.toFun p.1, naturality := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro m n α p
  exact f.naturality α p.1

/-- Exact map extensions and relative cylinder extensions imply the two
conditions on homotopy classes. For a chain, extend its intermediate maps
and keep the two already specified ends. -/
private theorem chainCriterion {X Y Q : SSet} (i : SSetHom X Y)
    (extendMap : ∀ u : SSetHom X Q, ∃ F : SSetHom Y Q, F.comp i = u)
    (extendHom : ∀ F G : SSetHom Y Q, JoyalHomotopic (F.comp i) (G.comp i) →
      JoyalHomotopic F G) :
    (∀ g : SSetHom X Q, ∃ f : SSetHom Y Q, JoyalEquivRel (f.comp i) g) ∧
    (∀ f g : SSetHom Y Q, JoyalEquivRel (f.comp i) (g.comp i) → JoyalEquivRel f g) := by
  constructor
  · intro g
    obtain ⟨f, hf⟩ := extendMap g
    exact ⟨f, hf ▸ JoyalEquivRel.refl (f.comp i)⟩
  · have liftChain : ∀ {u v : SSetHom X Q}, JoyalEquivRel u v →
        ∀ F G : SSetHom Y Q, F.comp i = u → G.comp i = v → JoyalEquivRel F G := by
      intro u v h
      induction h with
      | refl =>
        intro F G hF hG
        apply JoyalEquivRel.step (.refl F)
        apply extendHom F G
        rw [hF, hG]
        exact homConstant u
      | @step v w _ hvw ih =>
        intro F G hF hG
        obtain ⟨M, hM⟩ := extendMap v
        apply JoyalEquivRel.step (ih F M hF hM)
        apply extendHom M G
        simpa only [hM, hG] using hvw
    exact fun f g h => liftChain h f g rfl rfl

private theorem monoIncl {Y : SSet} (S : SubSSet Y) : IsMono S.incl := by
  intro m x y h
  exact Subtype.ext h

private theorem lowDimensionalBoundary {m : Nat} (hm : m ≤ 2)
    (σ : (nerve (posetCat 3)).obj m) : ∃ x, (nerveBoundary 3).incl.toFun x = σ := by
  classical
  have h : ¬ Function.Surjective σ.obj := by
    intro hs
    have hc := Fintype.card_le_of_surjective (α := Fin (m + 1)) (β := Fin 4) σ.obj hs
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨j, hj⟩ := not_forall.mp h
  exact ⟨⟨σ, j, fun k e => hj ⟨k, e⟩⟩, rfl⟩

private theorem detectorOnChain {X Q : SSet} (detect : SSetHom X Q → Bool)
    (hd : ∀ u v, JoyalHomotopic u v → detect u = detect v) {u v : SSetHom X Q}
    (h : JoyalEquivRel u v) : detect u = detect v := by
  induction h with
  | refl => rfl
  | step _ hstep ih => exact ih.trans (hd _ _ hstep)

/-- Use the inverse case or the cylinder extension case. The remaining inputs
supply the two filtration applications and the boundary obstruction. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_195276.main := by
  classical
  intro h1 h2 h3 h4
  have innerToJoyal : ∀ (X Y : SSet) (i : SSetHom X Y),
      IsInnerAnodyne i → IsJoyalEquiv i := by
    intro X Y i hi
    by_cases hr : ∃ r : SSetHom Y X,
      JoyalHomotopic (r.comp i)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom X X) ∧
      JoyalHomotopic (i.comp r)
        ({ toFun := fun x => x, naturality := fun _ _ => rfl } : SSetHom Y Y)
    · exact h1 X Y i hr
    · intro Q hQ
      apply chainCriterion i
      · intro g
        obtain ⟨F, hF, _⟩ := hi Q (stdSimplex 0) (terminalHom Q) hQ g (terminalHom Y) rfl
        exact ⟨F, hF⟩
      · intro F G h
        obtain ⟨K, hF, hG⟩ := h
        obtain ⟨L, _, hLF, hLG⟩ := h2 X Y i hi hr Q hQ F G K hF hG
        exact ⟨L, hLF, hLG⟩
  refine ⟨innerToJoyal, ?_, ?_, ⟨monoIncl _, lowDimensionalBoundary⟩, ?_⟩
  · intro C S hS
    have hA := h3.1 (nerve C) S hS
    exact ⟨monoIncl S, hA, innerToJoyal _ _ _ hA⟩
  · intro n hn
    have hS := h3.2 n hn
    have hA := h3.1 _ _ hS
    exact ⟨hS, hA, innerToJoyal _ _ _ hA⟩
  · intro hJ
    obtain ⟨Q, g, detect, hQ, hg, hdetect, hres⟩ := h4
    obtain ⟨f, hf⟩ := (hJ Q hQ).1 g
    have h := detectorOnChain detect hdetect hf
    rw [hres f, hg] at h
    cases h

end OMA.R_mo_195276_R1
