import OMAStatements.S_mo_432305

open OMA.S_mo_432305

namespace OMA.P_mo_432305

private theorem ab_add_zero (G : AbGroup) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGroup) (a : G.carrier) :
    G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (G : AbGroup) (a : G.carrier) : G.neg (G.neg a) = a := by
  have h1 : G.add (G.add (G.neg (G.neg a)) (G.neg a)) a = G.add G.zero a := by
    rw [G.add_left_neg]
  rw [G.zero_add, G.add_assoc, G.add_left_neg, ab_add_zero] at h1
  exact h1

private theorem ab_neg_add (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg (G.add a b)) (G.add a b)) (G.add (G.neg a) (G.neg b)) =
      G.add G.zero (G.add (G.neg a) (G.neg b)) := by
    rw [G.add_left_neg]
  rw [G.zero_add] at h1
  have h2 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
      G.add_assoc (G.neg a) b (G.neg b), ab_add_right_neg, ab_add_zero, ab_add_right_neg]
  rw [G.add_assoc, h2, ab_add_zero] at h1
  exact h1

private theorem ab_sub_eq_zero (G : AbGroup) (a b : G.carrier)
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun w => G.add w b) h
  rw [G.zero_add, G.add_assoc, G.add_left_neg, ab_add_zero] at h1
  exact h1

private theorem abHom_map_zero {G H : AbGroup} (f : AbHom G H) :
    f.toFun G.zero = H.zero := by
  have h1 : H.add (H.neg (f.toFun G.zero)) (f.toFun G.zero) =
      H.add (H.neg (f.toFun G.zero)) (H.add (f.toFun G.zero) (f.toFun G.zero)) := by
    have hm := f.map_add G.zero G.zero
    rw [G.zero_add] at hm
    rw [← hm]
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
  exact h1.symm

private theorem torsor_diff_self {G : AbGroup} (T : GmTorsor G) (x : T.carrier) :
    T.diff x x = G.zero := by
  have h := T.diff_act G.zero x
  rw [T.act_zero] at h
  exact h

private theorem torsor_diff_act_left {G : AbGroup} (T : GmTorsor G)
    (g : G.carrier) (x y : T.carrier) :
    T.diff (T.act g x) y = G.add g (T.diff x y) := by
  have hx : T.act g x = T.act (G.add g (T.diff x y)) y := by
    rw [T.act_add, T.act_diff]
  rw [hx, T.diff_act]

private theorem torsorHom_inj {G : AbGroup} {T₁ T₂ : GmTorsor G}
    (f : TorsorHom T₁ T₂) {x y : T₁.carrier} (h : f.toFun x = f.toFun y) : x = y := by
  have hx : x = T₁.act (T₁.diff x y) y := (T₁.act_diff x y).symm
  have h1 : T₂.act (T₁.diff x y) (f.toFun y) = f.toFun y := by
    rw [← f.map_act, ← hx, h]
  have h2 := congrArg (fun w => T₂.diff w (f.toFun y)) h1
  rw [T₂.diff_act, torsor_diff_self] at h2
  rw [hx, h2, T₁.act_zero]

private theorem torsorHom_ext_at {G : AbGroup} {T₁ T₂ : GmTorsor G}
    (f₁ f₂ : TorsorHom T₁ T₂) (x₀ : T₁.carrier) (h : f₁.toFun x₀ = f₂.toFun x₀) :
    f₁ = f₂ := by
  cases f₁ with | mk f₁ hf₁ =>
  cases f₂ with | mk f₂ hf₂ =>
  dsimp only at h
  have hfun : f₁ = f₂ := by
    funext x
    have hx : x = T₁.act (T₁.diff x x₀) x₀ := (T₁.act_diff x x₀).symm
    rw [hx, hf₁, hf₂, h]
  subst hfun
  rfl

private theorem mulGluing_apply (D : SmoothCurveJacobianData) (p1 p2 : D.X) (a b : D.JX.carrier)
    (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
    (β : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b))
    (x : ((D.P p2).fiber a).carrier) (y : ((D.P p2).fiber b).carrier) :
    (mulGluing D p1 p2 a b α β).toFun ((D.P p2).mul a b x y) =
      (D.P p1).mul a b (α.toFun x) (β.toFun y) := by
  dsimp only [mulGluing]
  let x₂ := ((D.P p2).fiber a).base
  let y₂ := ((D.P p2).fiber b).base
  have hx : x = ((D.P p2).fiber a).act (((D.P p2).fiber a).diff x x₂) x₂ :=
    (((D.P p2).fiber a).act_diff x x₂).symm
  have hy : y = ((D.P p2).fiber b).act (((D.P p2).fiber b).diff y y₂) y₂ :=
    (((D.P p2).fiber b).act_diff y y₂).symm
  rw [hx, hy, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
    ← ((D.P p2).fiber (D.JX.add a b)).act_add,
    ((D.P p2).fiber (D.JX.add a b)).diff_act,
    α.map_act, β.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
    ← ((D.P p1).fiber (D.JX.add a b)).act_add]

/-! ### Part 1: Weil–Barsotti equivalence `Ext(A, G) ≅ Pic^0_mult(A)` -/

private def wb_pic_ext_roundtrip (G A : AbGroup) (E : AbExtension G A) :
    ExtCongruent (picToExt (extToPic E)) E where
  toHom :=
    { toFun := fun x => x.2.1
      map_add := fun _ _ => rfl }
  invHom :=
    { toFun := fun e => ⟨E.proj.toFun e, ⟨e, rfl⟩⟩
      map_add := fun e₁ e₂ => by
        dsimp only [picToExt, extToPic]
        have heq : E.proj.toFun (E.E.add e₁ e₂) = A.add (E.proj.toFun e₁) (E.proj.toFun e₂) :=
          E.proj.map_add e₁ e₂
        have hsig : ∀ {u v : A.carrier}
            {p : { e : E.E.carrier // E.proj.toFun e = u }}
            {q : { e : E.E.carrier // E.proj.toFun e = v }}
            (h : u = v), p.1 = q.1 →
              (⟨u, p⟩ : Σ a, { e : E.E.carrier // E.proj.toFun e = a }) = ⟨v, q⟩ := by
          intro u v p q h hpq
          cases h
          cases p with | mk p hp =>
          cases q with | mk q hq =>
          dsimp only at hpq
          subst hpq
          rfl
        exact hsig heq rfl }
  left_inv := fun x => by
    cases x with | mk a y =>
    cases y with | mk e he =>
    dsimp only
    subst he
    rfl
  right_inv := fun _ => rfl
  comm_incl := fun g => by
    dsimp only [picToExt, extToPic]
    exact ab_add_zero E.E (E.incl.toFun g)
  comm_proj := fun x => x.2.2

private def wb_ext_pic_roundtrip (G A : AbGroup) (L : MultLineBundle G A) :
    MultLineBundleIso (extToPic (picToExt L)) L where
  fiberIso := fun a =>
    { toFun := fun x => x.2 ▸ x.1.2
      map_act := fun g x => by
        cases x with | mk p hp =>
        cases p with | mk a' w =>
        change a' = a at hp
        subst hp
        change A.zero_add a' ▸ L.mul A.zero a' ((L.fiber A.zero).act g L.unit) w =
          (L.fiber a').act g w
        have hact : ∀ (u v : A.carrier) (h : u = v) (k : G.carrier) (z : (L.fiber u).carrier),
            h ▸ ((L.fiber u).act k z) = (L.fiber v).act k (h ▸ z) := by
          intro u v h k z; cases h; rfl
        rw [L.mul_act_left, hact, L.mul_unit_left] }
  map_mul := fun a b x y => by
    cases x with | mk px hpx =>
    cases px with | mk ax wx =>
    cases y with | mk py hpy =>
    cases py with | mk ay wy =>
    dsimp only [extToPic, picToExt] at hpx hpy ⊢
    subst hpx
    subst hpy
    rfl
  map_unit := rfl

private def baerToSigma {G A : AbGroup} (E₁ E₂ : AbExtension G A) :
    Quot (BaerRel E₁ E₂) →
    Σ a : A.carrier, (TensorTorsor ((extToPic E₁).fiber a) ((extToPic E₂).fiber a)).carrier :=
  Quot.lift
    (fun (p : BaerPullback E₁ E₂) =>
      ⟨E₁.proj.toFun p.1.1,
        Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun p.1.1))
            ((extToPic E₂).fiber (E₁.proj.toFun p.1.1)))
          (⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩)⟩)
    (fun _ _ hrel => by
      cases hrel with
      | step g r =>
        dsimp only
        have hproj : E₁.proj.toFun (E₁.E.add (E₁.incl.toFun g) r.1.1) = E₁.proj.toFun r.1.1 := by
          rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add]
        have hsig : ∀ {u v : A.carrier}
            {x : (TensorTorsor ((extToPic E₁).fiber u) ((extToPic E₂).fiber u)).carrier}
            {y : (TensorTorsor ((extToPic E₁).fiber v) ((extToPic E₂).fiber v)).carrier}
            (h : u = v), h ▸ x = y →
              (⟨u, x⟩ : Σ a, (TensorTorsor ((extToPic E₁).fiber a) ((extToPic E₂).fiber a)).carrier) =
                ⟨v, y⟩ := by
          intro u v x y h hxy; cases h; cases hxy; rfl
        apply hsig hproj
        have htr : ∀ (u v : A.carrier) (h : u = v)
            (e₁ : E₁.E.carrier) (he₁ : E₁.proj.toFun e₁ = u)
            (e₂ : E₂.E.carrier) (he₂ : E₂.proj.toFun e₂ = u),
            (h ▸ Quot.mk (TensorRel ((extToPic E₁).fiber u) ((extToPic E₂).fiber u))
              (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
                (TensorTorsor ((extToPic E₁).fiber v) ((extToPic E₂).fiber v)).carrier) =
            Quot.mk (TensorRel ((extToPic E₁).fiber v) ((extToPic E₂).fiber v))
              (⟨e₁, he₁.trans h⟩, ⟨e₂, he₂.trans h⟩) := by
          intro u v h e₁ he₁ e₂ he₂; cases h; rfl
        refine (htr _ _ hproj _ _ _ _).trans ?_
        exact Quot.sound (TensorRel.step
          (T₁ := (extToPic E₁).fiber (E₁.proj.toFun r.1.1))
          (T₂ := (extToPic E₂).fiber (E₁.proj.toFun r.1.1))
          g ⟨r.1.1, rfl⟩ ⟨r.1.2, r.2.symm⟩))

private theorem baerToSigma_fst {G A : AbGroup} (E₁ E₂ : AbExtension G A)
    (q : Quot (BaerRel E₁ E₂)) :
    (baerToSigma E₁ E₂ q).1 = (BaerSum E₁ E₂).proj.toFun q := by
  induction q using Quot.ind with
  | _ p => rfl

private def wb_baer_tensor (G A : AbGroup) (E₁ E₂ : AbExtension G A) :
    MultLineBundleIso (extToPic (BaerSum E₁ E₂))
      (TensorMult (extToPic E₁) (extToPic E₂)) where
  fiberIso := fun a =>
    { toFun := fun x => ((baerToSigma_fst E₁ E₂ x.1).trans x.2) ▸ (baerToSigma E₁ E₂ x.1).2
      map_act := fun g x => by
        cases x with | mk q hq =>
        induction q using Quot.ind with
        | _ p =>
          have hp : E₁.proj.toFun p.1.1 = a := hq
          subst hp
          dsimp only [baerToSigma, baerToSigma_fst]
          have htr : ∀ (u v : A.carrier) (h : u = v)
              (e₁ : E₁.E.carrier) (he₁ : E₁.proj.toFun e₁ = u)
              (e₂ : E₂.E.carrier) (he₂ : E₂.proj.toFun e₂ = u),
              (h ▸ Quot.mk (TensorRel ((extToPic E₁).fiber u) ((extToPic E₂).fiber u))
                (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
                  (TensorTorsor ((extToPic E₁).fiber v) ((extToPic E₂).fiber v)).carrier) =
              Quot.mk (TensorRel ((extToPic E₁).fiber v) ((extToPic E₂).fiber v))
                (⟨e₁, he₁.trans h⟩, ⟨e₂, he₂.trans h⟩) := by
            intro u v h e₁ he₁ e₂ he₂; cases h; rfl
          have hgoal :
              (show E₁.proj.toFun (E₁.E.add (E₁.incl.toFun g) p.1.1) = E₁.proj.toFun p.1.1 from
                by rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add]) ▸
                Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun (E₁.E.add (E₁.incl.toFun g) p.1.1)))
                  ((extToPic E₂).fiber (E₁.proj.toFun (E₁.E.add (E₁.incl.toFun g) p.1.1))))
                  (⟨E₁.E.add (E₁.incl.toFun g) p.1.1, rfl⟩, ⟨E₂.E.add E₂.E.zero p.1.2, by
                    rw [E₂.proj.map_add, abHom_map_zero, A.zero_add, ← p.2,
                      E₁.proj.map_add, E₁.proj_incl, A.zero_add]⟩) =
              Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun p.1.1))
                ((extToPic E₂).fiber (E₁.proj.toFun p.1.1)))
                (⟨E₁.E.add (E₁.incl.toFun g) p.1.1, by rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add]⟩,
                  ⟨p.1.2, p.2.symm⟩) := by
            refine (htr _ _ _ _ _ _ _).trans ?_
            apply congrArg (Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun p.1.1))
              ((extToPic E₂).fiber (E₁.proj.toFun p.1.1))))
            exact Prod.ext rfl (Subtype.ext (E₂.E.zero_add p.1.2))
          exact hgoal }
  map_mul := fun a b x y => by
    cases x with | mk qx hqx =>
    cases y with | mk qy hqy =>
    induction qx using Quot.ind with
    | _ px =>
      induction qy using Quot.ind with
      | _ py =>
        have hpx : E₁.proj.toFun px.1.1 = a := hqx
        have hpy : E₁.proj.toFun py.1.1 = b := hqy
        subst hpx
        subst hpy
        have htr : ∀ (u v : A.carrier) (h : u = v)
            (e₁ : E₁.E.carrier) (he₁ : E₁.proj.toFun e₁ = u)
            (e₂ : E₂.E.carrier) (he₂ : E₂.proj.toFun e₂ = u),
            (h ▸ Quot.mk (TensorRel ((extToPic E₁).fiber u) ((extToPic E₂).fiber u))
              (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
                (TensorTorsor ((extToPic E₁).fiber v) ((extToPic E₂).fiber v)).carrier) =
            Quot.mk (TensorRel ((extToPic E₁).fiber v) ((extToPic E₂).fiber v))
              (⟨e₁, he₁.trans h⟩, ⟨e₂, he₂.trans h⟩) := by
          intro u v h e₁ he₁ e₂ he₂; cases h; rfl
        change (E₁.proj.map_add px.1.1 py.1.1) ▸
            Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun (E₁.E.add px.1.1 py.1.1)))
              ((extToPic E₂).fiber (E₁.proj.toFun (E₁.E.add px.1.1 py.1.1))))
              (⟨E₁.E.add px.1.1 py.1.1, rfl⟩, ⟨E₂.E.add px.1.2 py.1.2, by
                rw [E₂.proj.map_add, E₁.proj.map_add, px.2, py.2]⟩) =
          Quot.mk (TensorRel ((extToPic E₁).fiber (A.add (E₁.proj.toFun px.1.1) (E₁.proj.toFun py.1.1)))
            ((extToPic E₂).fiber (A.add (E₁.proj.toFun px.1.1) (E₁.proj.toFun py.1.1))))
            (⟨E₁.E.add px.1.1 py.1.1, E₁.proj.map_add px.1.1 py.1.1⟩,
              ⟨E₂.E.add px.1.2 py.1.2, by rw [E₂.proj.map_add, px.2, py.2]⟩)
        exact htr _ _ _ _ _ _ _
  map_unit := by
    have htr : ∀ (u v : A.carrier) (h : u = v)
        (e₁ : E₁.E.carrier) (he₁ : E₁.proj.toFun e₁ = u)
        (e₂ : E₂.E.carrier) (he₂ : E₂.proj.toFun e₂ = u),
        (h ▸ Quot.mk (TensorRel ((extToPic E₁).fiber u) ((extToPic E₂).fiber u))
          (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
            (TensorTorsor ((extToPic E₁).fiber v) ((extToPic E₂).fiber v)).carrier) =
        Quot.mk (TensorRel ((extToPic E₁).fiber v) ((extToPic E₂).fiber v))
          (⟨e₁, he₁.trans h⟩, ⟨e₂, he₂.trans h⟩) := by
      intro u v h e₁ he₁ e₂ he₂; cases h; rfl
    change (abHom_map_zero E₁.proj) ▸
        Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun E₁.E.zero))
          ((extToPic E₂).fiber (E₁.proj.toFun E₁.E.zero)))
          (⟨E₁.E.zero, rfl⟩, ⟨E₂.E.zero, by rw [abHom_map_zero, abHom_map_zero]⟩) =
      Quot.mk (TensorRel ((extToPic E₁).fiber A.zero) ((extToPic E₂).fiber A.zero))
        (⟨E₁.E.zero, abHom_map_zero E₁.proj⟩, ⟨E₂.E.zero, abHom_map_zero E₂.proj⟩)
    exact htr _ _ _ _ _ _ _

private theorem wb_splits_iff_trivial (G A : AbGroup) (E : AbExtension G A) :
    ExtSplits E ↔ Nonempty (MultLineBundleIso (extToPic E) (TrivialMultLineBundle G A)) := by
  constructor
  · intro ⟨s, hs⟩
    refine ⟨{
      fiberIso := fun a =>
        { toFun := fun x => ((extToPic E).fiber a).diff x ⟨s.toFun a, hs a⟩
          map_act := fun g x => torsor_diff_act_left ((extToPic E).fiber a) g x ⟨s.toFun a, hs a⟩ }
      map_mul := fun a b x y => by
        dsimp only [extToPic, TrivialMultLineBundle]
        apply E.incl_inj
        rw [E.incl.map_add,
          (E.kerLift (E.E.add (E.E.add x.1 y.1) (E.E.neg (s.toFun (A.add a b)))) _).2,
          (E.kerLift (E.E.add x.1 (E.E.neg (s.toFun a))) _).2,
          (E.kerLift (E.E.add y.1 (E.E.neg (s.toFun b))) _).2,
          s.map_add, ab_neg_add]
        rw [E.E.add_assoc x.1 y.1, E.E.add_comm y.1 (E.E.add (E.E.neg (s.toFun a)) (E.E.neg (s.toFun b))),
          E.E.add_assoc (E.E.neg (s.toFun a)) (E.E.neg (s.toFun b)) y.1,
          E.E.add_comm (E.E.neg (s.toFun b)) y.1,
          ← E.E.add_assoc x.1 (E.E.neg (s.toFun a))]
      map_unit := by
        dsimp only [extToPic, TrivialMultLineBundle]
        apply E.incl_inj
        rw [(E.kerLift (E.E.add E.E.zero (E.E.neg (s.toFun A.zero))) _).2,
          abHom_map_zero s, abHom_map_zero E.incl, ab_neg_zero, E.E.zero_add] }⟩
  · intro ⟨iso⟩
    let basePt : ∀ a, ((extToPic E).fiber a).carrier := fun a => ⟨E.sec a, E.proj_sec a⟩
    let sFun : A.carrier → E.E.carrier := fun a =>
      let g : G.carrier := (iso.fiberIso a).toFun (basePt a)
      E.E.add (E.incl.toFun (G.neg g)) (E.sec a)
    have hsProj : ∀ a, E.proj.toFun (sFun a) = a := fun a => by
      dsimp only [sFun]
      rw [E.proj.map_add, E.proj_incl, A.zero_add, E.proj_sec]
    let sPt : ∀ a, ((extToPic E).fiber a).carrier := fun a => ⟨sFun a, hsProj a⟩
    have hsZero : ∀ a, (iso.fiberIso a).toFun (sPt a) = G.zero := fun a => by
      have hact : sPt a = ((extToPic E).fiber a).act (G.neg ((iso.fiberIso a).toFun (basePt a))) (basePt a) := rfl
      rw [hact, (iso.fiberIso a).map_act]
      exact G.add_left_neg _
    refine ⟨{
      toFun := sFun
      map_add := fun a b => by
        have h1 : sPt (A.add a b) = (extToPic E).mul a b (sPt a) (sPt b) := by
          apply torsorHom_inj (iso.fiberIso (A.add a b))
          rw [iso.map_mul, hsZero (A.add a b), hsZero a, hsZero b]
          exact (G.zero_add G.zero).symm
        exact congrArg Subtype.val h1 }, hsProj⟩

/-! ### Part 2: Nodal curve gluing & identification of `JC` in `Pic^0(JX)` and `JX` -/

private theorem conjGluing_trivial (D : SmoothCurveJacobianData) (p1 p2 : D.X)
    (a : D.JX.carrier) (u : D.Gm.carrier)
    (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) :
    conjGluing D p1 p2 a u α = α := by
  apply torsorHom_ext_at _ _ ((D.P p2).fiber a).base
  dsimp only [conjGluing]
  rw [α.map_act, ← ((D.P p1).fiber a).act_add, ab_add_right_neg,
    ((D.P p1).fiber a).act_zero]

private theorem nodal_tensor_indep (D : SmoothCurveJacobianData) (p1 p2 : D.X)
    (a : D.JX.carrier) (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
    (y : ((D.P p2).fiber a).carrier) :
    Quot.mk (TensorRel ((D.P p1).fiber a) (DualTorsor ((D.P p2).fiber a)))
      (α.toFun y, y) =
    Quot.mk (TensorRel ((D.P p1).fiber a) (DualTorsor ((D.P p2).fiber a)))
      (α.toFun ((D.P p2).fiber a).base, ((D.P p2).fiber a).base) := by
  let b := ((D.P p2).fiber a).base
  let g := ((D.P p2).fiber a).diff y b
  have hy : y = ((D.P p2).fiber a).act g b := (((D.P p2).fiber a).act_diff y b).symm
  have h1 : α.toFun y = ((D.P p1).fiber a).act g (α.toFun b) := by
    rw [hy, α.map_act]
  have hs := Quot.sound (TensorRel.step (T₁ := (D.P p1).fiber a)
    (T₂ := DualTorsor ((D.P p2).fiber a)) g (α.toFun b) y)
  have hd : (DualTorsor ((D.P p2).fiber a)).act g y = b := by
    dsimp only [DualTorsor]
    rw [hy, ← ((D.P p2).fiber a).act_add, D.Gm.add_left_neg, ((D.P p2).fiber a).act_zero]
  rw [h1, hs, hd]

private def nodal_ext_iso_poincare (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    MultLineBundleIso (extToPic (NodalJacExt D p1 p2))
      (TensorMult (D.P p1) (DualMult (D.P p2))) where
  fiberIso := fun a =>
    { toFun := fun x =>
        let hx : x.1.1 = a := x.2
        let α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a) := hx ▸ x.1.2
        Quot.mk (TensorRel ((D.P p1).fiber a) (DualTorsor ((D.P p2).fiber a)))
          (α.toFun ((D.P p2).fiber a).base, ((D.P p2).fiber a).base)
      map_act := fun g x => by
        cases x with | mk p hp =>
        cases p with | mk a' α =>
        dsimp only [extToPic, NodalJacExt, NodalJacGroup, TensorMult, DualMult, TensorTorsor] at hp ⊢
        subst hp
        dsimp only
        have htr : ∀ (u v : D.JX.carrier) (h : u = v)
            (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
            (w : ((D.P p2).fiber u).carrier),
            (h ▸ f : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)).toFun (h ▸ w) =
              h ▸ f.toFun w := by
          intro u v h f w; cases h; rfl
        have hact : ∀ (u v : D.JX.carrier) (h : u = v) (k : D.Gm.carrier)
            (w : ((D.P p1).fiber u).carrier),
            h ▸ (((D.P p1).fiber u).act k w) = ((D.P p1).fiber v).act k (h ▸ w) := by
          intro u v h k w; cases h; rfl
        let b := ((D.P p2).fiber a').base
        have hval : (D.JX.zero_add a' ▸
            mulGluing D p1 p2 D.JX.zero a' (unitGluing D p1 p2 g) α).toFun b =
            ((D.P p1).fiber a').act g (α.toFun b) := by
          rw [← (D.P p2).mul_unit_left a' b, htr, mulGluing_apply]
          dsimp only [unitGluing]
          rw [torsor_diff_self, ab_add_zero, (D.P p1).mul_act_left, hact,
            (D.P p1).mul_unit_left, (D.P p2).mul_unit_left]
        rw [hval] }
  map_mul := fun a b x y => by
    cases x with | mk px hpx =>
    cases px with | mk ax α =>
    cases y with | mk py hpy =>
    cases py with | mk ay β =>
    dsimp only [extToPic, NodalJacExt, NodalJacGroup, TensorMult, DualMult] at hpx hpy ⊢
    subst hpx
    subst hpy
    dsimp only
    let ba := ((D.P p2).fiber ax).base
    let bb := ((D.P p2).fiber ay).base
    rw [← nodal_tensor_indep D p1 p2 (D.JX.add ax ay) (mulGluing D p1 p2 ax ay α β)
      ((D.P p2).mul ax ay ba bb)]
    rw [mulGluing_apply]
  map_unit := by
    dsimp only [extToPic, NodalJacExt, NodalJacGroup, TensorMult, DualMult]
    rw [← nodal_tensor_indep D p1 p2 D.JX.zero (unitGluing D p1 p2 D.Gm.zero) (D.P p2).unit]
    dsimp only [unitGluing]
    rw [torsor_diff_self, D.Gm.zero_add, ((D.P p1).fiber D.JX.zero).act_zero]

private theorem nodal_aj_dual_eq (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    ajDualMap D (extToPic (NodalJacExt D p1 p2)) =
      D.JX.add (D.aj p1) (D.JX.neg (D.aj p2)) := by
  dsimp only [ajDualMap]
  rw [D.classX_iso (D.pullbackAJ_iso (nodal_ext_iso_poincare D p1 p2))]
  rw [D.pullbackAJ_tensor, D.pullbackAJ_dual]
  rw [D.classX_iso (D.poincare_symmetry p1), D.poincareSlice_class]
  rw [D.classX_iso (D.poincare_symmetry p2), D.poincareSlice_class]

private theorem basepoint_independent (D : SmoothCurveJacobianData) (p1 p2 p0' : D.X) :
    D.JX.add (D.JX.add (D.aj p1) (D.JX.neg (D.aj p0')))
      (D.JX.neg (D.JX.add (D.aj p2) (D.JX.neg (D.aj p0')))) =
      D.JX.add (D.aj p1) (D.JX.neg (D.aj p2)) := by
  rw [ab_neg_add, ab_neg_neg]
  rw [D.JX.add_assoc (D.aj p1) (D.JX.neg (D.aj p0')),
    D.JX.add_comm (D.JX.neg (D.aj p2)) (D.aj p0'),
    ← D.JX.add_assoc (D.JX.neg (D.aj p0')) (D.aj p0') (D.JX.neg (D.aj p2)),
    D.JX.add_left_neg, D.JX.zero_add]

private theorem nodal_splits_iff (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    ExtSplits (NodalJacExt D p1 p2) ↔ D.aj p1 = D.aj p2 := by
  rw [wb_splits_iff_trivial]
  constructor
  · intro ⟨iso⟩
    have h1 : ajDualMap D (extToPic (NodalJacExt D p1 p2)) =
        ajDualMap D (TrivialMultLineBundle D.Gm D.JX) :=
      D.classX_iso (D.pullbackAJ_iso iso)
    rw [nodal_aj_dual_eq, ajDualMap, D.pullbackAJ_triv] at h1
    exact ab_sub_eq_zero D.JX (D.aj p1) (D.aj p2) h1
  · intro heq
    apply D.pullbackAJ_inj
    change ajDualMap D (extToPic (NodalJacExt D p1 p2)) =
      ajDualMap D (TrivialMultLineBundle D.Gm D.JX)
    rw [nodal_aj_dual_eq, heq, ab_add_right_neg, ajDualMap, D.pullbackAJ_triv]

/-! ### Part 3: Concrete witness (`ℤ/2 → ℤ/4 → ℤ/2` non-split vs `ℤ/2 × ℤ/2` split) -/

private abbrev Z2 : AbGroup where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_left_neg := fun a => by cases a <;> rfl

private def Z2NonSplitBundle : MultLineBundle Z2 Z2 where
  fiber := fun _ =>
    { carrier := Bool
      act := xor
      diff := xor
      base := false
      act_zero := fun x => by cases x <;> rfl
      act_add := fun g h x => by cases g <;> cases h <;> cases x <;> rfl
      act_diff := fun x y => by cases x <;> cases y <;> rfl
      diff_act := fun g x => by cases g <;> cases x <;> rfl }
  mul := fun a b x y => xor (xor x y) (a && b)
  unit := false
  mul_act_left := fun a b g x y => by cases a <;> cases b <;> cases g <;> cases x <;> cases y <;> rfl
  mul_act_right := fun a b g x y => by cases a <;> cases b <;> cases g <;> cases x <;> cases y <;> rfl
  mul_assoc := fun a b c x y z => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool),
        @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc (Z2.add_assoc a b c)]
    cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl
  mul_comm := fun a b x y => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool),
        @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc (Z2.add_comm a b)]
    cases a <;> cases b <;> cases x <;> cases y <;> rfl
  mul_unit_left := fun a x => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool),
        @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc (Z2.zero_add a)]
    cases a <;> cases x <;> rfl

private def z2BundleInv (L : MultLineBundle Z2 Z2) : Bool :=
  (L.fiber false).diff (L.mul true true (L.fiber true).base (L.fiber true).base) L.unit

private theorem z2BundleInv_indep (L : MultLineBundle Z2 Z2) (x : (L.fiber true).carrier) :
    (L.fiber false).diff (L.mul true true x x) L.unit = z2BundleInv L := by
  dsimp only [z2BundleInv]
  let b := (L.fiber true).base
  let g := (L.fiber true).diff x b
  have hx : x = (L.fiber true).act g b := ((L.fiber true).act_diff x b).symm
  rw [hx, L.mul_act_left, L.mul_act_right]
  erw [← (L.fiber false).act_add]
  have h2g : Z2.add g g = Z2.zero := by cases g <;> rfl
  rw [h2g, (L.fiber false).act_zero]

private theorem z2BundleInv_iso {L₁ L₂ : MultLineBundle Z2 Z2}
    (iso : MultLineBundleIso L₁ L₂) : z2BundleInv L₁ = z2BundleInv L₂ := by
  rw [← z2BundleInv_indep L₂ ((iso.fiberIso true).toFun (L₁.fiber true).base)]
  dsimp only [z2BundleInv]
  rw [← iso.map_mul, ← iso.map_unit]
  let w := L₁.mul true true (L₁.fiber true).base (L₁.fiber true).base
  have hw : w = (L₁.fiber false).act ((L₁.fiber false).diff w L₁.unit) L₁.unit :=
    ((L₁.fiber false).act_diff w L₁.unit).symm
  have hact : (iso.fiberIso false).toFun w = (L₂.fiber false).act ((L₁.fiber false).diff w L₁.unit) ((iso.fiberIso false).toFun L₁.unit) := by
    conv => lhs; rw [hw]
    exact (iso.fiberIso false).map_act _ _
  change (L₁.fiber false).diff w L₁.unit = (L₂.fiber false).diff ((iso.fiberIso false).toFun w) ((iso.fiberIso false).toFun L₁.unit)
  rw [hact, (L₂.fiber false).diff_act]

private theorem z2BundleInv_tensor (L₁ L₂ : MultLineBundle Z2 Z2) :
    z2BundleInv (TensorMult L₁ L₂) = Z2.add (z2BundleInv L₁) (z2BundleInv L₂) := rfl

private theorem z2BundleInv_dual (L : MultLineBundle Z2 Z2) :
    z2BundleInv (DualMult L) = Z2.neg (z2BundleInv L) := rfl

private def z2BundleIsoOfInvEq {L₁ L₂ : MultLineBundle Z2 Z2}
    (hinv : z2BundleInv L₁ = z2BundleInv L₂) : MultLineBundleIso L₁ L₂ :=
  let iso0 : TorsorHom (L₁.fiber false) (L₂.fiber false) :=
    { toFun := fun x => (L₂.fiber false).act ((L₁.fiber false).diff x L₁.unit) L₂.unit
      map_act := fun g x => by
        rw [torsor_diff_act_left, (L₂.fiber false).act_add] }
  let iso1 : TorsorHom (L₁.fiber true) (L₂.fiber true) :=
    { toFun := fun x =>
        (L₂.fiber true).act ((L₁.fiber true).diff x (L₁.fiber true).base) (L₂.fiber true).base
      map_act := fun g x => by
        rw [torsor_diff_act_left, (L₂.fiber true).act_add] }
  have hiso0_unit : iso0.toFun L₁.unit = L₂.unit := by
    dsimp only [iso0]
    rw [torsor_diff_self, (L₂.fiber false).act_zero]
  have hiso1_base : iso1.toFun (L₁.fiber true).base = (L₂.fiber true).base := by
    dsimp only [iso1]
    rw [torsor_diff_self, (L₂.fiber true).act_zero]
  have hmul_eq : ∀ (a b : Bool) (x : (L₁.fiber a).carrier) (y : (L₁.fiber b).carrier),
      let f : ∀ c, TorsorHom (L₁.fiber c) (L₂.fiber c) := fun c => match c with | false => iso0 | true => iso1
      (f (Z2.add a b)).toFun (L₁.mul a b x y) = L₂.mul a b ((f a).toFun x) ((f b).toFun y) := by
    intro a b x y
    let f : ∀ c, TorsorHom (L₁.fiber c) (L₂.fiber c) := fun c => match c with | false => iso0 | true => iso1
    cases a <;> cases b
    · change iso0.toFun (L₁.mul false false x y) = L₂.mul false false (iso0.toFun x) (iso0.toFun y)
      have hx : x = (L₁.fiber false).act ((L₁.fiber false).diff x L₁.unit) L₁.unit :=
        ((L₁.fiber false).act_diff x L₁.unit).symm
      have hy : y = (L₁.fiber false).act ((L₁.fiber false).diff y L₁.unit) L₁.unit :=
        ((L₁.fiber false).act_diff y L₁.unit).symm
      rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right]
      erw [iso0.map_act, iso0.map_act, iso0.map_act, iso0.map_act, hiso0_unit,
        L₂.mul_act_left, L₂.mul_act_right]
      have hu1 : L₁.mul false false L₁.unit L₁.unit = L₁.unit := L₁.mul_unit_left false L₁.unit
      have hu2 : L₂.mul false false L₂.unit L₂.unit = L₂.unit := L₂.mul_unit_left false L₂.unit
      rw [hu1, hu2, hiso0_unit]; rfl
    · change iso1.toFun (L₁.mul false true x y) = L₂.mul false true (iso0.toFun x) (iso1.toFun y)
      have hx : x = (L₁.fiber false).act ((L₁.fiber false).diff x L₁.unit) L₁.unit :=
        ((L₁.fiber false).act_diff x L₁.unit).symm
      rw [hx, L₁.mul_act_left]
      erw [iso1.map_act, iso0.map_act, hiso0_unit, L₂.mul_act_left]
      have hu1 : L₁.mul false true L₁.unit y = y := L₁.mul_unit_left true y
      have hu2 : L₂.mul false true L₂.unit (iso1.toFun y) = iso1.toFun y :=
        L₂.mul_unit_left true (iso1.toFun y)
      rw [hu1, hu2]; rfl
    · change iso1.toFun (L₁.mul true false x y) = L₂.mul true false (iso1.toFun x) (iso0.toFun y)
      have hy : y = (L₁.fiber false).act ((L₁.fiber false).diff y L₁.unit) L₁.unit :=
        ((L₁.fiber false).act_diff y L₁.unit).symm
      rw [hy, L₁.mul_act_right]
      erw [iso1.map_act, iso0.map_act, hiso0_unit, L₂.mul_act_right]
      have hu1 : L₁.mul true false x L₁.unit = x := by
        have hc : L₁.mul true false x L₁.unit = L₁.mul false true L₁.unit x :=
          L₁.mul_comm true false x L₁.unit
        rw [hc]
        exact L₁.mul_unit_left true x
      have hu2 : L₂.mul true false (iso1.toFun x) L₂.unit = iso1.toFun x := by
        have hc : L₂.mul true false (iso1.toFun x) L₂.unit = L₂.mul false true L₂.unit (iso1.toFun x) :=
          L₂.mul_comm true false (iso1.toFun x) L₂.unit
        rw [hc]
        exact L₂.mul_unit_left true (iso1.toFun x)
      rw [hu1, hu2]; rfl
    · change iso0.toFun (L₁.mul true true x y) = L₂.mul true true (iso1.toFun x) (iso1.toFun y)
      let b1 := (L₁.fiber true).base
      have hx : x = (L₁.fiber true).act ((L₁.fiber true).diff x b1) b1 :=
        ((L₁.fiber true).act_diff x b1).symm
      have hy : y = (L₁.fiber true).act ((L₁.fiber true).diff y b1) b1 :=
        ((L₁.fiber true).act_diff y b1).symm
      rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right]
      erw [iso0.map_act, iso0.map_act, iso1.map_act, iso1.map_act, hiso1_base,
        L₂.mul_act_left, L₂.mul_act_right]
      have hmid : iso0.toFun (L₁.mul true true b1 b1) =
          L₂.mul true true (L₂.fiber true).base (L₂.fiber true).base := by
        dsimp only [iso0]
        change (L₂.fiber false).act (z2BundleInv L₁) L₂.unit =
          L₂.mul true true (L₂.fiber true).base (L₂.fiber true).base
        rw [hinv]
        exact (L₂.fiber false).act_diff _ L₂.unit
      rw [hmid]; rfl
  { fiberIso := fun c => match c with | false => iso0 | true => iso1
    map_mul := hmul_eq
    map_unit := hiso0_unit }

private def Z2CurveWitness : SmoothCurveJacobianData where
  Gm := Z2
  X := Bool
  p0 := false
  JX := Z2
  aj := id
  aj_p0 := rfl
  P := fun q => match q with
    | false => TrivialMultLineBundle Z2 Z2
    | true => Z2NonSplitBundle
  P_p0_triv :=
    { fiberIso := fun _ => { toFun := id, map_act := fun _ _ => rfl }
      map_mul := fun _ _ _ _ => rfl
      map_unit := rfl }
  LineBundleOnX := Bool
  IsoX := Eq
  classX := id
  classX_iso := id
  pullbackAJ := z2BundleInv
  pullbackAJ_iso := z2BundleInv_iso
  pullbackAJ_tensor := z2BundleInv_tensor
  pullbackAJ_dual := z2BundleInv_dual
  pullbackAJ_triv := rfl
  pullbackAJ_inj := fun h => ⟨z2BundleIsoOfInvEq h⟩
  poincareSlice := id
  poincareSlice_class := fun _ => rfl
  poincare_symmetry := fun q => by cases q <;> rfl

end OMA.P_mo_432305

theorem OMA.solution : type_of% @OMA.S_mo_432305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun G A E => ⟨OMA.P_mo_432305.wb_pic_ext_roundtrip G A E⟩
  · exact fun G A L => ⟨OMA.P_mo_432305.wb_ext_pic_roundtrip G A L⟩
  · exact fun G A E₁ E₂ => ⟨OMA.P_mo_432305.wb_baer_tensor G A E₁ E₂⟩
  · exact OMA.P_mo_432305.wb_splits_iff_trivial
  · exact OMA.P_mo_432305.conjGluing_trivial
  · exact fun D p1 p2 => ⟨OMA.P_mo_432305.nodal_ext_iso_poincare D p1 p2⟩
  · exact OMA.P_mo_432305.nodal_aj_dual_eq
  · exact OMA.P_mo_432305.basepoint_independent
  · exact OMA.P_mo_432305.nodal_splits_iff
  · refine ⟨OMA.P_mo_432305.Z2CurveWitness, true, false, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro hs
      have h := (OMA.P_mo_432305.nodal_splits_iff OMA.P_mo_432305.Z2CurveWitness true false).mp hs
      cases h
    · exact (OMA.P_mo_432305.nodal_splits_iff OMA.P_mo_432305.Z2CurveWitness true true).mpr rfl
