import OMAStatements.S_mo_421886
import Mathlib.Tactic

open OMA.S_mo_421886

namespace OMA.P_mo_421886

section General

variable {C : Cat} {L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}

theorem endo_id (hO : IsOrthFactSys C L R) {X M Y : C.Obj} (l : C.Hom X M) (r : C.Hom M Y)
    (hl : L l) (hr : R r) (e : C.Hom M M) (h1 : C.comp e l = l) (h2 : C.comp r e = r) :
    e = C.id M := by
  obtain ⟨d, -, hd⟩ := hO.lift l r l r hl hr rfl
  rw [hd e h1 h2, hd (C.id M) (C.id_comp l) (C.comp_id r)]

theorem iso_iff (hO : IsOrthFactSys C L R) {X Y : C.Obj} (f : C.Hom X Y) :
    IsIso C f ↔ (L f ∧ R f) := by
  constructor
  · rintro ⟨g, hg1, hg2⟩
    obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor f
    have he : C.comp l (C.comp g r) = C.id M := by
      apply endo_id hO l r hl hr
      · rw [C.assoc, C.assoc, hrl, hg1, C.comp_id]
      · rw [← C.assoc, ← C.assoc, hrl, hg2, C.id_comp]
    have hli : IsIso C l := ⟨C.comp g r, by rw [C.assoc, hrl, hg1], he⟩
    have hri : IsIso C r := ⟨C.comp l g, by rw [C.assoc]; exact he,
      by rw [← C.assoc, hrl, hg2]⟩
    refine ⟨?_, ?_⟩
    · rw [← hrl]; exact hO.L_comp_iso r l hri hl
    · rw [← hrl]; exact hO.R_iso_comp r l hr hli
  · rintro ⟨hl, hr⟩
    obtain ⟨d, ⟨h1, h2⟩, -⟩ :=
      hO.lift f f (C.id X) (C.id Y) hl hr (by rw [C.comp_id, C.id_comp])
    exact ⟨d, h1, h2⟩

theorem L_comp (hO : IsOrthFactSys C L R) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (hf : L f) (hg : L g) : L (C.comp g f) := by
  obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor (C.comp g f)
  obtain ⟨d1, ⟨hd1a, hd1b⟩, -⟩ := hO.lift f r l g hf hr hrl
  obtain ⟨d2, ⟨hd2a, hd2b⟩, -⟩ := hO.lift g r d1 (C.id Z) hg hr (by rw [hd1b, C.id_comp])
  have he : C.comp d2 r = C.id M := endo_id hO l r hl hr _
    (by rw [C.assoc, hrl, ← C.assoc, hd2a, hd1a]) (by rw [← C.assoc, hd2b, C.id_comp])
  rw [← hrl]; exact hO.L_comp_iso r l ⟨d2, he, hd2b⟩ hl

theorem R_comp (hO : IsOrthFactSys C L R) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (hf : R f) (hg : R g) : R (C.comp g f) := by
  obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor (C.comp g f)
  obtain ⟨d1, ⟨hd1a, hd1b⟩, -⟩ := hO.lift l g f r hl hg hrl.symm
  obtain ⟨d2, ⟨hd2a, hd2b⟩, -⟩ := hO.lift l f (C.id X) d1 hl hf (by rw [C.comp_id, hd1a])
  have he : C.comp l d2 = C.id M := endo_id hO l r hl hr _
    (by rw [C.assoc, hd2a, C.comp_id]) (by rw [← C.assoc, hrl, C.assoc, hd2b, hd1b])
  rw [← hrl]; exact hO.R_iso_comp r l hr ⟨d2, hd2a, he⟩

theorem fact_unique (hO : IsOrthFactSys C L R) {X Y M₁ M₂ : C.Obj} (l₁ : C.Hom X M₁)
    (r₁ : C.Hom M₁ Y) (l₂ : C.Hom X M₂) (r₂ : C.Hom M₂ Y) (hl₁ : L l₁) (hr₁ : R r₁)
    (hl₂ : L l₂) (hr₂ : R r₂) (h : C.comp r₁ l₁ = C.comp r₂ l₂) :
    ∃ u : C.Hom M₁ M₂,
      IsIso C u ∧ C.comp u l₁ = l₂ ∧ C.comp r₂ u = r₁ ∧
      ∀ u' : C.Hom M₁ M₂, C.comp u' l₁ = l₂ → C.comp r₂ u' = r₁ → u' = u := by
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := hO.lift l₁ r₂ l₂ r₁ hl₁ hr₂ h.symm
  obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := hO.lift l₂ r₁ l₁ r₂ hl₂ hr₁ h
  refine ⟨u, ⟨v, ?_, ?_⟩, hu1, hu2, hu⟩
  · exact endo_id hO l₁ r₁ hl₁ hr₁ _ (by rw [C.assoc, hu1, hv1]) (by rw [← C.assoc, hv2, hu2])
  · exact endo_id hO l₂ r₂ hl₂ hr₂ _ (by rw [C.assoc, hv1, hu1]) (by rw [← C.assoc, hu2, hv2])

theorem reflect (hO : IsOrthFactSys C L R) (T : Terminal C) (X : C.Obj) :
    ∃ (τX : C.Obj) (η : C.Hom X τX),
      R (T.toTerm τX) ∧
      ∀ (Y : C.Obj), R (T.toTerm Y) →
        ∀ (f : C.Hom X Y),
          ∃ g : C.Hom τX Y,
            C.comp g η = f ∧ ∀ g' : C.Hom τX Y, C.comp g' η = f → g' = g := by
  obtain ⟨M, l, r, hl, hr, -⟩ := hO.factor (T.toTerm X)
  have hrM : r = T.toTerm M := T.toTerm_unique M r
  subst hrM
  refine ⟨M, l, hr, fun Y hY f => ?_⟩
  obtain ⟨g, ⟨hg1, -⟩, hg⟩ := hO.lift l (T.toTerm Y) f (T.toTerm M) hl hY
    ((T.toTerm_unique X _).trans (T.toTerm_unique X _).symm)
  exact ⟨g, hg1, fun g' hg' => hg g' hg' (T.toTerm_unique M _)⟩

end General

theorem setOFS : IsOrthFactSys SetCat IsSurj IsInj := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f
    refine ⟨{y : Y // ∃ x, f x = y}, fun x => ⟨f x, x, rfl⟩, Subtype.val, ?_, ?_, rfl⟩
    · rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    · intro a b h
      exact Subtype.ext h
  · intro A B X Y l r u v hl hr h
    have h' : ∀ a, r (u a) = v (l a) := fun a => congrFun h a
    refine ⟨fun b => u (Classical.choose (hl b)), ⟨?_, ?_⟩, ?_⟩
    · funext a
      have hc := Classical.choose_spec (hl (l a))
      show u (Classical.choose (hl (l a))) = u a
      exact hr _ _ (by rw [h', h', hc])
    · funext b
      show r (u (Classical.choose (hl b))) = v b
      rw [h', Classical.choose_spec (hl b)]
    · intro d' hd1 _
      funext b
      have hc := Classical.choose_spec (hl b)
      exact (congrArg d' hc).symm.trans (congrFun hd1 _)
  · rintro X Y Z e l ⟨g, _, hg2⟩ hl z
    obtain ⟨a, ha⟩ := hl (g z)
    exact ⟨a, by show e (l a) = z; rw [ha]; exact congrFun hg2 z⟩
  · rintro X Y Z r e hr ⟨g, hg1, _⟩ a1 a2 h
    have h2 : e a1 = e a2 := hr _ _ h
    exact (congrFun hg1 a1).symm.trans ((congrArg g h2).trans (congrFun hg1 a2))

theorem abExt {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f1, _, _, _⟩ := f
  obtain ⟨g1, _, _, _⟩ := g
  have : f1 = g1 := funext h
  subst this
  rfl

theorem cochExt {A B : CochZ} {f g : CochMap A B}
    (h : ∀ k x, (f.fn k).toFun x = (g.fn k).toFun x) : f = g := by
  obtain ⟨f1, _⟩ := f
  obtain ⟨g1, _⟩ := g
  have : f1 = g1 := funext fun k => abExt (h k)
  subst this
  rfl

theorem negz (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

abbrev prodAb (G H : AbGrp) : AbGrp where
  Carrier := G.Carrier × H.Carrier
  zero := (G.zero, H.zero)
  add := fun a b => (G.add a.1 b.1, H.add a.2 b.2)
  neg := fun a => (G.neg a.1, H.neg a.2)
  add_assoc := fun _ _ _ => Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (G.zero_add _) (H.zero_add _)
  add_zero := fun _ => Prod.ext (G.add_zero _) (H.add_zero _)
  add_neg := fun _ => Prod.ext (G.add_neg _) (H.add_neg _)
  add_comm := fun _ _ => Prod.ext (G.add_comm _ _) (H.add_comm _ _)

abbrev subAb (G : AbGrp) (P : G.Carrier → Prop) (h0 : P G.zero)
    (ha : ∀ a b, P a → P b → P (G.add a b)) (hn : ∀ a, P a → P (G.neg a)) : AbGrp where
  Carrier := {x // P x}
  zero := ⟨G.zero, h0⟩
  add := fun a b => ⟨G.add a.1 b.1, ha _ _ a.2 b.2⟩
  neg := fun a => ⟨G.neg a.1, hn _ a.2⟩
  add_assoc := fun _ _ _ => Subtype.ext (G.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (G.zero_add _)
  add_zero := fun _ => Subtype.ext (G.add_zero _)
  add_neg := fun _ => Subtype.ext (G.add_neg _)
  add_comm := fun _ _ => Subtype.ext (G.add_comm _ _)

abbrev MP (n : Int) {X Y : CochZ} (f : CochMap X Y) (k : Int)
    (p : (X.obj k).Carrier × (Y.obj k).Carrier) : Prop :=
  (k ≤ n → p.2 = (f.fn k).toFun p.1) ∧ (n < k → p.1 = (X.obj k).zero)

abbrev Mobj (n : Int) {X Y : CochZ} (f : CochMap X Y) (k : Int) : AbGrp :=
  subAb (prodAb (X.obj k) (Y.obj k)) (MP n f k)
    ⟨fun _ => (f.fn k).map_zero.symm, fun _ => rfl⟩
    (fun a b pa pb => ⟨fun hk => by
        show (Y.obj k).add a.2 b.2 = (f.fn k).toFun ((X.obj k).add a.1 b.1)
        rw [(f.fn k).map_add, ← pa.1 hk, ← pb.1 hk],
      fun hk => by
        show (X.obj k).add a.1 b.1 = (X.obj k).zero
        rw [pa.2 hk, pb.2 hk, (X.obj k).zero_add]⟩)
    (fun a pa => ⟨fun hk => by
        show (Y.obj k).neg a.2 = (f.fn k).toFun ((X.obj k).neg a.1)
        rw [(f.fn k).map_neg, ← pa.1 hk],
      fun hk => by
        show (X.obj k).neg a.1 = (X.obj k).zero
        rw [pa.2 hk, negz]⟩)

abbrev Md (n : Int) {X Y : CochZ} (f : CochMap X Y) (k : Int) :
    AbHom (Mobj n f k) (Mobj n f (k + 1)) where
  toFun := fun p => ⟨(if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero,
      (Y.d k).toFun p.1.2),
    fun hk => by
      show (Y.d k).toFun p.1.2 = (f.fn (k + 1)).toFun
        (if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero)
      rw [if_pos hk, p.2.1 (by omega)]
      exact (f.comm k p.1.1).symm,
    fun hk => by
      show (if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero) = (X.obj (k + 1)).zero
      rw [if_neg (by omega)]⟩
  map_add := fun p q => by
    apply Subtype.ext; apply Prod.ext
    · show (if k + 1 ≤ n then (X.d k).toFun ((X.obj k).add p.1.1 q.1.1) else (X.obj (k + 1)).zero)
        = (X.obj (k + 1)).add (if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero)
          (if k + 1 ≤ n then (X.d k).toFun q.1.1 else (X.obj (k + 1)).zero)
      split_ifs
      · exact (X.d k).map_add _ _
      · exact ((X.obj (k + 1)).zero_add _).symm
    · exact (Y.d k).map_add _ _
  map_zero := by
    apply Subtype.ext; apply Prod.ext
    · show (if k + 1 ≤ n then (X.d k).toFun (X.obj k).zero else (X.obj (k + 1)).zero)
        = (X.obj (k + 1)).zero
      split_ifs
      · exact (X.d k).map_zero
      · rfl
    · exact (Y.d k).map_zero
  map_neg := fun p => by
    apply Subtype.ext; apply Prod.ext
    · show (if k + 1 ≤ n then (X.d k).toFun ((X.obj k).neg p.1.1) else (X.obj (k + 1)).zero)
        = (X.obj (k + 1)).neg (if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero)
      split_ifs
      · exact (X.d k).map_neg _
      · exact (negz _).symm
    · exact (Y.d k).map_neg _

abbrev Mcoch (n : Int) {X Y : CochZ} (f : CochMap X Y) : CochZ where
  obj := Mobj n f
  d := Md n f
  d_sq := fun k p => by
    apply Subtype.ext; apply Prod.ext
    · show (if k + 1 + 1 ≤ n then (X.d (k + 1)).toFun
          (if k + 1 ≤ n then (X.d k).toFun p.1.1 else (X.obj (k + 1)).zero)
          else (X.obj (k + 1 + 1)).zero) = (X.obj (k + 1 + 1)).zero
      split_ifs <;> first | exact X.d_sq k _ | omega | rfl
    · exact Y.d_sq k _

abbrev lM (n : Int) {X Y : CochZ} (f : CochMap X Y) : CochMap X (Mcoch n f) where
  fn := fun k => {
    toFun := fun x => ⟨(if k ≤ n then x else (X.obj k).zero, (f.fn k).toFun x),
      fun hk => by
        show (f.fn k).toFun x = (f.fn k).toFun (if k ≤ n then x else (X.obj k).zero)
        rw [if_pos hk],
      fun hk => by
        show (if k ≤ n then x else (X.obj k).zero) = (X.obj k).zero
        rw [if_neg (by omega)]⟩
    map_add := fun x y => by
      apply Subtype.ext; apply Prod.ext
      · show (if k ≤ n then (X.obj k).add x y else (X.obj k).zero)
          = (X.obj k).add (if k ≤ n then x else (X.obj k).zero) (if k ≤ n then y else (X.obj k).zero)
        split_ifs
        · rfl
        · exact ((X.obj k).zero_add _).symm
      · exact (f.fn k).map_add _ _
    map_zero := by
      apply Subtype.ext; apply Prod.ext
      · show (if k ≤ n then (X.obj k).zero else (X.obj k).zero) = (X.obj k).zero
        split_ifs <;> rfl
      · exact (f.fn k).map_zero
    map_neg := fun x => by
      apply Subtype.ext; apply Prod.ext
      · show (if k ≤ n then (X.obj k).neg x else (X.obj k).zero)
          = (X.obj k).neg (if k ≤ n then x else (X.obj k).zero)
        split_ifs
        · rfl
        · exact (negz _).symm
      · exact (f.fn k).map_neg _ }
  comm := fun k x => by
    apply Subtype.ext; apply Prod.ext
    · show (if k + 1 ≤ n then (X.d k).toFun x else (X.obj (k + 1)).zero)
        = (if k + 1 ≤ n then (X.d k).toFun (if k ≤ n then x else (X.obj k).zero)
            else (X.obj (k + 1)).zero)
      split_ifs <;> first | rfl | omega
    · exact f.comm k x

abbrev rM (n : Int) {X Y : CochZ} (f : CochMap X Y) : CochMap (Mcoch n f) Y where
  fn := fun k => AbHom.mk (fun p => p.1.2) (fun _ _ => rfl) rfl (fun _ => rfl)
  comm := fun _ _ => rfl

theorem abIso_comp {A B D : AbGrp} (f : AbHom A B) (g : AbHom B D) (hf : IsAbIso f)
    (hg : IsAbIso g) : IsAbIso (AbHom.comp g f) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine ⟨AbHom.comp f' g', fun x => ?_, fun y => ?_⟩
  · show f'.toFun (g'.toFun (g.toFun (f.toFun x))) = x
    rw [hg1, hf1]
  · show g.toFun (f.toFun (f'.toFun (g'.toFun y))) = y
    rw [hf2, hg2]

theorem iso_fn {X Y : CochZ} (e : CochMap X Y) (he : IsIso CochCat e) (k : Int) :
    IsAbIso (e.fn k) := by
  obtain ⟨g, h1, h2⟩ := he
  exact ⟨g.fn k, fun x => congrArg (fun F : CochMap X X => (F.fn k).toFun x) h1,
    fun y => congrArg (fun F : CochMap Y Y => (F.fn k).toFun y) h2⟩

theorem cochOFS (n : Int) : IsOrthFactSys CochCat (CochL n) (CochR n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (X : CochZ) (Y : CochZ) (f : CochMap X Y)
    refine ⟨Mcoch n f, lM n f, rM n f, ?_, ?_, ?_⟩
    · intro k hk
      refine ⟨AbHom.mk (fun p => p.1.1) (fun _ _ => rfl) rfl (fun _ => rfl), fun x => ?_, fun p => ?_⟩
      · show (if k ≤ n then x else (X.obj k).zero) = x
        rw [if_pos hk]
      · apply Subtype.ext; apply Prod.ext
        · show (if k ≤ n then p.1.1 else (X.obj k).zero) = p.1.1
          rw [if_pos hk]
        · exact (p.2.1 hk).symm
    · intro k hk
      refine ⟨AbHom.mk (fun y => ⟨((X.obj k).zero, y), fun _ => by omega, fun _ => rfl⟩) ?_ ?_ ?_,
        fun p => ?_, fun y => rfl⟩
      · intro a b
        apply Subtype.ext; apply Prod.ext
        · exact ((X.obj k).zero_add _).symm
        · rfl
      · rfl
      · intro a
        apply Subtype.ext; apply Prod.ext
        · exact (negz _).symm
        · rfl
      · apply Subtype.ext; apply Prod.ext
        · exact (p.2.2 hk).symm
        · rfl
    · apply cochExt
      intro k x
      rfl
  · rintro (A : CochZ) (B : CochZ) (X : CochZ) (Y : CochZ) (l : CochMap A B) (r : CochMap X Y)
      (u : CochMap A X) (v : CochMap B Y) hl hr h
    unfold CochL IsAbIso at hl
    unfold CochR IsAbIso at hr
    choose li hli1 hli2 using hl
    choose ri hri1 hri2 using hr
    have h' : ∀ k a, (r.fn k).toFun ((u.fn k).toFun a) = (v.fn k).toFun ((l.fn k).toFun a) :=
      fun k a => congrArg (fun F : CochMap A Y => (F.fn k).toFun a) h
    obtain ⟨D, hD1, hD2⟩ : ∃ D : ∀ k, AbHom (B.obj k) (X.obj k),
        (∀ k (hk : k ≤ n) b, (D k).toFun b = (u.fn k).toFun ((li k hk).toFun b)) ∧
        (∀ k (hk : ¬ k ≤ n) b, (D k).toFun b = (ri k (by omega)).toFun ((v.fn k).toFun b)) :=
      ⟨fun k => if hk : k ≤ n then AbHom.comp (u.fn k) (li k hk)
          else AbHom.comp (ri k (by omega)) (v.fn k),
        fun k hk b => by
          show (if h : k ≤ n then _ else _ : AbHom (B.obj k) (X.obj k)).toFun b = _
          rw [dif_pos hk] <;> rfl,
        fun k hk b => by
          show (if h : k ≤ n then _ else _ : AbHom (B.obj k) (X.obj k)).toFun b = _
          rw [dif_neg hk] <;> rfl⟩
    refine ⟨⟨D, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k b
      by_cases h1 : k + 1 ≤ n
      · have h0 : k ≤ n := by omega
        rw [hD1 (k + 1) h1, hD1 k h0, ← hli2 k h0 b, ← l.comm k, hli1 (k + 1) h1, u.comm k,
          hli1 k h0]
      · by_cases h0 : k ≤ n
        · rw [hD2 (k + 1) h1, hD1 k h0,
            ← hri1 (k + 1) (by omega) ((X.d k).toFun ((u.fn k).toFun ((li k h0).toFun b))),
            r.comm k, h' k, hli2 k h0 b, v.comm k]
        · rw [hD2 (k + 1) h1, hD2 k h0,
            ← hri1 (k + 1) (by omega)
              ((X.d k).toFun ((ri k (by omega)).toFun ((v.fn k).toFun b))),
            r.comm k, hri2 k (by omega), v.comm k]
    · apply cochExt
      intro k a
      show (D k).toFun ((l.fn k).toFun a) = (u.fn k).toFun a
      by_cases hk : k ≤ n
      · rw [hD1 k hk, hli1 k hk]
      · rw [hD2 k hk, ← h' k a, hri1 k (by omega)]
    · apply cochExt
      intro k b
      show (r.fn k).toFun ((D k).toFun b) = (v.fn k).toFun b
      by_cases hk : k ≤ n
      · rw [hD1 k hk, h' k, hli2 k hk]
      · rw [hD2 k hk, hri2 k (by omega)]
    · rintro (d' : CochMap B X) hd1 hd2
      have e1 : ∀ k a, (d'.fn k).toFun ((l.fn k).toFun a) = (u.fn k).toFun a :=
        fun k a => congrArg (fun F : CochMap A X => (F.fn k).toFun a) hd1
      have e2 : ∀ k b, (r.fn k).toFun ((d'.fn k).toFun b) = (v.fn k).toFun b :=
        fun k b => congrArg (fun F : CochMap B Y => (F.fn k).toFun b) hd2
      apply cochExt
      intro k b
      show (d'.fn k).toFun b = (D k).toFun b
      by_cases hk : k ≤ n
      · rw [hD1 k hk, ← e1 k, hli2 k hk]
      · rw [hD2 k hk, ← e2 k b, hri1 k (by omega)]
  · rintro (X : CochZ) (Y : CochZ) (Z : CochZ) (e : CochMap Y Z) (l : CochMap X Y) he hl k hk
    exact abIso_comp (l.fn k) (e.fn k) (hl k hk) (iso_fn e he k)
  · rintro (X : CochZ) (Y : CochZ) (Z : CochZ) (r : CochMap Y Z) (e : CochMap X Y) hr he k hk
    exact abIso_comp (e.fn k) (r.fn k) (iso_fn e he k) (hr k hk)

theorem cochTrunc (n : Int) (K : CochZ) : CochR n (cochTerminal.toTerm K) ↔
    ∀ k : Int, k > n → ∀ x : (K.obj k).Carrier, x = (K.obj k).zero := by
  constructor
  · intro h k hk x
    obtain ⟨g, h1, -⟩ := h k hk
    exact (h1 x).symm.trans (h1 (K.obj k).zero)
  · intro h k hk
    exact ⟨AbHom.zero _ _, fun x => (h k hk x).symm, fun _ => rfl⟩

theorem castd (X : CochZ) (j : Int) : ∀ (a : Int) (ha : a = j) (b : Int) (hb : a + 1 = b)
    (c : Int) (hc : b = c) (hd : c = j + 1) (y : (X.obj a).Carrier),
    (abCast (congrArg X.obj hd)).toFun ((abCast (congrArg X.obj hc)).toFun
      ((abCast (congrArg X.obj hb)).toFun ((X.d a).toFun y))) =
    (X.d j).toFun ((abCast (congrArg X.obj ha)).toFun y) := by
  intro a ha b hb c hc hd y
  subst ha
  subst hb
  subst hc
  rfl

theorem castcast (X : CochZ) (m a : Int) (h : m = a) (h' : a = m) (x : (X.obj m).Carrier) :
    (abCast (congrArg X.obj h')).toFun ((abCast (congrArg X.obj h)).toFun x) = x := by
  subst h
  rfl

theorem catTrunc (n : Int) (X : CochZ) (h : IsCatTruncated n X) : IsZeroCoch X := by
  intro m x
  have hg := h (shiftCoch (-(n + 1)) X) (n + 1) (by omega)
    ⟨fun j => abCast (congrArg X.obj (by omega : j + (n + 1) + -(n + 1) = j)),
     fun j y => castd X j (j + (n + 1) + -(n + 1)) (by omega) (j + (n + 1) + 1 + -(n + 1))
       (by omega) (j + 1 + (n + 1) + -(n + 1)) (by omega) (by omega) y⟩
  have e := castcast X m (m + (n + 1) + -(n + 1)) (by omega) (by omega) x
  have e2 := congrArg (fun F : CochMap _ X => (F.fn m).toFun
    ((abCast (congrArg X.obj (by omega : m = m + (n + 1) + -(n + 1)))).toFun x)) hg
  exact e.symm.trans e2

theorem heartTrunc : CochR 0 (cochTerminal.toTerm intAtZero) := by
  rw [cochTrunc]
  intro k hk
  have hk' : k ≠ 0 := by omega
  show ∀ x : (if k = 0 then intAb else zeroAb).Carrier, x = (if k = 0 then intAb else zeroAb).zero
  rw [if_neg hk']
  intro x
  rfl

theorem notTrunc (n : Int) : ¬ IsCatTruncated n intAtZero := by
  intro h
  have h1 := catTrunc n intAtZero h 0 (show (intAtZero.obj 0).Carrier from (1 : Int))
  have h2 : (1 : Int) = 0 := h1
  omega

end OMA.P_mo_421886

open OMA.P_mo_421886

theorem OMA.solution : type_of% @OMA.S_mo_421886.main := by
  refine ⟨fun C L R hO => ⟨fun f => iso_iff hO f, fun g f hf hg => L_comp hO g f hf hg,
    fun g f hf hg => R_comp hO g f hf hg,
    fun l₁ r₁ l₂ r₂ h1 h2 h3 h4 h5 => fact_unique hO l₁ r₁ l₂ r₂ h1 h2 h3 h4 h5,
    fun T X => reflect hO T X⟩,
    ⟨setOFS, fun X => ⟨fun h x y => h x y rfl, fun h a b _ => h a b⟩⟩,
    fun n => ⟨cochOFS n, cochTrunc n⟩, ⟨catTrunc, heartTrunc, notTrunc⟩⟩
