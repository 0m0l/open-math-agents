import OMAStatements.S_mo_114427

open OMA.S_mo_114427

namespace Mo114427Proof

open scoped Classical

/-! ## Section 1: Calculus of Complete Boolean Homomorphisms, Isomorphisms, and Cones -/

private lemma inf_sSup_eq_cba {α : Type} [CompleteBooleanAlgebra α] (S : Set α) (b : α) :
    sSup S ⊓ b = sSup ((· ⊓ b) '' S) := by
  apply le_antisymm
  · have h1 : sSup S ≤ sSup ((· ⊓ b) '' S) ⊔ bᶜ := by
      refine sSup_le fun x hx => ?_
      have hxb : x = (x ⊓ b) ⊔ (x ⊓ bᶜ) := by
        rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      rw [hxb]
      exact sup_le_sup (le_sSup ⟨x, hx, rfl⟩) inf_le_right
    calc
      sSup S ⊓ b ≤ (sSup ((· ⊓ b) '' S) ⊔ bᶜ) ⊓ b := inf_le_inf_right b h1
      _ = (sSup ((· ⊓ b) '' S) ⊓ b) ⊔ (bᶜ ⊓ b) := inf_sup_right _ _ _
      _ = sSup ((· ⊓ b) '' S) ⊓ b := by rw [compl_inf_eq_bot, sup_bot_eq]
      _ ≤ sSup ((· ⊓ b) '' S) := inf_le_left
  · refine sSup_le fun y hy => ?_
    rcases hy with ⟨x, hx, rfl⟩
    exact inf_le_inf_right b (le_sSup hx)

private lemma hom_map_sup {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) (x y : Q.carrier) :
    f.toFun (x ⊔ y) = f.toFun x ⊔ f.toFun y := by
  have hS : ({x, y} : Set Q.carrier) = {x, y} := rfl
  have h1 : sSup ({x, y} : Set Q.carrier) = x ⊔ y := sSup_pair
  have h2 : f.toFun '' ({x, y} : Set Q.carrier) = {f.toFun x, f.toFun y} := Set.image_pair _ _ _
  calc
    f.toFun (x ⊔ y) = f.toFun (sSup ({x, y} : Set Q.carrier)) := by rw [h1]
    _ = sSup (f.toFun '' ({x, y} : Set Q.carrier)) := f.map_sSup' _
    _ = sSup ({f.toFun x, f.toFun y} : Set P.carrier) := by rw [h2]
    _ = f.toFun x ⊔ f.toFun y := sSup_pair

private lemma hom_map_inf {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) (x y : Q.carrier) :
    f.toFun (x ⊓ y) = f.toFun x ⊓ f.toFun y := by
  have h1 : x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
  rw [h1, f.map_compl', hom_map_sup, f.map_compl', f.map_compl', compl_sup, compl_compl, compl_compl]

private lemma hom_mono {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) {x y : Q.carrier}
    (h : x ≤ y) : f.toFun x ≤ f.toFun y := by
  have h1 : x ⊔ y = y := sup_eq_right.mpr h
  have h2 : f.toFun x ⊔ f.toFun y = f.toFun y := by rw [← hom_map_sup, h1]
  exact sup_eq_right.mp h2

private lemma hom_inj_iff_ker_bot {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) :
    Function.Injective f.toFun ↔ ∀ x : Q.carrier, f.toFun x = ⊥ → x = ⊥ := by
  constructor
  · intro hinj x hx
    exact hinj (hx.trans f.map_bot'.symm)
  · intro hker x y hxy
    have h1 : f.toFun (x ⊓ yᶜ) = ⊥ := by
      rw [hom_map_inf, f.map_compl', hxy, inf_compl_eq_bot]
    have h2 : f.toFun (y ⊓ xᶜ) = ⊥ := by
      rw [hom_map_inf, f.map_compl', hxy, inf_compl_eq_bot]
    have hx : x ⊓ yᶜ = ⊥ := hker _ h1
    have hy : y ⊓ xᶜ = ⊥ := hker _ h2
    apply le_antisymm
    · calc
        x = (x ⊓ y) ⊔ (x ⊓ yᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        _ = x ⊓ y := by rw [hx, sup_bot_eq]
        _ ≤ y := inf_le_right
    · calc
        y = (y ⊓ x) ⊔ (y ⊓ xᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        _ = y ⊓ x := by rw [hy, sup_bot_eq]
        _ ≤ x := inf_le_right

private def homId (P : ForcingAlgebra) : CompleteBoolHom P P where
  toFun := id
  map_bot' := rfl
  map_top' := rfl
  map_compl' := fun _ => rfl
  map_sSup' := fun S => by simp

private def homComp {A B C : ForcingAlgebra} (g : CompleteBoolHom B C) (f : CompleteBoolHom A B) :
    CompleteBoolHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_bot' := by rw [f.map_bot', g.map_bot']
  map_top' := by rw [f.map_top', g.map_top']
  map_compl' := fun x => by rw [f.map_compl', g.map_compl']
  map_sSup' := fun S => by
    rw [f.map_sSup', g.map_sSup']
    congr 1
    ext z
    simp

private def isoRefl (P : ForcingAlgebra) : CompleteBoolIso P P where
  toHom := homId P
  invHom := homId P
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def isoSymm {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P) : CompleteBoolIso P Q where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def isoTrans {A B C : ForcingAlgebra} (e1 : CompleteBoolIso A B)
    (e2 : CompleteBoolIso B C) : CompleteBoolIso A C where
  toHom := homComp e2.toHom e1.toHom
  invHom := homComp e1.invHom e2.invHom
  left_inv := fun x => by simp [homComp, e2.left_inv, e1.left_inv]
  right_inv := fun y => by simp [homComp, e1.right_inv, e2.right_inv]

private lemma iso_injective {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P) :
    Function.Injective e.toHom.toFun := fun x y h => by
  have := congrArg e.invHom.toFun h
  simpa [e.left_inv] using this

private lemma top_ne_bot_of_fa (P : ForcingAlgebra) : (⊤ : P.carrier) ≠ ⊥ := top_ne_bot

/-- `Cone B ⊤ ≃ B`. -/
private def coneTopIso (B : ForcingAlgebra) :
    CompleteBoolIso (Cone B ⊤ (top_ne_bot_of_fa B)) B where
  toHom :=
    { toFun := fun x => x.1
      map_bot' := rfl
      map_top' := rfl
      map_compl' := fun x => by
        show (⊤ : B.carrier) ⊓ x.1ᶜ = x.1ᶜ
        exact top_inf_eq _
      map_sSup' := fun _ => rfl }
  invHom :=
    { toFun := fun x => ⟨x, le_top⟩
      map_bot' := rfl
      map_top' := rfl
      map_compl' := fun x => by
        apply Subtype.ext
        show xᶜ = (⊤ : B.carrier) ⊓ xᶜ
        exact (top_inf_eq _).symm
      map_sSup' := fun S => by
        apply Subtype.ext
        show sSup S = sSup (Subtype.val '' ((fun x => (⟨x, le_top⟩ : {y : B.carrier // y ≤ ⊤})) '' S))
        congr 1
        ext y
        simp }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Cutting down a complete Boolean homomorphism to a nonzero cone in the codomain. -/
private def coneCutHom {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P)
    (b : P.carrier) (hb : b ≠ ⊥) : CompleteBoolHom Q (Cone P b hb) where
  toFun := fun x => ⟨f.toFun x ⊓ b, inf_le_right⟩
  map_bot' := by
    apply Subtype.ext
    show f.toFun ⊥ ⊓ b = ⊥
    rw [f.map_bot', bot_inf_eq]
  map_top' := by
    apply Subtype.ext
    show f.toFun ⊤ ⊓ b = b
    rw [f.map_top', top_inf_eq]
  map_compl' := fun x => by
    apply Subtype.ext
    show f.toFun xᶜ ⊓ b = b ⊓ (f.toFun x ⊓ b)ᶜ
    rw [f.map_compl', compl_inf, inf_sup_left, inf_compl_eq_bot, sup_bot_eq, inf_comm]
  map_sSup' := fun S => by
    apply Subtype.ext
    show f.toFun (sSup S) ⊓ b = sSup (Subtype.val '' ((fun x => (⟨f.toFun x ⊓ b, inf_le_right⟩ : {y : P.carrier // y ≤ b})) '' S))
    rw [f.map_sSup', inf_sSup_eq_cba]
    congr 1
    ext y
    simp

/-- Canonical projection `B → Cone B b hb` sending `x ↦ x ⊓ b`. -/
private def coneProjHom (B : ForcingAlgebra) (b : B.carrier) (hb : b ≠ ⊥) :
    CompleteBoolHom B (Cone B b hb) :=
  coneCutHom (homId B) b hb

/-- Restricting a complete Boolean homomorphism between cones to a smaller nonzero subcone. -/
private def coneRestrictHom {Q P : ForcingAlgebra} {q : Q.carrier} {hq : q ≠ ⊥}
    {p : P.carrier} {hp : p ≠ ⊥} (f : CompleteBoolHom (Cone Q q hq) (Cone P p hp))
    (q' : Q.carrier) (hq' : q' ≠ ⊥) (hle : q' ≤ q)
    (hfq' : (f.toFun ⟨q', hle⟩).1 ≠ ⊥) :
    CompleteBoolHom (Cone Q q' hq') (Cone P (f.toFun ⟨q', hle⟩).1 hfq') where
  toFun := fun x =>
    ⟨(f.toFun ⟨x.1, le_trans x.2 hle⟩).1,
      hom_mono f (show (⟨x.1, le_trans x.2 hle⟩ : (Cone Q q hq).carrier) ≤ ⟨q', hle⟩ from x.2)⟩
  map_bot' := by
    apply Subtype.ext
    show (f.toFun (⊥ : (Cone Q q hq).carrier)).1 = ⊥
    rw [f.map_bot']
    rfl
  map_top' := rfl
  map_compl' := fun x => by
    apply Subtype.ext
    let xq : (Cone Q q hq).carrier := ⟨x.1, le_trans x.2 hle⟩
    let qq' : (Cone Q q hq).carrier := ⟨q', hle⟩
    have hxc : (⟨q' ⊓ x.1ᶜ, le_trans inf_le_left hle⟩ : (Cone Q q hq).carrier) = qq' ⊓ xqᶜ := by
      apply Subtype.ext
      show q' ⊓ x.1ᶜ = q' ⊓ (q ⊓ x.1ᶜ)
      rw [← inf_assoc, inf_eq_left.mpr hle]
    have hfm : f.toFun (qq' ⊓ xqᶜ) = f.toFun qq' ⊓ (f.toFun xq)ᶜ := by
      rw [hom_map_inf, f.map_compl']
    show (f.toFun ⟨q' ⊓ x.1ᶜ, le_trans inf_le_left hle⟩).1 =
      (f.toFun qq').1 ⊓ (f.toFun xq).1ᶜ
    rw [hxc, hfm]
    show (f.toFun qq').1 ⊓ (p ⊓ (f.toFun xq).1ᶜ) = (f.toFun qq').1 ⊓ (f.toFun xq).1ᶜ
    rw [← inf_assoc, inf_eq_left.mpr (f.toFun qq').2]
  map_sSup' := fun S => by
    apply Subtype.ext
    let S' : Set (Cone Q q hq).carrier :=
      (fun x : (Cone Q q' hq').carrier => (⟨x.1, le_trans x.2 hle⟩ : (Cone Q q hq).carrier)) '' S
    have hS : (⟨sSup (Subtype.val '' S), le_trans (sSup_le fun _ hy => by
        rcases hy with ⟨x, _, rfl⟩; exact x.2) hle⟩ : (Cone Q q hq).carrier) = sSup S' := by
      apply Subtype.ext
      show sSup (Subtype.val '' S) = sSup (Subtype.val '' S')
      congr 1; ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, le_trans x.2 hle⟩, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    show (f.toFun ⟨sSup (Subtype.val '' S), _⟩).1 =
      sSup (Subtype.val '' ((fun x : (Cone Q q' hq').carrier =>
        (⟨(f.toFun ⟨x.1, le_trans x.2 hle⟩).1, _⟩ : (Cone P (f.toFun ⟨q', hle⟩).1 hfq').carrier)) '' S))
    rw [hS, f.map_sSup']
    show sSup (Subtype.val '' (f.toFun '' S')) = _
    congr 1; ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨(f.toFun ⟨x.1, le_trans x.2 hle⟩).1, _⟩, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f.toFun ⟨x.1, le_trans x.2 hle⟩, ⟨⟨x.1, le_trans x.2 hle⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

private lemma coneRestrictHom_injective {Q P : ForcingAlgebra} {q : Q.carrier} {hq : q ≠ ⊥}
    {p : P.carrier} {hp : p ≠ ⊥} (f : CompleteBoolHom (Cone Q q hq) (Cone P p hp))
    (hinj : Function.Injective f.toFun)
    (q' : Q.carrier) (hq' : q' ≠ ⊥) (hle : q' ≤ q)
    (hfq' : (f.toFun ⟨q', hle⟩).1 ≠ ⊥) :
    Function.Injective (coneRestrictHom f q' hq' hle hfq').toFun := by
  intro x y hxy
  have h1 : f.toFun ⟨x.1, le_trans x.2 hle⟩ = f.toFun ⟨y.1, le_trans y.2 hle⟩ :=
    Subtype.ext (congrArg (fun z : (Cone P (f.toFun ⟨q', hle⟩).1 hfq').carrier => z.1) hxy)
  exact Subtype.ext (congrArg (fun z : (Cone Q q hq).carrier => z.1) (hinj h1))

/-- Restricting a complete Boolean isomorphism between cones to a smaller nonzero subcone. -/
private lemma coneRestrictIso {Q P : ForcingAlgebra} {q : Q.carrier} {hq : q ≠ ⊥}
    {p : P.carrier} {hp : p ≠ ⊥} (e : CompleteBoolIso (Cone Q q hq) (Cone P p hp))
    (q' : Q.carrier) (hq' : q' ≠ ⊥) (hle : q' ≤ q) :
    ∃ (p' : P.carrier) (hp' : p' ≠ ⊥), p' ≤ p ∧
      Nonempty (CompleteBoolIso (Cone Q q' hq') (Cone P p' hp')) := by
  let p' : P.carrier := (e.toHom.toFun ⟨q', hle⟩).1
  have hp'le : p' ≤ p := (e.toHom.toFun ⟨q', hle⟩).2
  have hp' : p' ≠ ⊥ := by
    intro h0
    have h1 : e.toHom.toFun ⟨q', hle⟩ = ⊥ := Subtype.ext h0
    have h2 : (⟨q', hle⟩ : (Cone Q q hq).carrier) = (⊥ : (Cone Q q hq).carrier) :=
      iso_injective e (h1.trans e.toHom.map_bot'.symm)
    exact hq' (congrArg Subtype.val h2)
  have hinv_top : (e.invHom.toFun ⟨p', hp'le⟩).1 = q' := by
    have : e.invHom.toFun (e.toHom.toFun ⟨q', hle⟩) = ⟨q', hle⟩ := e.left_inv ⟨q', hle⟩
    exact congrArg Subtype.val this
  have hinv_ne : (e.invHom.toFun ⟨p', hp'le⟩).1 ≠ ⊥ := by rw [hinv_top]; exact hq'
  let f1 : CompleteBoolHom (Cone Q q' hq') (Cone P p' hp') :=
    coneRestrictHom e.toHom q' hq' hle hp'
  let f2raw : CompleteBoolHom (Cone P p' hp') (Cone Q (e.invHom.toFun ⟨p', hp'le⟩).1 hinv_ne) :=
    coneRestrictHom e.invHom p' hp' hp'le hinv_ne
  let f2 : CompleteBoolHom (Cone P p' hp') (Cone Q q' hq') :=
    { toFun := fun y => ⟨(f2raw.toFun y).1, by rw [← hinv_top]; exact (f2raw.toFun y).2⟩
      map_bot' := by
        apply Subtype.ext
        show (f2raw.toFun ⊥).1 = ⊥
        rw [f2raw.map_bot']; rfl
      map_top' := by apply Subtype.ext; exact hinv_top
      map_compl' := fun y => by
        apply Subtype.ext
        have hc : (f2raw.toFun yᶜ).1 = (e.invHom.toFun ⟨p', hp'le⟩).1 ⊓ (f2raw.toFun y).1ᶜ :=
          congrArg (fun z : (Cone Q (e.invHom.toFun ⟨p', hp'le⟩).1 hinv_ne).carrier => z.1) (f2raw.map_compl' y)
        exact hc.trans (congrArg (· ⊓ (f2raw.toFun y).1ᶜ) hinv_top)
      map_sSup' := fun S => by
        apply Subtype.ext
        have hs : (f2raw.toFun (sSup S)).1 = sSup (Subtype.val '' (f2raw.toFun '' S)) :=
          congrArg Subtype.val (f2raw.map_sSup' S)
        rw [hs]
        congr 1; ext z
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨⟨(f2raw.toFun y).1, _⟩, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨f2raw.toFun y, ⟨y, hy, rfl⟩, rfl⟩ }
  refine ⟨p', hp', hp'le, ⟨{
    toHom := f1
    invHom := f2
    left_inv := fun x => by
      apply Subtype.ext
      exact congrArg (fun z : (Cone Q q hq).carrier => z.1) (e.left_inv ⟨x.1, le_trans x.2 hle⟩)
    right_inv := fun y => by
      apply Subtype.ext
      exact congrArg (fun z : (Cone P p hp).carrier => z.1) (e.right_inv ⟨y.1, le_trans y.2 hp'le⟩) }⟩⟩

/-- Kernel-killing lemma: given `f : Q → P` and `q ∈ Q` with `f q ≠ ⊥`, there is a nonzero
`q' ≤ q` on which `f` restricts to an injective complete Boolean homomorphism
`Cone Q q' ↪ Cone P (f q')`. -/
private lemma hom_kill_ker {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P)
    (q : Q.carrier) (hfq : f.toFun q ≠ ⊥) :
    ∃ (q' : Q.carrier) (hq' : q' ≠ ⊥), q' ≤ q ∧
      ∃ (p : P.carrier) (hp : p ≠ ⊥) (g : CompleteBoolHom (Cone Q q' hq') (Cone P p hp)),
        Function.Injective g.toFun := by
  let K : Set Q.carrier := {x : Q.carrier | f.toFun x = ⊥}
  let k : Q.carrier := sSup K
  have hfk : f.toFun k = ⊥ := by
    rw [f.map_sSup']
    apply le_antisymm _ bot_le
    refine sSup_le fun y hy => ?_
    rcases hy with ⟨x, hx, rfl⟩
    exact le_of_eq hx
  let q' : Q.carrier := q ⊓ kᶜ
  have hfq' : f.toFun q' = f.toFun q := by
    rw [hom_map_inf, f.map_compl', hfk, compl_bot, inf_top_eq]
  have hfq'_ne : f.toFun q' ≠ ⊥ := by rw [hfq']; exact hfq
  have hq'_ne : q' ≠ ⊥ := fun h0 => hfq'_ne (by rw [h0, f.map_bot'])
  let eTop := coneTopIso Q
  let eTopP := coneTopIso P
  let fTop : CompleteBoolHom (Cone Q ⊤ (top_ne_bot_of_fa Q)) (Cone P ⊤ (top_ne_bot_of_fa P)) :=
    homComp eTopP.invHom (homComp f eTop.toHom)
  have hfq'top : (fTop.toFun ⟨q', le_top⟩).1 ≠ ⊥ := hfq'_ne
  let g := coneRestrictHom fTop q' hq'_ne le_top hfq'top
  refine ⟨q', hq'_ne, inf_le_left, (fTop.toFun ⟨q', le_top⟩).1, hfq'top, g, ?_⟩
  rw [hom_inj_iff_ker_bot]
  intro x hx
  have hfx : f.toFun x.1 = ⊥ := congrArg Subtype.val hx
  have hxk : x.1 ≤ k := le_sSup hfx
  have hxkc : x.1 ≤ kᶜ := le_trans x.2 inf_le_right
  apply Subtype.ext
  exact le_antisymm (le_trans (le_inf hxk hxkc) inf_compl_eq_bot.le) bot_le

/-! ## Section 2: Preorder Properties and All 5 Valid Implications -/

private lemma rel1_refl (P : ForcingAlgebra) : Rel1 P P := ⟨homId P⟩

private lemma rel1_trans (A B C : ForcingAlgebra) (h1 : Rel1 A B) (h2 : Rel1 B C) : Rel1 A C := by
  rcases h1 with ⟨f⟩; rcases h2 with ⟨g⟩; exact ⟨homComp g f⟩

private lemma rel4_refl (P : ForcingAlgebra) : Rel4 P P := ⟨homId P, Function.injective_id⟩

private lemma rel4_trans (A B C : ForcingAlgebra) (h1 : Rel4 A B) (h2 : Rel4 B C) : Rel4 A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨g, hg⟩
  exact ⟨homComp g f, hg.comp hf⟩

private lemma rel5_refl (P : ForcingAlgebra) : Rel5 P P := fun q hq =>
  ⟨q, hq, le_rfl, q, hq, ⟨isoRefl (Cone P q hq)⟩⟩

private lemma rel5_trans (A B C : ForcingAlgebra) (h1 : Rel5 A B) (h2 : Rel5 B C) : Rel5 A C := by
  intro a ha
  rcases h1 a ha with ⟨a1, ha1, ha1le, b1, hb1, ⟨e1⟩⟩
  rcases h2 b1 hb1 with ⟨b2, hb2, hb2le, c2, hc2, ⟨e2⟩⟩
  rcases coneRestrictIso (isoSymm e1) b2 hb2 hb2le with ⟨a2, ha2, ha2le, ⟨e1'⟩⟩
  exact ⟨a2, ha2, le_trans ha2le ha1le, c2, hc2, ⟨isoTrans (isoSymm e1') e2⟩⟩

private lemma rel3_refl (P : ForcingAlgebra) : Rel3 P P := fun q hq =>
  ⟨q, hq, le_rfl, q, hq, homId (Cone P q hq), Function.injective_id⟩

private lemma rel3_trans (A B C : ForcingAlgebra) (h1 : Rel3 A B) (h2 : Rel3 B C) : Rel3 A C := by
  intro a ha
  rcases h1 a ha with ⟨a1, ha1, ha1le, b1, hb1, f, hf⟩
  rcases h2 b1 hb1 with ⟨b2, hb2, hb2le, c2, hc2, g, hg⟩
  -- Cut f down to Cone B b2 via Cone (Cone B b1) ⟨b2, hb2le⟩
  have hb2_ne : (⟨b2, hb2le⟩ : (Cone B b1 hb1).carrier) ≠ (⊥ : (Cone B b1 hb1).carrier) := fun h0 =>
    hb2 (congrArg (fun z : (Cone B b1 hb1).carrier => z.1) h0)
  let fcut : CompleteBoolHom (Cone A a1 ha1) (Cone (Cone B b1 hb1) ⟨b2, hb2le⟩ hb2_ne) :=
    coneCutHom f ⟨b2, hb2le⟩ hb2_ne
  have htop_ne : fcut.toFun ⊤ ≠ ⊥ := by
    rw [fcut.map_top']
    exact top_ne_bot
  rcases hom_kill_ker fcut ⊤ htop_ne with ⟨a2sub, ha2sub_ne, _, bsub, hbsub_ne, fkill, hfkill⟩
  have ha2_ne : a2sub.1 ≠ ⊥ := fun h0 => ha2sub_ne (Subtype.ext h0)
  have hb3_ne : bsub.1.1 ≠ ⊥ := fun h0 => hbsub_ne (Subtype.ext (Subtype.ext h0))
  have hb3_le : bsub.1.1 ≤ b2 := bsub.2
  -- Identify Cone (Cone A a1) a2sub with Cone A a2sub.1
  let eA : CompleteBoolIso (Cone A a2sub.1 ha2_ne) (Cone (Cone A a1 ha1) a2sub ha2sub_ne) :=
    { toHom :=
        { toFun := fun x => ⟨⟨x.1, le_trans x.2 a2sub.2⟩, x.2⟩
          map_bot' := rfl
          map_top' := rfl
          map_compl' := fun x => by
            apply Subtype.ext; apply Subtype.ext
            show a2sub.1 ⊓ x.1ᶜ = a2sub.1 ⊓ (a1 ⊓ x.1ᶜ)
            rw [← inf_assoc, inf_eq_left.mpr a2sub.2]
          map_sSup' := fun S => by
            apply Subtype.ext; apply Subtype.ext
            show sSup (Subtype.val '' S) = sSup (Subtype.val '' (Subtype.val '' ((fun x : (Cone A a2sub.1 ha2_ne).carrier => (⟨⟨x.1, le_trans x.2 a2sub.2⟩, x.2⟩ : (Cone (Cone A a1 ha1) a2sub ha2sub_ne).carrier)) '' S)))
            congr 1; ext y
            constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, le_trans x.2 a2sub.2⟩, ⟨⟨⟨x.1, le_trans x.2 a2sub.2⟩, x.2⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩ }
      invHom :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_bot' := rfl
          map_top' := rfl
          map_compl' := fun x => by
            apply Subtype.ext
            show a2sub.1 ⊓ (a1 ⊓ x.1.1ᶜ) = a2sub.1 ⊓ x.1.1ᶜ
            rw [← inf_assoc, inf_eq_left.mpr a2sub.2]
          map_sSup' := fun S => by
            apply Subtype.ext
            show sSup (Subtype.val '' (Subtype.val '' S)) = sSup (Subtype.val '' ((fun x : (Cone (Cone A a1 ha1) a2sub ha2sub_ne).carrier => (⟨x.1.1, x.2⟩ : (Cone A a2sub.1 ha2_ne).carrier)) '' S))
            congr 1; ext y
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x.1.1, x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩ }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Identify Cone (Cone (Cone B b1) ⟨b2, hb2le⟩) bsub with Cone B bsub.1.1
  let eB : CompleteBoolHom (Cone (Cone (Cone B b1 hb1) ⟨b2, hb2le⟩ hb2_ne) bsub hbsub_ne)
      (Cone B bsub.1.1 hb3_ne) :=
    { toFun := fun x => ⟨x.1.1.1, x.2⟩
      map_bot' := rfl
      map_top' := rfl
      map_compl' := fun x => by
        apply Subtype.ext
        show bsub.1.1 ⊓ (b2 ⊓ (b1 ⊓ x.1.1.1ᶜ)) = bsub.1.1 ⊓ x.1.1.1ᶜ
        rw [← inf_assoc, ← inf_assoc, inf_eq_left.mpr hb3_le, inf_eq_left.mpr (le_trans hb3_le hb2le)]
      map_sSup' := fun S => by
        apply Subtype.ext
        show sSup (Subtype.val '' (Subtype.val '' (Subtype.val '' S))) =
          sSup (Subtype.val '' ((fun x : (Cone (Cone (Cone B b1 hb1) ⟨b2, hb2le⟩ hb2_ne) bsub hbsub_ne).carrier => (⟨x.1.1.1, x.2⟩ : (Cone B bsub.1.1 hb3_ne).carrier)) '' S))
        congr 1; ext y
        constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨⟨x.1.1.1, x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ }
  have heB_inj : Function.Injective eB.toFun := fun x y hxy =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : (Cone B bsub.1.1 hb3_ne).carrier => z.1) hxy)))
  have hgb3_ne : (g.toFun ⟨bsub.1.1, hb3_le⟩).1 ≠ ⊥ := by
    intro h0
    have h1 : g.toFun ⟨bsub.1.1, hb3_le⟩ = ⊥ := Subtype.ext h0
    have h2 : (⟨bsub.1.1, hb3_le⟩ : (Cone B b2 hb2).carrier) = (⊥ : (Cone B b2 hb2).carrier) :=
      hg (h1.trans g.map_bot'.symm)
    exact hb3_ne (congrArg Subtype.val h2)
  let gres := coneRestrictHom g bsub.1.1 hb3_ne hb3_le hgb3_ne
  have hgres_inj := coneRestrictHom_injective g hg bsub.1.1 hb3_ne hb3_le hgb3_ne
  refine ⟨a2sub.1, ha2_ne, le_trans a2sub.2 ha1le, (g.toFun ⟨bsub.1.1, hb3_le⟩).1, hgb3_ne,
    homComp gres (homComp eB (homComp fkill eA.toHom)), ?_⟩
  exact hgres_inj.comp (heB_inj.comp (hfkill.comp (iso_injective eA)))

private lemma rel2_trans (A B C : ForcingAlgebra) (h1 : Rel2 A B) (h2 : Rel2 B C) : Rel2 A C := by
  intro a ha
  rcases h1 a ha with ⟨f, hf⟩
  rcases h2 ⊤ (top_ne_bot_of_fa B) with ⟨g, _⟩
  exact ⟨homComp g f, by simp [homComp, hf, g.map_top']⟩

private lemma rel2_refl_of_homogeneous (P : ForcingAlgebra) (hP : IsHomogeneous P) : Rel2 P P := by
  intro p hp
  rcases hP p hp with ⟨e⟩
  refine ⟨homComp e.toHom (coneProjHom P p hp), ?_⟩
  show e.toHom.toFun ⟨p ⊓ p, inf_le_right⟩ = ⊤
  have h1 : (⟨p ⊓ p, inf_le_right⟩ : (Cone P p hp).carrier) = (⊤ : (Cone P p hp).carrier) := by
    apply Subtype.ext; exact inf_idem _
  rw [h1, e.toHom.map_top']

private lemma rel5_imp_rel3 (Q P : ForcingAlgebra) (h : Rel5 Q P) : Rel3 Q P := by
  intro q hq
  rcases h q hq with ⟨q', hq', hle, p, hp, ⟨e⟩⟩
  exact ⟨q', hq', hle, p, hp, e.toHom, iso_injective e⟩

private lemma rel4_imp_rel1 (Q P : ForcingAlgebra) (h : Rel4 Q P) : Rel1 Q P := by
  rcases h with ⟨f, _⟩; exact ⟨f⟩

private lemma rel4_imp_rel3 (Q P : ForcingAlgebra) (h : Rel4 Q P) : Rel3 Q P := by
  rcases h with ⟨f, hf⟩
  intro q hq
  have hfq : f.toFun q ≠ ⊥ := fun h0 => hq (hf (h0.trans f.map_bot'.symm))
  let fTop := homComp (coneTopIso P).invHom (homComp f (coneTopIso Q).toHom)
  have hfTop_inj : Function.Injective fTop.toFun :=
    (iso_injective (isoSymm (coneTopIso P))).comp (hf.comp (iso_injective (coneTopIso Q)))
  refine ⟨q, hq, le_rfl, (fTop.toFun ⟨q, le_top⟩).1, hfq,
    coneRestrictHom fTop q hq le_top hfq,
    coneRestrictHom_injective fTop hfTop_inj q hq le_top hfq⟩

private lemma rel2_imp_rel1 (Q P : ForcingAlgebra) (h : Rel2 Q P) : Rel1 Q P := by
  rcases h ⊤ (top_ne_bot_of_fa Q) with ⟨f, _⟩; exact ⟨f⟩

private lemma rel2_imp_rel3 (Q P : ForcingAlgebra) (h : Rel2 Q P) : Rel3 Q P := by
  intro q hq
  rcases h q hq with ⟨f, hfq⟩
  exact hom_kill_ker f q (by rw [hfq]; exact top_ne_bot_of_fa P)

/-! ## Section 3: Concrete Forcing Algebras (`BoolAlg`, `ProdAlg`, `PiAlg`, `TreeRO`) -/

/-- The trivial 2-element forcing algebra `2 = Bool`. -/
private noncomputable def BoolAlg : ForcingAlgebra where
  carrier := Bool
  cba :=
    { le := fun a b => a = false ∨ b = true
      lt := fun a b => a = false ∧ b = true
      lt_iff_le_not_ge := fun a b => by cases a <;> cases b <;> simp
      le_refl := fun a => by cases a <;> simp
      le_trans := fun a b c h1 h2 => by cases a <;> cases b <;> cases c <;> simp_all
      le_antisymm := fun a b h1 h2 => by cases a <;> cases b <;> simp_all
      sup := fun a b => a || b
      le_sup_left := fun a b => by cases a <;> cases b <;> simp
      le_sup_right := fun a b => by cases a <;> cases b <;> simp
      sup_le := fun a b c h1 h2 => by cases a <;> cases b <;> cases c <;> simp_all
      inf := fun a b => a && b
      inf_le_left := fun a b => by cases a <;> cases b <;> simp
      inf_le_right := fun a b => by cases a <;> cases b <;> simp
      le_inf := fun a b c h1 h2 => by cases a <;> cases b <;> cases c <;> simp_all
      sSup := fun S => decide (true ∈ S)
      isLUB_sSup := fun S => by
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · cases a
          · exact Or.inl rfl
          · exact Or.inr (by simp [ha])
        · cases b
          · by_cases ht : true ∈ S
            · exfalso
              have := hb ht
              simp at this
            · exact Or.inl (by simp [ht])
          · exact Or.inr rfl
      sInf := fun S => decide (false ∉ S)
      isGLB_sInf := fun S => by
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · cases a
          · exact Or.inl (by simp [ha])
          · exact Or.inr rfl
        · cases b
          · exact Or.inl rfl
          · by_cases hf : false ∈ S
            · exfalso
              have := hb hf
              simp at this
            · exact Or.inr (by simp [hf])
      top := true
      le_top := fun _ => Or.inr rfl
      bot := false
      bot_le := fun _ => Or.inl rfl
      le_sup_inf := fun x y z => by cases x <;> cases y <;> cases z <;> simp
      compl := fun a => !a
      inf_compl_le_bot := fun x => by cases x <;> simp
      top_le_sup_compl := fun x => by cases x <;> simp }
  nontrivial := ⟨⟨false, true, by decide⟩⟩

/-- Every forcing algebra receives a unique injective complete Boolean homomorphism from `2`. -/
private noncomputable def boolToHom (P : ForcingAlgebra) : CompleteBoolHom BoolAlg P where
  toFun := fun b => match b with | true => ⊤ | false => ⊥
  map_bot' := rfl
  map_top' := rfl
  map_compl' := fun b => by
    cases b
    · exact compl_bot.symm
    · exact compl_top.symm
  map_sSup' := fun S => by
    have hsup : (sSup S : BoolAlg.carrier) = decide (true ∈ S) := rfl
    rw [hsup]
    by_cases ht : true ∈ S
    · simp only [ht, decide_true]
      exact le_antisymm (le_sSup ⟨true, ht, rfl⟩) le_top
    · simp only [ht, decide_false]
      apply le_antisymm bot_le
      refine sSup_le fun y hy => ?_
      rcases hy with ⟨b, hb, rfl⟩
      cases b
      · exact le_rfl
      · exact (ht hb).elim

private lemma boolToHom_inj (P : ForcingAlgebra) : Function.Injective (boolToHom P).toFun := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact ((top_ne_bot_of_fa P) h.symm).elim
  · exact ((top_ne_bot_of_fa P) h).elim
  · rfl

/-- Direct product (binary lottery sum) of two forcing algebras. -/
private def ProdAlg (A B : ForcingAlgebra) : ForcingAlgebra where
  carrier := A.carrier × B.carrier
  cba :=
    { le := fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2
      lt := fun x y => (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∧ ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun _ => ⟨le_rfl, le_rfl⟩
      le_trans := fun _ _ _ h1 h2 => ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
      le_antisymm := fun _ _ h1 h2 => Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
      sup := fun x y => (x.1 ⊔ y.1, x.2 ⊔ y.2)
      le_sup_left := fun _ _ => ⟨le_sup_left, le_sup_left⟩
      le_sup_right := fun _ _ => ⟨le_sup_right, le_sup_right⟩
      sup_le := fun _ _ _ h1 h2 => ⟨sup_le h1.1 h2.1, sup_le h1.2 h2.2⟩
      inf := fun x y => (x.1 ⊓ y.1, x.2 ⊓ y.2)
      inf_le_left := fun _ _ => ⟨inf_le_left, inf_le_left⟩
      inf_le_right := fun _ _ => ⟨inf_le_right, inf_le_right⟩
      le_inf := fun _ _ _ h1 h2 => ⟨le_inf h1.1 h2.1, le_inf h1.2 h2.2⟩
      sSup := fun S => (sSup (Prod.fst '' S), sSup (Prod.snd '' S))
      isLUB_sSup := fun S =>
        ⟨fun x hx => ⟨le_sSup ⟨x, hx, rfl⟩, le_sSup ⟨x, hx, rfl⟩⟩,
         fun z hz => ⟨sSup_le fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact (hz hx).1,
                      sSup_le fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact (hz hx).2⟩⟩
      sInf := fun S => (sInf (Prod.fst '' S), sInf (Prod.snd '' S))
      isGLB_sInf := fun S =>
        ⟨fun x hx => ⟨sInf_le ⟨x, hx, rfl⟩, sInf_le ⟨x, hx, rfl⟩⟩,
         fun z hz => ⟨le_sInf fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact (hz hx).1,
                      le_sInf fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact (hz hx).2⟩⟩
      top := (⊤, ⊤)
      le_top := fun _ => ⟨le_top, le_top⟩
      bot := (⊥, ⊥)
      bot_le := fun _ => ⟨bot_le, bot_le⟩
      le_sup_inf := fun _ _ _ => ⟨le_sup_inf, le_sup_inf⟩
      compl := fun x => (x.1ᶜ, x.2ᶜ)
      sdiff := fun x y => (x.1 ⊓ y.1ᶜ, x.2 ⊓ y.2ᶜ)
      himp := fun x y => (y.1 ⊔ x.1ᶜ, y.2 ⊔ x.2ᶜ)
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun _ _ => rfl
      inf_compl_le_bot := fun x =>
        ⟨BooleanAlgebra.inf_compl_le_bot x.1, BooleanAlgebra.inf_compl_le_bot x.2⟩
      top_le_sup_compl := fun x =>
        ⟨BooleanAlgebra.top_le_sup_compl x.1, BooleanAlgebra.top_le_sup_compl x.2⟩ }
  nontrivial := ⟨⟨(⊥, ⊥), (⊤, ⊤), fun h => (top_ne_bot_of_fa A) (congrArg Prod.fst h).symm⟩⟩

private def prodProj1 (A B : ForcingAlgebra) : CompleteBoolHom (ProdAlg A B) A where
  toFun := Prod.fst
  map_bot' := rfl
  map_top' := rfl
  map_compl' := fun _ => rfl
  map_sSup' := fun _ => rfl

private def prodProj2 (A B : ForcingAlgebra) : CompleteBoolHom (ProdAlg A B) B where
  toFun := Prod.snd
  map_bot' := rfl
  map_top' := rfl
  map_compl' := fun _ => rfl
  map_sSup' := fun _ => rfl

/-- Countable direct product (lottery sum) `∏ n : Nat, F n`. -/
private def PiAlg (F : Nat → ForcingAlgebra) : ForcingAlgebra where
  carrier := (n : Nat) → (F n).carrier
  cba :=
    { le := fun x y => ∀ n, x n ≤ y n
      lt := fun x y => (∀ n, x n ≤ y n) ∧ ¬ (∀ n, y n ≤ x n)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun _ _ => le_rfl
      le_trans := fun _ _ _ h1 h2 n => le_trans (h1 n) (h2 n)
      le_antisymm := fun _ _ h1 h2 => funext fun n => le_antisymm (h1 n) (h2 n)
      sup := fun x y n => x n ⊔ y n
      le_sup_left := fun _ _ _ => le_sup_left
      le_sup_right := fun _ _ _ => le_sup_right
      sup_le := fun _ _ _ h1 h2 n => sup_le (h1 n) (h2 n)
      inf := fun x y n => x n ⊓ y n
      inf_le_left := fun _ _ _ => inf_le_left
      inf_le_right := fun _ _ _ => inf_le_right
      le_inf := fun _ _ _ h1 h2 n => le_inf (h1 n) (h2 n)
      sSup := fun S n => sSup ((fun x : (k : Nat) → (F k).carrier => x n) '' S)
      isLUB_sSup := fun S =>
        ⟨fun x hx n => le_sSup ⟨x, hx, rfl⟩,
         fun z hz n => sSup_le fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact hz hx n⟩
      sInf := fun S n => sInf ((fun x : (k : Nat) → (F k).carrier => x n) '' S)
      isGLB_sInf := fun S =>
        ⟨fun x hx n => sInf_le ⟨x, hx, rfl⟩,
         fun z hz n => le_sInf fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact hz hx n⟩
      top := fun _ => ⊤
      le_top := fun _ _ => le_top
      bot := fun _ => ⊥
      bot_le := fun _ _ => bot_le
      le_sup_inf := fun _ _ _ _ => le_sup_inf
      compl := fun x n => (x n)ᶜ
      sdiff := fun x y n => x n ⊓ (y n)ᶜ
      himp := fun x y n => y n ⊔ (x n)ᶜ
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun _ _ => rfl
      inf_compl_le_bot := fun x n => BooleanAlgebra.inf_compl_le_bot (x n)
      top_le_sup_compl := fun x n => BooleanAlgebra.top_le_sup_compl (x n) }
  nontrivial := ⟨⟨fun _ => ⊥, fun _ => ⊤, fun h => (top_ne_bot_of_fa (F 0)) (congrFun h 0).symm⟩⟩

private def piSingle {F : Nat → ForcingAlgebra} (k : Nat) (a : (F k).carrier) :
    (PiAlg F).carrier :=
  fun n => if h : n = k then h ▸ a else ⊥

private lemma piSingle_self {F : Nat → ForcingAlgebra} (k : Nat) (a : (F k).carrier) :
    piSingle k a k = a := by simp [piSingle]

private lemma piSingle_ne {F : Nat → ForcingAlgebra} {k n : Nat} (a : (F k).carrier) (h : n ≠ k) :
    piSingle k a n = ⊥ := by simp [piSingle, h]

private lemma piSingle_ne_bot {F : Nat → ForcingAlgebra} (k : Nat) {a : (F k).carrier}
    (ha : a ≠ ⊥) : piSingle k a ≠ (⊥ : (PiAlg F).carrier) := by
  intro h0
  have := congrFun h0 k
  rw [piSingle_self] at this
  exact ha this

/-- Cone below a single-coordinate element in `PiAlg F` is isomorphic to the cone in `F k`. -/
private def piSingleConeIso {F : Nat → ForcingAlgebra} (k : Nat) (a : (F k).carrier) (ha : a ≠ ⊥) :
    CompleteBoolIso (Cone (PiAlg F) (piSingle k a) (piSingle_ne_bot k ha)) (Cone (F k) a ha) where
  toHom :=
    { toFun := fun x => ⟨x.1 k, by have := x.2 k; rwa [piSingle_self] at this⟩
      map_bot' := rfl
      map_top' := by apply Subtype.ext; exact piSingle_self k a
      map_compl' := fun x => by
        apply Subtype.ext
        show piSingle k a k ⊓ (x.1 k)ᶜ = a ⊓ (x.1 k)ᶜ
        rw [piSingle_self]
      map_sSup' := fun S => by
        apply Subtype.ext
        show sSup ((fun y : (PiAlg F).carrier => y k) '' (Subtype.val '' S)) =
          sSup (Subtype.val '' ((fun x : (Cone (PiAlg F) (piSingle k a) (piSingle_ne_bot k ha)).carrier =>
            (⟨x.1 k, _⟩ : (Cone (F k) a ha).carrier)) '' S))
        congr 1; ext z
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x.1 k, _⟩, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩ }
  invHom :=
    { toFun := fun y => ⟨piSingle k y.1, fun n => by
        by_cases h : n = k
        · subst h; rw [piSingle_self, piSingle_self]; exact y.2
        · rw [piSingle_ne _ h, piSingle_ne _ h]⟩
      map_bot' := by
        apply Subtype.ext; funext n
        by_cases h : n = k
        · subst h; exact piSingle_self n ⊥
        · exact piSingle_ne ⊥ h
      map_top' := rfl
      map_compl' := fun y => by
        apply Subtype.ext; funext n
        by_cases h : n = k
        · subst h
          show piSingle n (a ⊓ y.1ᶜ) n = piSingle n a n ⊓ (piSingle n y.1 n)ᶜ
          rw [piSingle_self, piSingle_self, piSingle_self]
        · show piSingle k (a ⊓ y.1ᶜ) n = piSingle k a n ⊓ (piSingle k y.1 n)ᶜ
          rw [piSingle_ne _ h, piSingle_ne _ h, bot_inf_eq]
      map_sSup' := fun S => by
        apply Subtype.ext; funext n
        by_cases h : n = k
        · subst h
          show piSingle n (sSup (Subtype.val '' S)) n =
            sSup ((fun z : (PiAlg F).carrier => z n) '' (Subtype.val ''
              ((fun y : (Cone (F n) a ha).carrier => (⟨piSingle n y.1, _⟩ : (Cone (PiAlg F) (piSingle n a) (piSingle_ne_bot n ha)).carrier)) '' S)))
          rw [piSingle_self]
          congr 1; ext z
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨piSingle n y.1, ⟨⟨piSingle n y.1, _⟩, ⟨y, hy, rfl⟩, rfl⟩, piSingle_self n y.1⟩
          · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
            exact ⟨y, hy, (piSingle_self n y.1).symm⟩
        · show piSingle k (sSup (Subtype.val '' S)) n =
            sSup ((fun z : (PiAlg F).carrier => z n) '' (Subtype.val ''
              ((fun y : (Cone (F k) a ha).carrier => (⟨piSingle k y.1, _⟩ : (Cone (PiAlg F) (piSingle k a) (piSingle_ne_bot k ha)).carrier)) '' S)))
          rw [piSingle_ne _ h]
          apply le_antisymm bot_le
          refine sSup_le fun z hz => ?_
          rcases hz with ⟨_, ⟨_, ⟨y, _, rfl⟩, rfl⟩, rfl⟩
          show piSingle k y.1 n ≤ ⊥
          rw [piSingle_ne _ h] }
  left_inv := fun x => by
    apply Subtype.ext; funext n
    by_cases h : n = k
    · subst h; exact piSingle_self n (x.1 n)
    · show piSingle k (x.1 k) n = x.1 n
      rw [piSingle_ne _ h]
      have hx := x.2 n
      rw [piSingle_ne _ h] at hx
      exact (le_antisymm hx bot_le).symm
  right_inv := fun y => by
    apply Subtype.ext; exact piSingle_self k y.1

/-- Regular open sets in the tree poset `List α` ordered by extension (`s ≤ t ↔ ∃ w, s = t ++ w`). -/
private def Extends {α : Type} (s t : List α) : Prop := ∃ w : List α, s = t ++ w

private lemma extends_refl {α : Type} (s : List α) : Extends s s := ⟨[], by simp⟩

private lemma extends_trans {α : Type} {a b c : List α} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := by
  rcases h1 with ⟨w1, rfl⟩; rcases h2 with ⟨w2, rfl⟩
  exact ⟨w2 ++ w1, by rw [List.append_assoc]⟩

private def IsRegOpen {α : Type} (U : List α → Prop) : Prop :=
  (∀ s t, U s → Extends t s → U t) ∧
  (∀ s, (∀ s', Extends s' s → ∃ s'', Extends s'' s' ∧ U s'') → U s)

private def RegOpen (α : Type) : Type := { U : List α → Prop // IsRegOpen U }

private lemma regOpen_ext {α : Type} {U V : RegOpen α} (h : ∀ s, U.1 s ↔ V.1 s) : U = V :=
  Subtype.ext (funext fun s => propext (h s))

private def regOpenBot (α : Type) : RegOpen α :=
  ⟨fun _ => False, ⟨fun _ _ h _ => h, fun s h => by rcases h s (extends_refl s) with ⟨_, _, h0⟩; exact h0⟩⟩

private def regOpenTop (α : Type) : RegOpen α :=
  ⟨fun _ => True, ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩⟩

private def regOpenInf {α : Type} (U V : RegOpen α) : RegOpen α :=
  ⟨fun s => U.1 s ∧ V.1 s,
   ⟨fun s t h hts => ⟨U.2.1 s t h.1 hts, V.2.1 s t h.2 hts⟩,
    fun s h =>
      ⟨U.2.2 s fun s' hs' => by rcases h s' hs' with ⟨s'', hs'', hU, _⟩; exact ⟨s'', hs'', hU⟩,
       V.2.2 s fun s' hs' => by rcases h s' hs' with ⟨s'', hs'', _, hV⟩; exact ⟨s'', hs'', hV⟩⟩⟩⟩

private def regOpenCompl {α : Type} (U : RegOpen α) : RegOpen α :=
  ⟨fun s => ∀ s', Extends s' s → ¬ U.1 s',
   ⟨fun s t h hts s' hs' => h s' (extends_trans hs' hts),
    fun s h s' hs' hUs' => by
      rcases h s' hs' with ⟨s'', hs'', hc⟩
      exact hc s'' (extends_refl s'') (U.2.1 s' s'' hUs' hs'')⟩⟩

private def regOpenSSup {α : Type} (S : Set (RegOpen α)) : RegOpen α :=
  ⟨fun s => ∀ s', Extends s' s → ∃ s'', Extends s'' s' ∧ ∃ U ∈ S, U.1 s'',
   ⟨fun s t h hts s' hs' => h s' (extends_trans hs' hts),
    fun s h s' hs' => by
      rcases h s' hs' with ⟨s'', hs'', h2⟩
      rcases h2 s'' (extends_refl s'') with ⟨s''', hs''', U, hUS, hUs'''⟩
      exact ⟨s''', extends_trans hs''' hs'', U, hUS, hUs'''⟩⟩⟩

private def regOpenSInf {α : Type} (S : Set (RegOpen α)) : RegOpen α :=
  ⟨fun s => ∀ U ∈ S, U.1 s,
   ⟨fun s t h hts U hUS => U.2.1 s t (h U hUS) hts,
    fun s h U hUS => U.2.2 s fun s' hs' => by
      rcases h s' hs' with ⟨s'', hs'', h2⟩
      exact ⟨s'', hs'', h2 U hUS⟩⟩⟩

private def regOpenSup {α : Type} (U V : RegOpen α) : RegOpen α :=
  ⟨fun s => ∀ s', Extends s' s → ∃ s'', Extends s'' s' ∧ (U.1 s'' ∨ V.1 s''),
   ⟨fun s t h hts s' hs' => h s' (extends_trans hs' hts),
    fun s h s' hs' => by
      rcases h s' hs' with ⟨s'', hs'', h2⟩
      rcases h2 s'' (extends_refl s'') with ⟨s''', hs''', hUV⟩
      exact ⟨s''', extends_trans hs''' hs'', hUV⟩⟩⟩

/-- The regular open complete Boolean algebra `RO(α^{<ω})`. -/
private def TreeRO (α : Type) : ForcingAlgebra where
  carrier := RegOpen α
  cba :=
    { le := fun U V => ∀ s, U.1 s → V.1 s
      lt := fun U V => (∀ s, U.1 s → V.1 s) ∧ ¬ (∀ s, V.1 s → U.1 s)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun _ _ h => h
      le_trans := fun _ _ _ h1 h2 s hs => h2 s (h1 s hs)
      le_antisymm := fun _ _ h1 h2 => regOpen_ext fun s => ⟨h1 s, h2 s⟩
      sup := regOpenSup
      le_sup_left := fun U _ s hU s' hs' => ⟨s', extends_refl s', Or.inl (U.2.1 s s' hU hs')⟩
      le_sup_right := fun _ V s hV s' hs' => ⟨s', extends_refl s', Or.inr (V.2.1 s s' hV hs')⟩
      sup_le := fun U V W hUW hVW s hUV => W.2.2 s fun s' hs' => by
        rcases hUV s' hs' with ⟨s'', hs'', hU | hV⟩
        · exact ⟨s'', hs'', hUW s'' hU⟩
        · exact ⟨s'', hs'', hVW s'' hV⟩
      inf := regOpenInf
      inf_le_left := fun _ _ _ h => h.1
      inf_le_right := fun _ _ _ h => h.2
      le_inf := fun _ _ _ h1 h2 s hs => ⟨h1 s hs, h2 s hs⟩
      sSup := regOpenSSup
      isLUB_sSup := fun S =>
        ⟨fun U hUS s hUs s' hs' => ⟨s', extends_refl s', U, hUS, U.2.1 s s' hUs hs'⟩,
         fun W hW s hS => W.2.2 s fun s' hs' => by
           rcases hS s' hs' with ⟨s'', hs'', U, hUS, hUs''⟩
           exact ⟨s'', hs'', hW hUS s'' hUs''⟩⟩
      sInf := regOpenSInf
      isGLB_sInf := fun S =>
        ⟨fun U hUS s hs => hs U hUS,
         fun W hW s hWs U hUS => hW hUS s hWs⟩
      top := regOpenTop α
      le_top := fun _ _ _ => trivial
      bot := regOpenBot α
      bot_le := fun _ _ h => h.elim
      le_sup_inf := fun X Y Z s ⟨hXY, hXZ⟩ s' hs' => by
        rcases hXY s' hs' with ⟨s1, hs1, hX | hY⟩
        · exact ⟨s1, hs1, Or.inl hX⟩
        · rcases hXZ s1 (extends_trans hs1 hs') with ⟨s2, hs2, hX2 | hZ2⟩
          · exact ⟨s2, extends_trans hs2 hs1, Or.inl hX2⟩
          · exact ⟨s2, extends_trans hs2 hs1, Or.inr ⟨Y.2.1 s1 s2 hY hs2, hZ2⟩⟩
      compl := regOpenCompl
      inf_compl_le_bot := fun U s ⟨hU, hc⟩ => hc s (extends_refl s) hU
      top_le_sup_compl := fun U s _ s' hs' => by
        by_cases h : ∃ s'', Extends s'' s' ∧ U.1 s''
        · rcases h with ⟨s'', hs'', hUs''⟩
          exact ⟨s'', hs'', Or.inl hUs''⟩
        · refine ⟨s', extends_refl s', Or.inr fun t ht hUt => h ⟨t, ht, hUt⟩⟩ }
  nontrivial := ⟨⟨regOpenBot α, regOpenTop α, fun h => by
    have h1 : (regOpenBot α).1 [] = (regOpenTop α).1 [] := congrFun (congrArg Subtype.val h) []
    exact h1.mpr trivial⟩⟩

private lemma extends_or_extends_of_common {α : Type} {a b c : List α}
    (h1 : Extends c a) (h2 : Extends c b) : Extends a b ∨ Extends b a := by
  induction a generalizing b c with
  | nil => exact Or.inr ⟨b, by simp⟩
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inl ⟨x :: xs, by simp⟩
    | cons y ys =>
      rcases h1 with ⟨w1, hw1⟩
      rcases h2 with ⟨w2, hw2⟩
      have heq : (x :: xs) ++ w1 = (y :: ys) ++ w2 := hw1.symm.trans hw2
      injection heq with hxy htail
      subst hxy
      rcases ih (b := ys) (c := xs ++ w1) ⟨w1, rfl⟩ ⟨w2, htail⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨w, congrArg (List.cons x) hw⟩
      · exact Or.inr ⟨w, congrArg (List.cons x) hw⟩

/-- Basic open cone `O_t = {s | s extends t}` in `TreeRO α` (regular open when `|α| ≥ 2`). -/
private def basicOpen {α : Type} (h2 : ∃ a b : α, a ≠ b) (t : List α) : (TreeRO α).carrier :=
  ⟨fun s => Extends s t,
   ⟨fun _ _ h1 h2' => extends_trans h2' h1,
    fun s h => by
      rcases h2 with ⟨a, b, hab⟩
      by_cases hst : Extends s t
      · exact hst
      · exfalso
        have hinc : ∃ c : α, ¬ Extends (s ++ [c]) t ∧ ¬ Extends t (s ++ [c]) := by
          by_cases hts : Extends t s
          · rcases hts with ⟨w, hw⟩
            cases w with
            | nil =>
              have : s = t := by simp at hw; exact hw.symm
              exact (hst ⟨[], by simp [this]⟩).elim
            | cons d ws =>
              by_cases hda : d = a
              · refine ⟨b, ?_, ?_⟩
                · rintro ⟨u, hu⟩
                  rw [hw] at hu
                  have := List.append_cancel_left (by simpa [List.append_assoc] using hu : s ++ [b] = s ++ (d :: (ws ++ u)))
                  injection this with hbd
                  exact hab (hda ▸ hbd.symm)
                · rintro ⟨u, hu⟩
                  rw [hw] at hu
                  have := List.append_cancel_left (by simpa [List.append_assoc] using hu : s ++ (d :: ws) = s ++ (b :: u))
                  injection this with hdb
                  exact hab (hda ▸ hdb)
              · refine ⟨a, ?_, ?_⟩
                · rintro ⟨u, hu⟩
                  rw [hw] at hu
                  have := List.append_cancel_left (by simpa [List.append_assoc] using hu : s ++ [a] = s ++ (d :: (ws ++ u)))
                  injection this with had
                  exact hda had.symm
                · rintro ⟨u, hu⟩
                  rw [hw] at hu
                  have := List.append_cancel_left (by simpa [List.append_assoc] using hu : s ++ (d :: ws) = s ++ (a :: u))
                  injection this with hda'
                  exact hda hda'
          · refine ⟨a, ?_, ?_⟩
            · intro h1
              rcases extends_or_extends_of_common (c := s ++ [a]) ⟨[a], rfl⟩ h1 with hst' | hts'
              · exact hst hst'
              · exact hts hts'
            · rintro ⟨u, hu⟩
              exact hts ⟨a :: u, by simpa [List.append_assoc] using hu⟩
        rcases hinc with ⟨c, h1, h2'⟩
        rcases h (s ++ [c]) ⟨[c], rfl⟩ with ⟨s'', hs'', hs''t⟩
        rcases extends_or_extends_of_common hs'' hs''t with h' | h'
        · exact h1 h'
        · exact h2' h'⟩⟩

private lemma basicOpen_disjoint {α : Type} (h2 : ∃ a b : α, a ≠ b) (s : List α)
    {a b : α} (hab : a ≠ b) :
    basicOpen h2 (s ++ [a]) ⊓ basicOpen h2 (s ++ [b]) = (⊥ : (TreeRO α).carrier) := by
  apply regOpen_ext
  intro t
  constructor
  · rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    have heq : s ++ (a :: w1) = s ++ (b :: w2) := by
      simpa [List.append_assoc] using hw1.symm.trans hw2
    have hcons := List.append_cancel_left heq
    injection hcons with h'
    exact hab h'
  · intro h; exact h.elim

private lemma treeRO_nonempty_of_ne_bot {α : Type} {U : (TreeRO α).carrier} (hU : U ≠ ⊥) :
    ∃ s : List α, U.1 s := by
  by_contra hall
  apply hU
  apply regOpen_ext
  intro s
  exact ⟨fun h => hall ⟨s, h⟩, fun h => h.elim⟩

/-- `TreeRO α` is atomless when `|α| ≥ 2`: no complete Boolean homomorphism `TreeRO α → BoolAlg`. -/
private lemma no_hom_treeRO_bool {α : Type} (h2 : ∃ a b : α, a ≠ b)
    (f : CompleteBoolHom (TreeRO α) BoolAlg) : False := by
  rcases h2 with ⟨a, b, hab⟩
  -- For every U with f U = true, U can be split into two disjoint pieces, impossible?
  -- Even simpler: let S = {U | f U = false}; since f preserves sSup, f (sSup S) = false,
  -- so (sSup S)ᶜ ≠ ⊥, hence contains some s; split below s into s++[a] and s++[b]!
  let S : Set (TreeRO α).carrier := {U | f.toFun U = false}
  let k : (TreeRO α).carrier := sSup S
  have hfk : f.toFun k = false := by
    rw [f.map_sSup']
    show decide (true ∈ f.toFun '' S) = false
    simp only [decide_eq_false_iff_not]
    rintro ⟨U, hU, hUt⟩
    have : (false : Bool) = true := hU.symm.trans hUt
    exact Bool.false_ne_true this
  have hkc_ne : kᶜ ≠ ⊥ := by
    intro h0
    have h1 : f.toFun kᶜ = false := by rw [h0]; exact f.map_bot'
    rw [f.map_compl', hfk] at h1
    exact Bool.false_ne_true h1.symm
  rcases treeRO_nonempty_of_ne_bot hkc_ne with ⟨s, hs⟩
  let Ua := basicOpen ⟨a, b, hab⟩ (s ++ [a]) ⊓ kᶜ
  let Ub := basicOpen ⟨a, b, hab⟩ (s ++ [b]) ⊓ kᶜ
  have hUa_ne : Ua ≠ ⊥ := fun h0 => by
    have := congrFun (congrArg Subtype.val h0) (s ++ [a])
    exact this.mp ⟨extends_refl _, kᶜ.2.1 s (s ++ [a]) hs ⟨[a], rfl⟩⟩
  have hUb_ne : Ub ≠ ⊥ := fun h0 => by
    have := congrFun (congrArg Subtype.val h0) (s ++ [b])
    exact this.mp ⟨extends_refl _, kᶜ.2.1 s (s ++ [b]) hs ⟨[b], rfl⟩⟩
  have hUa_true : f.toFun Ua = true := by
    cases h : f.toFun Ua
    · exfalso
      have h1 : Ua ≤ k := le_sSup h
      have h2' : Ua ≤ kᶜ := inf_le_right
      exact hUa_ne (le_antisymm (le_trans (le_inf h1 h2') inf_compl_eq_bot.le) bot_le)
    · rfl
  have hUb_true : f.toFun Ub = true := by
    cases h : f.toFun Ub
    · exfalso
      have h1 : Ub ≤ k := le_sSup h
      have h2' : Ub ≤ kᶜ := inf_le_right
      exact hUb_ne (le_antisymm (le_trans (le_inf h1 h2') inf_compl_eq_bot.le) bot_le)
    · rfl
  have hdisj : Ua ⊓ Ub = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      Ua ⊓ Ub ≤ basicOpen ⟨a, b, hab⟩ (s ++ [a]) ⊓ basicOpen ⟨a, b, hab⟩ (s ++ [b]) :=
        inf_le_inf inf_le_left inf_le_left
      _ = ⊥ := basicOpen_disjoint ⟨a, b, hab⟩ s hab
  have hbot : f.toFun (Ua ⊓ Ub) = false := by rw [hdisj]; exact f.map_bot'
  rw [hom_map_inf, hUa_true, hUb_true] at hbot
  exact Bool.false_ne_true hbot.symm

private lemma no_cone_hom_treeRO_bool {α : Type} (h2 : ∃ a b : α, a ≠ b)
    (U : (TreeRO α).carrier) (hU : U ≠ ⊥) (f : CompleteBoolHom (Cone (TreeRO α) U hU) BoolAlg) :
    False :=
  no_hom_treeRO_bool h2 (homComp f (coneProjHom (TreeRO α) U hU))

/-- Every surjection `π : β → α` induces an injective complete Boolean homomorphism
`TreeRO α ↪ TreeRO β` via preimage along `List.map π`. -/
private lemma list_map_lift {α β : Type} {π : β → α} (hπ : Function.Surjective π)
    (s : List β) (u : List α) (hu : Extends u (s.map π)) :
    ∃ t : List β, Extends t s ∧ t.map π = u := by
  rcases hu with ⟨w, rfl⟩
  have hlift : ∀ l : List α, ∃ l' : List β, l'.map π = l := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a ls ih =>
      rcases hπ a with ⟨b, rfl⟩
      rcases ih with ⟨ls', rfl⟩
      exact ⟨b :: ls', rfl⟩
  rcases hlift w with ⟨w', rfl⟩
  exact ⟨s ++ w', ⟨w', rfl⟩, by simp⟩

private def treeROEmbedOfSurj {α β : Type} (π : β → α) (hπ : Function.Surjective π) :
    CompleteBoolHom (TreeRO α) (TreeRO β) where
  toFun := fun U =>
    ⟨fun s => U.1 (s.map π),
     ⟨fun s t h hts => by
        rcases hts with ⟨w, rfl⟩
        exact U.2.1 (s.map π) ((s ++ w).map π) h ⟨w.map π, by simp⟩,
      fun s h => U.2.2 (s.map π) fun u hu => by
        rcases list_map_lift hπ s u hu with ⟨s', hs', rfl⟩
        rcases h s' hs' with ⟨s'', ⟨w, rfl⟩, hUs''⟩
        exact ⟨(s' ++ w).map π, ⟨w.map π, by simp⟩, hUs''⟩⟩⟩
  map_bot' := by apply regOpen_ext; intro _; exact Iff.rfl
  map_top' := by apply regOpen_ext; intro _; exact Iff.rfl
  map_compl' := fun U => by
    apply regOpen_ext; intro s
    constructor
    · intro h s' hs' hU
      rcases hs' with ⟨w, rfl⟩
      exact h ((s ++ w).map π) ⟨w.map π, by simp⟩ hU
    · intro h u hu hUu
      rcases list_map_lift hπ s u hu with ⟨s', hs', rfl⟩
      exact h s' hs' hUu
  map_sSup' := fun S => by
    apply regOpen_ext; intro s
    constructor
    · intro h s' hs'
      rcases hs' with ⟨w, rfl⟩
      rcases h ((s ++ w).map π) ⟨w.map π, by simp⟩ with ⟨u, hu, U, hUS, hUu⟩
      rcases list_map_lift hπ (s ++ w) u hu with ⟨s'', hs'', rfl⟩
      exact ⟨s'', hs'', ⟨fun t => U.1 (t.map π), _⟩, ⟨U, hUS, rfl⟩, hUu⟩
    · intro h u hu
      rcases list_map_lift hπ s u hu with ⟨s', hs', rfl⟩
      rcases h s' hs' with ⟨s'', ⟨w, rfl⟩, _, ⟨U, hUS, rfl⟩, hUs''⟩
      exact ⟨(s' ++ w).map π, ⟨w.map π, by simp⟩, U, hUS, hUs''⟩

private lemma treeROEmbedOfSurj_inj {α β : Type} (π : β → α) (hπ : Function.Surjective π) :
    Function.Injective (treeROEmbedOfSurj π hπ).toFun := by
  intro U V hUV
  apply regOpen_ext; intro u
  have hlift : ∃ s : List β, s.map π = u := by
    rcases list_map_lift hπ [] u ⟨u, rfl⟩ with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  rcases hlift with ⟨s, rfl⟩
  have := congrFun (congrArg Subtype.val hUV) s
  exact iff_of_eq this

/-- Exact cellularity lower bound: any nonzero cone of `TreeRO α` has an `α`-indexed antichain. -/
private lemma treeRO_cone_antichain_lower {α : Type} (h2 : ∃ a b : α, a ≠ b)
    (U : (TreeRO α).carrier) (hU : U ≠ ⊥) :
    ∃ f : α → (Cone (TreeRO α) U hU).carrier,
      (∀ a, f a ≠ ⊥) ∧ (∀ a b, a ≠ b → f a ⊓ f b = ⊥) := by
  rcases treeRO_nonempty_of_ne_bot hU with ⟨s, hs⟩
  refine ⟨fun a => ⟨basicOpen h2 (s ++ [a]) ⊓ U, inf_le_right⟩, ?_, ?_⟩
  · intro a h0
    have h1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h0)) (s ++ [a])
    exact h1.mp ⟨extends_refl _, U.2.1 s (s ++ [a]) hs ⟨[a], rfl⟩⟩
  · intro a b hab
    apply Subtype.ext
    apply le_antisymm _ bot_le
    calc
      (basicOpen h2 (s ++ [a]) ⊓ U) ⊓ (basicOpen h2 (s ++ [b]) ⊓ U)
          ≤ basicOpen h2 (s ++ [a]) ⊓ basicOpen h2 (s ++ [b]) :=
        inf_le_inf inf_le_left inf_le_left
      _ = ⊥ := basicOpen_disjoint h2 s hab

/-- Exact cellularity upper bound: any antichain in a cone of `TreeRO α` injects into `List α`. -/
private lemma treeRO_cone_antichain_upper {α ι : Type}
    (U : (TreeRO α).carrier) (hU : U ≠ ⊥)
    (f : ι → (Cone (TreeRO α) U hU).carrier)
    (hne : ∀ i, f i ≠ ⊥) (hdisj : ∀ i j, i ≠ j → f i ⊓ f j = ⊥) :
    ∃ g : ι → List α, Function.Injective g := by
  have hex : ∀ i, ∃ s : List α, (f i).1.1 s := fun i =>
    treeRO_nonempty_of_ne_bot (fun h0 => hne i (Subtype.ext h0))
  refine ⟨fun i => Classical.choose (hex i), ?_⟩
  intro i j hij
  by_contra hne_ij
  have hi := Classical.choose_spec (hex i)
  have hj := Classical.choose_spec (hex j)
  dsimp only at hij
  rw [hij] at hi
  have hd := congrFun (congrArg Subtype.val (congrArg Subtype.val (hdisj i j hne_ij)))
    (Classical.choose (hex j))
  exact hd.mp ⟨hi, hj⟩

/-! ## Section 4: Cantor Hierarchy & Counterexamples -/

/-- Strict Cantor hierarchy `Base 0 = Nat`, `Base (n + 1) = Base n × (List (Base n) → Prop)`. -/
private def Base : Nat → Type
  | 0 => Nat
  | n + 1 => Base n × (List (Base n) → Prop)

private def basePt : (n : Nat) → Base n
  | 0 => (0 : Nat)
  | n + 1 => (basePt n, fun _ => False)

private lemma base_nontrivial : ∀ n : Nat, ∃ a b : Base n, a ≠ b
  | 0 => ⟨(0 : Nat), (1 : Nat), Nat.zero_ne_one⟩
  | n + 1 =>
    ⟨(basePt n, fun _ => False), (basePt n, fun _ => True), fun h => by
      have h1 := congrFun (congrArg Prod.snd h) []
      exact h1.mpr trivial⟩

private lemma base_step_surj (n : Nat) : Function.Surjective (Prod.fst : Base (n + 1) → Base n) :=
  fun x => ⟨(x, fun _ => False), rfl⟩

private lemma base_surj : ∀ {m n : Nat}, m ≤ n → ∃ π : Base n → Base m, Function.Surjective π
  | m, n, hle => by
    induction hle with
    | refl => exact ⟨id, Function.surjective_id⟩
    | @step k _ ih =>
      rcases ih with ⟨π, hπ⟩
      exact ⟨π ∘ Prod.fst, hπ.comp (base_step_surj k)⟩

/-- Cantor diagonal obstruction: no injection `Base n ↪ List (Base m)` when `m < n`. -/
private lemma no_inj_base_list {m n : Nat} (h : m < n) :
    ¬ ∃ g : Base n → List (Base m), Function.Injective g := by
  rintro ⟨g, hg⟩
  -- Construct a left inverse (hence surjection) hinv : List (Base m) → Base n
  let hinv : List (Base m) → Base n := fun l =>
    if hex : ∃ x : Base n, g x = l then Classical.choose hex else basePt n
  have hhinv_surj : Function.Surjective hinv := fun x => by
    refine ⟨g x, ?_⟩
    have hex : ∃ y : Base n, g y = g x := ⟨x, rfl⟩
    simp only [hinv, dif_pos hex]
    exact hg (Classical.choose_spec hex)
  rcases base_surj (Nat.succ_le_of_lt h) with ⟨π, hπ⟩
  let F : List (Base m) → (List (Base m) → Prop) := fun l => (π (hinv l)).2
  have hF_surj : Function.Surjective F := fun P => by
    rcases hπ (basePt m, P) with ⟨x, hx⟩
    rcases hhinv_surj x with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    show (π (hinv l)).2 = P
    rw [hl, hx]
  -- Cantor diagonal
  let diag : List (Base m) → Prop := fun l => ¬ F l l
  rcases hF_surj diag with ⟨l0, hl0⟩
  have hself : F l0 l0 ↔ ¬ F l0 l0 := by
    have := congrFun hl0 l0
    exact iff_of_eq this
  exact (iff_not_self (a := F l0 l0)) hself

/-- No nonzero cone of `TreeRO (Base m)` is completely isomorphic to a nonzero cone of
`TreeRO (Base n)` when `m ≠ n`. -/
private lemma no_iso_treeRO_cones {m n : Nat} (hne : m ≠ n)
    (U : (TreeRO (Base m)).carrier) (hU : U ≠ ⊥)
    (V : (TreeRO (Base n)).carrier) (hV : V ≠ ⊥) :
    ¬ Nonempty (CompleteBoolIso (Cone (TreeRO (Base m)) U hU) (Cone (TreeRO (Base n)) V hV)) := by
  rintro ⟨e⟩
  have hlt_contra : ∀ {a b : Nat}, a < b →
      ∀ (X : (TreeRO (Base a)).carrier) (hX : X ≠ ⊥)
        (Y : (TreeRO (Base b)).carrier) (hY : Y ≠ ⊥),
      CompleteBoolIso (Cone (TreeRO (Base b)) Y hY) (Cone (TreeRO (Base a)) X hX) → False := by
    intro a b hab X hX Y hY iso
    rcases treeRO_cone_antichain_lower (base_nontrivial b) Y hY with ⟨f, hfne, hfdisj⟩
    let f' : Base b → (Cone (TreeRO (Base a)) X hX).carrier := fun x => iso.toHom.toFun (f x)
    have hf'ne : ∀ x, f' x ≠ ⊥ := fun x h0 =>
      hfne x (iso_injective iso (h0.trans iso.toHom.map_bot'.symm))
    have hf'disj : ∀ x y, x ≠ y → f' x ⊓ f' y = ⊥ := fun x y hxy => by
      show iso.toHom.toFun (f x) ⊓ iso.toHom.toFun (f y) = ⊥
      rw [← hom_map_inf, hfdisj x y hxy, iso.toHom.map_bot']
    rcases treeRO_cone_antichain_upper X hX f' hf'ne hf'disj with ⟨g, hg⟩
    exact no_inj_base_list hab ⟨g, hg⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra hlt U hU V hV (isoSymm e)
  · exact hlt_contra hgt V hV U hU e

/-- The lottery-sum counterexample pair:
- `P_even = ∏ n : Nat, TreeRO (Base (2 * n))`
- `Q_odd  = TreeRO (Base 0) × ∏ n : Nat, TreeRO (Base (2 * n + 1))`
They satisfy `Rel4 P_even Q_odd` and `Rel4 Q_odd P_even`, yet `¬ Rel5 Q_odd P_even`. -/
private abbrev P_even : ForcingAlgebra := PiAlg (fun n => TreeRO (Base (2 * n)))
private abbrev Q_odd : ForcingAlgebra :=
  ProdAlg (TreeRO (Base 0)) (PiAlg (fun n => TreeRO (Base (2 * n + 1))))

private lemma rel4_P_even_Q_odd : Rel4 P_even Q_odd := by
  have hstep : ∀ n : Nat, ∃ π : Base (2 * n + 1) → Base (2 * n), Function.Surjective π :=
    fun n => base_surj (by omega)
  let emb : (n : Nat) → CompleteBoolHom (TreeRO (Base (2 * n))) (TreeRO (Base (2 * n + 1))) :=
    fun n => treeROEmbedOfSurj (Classical.choose (hstep n)) (Classical.choose_spec (hstep n))
  have hemb_inj : ∀ n, Function.Injective (emb n).toFun :=
    fun n => treeROEmbedOfSurj_inj (Classical.choose (hstep n)) (Classical.choose_spec (hstep n))
  let F : CompleteBoolHom P_even Q_odd :=
    { toFun := fun x => (x 0, fun n => (emb n).toFun (x n))
      map_bot' := by
        apply Prod.ext rfl
        funext n; exact (emb n).map_bot'
      map_top' := by
        apply Prod.ext rfl
        funext n; exact (emb n).map_top'
      map_compl' := fun x => by
        apply Prod.ext
        · rfl
        · funext n; exact (emb n).map_compl' (x n)
      map_sSup' := fun S => by
        apply Prod.ext
        · show sSup ((fun x : P_even.carrier => x 0) '' S) =
            sSup (Prod.fst '' ((fun x : P_even.carrier => (x 0, fun n => (emb n).toFun (x n))) '' S))
          congr 1; ext z
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨(x 0, fun n => (emb n).toFun (x n)), ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · funext n
          show (emb n).toFun (sSup ((fun x : P_even.carrier => x n) '' S)) =
            sSup ((fun y : (PiAlg (fun k => TreeRO (Base (2 * k + 1)))).carrier => y n) ''
              (Prod.snd '' ((fun x : P_even.carrier => (x 0, fun k => (emb k).toFun (x k))) '' S)))
          rw [(emb n).map_sSup']
          congr 1; ext z
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨fun k => (emb k).toFun (x k), ⟨(x 0, fun k => (emb k).toFun (x k)), ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            exact ⟨x n, ⟨x, hx, rfl⟩, rfl⟩ }
  refine ⟨F, fun x y hxy => ?_⟩
  funext n
  have hn := congrFun (congrArg Prod.snd hxy) n
  exact hemb_inj n hn

private lemma rel4_Q_odd_P_even : Rel4 Q_odd P_even := by
  have hstep : ∀ n : Nat, ∃ π : Base (2 * (n + 1)) → Base (2 * n + 1), Function.Surjective π :=
    fun n => base_surj (by omega)
  let emb : (n : Nat) → CompleteBoolHom (TreeRO (Base (2 * n + 1))) (TreeRO (Base (2 * (n + 1)))) :=
    fun n => treeROEmbedOfSurj (Classical.choose (hstep n)) (Classical.choose_spec (hstep n))
  have hemb_inj : ∀ n, Function.Injective (emb n).toFun :=
    fun n => treeROEmbedOfSurj_inj (Classical.choose (hstep n)) (Classical.choose_spec (hstep n))
  let F : CompleteBoolHom Q_odd P_even :=
    { toFun := fun x n => match n with
        | 0 => x.1
        | k + 1 => (emb k).toFun (x.2 k)
      map_bot' := by
        funext n; cases n with
        | zero => rfl
        | succ k => exact (emb k).map_bot'
      map_top' := by
        funext n; cases n with
        | zero => rfl
        | succ k => exact (emb k).map_top'
      map_compl' := fun x => by
        funext n; cases n with
        | zero => rfl
        | succ k => exact (emb k).map_compl' (x.2 k)
      map_sSup' := fun S => by
        funext n; cases n with
        | zero =>
          show sSup (Prod.fst '' S) = sSup ((fun y : P_even.carrier => y 0) '' ((fun x : Q_odd.carrier => fun m => match m with | 0 => x.1 | k + 1 => (emb k).toFun (x.2 k)) '' S))
          congr 1; ext z
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        | succ k =>
          show (emb k).toFun (sSup ((fun y : (PiAlg (fun j => TreeRO (Base (2 * j + 1)))).carrier => y k) '' (Prod.snd '' S))) =
            sSup ((fun y : P_even.carrier => y (k + 1)) '' ((fun x : Q_odd.carrier => fun m => match m with | 0 => x.1 | j + 1 => (emb j).toFun (x.2 j)) '' S))
          rw [(emb k).map_sSup']
          congr 1; ext z
          constructor
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.2 k, ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ }
  refine ⟨F, fun x y hxy => ?_⟩
  apply Prod.ext
  · exact congrFun hxy 0
  · funext k
    exact hemb_inj k (congrFun hxy (k + 1))

private lemma not_rel5_Q_odd_P_even : ¬ Rel5 Q_odd P_even := by
  intro h5
  -- Look at the single coordinate n = 0 of the second factor of Q_odd, which is TreeRO (Base 1)
  let q0 : Q_odd.carrier := (⊥, piSingle (F := fun n => TreeRO (Base (2 * n + 1))) 0 ⊤)
  have hq0_ne : q0 ≠ (⊥ : Q_odd.carrier) := fun h0 =>
    piSingle_ne_bot (F := fun n => TreeRO (Base (2 * n + 1))) 0 (top_ne_bot_of_fa _) (congrArg Prod.snd h0)
  rcases h5 q0 hq0_ne with ⟨q', hq', hq'le, p, hp, ⟨e⟩⟩
  -- Pick a coordinate k where p k ≠ ⊥
  have hexk : ∃ k : Nat, p k ≠ ⊥ := by
    by_contra hall
    apply hp; funext k
    by_contra hk; exact hall ⟨k, hk⟩
  rcases hexk with ⟨k, hpk⟩
  let p1 : P_even.carrier := piSingle (F := fun n => TreeRO (Base (2 * n))) k (p k)
  have hp1_ne : p1 ≠ (⊥ : P_even.carrier) := piSingle_ne_bot k hpk
  have hp1_le : p1 ≤ p := fun n => by
    show piSingle (F := fun m => TreeRO (Base (2 * m))) k (p k) n ≤ p n
    by_cases h : n = k
    · subst h; rw [piSingle_self]
    · rw [piSingle_ne _ h]; exact bot_le
  -- Restrict e⁻¹ from Cone P_even p to Cone P_even p1
  rcases coneRestrictIso (isoSymm e) p1 hp1_ne hp1_le with ⟨q1, hq1, hq1le, ⟨e1⟩⟩
  -- Cone P_even p1 ≃ Cone (TreeRO (Base (2 * k))) (p k)
  let eP := piSingleConeIso (F := fun n => TreeRO (Base (2 * n))) k (p k) hpk
  -- q1 ≤ q' ≤ q0, so q1 = (⊥, piSingle 0 u) for some nonzero u : TreeRO (Base 1)
  have hq1_le0 : q1 ≤ q0 := le_trans hq1le hq'le
  have hq1_fst : q1.1 = ⊥ := le_antisymm hq1_le0.1 bot_le
  have hq1_snd_ne : q1.2 0 ≠ ⊥ := by
    intro h0
    apply hq1
    apply Prod.ext hq1_fst
    funext n
    by_cases hn : n = 0
    · subst hn; exact h0
    · have hle : q1.2 n ≤ piSingle (F := fun m => TreeRO (Base (2 * m + 1))) 0 ⊤ n := hq1_le0.2 n
      rw [piSingle_ne _ hn] at hle
      exact le_antisymm hle bot_le
  have hq1_eq : q1 = (⊥, piSingle (F := fun n => TreeRO (Base (2 * n + 1))) 0 (q1.2 0)) := by
    apply Prod.ext hq1_fst
    funext n
    show q1.2 n = piSingle (F := fun m => TreeRO (Base (2 * m + 1))) 0 (q1.2 0) n
    by_cases hn : n = 0
    · subst hn; exact (piSingle_self (F := fun m => TreeRO (Base (2 * m + 1))) 0 (q1.2 0)).symm
    · rw [piSingle_ne _ hn]
      have hle : q1.2 n ≤ piSingle (F := fun m => TreeRO (Base (2 * m + 1))) 0 ⊤ n := hq1_le0.2 n
      rw [piSingle_ne _ hn] at hle
      exact le_antisymm hle bot_le
  -- Build iso: Cone Q_odd q1 ≃ Cone (TreeRO (Base 1)) (q1.2 0)
  have hq1_snd_pi_ne : piSingle (F := fun n => TreeRO (Base (2 * n + 1))) 0 (q1.2 0) ≠ ⊥ :=
    piSingle_ne_bot 0 hq1_snd_ne
  let eQ : CompleteBoolIso (Cone Q_odd q1 hq1) (Cone (TreeRO (Base 1)) (q1.2 0) hq1_snd_ne) :=
    { toHom :=
        { toFun := fun x => ⟨x.1.2 0, x.2.2 0⟩
          map_bot' := rfl
          map_top' := rfl
          map_compl' := fun _ => rfl
          map_sSup' := fun S => by
            apply Subtype.ext
            show sSup ((fun y : (PiAlg (fun n => TreeRO (Base (2 * n + 1)))).carrier => y 0) ''
                (Prod.snd '' (Subtype.val '' S))) =
              sSup (Subtype.val '' ((fun x : (Cone Q_odd q1 hq1).carrier => (⟨x.1.2 0, x.2.2 0⟩ : (Cone (TreeRO (Base 1)) (q1.2 0) hq1_snd_ne).carrier)) '' S))
            congr 1; ext z
            constructor
            · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨⟨x.1.2 0, x.2.2 0⟩, ⟨x, hx, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1.2, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ }
      invHom :=
        { toFun := fun u => ⟨(⊥, piSingle (F := fun n => TreeRO (Base (2 * n + 1))) 0 u.1), by
            refine ⟨bot_le, fun n => ?_⟩
            show piSingle (F := fun m => TreeRO (Base (2 * m + 1))) 0 u.1 n ≤ q1.2 n
            by_cases hn : n = 0
            · subst hn; rw [piSingle_self]; exact u.2
            · rw [piSingle_ne _ hn]; exact bot_le⟩
          map_bot' := by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · funext n
              let Fodd : Nat → ForcingAlgebra := fun j => TreeRO (Base (2 * j + 1))
              show piSingle (F := Fodd) 0 ⊥ n = ⊥
              by_cases hn : n = 0
              · subst hn; exact piSingle_self (F := Fodd) 0 ⊥
              · exact piSingle_ne (F := Fodd) ⊥ hn
          map_top' := by apply Subtype.ext; exact hq1_eq.symm
          map_compl' := fun u => by
            apply Subtype.ext; apply Prod.ext
            · show (⊥ : (TreeRO (Base 0)).carrier) = q1.1 ⊓ ⊥ᶜ
              rw [hq1_fst, bot_inf_eq]
            · funext n
              let Fodd : Nat → ForcingAlgebra := fun j => TreeRO (Base (2 * j + 1))
              by_cases hn : n = 0
              · subst hn
                show piSingle (F := Fodd) 0 (q1.2 0 ⊓ u.1ᶜ) 0 = q1.2 0 ⊓ (piSingle (F := Fodd) 0 u.1 0)ᶜ
                rw [piSingle_self, piSingle_self]
              · show piSingle (F := Fodd) 0 (q1.2 0 ⊓ u.1ᶜ) n = q1.2 n ⊓ (piSingle (F := Fodd) 0 u.1 n)ᶜ
                have hq1n : q1.2 n = ⊥ := by
                  have hle : q1.2 n ≤ piSingle (F := Fodd) 0 ⊤ n := hq1_le0.2 n
                  rw [piSingle_ne _ hn] at hle
                  exact le_antisymm hle bot_le
                rw [piSingle_ne _ hn, hq1n, bot_inf_eq]
          map_sSup' := fun S => by
            let Fodd : Nat → ForcingAlgebra := fun j => TreeRO (Base (2 * j + 1))
            apply Subtype.ext; apply Prod.ext
            · show (⊥ : (TreeRO (Base 0)).carrier) = sSup (Prod.fst '' (Subtype.val '' _))
              apply le_antisymm bot_le
              refine sSup_le fun z hz => ?_
              rcases hz with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
              exact le_rfl
            · funext n
              by_cases hn : n = 0
              · subst hn
                show piSingle (F := Fodd) 0 (sSup ((fun u : (Cone (TreeRO (Base 1)) (q1.2 0) hq1_snd_ne).carrier => u.1) '' S)) 0 =
                  sSup ((fun y : (PiAlg Fodd).carrier => y 0) '' (Prod.snd '' (Subtype.val '' _)))
                rw [piSingle_self]
                congr 1; ext z
                constructor
                · rintro ⟨u, hu, rfl⟩
                  exact ⟨piSingle (F := Fodd) 0 u.1, ⟨(⊥, piSingle (F := Fodd) 0 u.1), ⟨⟨(⊥, piSingle (F := Fodd) 0 u.1), _⟩, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, piSingle_self (F := Fodd) 0 u.1⟩
                · rintro ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                  exact ⟨u, hu, (piSingle_self (F := Fodd) 0 u.1).symm⟩
              · show piSingle (F := Fodd) 0 (sSup ((fun u : (Cone (TreeRO (Base 1)) (q1.2 0) hq1_snd_ne).carrier => u.1) '' S)) n =
                  sSup ((fun y : (PiAlg Fodd).carrier => y n) '' (Prod.snd '' (Subtype.val '' _)))
                rw [piSingle_ne _ hn]
                apply le_antisymm bot_le
                refine sSup_le fun z hz => ?_
                rcases hz with ⟨_, ⟨_, ⟨_, ⟨u, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                show piSingle (F := Fodd) 0 u.1 n ≤ ⊥
                rw [piSingle_ne _ hn] }
      left_inv := fun x => by
        let Fodd : Nat → ForcingAlgebra := fun j => TreeRO (Base (2 * j + 1))
        apply Subtype.ext; apply Prod.ext
        · have hx1 : x.1.1 ≤ ⊥ := le_trans x.2.1 (le_of_eq hq1_fst)
          exact (le_antisymm hx1 bot_le).symm
        · funext n
          by_cases hn : n = 0
          · subst hn; exact piSingle_self (F := Fodd) 0 (x.1.2 0)
          · show piSingle (F := Fodd) 0 (x.1.2 0) n = x.1.2 n
            rw [piSingle_ne (F := Fodd) _ hn]
            have hx2 : x.1.2 n ≤ piSingle (F := Fodd) 0 ⊤ n := le_trans (x.2.2 n) (hq1_le0.2 n)
            rw [piSingle_ne (F := Fodd) _ hn] at hx2
            exact (le_antisymm hx2 bot_le).symm
      right_inv := fun u => by
        let Fodd : Nat → ForcingAlgebra := fun j => TreeRO (Base (2 * j + 1))
        apply Subtype.ext; exact piSingle_self (F := Fodd) 0 u.1 }
  have h1ne2k : (1 : Nat) ≠ 2 * k := by omega
  exact no_iso_treeRO_cones h1ne2k (q1.2 0) hq1_snd_ne (p k) hpk
    ⟨isoTrans (isoSymm eQ) (isoTrans (isoSymm e1) eP)⟩

/-- `TreeRO (Base 0)` and `TreeRO (Base 1)` witness `Rel4` with mutual `Rel5`-incomparability. -/
private lemma rel4_incomparable_rel5 :
    ∃ Q P : ForcingAlgebra, Rel4 Q P ∧ ¬ Rel5 Q P ∧ ¬ Rel5 P Q := by
  refine ⟨TreeRO (Base 0), TreeRO (Base 1), ?_, ?_, ?_⟩
  · exact ⟨treeROEmbedOfSurj Prod.fst (base_step_surj 0),
           treeROEmbedOfSurj_inj Prod.fst (base_step_surj 0)⟩
  · intro h5
    rcases h5 ⊤ (top_ne_bot_of_fa _) with ⟨q', hq', _, p, hp, he⟩
    exact no_iso_treeRO_cones (by decide : (0 : Nat) ≠ 1) q' hq' p hp he
  · intro h5
    rcases h5 ⊤ (top_ne_bot_of_fa _) with ⟨p', hp', _, q, hq, he⟩
    exact no_iso_treeRO_cones (by decide : (1 : Nat) ≠ 0) p' hp' q hq he

/-- Auxiliary small algebras for the 15 non-implications:
- `R0 = TreeRO (Base 0)` (atomless)
- `B2 = BoolAlg` (2-element)
- `B4 = ProdAlg BoolAlg BoolAlg` (4-element)
- `M  = ProdAlg BoolAlg R0` (lottery sum of trivial and atomless). -/
private abbrev R0 : ForcingAlgebra := TreeRO (Base 0)
private noncomputable abbrev B4 : ForcingAlgebra := ProdAlg BoolAlg BoolAlg
private noncomputable abbrev M_alg : ForcingAlgebra := ProdAlg BoolAlg R0

private lemma not_rel1_R0_M : ¬ Rel1 R0 M_alg := by
  rintro ⟨f⟩
  exact no_hom_treeRO_bool (base_nontrivial 0) (homComp (prodProj1 BoolAlg R0) f)

private lemma rel5_R0_M_clean : Rel5 R0 M_alg := by
  intro q hq
  have hmq : ((⊥, q) : M_alg.carrier) ≠ ⊥ := fun h0 => hq (congrArg Prod.snd h0)
  refine ⟨q, hq, le_rfl, (⊥, q), hmq, ⟨{
    toHom :=
      { toFun := fun x => ⟨(⊥, x.1), ⟨le_rfl, x.2⟩⟩
        map_bot' := rfl
        map_top' := rfl
        map_compl' := fun x => by
          apply Subtype.ext; apply Prod.ext
          · show (⊥ : BoolAlg.carrier) = ⊥ ⊓ ⊥ᶜ; rfl
          · rfl
        map_sSup' := fun S => by
          apply Subtype.ext; apply Prod.ext
          · show (⊥ : BoolAlg.carrier) = sSup (Prod.fst '' (Subtype.val '' _))
            apply le_antisymm bot_le
            refine sSup_le fun z hz => ?_
            rcases hz with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
            exact le_rfl
          · show sSup (Subtype.val '' S) = sSup (Prod.snd '' (Subtype.val '' _))
            congr 1; ext z
            constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨(⊥, x.1), ⟨⟨(⊥, x.1), ⟨le_rfl, x.2⟩⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩ }
    invHom :=
      { toFun := fun y => ⟨y.1.2, y.2.2⟩
        map_bot' := rfl
        map_top' := rfl
        map_compl' := fun _ => rfl
        map_sSup' := fun S => by
          apply Subtype.ext
          show sSup (Prod.snd '' (Subtype.val '' S)) =
            sSup (Subtype.val '' ((fun y : (Cone M_alg (⊥, q) hmq).carrier => (⟨y.1.2, y.2.2⟩ : (Cone R0 q hq).carrier)) '' S))
          congr 1; ext z
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨⟨y.1.2, y.2.2⟩, ⟨y, hy, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩ }
    left_inv := fun _ => rfl
    right_inv := fun y => by
      apply Subtype.ext; apply Prod.ext
      · exact (le_antisymm y.2.1 bot_le).symm
      · rfl }⟩⟩

private lemma not_rel2_M_M_clean : ¬ Rel2 M_alg M_alg := by
  intro h2
  have h01 : ((⊥, ⊤) : M_alg.carrier) ≠ ⊥ := fun h0 => (top_ne_bot_of_fa R0) (congrArg Prod.snd h0)
  rcases h2 (⊥, ⊤) h01 with ⟨f, hf⟩
  -- Restrict f to Cone M_alg (⊥, ⊤) ≃ R0, then project to BoolAlg!
  let f1 := homComp (prodProj1 BoolAlg R0) f
  have hf1 : f1.toFun (⊥, ⊤) = true := congrArg Prod.fst hf
  let g : CompleteBoolHom R0 BoolAlg :=
    { toFun := fun x => f1.toFun (⊥, x)
      map_bot' := f1.map_bot'
      map_top' := hf1
      map_compl' := fun x => by
        -- (⊥, xᶜ) = (⊥, ⊤) ⊓ (⊥, x)ᶜ in M_alg
        let u0 : M_alg.carrier := (⊥, ⊤)
        let ux : M_alg.carrier := (⊥, x)
        have h1 : ((⊥, xᶜ) : M_alg.carrier) = u0 ⊓ uxᶜ := by
          apply Prod.ext
          · show (⊥ : BoolAlg.carrier) = ⊥ ⊓ ⊥ᶜ; rfl
          · show xᶜ = ⊤ ⊓ xᶜ; exact (top_inf_eq _).symm
        rw [h1, hom_map_inf f1, f1.map_compl']
        show f1.toFun (⊥, ⊤) ⊓ (f1.toFun (⊥, x))ᶜ = (f1.toFun (⊥, x))ᶜ
        rw [hf1]
        exact top_inf_eq _
      map_sSup' := fun S => by
        let u0 : M_alg.carrier := (⊥, ⊤)
        let uS : M_alg.carrier := sSup ((fun x => ((⊥, x) : M_alg.carrier)) '' S)
        have hS : ((⊥, sSup S) : M_alg.carrier) = u0 ⊓ uS := by
          apply Prod.ext
          · show (⊥ : BoolAlg.carrier) = ⊥ ⊓ sSup _; exact (bot_inf_eq _).symm
          · show sSup S = ⊤ ⊓ sSup (Prod.snd '' ((fun x => ((⊥, x) : M_alg.carrier)) '' S))
            rw [top_inf_eq]
            congr 1; ext z; simp
        rw [hS, hom_map_inf f1]
        show f1.toFun (⊥, ⊤) ⊓ f1.toFun (sSup ((fun x => ((⊥, x) : M_alg.carrier)) '' S)) = _
        rw [hf1, f1.map_sSup']
        show (⊤ : BoolAlg.carrier) ⊓ sSup (f1.toFun '' ((fun x : R0.carrier => ((⊥, x) : M_alg.carrier)) '' S)) = _
        rw [top_inf_eq]
        congr 1; ext z
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨(⊥, x), ⟨x, hx, rfl⟩, rfl⟩ }
  exact no_hom_treeRO_bool (base_nontrivial 0) g

private lemma rel1_M_Bool : Rel1 M_alg BoolAlg := ⟨prodProj1 BoolAlg R0⟩

private lemma not_rel3_M_Bool : ¬ Rel3 M_alg BoolAlg := by
  intro h3
  have h01 : ((⊥, ⊤) : M_alg.carrier) ≠ ⊥ := fun h0 => (top_ne_bot_of_fa R0) (congrArg Prod.snd h0)
  rcases h3 (⊥, ⊤) h01 with ⟨m', hm', hm'le, b, hb, f, _⟩
  have hm'1 : m'.1 = ⊥ := le_antisymm hm'le.1 bot_le
  have hm'2 : m'.2 ≠ ⊥ := fun h0 => hm' (Prod.ext hm'1 h0)
  -- Cone R0 m'.2 ≃ Cone M_alg m', then f : Cone M_alg m' → Cone BoolAlg b → BoolAlg
  let emb : CompleteBoolHom (Cone R0 m'.2 hm'2) (Cone M_alg m' hm') :=
    { toFun := fun x => ⟨(⊥, x.1), ⟨bot_le, x.2⟩⟩
      map_bot' := rfl
      map_top' := by apply Subtype.ext; exact Prod.ext hm'1.symm rfl
      map_compl' := fun x => by
        apply Subtype.ext; apply Prod.ext
        · show (⊥ : BoolAlg.carrier) = m'.1 ⊓ ⊥ᶜ; rw [hm'1]; rfl
        · rfl
      map_sSup' := fun S => by
        apply Subtype.ext; apply Prod.ext
        · show (⊥ : BoolAlg.carrier) = sSup (Prod.fst '' (Subtype.val '' _))
          apply le_antisymm bot_le
          refine sSup_le fun z hz => ?_
          rcases hz with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
          exact le_rfl
        · show sSup (Subtype.val '' S) = sSup (Prod.snd '' (Subtype.val '' _))
          congr 1; ext z
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨(⊥, x.1), ⟨⟨(⊥, x.1), ⟨bot_le, x.2⟩⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩ }
  have hb_true : b = true := by cases b; exact (hb rfl).elim; rfl
  let toBool : CompleteBoolHom (Cone BoolAlg b hb) BoolAlg :=
    { toFun := fun x => x.1
      map_bot' := rfl
      map_top' := hb_true
      map_compl' := fun x => by
        show (b && !x.1) = !x.1
        exact (congrArg (fun t : Bool => t && !x.1) hb_true).trans (Bool.true_and _)
      map_sSup' := fun _ => rfl }
  exact no_cone_hom_treeRO_bool (base_nontrivial 0) m'.2 hm'2 (homComp toBool (homComp f emb))

private lemma rel2_B4_Bool : Rel2 B4 BoolAlg := by
  intro q hq
  cases h1 : q.1
  · cases h2 : q.2
    · exfalso; exact hq (Prod.ext h1 h2)
    · exact ⟨prodProj2 BoolAlg BoolAlg, h2⟩
  · exact ⟨prodProj1 BoolAlg BoolAlg, h1⟩

private lemma not_rel4_B4_Bool : ¬ Rel4 B4 BoolAlg := by
  rintro ⟨f, hf⟩
  have h1 : f.toFun (false, true) = false ∨ f.toFun (false, true) = true := by
    cases hft : f.toFun (false, true)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h1 with h0 | h1
  · have := hf (h0.trans f.map_bot'.symm)
    exact Bool.false_ne_true (congrArg Prod.snd this).symm
  · have := hf (h1.trans f.map_top'.symm)
    exact Bool.false_ne_true (congrArg Prod.fst this)

private lemma rel2_Bool_R0 : Rel2 BoolAlg R0 := by
  intro q hq
  cases q
  · exact (hq rfl).elim
  · exact ⟨boolToHom R0, (boolToHom R0).map_top'⟩

private lemma rel4_Bool_R0 : Rel4 BoolAlg R0 := ⟨boolToHom R0, boolToHom_inj R0⟩

private lemma not_rel5_Bool_R0 : ¬ Rel5 BoolAlg R0 := by
  intro h5
  rcases h5 true (fun h => Bool.false_ne_true h.symm) with ⟨q', hq', _, u, hu, ⟨e⟩⟩
  have hq't : q' = true := by cases q'; exact (hq' rfl).elim; rfl
  let toBool : CompleteBoolHom (Cone BoolAlg q' hq') BoolAlg :=
    { toFun := fun x => x.1
      map_bot' := rfl
      map_top' := hq't
      map_compl' := fun x => by
        show (q' && !x.1) = !x.1
        exact (congrArg (fun t : Bool => t && !x.1) hq't).trans (Bool.true_and _)
      map_sSup' := fun _ => rfl }
  exact no_cone_hom_treeRO_bool (base_nontrivial 0) u hu (homComp toBool e.invHom)

end Mo114427Proof

/-! ## Section 5: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_114427.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Rel1 preorder
    exact ⟨Mo114427Proof.rel1_refl, Mo114427Proof.rel1_trans⟩
  · -- (1b) Rel3 preorder
    exact ⟨Mo114427Proof.rel3_refl, Mo114427Proof.rel3_trans⟩
  · -- (1c) Rel4 preorder
    exact ⟨Mo114427Proof.rel4_refl, Mo114427Proof.rel4_trans⟩
  · -- (1d) Rel5 preorder
    exact ⟨Mo114427Proof.rel5_refl, Mo114427Proof.rel5_trans⟩
  · -- (2) Rel2 transitivity, non-reflexivity, homogeneity-reflexivity
    exact ⟨Mo114427Proof.rel2_trans,
           fun h => Mo114427Proof.not_rel2_M_M_clean (h Mo114427Proof.M_alg),
           Mo114427Proof.rel2_refl_of_homogeneous⟩
  · -- (3) Antisymmetry up to ForcingEquiv
    refine ⟨fun _ _ h1 h2 => ⟨h1, h2⟩, ?_, ?_, ?_, Mo114427Proof.rel4_incomparable_rel5⟩
    · intro h
      have heq := h Mo114427Proof.Q_odd Mo114427Proof.P_even
        (Mo114427Proof.rel4_imp_rel1 _ _ Mo114427Proof.rel4_Q_odd_P_even)
        (Mo114427Proof.rel4_imp_rel1 _ _ Mo114427Proof.rel4_P_even_Q_odd)
      exact Mo114427Proof.not_rel5_Q_odd_P_even heq.1
    · intro h
      have heq := h Mo114427Proof.Q_odd Mo114427Proof.P_even
        (Mo114427Proof.rel4_imp_rel3 _ _ Mo114427Proof.rel4_Q_odd_P_even)
        (Mo114427Proof.rel4_imp_rel3 _ _ Mo114427Proof.rel4_P_even_Q_odd)
      exact Mo114427Proof.not_rel5_Q_odd_P_even heq.1
    · intro h
      have heq := h Mo114427Proof.Q_odd Mo114427Proof.P_even
        Mo114427Proof.rel4_Q_odd_P_even Mo114427Proof.rel4_P_even_Q_odd
      exact Mo114427Proof.not_rel5_Q_odd_P_even heq.1
  · -- (4) All 5 valid pairwise implications
    exact ⟨Mo114427Proof.rel5_imp_rel3,
           Mo114427Proof.rel4_imp_rel1,
           Mo114427Proof.rel4_imp_rel3,
           Mo114427Proof.rel2_imp_rel1,
           Mo114427Proof.rel2_imp_rel3⟩
  · -- (5) All 15 invalid pairwise implications
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ¬ (Rel1 → Rel2)
      intro h; exact Mo114427Proof.not_rel2_M_M_clean (h _ _ (Mo114427Proof.rel1_refl _))
    · -- ¬ (Rel1 → Rel3)
      intro h; exact Mo114427Proof.not_rel3_M_Bool (h _ _ Mo114427Proof.rel1_M_Bool)
    · -- ¬ (Rel1 → Rel4)
      intro h; exact Mo114427Proof.not_rel3_M_Bool
        (Mo114427Proof.rel4_imp_rel3 _ _ (h _ _ Mo114427Proof.rel1_M_Bool))
    · -- ¬ (Rel1 → Rel5)
      intro h; exact Mo114427Proof.not_rel3_M_Bool
        (Mo114427Proof.rel5_imp_rel3 _ _ (h _ _ Mo114427Proof.rel1_M_Bool))
    · -- ¬ (Rel2 → Rel4)
      intro h; exact Mo114427Proof.not_rel4_B4_Bool (h _ _ Mo114427Proof.rel2_B4_Bool)
    · -- ¬ (Rel2 → Rel5)
      intro h; exact Mo114427Proof.not_rel5_Bool_R0 (h _ _ Mo114427Proof.rel2_Bool_R0)
    · -- ¬ (Rel3 → Rel1)
      intro h; exact Mo114427Proof.not_rel1_R0_M
        (h _ _ (Mo114427Proof.rel5_imp_rel3 _ _ Mo114427Proof.rel5_R0_M_clean))
    · -- ¬ (Rel3 → Rel2)
      intro h; exact Mo114427Proof.not_rel1_R0_M
        (Mo114427Proof.rel2_imp_rel1 _ _
          (h _ _ (Mo114427Proof.rel5_imp_rel3 _ _ Mo114427Proof.rel5_R0_M_clean)))
    · -- ¬ (Rel3 → Rel4)
      intro h; exact Mo114427Proof.not_rel1_R0_M
        (Mo114427Proof.rel4_imp_rel1 _ _
          (h _ _ (Mo114427Proof.rel5_imp_rel3 _ _ Mo114427Proof.rel5_R0_M_clean)))
    · -- ¬ (Rel3 → Rel5)
      intro h; exact Mo114427Proof.not_rel5_Bool_R0
        (h _ _ (Mo114427Proof.rel4_imp_rel3 _ _ Mo114427Proof.rel4_Bool_R0))
    · -- ¬ (Rel4 → Rel2)
      intro h; exact Mo114427Proof.not_rel2_M_M_clean (h _ _ (Mo114427Proof.rel4_refl _))
    · -- ¬ (Rel4 → Rel5)
      intro h; exact Mo114427Proof.not_rel5_Bool_R0 (h _ _ Mo114427Proof.rel4_Bool_R0)
    · -- ¬ (Rel5 → Rel1)
      intro h; exact Mo114427Proof.not_rel1_R0_M (h _ _ Mo114427Proof.rel5_R0_M_clean)
    · -- ¬ (Rel5 → Rel2)
      intro h; exact Mo114427Proof.not_rel1_R0_M
        (Mo114427Proof.rel2_imp_rel1 _ _ (h _ _ Mo114427Proof.rel5_R0_M_clean))
    · -- ¬ (Rel5 → Rel4)
      intro h; exact Mo114427Proof.not_rel1_R0_M
        (Mo114427Proof.rel4_imp_rel1 _ _ (h _ _ Mo114427Proof.rel5_R0_M_clean))
