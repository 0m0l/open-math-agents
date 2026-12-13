import OMAStatements.S_mo_312051

/-!
# Proof of mo-312051 (Virtual generators without a real generator)

We construct `KObj` (`Type` paired with `Bool`) with morphisms `(α, a) ⟶ (β, b)` given
by a proof `α = β` paired with `LocalHom a b`, where `LocalHom` has identity morphisms at
`false` and `true` plus two parallel arrows `arr false, arr true : false ⟶ true`.

The functor `U : KObj ⥤ Type` sends `(α, false)` to `PUnit` and `(α, true)` to `Bool`,
mapping `arr b` to `fun _ => b`. Then `U` is faithful, conservative, and preserves all
small connected limits, while any separating family `S : ObjectProperty KObj` must
contain `(α, false)` for every `α : Type` and therefore cannot be small.
-/

namespace OMA.P_mo_312051

open CategoryTheory

private structure KObj : Type 1 where
  base : Type
  flag : Bool

private inductive LocalHom : Bool → Bool → Type
  | idF : LocalHom false false
  | idT : LocalHom true true
  | arr : Bool → LocalHom false true

private def LocalHom.id : ∀ b : Bool, LocalHom b b
  | false => .idF
  | true => .idT

private def LocalHom.comp : ∀ {a b c : Bool}, LocalHom a b → LocalHom b c → LocalHom a c
  | false, false, _, .idF, g => g
  | false, true, true, .arr x, .idT => .arr x
  | true, true, true, .idT, .idT => .idT

private theorem LocalHom.id_comp : ∀ {a b : Bool} (f : LocalHom a b), LocalHom.comp (.id a) f = f
  | false, false, .idF => rfl
  | false, true, .arr _ => rfl
  | true, true, .idT => rfl

private theorem LocalHom.comp_id : ∀ {a b : Bool} (f : LocalHom a b), LocalHom.comp f (.id b) = f
  | false, false, .idF => rfl
  | false, true, .arr _ => rfl
  | true, true, .idT => rfl

private theorem LocalHom.assoc :
    ∀ {a b c d : Bool} (f : LocalHom a b) (g : LocalHom b c) (h : LocalHom c d),
      LocalHom.comp (LocalHom.comp f g) h = LocalHom.comp f (LocalHom.comp g h)
  | false, false, false, false, .idF, .idF, .idF => rfl
  | false, false, false, true, .idF, .idF, .arr _ => rfl
  | false, false, true, true, .idF, .arr _, .idT => rfl
  | false, true, true, true, .arr _, .idT, .idT => rfl
  | true, true, true, true, .idT, .idT, .idT => rfl

private structure KHom (x y : KObj) : Type where
  eq : x.base = y.base
  mor : LocalHom x.flag y.flag

private theorem KHom.ext {x y : KObj} {f g : KHom x y} (h : f.mor = g.mor) : f = g := by
  cases f
  cases g
  dsimp at h
  subst h
  rfl

private local instance instCategoryK : Category.{0} KObj where
  Hom := KHom
  id x := ⟨rfl, LocalHom.id x.flag⟩
  comp f g := ⟨f.eq.trans g.eq, LocalHom.comp f.mor g.mor⟩
  id_comp f := KHom.ext (LocalHom.id_comp f.mor)
  comp_id f := KHom.ext (LocalHom.comp_id f.mor)
  assoc f g h := KHom.ext (LocalHom.assoc f.mor g.mor h.mor)

private def uObj : Bool → Type
  | false => PUnit.{1}
  | true => Bool

private def uMap : ∀ {a b : Bool}, LocalHom a b → uObj a → uObj b
  | false, false, .idF => fun x => x
  | true, true, .idT => fun x => x
  | false, true, .arr c => fun _ => c

private theorem uMap_id : ∀ (b : Bool) (x : uObj b), uMap (LocalHom.id b) x = x
  | false, _ => rfl
  | true, _ => rfl

private theorem uMap_comp :
    ∀ {a b c : Bool} (f : LocalHom a b) (g : LocalHom b c) (x : uObj a),
      uMap (LocalHom.comp f g) x = uMap g (uMap f x)
  | false, false, false, .idF, .idF, _ => rfl
  | false, false, true, .idF, .arr _, _ => rfl
  | false, true, true, .arr _, .idT, _ => rfl
  | true, true, true, .idT, .idT, _ => rfl

private theorem uMap_inj :
    ∀ {a b : Bool} {f g : LocalHom a b}, uMap f = uMap g → f = g
  | false, false, .idF, .idF, _ => rfl
  | true, true, .idT, .idT, _ => rfl
  | false, true, .arr b₁, .arr b₂, h => by
    have hb : b₁ = b₂ := congrFun h PUnit.unit
    subst hb
    rfl

private def U : KObj ⥤ Type where
  obj x := uObj x.flag
  map f := TypeCat.ofHom (uMap f.mor)
  map_id x := by
    ext z
    exact uMap_id x.flag z
  map_comp f g := by
    ext z
    exact uMap_comp f.mor g.mor z

private theorem u_faithful : U.Faithful where
  map_injective {x y f g} h := by
    apply KHom.ext
    apply uMap_inj
    funext z
    exact congrArg (fun (φ : U.obj x ⟶ U.obj y) => φ z) h

private theorem u_reflectsIso : U.ReflectsIsomorphisms where
  reflects {x y} f hf := by
    rcases x with ⟨α, bx⟩
    rcases y with ⟨β, by_⟩
    rcases f with ⟨heq, fmor⟩
    cases fmor with
    | idF =>
      refine ⟨⟨⟨heq.symm, .idF⟩, KHom.ext rfl, KHom.ext rfl⟩⟩
    | idT =>
      refine ⟨⟨⟨heq.symm, .idT⟩, KHom.ext rfl, KHom.ext rfl⟩⟩
    | arr b =>
      exfalso
      have hcomp := congrArg (fun (φ : Bool ⟶ Bool) => φ (!b))
        (IsIso.inv_hom_id (U.map (⟨heq, .arr b⟩ : KHom ⟨α, false⟩ ⟨β, true⟩)))
      change uMap (.arr b) ((inv (U.map (⟨heq, .arr b⟩ : KHom ⟨α, false⟩ ⟨β, true⟩))) (!b)) = (!b) at hcomp
      dsimp [uMap] at hcomp
      cases b <;> exact Bool.noConfusion hcomp

private theorem fst_eq_false_of_hom {a b : Bool} (f : LocalHom a b) (hb : b = false) : a = false := by
  cases f with
  | idF => rfl
  | idT => cases hb
  | arr => cases hb

private theorem snd_eq_true_of_hom {a b : Bool} (f : LocalHom a b) (ha : a = true) : b = true := by
  cases f with
  | idF => cases ha
  | idT => rfl
  | arr => rfl

private theorem kHom_subsingleton_of_fst_true {x y : KObj} (hx : x.flag = true) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => KHom.ext ?_⟩
  rcases x with ⟨α, bx⟩
  rcases y with ⟨β, by_⟩
  rcases f with ⟨_, fmor⟩
  rcases g with ⟨_, gmor⟩
  cases fmor with
  | idF => cases hx
  | arr => cases hx
  | idT =>
    cases gmor with
    | idT => rfl

private theorem k_comp_eq_id {x y : KObj} (hx : x.flag = true) (f : x ⟶ y) (g : y ⟶ x) :
    f ≫ g = 𝟙 x :=
  (kHom_subsingleton_of_fst_true hx).elim (f ≫ g) (𝟙 x)

private theorem subsingleton_uObj_of_false {b : Bool} (hb : b = false) :
    Subsingleton (uObj b) := by
  rw [hb]
  exact inferInstanceAs (Subsingleton PUnit.{1})

private theorem uMap_eq_iff {x y : KObj} (f : x ⟶ y) (u₁ u₂ : U.obj x) :
    u₁ = u₂ ↔ (U.map f) u₁ = (U.map f) u₂ := by
  rcases x with ⟨α, bx⟩
  rcases y with ⟨β, by_⟩
  rcases f with ⟨heq, fmor⟩
  cases fmor with
  | idF =>
    cases u₁
    cases u₂
    constructor <;> intro _ <;> rfl
  | idT =>
    change u₁ = u₂ ↔ u₁ = u₂
    rfl
  | arr c0 =>
    cases u₁
    cases u₂
    change PUnit.unit = PUnit.unit ↔ c0 = c0
    constructor <;> intro _ <;> rfl

private theorem prop_invariant_of_isConnected
    {J : Type} [SmallCategory J] [IsConnected J]
    (P : J → Prop) (hinv : ∀ {a b : J}, (a ⟶ b) → (P a ↔ P b))
    {j₀ : J} (hj₀ : P j₀) (j : J) : P j := by
  classical
  let F : J ⥤ Discrete Bool :=
    { obj := fun k => Discrete.mk (decide (P k))
      map := fun {a b} e => Discrete.eqToHom (by
        simp only [decide_eq_decide]
        exact hinv e) }
  obtain ⟨iso⟩ := IsPreconnected.iso_constant F j₀
  have hdis := iso.hom.app j
  have hbd : decide (P j) = decide (P j₀) := Discrete.eq_of_hom hdis
  exact of_decide_eq_true (hbd.trans (decide_eq_true hj₀))

private theorem u_preserves_connected_limits
    (J : Type) [SmallCategory J] [IsConnected J] :
    Limits.PreservesLimitsOfShape J U where
  preservesLimit {D} :=
    Limits.PreservesLimit.mk fun {c} hc => ⟨by
      let j₀ : J := Classical.arbitrary J
      have hobj1 : ∀ j : J, (D.obj j).base = (D.obj j₀).base :=
        prop_invariant_of_isConnected (fun j => (D.obj j).base = (D.obj j₀).base)
          (fun {a b} e => by
            have he : (D.obj a).base = (D.obj b).base := (D.map e).eq
            rw [he])
          rfl
      by_cases hfalse : ∃ j₁ : J, (D.obj j₁).flag = false
      · have hcpt : c.pt.flag = false := by
          obtain ⟨j₁, hj₁⟩ := hfalse
          exact fst_eq_false_of_hom (c.π.app j₁).mor hj₁
        have hpt_sub : Subsingleton (U.obj c.pt) := subsingleton_uObj_of_false hcpt
        let ptVal : U.obj c.pt := cast (congrArg uObj hcpt.symm) PUnit.unit
        refine Limits.IsLimit.mk (fun s => TypeCat.ofHom (fun _ => ptVal)) ?_ ?_
        · intro s j
          ext x
          change (U.map (c.π.app j)) ptVal = (s.π.app j) x
          obtain ⟨j₁, hj₁⟩ := hfalse
          have hP : ∀ a : J, ∀ y : s.pt, (U.map (c.π.app a)) ptVal = (s.π.app a) y :=
            prop_invariant_of_isConnected
              (fun (a : J) => ∀ y : s.pt, (U.map (c.π.app a)) ptVal = (s.π.app a) y)
              (fun {a b} e => by
                have hcw : U.map (c.π.app a) ≫ U.map (D.map e) = U.map (c.π.app b) := by
                  rw [← U.map_comp, c.w e]
                have hc' : (U.map (D.map e)) ((U.map (c.π.app a)) ptVal) = (U.map (c.π.app b)) ptVal :=
                  congrArg (fun (φ : U.obj c.pt ⟶ U.obj (D.obj b)) => φ ptVal) hcw
                have hs' : ∀ y : s.pt, (U.map (D.map e)) ((s.π.app a) y) = (s.π.app b) y := fun y =>
                  congrArg (fun (φ : s.pt ⟶ U.obj (D.obj b)) => φ y) (s.w e)
                constructor
                · intro ha y
                  have h1 := (uMap_eq_iff (D.map e) ((U.map (c.π.app a)) ptVal) ((s.π.app a) y)).mp (ha y)
                  rw [hc', hs' y] at h1
                  exact h1
                · intro hb y
                  apply (uMap_eq_iff (D.map e) ((U.map (c.π.app a)) ptVal) ((s.π.app a) y)).mpr
                  rw [hc', hs' y]
                  exact hb y)
              (fun y => (subsingleton_uObj_of_false hj₁).elim _ _)
          exact hP j x
        · intro s m _
          ext x
          exact hpt_sub.elim _ _
      · have htrue : ∀ j : J, (D.obj j).flag = true := by
          intro j
          cases hj : (D.obj j).flag with
          | false => exact absurd ⟨j, hj⟩ hfalse
          | true => rfl
        let cT : Limits.Cone D :=
          { pt := ⟨(D.obj j₀).base, true⟩
            π :=
              { app := fun j => ⟨(hobj1 j).symm, by rw [htrue j]; exact .idT⟩
                naturality := fun {a b} _ =>
                  (kHom_subsingleton_of_fst_true (x := ⟨(D.obj j₀).base, true⟩) (y := D.obj b) rfl).elim _ _ } }
        have hcpt : c.pt.flag = true := snd_eq_true_of_hom (hc.lift cT).mor (show cT.pt.flag = true from rfl)
        let toPt : ∀ j : J, D.obj j ⟶ c.pt := fun j =>
          ⟨(c.π.app j).eq.symm, by rw [hcpt, htrue j]; exact .idT⟩
        let cπ : ∀ j : J, c.pt ⟶ D.obj j := fun j => c.π.app j
        let pathHom : ∀ a : J, D.obj j₀ ⟶ D.obj a := fun a => toPt j₀ ≫ cπ a
        refine Limits.IsLimit.mk (fun s => s.π.app j₀ ≫ U.map (toPt j₀)) ?_ ?_
        · intro s j
          have hQ : ∀ a : J, s.π.app j₀ ≫ U.map (pathHom a) = s.π.app a :=
            prop_invariant_of_isConnected
              (fun (a : J) => s.π.app j₀ ≫ U.map (pathHom a) = s.π.app a)
              (fun {a b} e => by
                have hsub1 : Subsingleton (D.obj j₀ ⟶ D.obj b) :=
                  kHom_subsingleton_of_fst_true (htrue j₀)
                have htri : pathHom b = pathHom a ≫ D.map e := hsub1.elim _ _
                constructor
                · intro ha
                  rw [htri, U.map_comp, ← Category.assoc, ha]
                  exact s.w e
                · intro hb
                  let invE : D.obj b ⟶ D.obj a :=
                    ⟨(D.map e).eq.symm, by rw [htrue a, htrue b]; exact .idT⟩
                  have hidE : D.map e ≫ invE = 𝟙 (D.obj a) :=
                    k_comp_eq_id (htrue a) (D.map e) invE
                  calc
                    s.π.app j₀ ≫ U.map (pathHom a)
                        = s.π.app j₀ ≫ U.map (pathHom a ≫ D.map e ≫ invE) := by
                            rw [hidE, Category.comp_id]
                    _ = (s.π.app j₀ ≫ U.map (pathHom b)) ≫ U.map invE := by
                            rw [← Category.assoc (pathHom a) (D.map e) invE,
                              ← htri, U.map_comp, ← Category.assoc]
                    _ = s.π.app b ≫ U.map invE := by rw [hb]
                    _ = (s.π.app a ≫ (D ⋙ U).map e) ≫ U.map invE := by rw [← s.w e]
                    _ = s.π.app a ≫ U.map (D.map e ≫ invE) := by
                            change (s.π.app a ≫ U.map (D.map e)) ≫ U.map invE = _
                            rw [Category.assoc, U.map_comp]
                    _ = s.π.app a := by rw [hidE, U.map_id, Category.comp_id])
              (by
                have hid : pathHom j₀ = 𝟙 (D.obj j₀) :=
                  k_comp_eq_id (htrue j₀) (toPt j₀) (cπ j₀)
                rw [hid, U.map_id, Category.comp_id])
          simpa [pathHom, cπ, U.map_comp, Category.assoc] using hQ j
        · intro s m hm
          have hid : cπ j₀ ≫ toPt j₀ = 𝟙 c.pt :=
            k_comp_eq_id hcpt (cπ j₀) (toPt j₀)
          calc
            m = m ≫ U.map (cπ j₀ ≫ toPt j₀) := by
                rw [hid, U.map_id]
                exact (Category.comp_id m).symm
            _ = (m ≫ U.map (cπ j₀)) ≫ U.map (toPt j₀) := by rw [U.map_comp, Category.assoc]
            _ = s.π.app j₀ ≫ U.map (toPt j₀) := by simpa [cπ] using congrArg (· ≫ U.map (toPt j₀)) (hm j₀)⟩

theorem main_proof : type_of% @OMA.S_mo_312051.main := by
  refine ⟨KObj, instCategoryK, U, u_faithful, u_reflectsIso,
    u_preserves_connected_limits, ?_⟩
  rintro ⟨S, hsmall, hsep⟩
  have hS : ∀ α : Type, S ⟨α, false⟩ := by
    intro α
    by_contra hnot
    let f : (⟨α, false⟩ : KObj) ⟶ ⟨α, true⟩ := ⟨rfl, .arr false⟩
    let g : (⟨α, false⟩ : KObj) ⟶ ⟨α, true⟩ := ⟨rfl, .arr true⟩
    have hfg : f ≠ g := by
      intro h
      exact Bool.noConfusion (congrArg (fun (e : (⟨α, false⟩ : KObj) ⟶ ⟨α, true⟩) =>
        match e.mor with
        | .arr b => b) h)
    apply hfg
    apply hsep
    intro s hs h
    exfalso
    rcases s with ⟨β, bs⟩
    have hbs : bs = false := fst_eq_false_of_hom h.mor rfl
    have heq : β = α := h.eq
    subst heq
    subst hbs
    exact hnot hs
  let inj : Type → S.FullSubcategory := fun α => ⟨⟨α, false⟩, hS α⟩
  have hinj : Function.Injective inj := by
    intro α β h
    exact congrArg (fun x => x.obj.base) h
  have hsmallType : Small.{0} Type := small_of_injective hinj
  exact not_small_type hsmallType

end OMA.P_mo_312051

theorem OMA.solution : type_of% @OMA.S_mo_312051.main :=
  OMA.P_mo_312051.main_proof
