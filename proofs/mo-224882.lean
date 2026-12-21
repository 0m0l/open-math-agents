import OMAStatements.S_mo_224882

namespace OMA.P_mo_224882

open CategoryTheory OMA.S_mo_224882

universe u v
variable {A : Type u} {S : Type v} {s : A → S}

noncomputable section

private abbrev atom (p : SortedPerm s) (a : A) : A := p.val a

@[simp] private theorem atom_mul (p q : SortedPerm s) (a : A) :
    atom (p * q) a = atom p (atom q a) := rfl

@[simp] private theorem atom_one (a : A) : atom (1 : SortedPerm s) a = a := rfl

@[simp] private theorem atom_inv (p : SortedPerm s) (a : A) :
    atom p⁻¹ (atom p a) = a := p.val.symm_apply_apply a

@[simp] private theorem atom_inv' (p : SortedPerm s) (a : A) :
    atom p (atom p⁻¹ a) = a := p.val.apply_symm_apply a

private theorem sort_atom (p : SortedPerm s) (a : A) : s (atom p a) = s a := p.property.1 a

private abbrev act (X : Action (Type u) (SortedPerm s)) (p : SortedPerm s) (x : X.V) := X.ρ p x

@[simp] private theorem act_mul (X : Action (Type u) (SortedPerm s))
    (p q : SortedPerm s) (x : X.V) : act X (p * q) x = act X p (act X q x) := by
  change X.ρ (p * q) x = _
  rw [map_mul]
  rfl

@[simp] private theorem act_one (X : Action (Type u) (SortedPerm s)) (x : X.V) :
    act X 1 x = x := by
  change X.ρ 1 x = _
  rw [Action.ρ_one]
  rfl

private theorem act_injective (X : Action (Type u) (SortedPerm s)) (p : SortedPerm s) :
    Function.Injective (act X p) := by
  intro x y h
  have h' := congrArg (act X p⁻¹) h
  simpa only [← act_mul, inv_mul_cancel, act_one] using h'

private theorem act_agree {X : Action (Type u) (SortedPerm s)} {U : Finset A} {x : X.V}
    (hx : Supports X U x) {p q : SortedPerm s} (h : ∀ a ∈ U, atom p a = atom q a) :
    act X p x = act X q x := by
  apply act_injective X q⁻¹
  rw [← act_mul, ← act_mul, inv_mul_cancel, act_one]
  apply hx
  intro a ha
  simp [h a ha]

private def swap (a b : A) (h : s a = s b) : SortedPerm s := by
  classical
  refine ⟨Equiv.swap a b, ?_, {a, b}, ?_⟩
  · intro c
    by_cases hc : c = a
    · subst c
      simpa using h.symm
    by_cases hc' : c = b
    · subst c
      simpa using h
    simp [Equiv.swap_apply_of_ne_of_ne hc hc']
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact Equiv.swap_apply_of_ne_of_ne hc.1 hc.2

-- Extend a finite injection one atom at a time by swapping its current and required images.
private theorem extendOn (U : Finset A) (f : A → A)
    (hinj : Set.InjOn f (U : Set A)) (hs : ∀ a ∈ U, s (f a) = s a) :
    ∃ p : SortedPerm s, ∀ a ∈ U, atom p a = f a := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a U ha ih =>
    obtain ⟨p, hp⟩ := ih (fun _ hx _ hy h => hinj (Finset.mem_insert_of_mem hx)
      (Finset.mem_insert_of_mem hy) h) (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    let q := swap (atom p a) (f a) ((sort_atom p a).trans (hs a (Finset.mem_insert_self ..)).symm)
    refine ⟨q * p, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Equiv.swap_apply_left _ _
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [atom_mul, hp b hb]
    apply Equiv.swap_apply_of_ne_of_ne
    · rw [← hp b hb]
      exact fun h => hba (p.val.injective h)
    · exact fun h => hba (hinj (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self ..) h)

private abbrev ren {U V : Context s} (f : U ⟶ V) : U ↪ V := f.val

private theorem ren_ext {U V : Context s} {f g : U ⟶ V}
    (h : ∀ x : U, (ren f x).val = (ren g x).val) : f = g :=
  Subtype.ext (Function.Embedding.ext fun x => Subtype.ext (h x))

private def restrictPerm (p : SortedPerm s) (U V : Context s)
    (h : ∀ a : U, atom p a.val ∈ V.atoms) : U ⟶ V :=
  ⟨⟨fun a => ⟨atom p a.val, h a⟩, fun _ _ e => Subtype.ext (p.val.injective (congrArg Subtype.val e))⟩,
    fun x => sort_atom p x.val⟩

private def inc {U V : Context s} (h : U.atoms ⊆ V.atoms) : U ⟶ V :=
  ⟨⟨fun a => ⟨a.val, h a.property⟩, fun _ _ e => Subtype.ext (congrArg (fun a : V => a.val) e)⟩, fun _ => rfl⟩

private def moved (p : SortedPerm s) (U : Context s) : Context s :=
  ⟨U.atoms.map p.val.toEmbedding⟩

private theorem mem_moved (p : SortedPerm s) {U : Context s} (a : U) :
    atom p a.val ∈ (moved p U).atoms := Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩

private def renMove (p : SortedPerm s) (U : Context s) : U ⟶ moved p U :=
  restrictPerm p U _ (mem_moved p)

private def join (U V : Context s) : Context s := by
  classical
  exact ⟨U.atoms ∪ V.atoms⟩

private theorem le_join_left (U V : Context s) : U.atoms ⊆ (join U V).atoms := by
  classical
  exact Finset.subset_union_left

private theorem le_join_right (U V : Context s) : V.atoms ⊆ (join U V).atoms := by
  classical
  exact Finset.subset_union_right

private theorem exists_extend {U V : Context s} (f : U ⟶ V) :
    ∃ p : SortedPerm s, ∀ a : U, atom p a.val = (ren f a).val := by
  classical
  let F (a : A) := if h : a ∈ U.atoms then (ren f ⟨a, h⟩).val else a
  obtain ⟨p, hp⟩ := extendOn U.atoms F (s := s) (by
    intro a ha b hb e
    change a ∈ U.atoms at ha
    change b ∈ U.atoms at hb
    simp only [F, dif_pos ha, dif_pos hb] at e
    exact congrArg Subtype.val ((ren f).injective (Subtype.ext e))) (by
    intro a ha
    simpa [F, ha] using f.property ⟨a, ha⟩)
  exact ⟨p, fun a => by simpa [F, a.property] using hp a.val a.property⟩

private def extend {U V : Context s} (f : U ⟶ V) : SortedPerm s := (exists_extend f).choose

private theorem extend_spec {U V : Context s} (f : U ⟶ V) (a : U) :
    atom (extend f) a.val = (ren f a).val := (exists_extend f).choose_spec a

private theorem move_support {X : Action (Type u) (SortedPerm s)} {U V : Context s}
    {x : X.V} (hx : Supports X U.atoms x) (p : SortedPerm s)
    (hp : ∀ a : U, atom p a.val ∈ V.atoms) : Supports X V.atoms (act X p x) := by
  intro q hq
  apply act_injective X p⁻¹
  rw [← act_mul, ← act_mul, ← act_mul, inv_mul_cancel, act_one]
  apply hx
  intro a ha
  simp [hq _ (hp ⟨a, ha⟩)]

private abbrev sections (X : Action (Type u) (SortedPerm s)) (U : Context s) :=
  {x : X.V // Supports X U.atoms x}

private def sectionMap (X : Action (Type u) (SortedPerm s)) {U V : Context s}
    (f : U ⟶ V) (x : sections X U) : sections X V :=
  ⟨act X (extend f) x.val, move_support x.property _ (fun a => extend_spec f a ▸ (ren f a).property)⟩

private theorem sectionMap_val (X : Action (Type u) (SortedPerm s)) {U V : Context s}
    (f : U ⟶ V) (x : sections X U) (p : SortedPerm s)
    (hp : ∀ a : U, atom p a.val = (ren f a).val) :
    (sectionMap X f x).val = act X p x.val :=
  act_agree x.property fun a ha => (extend_spec f ⟨a, ha⟩).trans (hp ⟨a, ha⟩).symm

private def supportedSections (X : Action (Type u) (SortedPerm s)) : Presheaf s where
  obj := sections X
  map f := ↾sectionMap X f
  map_id U := by
    ext x
    change (sectionMap X (𝟙 U) x).val = x.val
    simpa only [act_one] using sectionMap_val X (𝟙 U) x 1 (fun _ => rfl)
  map_comp f g := by
    ext x
    change (sectionMap X (f ≫ g) x).val = act X (extend g) (act X (extend f) x.val)
    rw [← act_mul]
    apply sectionMap_val
    intro a
    rw [atom_mul, extend_spec f a, extend_spec g (ren f a)]
    rfl

-- The compatibility equations force invariance under permutations fixing the image.
private theorem supportedSections_atomic (X : Action (Type u) (SortedPerm s)) :
    Atomic (supportedSections X) := by
  intro U V f y compat
  let p := extend f
  have yp : ∀ q : SortedPerm s, (∀ a : U, atom q (atom p a.val) = atom p a.val) →
      act X q y.val = y.val := by
    intro q hq
    let W := join V (moved q V)
    let g : V ⟶ W := restrictPerm q V W (fun a => le_join_right _ _ (mem_moved q a))
    let h : V ⟶ W := inc (le_join_left V (moved q V))
    have eq : f ≫ g = f ≫ h := ren_ext fun a => by
      change atom q (ren f a).val = (ren f a).val
      rw [← extend_spec f a]
      exact hq a
    have e := congrArg Subtype.val (compat W g h eq)
    change (sectionMap X g y).val = (sectionMap X h y).val at e
    rw [sectionMap_val X g y q (fun _ => rfl), sectionMap_val X h y 1 (fun _ => rfl), act_one] at e
    exact e
  let x : sections X U := ⟨act X p⁻¹ y.val, fun q hq => by
    apply act_injective X p
    rw [← act_mul, ← act_mul, ← act_mul, mul_inv_cancel, act_one]
    apply yp
    intro a
    simp [hq a.val a.property]⟩
  refine ⟨x, ?_, ?_⟩
  · apply Subtype.ext
    change act X p (act X p⁻¹ y.val) = y.val
    rw [← act_mul, mul_inv_cancel, act_one]
  · intro z hz
    apply Subtype.ext
    apply act_injective X p
    change act X p z.val = act X p (act X p⁻¹ y.val)
    rw [← act_mul, mul_inv_cancel, act_one]
    exact congrArg Subtype.val hz


private theorem map_congr (F : Presheaf s) {U V : Context s} {f g : U ⟶ V}
    (e : f = g) (x : F.obj U) : F.map f x = F.map g x := by rw [e]

-- Form the directed colimit over inclusions by identifying sections that agree later.
private abbrev Raw (F : Presheaf s) := Σ U : Context s, F.obj U

private def agrees (F : Presheaf s) (z w : Raw F) : Prop :=
  ∃ (U : Context s) (hz : z.1.atoms ⊆ U.atoms) (hw : w.1.atoms ⊆ U.atoms),
    F.map (inc hz) z.2 = F.map (inc hw) w.2

private theorem agrees_trans {F : Presheaf s} {x y z : Raw F}
    (hxy : agrees F x y) (hyz : agrees F y z) : agrees F x z := by
  obtain ⟨U, hx, hy, e⟩ := hxy
  obtain ⟨V, hy', hz, e'⟩ := hyz
  let l := le_join_left U V
  let r := le_join_right U V
  refine ⟨join U V, hx.trans l, hz.trans r, ?_⟩
  calc
    F.map (inc (hx.trans l)) x.2 = F.map (inc l) (F.map (inc hx) x.2) :=
      F.map_comp_apply (inc hx) (inc l) x.2
    _ = F.map (inc l) (F.map (inc hy) y.2) := by rw [e]
    _ = F.map (inc r) (F.map (inc hy') y.2) := by
      rw [← F.map_comp_apply, ← F.map_comp_apply]
      exact map_congr F (ren_ext fun _ => rfl) _
    _ = F.map (inc r) (F.map (inc hz) z.2) := by rw [e']
    _ = F.map (inc (hz.trans r)) z.2 := (F.map_comp_apply (inc hz) (inc r) z.2).symm

private def rawSetoid (F : Presheaf s) : Setoid (Raw F) where
  r := agrees F
  iseqv := ⟨fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩,
    fun ⟨U, h, k, e⟩ => ⟨U, k, h, e.symm⟩,
    fun e e' => agrees_trans e e'⟩

private abbrev Germ (F : Presheaf s) := Quotient (rawSetoid F)

private def seed (F : Presheaf s) (U : Context s) (x : F.obj U) : Germ F :=
  Quotient.mk (rawSetoid F) ⟨U, x⟩

private theorem seed_using {F : Presheaf s} {U V W : Context s}
    {x : F.obj U} {y : F.obj V} (h : U.atoms ⊆ W.atoms) (k : V.atoms ⊆ W.atoms)
    (e : F.map (inc h) x = F.map (inc k) y) : seed F U x = seed F V y :=
  Quotient.sound ⟨W, h, k, e⟩

private theorem seed_inc (F : Presheaf s) {U V : Context s} (h : U.atoms ⊆ V.atoms) (x : F.obj U) :
    seed F V (F.map (inc h) x) = seed F U x := by
  apply seed_using (W := V) le_rfl h
  change F.map (𝟙 V) _ = _
  rw [F.map_id]
  rfl

private theorem injective_map {F : Presheaf s} (hF : Atomic F) {U V : Context s} (f : U ⟶ V) :
    Function.Injective (F.map f) := by
  intro x y e
  have comp : ∀ (W : Context s) (g h : V ⟶ W), f ≫ g = f ≫ h →
      F.map g (F.map f y) = F.map h (F.map f y) := by
    intro W g h eq
    rw [← F.map_comp_apply, ← F.map_comp_apply, eq]
  obtain ⟨w, hw, uniq⟩ := hF U V f (F.map f y) comp
  exact (uniq x e).trans (uniq y rfl).symm

private theorem injective_seed {F : Presheaf s} (hF : Atomic F) (U : Context s) :
    Function.Injective (seed F U) := by
  intro x y e
  have h : agrees F ⟨U, x⟩ ⟨U, y⟩ := Quotient.exact e
  obtain ⟨W, hx, hy, eq⟩ := h
  exact injective_map hF (inc hx) eq

private theorem moved_mono (p : SortedPerm s) {U V : Context s} (h : U.atoms ⊆ V.atoms) :
    (moved p U).atoms ⊆ (moved p V).atoms := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  exact mem_moved p ⟨b, h hb⟩

private def moveGerm (F : Presheaf s) (p : SortedPerm s) : Germ F → Germ F :=
  Quotient.lift (fun z : Raw F => seed F (moved p z.1) (F.map (renMove p z.1) z.2)) (by
    intro x y h
    change agrees F x y at h
    obtain ⟨W, hx, hy, eq⟩ := h
    apply seed_using (moved_mono p hx) (moved_mono p hy)
    rw [← F.map_comp_apply, ← F.map_comp_apply]
    have com {U : Context s} (h : U.atoms ⊆ W.atoms) :
        renMove p U ≫ inc (moved_mono p h) = inc h ≫ renMove p W := ren_ext fun _ => rfl
    rw [com hx, com hy, F.map_comp_apply, F.map_comp_apply, eq])

private theorem move_seed (F : Presheaf s) {U V : Context s}
    (p : SortedPerm s) (f : U ⟶ V) (x : F.obj U)
    (hp : ∀ a : U, atom p a = (ren f a).val) :
    moveGerm F p (seed F U x) = seed F V (F.map f x) := by
  apply seed_using (le_join_left (moved p U) V) (le_join_right (moved p U) V)
  rw [← F.map_comp_apply, ← F.map_comp_apply]
  exact map_congr F (ren_ext hp) x

private def germAction (F : Presheaf s) : Action (Type u) (SortedPerm s) where
  V := Germ F
  ρ :=
    { toFun := fun p => ↾moveGerm F p
      map_one' := by
        apply ConcreteCategory.hom_ext
        intro x
        refine Quotient.inductionOn x (fun z => ?_)
        change moveGerm F 1 (seed F z.1 z.2) = seed F z.1 z.2
        rw [move_seed F 1 (𝟙 z.1) z.2 (fun _ => rfl), F.map_id]
        rfl
      map_mul' := by
        intro p q
        apply ConcreteCategory.hom_ext
        intro x
        refine Quotient.inductionOn x (fun z => ?_)
        change moveGerm F (p * q) (seed F z.1 z.2) =
          moveGerm F p (seed F (moved q z.1) (F.map (renMove q z.1) z.2))
        rw [move_seed F (p * q) (renMove q z.1 ≫ renMove p (moved q z.1)) z.2 (fun _ => rfl),
          F.map_comp_apply]
        rfl }

private theorem seed_support (F : Presheaf s) (U : Context s) (x : F.obj U) :
    Supports (germAction F) U.atoms (seed F U x) := by
  intro p hp
  change moveGerm F p (seed F U x) = seed F U x
  rw [move_seed F p (𝟙 U) x (fun a => hp a.val a.property), F.map_id]
  rfl

private def nominalGerms (F : Presheaf s) : Nominal s :=
  ⟨germAction F, fun x => Quotient.inductionOn x fun z => ⟨z.1.atoms, seed_support F z.1 z.2⟩⟩

-- Fixed points in the colimit descend by the singleton sheaf condition.
private theorem exists_seed {F : Presheaf s} (hF : Atomic F) (U : Context s)
    (x : Germ F) (hx : Supports (germAction F) U.atoms x) : ∃ y, seed F U y = x := by
  revert hx
  refine Quotient.inductionOn x fun ⟨V, y⟩ hx => ?_
  let W := join U V
  let i : U ⟶ W := inc (le_join_left U V)
  let y' := F.map (inc (le_join_right U V)) y
  have e : seed F W y' = seed F V y := seed_inc F (le_join_right U V) y
  have hxy : Supports (germAction F) U.atoms (seed F W y') := e.symm ▸ hx
  have compat : ∀ (Z : Context s) (g h : W ⟶ Z), i ≫ g = i ≫ h → F.map g y' = F.map h y' := by
    intro Z g h eq
    apply injective_seed hF Z
    rw [← move_seed F (extend g) g y' (extend_spec g), ← move_seed F (extend h) h y' (extend_spec h)]
    apply act_agree hxy
    intro a ha
    change atom (extend g) ((ren i ⟨a, ha⟩).val) = atom (extend h) ((ren i ⟨a, ha⟩).val)
    rw [extend_spec, extend_spec]
    exact congrArg (fun k : U ⟶ Z => (ren k ⟨a, ha⟩).val) eq
  obtain ⟨z, hz, _⟩ := hF U W i y' compat
  refine ⟨z, ?_⟩
  rw [← seed_inc F (le_join_left U V) z]
  exact (congrArg (seed F W) hz).trans e

private theorem hom_act {X Y : Action (Type u) (SortedPerm s)} (f : X ⟶ Y)
    (p : SortedPerm s) (x : X.V) : f.hom (act X p x) = act Y p (f.hom x) :=
  congrArg (fun k : X.V ⟶ Y.V => k x) (f.comm p)

private def sectionsFunctor (s : A → S) : Nominal s ⥤ AtomicSheaves s where
  obj X := ⟨supportedSections X.obj, supportedSections_atomic X.obj⟩
  map {X Y} f := ObjectProperty.homMk
    { app := fun U => ↾fun (x : sections X.obj U) => ⟨f.hom.hom x.val, fun p hp => by
        change act Y.obj p (f.hom.hom x.val) = f.hom.hom x.val
        exact (hom_act f.hom p x.val).symm.trans
          (congrArg (fun y : X.obj.V => f.hom.hom y) (x.property p hp))⟩
      naturality := by
        intro U V g
        ext x
        apply Subtype.ext
        exact hom_act f.hom (extend g) x.val }
  map_id X := by
    apply ObjectProperty.hom_ext
    ext U x
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext U x
    apply Subtype.ext
    rfl

private abbrev evalNat {X Y : Action (Type u) (SortedPerm s)}
    (η : supportedSections X ⟶ supportedSections Y) (U : Context s) (x : X.V)
    (hx : Supports X U.atoms x) : Y.V := (η.app U ⟨x, hx⟩).val

private theorem evalNat_ren {X Y : Action (Type u) (SortedPerm s)}
    (η : supportedSections X ⟶ supportedSections Y) {U V : Context s} (f : U ⟶ V)
    (p : SortedPerm s) (hp : ∀ a : U, atom p a = (ren f a).val)
    (x : X.V) (hx : Supports X U.atoms x) :
    evalNat η V (act X p x) (move_support hx p (fun a => hp a ▸ (ren f a).property)) =
      act Y p (evalNat η U x hx) := by
  let a : sections X U := ⟨x, hx⟩
  let b : sections X V := ⟨act X p x, move_support hx p (fun a => hp a ▸ (ren f a).property)⟩
  let c : sections Y U := η.app U a
  have e : sectionMap X f a = b := Subtype.ext (sectionMap_val X f a p hp)
  calc
    (η.app V b).val = (η.app V (sectionMap X f a)).val :=
      congrArg (fun z : sections X V => (η.app V z).val) e.symm
    _ = (sectionMap Y f c).val :=
      congrArg (fun z : sections Y V => z.val) (η.naturality_apply f a)
    _ = act Y p c.val := sectionMap_val Y f c p hp

private theorem evalNat_indep {X Y : Action (Type u) (SortedPerm s)}
    (η : supportedSections X ⟶ supportedSections Y) (U V : Context s) (x : X.V)
    (hU : Supports X U.atoms x) (hV : Supports X V.atoms x) :
    evalNat η U x hU = evalNat η V x hV := by
  have hl := evalNat_ren η (inc (le_join_left U V)) 1 (fun _ => rfl) x hU
  have hr := evalNat_ren η (inc (le_join_right U V)) 1 (fun _ => rfl) x hV
  simpa only [act_one] using hl.symm.trans hr

private def evalGlobal {X Y : Nominal s}
    (η : supportedSections X.obj ⟶ supportedSections Y.obj) (x : X.obj.V) : Y.obj.V :=
  evalNat η ⟨(X.property x).choose⟩ x (X.property x).choose_spec

private theorem evalGlobal_at {X Y : Nominal s}
    (η : supportedSections X.obj ⟶ supportedSections Y.obj) (U : Context s) (x : X.obj.V)
    (hx : Supports X.obj U.atoms x) : evalGlobal η x = evalNat η U x hx :=
  evalNat_indep η ⟨(X.property x).choose⟩ U x (X.property x).choose_spec hx

private def sectionsPreimage {X Y : Nominal s}
    (η : (sectionsFunctor s).obj X ⟶ (sectionsFunctor s).obj Y) : X ⟶ Y :=
  ObjectProperty.homMk
    { hom := ↾evalGlobal η.hom
      comm := by
        intro p
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨U, hU⟩ := X.property x
        change evalGlobal η.hom (act X.obj p x) = act Y.obj p (evalGlobal η.hom x)
        rw [evalGlobal_at η.hom ⟨U⟩ x hU,
          evalGlobal_at η.hom (moved p ⟨U⟩) (act X.obj p x) (move_support hU p (mem_moved p))]
        exact evalNat_ren η.hom (renMove p ⟨U⟩) p (fun _ => rfl) x hU }

private theorem sections_full (s : A → S) : (sectionsFunctor s).Full where
  map_surjective {X Y} η := by
    refine ⟨sectionsPreimage η, ?_⟩
    apply ObjectProperty.hom_ext
    ext U x
    apply Subtype.ext
    exact evalGlobal_at η.hom U x.val x.property

private theorem sections_faithful (s : A → S) : (sectionsFunctor s).Faithful where
  map_injective {X Y f g} h := by
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨U, hU⟩ := X.property x
    exact congrArg (fun η : (sectionsFunctor s).obj X ⟶ (sectionsFunctor s).obj Y =>
      (η.hom.app ⟨U⟩ ⟨x, hU⟩).val) h

private def seedIso (F : AtomicSheaves s) : F.obj ≅ supportedSections (germAction F.obj) :=
  NatIso.ofComponents (fun U => (Equiv.ofBijective
    (fun x : F.obj.obj U => (⟨seed F.obj U x, seed_support F.obj U x⟩ : sections (germAction F.obj) U))
    ⟨fun _ _ e => injective_seed F.property U (congrArg Subtype.val e),
      fun y => by
        obtain ⟨x, hx⟩ := exists_seed F.property U y.val y.property
        exact ⟨x, Subtype.ext hx⟩⟩).toIso) (by
    intro U V f
    ext x
    apply Subtype.ext
    change seed F.obj V (F.obj.map f x) = moveGerm F.obj (extend f) (seed F.obj U x)
    exact (move_seed F.obj (extend f) f x (extend_spec f)).symm)

private theorem sections_essSurj (s : A → S) : (sectionsFunctor s).EssSurj where
  mem_essImage F := ⟨nominalGerms F.obj, ⟨ObjectProperty.isoMk _ (seedIso F).symm⟩⟩

private def nominalEquiv (s : A → S) : Nominal s ≌ AtomicSheaves s := by
  letI : (sectionsFunctor s).IsEquivalence :=
    ⟨sections_faithful s, sections_full s, sections_essSurj s⟩
  exact (sectionsFunctor s).asEquivalence

open Opposite GrothendieckTopology

private theorem contextOre (s : A → S) : RightOreCondition (Context s)ᵒᵖ := by
  intro U V W f g
  let p := extend f.unop * (extend g.unop)⁻¹
  let Z := join V.unop (moved p W.unop)
  let j : V.unop ⟶ Z := inc (le_join_left _ _)
  let k : W.unop ⟶ Z := restrictPerm p W.unop Z (fun a => le_join_right _ _ (mem_moved p a))
  have e : f.unop ≫ j = g.unop ≫ k := ren_ext fun a => by
    change (ren f.unop a).val = atom p (ren g.unop a).val
    rw [← extend_spec g.unop a]
    simpa [p] using (extend_spec f.unop a).symm
  exact ⟨op Z, j.op, k.op, congrArg Quiver.Hom.op e⟩

private theorem singleton_iff (F : Presheaf s) :
    Atomic F ↔ ∀ {U V : (Context s)ᵒᵖ} (f : V ⟶ U),
      Presieve.IsSheafFor (unopUnop (Context s) ⋙ F) (Presieve.singleton f) := by
  constructor
  · intro h U V f
    rw [Presieve.isSheafFor_singleton]
    intro y comp
    apply h U.unop V.unop f.unop y
    intro W g k eq
    exact comp g.op k.op (congrArg Quiver.Hom.op eq)
  · intro h U V f y comp
    apply (Presieve.isSheafFor_singleton.mp (h f.op)) y
    intro W g k eq
    exact comp W.unop g.unop k.unop (congrArg Quiver.Hom.unop eq)

private theorem sheaf_iff_atomic (F : Presheaf s) :
    CategoryTheory.Presheaf.IsSheaf (atomic (contextOre s)) (unopUnop (Context s) ⋙ F) ↔ Atomic F := by
  rw [isSheaf_iff_isSheaf_of_type, singleton_iff]
  constructor
  · intro h U V f
    exact h.isSheafFor _ ⟨V, f, Sieve.le_generate _ _ _ (Presieve.singleton_self f)⟩
  · intro h U R hR
    obtain ⟨V, f, hf⟩ := hR
    let T := Sieve.generate (Presieve.singleton f)
    have hT : T ≤ R := (Sieve.generate_le_iff _ _).mpr (by
      rintro Z g ⟨⟩
      exact hf)
    refine Presieve.isSheafFor_subsieve_aux _ hT ((Presieve.isSheafFor_iff_generate _).mp (h f)) ?_
    intro W g _ x a b ha hb
    obtain ⟨Z, j, k, e⟩ := contextOre s g f
    have hj : T.pullback g j := by
      change T (j ≫ g)
      rw [e]
      exact T.downward_closed (Sieve.le_generate _ _ _ (Presieve.singleton_self f)) k
    exact (Presieve.isSeparatedFor_singleton.mp (h j).isSeparatedFor) ((ha j hj).trans (hb j hj).symm)

private def atomicToSheaves (s : A → S) : AtomicSheaves s ⥤ Sheaf (atomic (contextOre s)) (Type u) where
  obj F := ⟨unopUnop (Context s) ⋙ F.obj, (sheaf_iff_atomic F.obj).mpr F.property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft (unopUnop (Context s)) f.hom)

private def sheavesToAtomic (s : A → S) : Sheaf (atomic (contextOre s)) (Type u) ⥤ AtomicSheaves s where
  obj F := ⟨opOp (Context s) ⋙ F.obj, (sheaf_iff_atomic _).mp F.property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft (opOp (Context s)) f.hom)

private def atomicEquiv (s : A → S) : AtomicSheaves s ≌ Sheaf (atomic (contextOre s)) (Type u) := by
  refine CategoryTheory.Equivalence.mk (atomicToSheaves s) (sheavesToAtomic s) ?_ ?_
  all_goals
    refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (Iso.refl F.obj)) ?_
    intro X Y f
    apply ObjectProperty.hom_ext
    change f.hom ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.hom
    simp

private def contextInclusion (s : A → S) : Context s ⥤ SortedContext.{u, v} S where
  obj U := ⟨U, inferInstance, fun a => s a.val⟩
  map f := f

private theorem context_full (s : A → S) : (contextInclusion s).Full where
  map_surjective f := ⟨f, rfl⟩

private theorem context_faithful (s : A → S) : (contextInclusion s).Faithful where
  map_injective h := h

-- Use a finite enumeration and distinct atoms in each sort to realize any context.
private theorem context_essSurj (s : A → S) (inf : ∀ t, Set.Infinite {a : A | s a = t}) :
    (contextInclusion s).EssSurj where
  mem_essImage U := by
    classical
    letI : Finite U := U.finite
    obtain ⟨n, ⟨code⟩⟩ := Finite.exists_equiv_fin U
    let embed (t : S) := Set.Infinite.natEmbedding _ (inf t)
    let e (a : U) : A := (embed (U.sort a) (code a).val).val
    have he (a : U) : s (e a) = U.sort a := (embed (U.sort a) (code a).val).property
    have hinj : Function.Injective e := by
      intro a b h
      have eq : U.sort a = U.sort b := (he a).symm.trans ((congrArg s h).trans (he b))
      change (embed (U.sort a) (code a).val).val = (embed (U.sort b) (code b).val).val at h
      rw [eq] at h
      exact code.injective (Fin.ext ((embed (U.sort b)).injective (Subtype.ext h)))
    letI := Fintype.ofFinite U
    let V : Context s := ⟨Finset.univ.map ⟨e, hinj⟩⟩
    let k : U ≃ V := Equiv.ofBijective (fun a => ⟨e a, Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) (by
      refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), ?_⟩
      intro a
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp a.property
      exact ⟨b, Subtype.ext hb⟩)
    have hk (a : U) : s (k a).val = U.sort a := he a
    have hk' (a : V) : U.sort (k.symm a) = s a.val := by
      rw [← hk, Equiv.apply_symm_apply]
    let f : (contextInclusion s).obj V ⟶ U := ⟨k.symm.toEmbedding, hk'⟩
    let g : U ⟶ (contextInclusion s).obj V := ⟨k.toEmbedding, hk⟩
    refine ⟨V, ⟨⟨f, g, ?_, ?_⟩⟩⟩
    · exact Subtype.ext (Function.Embedding.ext (fun a => k.apply_symm_apply a))
    · exact Subtype.ext (Function.Embedding.ext (fun a => k.symm_apply_apply a))

private def contextEquiv (s : A → S) (inf : ∀ t, Set.Infinite {a : A | s a = t}) :
    Context s ≌ SortedContext.{u, v} S := by
  letI : (contextInclusion s).IsEquivalence :=
    ⟨context_faithful s, context_full s, context_essSurj s inf⟩
  exact (contextInclusion s).asEquivalence

private theorem ore_of_equiv {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (h : RightOreCondition C) : RightOreCondition D := by
  intro X Y Z f g
  obtain ⟨W, j, k, hjk⟩ := h (e.inverse.map f) (e.inverse.map g)
  refine ⟨e.functor.obj W, e.functor.map j ≫ e.counit.app Y,
    e.functor.map k ≫ e.counit.app Z, ?_⟩
  have natural {P Q : D} (a : P ⟶ Q) :
      e.functor.map (e.inverse.map a) ≫ e.counit.app Q = e.counit.app P ≫ a :=
    e.counit.naturality a
  rw [Category.assoc, Category.assoc, ← natural f, ← natural g,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hjk]

private def sheafEquiv {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (hC : RightOreCondition C) (hD : RightOreCondition D) :
    Sheaf (atomic hC) (Type u) ≌ Sheaf (atomic hD) (Type u) := by
  letI : e.inverse.IsDenseSubsite (atomic hD) (atomic hC) :=
    { functorPushforward_mem_iff := by
        intro X R
        constructor
        · rintro ⟨_, _, Y, f, _, hf, _⟩
          exact ⟨Y, f, hf⟩
        · rintro ⟨Y, f, hf⟩
          exact ⟨_, e.inverse.map f, Y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩ }
  exact e.sheafCongr _ _ _

private theorem sorted_nominal_sheaves (s : A → S) (inf : ∀ t, Set.Infinite {a : A | s a = t}) :
    ∃ h : RightOreCondition (SortedContext.{u, v} S)ᵒᵖ,
      Nonempty (Nominal s ≌ Sheaf (atomic h) (Type u)) := by
  let e := (contextEquiv s inf).op
  let h : RightOreCondition (SortedContext.{u, v} S)ᵒᵖ := ore_of_equiv e (contextOre s)
  exact ⟨h, ⟨(nominalEquiv s).trans ((atomicEquiv s).trans (sheafEquiv e (contextOre s) h))⟩⟩

end
end OMA.P_mo_224882

theorem OMA.solution : type_of% @OMA.S_mo_224882.main := by
  intro A S s hs
  exact OMA.P_mo_224882.sorted_nominal_sheaves s hs
