import OMAStatements.S_mo_42030

namespace OMA.P_mo_42030

open OMA.S_mo_42030

/-! ### Part 1: Basic Groupoid Laws & Extensionality -/

private theorem Grpd.inv_id (G : Grpd) (x : G.Obj) : G.inv (G.id x) = G.id x := by
  have h := G.comp_inv (G.id x)
  rw [G.id_comp] at h
  exact h

private theorem Grpd.cancel_left {G : Grpd} {x y z : G.Obj}
    (f : G.Mor x y) {g1 g2 : G.Mor y z} (h : G.comp f g1 = G.comp f g2) : g1 = g2 := by
  have h1 := congrArg (G.comp (G.inv f)) h
  rw [← G.assoc, ← G.assoc, G.inv_comp, G.id_comp, G.id_comp] at h1
  exact h1

private theorem Grpd.cancel_right {G : Grpd} {x y z : G.Obj}
    {f1 f2 : G.Mor x y} (g : G.Mor y z) (h : G.comp f1 g = G.comp f2 g) : f1 = f2 := by
  have h1 := congrArg (fun k => G.comp k (G.inv g)) h
  rw [G.assoc, G.assoc, G.comp_inv, G.comp_id, G.comp_id] at h1
  exact h1

private theorem Grpd.inv_unique {G : Grpd} {x y : G.Obj}
    (f : G.Mor x y) (g : G.Mor y x) (h : G.comp f g = G.id x) : g = G.inv f := by
  apply Grpd.cancel_left f
  rw [h, G.comp_inv]

private theorem Grpd.inv_inv {G : Grpd} {x y : G.Obj} (f : G.Mor x y) :
    G.inv (G.inv f) = f := by
  symm
  apply Grpd.inv_unique
  exact G.inv_comp f

private theorem Grpd.inv_comp_eq {G : Grpd} {x y z : G.Obj}
    (f : G.Mor x y) (g : G.Mor y z) :
    G.inv (G.comp f g) = G.comp (G.inv g) (G.inv f) := by
  symm
  apply Grpd.inv_unique
  rw [G.assoc, ← G.assoc g (G.inv g), G.comp_inv, G.id_comp, G.comp_inv]

private theorem GrpdFun.map_inv {G H : Grpd} (F : GrpdFun G H) {x y : G.Obj} (f : G.Mor x y) :
    F.map (G.inv f) = H.inv (F.map f) := by
  apply Grpd.inv_unique
  rw [← F.map_comp, G.comp_inv, F.map_id]

private theorem eqToMor_inv {G : Grpd} {x y : G.Obj} (h : x = y) :
    G.inv (eqToMor h) = eqToMor h.symm := by
  cases h; exact Grpd.inv_id G x

private theorem GrpdNat.ext {G H : Grpd} {F E : GrpdFun G H}
    {η1 η2 : GrpdNat F E} (h : ∀ x, η1.app x = η2.app x) : η1 = η2 := by
  cases η1; cases η2; congr; funext x; exact h x

private theorem StrNat.ext {C : SmallCat} {P Q : StrPSh C}
    {α β : StrNat P Q} (h : α.comp = β.comp) : α = β := by
  cases α; cases β; cases h; rfl

private theorem StrMod.ext {C : SmallCat} {P Q : StrPSh C} {α β : StrNat P Q}
    {μ1 μ2 : StrMod α β} (h : ∀ c x, (μ1.atObj c).app x = (μ2.atObj c).app x) : μ1 = μ2 := by
  cases μ1; cases μ2; congr; funext c; exact GrpdNat.ext (h c)

private theorem PsMod.ext {C : SmallCat} {P Q : PsPSh C} {α β : PsNat P Q}
    {μ1 μ2 : PsMod α β} (h : ∀ c x, (μ1.atObj c).app x = (μ2.atObj c).app x) : μ1 = μ2 := by
  cases μ1; cases μ2; congr; funext c; exact GrpdNat.ext (h c)

private theorem StrPsCoconeMod.ext {J C : SmallCat} {F : StrDiag J C} {G : StrPSh C}
    {θ η : StrPsCocone F G} {μ1 μ2 : StrPsCoconeMod θ η}
    (h : ∀ j c x, ((μ1.atLeg j).atObj c).app x = ((μ2.atLeg j).atObj c).app x) :
    μ1 = μ2 := by
  cases μ1; cases μ2; congr; funext j; exact StrMod.ext (h j)

private theorem PsPsCoconeMod.ext {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    {θ η : PsPsCocone F G} {μ1 μ2 : PsPsCoconeMod θ η}
    (h : ∀ j c x, ((μ1.atLeg j).atObj c).app x = ((μ2.atLeg j).atObj c).app x) :
    μ1 = μ2 := by
  cases μ1; cases μ2; congr; funext j; exact PsMod.ext (h j)

/-! ### Part 2: Faithfulness on 1-Cells, Full Faithfulness on 2-Cells, Non-Fullness on 1-Cells -/

private theorem inclNat_inj (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q)
    (h : inclNat α = inclNat β) : α = β := by
  apply StrNat.ext
  exact congrArg PsNat.comp h

private theorem inclMod_bijective (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q) :
    Function.Bijective (inclMod (α := α) (β := β)) := by
  constructor
  · intro μ1 μ2 h
    apply StrMod.ext
    intro c x
    exact congrArg (fun ν => (ν.atObj c).app x) h
  · intro ν
    exact ⟨⟨ν.atObj, ν.mod_coh⟩, rfl⟩

/-- Delooping groupoid B(Z/2Z): one object `Unit`, morphisms `Bool` under `xor`. -/
private def BZ2 : Grpd where
  Obj := Unit
  Mor := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  inv := fun a => a
  comp_inv := fun a => by cases a <;> rfl
  inv_comp := fun a => by cases a <;> rfl

/-- Constant strict presheaf with value B(Z/2Z) on walkArrow. -/
private def constBZ2 : StrPSh walkArrow where
  obj := fun _ => BZ2
  map := fun _ => GrpdFun.idFun BZ2
  map_id_obj := fun _ _ => rfl
  map_id_mor := fun _ {_ _} φ => by cases φ <;> rfl
  map_comp_obj := fun _ _ _ => rfl
  map_comp_mor := fun {_ _ _} _ _ {_ _} φ => by cases φ <;> rfl

/-- Non-strict pseudonatural endomorphism of constBZ2 on walkArrow:
    identity on objects/fibers, with non-identity coherence iso `true` on `false -> true`. -/
private def twistNat : PsNat (inclObj constBZ2) (inclObj constBZ2) where
  comp := fun _ => GrpdFun.idFun BZ2
  coh := fun {c' c} _ _ => xor (c' : Bool) (c : Bool)
  coh_nat := fun {c' c} _ {_ _} φ => by
    change xor φ (xor (c' : Bool) (c : Bool)) = xor (xor (c' : Bool) (c : Bool)) φ
    cases c' <;> cases c <;> cases φ <;> rfl
  coh_id := fun c _ => by
    change xor (xor (c : Bool) (c : Bool)) false = false
    cases c <;> rfl
  coh_comp := fun {c'' c' c} f g _ => by
    change xor (xor (c'' : Bool) (c : Bool)) false =
      xor false (xor (xor (c' : Bool) (c : Bool)) (xor (c'' : Bool) (c' : Bool)))
    cases c'' <;> cases c' <;> cases c <;> rfl

private theorem inclNat_not_full :
    ∃ (P Q : StrPSh walkArrow) (α : PsNat (inclObj P) (inclObj Q)),
      ∀ (β : StrNat P Q), inclNat β ≠ α := by
  refine ⟨constBZ2, constBZ2, twistNat, ?_⟩
  intro β h
  have hcoh := congrArg (fun (γ : PsNat (inclObj constBZ2) (inclObj constBZ2)) =>
    γ.coh (⟨Or.inr ⟨rfl, rfl⟩⟩ : walkArrow.Mor false true) ()) h
  change false = true at hcoh
  exact Bool.noConfusion hcoh

/-! ### Part 3: Pointwise Grothendieck-Localized Bicolimit in StrPSh C and PsPSh C -/

private abbrev BicolimObj {J C : SmallCat} (F : StrDiag J C) (c : C.Obj) : Type :=
  (j : J.Obj) × ((F.obj j).obj c).Obj

private inductive RawMor {J C : SmallCat} (F : StrDiag J C) (c : C.Obj) :
    BicolimObj F c → BicolimObj F c → Type where
  | id (a : BicolimObj F c) : RawMor F c a a
  | fib {j : J.Obj} {x y : ((F.obj j).obj c).Obj} (φ : ((F.obj j).obj c).Mor x y) :
      RawMor F c ⟨j, x⟩ ⟨j, y⟩
  | base {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
      (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
      RawMor F c ⟨j, x⟩ ⟨j', y⟩
  | baseInv {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
      (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
      RawMor F c ⟨j', y⟩ ⟨j, x⟩
  | comp {a b d : BicolimObj F c} (p : RawMor F c a b) (q : RawMor F c b d) :
      RawMor F c a d

private inductive MorRel {J C : SmallCat} (F : StrDiag J C) (c : C.Obj) :
    {a b : BicolimObj F c} → RawMor F c a b → RawMor F c a b → Prop where
  | refl {a b} (p : RawMor F c a b) : MorRel F c p p
  | symm {a b} {p q : RawMor F c a b} : MorRel F c p q → MorRel F c q p
  | trans {a b} {p q r : RawMor F c a b} : MorRel F c p q → MorRel F c q r → MorRel F c p r
  | cong {a b d} {p1 p2 : RawMor F c a b} {q1 q2 : RawMor F c b d} :
      MorRel F c p1 p2 → MorRel F c q1 q2 → MorRel F c (.comp p1 q1) (.comp p2 q2)
  | id_comp {a b} (p : RawMor F c a b) : MorRel F c (.comp (.id a) p) p
  | comp_id {a b} (p : RawMor F c a b) : MorRel F c (.comp p (.id b)) p
  | assoc {a b d e} (p : RawMor F c a b) (q : RawMor F c b d) (r : RawMor F c d e) :
      MorRel F c (.comp (.comp p q) r) (.comp p (.comp q r))
  | fib_id {j} (x : ((F.obj j).obj c).Obj) :
      MorRel F c (.fib (((F.obj j).obj c).id x)) (.id ⟨j, x⟩)
  | fib_comp {j} {x y z : ((F.obj j).obj c).Obj}
      (φ : ((F.obj j).obj c).Mor x y) (ψ : ((F.obj j).obj c).Mor y z) :
      MorRel F c (.fib (((F.obj j).obj c).comp φ ψ)) (.comp (.fib φ) (.fib ψ))
  | base_inv_right {j j'} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
      (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
      MorRel F c (.comp (.base u x y h) (.baseInv u x y h)) (.id ⟨j, x⟩)
  | base_inv_left {j j'} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
      (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
      MorRel F c (.comp (.baseInv u x y h) (.base u x y h)) (.id ⟨j', y⟩)
  | base_id {j} (x : ((F.obj j).obj c).Obj) :
      MorRel F c (.base (J.id j) x x (F.map_id_obj j c x)) (.id ⟨j, x⟩)
  | base_comp {j j' j''} (u : J.Mor j j') (v : J.Mor j' j'')
      (x : ((F.obj j).obj c).Obj) (y : ((F.obj j').obj c).Obj)
      (z : ((F.obj j'').obj c).Obj)
      (hu : ((F.map u).comp c).obj x = y)
      (hv : ((F.map v).comp c).obj y = z)
      (huv : ((F.map (J.comp u v)).comp c).obj x = z) :
      MorRel F c (.comp (.base u x y hu) (.base v y z hv)) (.base (J.comp u v) x z huv)
  | base_nat {j j'} (u : J.Mor j j') {x1 x2 : ((F.obj j).obj c).Obj}
      (φ : ((F.obj j).obj c).Mor x1 x2) :
      MorRel F c
        (.comp (.fib φ) (.base u x2 _ rfl))
        (.comp (.base u x1 _ rfl) (.fib (((F.map u).comp c).map φ)))

private def rawInv {J C : SmallCat} {F : StrDiag J C} {c : C.Obj} :
    {a b : BicolimObj F c} → RawMor F c a b → RawMor F c b a
  | _, _, .id a => .id a
  | _, _, .fib φ => .fib (((F.obj _).obj c).inv φ)
  | _, _, .base u x y h => .baseInv u x y h
  | _, _, .baseInv u x y h => .base u x y h
  | _, _, .comp p q => .comp (rawInv q) (rawInv p)

private theorem rawInv_respects {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {a b : BicolimObj F c} {p q : RawMor F c a b} (h : MorRel F c p q) :
    MorRel F c (rawInv p) (rawInv q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong _ _ ih1 ih2 => exact .cong ih2 ih1
  | id_comp p => exact .comp_id (rawInv p)
  | comp_id p => exact .id_comp (rawInv p)
  | assoc p q r => exact .symm (.assoc (rawInv r) (rawInv q) (rawInv p))
  | fib_id x =>
    dsimp only [rawInv]
    rw [Grpd.inv_id]
    exact .fib_id x
  | fib_comp φ ψ =>
    dsimp only [rawInv]
    rw [Grpd.inv_comp_eq]
    exact .fib_comp _ _
  | base_inv_right u x y h => exact .base_inv_right u x y h
  | base_inv_left u x y h => exact .base_inv_left u x y h
  | base_id x =>
    dsimp only [rawInv]
    have h1 := MorRel.base_id (F := F) (c := c) x
    have h2 := MorRel.cong (MorRel.refl (.baseInv (J.id _) x x (F.map_id_obj _ c x))) h1
    exact MorRel.trans (.symm (.comp_id _)) (.trans (.symm h2) (.base_inv_left _ x x _))
  | base_comp u v x y z hu hv huv =>
    dsimp only [rawInv]
    have hstep := MorRel.base_comp (F := F) (c := c) u v x y z hu hv huv
    have h1 : MorRel F c
        (.comp (.comp (.baseInv v y z hv) (.baseInv u x y hu)) (.base (J.comp u v) x z huv))
        (.id ⟨_, z⟩) := by
      apply MorRel.trans (.cong (.refl _) (.symm hstep))
      apply MorRel.trans (.assoc _ _ _)
      apply MorRel.trans (.cong (.refl _) (.symm (.assoc _ _ _)))
      apply MorRel.trans (.cong (.refl _) (.cong (.base_inv_left u x y hu) (.refl _)))
      apply MorRel.trans (.cong (.refl _) (.id_comp _))
      exact .base_inv_left v y z hv
    have h2 := MorRel.cong h1 (.refl (.baseInv (J.comp u v) x z huv))
    exact MorRel.trans (.symm (.comp_id _))
      (.trans (.cong (.refl _) (.symm (.base_inv_right (J.comp u v) x z huv)))
        (.trans (.symm (.assoc _ _ _)) (.trans h2 (.id_comp _))))
  | base_nat u φ =>
    dsimp only [rawInv]
    have hnat := MorRel.base_nat (F := F) (c := c) u (((F.obj _).obj c).inv φ)
    rw [GrpdFun.map_inv] at hnat
    have hL : MorRel F c
        (.comp (.baseInv u _ _ rfl) (.comp (.fib (((F.obj _).obj c).inv φ)) (.base u _ _ rfl)))
        (.fib (((F.obj _).obj c).inv (((F.map u).comp c).map φ))) := by
      apply MorRel.trans (.cong (.refl _) hnat)
      apply MorRel.trans (.symm (.assoc _ _ _))
      apply MorRel.trans (.cong (.base_inv_left u _ _ rfl) (.refl _))
      exact .id_comp _
    have hR := MorRel.cong hL (.refl (.baseInv u _ _ rfl))
    apply MorRel.trans (.symm (.comp_id _))
    apply MorRel.trans (.cong (.refl _) (.symm (.base_inv_right u _ _ rfl)))
    apply MorRel.trans (.symm (.assoc _ _ _))
    apply MorRel.trans (.cong (.assoc _ _ _) (.refl _))
    exact hR

private theorem rawInv_comp_right {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {a b : BicolimObj F c} (p : RawMor F c a b) :
    MorRel F c (.comp p (rawInv p)) (.id a) := by
  induction p with
  | id a => exact .id_comp (.id a)
  | fib φ =>
    dsimp only [rawInv]
    apply MorRel.trans (.symm (.fib_comp φ _))
    rw [((F.obj _).obj c).comp_inv]
    exact .fib_id _
  | base u x y h => exact .base_inv_right u x y h
  | baseInv u x y h => exact .base_inv_left u x y h
  | comp p q ihp ihq =>
    dsimp only [rawInv]
    apply MorRel.trans (.assoc p q _)
    apply MorRel.trans (.cong (.refl p) (.symm (.assoc q (rawInv q) (rawInv p))))
    apply MorRel.trans (.cong (.refl p) (.cong ihq (.refl (rawInv p))))
    apply MorRel.trans (.cong (.refl p) (.id_comp (rawInv p)))
    exact ihp

private theorem rawInv_comp_left {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {a b : BicolimObj F c} (p : RawMor F c a b) :
    MorRel F c (.comp (rawInv p) p) (.id b) := by
  induction p with
  | id a => exact .id_comp (.id a)
  | fib φ =>
    dsimp only [rawInv]
    apply MorRel.trans (.symm (.fib_comp _ φ))
    rw [((F.obj _).obj c).inv_comp]
    exact .fib_id _
  | base u x y h => exact .base_inv_left u x y h
  | baseInv u x y h => exact .base_inv_right u x y h
  | comp p q ihp ihq =>
    dsimp only [rawInv]
    apply MorRel.trans (.assoc (rawInv q) (rawInv p) _)
    apply MorRel.trans (.cong (.refl (rawInv q)) (.symm (.assoc (rawInv p) p q)))
    apply MorRel.trans (.cong (.refl (rawInv q)) (.cong ihp (.refl q)))
    apply MorRel.trans (.cong (.refl (rawInv q)) (.id_comp q))
    exact ihq

private abbrev bicolimGrpd {J C : SmallCat} (F : StrDiag J C) (c : C.Obj) : Grpd where
  Obj := BicolimObj F c
  Mor := fun a b => Quot (MorRel F c (a := a) (b := b))
  id := fun a => Quot.mk _ (.id a)
  comp := fun p q =>
    Quot.liftOn₂ p q (fun p' q' => Quot.mk _ (.comp p' q'))
      (fun _ _ _ h => Quot.sound (.cong (.refl _) h))
      (fun _ _ _ h => Quot.sound (.cong h (.refl _)))
  id_comp := fun p => by
    induction p using Quot.ind with | _ p' => exact Quot.sound (MorRel.id_comp p')
  comp_id := fun p => by
    induction p using Quot.ind with | _ p' => exact Quot.sound (MorRel.comp_id p')
  assoc := fun p q r => by
    induction p using Quot.ind with | _ p' =>
    induction q using Quot.ind with | _ q' =>
    induction r using Quot.ind with | _ r' =>
    exact Quot.sound (MorRel.assoc p' q' r')
  inv := fun p => Quot.liftOn p (fun p' => Quot.mk _ (rawInv p'))
    (fun _ _ h => Quot.sound (rawInv_respects h))
  comp_inv := fun p => by
    induction p using Quot.ind with | _ p' => exact Quot.sound (rawInv_comp_right p')
  inv_comp := fun p => by
    induction p using Quot.ind with | _ p' => exact Quot.sound (rawInv_comp_left p')

private theorem bicolim_comp_mk {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {a b d : BicolimObj F c} (p : RawMor F c a b) (q : RawMor F c b d) :
    (bicolimGrpd F c).comp (Quot.mk _ p) (Quot.mk _ q) = Quot.mk _ (.comp p q) := rfl

private theorem bicolim_fib_comp {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j : J.Obj} {x y z : ((F.obj j).obj c).Obj}
    (φ : ((F.obj j).obj c).Mor x y) (ψ : ((F.obj j).obj c).Mor y z) :
    (bicolimGrpd F c).comp (Quot.mk _ (.fib φ)) (Quot.mk _ (.fib ψ)) =
    Quot.mk _ (.fib (((F.obj j).obj c).comp φ ψ)) :=
  (Quot.sound (.fib_comp φ ψ)).symm

private theorem bicolim_base_nat {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j j' : J.Obj} (u : J.Mor j j') {x1 x2 : ((F.obj j).obj c).Obj}
    (φ : ((F.obj j).obj c).Mor x1 x2) :
    (bicolimGrpd F c).comp (Quot.mk _ (.fib φ)) (Quot.mk _ (.base u x2 _ rfl)) =
    (bicolimGrpd F c).comp (Quot.mk _ (.base u x1 _ rfl))
      (Quot.mk _ (.fib (((F.map u).comp c).map φ))) :=
  Quot.sound (.base_nat u φ)

private theorem bicolim_base_inv_right {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
    (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
    (bicolimGrpd F c).comp (Quot.mk _ (.base u x y h)) (Quot.mk _ (.baseInv u x y h)) =
    (bicolimGrpd F c).id ⟨j, x⟩ :=
  Quot.sound (.base_inv_right u x y h)

private theorem bicolim_base_inv_left {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
    (y : ((F.obj j').obj c).Obj) (h : ((F.map u).comp c).obj x = y) :
    (bicolimGrpd F c).comp (Quot.mk _ (.baseInv u x y h)) (Quot.mk _ (.base u x y h)) =
    (bicolimGrpd F c).id ⟨j', y⟩ :=
  Quot.sound (.base_inv_left u x y h)

private theorem fib_eqToMor {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j : J.Obj} {x y : ((F.obj j).obj c).Obj} (h : x = y) :
    (Quot.mk (MorRel F c) (.fib (eqToMor h)) : (bicolimGrpd F c).Mor ⟨j, x⟩ ⟨j, y⟩) =
    eqToMor (G := bicolimGrpd F c) (congrArg (Sigma.mk j) h) := by
  cases h
  exact Quot.sound (.fib_id x)

private theorem base_change_target {J C : SmallCat} {F : StrDiag J C} {c : C.Obj}
    {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj)
    {y1 y2 : ((F.obj j').obj c).Obj} (h1 : ((F.map u).comp c).obj x = y1)
    (h2 : ((F.map u).comp c).obj x = y2) :
    (bicolimGrpd F c).comp (Quot.mk _ (.base u x y1 h1))
      (eqToMor (G := bicolimGrpd F c) (congrArg (Sigma.mk j') (h1.symm.trans h2))) =
    Quot.mk _ (.base u x y2 h2) := by
  cases h1; cases h2
  exact (bicolimGrpd F c).comp_id _

private abbrev mapBicolimObj {J C : SmallCat} (F : StrDiag J C)
    {c' c : C.Obj} (f : C.Mor c' c) (a : BicolimObj F c) : BicolimObj F c' :=
  ⟨a.1, ((F.obj a.1).map f).obj a.2⟩

private def mapRaw {J C : SmallCat} (F : StrDiag J C)
    {c' c : C.Obj} (f : C.Mor c' c) :
    {a b : BicolimObj F c} → RawMor F c a b → RawMor F c' (mapBicolimObj F f a) (mapBicolimObj F f b)
  | _, _, .id a => .id (mapBicolimObj F f a)
  | _, _, .fib φ => .fib (((F.obj _).map f).map φ)
  | _, _, .base u x y h =>
    .base u _ _ (((F.map u).nat_obj f x).symm.trans (congrArg ((F.obj _).map f).obj h))
  | _, _, .baseInv u x y h =>
    .baseInv u _ _ (((F.map u).nat_obj f x).symm.trans (congrArg ((F.obj _).map f).obj h))
  | _, _, .comp p q => .comp (mapRaw F f p) (mapRaw F f q)

private theorem mapRaw_quot_eq {J C : SmallCat} (F : StrDiag J C)
    {c' c : C.Obj} (f : C.Mor c' c)
    {a b : BicolimObj F c} {p q : RawMor F c a b} (h : MorRel F c p q) :
    (Quot.mk (MorRel F c') (mapRaw F f p) : (bicolimGrpd F c').Mor _ _) =
    Quot.mk (MorRel F c') (mapRaw F f q) := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 =>
    dsimp only [mapRaw]
    rw [← bicolim_comp_mk, ← bicolim_comp_mk, ih1, ih2]
  | id_comp _ => exact Quot.sound (.id_comp _)
  | comp_id _ => exact Quot.sound (.comp_id _)
  | assoc _ _ _ => exact Quot.sound (.assoc _ _ _)
  | fib_id x =>
    dsimp only [mapRaw]
    rw [((F.obj _).map f).map_id]
    exact Quot.sound (.fib_id _)
  | fib_comp φ ψ =>
    dsimp only [mapRaw]
    rw [((F.obj _).map f).map_comp]
    exact Quot.sound (.fib_comp _ _)
  | base_inv_right u x y h => exact Quot.sound (.base_inv_right u _ _ _)
  | base_inv_left u x y h => exact Quot.sound (.base_inv_left u _ _ _)
  | base_id x => exact Quot.sound (.base_id _)
  | base_comp u v x y z hu hv huv => exact Quot.sound (.base_comp u v _ _ _ _ _ _)
  | base_nat u φ =>
    rename_i j j' x1 x2
    change (bicolimGrpd F c').comp
        (Quot.mk _ (.fib (((F.obj j).map f).map φ)))
        (Quot.mk _ (.base u _ _ ((F.map u).nat_obj f x2).symm)) =
      (bicolimGrpd F c').comp
        (Quot.mk _ (.base u _ _ ((F.map u).nat_obj f x1).symm))
        (Quot.mk _ (.fib (((F.obj j').map f).map (((F.map u).comp c).map φ))))
    rw [← base_change_target u _ rfl ((F.map u).nat_obj f x2).symm,
        ← base_change_target u _ rfl ((F.map u).nat_obj f x1).symm,
        ← (bicolimGrpd F c').assoc,
        bicolim_comp_mk, Quot.sound (.base_nat u (((F.obj j).map f).map φ)), ← bicolim_comp_mk,
        (bicolimGrpd F c').assoc, (bicolimGrpd F c').assoc]
    congr 1
    rw [← fib_eqToMor ((F.map u).nat_obj f x2).symm, ← fib_eqToMor ((F.map u).nat_obj f x1).symm, bicolim_fib_comp, bicolim_fib_comp]
    congr 2
    have hnat := (F.map u).nat_mor f φ
    apply Grpd.cancel_left (eqToMor ((F.map u).nat_obj f x1))
    apply Grpd.cancel_right (eqToMor ((F.map u).nat_obj f x2))
    rw [((F.obj j').obj c').assoc, ((F.obj j').obj c').assoc, eqToMor_trans,
        ← ((F.obj j').obj c').assoc (eqToMor ((F.map u).nat_obj f x1)),
        ← ((F.obj j').obj c').assoc (eqToMor ((F.map u).nat_obj f x1)),
        eqToMor_trans]
    simp only [eqToMor, ((F.obj j').obj c').id_comp, ((F.obj j').obj c').comp_id]
    exact hnat.symm

private abbrev bicolimMap {J C : SmallCat} (F : StrDiag J C)
    {c' c : C.Obj} (f : C.Mor c' c) :
    GrpdFun (bicolimGrpd F c) (bicolimGrpd F c') where
  obj := mapBicolimObj F f
  map := fun p => Quot.liftOn p (fun p' => Quot.mk _ (mapRaw F f p'))
    (fun _ _ h => mapRaw_quot_eq F f h)
  map_id := fun _ => rfl
  map_comp := fun p q => by
    induction p using Quot.ind with | _ p' =>
    induction q using Quot.ind with | _ q' => rfl

private theorem bicolimMap_mk {J C : SmallCat} (F : StrDiag J C) {c' c : C.Obj}
    (f : C.Mor c' c) {a b : BicolimObj F c} (p : RawMor F c a b) :
    (bicolimMap F f).map (Quot.mk _ p) = Quot.mk _ (mapRaw F f p) := rfl

private theorem bicolimMap_id_mor {J C : SmallCat} (F : StrDiag J C) (c : C.Obj)
    {a b : BicolimObj F c} (p : (bicolimGrpd F c).Mor a b) :
    (bicolimGrpd F c).comp ((bicolimMap F (C.id c)).map p)
      (eqToMor (congrArg (Sigma.mk b.1) ((F.obj b.1).map_id_obj c b.2))) =
    (bicolimGrpd F c).comp
      (eqToMor (congrArg (Sigma.mk a.1) ((F.obj a.1).map_id_obj c a.2))) p := by
  induction p using Quot.ind with | _ p' =>
  induction p' with
  | id a =>
    change (bicolimGrpd F c).comp ((bicolimGrpd F c).id _) (eqToMor _) =
      (bicolimGrpd F c).comp (eqToMor _) ((bicolimGrpd F c).id _)
    rw [(bicolimGrpd F c).id_comp, (bicolimGrpd F c).comp_id]
  | fib φ =>
    rename_i j x y
    rw [bicolimMap_mk]
    dsimp only [mapRaw]
    rw [← fib_eqToMor ((F.obj j).map_id_obj c y), ← fib_eqToMor ((F.obj j).map_id_obj c x)]
    change (bicolimGrpd F c).comp (Quot.mk (MorRel F c) (.fib _)) (Quot.mk (MorRel F c) (.fib _)) =
      (bicolimGrpd F c).comp (Quot.mk (MorRel F c) (.fib _)) (Quot.mk (MorRel F c) (.fib _))
    rw [bicolim_fib_comp, bicolim_fib_comp]
    exact congrArg (fun k => Quot.mk (MorRel F c) (.fib k)) ((F.obj j).map_id_mor c φ)
  | base u x y h =>
    rename_i j j'
    cases h
    have h1 := (F.obj j).map_id_obj c x
    have h2 := (F.obj j').map_id_obj c (((F.map u).comp c).obj x)
    rw [bicolimMap_mk]
    change (bicolimGrpd F c).comp
        (Quot.mk (MorRel F c) (.base u (((F.obj j).map (C.id c)).obj x)
          (((F.obj j').map (C.id c)).obj (((F.map u).comp c).obj x))
          (((F.map u).nat_obj (C.id c) x).symm)))
        (eqToMor (congrArg (Sigma.mk j') h2)) =
      (bicolimGrpd F c).comp (eqToMor (congrArg (Sigma.mk j) h1))
        (Quot.mk (MorRel F c) (.base u x (((F.map u).comp c).obj x) rfl))
    rw [← fib_eqToMor h1, ← fib_eqToMor h2,
        ← base_change_target u (((F.obj j).map (C.id c)).obj x) rfl ((F.map u).nat_obj (C.id c) x).symm,
        (bicolimGrpd F c).assoc, ← fib_eqToMor ((F.map u).nat_obj (C.id c) x).symm, bicolim_fib_comp,
        bicolim_base_nat u (eqToMor h1), eqToMor_trans, eqToMor_map]
  | baseInv u x y h =>
    rename_i j j'
    have hbase : (bicolimGrpd F c).comp
        (Quot.mk _ (.base u (((F.obj j).map (C.id c)).obj x) (((F.obj j').map (C.id c)).obj y)
          (((F.map u).nat_obj (C.id c) x).symm.trans (congrArg ((F.obj j').map (C.id c)).obj h))))
        (eqToMor (congrArg (Sigma.mk j') ((F.obj j').map_id_obj c y))) =
      (bicolimGrpd F c).comp
        (eqToMor (congrArg (Sigma.mk j) ((F.obj j).map_id_obj c x)))
        (Quot.mk _ (.base u x y h)) := by
      cases h
      have h1 := (F.obj j).map_id_obj c x
      have h2 := (F.obj j').map_id_obj c (((F.map u).comp c).obj x)
      rw [← fib_eqToMor h1, ← fib_eqToMor h2,
          ← base_change_target u (((F.obj j).map (C.id c)).obj x) rfl ((F.map u).nat_obj (C.id c) x).symm,
          (bicolimGrpd F c).assoc, ← fib_eqToMor ((F.map u).nat_obj (C.id c) x).symm, bicolim_fib_comp,
          bicolim_base_nat u (eqToMor h1), eqToMor_trans, eqToMor_map]
    rw [bicolimMap_mk]
    dsimp only [mapRaw]
    apply Grpd.cancel_left (G := bicolimGrpd F c) (Quot.mk _ (.base u (((F.obj j).map (C.id c)).obj x)
      (((F.obj j').map (C.id c)).obj y)
      (((F.map u).nat_obj (C.id c) x).symm.trans (congrArg ((F.obj j').map (C.id c)).obj h))))
    apply Grpd.cancel_right (G := bicolimGrpd F c) (Quot.mk _ (.base u x y h))
    rw [← (bicolimGrpd F c).assoc, ← (bicolimGrpd F c).assoc,
        bicolim_base_inv_right, (bicolimGrpd F c).id_comp,
        (bicolimGrpd F c).assoc, (bicolimGrpd F c).assoc,
        bicolim_base_inv_left, (bicolimGrpd F c).comp_id]
    exact hbase.symm
  | comp p1 p2 ih1 ih2 =>
    change (bicolimGrpd F c).comp
        ((bicolimGrpd F c).comp ((bicolimMap F (C.id c)).map (Quot.mk _ p1))
          ((bicolimMap F (C.id c)).map (Quot.mk _ p2)))
        (eqToMor _) =
      (bicolimGrpd F c).comp (eqToMor _)
        ((bicolimGrpd F c).comp (Quot.mk _ p1) (Quot.mk _ p2))
    rw [(bicolimGrpd F c).assoc, ih2, ← (bicolimGrpd F c).assoc, ih1, (bicolimGrpd F c).assoc]

private theorem bicolimMap_comp_mor {J C : SmallCat} (F : StrDiag J C)
    {c'' c' c : C.Obj} (f : C.Mor c'' c') (g : C.Mor c' c)
    {a b : BicolimObj F c} (p : (bicolimGrpd F c).Mor a b) :
    (bicolimGrpd F c'').comp ((bicolimMap F (C.comp f g)).map p)
      (eqToMor (congrArg (Sigma.mk b.1) ((F.obj b.1).map_comp_obj f g b.2))) =
    (bicolimGrpd F c'').comp
      (eqToMor (congrArg (Sigma.mk a.1) ((F.obj a.1).map_comp_obj f g a.2)))
      ((bicolimMap F f).map ((bicolimMap F g).map p)) := by
  induction p using Quot.ind with | _ p' =>
  induction p' with
  | id a =>
    change (bicolimGrpd F c'').comp ((bicolimGrpd F c'').id _) (eqToMor _) =
      (bicolimGrpd F c'').comp (eqToMor _) ((bicolimGrpd F c'').id _)
    rw [(bicolimGrpd F c'').id_comp, (bicolimGrpd F c'').comp_id]
  | fib φ =>
    rename_i j x y
    rw [bicolimMap_mk, bicolimMap_mk]
    change (bicolimGrpd F c'').comp
        (Quot.mk (MorRel F c'') (.fib (((F.obj j).map (C.comp f g)).map φ)))
        (eqToMor (congrArg (Sigma.mk j) ((F.obj j).map_comp_obj f g y))) =
      (bicolimGrpd F c'').comp
        (eqToMor (congrArg (Sigma.mk j) ((F.obj j).map_comp_obj f g x)))
        (Quot.mk (MorRel F c'') (.fib (((F.obj j).map f).map (((F.obj j).map g).map φ))))
    rw [← fib_eqToMor ((F.obj j).map_comp_obj f g y), ← fib_eqToMor ((F.obj j).map_comp_obj f g x),
        bicolim_fib_comp, bicolim_fib_comp]
    exact congrArg (fun k => Quot.mk (MorRel F c'') (.fib k)) ((F.obj j).map_comp_mor f g φ)
  | base u x y h =>
    rename_i j j'
    cases h
    have h1 := (F.obj j).map_comp_obj f g x
    have h2 := (F.obj j').map_comp_obj f g (((F.map u).comp c).obj x)
    have hfg := ((F.map u).nat_obj (C.comp f g) x).symm
    have hfg2 := ((F.map u).nat_obj f (((F.obj j).map g).obj x)).symm.trans
      (congrArg ((F.obj j').map f).obj ((F.map u).nat_obj g x).symm)
    rw [bicolimMap_mk, bicolimMap_mk]
    change (bicolimGrpd F c'').comp
        (Quot.mk (MorRel F c'') (.base u (((F.obj j).map (C.comp f g)).obj x)
          (((F.obj j').map (C.comp f g)).obj (((F.map u).comp c).obj x)) hfg))
        (eqToMor (congrArg (Sigma.mk j') h2)) =
      (bicolimGrpd F c'').comp (eqToMor (congrArg (Sigma.mk j) h1))
        (Quot.mk (MorRel F c'') (.base u (((F.obj j).map f).obj (((F.obj j).map g).obj x))
          (((F.obj j').map f).obj (((F.obj j').map g).obj (((F.map u).comp c).obj x))) hfg2))
    rw [← fib_eqToMor h1, ← fib_eqToMor h2,
        ← base_change_target u (((F.obj j).map (C.comp f g)).obj x) rfl hfg,
        ← base_change_target u (((F.obj j).map f).obj (((F.obj j).map g).obj x)) rfl hfg2,
        (bicolimGrpd F c'').assoc, ← (bicolimGrpd F c'').assoc (Quot.mk _ (.fib (eqToMor h1))),
        bicolim_base_nat u (eqToMor h1), (bicolimGrpd F c'').assoc]
    congr 1
    rw [← fib_eqToMor hfg, ← fib_eqToMor hfg2, bicolim_fib_comp, bicolim_fib_comp,
        eqToMor_trans, eqToMor_map, eqToMor_trans]
  | baseInv u x y h =>
    rename_i j j'
    have hbase : (bicolimGrpd F c'').comp
        (Quot.mk _ (.base u (((F.obj j).map (C.comp f g)).obj x)
          (((F.obj j').map (C.comp f g)).obj y)
          (((F.map u).nat_obj (C.comp f g) x).symm.trans (congrArg ((F.obj j').map (C.comp f g)).obj h))))
        (eqToMor (congrArg (Sigma.mk j') ((F.obj j').map_comp_obj f g y))) =
      (bicolimGrpd F c'').comp
        (eqToMor (congrArg (Sigma.mk j) ((F.obj j).map_comp_obj f g x)))
        (Quot.mk _ (.base u (((F.obj j).map f).obj (((F.obj j).map g).obj x))
          (((F.obj j').map f).obj (((F.obj j').map g).obj y))
          (((F.map u).nat_obj f (((F.obj j).map g).obj x)).symm.trans
            (congrArg ((F.obj j').map f).obj (((F.map u).nat_obj g x).symm.trans (congrArg ((F.obj j').map g).obj h)))))) := by
      cases h
      have h1 := (F.obj j).map_comp_obj f g x
      have h2 := (F.obj j').map_comp_obj f g (((F.map u).comp c).obj x)
      have hfg := ((F.map u).nat_obj (C.comp f g) x).symm
      have hfg2 := ((F.map u).nat_obj f (((F.obj j).map g).obj x)).symm.trans
        (congrArg ((F.obj j').map f).obj ((F.map u).nat_obj g x).symm)
      rw [← fib_eqToMor h1, ← fib_eqToMor h2,
          ← base_change_target u (((F.obj j).map (C.comp f g)).obj x) rfl hfg,
          ← base_change_target u (((F.obj j).map f).obj (((F.obj j).map g).obj x)) rfl hfg2,
          (bicolimGrpd F c'').assoc, ← (bicolimGrpd F c'').assoc (Quot.mk _ (.fib (eqToMor h1))),
          bicolim_base_nat u (eqToMor h1), (bicolimGrpd F c'').assoc]
      congr 1
      rw [← fib_eqToMor hfg, ← fib_eqToMor hfg2, bicolim_fib_comp, bicolim_fib_comp,
          eqToMor_trans, eqToMor_map, eqToMor_trans]
    rw [bicolimMap_mk, bicolimMap_mk]
    dsimp only [mapRaw]
    apply Grpd.cancel_left (G := bicolimGrpd F c'') (Quot.mk _ (.base u (((F.obj j).map (C.comp f g)).obj x)
      (((F.obj j').map (C.comp f g)).obj y)
      (((F.map u).nat_obj (C.comp f g) x).symm.trans (congrArg ((F.obj j').map (C.comp f g)).obj h))))
    apply Grpd.cancel_right (G := bicolimGrpd F c'') (Quot.mk _ (.base u (((F.obj j).map f).obj (((F.obj j).map g).obj x))
      (((F.obj j').map f).obj (((F.obj j').map g).obj y))
      (((F.map u).nat_obj f (((F.obj j).map g).obj x)).symm.trans
        (congrArg ((F.obj j').map f).obj (((F.map u).nat_obj g x).symm.trans (congrArg ((F.obj j').map g).obj h))))))
    rw [← (bicolimGrpd F c'').assoc, ← (bicolimGrpd F c'').assoc,
        bicolim_base_inv_right, (bicolimGrpd F c'').id_comp,
        (bicolimGrpd F c'').assoc, (bicolimGrpd F c'').assoc,
        bicolim_base_inv_left, (bicolimGrpd F c'').comp_id]
    exact hbase.symm
  | comp p1 p2 ih1 ih2 =>
    change (bicolimGrpd F c'').comp
        ((bicolimGrpd F c'').comp ((bicolimMap F (C.comp f g)).map (Quot.mk _ p1))
          ((bicolimMap F (C.comp f g)).map (Quot.mk _ p2)))
        (eqToMor _) =
      (bicolimGrpd F c'').comp (eqToMor _)
        ((bicolimGrpd F c'').comp ((bicolimMap F f).map ((bicolimMap F g).map (Quot.mk _ p1)))
          ((bicolimMap F f).map ((bicolimMap F g).map (Quot.mk _ p2))))
    rw [(bicolimGrpd F c'').assoc, ih2, ← (bicolimGrpd F c'').assoc, ih1, (bicolimGrpd F c'').assoc]

private abbrev bicolimPSh {J C : SmallCat} (F : StrDiag J C) : StrPSh C where
  obj := bicolimGrpd F
  map := bicolimMap F
  map_id_obj := fun c a => congrArg (Sigma.mk a.1) ((F.obj a.1).map_id_obj c a.2)
  map_id_mor := fun c {_ _} p => bicolimMap_id_mor F c p
  map_comp_obj := fun f g a => congrArg (Sigma.mk a.1) ((F.obj a.1).map_comp_obj f g a.2)
  map_comp_mor := fun {_ _ _} f g {_ _} p => bicolimMap_comp_mor F f g p

private abbrev bicolimLeg {J C : SmallCat} (F : StrDiag J C) (j : J.Obj) :
    StrNat (F.obj j) (bicolimPSh F) where
  comp := fun c =>
    { obj := fun x => ⟨j, x⟩
      map := fun φ => Quot.mk _ (.fib φ)
      map_id := fun x => Quot.sound (.fib_id x)
      map_comp := fun φ ψ => Quot.sound (.fib_comp φ ψ) }
  nat_obj := fun _ _ => rfl
  nat_mor := fun {_ _} _ {_ _} φ => by
    change (bicolimGrpd F _).comp (Quot.mk _ (.fib _)) ((bicolimGrpd F _).id _) =
      (bicolimGrpd F _).comp ((bicolimGrpd F _).id _) (Quot.mk _ (.fib _))
    rw [(bicolimGrpd F _).comp_id, (bicolimGrpd F _).id_comp]

private def bicolimCocone {J C : SmallCat} (F : StrDiag J C) :
    StrPsCocone F (bicolimPSh F) where
  leg := bicolimLeg F
  coh := fun {j j'} u =>
    { atObj := fun c =>
        { app := fun x => Quot.mk _ (.baseInv u x _ rfl)
          nat := fun φ => by
            apply Grpd.cancel_left (G := bicolimGrpd F c) (Quot.mk _ (.base u _ _ rfl))
            apply Grpd.cancel_right (G := bicolimGrpd F c) (Quot.mk _ (.base u _ _ rfl))
            change (bicolimGrpd F c).comp
                ((bicolimGrpd F c).comp (Quot.mk _ (.base u _ _ rfl))
                  ((bicolimGrpd F c).comp (Quot.mk _ (.fib _)) (Quot.mk _ (.baseInv u _ _ rfl))))
                (Quot.mk _ (.base u _ _ rfl)) =
              (bicolimGrpd F c).comp
                ((bicolimGrpd F c).comp (Quot.mk _ (.base u _ _ rfl))
                  ((bicolimGrpd F c).comp (Quot.mk _ (.baseInv u _ _ rfl)) (Quot.mk _ (.fib _))))
                (Quot.mk _ (.base u _ _ rfl))
            rw [(bicolimGrpd F c).assoc (Quot.mk _ (.base u _ _ rfl)),
                (bicolimGrpd F c).assoc (Quot.mk _ (.fib _)),
                bicolim_base_inv_left, (bicolimGrpd F c).comp_id,
                ← (bicolimGrpd F c).assoc (Quot.mk _ (.base u _ _ rfl)),
                bicolim_base_inv_right, (bicolimGrpd F c).id_comp,
                bicolim_base_nat u φ] }
      mod_nat := fun f x => by
        have hu := (F.map u).nat_obj f x
        change (bicolimGrpd F _).comp (Quot.mk _ (.baseInv u _ _ hu.symm))
            ((bicolimGrpd F _).id _) =
          (bicolimGrpd F _).comp (eqToMor (congrArg (Sigma.mk j') hu))
            (Quot.mk _ (.baseInv u _ _ rfl))
        rw [(bicolimGrpd F _).comp_id]
        apply Grpd.cancel_left (G := bicolimGrpd F _) (Quot.mk _ (.base u _ _ hu.symm))
        rw [← (bicolimGrpd F _).assoc, bicolim_base_inv_right,
            base_change_target u _ hu.symm rfl, bicolim_base_inv_right] }
  coh_id := fun j c x => by
    apply Grpd.cancel_left (Quot.mk _ (.base (J.id j) x _ rfl))
    rw [bicolim_base_inv_right,
        base_change_target (J.id j) x rfl (F.map_id_obj j c x),
        Quot.sound (.base_id x)]
  coh_comp := fun {j j' j''} u v c x => by
    apply Grpd.cancel_left (Quot.mk _ (.base (J.comp u v) x _ rfl))
    rw [← (bicolimGrpd F c).assoc,
        base_change_target (J.comp u v) x rfl (F.map_comp_obj u v c x),
        ← Quot.sound (.base_comp u v x _ _ rfl rfl (F.map_comp_obj u v c x)),
        ← bicolim_comp_mk,
        (bicolimGrpd F c).assoc, ← (bicolimGrpd F c).assoc (Quot.mk _ (.base v _ _ rfl)),
        bicolim_base_inv_right, (bicolimGrpd F c).id_comp,
        bicolim_base_inv_right, bicolim_base_inv_right]

/-! ### Part 4: Universal Property of bicolimPSh in PsPSh C and StrPSh C -/

private def evalRawPs {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    (θ : PsPsCocone F G) (c : C.Obj) :
    {a b : BicolimObj F c} → RawMor F c a b →
    (G.obj c).Mor (((θ.leg a.1).comp c).obj a.2) (((θ.leg b.1).comp c).obj b.2)
  | _, _, .id ⟨j, x⟩ => (G.obj c).id (((θ.leg j).comp c).obj x)
  | _, _, .fib φ => ((θ.leg _).comp c).map φ
  | _, _, .base u x _ h =>
    (G.obj c).comp ((G.obj c).inv (((θ.coh u).atObj c).app x))
      (eqToMor (congrArg ((θ.leg _).comp c).obj h))
  | _, _, .baseInv u x _ h =>
    (G.obj c).comp (eqToMor (congrArg ((θ.leg _).comp c).obj h.symm))
      (((θ.coh u).atObj c).app x)
  | _, _, .comp p q => (G.obj c).comp (evalRawPs θ c p) (evalRawPs θ c q)

private theorem evalRawPs_respects {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    (θ : PsPsCocone F G) (c : C.Obj)
    {a b : BicolimObj F c} {p q : RawMor F c a b} (h : MorRel F c p q) :
    evalRawPs θ c p = evalRawPs θ c q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => dsimp only [evalRawPs]; rw [ih1, ih2]
  | id_comp _ => exact (G.obj c).id_comp _
  | comp_id _ => exact (G.obj c).comp_id _
  | assoc _ _ _ => exact (G.obj c).assoc _ _ _
  | fib_id x => exact ((θ.leg _).comp c).map_id x
  | fib_comp φ ψ => exact ((θ.leg _).comp c).map_comp φ ψ
  | base_inv_right u x y h =>
    dsimp only [evalRawPs]
    cases h
    simp only [eqToMor, (G.obj c).comp_id, (G.obj c).id_comp, (G.obj c).inv_comp]
  | base_inv_left u x y h =>
    dsimp only [evalRawPs]
    cases h
    simp only [eqToMor, (G.obj c).comp_id, (G.obj c).id_comp, (G.obj c).comp_inv]
  | base_id x =>
    dsimp only [evalRawPs]
    rw [θ.coh_id _ c x, (G.obj c).inv_comp]
  | base_comp u v x y z hu hv huv =>
    dsimp only [evalRawPs]
    cases hu; cases hv
    rw [← θ.coh_comp u v c x, Grpd.inv_comp_eq, Grpd.inv_comp_eq, eqToMor_inv,
        (G.obj c).assoc, (G.obj c).assoc, eqToMor_trans]
    simp only [eqToMor, (G.obj c).comp_id, (G.obj c).id_comp]
  | base_nat u φ =>
    dsimp only [evalRawPs]
    simp only [eqToMor, (G.obj c).comp_id]
    apply Grpd.cancel_left (((θ.coh u).atObj c).app _)
    apply Grpd.cancel_right (((θ.coh u).atObj c).app _)
    rw [← (G.obj c).assoc, ← (G.obj c).assoc, (G.obj c).comp_inv, (G.obj c).id_comp,
        (G.obj c).assoc, (G.obj c).assoc, (G.obj c).inv_comp, (G.obj c).comp_id]
    exact (((θ.coh u).atObj c).nat φ).symm

private def extendPs {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    (θ : PsPsCocone F G) : PsNat (inclObj (bicolimPSh F)) G where
  comp := fun c =>
    { obj := fun a => ((θ.leg a.1).comp c).obj a.2
      map := fun p => Quot.liftOn p (evalRawPs θ c) (fun _ _ h => evalRawPs_respects θ c h)
      map_id := fun _ => rfl
      map_comp := fun p q => by
        induction p using Quot.ind with | _ p' =>
        induction q using Quot.ind with | _ q' => rfl }
  coh := fun f a => (θ.leg a.1).coh f a.2
  coh_nat := fun {c' c} f {a b} p => by
    induction p using Quot.ind with | _ p' =>
    induction p' with
    | id a =>
      change (G.obj c').comp ((G.map f).map ((G.obj c).id _)) _ =
        (G.obj c').comp _ ((G.obj c').id _)
      rw [(G.map f).map_id, (G.obj c').id_comp, (G.obj c').comp_id]
    | fib φ => exact (θ.leg _).coh_nat f φ
    | base u x y h =>
      rename_i j j'
      cases h
      change (G.obj c').comp
          ((G.map f).map ((G.obj c).comp ((G.obj c).inv (((θ.coh u).atObj c).app x)) (G.obj c |>.id _)))
          ((θ.leg j').coh f (((F.map u).comp c).obj x)) =
        (G.obj c').comp ((θ.leg j).coh f x)
          ((G.obj c').comp ((G.obj c').inv (((θ.coh u).atObj c').app (((F.obj j).map f).obj x)))
            (eqToMor (congrArg ((θ.leg j').comp c').obj ((F.map u).nat_obj f x).symm)))
      rw [(G.obj c).comp_id, GrpdFun.map_inv]
      apply Grpd.cancel_left ((G.map f).map (((θ.coh u).atObj c).app x))
      rw [← (G.obj c').assoc, (G.obj c').comp_inv, (G.obj c').id_comp]
      have hmod := (θ.coh u).mod_coh f x
      dsimp only at hmod
      rw [← (G.obj c').assoc, hmod, (G.obj c').assoc, (G.obj c').assoc,
          ← (G.obj c').assoc (((θ.coh u).atObj c').app _), (G.obj c').comp_inv,
          (G.obj c').id_comp, eqToMor_map, eqToMor_trans]
      simp only [eqToMor, (G.obj c').comp_id]
    | baseInv u x y h =>
      rename_i j j'
      cases h
      change (G.obj c').comp
          ((G.map f).map ((G.obj c).comp ((G.obj c).id _) (((θ.coh u).atObj c).app x)))
          ((θ.leg j).coh f x) =
        (G.obj c').comp ((θ.leg j').coh f (((F.map u).comp c).obj x))
          ((G.obj c').comp (eqToMor (congrArg ((θ.leg j').comp c').obj ((F.map u).nat_obj f x)))
            (((θ.coh u).atObj c').app (((F.obj j).map f).obj x)))
      rw [(G.obj c).id_comp, ← (G.obj c').assoc]
      have hmod := (θ.coh u).mod_coh f x
      dsimp only at hmod
      rw [eqToMor_map] at hmod
      exact hmod
    | comp p1 p2 ih1 ih2 =>
      change (G.obj c').comp ((G.map f).map ((G.obj c).comp _ _)) _ =
        (G.obj c').comp _ ((G.obj c').comp _ _)
      rw [(G.map f).map_comp, (G.obj c').assoc, ih2, ← (G.obj c').assoc, ih1, (G.obj c').assoc]
  coh_id := fun c a => by
    have h := (θ.leg a.1).coh_id c a.2
    dsimp only
    rw [← fib_eqToMor ((F.obj a.1).map_id_obj c a.2)]
    exact h
  coh_comp := fun f g a => by
    have h := (θ.leg a.1).coh_comp f g a.2
    dsimp only
    rw [← fib_eqToMor ((F.obj a.1).map_comp_obj f g a.2)]
    exact h

private theorem bicolim_isWeakColimitPs {J C : SmallCat} (F : StrDiag J C) :
    IsWeakColimitPs F (inclObj (bicolimPSh F)) (inclCocone (bicolimCocone F)) := by
  intro G
  constructor
  · intro θ
    refine ⟨extendPs θ, ⟨{
      atLeg := fun j =>
        { atObj := fun c =>
            { app := fun x => (G.obj c).id (((θ.leg j).comp c).obj x)
              nat := fun φ => by
                change (G.obj c).comp (((θ.leg j).comp c).map φ) ((G.obj c).id _) =
                  (G.obj c).comp ((G.obj c).id _) (((θ.leg j).comp c).map φ)
                rw [(G.obj c).comp_id, (G.obj c).id_comp] }
          mod_coh := fun f x => by
            change (G.obj _).comp ((G.map f).map ((G.obj _).id _)) ((θ.leg j).coh f x) =
              (G.obj _).comp ((G.obj _).comp ((θ.leg j).coh f x) ((G.obj _).id _)) ((G.obj _).id _)
            rw [(G.map f).map_id, (G.obj _).id_comp, (G.obj _).comp_id, (G.obj _).comp_id] }
      compat := fun u c x => by
        change (G.obj c).comp ((G.obj c).id _) (((θ.coh u).atObj c).app x) =
          (G.obj c).comp ((G.obj c).comp ((G.obj c).id _) (((θ.coh u).atObj c).app x)) ((G.obj c).id _)
        rw [(G.obj c).id_comp, (G.obj c).comp_id] }⟩⟩
  · intro α β
    constructor
    · intro μ1 μ2 h
      apply PsMod.ext
      intro c ⟨j, x⟩
      exact congrArg (fun ν => ((ν.atLeg j).atObj c).app x) h
    · intro ν
      let appFun : (c : C.Obj) → (a : BicolimObj F c) →
          (G.obj c).Mor ((α.comp c).obj a) ((β.comp c).obj a) :=
        fun c a => ((ν.atLeg a.1).atObj c).app a.2
      refine ⟨{
        atObj := fun c =>
          { app := appFun c
            nat := fun {a b} p => by
              induction p using Quot.ind with | _ p' =>
              induction p' with
              | id a =>
                change (G.obj c).comp ((α.comp c).map ((bicolimGrpd F c).id a)) (appFun c a) =
                  (G.obj c).comp (appFun c a) ((β.comp c).map ((bicolimGrpd F c).id a))
                rw [(α.comp c).map_id, (β.comp c).map_id, (G.obj c).id_comp, (G.obj c).comp_id]
              | fib φ => exact ((ν.atLeg _).atObj c).nat φ
              | base u x y h =>
                rename_i j j'
                cases h
                have hc : (G.obj c).comp ((α.comp c).map (Quot.mk (MorRel F c) (.baseInv u x _ rfl)))
                    (appFun c ⟨j, x⟩) =
                  (G.obj c).comp (appFun c ⟨j', ((F.map u).comp c).obj x⟩)
                    ((β.comp c).map (Quot.mk (MorRel F c) (.baseInv u x _ rfl))) :=
                  (ν.compat u c x).symm
                have hα : (α.comp c).map (Quot.mk (MorRel F c) (.baseInv u x _ rfl)) =
                    (G.obj c).inv ((α.comp c).map (Quot.mk (MorRel F c) (.base u x _ rfl))) := by
                  rw [← GrpdFun.map_inv]; rfl
                have hβ : (β.comp c).map (Quot.mk (MorRel F c) (.baseInv u x _ rfl)) =
                    (G.obj c).inv ((β.comp c).map (Quot.mk (MorRel F c) (.base u x _ rfl))) := by
                  rw [← GrpdFun.map_inv]; rfl
                rw [hα, hβ] at hc
                apply Grpd.cancel_left ((G.obj c).inv ((α.comp c).map (Quot.mk _ (.base u x _ rfl))))
                apply Grpd.cancel_right ((G.obj c).inv ((β.comp c).map (Quot.mk _ (.base u x _ rfl))))
                rw [← (G.obj c).assoc, ← (G.obj c).assoc, (G.obj c).inv_comp, (G.obj c).id_comp,
                    (G.obj c).assoc, (G.obj c).assoc, (G.obj c).comp_inv, (G.obj c).comp_id]
                exact hc.symm
              | baseInv u x y h =>
                rename_i j j'
                cases h
                exact (ν.compat u c x).symm
              | comp p1 p2 ih1 ih2 =>
                change (G.obj c).comp
                    ((α.comp c).map ((bicolimGrpd F c).comp (Quot.mk (MorRel F c) p1) (Quot.mk (MorRel F c) p2)))
                    (appFun c _) =
                  (G.obj c).comp (appFun c _)
                    ((β.comp c).map ((bicolimGrpd F c).comp (Quot.mk (MorRel F c) p1) (Quot.mk (MorRel F c) p2)))
                rw [(α.comp c).map_comp, (β.comp c).map_comp,
                    (G.obj c).assoc, ih2, ← (G.obj c).assoc, ih1, (G.obj c).assoc] }
        mod_coh := fun f a => by
          have hm : (G.obj _).comp ((G.map f).map (appFun _ a))
              ((G.obj _).comp (β.coh f a) ((β.comp _).map ((bicolimGrpd F _).id _))) =
            (G.obj _).comp ((G.obj _).comp (α.coh f a) ((α.comp _).map ((bicolimGrpd F _).id _)))
              (appFun _ _) := (ν.atLeg a.1).mod_coh f a.2
          rw [(α.comp _).map_id, (β.comp _).map_id,
              (G.obj _).comp_id, (G.obj _).comp_id] at hm
          exact hm }, ?_⟩
      apply PsPsCoconeMod.ext
      intro j c x
      rfl

private def extendStr {J C : SmallCat} {F : StrDiag J C} {G : StrPSh C}
    (θ : StrPsCocone F G) : StrNat (bicolimPSh F) G where
  comp := (extendPs (inclCocone θ)).comp
  nat_obj := fun f a => (θ.leg a.1).nat_obj f a.2
  nat_mor := fun {_ _} f {_ _} p => (extendPs (inclCocone θ)).coh_nat f p

private def liftStrCoconeMod {J C : SmallCat} {F : StrDiag J C} {W G : StrPSh C}
    (κ : StrPsCocone F W) {α' β' : StrNat W G}
    (ν' : StrPsCoconeMod (restrictStr κ α') (restrictStr κ β')) :
    PsPsCoconeMod (restrictPs (inclCocone κ) (inclNat α'))
      (restrictPs (inclCocone κ) (inclNat β')) where
  atLeg := fun j =>
    { atObj := (ν'.atLeg j).atObj
      mod_coh := fun f x => by
        have hm := (ν'.atLeg j).mod_nat f x
        dsimp only [restrictPs, inclCocone, inclNat]
        rw [eqToMor_map, eqToMor_trans, eqToMor_map, eqToMor_trans]
        exact hm }
  compat := ν'.compat

private theorem bicolim_isWeakColimitStr {J C : SmallCat} (F : StrDiag J C) :
    IsWeakColimitStr F (bicolimPSh F) (bicolimCocone F) := by
  intro G
  constructor
  · intro θ
    refine ⟨extendStr θ, ⟨{
      atLeg := fun j =>
        { atObj := fun c =>
            { app := fun x => (G.obj c).id (((θ.leg j).comp c).obj x)
              nat := fun φ => by
                change (G.obj c).comp (((θ.leg j).comp c).map φ) ((G.obj c).id _) =
                  (G.obj c).comp ((G.obj c).id _) (((θ.leg j).comp c).map φ)
                rw [(G.obj c).comp_id, (G.obj c).id_comp] }
          mod_nat := fun f x => by
            change (G.obj _).comp ((G.map f).map ((G.obj _).id _)) (eqToMor _) =
              (G.obj _).comp (eqToMor _) ((G.obj _).id _)
            rw [(G.map f).map_id, (G.obj _).id_comp, (G.obj _).comp_id] }
      compat := fun u c x => by
        change (G.obj c).comp ((G.obj c).id _) (((θ.coh u).atObj c).app x) =
          (G.obj c).comp ((G.obj c).comp ((G.obj c).id _) (((θ.coh u).atObj c).app x)) ((G.obj c).id _)
        rw [(G.obj c).id_comp, (G.obj c).comp_id] }⟩⟩
  · intro α β
    have hps := (bicolim_isWeakColimitPs F (inclObj G)).2 (inclNat α) (inclNat β)
    constructor
    · intro μ1 μ2 h
      apply StrMod.ext
      intro c ⟨j, x⟩
      exact congrArg (fun ν => ((ν.atLeg j).atObj c).app x) h
    · intro ν
      let νps := liftStrCoconeMod (bicolimCocone F) ν
      rcases hps.2 νps with ⟨μps, hμps⟩
      refine ⟨⟨μps.atObj, μps.mod_coh⟩, ?_⟩
      apply StrPsCoconeMod.ext
      intro j c x
      have h := congrArg (fun k => ((k.atLeg j).atObj c).app x) hμps
      dsimp only [restrictPsMod, νps, liftStrCoconeMod] at h
      exact h

/-! ### Part 5: Preservation of ALL Weak Colimits by the Inclusion -/

private abbrev idStrNat {C : SmallCat} (P : StrPSh C) : StrNat P P where
  comp := fun c => GrpdFun.idFun (P.obj c)
  nat_obj := fun _ _ => rfl
  nat_mor := fun {_ _} _ {_ _} φ => by
    change (P.obj _).comp ((P.map _).map φ) ((P.obj _).id _) =
      (P.obj _).comp ((P.obj _).id _) ((P.map _).map φ)
    rw [(P.obj _).comp_id, (P.obj _).id_comp]

private abbrev idPsNat {C : SmallCat} (P : PsPSh C) : PsNat P P where
  comp := fun c => GrpdFun.idFun (P.obj c)
  coh := fun _ x => (P.obj _).id ((P.map _).obj x)
  coh_nat := fun {_ _} _ {_ _} φ => by
    change (P.obj _).comp ((P.map _).map φ) ((P.obj _).id _) =
      (P.obj _).comp ((P.obj _).id _) ((P.map _).map φ)
    rw [(P.obj _).comp_id, (P.obj _).id_comp]
  coh_id := fun c x => (P.obj c).id_comp _
  coh_comp := fun f g x => by
    rw [(P.obj _).id_comp, (P.map f).map_id, (P.obj _).id_comp, (P.obj _).comp_id]

private def compPsMod {C : SmallCat} {P Q : PsPSh C} {α β γ : PsNat P Q}
    (μ : PsMod α β) (ν : PsMod β γ) : PsMod α γ where
  atObj := fun c =>
    { app := fun x => (Q.obj c).comp ((μ.atObj c).app x) ((ν.atObj c).app x)
      nat := fun φ => by
        rw [← (Q.obj c).assoc, (μ.atObj c).nat φ, (Q.obj c).assoc,
            (ν.atObj c).nat φ, ← (Q.obj c).assoc] }
  mod_coh := fun f x => by
    rw [(Q.map f).map_comp, (Q.obj _).assoc, ν.mod_coh f x,
        ← (Q.obj _).assoc, μ.mod_coh f x, (Q.obj _).assoc]

private def invPsMod {C : SmallCat} {P Q : PsPSh C} {α β : PsNat P Q}
    (μ : PsMod α β) : PsMod β α where
  atObj := fun c =>
    { app := fun x => (Q.obj c).inv ((μ.atObj c).app x)
      nat := fun φ => by
        apply Grpd.cancel_left ((μ.atObj c).app _)
        apply Grpd.cancel_right ((μ.atObj c).app _)
        rw [← (Q.obj c).assoc, ← (Q.obj c).assoc, (Q.obj c).comp_inv, (Q.obj c).id_comp,
            (Q.obj c).assoc, (Q.obj c).assoc, (Q.obj c).inv_comp, (Q.obj c).comp_id]
        exact ((μ.atObj c).nat φ).symm }
  mod_coh := fun f x => by
    rw [GrpdFun.map_inv]
    apply Grpd.cancel_left ((Q.map f).map ((μ.atObj _).app x))
    apply Grpd.cancel_right ((μ.atObj _).app ((P.map f).obj x))
    rw [← (Q.obj _).assoc, ← (Q.obj _).assoc, (Q.obj _).comp_inv, (Q.obj _).id_comp,
        (Q.obj _).assoc, (Q.obj _).assoc, (Q.obj _).inv_comp, (Q.obj _).comp_id]
    exact (μ.mod_coh f x).symm

private def whiskerLeftPsMod {C : SmallCat} {P Q R : PsPSh C}
    (α : PsNat P Q) {β γ : PsNat Q R} (μ : PsMod β γ) :
    PsMod (PsNat.compNat α β) (PsNat.compNat α γ) where
  atObj := fun c =>
    { app := fun x => (μ.atObj c).app ((α.comp c).obj x)
      nat := fun φ => (μ.atObj c).nat ((α.comp c).map φ) }
  mod_coh := fun f x => by
    dsimp only
    rw [← (R.obj _).assoc, μ.mod_coh f ((α.comp _).obj x),
        (R.obj _).assoc, ← (μ.atObj _).nat (α.coh f x), ← (R.obj _).assoc]

private def whiskerRightPsMod {C : SmallCat} {P Q R : PsPSh C}
    {α β : PsNat P Q} (μ : PsMod α β) (γ : PsNat Q R) :
    PsMod (PsNat.compNat α γ) (PsNat.compNat β γ) where
  atObj := fun c =>
    { app := fun x => (γ.comp c).map ((μ.atObj c).app x)
      nat := fun φ => by
        dsimp only
        rw [← (γ.comp c).map_comp, ← (γ.comp c).map_comp, (μ.atObj c).nat φ] }
  mod_coh := fun f x => by
    dsimp only
    rw [← (R.obj _).assoc, γ.coh_nat f ((μ.atObj _).app x),
        (R.obj _).assoc, ← (γ.comp _).map_comp, μ.mod_coh f x,
        (γ.comp _).map_comp, ← (R.obj _).assoc]

private def assocPsMod {C : SmallCat} {P Q R S : PsPSh C}
    (α : PsNat P Q) (β : PsNat Q R) (γ : PsNat R S) :
    PsMod (PsNat.compNat (PsNat.compNat α β) γ) (PsNat.compNat α (PsNat.compNat β γ)) where
  atObj := fun c =>
    { app := fun x => (S.obj c).id ((γ.comp c).obj ((β.comp c).obj ((α.comp c).obj x)))
      nat := fun φ => by dsimp only; rw [(S.obj c).comp_id, (S.obj c).id_comp] }
  mod_coh := fun f x => by
    dsimp only
    rw [(S.map f).map_id, (S.obj _).id_comp, (S.obj _).comp_id,
        (γ.comp _).map_comp, (S.obj _).assoc]

private def idLeftPsMod {C : SmallCat} {P Q : PsPSh C} (α : PsNat P Q) :
    PsMod (PsNat.compNat (idPsNat P) α) α where
  atObj := fun c =>
    { app := fun x => (Q.obj c).id ((α.comp c).obj x)
      nat := fun φ => by dsimp only; rw [(Q.obj c).comp_id, (Q.obj c).id_comp] }
  mod_coh := fun f x => by
    dsimp only [idPsNat]
    rw [(Q.map f).map_id, (Q.obj _).id_comp, (α.comp _).map_id,
        (Q.obj _).comp_id, (Q.obj _).comp_id]

private def compPsCoconeMod {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    {θ1 θ2 θ3 : PsPsCocone F G}
    (μ : PsPsCoconeMod θ1 θ2) (ν : PsPsCoconeMod θ2 θ3) : PsPsCoconeMod θ1 θ3 where
  atLeg := fun j => compPsMod (μ.atLeg j) (ν.atLeg j)
  compat := fun u c x => by
    dsimp only [compPsMod]
    rw [(G.obj c).assoc, ν.compat u c x, ← (G.obj c).assoc, μ.compat u c x, (G.obj c).assoc]

private def invPsCoconeMod {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    {θ1 θ2 : PsPsCocone F G} (μ : PsPsCoconeMod θ1 θ2) : PsPsCoconeMod θ2 θ1 where
  atLeg := fun j => invPsMod (μ.atLeg j)
  compat := fun u c x => by
    dsimp only [invPsMod]
    apply Grpd.cancel_left (((μ.atLeg _).atObj c).app _)
    apply Grpd.cancel_right (((μ.atLeg _).atObj c).app x)
    rw [← (G.obj c).assoc, ← (G.obj c).assoc, (G.obj c).comp_inv, (G.obj c).id_comp,
        (G.obj c).assoc, (G.obj c).assoc, (G.obj c).inv_comp, (G.obj c).comp_id]
    exact (μ.compat u c x).symm

private def whiskerRightPsCoconeMod {J C : SmallCat} {F : StrDiag J C} {W G : PsPSh C}
    {θ1 θ2 : PsPsCocone F W} (μ : PsPsCoconeMod θ1 θ2) (α : PsNat W G) :
    PsPsCoconeMod (restrictPs θ1 α) (restrictPs θ2 α) where
  atLeg := fun j => whiskerRightPsMod (μ.atLeg j) α
  compat := fun u c x => by
    dsimp only [whiskerRightPsMod]
    rw [← (α.comp c).map_comp, ← (α.comp c).map_comp, μ.compat u c x]

private def compStrCoconeMod {J C : SmallCat} {F : StrDiag J C} {G : StrPSh C}
    {θ1 θ2 θ3 : StrPsCocone F G}
    (μ : StrPsCoconeMod θ1 θ2) (ν : StrPsCoconeMod θ2 θ3) : StrPsCoconeMod θ1 θ3 where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (G.obj c).comp (((μ.atLeg j).atObj c).app x) (((ν.atLeg j).atObj c).app x)
          nat := fun φ => by
            rw [← (G.obj c).assoc, ((μ.atLeg j).atObj c).nat φ, (G.obj c).assoc,
                ((ν.atLeg j).atObj c).nat φ, ← (G.obj c).assoc] }
      mod_nat := fun f x => by
        rw [(G.map f).map_comp, (G.obj _).assoc, (ν.atLeg j).mod_nat f x,
            ← (G.obj _).assoc, (μ.atLeg j).mod_nat f x, (G.obj _).assoc] }
  compat := fun u c x => by
    dsimp only
    rw [(G.obj c).assoc, ν.compat u c x, ← (G.obj c).assoc, μ.compat u c x, (G.obj c).assoc]

private def whiskerRightStrCoconeMod {J C : SmallCat} {F : StrDiag J C} {W G : StrPSh C}
    {θ1 θ2 : StrPsCocone F W} (μ : StrPsCoconeMod θ1 θ2) (α : StrNat W G) :
    StrPsCoconeMod (restrictStr θ1 α) (restrictStr θ2 α) where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (α.comp c).map (((μ.atLeg j).atObj c).app x)
          nat := fun φ => by
            dsimp only
            rw [← (α.comp c).map_comp, ← (α.comp c).map_comp, ((μ.atLeg j).atObj c).nat φ] }
      mod_nat := fun f x => by
        dsimp only
        rw [← eqToMor_trans (α.nat_obj f _) (congrArg (α.comp _).obj ((θ2.leg j).nat_obj f x)),
            ← eqToMor_map (α.comp _) ((θ2.leg j).nat_obj f x), ← (G.obj _).assoc,
            α.nat_mor f (((μ.atLeg j).atObj _).app x), (G.obj _).assoc,
            ← (α.comp _).map_comp, (μ.atLeg j).mod_nat f x, (α.comp _).map_comp,
            ← (G.obj _).assoc, eqToMor_map (α.comp _) ((θ1.leg j).nat_obj f x), eqToMor_trans] }
  compat := fun u c x => by
    dsimp only
    rw [← (α.comp c).map_comp, ← (α.comp c).map_comp, μ.compat u c x]

private def inclCoconeMod {J C : SmallCat} {F : StrDiag J C} {W : StrPSh C}
    {θ1 θ2 : StrPsCocone F W} (μ : StrPsCoconeMod θ1 θ2) :
    PsPsCoconeMod (inclCocone θ1) (inclCocone θ2) where
  atLeg := fun j => inclMod (μ.atLeg j)
  compat := μ.compat

private def assocRestrictPsMod {J C : SmallCat} {F : StrDiag J C} {W L G : PsPSh C}
    (κ : PsPsCocone F W) (f : PsNat W L) (α : PsNat L G) :
    PsPsCoconeMod (restrictPs (restrictPs κ f) α) (restrictPs κ (PsNat.compNat f α)) where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (G.obj c).id ((α.comp c).obj ((f.comp c).obj (((κ.leg j).comp c).obj x)))
          nat := fun φ => by
            dsimp only
            rw [(G.obj c).comp_id, (G.obj c).id_comp] }
      mod_coh := fun m x => by
        dsimp only
        rw [(G.map m).map_id, (G.obj _).id_comp, (G.obj _).comp_id,
            (α.comp _).map_comp, (G.obj _).assoc] }
  compat := fun u c x => by
    dsimp only
    rw [(G.obj c).id_comp, (G.obj c).comp_id]

private def idRestrictStrMod {J C : SmallCat} {F : StrDiag J C} {W : StrPSh C}
    (κ : StrPsCocone F W) :
    StrPsCoconeMod (restrictStr κ (idStrNat W)) κ where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (W.obj c).id (((κ.leg j).comp c).obj x)
          nat := fun φ => by
            dsimp only
            rw [(W.obj c).comp_id, (W.obj c).id_comp] }
      mod_nat := fun f x => by
        dsimp only [idStrNat]
        rw [(W.map f).map_id, (W.obj _).id_comp, (W.obj _).comp_id] }
  compat := fun u c x => by
    dsimp only [idStrNat]
    rw [(W.obj c).id_comp, (W.obj c).comp_id]

private theorem incl_preserves_weakColimit {J C : SmallCat} (F : StrDiag J C)
    (W : StrPSh C) (κ : StrPsCocone F W) (hW : IsWeakColimitStr F W κ) :
    IsWeakColimitPs F (inclObj W) (inclCocone κ) := by
  let L := bicolimPSh F
  let κL := bicolimCocone F
  have hLstr := bicolim_isWeakColimitStr F
  have hLps := bicolim_isWeakColimitPs F
  -- Step 1: Build strict equivalence f : W -> L, g : L -> W
  rcases (hW L).1 κL with ⟨f, ⟨ef⟩⟩
  rcases (hLstr W).1 κ with ⟨g, ⟨eg⟩⟩
  -- Build cocone modifications restrictStr κ (f ; g) -> κ and restrictStr κL (g ; f) -> κL
  let hfg_coc : StrPsCoconeMod (restrictStr κ (StrNat.compNat f g)) (restrictStr κ (idStrNat W)) := by
    have h1 : StrPsCoconeMod (restrictStr κ (StrNat.compNat f g)) (restrictStr (restrictStr κ f) g) :=
      { atLeg := fun j =>
          { atObj := fun c =>
              { app := fun x => (W.obj c).id ((g.comp c).obj ((f.comp c).obj (((κ.leg j).comp c).obj x)))
                nat := fun φ => by dsimp only; rw [(W.obj c).comp_id, (W.obj c).id_comp] }
            mod_nat := fun m x => by
              dsimp only; rw [(W.map m).map_id, (W.obj _).id_comp, (W.obj _).comp_id] }
        compat := fun u c x => by dsimp only; rw [(W.obj c).id_comp, (W.obj c).comp_id] }
    have h2 := whiskerRightStrCoconeMod ef g
    have h3 : StrPsCoconeMod κ (restrictStr κ (idStrNat W)) :=
      { atLeg := fun j =>
          { atObj := fun c =>
              { app := fun x => (W.obj c).id (((κ.leg j).comp c).obj x)
                nat := fun φ => by dsimp only; rw [(W.obj c).comp_id, (W.obj c).id_comp] }
            mod_nat := fun m x => by
              dsimp only [idStrNat]; rw [(W.map m).map_id, (W.obj _).id_comp, (W.obj _).comp_id] }
        compat := fun u c x => by dsimp only [idStrNat]; rw [(W.obj c).id_comp, (W.obj c).comp_id] }
    exact compStrCoconeMod (compStrCoconeMod (compStrCoconeMod h1 h2) eg) h3
  rcases ((hW W).2 (StrNat.compNat f g) (idStrNat W)).2 hfg_coc with ⟨η, hη⟩
  -- Step 2: Lift equivalence to PsPSh C
  let fps : PsNat (inclObj W) (inclObj L) := inclNat f
  let gps : PsNat (inclObj L) (inclObj W) := inclNat g
  let ef_ps : PsPsCoconeMod (restrictPs (inclCocone κ) fps) (inclCocone κL) :=
    { atLeg := fun j =>
        { atObj := (ef.atLeg j).atObj
          mod_coh := fun m x => by
            have hm := (ef.atLeg j).mod_nat m x
            dsimp only [restrictPs, inclCocone]
            rw [eqToMor_map, eqToMor_trans]
            exact hm }
      compat := ef.compat }
  let eg_ps : PsPsCoconeMod (restrictPs (inclCocone κL) gps) (inclCocone κ) :=
    { atLeg := fun j =>
        { atObj := (eg.atLeg j).atObj
          mod_coh := fun m x => by
            have hm := (eg.atLeg j).mod_nat m x
            dsimp only [restrictPs, inclCocone]
            rw [eqToMor_map, eqToMor_trans]
            exact hm }
      compat := eg.compat }
  let ηps : PsMod (PsNat.compNat fps gps) (idPsNat (inclObj W)) :=
    { atObj := η.atObj
      mod_coh := fun m x => by
        have hm := η.mod_nat m x
        dsimp only [idPsNat, fps, gps]
        rw [eqToMor_map, eqToMor_trans]
        exact hm }
  -- Step 3: Prove IsWeakColimitPs F (inclObj W) (inclCocone κ)
  intro G
  constructor
  · -- Essential surjectivity on 1-cells
    intro θ
    rcases (hLps G).1 θ with ⟨β, ⟨eβ⟩⟩
    refine ⟨PsNat.compNat fps β, ⟨?_⟩⟩
    have h1 := invPsCoconeMod (assocRestrictPsMod (inclCocone κ) fps β)
    have h2 := whiskerRightPsCoconeMod ef_ps β
    exact compPsCoconeMod (compPsCoconeMod h1 h2) eβ
  · -- Full faithfulness on 2-cells
    intro α1 α2
    have hbij := (hLps G).2 (PsNat.compNat gps α1) (PsNat.compNat gps α2)
    -- Helper: given μ : PsMod α1 α2, restrictPsMod (inclCocone κ) μ determines
    -- restrictPsMod (inclCocone κL) (whiskerLeftPsMod gps μ)
    let toL : PsPsCoconeMod (restrictPs (inclCocone κ) α1) (restrictPs (inclCocone κ) α2) →
        PsPsCoconeMod (restrictPs (inclCocone κL) (PsNat.compNat gps α1))
          (restrictPs (inclCocone κL) (PsNat.compNat gps α2)) := fun ν =>
      compPsCoconeMod
        (compPsCoconeMod
          (invPsCoconeMod (assocRestrictPsMod (inclCocone κL) gps α1))
          (whiskerRightPsCoconeMod eg_ps α1))
        (compPsCoconeMod ν
          (compPsCoconeMod
            (invPsCoconeMod (whiskerRightPsCoconeMod eg_ps α2))
            (assocRestrictPsMod (inclCocone κL) gps α2)))
    have hcomm : ∀ (μ : PsMod α1 α2),
        toL (restrictPsMod (inclCocone κ) μ) =
        restrictPsMod (inclCocone κL) (whiskerLeftPsMod gps μ) := by
      intro μ
      apply PsPsCoconeMod.ext
      intro j c x
      dsimp only [toL, compPsCoconeMod, invPsCoconeMod, whiskerRightPsCoconeMod,
        assocRestrictPsMod, restrictPsMod, whiskerLeftPsMod, compPsMod, invPsMod,
        whiskerRightPsMod]
      rw [Grpd.inv_id, (G.obj c).id_comp, (G.obj c).comp_id,
          ← (G.obj c).assoc, (μ.atObj c).nat (((eg_ps.atLeg j).atObj c).app x),
          (G.obj c).assoc, (G.obj c).comp_inv, (G.obj c).comp_id]
    constructor
    · -- Injectivity on 2-cells
      intro μ1 μ2 h
      have hL_eq : restrictPsMod (inclCocone κL) (whiskerLeftPsMod gps μ1) =
          restrictPsMod (inclCocone κL) (whiskerLeftPsMod gps μ2) := by
        rw [← hcomm μ1, ← hcomm μ2, h]
      have hw : whiskerLeftPsMod gps μ1 = whiskerLeftPsMod gps μ2 := hbij.1 hL_eq
      apply PsMod.ext
      intro c x
      -- Pull back along ηps : fps ; gps ≅ id_W
      have h1 := congrArg (fun ν => (ν.atObj c).app ((f.comp c).obj x)) hw
      dsimp only [whiskerLeftPsMod, gps] at h1
      have hnat1 := (μ1.atObj c).nat ((η.atObj c).app x)
      have hnat2 := (μ2.atObj c).nat ((η.atObj c).app x)
      rw [h1] at hnat1
      exact Grpd.cancel_left ((α1.comp c).map ((η.atObj c).app x)) (hnat1.trans hnat2.symm)
    · -- Surjectivity on 2-cells
      intro ν
      rcases hbij.2 (toL ν) with ⟨μL, hμL⟩
      -- Construct μ : PsMod α1 α2 purely by composing PsMod combinators!
      let step1 : PsMod α1 (PsNat.compNat fps (PsNat.compNat gps α1)) :=
        compPsMod (compPsMod (invPsMod (idLeftPsMod α1)) (invPsMod (whiskerRightPsMod ηps α1)))
          (assocPsMod fps gps α1)
      let step2 : PsMod (PsNat.compNat fps (PsNat.compNat gps α1))
          (PsNat.compNat fps (PsNat.compNat gps α2)) :=
        whiskerLeftPsMod fps μL
      let step3 : PsMod (PsNat.compNat fps (PsNat.compNat gps α2)) α2 :=
        compPsMod (compPsMod (invPsMod (assocPsMod fps gps α2)) (whiskerRightPsMod ηps α2))
          (idLeftPsMod α2)
      let μ : PsMod α1 α2 := compPsMod (compPsMod step1 step2) step3
      refine ⟨μ, ?_⟩
      apply PsPsCoconeMod.ext
      intro j c x
      have hηx := congrArg (fun k => ((k.atLeg j).atObj c).app x) hη
      dsimp only [restrictStrMod, hfg_coc, compStrCoconeMod, whiskerRightStrCoconeMod] at hηx
      rw [(W.obj c).id_comp, (W.obj c).comp_id] at hηx
      have hμLx := congrArg (fun k => ((k.atLeg j).atObj c).app x) hμL
      dsimp only [restrictPsMod, toL, compPsCoconeMod, invPsCoconeMod, whiskerRightPsCoconeMod,
        assocRestrictPsMod, compPsMod, invPsMod, whiskerRightPsMod] at hμLx
      rw [Grpd.inv_id, (G.obj c).id_comp, (G.obj c).comp_id] at hμLx
      have hμnat := (μL.atObj c).nat (((ef.atLeg j).atObj c).app x)
      dsimp only [restrictPsMod, μ, step1, step2, step3, compPsMod, invPsMod,
        idLeftPsMod, whiskerRightPsMod, assocPsMod, whiskerLeftPsMod, ηps, fps, gps,
        inclNat]
      dsimp only [restrictPsMod, inclNat, eg_ps] at hμLx
      dsimp only [fps, gps, inclNat, κL] at hμnat
      simp only [Grpd.inv_id, (G.obj c).id_comp, (G.obj c).comp_id]
      let N : (G.obj c).Mor ((α1.comp c).obj (((κ.leg j).comp c).obj x))
          ((α2.comp c).obj (((κ.leg j).comp c).obj x)) := ((ν.atLeg j).atObj c).app x
      change (μL.atObj c).app ((((bicolimCocone F).leg j).comp c).obj x) =
        (G.obj c).comp ((α1.comp c).map (((eg.atLeg j).atObj c).app x))
          ((G.obj c).comp N
            ((G.obj c).inv ((α2.comp c).map (((eg.atLeg j).atObj c).app x)))) at hμLx
      change (G.obj c).comp
          ((G.obj c).comp ((G.obj c).inv ((α1.comp c).map ((η.atObj c).app (((κ.leg j).comp c).obj x))))
            ((μL.atObj c).app ((f.comp c).obj (((κ.leg j).comp c).obj x))))
          ((α2.comp c).map ((η.atObj c).app (((κ.leg j).comp c).obj x))) = N
      rw [hηx, (α1.comp c).map_comp, (α2.comp c).map_comp, Grpd.inv_comp_eq]
      rw [(G.obj c).assoc, ← (G.obj c).assoc ((μL.atObj c).app _), ← hμnat,
          (G.obj c).assoc ((G.obj c).inv ((α1.comp c).map (((eg.atLeg j).atObj c).app x))),
          ← (G.obj c).assoc ((G.obj c).inv ((α1.comp c).map ((g.comp c).map (((ef.atLeg j).atObj c).app x)))),
          ← (G.obj c).assoc ((G.obj c).inv ((α1.comp c).map ((g.comp c).map (((ef.atLeg j).atObj c).app x)))),
          (G.obj c).inv_comp, (G.obj c).id_comp,
          hμLx, (G.obj c).assoc, (G.obj c).assoc, (G.obj c).inv_comp, (G.obj c).comp_id,
          ← (G.obj c).assoc, (G.obj c).inv_comp, (G.obj c).id_comp]

/-! ### Part 6: Non-Degenerate Witness on walkArrow -/

private def constDiagBZ2 : StrDiag walkArrow walkArrow where
  obj := fun _ => constBZ2
  map := fun _ => idStrNat constBZ2
  map_id_obj := fun _ _ _ => rfl
  map_id_mor := fun _ _ {_ _} φ => by cases φ <;> rfl
  map_comp_obj := fun _ _ _ _ => rfl
  map_comp_mor := fun {_ _ _} _ _ _ {_ _} φ => by cases φ <;> rfl

private theorem nondeg_witness :
    ∃ (F : StrDiag walkArrow walkArrow) (L : StrPSh walkArrow)
      (κ : StrPsCocone F L) (x y : (L.obj false).Obj),
      IsWeakColimitStr F L κ ∧ IsWeakColimitPs F (inclObj L) (inclCocone κ) ∧
      x ≠ y ∧ Nonempty ((L.obj false).Mor x y) := by
  refine ⟨constDiagBZ2, bicolimPSh constDiagBZ2, bicolimCocone constDiagBZ2,
    ⟨false, ()⟩, ⟨true, ()⟩,
    bicolim_isWeakColimitStr constDiagBZ2, bicolim_isWeakColimitPs constDiagBZ2, ?_, ?_⟩
  · intro h
    have h1 := congrArg Sigma.fst h
    exact Bool.noConfusion h1
  · exact ⟨Quot.mk (MorRel constDiagBZ2 false) (RawMor.base (F := constDiagBZ2) (c := false) (⟨Or.inr ⟨rfl, rfl⟩⟩ : walkArrow.Mor false true) () () rfl)⟩

end OMA.P_mo_42030

open OMA.S_mo_42030 in
theorem OMA.solution : type_of% @OMA.S_mo_42030.main :=
  ⟨OMA.P_mo_42030.inclNat_inj,
   OMA.P_mo_42030.inclMod_bijective,
   OMA.P_mo_42030.inclNat_not_full,
   fun _ _ F => ⟨OMA.P_mo_42030.bicolimPSh F, OMA.P_mo_42030.bicolimCocone F,
     OMA.P_mo_42030.bicolim_isWeakColimitStr F, OMA.P_mo_42030.bicolim_isWeakColimitPs F⟩,
   fun _ _ F W κ hW => OMA.P_mo_42030.incl_preserves_weakColimit F W κ hW,
   OMA.P_mo_42030.nondeg_witness⟩
