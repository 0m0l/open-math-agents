import OMAStatements.S_mo_466754
import Mathlib

-- Problem: mo-466754
-- Upstream: https://mathoverflow.net/questions/466754
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P466754

open CategoryTheory CategoryTheory.Limits OMA.S_mo_466754

universe w

abbrev Psh := (Fin 2)ᵒᵖ ⥤ Type w

theorem topos_psh : IsElementaryTopos (Psh.{w}) := by
  have : EssentiallySmall.{w} (Fin 2) := by
    rw [essentiallySmall_iff_of_thin]
    infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-- The truncated interval: one point at level 0, two points at level 1. -/
def K (X : Type w) : Psh.{w} where
  obj i := X × {b : Fin 2 // b ≤ i.unop}
  map {i j} h := TypeCat.ofHom fun p => (p.1, ⟨min p.2.1 j.unop, min_le_right _ _⟩)
  map_id i := by
    ext p
    · rfl
    · exact congrArg Fin.val (min_eq_left p.2.2)
  map_comp {i j k} f g := by
    ext p
    · rfl
    · have h : k.unop ≤ j.unop := leOfHom g.unop
      change (min p.2.1 k.unop).val = (min (min p.2.1 j.unop) k.unop).val
      rw [min_assoc, min_eq_right h]

def KF : Type w ⥤ Psh.{w} where
  obj := K
  map f := { app := fun i => TypeCat.ofHom fun p => (f p.1, p.2) }

abbrev Ev : Psh.{w} ⥤ Type w := (evaluation _ _).obj (Opposite.op 0)

abbrev J : Psh.{w} ⥤ Psh.{w} := Ev ⋙ KF
abbrev T : Psh.{w} ⥤ Psh.{w} := Ev ⋙ Functor.const _

theorem T_left : (T.{w}).IsLeftAdjoint := by
  have : (Ev.{w}).IsLeftAdjoint := (evaluationAdjunctionLeft _ _).isLeftAdjoint
  have : (Functor.const (Fin 2)ᵒᵖ : Type w ⥤ _).IsLeftAdjoint := constLimAdj.isLeftAdjoint
  infer_instance

abbrev r (i : (Fin 2)ᵒᵖ) : i ⟶ Opposite.op 0 := (homOfLE (Fin.zero_le _)).op

def z (i : (Fin 2)ᵒᵖ) : {b : Fin 2 // b ≤ i.unop} := ⟨0, Fin.zero_le _⟩

theorem nat {F G : Psh.{w}} (f : F ⟶ G) {i j} (h : i ⟶ j) (x : F.obj i) :
    f.app j (F.map h x) = G.map h (f.app i x) :=
  ConcreteCategory.congr_hom (f.naturality h) x

theorem K_map_z {X : Type w} {i j : (Fin 2)ᵒᵖ} (h : i ⟶ j) (x : X) :
    (K X).map h (x, z i) = (x, z j) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact min_eq_left (Fin.zero_le _)

theorem K_map_r {X : Type w} {i : (Fin 2)ᵒᵖ} (p : (K X).obj i) :
    (K X).map (r i) p = (p.1, z _) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact min_eq_right (Fin.zero_le _)

theorem key {X Y : Type w} (f : K X ⟶ (Functor.const _).obj Y) (i) (p : (K X).obj i) :
    f.app i p = f.app (Opposite.op 0) (p.1, z _) := by
  rw [← K_map_r p]
  exact (nat f (r i) p).symm

def M : RelativeMonad J.{w} T.{w} where
  unit X := { app := fun i => TypeCat.ofHom fun p => p.1 }
  extend {X Y} f := (Functor.const _).map (TypeCat.ofHom fun x => f.app (Opposite.op 0) (x, z _))
  extend_unit X := by ext i x; rfl
  unit_extend {X Y} f := by
    ext i p
    exact (key f i p).symm
  extend_comp f g := by ext i x; rfl
  map_eq f := by ext i x; rfl

/-- Presheaves with injective restrictions are algebras. -/
def alg (d : Psh.{w}) (hd : ∀ i, Function.Injective (d.map (r i))) : (M.{w}).Algebra where
  carrier := d
  action {X} f :=
    { app := fun i => TypeCat.ofHom fun x => f.app i (x, z i)
      naturality := by
        intro i j h
        ext x
        have e := nat f h (x, z i)
        have e2 := K_map_z h x
        exact (congrArg (f.app j) e2).symm.trans e }
  unit_action {X} f := by
    ext i p
    apply hd i
    have e1 := nat f (r i) (p.1, z i)
    have e2 := nat f (r i) p
    have e3 := (K_map_z (r i) p.1).trans (K_map_r p).symm
    exact e1.symm.trans ((congrArg (f.app _) e3).trans e2)
  action_comp {X Y} f g := by
    ext i x
    exact congrArg (fun y => g.app i (y, z i)) (key f i (x, z i))

def two (d : Psh.{w}) (p q : d.obj (Opposite.op 1))
    (h : d.map (r _) p = d.map (r _) q) : K PUnit.{w+1} ⟶ d where
  app i := TypeCat.ofHom fun b =>
    d.map (homOfLE (Fin.le_last i.unop)).op (if b.2.1 = 0 then p else q)
  naturality := by
    intro i j f
    ext b
    have hc : ∀ y, d.map f (d.map (homOfLE (Fin.le_last i.unop)).op y)
        = d.map (homOfLE (Fin.le_last j.unop)).op y := by
      intro y
      rw [← types_comp_apply, ← d.map_comp]
      rfl
    refine Eq.trans ?_ (hc _).symm
    change d.map _ (if min b.2.1 j.unop = 0 then p else q) = _
    obtain ⟨j⟩ := j
    obtain ⟨x, b, hb⟩ := b
    fin_cases j
    · have h1 : ∀ c : Prop, ∀ [Decidable c], d.map (r (Opposite.op 1)) (if c then p else q)
          = d.map (r _) p := by
        intro c _
        split_ifs
        · rfl
        · exact h.symm
      exact (h1 _).trans (h1 _).symm
    · have : min b (1 : Fin 2) = b := min_eq_left (Fin.le_last b)
      change d.map _ (if min b (1 : Fin 2) = 0 then p else q) = _
      rw [this]

abbrev one : Psh.{w} := (Functor.const _).obj PUnit

theorem inj (A : (M.{w}).Algebra) (i) : Function.Injective (A.carrier.map (r i)) := by
  obtain ⟨i⟩ := i
  fin_cases i
  · intro p q h
    have e : ∀ y, A.carrier.map (r (Opposite.op (0 : Fin 2))) y = y := fun y =>
      ConcreteCategory.congr_hom (A.carrier.map_id _) y
    exact (e p).symm.trans (Eq.trans h (e q))
  · intro p q h
    let f : (J.{w}).obj one ⟶ A.carrier := two A.carrier p q h
    have hu := A.unit_action f
    let a0 : PUnit.{w+1} × {b : Fin 2 // b ≤ (1 : Fin 2)} := (PUnit.unit, ⟨0, Fin.zero_le _⟩)
    let a1 : PUnit.{w+1} × {b : Fin 2 // b ≤ (1 : Fin 2)} := (PUnit.unit, ⟨1, le_rfl⟩)
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hu (Opposite.op 1)) a0
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hu (Opposite.op 1)) a1
    have h2 := h0.symm.trans h1
    have hi : ∀ y, A.carrier.map (homOfLE (Fin.le_last (1 : Fin 2))).op y = y := fun y =>
      ConcreteCategory.congr_hom (A.carrier.map_id _) y
    exact (hi p).symm.trans (Eq.trans h2 (hi q))

def half : Psh.{w} where
  obj i := ULift (PLift (i.unop = 0))
  map {i j} h := TypeCat.ofHom fun x =>
    ⟨⟨le_antisymm ((leOfHom h.unop).trans x.down.down.le) (Fin.zero_le _)⟩⟩

theorem half_sub (i) (x y : (half.{w}).obj i) : x = y :=
  Subsingleton.elim (α := ULift.{w} (PLift (i.unop = 0))) x y

def A0 : (M.{w}).Algebra := alg half (fun _ _ _ _ => half_sub _ _ _)
def A1 : (M.{w}).Algebra := alg one (fun _ _ _ _ => rfl)

def m : A0.{w} ⟶ A1.{w} :=
  ⟨{ app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }, by intro X f; rfl⟩

theorem m_mono : Mono m.{w} := ⟨by
  intro Z g h _
  apply Subtype.ext
  apply NatTrans.ext
  funext i
  ext x
  exact half_sub i _ _⟩

theorem m_epi : Epi m.{w} := ⟨by
  intro Z g h e
  apply Subtype.ext
  apply NatTrans.ext
  funext i
  ext x
  apply inj Z i
  have e0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Subtype.val e) (Opposite.op 0))
    (ULift.up (PLift.up rfl) : ULift.{w} (PLift ((0 : Fin 2) = 0)))
  exact (nat g.val (r i) x).symm.trans (Eq.trans e0 (nat h.val (r i) x))⟩

theorem not_topos : ¬ IsElementaryTopos (M.{w}).Algebra := by
  rintro ⟨_, h2, _⟩
  have := h2
  have := m_mono.{w}
  have := m_epi.{w}
  have : IsIso m.{w} := isIso_of_mono_of_epi _
  have x : ULift.{w} (PLift ((1 : Fin 2) = 0)) :=
    (inv m.{w}).val.app (Opposite.op 1) PUnit.unit
  exact absurd x.down.down (by decide)

end P466754

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466754.main) := fun h =>
  P466754.not_topos (h P466754.J P466754.T P466754.M P466754.topos_psh P466754.topos_psh
    P466754.T_left)
