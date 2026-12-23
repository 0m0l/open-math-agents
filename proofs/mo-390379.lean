import OMAStatements.S_mo_390379
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X224w3B
open OMA.S_mo_390379

universe v₁ u₁ v₂ u₂

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

theorem base_unique (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒳} (f f' : R ⟶ S) (φ : a ⟶ b)
    (h : p.IsHomLift f φ) (h' : p.IsHomLift f' φ) : f = f' := by
  rw [IsHomLift.fac p f φ, IsHomLift.fac p f' φ]

/-- the induced base automorphism -/
def baseAut (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) (ψ : Aut s.1) : Aut S :=
  (eqToIso s.2).symm ≪≫ p.mapIso ψ ≪≫ eqToIso s.2

theorem baseAut_lift (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) (ψ : Aut s.1) :
    p.IsHomLift (baseAut p S s ψ).hom ψ.hom := by
  apply IsHomLift.of_fac _ _ _ s.2 s.2
  simp [baseAut]
  rfl

def toAut (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : StackAut p S s →* Aut s.1 where
  toFun g := g.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toAut_bij (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : Function.Bijective (toAut p S s) := by
  constructor
  · intro g h hgh
    change g.1.2 = h.1.2 at hgh
    apply Subtype.ext
    apply Prod.ext _ hgh
    apply Iso.ext
    have h1 := g.2
    have h2 := h.2
    rw [hgh] at h1
    exact base_unique p _ _ _ h1 h2
  · intro ψ
    exact ⟨⟨(baseAut p S s ψ, ψ), baseAut_lift p S s ψ⟩, rfl⟩

def projB (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : StackAut p S s →* Aut S where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

def inclV (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : VerticalAut p S s →* StackAut p S s where
  toFun α := ⟨(1, (Functor.Fiber.fiberInclusion).mapAut s α), α.hom.2⟩
  map_one' := rfl
  map_mul' a b := Subtype.ext (Prod.ext (mul_one 1).symm (map_mul _ a b))

theorem inclV_inj (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : Function.Injective (inclV p S s) := by
  intro α β h
  have h2 := congrArg (fun g => g.1.2.hom) h
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  exact h2

theorem kernel (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) (g : StackAut p S s) :
    projB p S s g = 1 ↔ ∃ α, inclV p S s α = g := by
  constructor
  · intro hg
    change g.1.1 = 1 at hg
    have l1 : p.IsHomLift (𝟙 S) g.1.2.hom := by
      have := g.2
      rw [hg] at this
      exact this
    have l2 : p.IsHomLift (𝟙 S) g.1.2.inv := by
      have := (g⁻¹).2
      change p.IsHomLift (g.1.1⁻¹).hom g.1.2.inv at this
      rw [hg] at this
      exact this
    refine ⟨⟨⟨g.1.2.hom, l1⟩, ⟨g.1.2.inv, l2⟩, ?_, ?_⟩, ?_⟩
    · apply Functor.Fiber.hom_ext; exact g.1.2.hom_inv_id
    · apply Functor.Fiber.hom_ext; exact g.1.2.inv_hom_id
    · apply Subtype.ext
      apply Prod.ext (hg.symm)
      apply Iso.ext
      rfl
  · rintro ⟨α, rfl⟩
    show (1 : Aut S) = 1
    rfl


theorem freeTrans (p : 𝒳 ⥤ 𝒮)
    (_hiso : ∀ {R S : 𝒮} {a b : 𝒳} (φ : R ≅ S) (ψ : a ⟶ b), p.IsHomLift φ.hom ψ → IsIso ψ)
    (S : 𝒮) (s : p.Fiber S) (φ : Aut S) (ψ₁ ψ₂ : LiftOver p S s φ) :
    ∃! α : VerticalAut p S s, α.hom.1 ≫ ψ₁.1 = ψ₂.1 := by
  have := _hiso φ ψ₁.1 ψ₁.2
  have := _hiso φ ψ₂.1 ψ₂.2
  have := ψ₁.2
  have := ψ₂.2
  have : IsIso φ.hom := ⟨⟨φ.inv, φ.hom_inv_id, φ.inv_hom_id⟩⟩
  have l1 : p.IsHomLift (𝟙 S) (ψ₂.1 ≫ inv ψ₁.1) := by
    have : p.IsHomLift (φ.hom ≫ inv φ.hom) (ψ₂.1 ≫ inv ψ₁.1) := inferInstance
    simpa using this
  have l2 : p.IsHomLift (𝟙 S) (ψ₁.1 ≫ inv ψ₂.1) := by
    have : p.IsHomLift (φ.hom ≫ inv φ.hom) (ψ₁.1 ≫ inv ψ₂.1) := inferInstance
    simpa using this
  refine ⟨⟨⟨ψ₂.1 ≫ inv ψ₁.1, l1⟩, ⟨ψ₁.1 ≫ inv ψ₂.1, l2⟩, ?_, ?_⟩, ?_, ?_⟩
  · apply Functor.Fiber.hom_ext
    change (ψ₂.1 ≫ inv ψ₁.1) ≫ (ψ₁.1 ≫ inv ψ₂.1) = 𝟙 _
    simp
  · apply Functor.Fiber.hom_ext
    change (ψ₁.1 ≫ inv ψ₂.1) ≫ (ψ₂.1 ≫ inv ψ₁.1) = 𝟙 _
    simp
  · change (ψ₂.1 ≫ inv ψ₁.1) ≫ ψ₁.1 = ψ₂.1
    simp
  · intro β hβ
    apply Iso.ext
    apply Functor.Fiber.hom_ext
    change β.hom.1 = ψ₂.1 ≫ inv ψ₁.1
    rw [← hβ]
    simp

instance actPt (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) {T : 𝒮} (t : p.Fiber T) (U : 𝒮) :
    MulAction (StackAut p S s) (FiberProdPt p s t U) where
  smul g pt := ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩
  one_smul pt := by
    rcases pt with ⟨x, a, b⟩
    change (⟨x, a ≫ 𝟙 _, b⟩ : FiberProdPt p s t U) = ⟨x, a, b⟩
    rw [Category.comp_id]
  mul_smul g h pt := by
    rcases pt with ⟨x, a, b⟩
    change (⟨x, a ≫ (h.1.2.hom ≫ g.1.2.hom), b⟩ : FiberProdPt p s t U) =
      ⟨x, (a ≫ h.1.2.hom) ≫ g.1.2.hom, b⟩
    rw [Category.assoc]

theorem smul_def (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) {T : 𝒮} (t : p.Fiber T) (U : 𝒮)
    (g : StackAut p S s) (pt : FiberProdPt p s t U) :
    g • pt = ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩ := rfl

theorem rel_smul (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) {T : 𝒮} (t : p.Fiber T) (U : 𝒮)
    (g : StackAut p S s) (pt₁ pt₂ : FiberProdPt p s t U)
    (h : (fiberProdSetoid p s t U) pt₁ pt₂) : (fiberProdSetoid p s t U) (g • pt₁) (g • pt₂) := by
  obtain ⟨ι, h1, h2⟩ := h
  refine ⟨ι, ?_, ?_⟩
  · change ι.hom.1 ≫ (pt₂.2.1 ≫ g.1.2.hom) = pt₁.2.1 ≫ g.1.2.hom
    rw [← Category.assoc, h1]
  · exact h2

instance actQ (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) {T : 𝒮} (t : p.Fiber T) (U : 𝒮) :
    MulAction (StackAut p S s) (Quotient (fiberProdSetoid p s t U)) where
  smul g := Quotient.map (g • ·) (rel_smul p S s t U g)
  one_smul q := by
    induction q using Quotient.ind with
    | _ pt => exact congrArg (Quotient.mk _) (one_smul _ pt)
  mul_smul g h q := by
    induction q using Quotient.ind with
    | _ pt => exact congrArg (Quotient.mk _) (mul_smul g h pt)

theorem proj_id (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) (x : 𝒳)
    (a : x ⟶ s.1) (g : StackAut p S s) :
    p.map (a ≫ g.1.2.hom) ≫ eqToHom s.2 = (p.map a ≫ eqToHom s.2) ≫ g.1.1.hom := by
  have h := g.2
  rw [IsHomLift.fac p g.1.1.hom g.1.2.hom]
  simp

theorem solAll : type_of% @OMA.S_mo_390379.main := by
  intro 𝒮 _ 𝒳 _ p _hiso S s
  refine ⟨⟨MulEquiv.ofBijective (toAut p S s) (toAut_bij p S s)⟩,
    ⟨projB p S s, fun g => rfl, inclV p S s, inclV_inj p S s, kernel p S s⟩,
    fun φ ψ => _hiso φ ψ.1 ψ.2, freeTrans p _hiso S s, fun T t U => ⟨actPt p S s t U, ?_, ?_⟩⟩
  · intro g pt
    exact ⟨rfl, proj_id p S s pt.1.1 pt.2.1 g⟩
  · exact ⟨actQ p S s t U, fun g pt => rfl⟩

end OMA.X224w3B

theorem OMA.solution : type_of% @OMA.S_mo_390379.main := OMA.X224w3B.solAll
