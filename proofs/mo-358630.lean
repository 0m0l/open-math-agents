import OMAStatements.S_mo_358630

open OMA.S_mo_358630
open CategoryTheory

namespace OMA.P_mo_358630

variable {G X D : Type} [Group G] [MulAction G X] [Category D]

def point (x : X) : ActionGpd G X := ⟨x⟩

def arrow (x y : X) (g : G) (h : g • x = y) :
    point (G := G) x ⟶ point (G := G) y := ⟨g, h⟩

def label {a b : ActionGpd G X} (f : a ⟶ b) : G :=
  (show {g : G // g • a.val = b.val} from f).val

theorem eqToHom_arrow {x y : X} (h : x = y) :
    eqToHom (congrArg (point (G := G)) h) =
      arrow x y 1 ((one_smul G x).trans h) := by
  cases h
  rfl

def toData (F : ActionGpd G X ⥤ D) : EquivData G X D where
  obj x := F.obj (point x)
  act g x := F.map (arrow x (g • x) g rfl)
  act_one x := by
    rw [← eqToHom_map F (congrArg (point (G := G)) (one_smul G x).symm),
      eqToHom_arrow (one_smul G x).symm]
  act_mul g₂ g₁ x := by
    rw [← eqToHom_map F (congrArg (point (G := G)) (mul_smul g₂ g₁ x).symm),
      ← F.map_comp, ← F.map_comp, eqToHom_arrow (mul_smul g₂ g₁ x).symm]
    apply congrArg F.map
    apply Subtype.ext
    change g₂ * g₁ = (1 * g₂) * g₁
    simp

def fromData (d : EquivData G X D) : ActionGpd G X ⥤ D where
  obj a := d.obj a.val
  map := fun {a b} ⟨g, h⟩ => d.act g a.val ≫ eqToHom (congrArg d.obj h)
  map_id a := by
    change d.act 1 a.val ≫ eqToHom (congrArg d.obj (one_smul G a.val)) = 𝟙 _
    rw [d.act_one]
    simp
  map_comp := by
    intro a b c f k
    rcases a with ⟨x⟩
    rcases b with ⟨y⟩
    rcases c with ⟨z⟩
    rcases f with ⟨g, hg⟩
    rcases k with ⟨k, hk⟩
    change g • x = y at hg
    change k • y = z at hk
    subst y
    subst z
    change d.act (k * g) x ≫ eqToHom (congrArg d.obj (mul_smul k g x)) =
      (d.act g x ≫ eqToHom rfl) ≫ (d.act k (g • x) ≫ eqToHom rfl)
    rw [d.act_mul]
    simp [Category.assoc]

theorem from_to (F : ActionGpd G X ⥤ D) : fromData (toData F) = F := by
  refine CategoryTheory.Functor.ext (F := fromData (toData F)) (G := F) (fun _ => rfl) ?_
  · intro a b f
    rcases a with ⟨x⟩
    rcases b with ⟨y⟩
    rcases f with ⟨g, h⟩
    change g • x = y at h
    subst y
    change F.map (arrow x (g • x) g rfl) ≫ eqToHom rfl =
      eqToHom rfl ≫ F.map (arrow x (g • x) g rfl) ≫ eqToHom rfl
    simp

theorem to_from (d : EquivData G X D) : toData (fromData d) = d := by
  cases d with
  | mk obj act act_one act_mul =>
    simp [fromData, toData, point, arrow]

theorem quotient_iff :
    (quotFunctor G X).IsEquivalence ↔ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  constructor
  · intro h g x hx
    letI := h
    have e : arrow x x g hx = 𝟙 (point x) :=
      (quotFunctor G X).map_injective (Subsingleton.elim _ _)
    exact congrArg label e
  · intro free
    refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
    · intro a b f k _
      rcases f with ⟨g, hg⟩
      rcases k with ⟨k, hk⟩
      apply Subtype.ext
      change g = k
      have h : k⁻¹ * g = 1 :=
        free _ a.val (by rw [mul_smul, hg, ← hk, inv_smul_smul])
      calc
        g = k * (k⁻¹ * g) := by simp [← mul_assoc]
        _ = k := by rw [h, mul_one]
    · intro a b f
      have h : Quotient.mk (MulAction.orbitRel G X) b.val =
          Quotient.mk (MulAction.orbitRel G X) a.val := (Discrete.eq_of_hom f).symm
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact h))
      exact ⟨⟨g, hg⟩, Subsingleton.elim _ _⟩
    · apply Functor.essSurj_of_surj
      rintro ⟨q⟩
      induction q using Quotient.inductionOn with
      | _ x => exact ⟨point x, rfl⟩

end OMA.P_mo_358630

open OMA.P_mo_358630

theorem OMA.solution : type_of% @OMA.S_mo_358630.main := by
  refine ⟨?_, ?_⟩
  · intro G X D _ _ _
    exact ⟨⟨toData, fromData, from_to, to_from⟩⟩
  · intro G X _ _
    exact quotient_iff
