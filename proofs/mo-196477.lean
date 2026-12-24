import OMAStatements.S_mo_196477
import Mathlib

namespace OMA.W3007

open CategoryTheory CategoryTheory.Limits

/-- The complex line as an object. -/
noncomputable def lineObj : OMA.S_mo_196477.Hilb := { carrier := ℂ }

def toCLM {X Y : OMA.S_mo_196477.Hilb} (f : X ⟶ Y) : X.carrier →L[ℂ] Y.carrier := f

def ofCLM {X Y : OMA.S_mo_196477.Hilb} (f : X.carrier →L[ℂ] Y.carrier) : X ⟶ Y := f

theorem toCLM_comp {X Y Z : OMA.S_mo_196477.Hilb} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    toCLM (f ≫ g) x = toCLM g (toCLM f x) := rfl

noncomputable def lineDiagram : Discrete ℕ ⥤ OMA.S_mo_196477.Hilb :=
  Discrete.functor (fun _ => lineObj)

theorem no_colimit (h : HasColimit lineDiagram) : False := by
  let P := colimit lineDiagram
  let ιm : ℕ → (lineObj ⟶ P) := fun m => colimit.ι lineDiagram ⟨m⟩
  let s : ℕ → ℂ := fun m => ((m : ℂ) + 1) * ((‖toCLM (ιm m)‖ : ℂ) + 1)
  let f : ℕ → (lineObj ⟶ lineObj) := fun m =>
    ofCLM (X := lineObj) (Y := lineObj) (s m • ContinuousLinearMap.id ℂ ℂ)
  let cc : Cocone lineDiagram :=
    { pt := lineObj
      ι := Discrete.natTrans (fun j => f j.as) }
  let g := colimit.desc lineDiagram cc
  have hfac : ∀ m, ιm m ≫ g = f m := fun m => colimit.ι_desc cc ⟨m⟩
  have key : ∀ m : ℕ, ((m : ℝ) + 1) * (‖toCLM (ιm m)‖ + 1) ≤
      ‖toCLM g‖ * (‖toCLM (ιm m)‖ + 1) := by
    intro m
    have h1 : toCLM (ιm m ≫ g) (1 : ℂ) = s m := by
      rw [hfac m]
      change (s m • ContinuousLinearMap.id ℂ ℂ) 1 = s m
      simp
    have h1' : (toCLM g (toCLM (ιm m) (1 : ℂ)) : ℂ) = s m := h1
    have h2 : ‖(toCLM g (toCLM (ιm m) (1 : ℂ)) : ℂ)‖ ≤
        ‖toCLM g‖ * (‖toCLM (ιm m)‖ * ‖(1 : ℂ)‖) :=
      ((toCLM g).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((toCLM (ιm m)).le_opNorm _) (norm_nonneg _))
    rw [h1'] at h2
    have h2' : ‖(s m : ℂ)‖ ≤ ‖toCLM g‖ * (‖toCLM (ιm m)‖ * ‖(1 : ℂ)‖) := h2
    have h3 : ‖s m‖ = ((m : ℝ) + 1) * (‖toCLM (ιm m)‖ + 1) := by
      simp only [s, norm_mul]
      have e1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
        have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have e2 : ‖((‖toCLM (ιm m)‖ : ℂ) + 1)‖ = ‖toCLM (ιm m)‖ + 1 := by
        have : ((‖toCLM (ιm m)‖ : ℂ) + 1) = (((‖toCLM (ιm m)‖ + 1 : ℝ)) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [e1, e2]
    rw [h3, norm_one, mul_one] at h2'
    nlinarith [norm_nonneg (toCLM g), norm_nonneg (toCLM (ιm m))]
  obtain ⟨m, hm⟩ := exists_nat_gt ‖toCLM g‖
  have := key m
  have hpos : 0 < ‖toCLM (ιm m)‖ + 1 := by positivity
  have := le_of_mul_le_mul_right this hpos
  linarith

end OMA.W3007

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_196477.main := by
  intro J D c hc ⟨e⟩
  let X := c.pt
  let F : Discrete ℕ ⥤ X.cat := OMA.W3007.lineDiagram ⋙ e.inverse
  let cc0 : Cocone OMA.W3007.lineDiagram :=
    { pt := OMA.W3007.lineObj
      ι := Discrete.natTrans (fun _ => OMA.W3007.ofCLM (X := OMA.W3007.lineObj)
        (Y := OMA.W3007.lineObj) 0) }
  have hF : HasColimit F := X.consistent (Cat.of (Discrete ℕ)) F ⟨e.inverse.mapCocone cc0⟩
  have hF2 : HasColimit (F ⋙ e.functor) := Adjunction.hasColimit_comp_equivalence F e.functor
  have iso : OMA.W3007.lineDiagram ≅ F ⋙ e.functor :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft OMA.W3007.lineDiagram e.counitIso.symm
      ≪≫ (Functor.associator _ _ _).symm
  exact OMA.W3007.no_colimit (hasColimit_of_iso iso)
