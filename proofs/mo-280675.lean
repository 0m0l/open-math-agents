import OMAStatements.S_mo_280675
import Mathlib

/-!
The direction from injectivity of the two modules to injectivity of the diagram fails.
Over R = Z_2 with K = Q_2, the diagram F = (0, K, 0) has injective components, but the
monomorphism (0, K, 0) -> (K, K, id) shows that F is not injective: an extension g of the
identity would satisfy 0 = F.res (g.a 1) = g.b 1 = 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280675.main) := by
  intro h
  let F : OMA.S_mo_280675.Sh (PadicInt 2) (Padic 2) :=
    { A := PUnit, B := Padic 2, ag := inferInstance, bg := inferInstance,
      am := inferInstance, bm := inferInstance, res := 0,
      compat := fun _ _ => (smul_zero _).symm }
  let H : OMA.S_mo_280675.Sh (PadicInt 2) (Padic 2) :=
    { A := Padic 2, B := Padic 2, ag := inferInstance, bg := inferInstance,
      am := inferInstance, bm := inferInstance, res := AddMonoidHom.id _,
      compat := fun r a => Algebra.smul_def r a }
  have hA : Module.Injective (PadicInt 2) F.A := by
    refine ⟨?_⟩
    intro X Y _ _ _ _ f _ g
    exact ⟨0, fun _ => rfl⟩
  have hB : Module.Injective (Padic 2) F.B := by
    refine ⟨?_⟩
    intro X Y _ _ _ _ f hf g
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨g.comp r, fun x => ?_⟩
    show g (r (f x)) = g x
    rw [show r (f x) = x from LinearMap.congr_fun hr x]
  have hInj : OMA.S_mo_280675.Inj F := (h (PadicInt 2) (Padic 2) F).mpr ⟨hA, hB⟩
  let i : OMA.S_mo_280675.Hom F H := { a := 0, b := LinearMap.id, comm := fun _ => rfl }
  let f : OMA.S_mo_280675.Hom F F :=
    { a := LinearMap.id, b := LinearMap.id, comm := fun _ => rfl }
  obtain ⟨g, -, hgb⟩ := hInj F H i (fun _ _ _ => rfl) (fun _ _ hxy => hxy) f
  have h3 : (0 : Padic 2) = 1 := (g.comm (1 : Padic 2)).trans (hgb (1 : Padic 2))
  exact zero_ne_one h3
