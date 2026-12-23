import OMAStatements.S_mo_280675
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280675.main) := by
  intro h
  let F : OMA.S_mo_280675.Sh ℤ_[2] ℚ_[2] :=
    { A := PUnit, B := ℚ_[2], res := 0, compat := fun _ _ => by simp }
  let G : OMA.S_mo_280675.Sh ℤ_[2] ℚ_[2] :=
    { A := PUnit, B := ℚ_[2], res := 0, compat := fun _ _ => by simp }
  let H : OMA.S_mo_280675.Sh ℤ_[2] ℚ_[2] :=
    { A := ℤ_[2], B := ℚ_[2], res := (algebraMap ℤ_[2] ℚ_[2]).toAddMonoidHom,
      compat := fun r a => by simp [Algebra.smul_def] }
  let i : OMA.S_mo_280675.Hom G H :=
    { a := 0, b := LinearMap.id, comm := fun x => by simp [G, H] }
  let f : OMA.S_mo_280675.Hom G F :=
    { a := 0, b := LinearMap.id, comm := fun x => by simp [G, F] }
  have hF : OMA.S_mo_280675.Inj F := by
    refine (h ℤ_[2] ℚ_[2] F).mpr ⟨?_, ?_⟩
    · exact ⟨fun X Y _ _ _ _ f' _ g' => ⟨0, fun x => Subsingleton.elim (α := PUnit) _ _⟩⟩
    · exact Module.injective_of_isSemisimpleRing ℚ_[2] ℚ_[2]
  obtain ⟨g, -, hgb⟩ := hF G H i (fun x y _ => Subsingleton.elim (α := PUnit) x y)
    Function.injective_id f
  have h1 := g.comm 1
  have h2 := hgb 1
  have e1 : F.res (g.a 1) = 0 := rfl
  have e2 : H.res 1 = 1 := by simp [H]
  rw [e1, e2] at h1
  have e3 : g.b (i.b 1) = g.b 1 := rfl
  have e4 : f.b 1 = 1 := rfl
  rw [e3, e4] at h2
  rw [h2] at h1
  exact zero_ne_one h1
