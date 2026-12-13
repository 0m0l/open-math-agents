import OMAStatements.S_mo_292194

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_292194.main := by
  classical
  intro X Y f hX _ hp _ _ hbir hfin ht
  let : IsIntegral X.left := hX
  let : IsProper X.hom := hp
  let : Finite (Aut Y) := hfin
  obtain ⟨U, i, j, _, _, hi, _, hji⟩ := hbir
  let : IsDominant i := hi
  obtain ⟨s, hs⟩ := ht
  choose b hb e using hs
  let g : Aut X → s × Aut Y := fun a =>
    (⟨b a, hb a⟩, (Over.forget X).mapIso (e a).some)
  have he (a : Aut X) : (g a).2.hom ≫ (f ≫ (b a).hom) = f ≫ a.hom :=
    Over.w (e a).some.hom
  apply Finite.of_injective g
  intro a c h
  have hbc : b a = b c := congrArg (fun p : s × Aut Y => p.1.val) h
  have hgc := congrArg Prod.snd h
  have hf : f ≫ a.hom = f ≫ c.hom := by
    rw [← he a, ← he c, hbc, hgc]
  have hleft := congrArg (fun k : Y ⟶ X => k.left) hf
  have hcomp : i ≫ a.hom.left = i ≫ c.hom.left := by
    simp only [Over.comp_left] at hleft
    simpa only [← hji, Category.assoc] using congrArg (fun k => j ≫ k) hleft
  have hbase : a.hom.left ≫ X.hom = c.hom.left ≫ X.hom := by simp
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated X.hom hbase i hcomp
