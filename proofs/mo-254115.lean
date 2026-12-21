import OMAStatements.S_mo_254115

open CategoryTheory Opposite TopologicalSpace TopCat
open OMA.S_mo_254115

namespace OMA.P_mo_254115

universe u

lemma lift_global_section {X : TopCat.{u}} (S : ShortComplex (AbelianSheaf X))
    (hS : S.ShortExact) (hvan : Subsingleton (S.X₁.H 1)) (t : S.X₃.obj.obj (op ⊤)) :
    ∃ s : S.X₂.obj.obj (op ⊤), S.g.hom.app (op ⊤) s = t := by
  let terminal : Limits.IsTerminal (⊤ : Opens X) := Limits.isTerminalTop
  let t₀ := (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal).symm t
  obtain ⟨s₀, hs₀⟩ :=
    Abelian.Ext.covariant_sequence_exact₃ _ hS t₀ (n₁ := 1) rfl (Subsingleton.elim _ _)
  refine ⟨CategoryTheory.Sheaf.H.equiv₀ S.X₂ terminal s₀, ?_⟩
  have hmap : CategoryTheory.Sheaf.H.map S.g 0 s₀ = t₀ := hs₀
  rw [CategoryTheory.Sheaf.H.equiv₀_naturality, hmap]
  exact (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal).apply_symm_apply t

lemma isolated_germ_extension {X : TopCat.{u}} (Q : AbelianSheaf X)
    (x y : X) (hxy : x ≠ y) (hx : IsClosed ({x} : Set X))
    (U : Opens X) (hxU : x ∈ U)
    (hiso : ∀ z ∈ U, z ≠ x → Subsingleton (Q.presheaf.stalk z))
    (a : Q.presheaf.stalk x) :
    ∃ t : Q.obj.obj (op ⊤), Q.presheaf.Γgerm x t = a ∧ Q.presheaf.Γgerm y t = 0 := by
  obtain ⟨V, hVU, hxV, s, hs⟩ := Q.presheaf.exists_le_germ_eq a hxU
  let W : Opens X := ⟨({x} : Set X)ᶜ, hx.isOpen_compl⟩
  let cover : Bool → Opens X
    | false => V
    | true => W
  let sections : (i : Bool) → Q.obj.obj (op (cover i))
    | false => s
    | true => 0
  let inc (i : Bool) : cover i ⟶ (⊤ : Opens X) := homOfLE le_top
  have hcover : (⊤ : Opens X) ≤ ⨆ i, cover i := by
    intro z _
    rw [Opens.mem_iSup]
    by_cases hz : z = x
    · exact ⟨false, hz.symm ▸ hxV⟩
    · exact ⟨true, fun hz' => hz (Set.mem_singleton_iff.mp hz')⟩
  have hW (z : X) (hz : z ∈ W) : z ≠ x :=
    fun e => hz (Set.mem_singleton_iff.mpr e)
  have hcompat : Presheaf.IsCompatible Q.obj cover sections := by
    intro i j
    cases i <;> cases j
    · rw [Subsingleton.elim (Opens.infLELeft (cover false) (cover false))
        (Opens.infLERight (cover false) (cover false))]
    · apply Presheaf.section_ext (F := (show X.Sheaf AddCommGrpCat from Q))
      intro z hz
      exact (hiso z (hVU hz.1) (hW z hz.2)).elim _ _
    · apply Presheaf.section_ext (F := (show X.Sheaf AddCommGrpCat from Q))
      intro z hz
      exact (hiso z (hVU hz.2) (hW z hz.1)).elim _ _
    · rw [Subsingleton.elim (Opens.infLELeft (cover true) (cover true))
        (Opens.infLERight (cover true) (cover true))]
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' (F := Q) cover ⊤ inc hcover sections hcompat
  have hyW : y ∈ W := fun hy' => hxy (Set.mem_singleton_iff.mp hy').symm
  refine ⟨t, ?_, ?_⟩
  · rw [← Q.presheaf.Γgerm_res_apply x hxV t (i := inc false), ht false]
    exact hs
  · rw [← Q.presheaf.Γgerm_res_apply y hyW t (i := inc true), ht true]
    exact (Q.presheaf.germ W y hyW).hom.map_zero

end OMA.P_mo_254115

theorem OMA.solution : type_of% @OMA.S_mo_254115.main := by
  intro X S hS hvan x y hxy hx _ U hxU hiso Vx Vy fiberX fiberY hfiberX _
  have ha : ∃ a : S.X₃.presheaf.stalk x, fiberX a ≠ 0 := by
    by_contra! hz
    apply hfiberX
    ext a
    exact hz a
  obtain ⟨a, ha⟩ := ha
  obtain ⟨t, htx, hty⟩ := OMA.P_mo_254115.isolated_germ_extension S.X₃ x y hxy hx U hxU hiso a
  obtain ⟨s, hs⟩ := OMA.P_mo_254115.lift_global_section S hS hvan t
  have heval (z : X) {V : AddCommGrpCat} (fiber : S.X₃.presheaf.stalk z ⟶ V) :
      value S.g z fiber s = fiber (S.X₃.presheaf.Γgerm z t) := by
    have naturality := Presheaf.stalkFunctor_map_germ_apply
      (F := S.X₂.presheaf) (G := S.X₃.presheaf) ⊤ z (Opens.mem_top z) S.g.hom s
    change (Presheaf.stalkFunctor AddCommGrpCat z).map S.g.hom (S.X₂.presheaf.Γgerm z s) =
      S.X₃.presheaf.Γgerm z (S.g.hom.app (op ⊤) s) at naturality
    unfold value
    rw [naturality, hs]
  refine ⟨s, ?_, ?_⟩
  · rw [heval, hty]
    exact fiberY.hom.map_zero
  · rw [heval, htx]
    exact ha
