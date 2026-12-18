import OMAStatements.S_mo_313055

open OMA.S_mo_313055
open CategoryTheory

universe u

theorem OMA.solution : type_of% @OMA.S_mo_313055.main := by
  classical
  intro k A _ _ _ S L N P hP i p hip
  intro hN n
  letI : Module k N := ModuleCat.moduleOfAlgebraModule N
  letI : Module.Finite k N := hN
  let M := P.complex.X n
  obtain ⟨s, hs⟩ := (hP n).fg_top
  let ev : (P.complex.X n ⟶ N) →ₗ[k] (↥s → N) :=
    { toFun := fun f x => f.hom x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  haveI : Module.Finite k (P.complex.X n ⟶ N) := by
    apply Module.Finite.of_injective ev
    intro f g h
    apply ModuleCat.hom_injective
    apply LinearMap.ext_on hs
    intro x hx
    exact congrFun h ⟨x, hx⟩
  let d := Linear.leftComp k N (P.complex.d (n+1) n)
  let K := LinearMap.ker d
  let extMap : K →ₗ[k] Abelian.Ext S N n :=
    { toFun := fun f => P.extMk f.val (n+1) rfl f.property
      map_add' := by
        intro f g
        exact (P.add_extMk f.val g.val (n+1) rfl f.property g.property).symm
      map_smul' := by
        intro r f
        change P.extMk (r • f.val) (n+1) rfl _ = r • P.extMk f.val (n+1) rfl f.property
        have hf : P.complex.d (n+1) n ≫ f.val = 0 := f.property
        have he : f.val ≫ (r • 𝟙 N) = r • f.val := by simp
        calc
          P.extMk (r • f.val) (n+1) rfl (by simp [hf]) =
              P.extMk (f.val ≫ (r • 𝟙 N)) (n+1) rfl (by simp [hf]) := by
                congr 1
          _ = (P.extMk f.val (n+1) rfl hf).comp
                (Abelian.Ext.mk₀ (r • 𝟙 N)) (add_zero n) :=
                  (P.extMk_comp_mk₀ f.val (n+1) rfl hf (r • 𝟙 N)).symm
          _ = r • P.extMk f.val (n+1) rfl hf :=
              (Abelian.Ext.smul_eq_comp_mk₀ _ _).symm }
  haveI : Module.Finite k (Abelian.Ext S N n) := by
    apply Module.Finite.of_surjective extMap
    intro a
    obtain ⟨f, hf, he⟩ := P.extMk_surjective a (n+1) rfl
    exact ⟨⟨f, hf⟩, he⟩
  let res := (Abelian.Ext.mk₀ i).precompOfLinear k N (zero_add n)
  apply Module.Finite.of_surjective res
  intro a
  refine ⟨(Abelian.Ext.mk₀ p).comp a (zero_add n), ?_⟩
  change (Abelian.Ext.mk₀ i).comp ((Abelian.Ext.mk₀ p).comp a (zero_add n)) (zero_add n) = a
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, hip, Abelian.Ext.mk₀_id_comp]
