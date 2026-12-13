import OMAStatements.S_mo_463031
import Mathlib

/-!
# Proof of kernels and cokernels in Serre quotients (`mo-463031`)

Using the right calculus of fractions for `P.isoModSerre`
(`Localization.exists_rightFraction`), any morphism `φ : Q.obj X ⟶ Q.obj Y` in a
Serre quotient `D` is represented by `Q.map s ≫ φ = Q.map f` with `s` inverted
by `Q`. Exactness of `Q` (`SerreClassLocalization.preservesKernel` and
`SerreClassLocalization.preservesCokernel`) transports the kernel and cokernel of
`f` in `C` to `Q.map (kernel.ι f)` and `Q.map (cokernel.π f)` for `Q.map f`, and
postcomposing `Q.map (kernel.ι f)` with the isomorphism `Q.map s` gives a kernel
fork of `φ`, while `Q.map (cokernel.π f)` directly gives a cokernel cofork of `φ`.
-/

namespace OMA.P_mo_463031

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

private lemma solve_main : ∀ (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (X Y : C) (φ : Q.obj X ⟶ Q.obj Y),
  ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y), P.isoModSerre s ∧ Q.map s ≫ φ = Q.map f ∧
    (∃ h : (Q.map (kernel.ι f) ≫ Q.map s) ≫ φ = 0,
      Nonempty (IsLimit (KernelFork.ofι (Q.map (kernel.ι f) ≫ Q.map s) h))) ∧
    (∃ h : φ ≫ Q.map (cokernel.π f) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Q.map (cokernel.π f)) h))) := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  have _ : P.isoModSerre.HasRightCalculusOfFractions :=
    ObjectProperty.SerreClassLocalization.instHasRightCalculusOfFractionsIsoModSerre P
  have _ : HasZeroObject D :=
    ObjectProperty.SerreClassLocalization.hasZeroObject Q P
  obtain ⟨z, hz⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  refine ⟨z.X', z.s, z.f, z.hs, ?_, ?_, ?_⟩
  · have hcomp : Q.map z.s ≫ φ = Q.map z.f := by
      rw [hz, MorphismProperty.RightFraction.map_s_comp_map]
    exact hcomp
  · have hcomp : Q.map z.s ≫ φ = Q.map z.f := by
      rw [hz, MorphismProperty.RightFraction.map_s_comp_map]
    have _ : IsIso (Q.map z.s) :=
      MorphismProperty.RightFraction.instIsIsoMapSOfIsLocalization z
    have _ : PreservesLimit (parallelPair z.f 0) Q :=
      ObjectProperty.SerreClassLocalization.preservesKernel Q P z.f
    have hkf : IsLimit (KernelFork.ofι (Q.map (kernel.ι z.f))
        (by rw [← Q.map_comp, kernel.condition, Q.map_zero])) :=
      (isLimitMapConeForkEquiv' Q (kernel.condition z.f))
        (isLimitOfPreserves Q (kernelIsKernel z.f))
    have hk_zero : (Q.map (kernel.ι z.f) ≫ Q.map z.s) ≫ φ = 0 := by
      rw [Category.assoc, hcomp, ← Q.map_comp, kernel.condition, Q.map_zero]
    have hinv_f : inv (Q.map z.s) ≫ Q.map z.f = φ := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    refine ⟨hk_zero, ⟨KernelFork.IsLimit.ofι (Q.map (kernel.ι z.f) ≫ Q.map z.s) hk_zero
      (fun {W'} g' eq' =>
        hkf.lift (KernelFork.ofι (g' ≫ inv (Q.map z.s)) (by rw [Category.assoc, hinv_f, eq'])))
      (fun {W'} g' eq' => by
        have hfac : hkf.lift (KernelFork.ofι (g' ≫ inv (Q.map z.s))
              (by rw [Category.assoc, hinv_f, eq'])) ≫
            Q.map (kernel.ι z.f) = g' ≫ inv (Q.map z.s) :=
          hkf.fac _ WalkingParallelPair.zero
        rw [← Category.assoc, hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      (fun {W'} g' eq' m hm => by
        have hm0 : m ≫ Q.map (kernel.ι z.f) = g' ≫ inv (Q.map z.s) := by
          rw [IsIso.eq_comp_inv, Category.assoc]
          exact hm
        have hfac : hkf.lift (KernelFork.ofι (g' ≫ inv (Q.map z.s))
              (by rw [Category.assoc, hinv_f, eq'])) ≫
            Q.map (kernel.ι z.f) = g' ≫ inv (Q.map z.s) :=
          hkf.fac _ WalkingParallelPair.zero
        apply hkf.hom_ext
        intro j
        cases j with
        | zero =>
          change m ≫ Q.map (kernel.ι z.f) =
            hkf.lift (KernelFork.ofι (g' ≫ inv (Q.map z.s)) _) ≫ Q.map (kernel.ι z.f)
          rw [hm0, hfac]
        | one =>
          have heq := congrArg (· ≫ Q.map z.f) (hm0.trans hfac.symm)
          simpa [Fork.app_one_eq_ι_comp_left, Category.assoc] using heq)⟩⟩
  · have hcomp : Q.map z.s ≫ φ = Q.map z.f := by
      rw [hz, MorphismProperty.RightFraction.map_s_comp_map]
    have _ : IsIso (Q.map z.s) :=
      MorphismProperty.RightFraction.instIsIsoMapSOfIsLocalization z
    have _ : PreservesColimit (parallelPair z.f 0) Q :=
      ObjectProperty.SerreClassLocalization.preservesCokernel Q P z.f
    have hcf : IsColimit (CokernelCofork.ofπ (Q.map (cokernel.π z.f))
        (by rw [← Q.map_comp, cokernel.condition, Q.map_zero])) :=
      (isColimitMapCoconeCoforkEquiv' Q (cokernel.condition z.f))
        (isColimitOfPreserves Q (cokernelIsCokernel z.f))
    have hc_zero : φ ≫ Q.map (cokernel.π z.f) = 0 := by
      calc
        φ ≫ Q.map (cokernel.π z.f)
            = inv (Q.map z.s) ≫ Q.map z.s ≫ φ ≫ Q.map (cokernel.π z.f) := by
          rw [IsIso.inv_hom_id_assoc]
        _ = inv (Q.map z.s) ≫ (Q.map z.s ≫ φ) ≫ Q.map (cokernel.π z.f) := by
          simp only [Category.assoc]
        _ = inv (Q.map z.s) ≫ Q.map z.f ≫ Q.map (cokernel.π z.f) := by
          rw [hcomp]
        _ = inv (Q.map z.s) ≫ Q.map (z.f ≫ cokernel.π z.f) := by
          rw [Q.map_comp]
        _ = 0 := by
          rw [cokernel.condition, Q.map_zero, comp_zero]
    refine ⟨hc_zero, ⟨CokernelCofork.IsColimit.ofπ (Q.map (cokernel.π z.f)) hc_zero
      (fun {Z'} g' eq' =>
        hcf.desc (CokernelCofork.ofπ g' (by
          rw [← hcomp, Category.assoc, eq', comp_zero])))
      (fun {Z'} g' eq' =>
        hcf.fac (CokernelCofork.ofπ g' (by
          rw [← hcomp, Category.assoc, eq', comp_zero])) WalkingParallelPair.one)
      (fun {Z'} g' eq' m hm => by
        have hfac : Q.map (cokernel.π z.f) ≫
            hcf.desc (CokernelCofork.ofπ g' (by
              rw [← hcomp, Category.assoc, eq', comp_zero])) = g' :=
          hcf.fac _ WalkingParallelPair.one
        apply hcf.hom_ext
        intro j
        cases j with
        | one =>
          change Q.map (cokernel.π z.f) ≫ m =
            Q.map (cokernel.π z.f) ≫ hcf.desc (CokernelCofork.ofπ g' _)
          rw [hm, hfac]
        | zero =>
          have heq := congrArg (Q.map z.f ≫ ·) (hm.trans hfac.symm)
          simpa [Cofork.app_zero_eq_comp_π_left, Category.assoc] using heq)⟩⟩

end OMA.P_mo_463031

theorem OMA.solution : type_of% @OMA.S_mo_463031.main :=
  OMA.P_mo_463031.solve_main
