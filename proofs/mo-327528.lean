import OMAStatements.S_mo_327528
import Mathlib
open OMA.S_mo_327528
 theorem OMA.solution : type_of% @OMA.S_mo_327528.main := by
  classical
  intro k A _ _ _ _ _ _ _ n m hm hn x b hb d hd B I hfin hstable
  let C := constants d m
  have hBC : B ≤ C := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩ i hi
    rw [hd, if_neg (by intro h; subst j; exact (Nat.not_le_of_lt hi) hj)]
  letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' rfl
  let f : C →ₗ[B] A ⧸ I :=
    { toFun := fun a => Ideal.Quotient.mk I a.val
      map_add' := by intros; simp
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro a ha
    have haI : a.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    let J := Ideal.span ({a.val} : Set A)
    have hJ : J = ⊥ := by
      apply hstable J (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
      intro i hi y hy
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [Derivation.leibniz, a.property i hi, smul_zero, add_zero]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    apply Subtype.ext
    have H : a.val ∈ J := Ideal.subset_span (Set.mem_singleton _)
    rwa [hJ, Ideal.mem_bot] at H
  have hB : B.FG := Subalgebra.fg_def.mpr ⟨_, (Set.toFinite _).image x, rfl⟩
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Module.Finite B C := Module.Finite.of_injective f inj
  haveI : Algebra.FiniteType B C := inferInstance
  exact (Subalgebra.fg_iff_finiteType C).mpr (Algebra.FiniteType.trans (R := k) (S := B) (A := C) inferInstance inferInstance)
