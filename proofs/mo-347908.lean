import OMAStatements.S_mo_347908
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g hf hdeg hrank hroots hperm
  intro y S
  classical
  have hσ : ∀ σ : L ≃ₐ[K] L, σ y = MvPolynomial.aeval (fun i => α (perm σ i)) g := by
    intro σ
    have := MvPolynomial.comp_aeval_apply (f := fun i => α i) (σ : L →ₐ[K] L) g
    simp only [AlgEquiv.coe_toAlgHom, hperm] at this
    exact this
  set c := ConjRootClass.mk K y with hc
  have hcar : ∀ x, x ∈ S ↔ x ∈ c.carrier := by
    intro x
    rw [ConjRootClass.mem_carrier, hc, ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, hσ]
  let _ : Fintype c.carrier := Fintype.ofFinset S hcar
  have hmap := ConjRootClass.minpoly.map_eq_prod c
  have hmin : c.minpoly = minpoly K y := ConjRootClass.minpoly_mk y
  have htf : c.carrier.toFinset = S := by
    ext x
    rw [Set.mem_toFinset, ← hcar]
  rw [hmin, htf] at hmap
  refine ⟨hmap, fun P hP => ?_⟩
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hP, hmap]
