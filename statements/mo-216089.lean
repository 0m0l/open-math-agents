import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# An equality of discriminant and resultant divisors
Source: https://mathoverflow.net/questions/216089
-/

namespace OMA.S_mo_216089

open RootPairing

section Defs

variable (k : Type*) [Field k]

noncomputable abbrev coordRing (M : Type*) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] :=
  MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k

noncomputable def linPoly (M : Type*) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M]
    [Module.Finite ℤ M] : M →ₗ[ℤ] coordRing k M where
  toFun m := ∑ s, (algebraMap ℤ k ((Module.Free.chooseBasis ℤ M).repr m s)) • MvPolynomial.X s
  map_add' m₁ m₂ := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c m := by
    simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]

noncomputable def autAlgHom {ι M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M] (P : RootPairing ι ℤ M N) (g : P.Aut) :
    coordRing k M →ₐ[k] coordRing k M :=
  MvPolynomial.aeval fun s => linPoly k M (g • Module.Free.chooseBasis ℤ M s)

noncomputable def subWeyl {ι M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (P : RootPairing ι ℤ M N) (S_H : Set ι) : Subgroup P.Aut :=
  Subgroup.closure (Equiv.reflection P '' S_H)

end Defs

open Classical in
theorem main :
    ∀ {k : Type} [Field k] {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℤ M]
      [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
      (P : RootPairing ι ℤ M N) [P.IsReduced] (b : P.Base) (S_H : Set ι),
      (∀ i ∈ S_H, P.reflectionPerm i i ∈ S_H) →
      (∀ j ∈ S_H, ∀ i ∈ S_H, P.reflectionPerm j i ∈ S_H) →
      ∃ (D_G D_H R : coordRing k M)
        (hDG : ∀ g ∈ P.weylGroup, autAlgHom k P g D_G = D_G)
        (hDH : ∀ g ∈ subWeyl P S_H, autAlgHom k P g D_H = D_H)
        (hR : ∀ g ∈ subWeyl P S_H, autAlgHom k P g R = R),
        D_G = ∏ i : ι, linPoly k M (P.root i) ∧
        D_H = ∏ i ∈ Finset.univ.filter (· ∈ S_H), linPoly k M (P.root i) ∧
        R = ∏ i ∈ Finset.univ.filter (fun i => b.IsPos i ∧ i ∉ S_H), linPoly k M (P.root i) ∧
        let cH : Subalgebra k (coordRing k M) :=
          { carrier := {f | ∀ g ∈ subWeyl P S_H, autAlgHom k P g f = f}
            mul_mem' := fun hf hg g hgW => by rw [map_mul, hf g hgW, hg g hgW]
            one_mem' := fun g _ => map_one _
            add_mem' := fun hf hg g hgW => by rw [map_add, hf g hgW, hg g hgW]
            zero_mem' := fun g _ => map_zero _
            algebraMap_mem' := fun r g _ => AlgHom.commutes _ r }
        let dG : cH := ⟨D_G, fun g hg => hDG g (Subgroup.closure_mono (Set.image_subset_range _ _) hg)⟩
        let dH : cH := ⟨D_H, hDH⟩
        let r : cH := ⟨R, hR⟩
        Ideal.span {dG} = Ideal.span {dH} * Ideal.span {r} ^ 2 ∧
          Associated dG (dH * r ^ 2) := by
  sorry

end OMA.S_mo_216089
