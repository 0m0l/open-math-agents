import OMAStatements.S_mo_217779
import Mathlib
-- Credit: @pankajarm

namespace OMA.X101w8A

open OMA.S_mo_217779

theorem ext_comp {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra K L] [Algebra ℚ L]
    {m : ℕ} (E : Equations ℚ m) :
    extendEquations (L := L) (extendEquations (L := K) E) = extendEquations (L := L) E := by
  unfold extendEquations
  rw [Set.image_image]
  apply Set.image_congr
  intro p _
  rw [MvPolynomial.map_map]
  have hc : (algebraMap K L).comp (algebraMap ℚ K) = algebraMap ℚ L := Subsingleton.elim _ _
  rw [hc]

theorem listed : ListedType 2 (CartanMatrix.C 2) 1 := by
  right; right; left
  exact ⟨le_refl 2, 1, rfl, rfl, rfl⟩

theorem disp : ¬ (type_of% @OMA.S_mo_217779.main) := by
  intro h
  obtain ⟨m, E, _, hE⟩ := h 2 (CartanMatrix.C 2) 1 listed
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hT, _⟩ := hE 2 hp (Padic 2) inferInstance (Algebra.id _) inferInstance
  obtain ⟨L, iL, iA, iF, hS, _⟩ := hT
  obtain ⟨_, _, hR⟩ := hE 2 hp L iL iA iF
  have h2 := hR.2 2
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[2] L).injective
  rw [ext_comp] at hS
  have := h2 hS
  omega

end OMA.X101w8A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217779.main) := OMA.X101w8A.disp
