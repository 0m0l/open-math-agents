import OMAStatements.S_mo_76767
import Mathlib.LinearAlgebra.Dimension.DivisionRing

open OMA.S_mo_76767

theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have surjOfSection (h : ∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) :
      Function.Surjective dπ := by
    obtain ⟨ds, hds⟩ := h
    intro y
    exact ⟨ds y, congrArg (fun f : TY →ₗ[K] TY => f y) hds⟩
  have rankNullity (hs : Function.Surjective dπ) :
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    have h := (LinearMap.ker dπ).finrank_quotient_add_finrank
    rw [LinearEquiv.finrank_eq (dπ.quotKerEquivOfSurjective hs)] at h
    exact (Nat.add_comm _ _).trans h
  have kerRank (hs : Function.Surjective dπ) :
      Module.finrank K (LinearMap.ker dπ) = Module.finrank K TX - Module.finrank K TY := by
    rw [← rankNullity hs, Nat.add_sub_cancel]
  constructor
  · intro h
    exact ⟨surjOfSection h, rankNullity (surjOfSection h), kerRank (surjOfSection h)⟩
  · intro h
    have nonsurj : ¬ Function.Surjective dπ := fun hs => (Nat.ne_of_lt h) (kerRank hs).symm
    exact ⟨nonsurj, fun hds => nonsurj (surjOfSection hds)⟩
