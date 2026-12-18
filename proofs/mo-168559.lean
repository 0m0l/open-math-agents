import OMAStatements.S_mo_168559
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_168559

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let ψ : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift fun i => DihedralGroup.sr (if i = 0 then 0 else 1)
  have hcomp : ψ.comp α = 1 :=
    FreeGroup.lift.symm.injective <| funext fun i => by
      change ψ (α (FreeGroup.of i)) = 1
      dsimp only [ψ]
      rw [α, FreeGroup.lift_apply_of, map_pow, FreeGroup.lift_apply_of, sq,
        DihedralGroup.sr_mul_self]
  have hψab : ψ ab = DihedralGroup.r 1 := by
    dsimp only [ψ]
    rw [ab, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      if_pos rfl, if_neg (by decide), DihedralGroup.sr_mul_sr, sub_zero]
  have hcoset : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    rintro j k hjk ⟨w, hw⟩
    have h1 : (ψ.comp α) w = ψ ((ab ^ j)⁻¹ * ab ^ k) := congrArg ψ hw
    rw [hcomp, MonoidHom.one_apply, map_mul, map_inv, map_pow, map_pow,
      hψab, DihedralGroup.r_one_pow, DihedralGroup.r_one_pow, DihedralGroup.inv_r,
      DihedralGroup.r_mul_r, DihedralGroup.one_def] at h1
    have h2 : (0 : ℤ) = -(j : ℤ) + (k : ℤ) := DihedralGroup.r.inj h1
    omega
  refine ⟨hcoset, Subgroup.index_eq_zero_iff_infinite.mpr ?_⟩
  refine Infinite.of_injective (fun k : ℕ => (QuotientGroup.mk (s := α.range) (ab ^ k))) ?_
  intro j k h
  by_contra hjk
  exact hcoset j k hjk (QuotientGroup.eq.mp h)
