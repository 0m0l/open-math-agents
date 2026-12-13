import OMAStatements.S_mo_168559
import Mathlib

open OMA.S_mo_168559 in
theorem key : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
  intro j k hjk hmem
  let φ : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift (fun i : Fin 2 => DihedralGroup.sr (i.val : ZMod 0))
  have hφα : ∀ x, φ (α x) = 1 := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      simp only [α, FreeGroup.lift_apply_of, map_pow, φ]
      rw [sq, DihedralGroup.sr_mul_self]
    | inv_of i =>
      simp only [α, map_inv, FreeGroup.lift_apply_of, map_pow, φ]
      rw [sq, DihedralGroup.sr_mul_self]; simp
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy, one_mul]
  have hab : φ ab = DihedralGroup.r 1 := by
    simp [ab, φ, DihedralGroup.sr_mul_sr]
  obtain ⟨x, hx⟩ := hmem
  have h1 := hφα x
  rw [hx] at h1
  rw [map_mul, map_inv, map_pow, map_pow, hab, DihedralGroup.r_one_pow, DihedralGroup.r_one_pow] at h1
  simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r] at h1
  rw [← DihedralGroup.r_zero, DihedralGroup.r.injEq] at h1
  have h3 : (-(j : ZMod 0) + (k : ZMod 0)) = 0 := by simpa using h1
  have h4 : (-(j : ℤ) + (k : ℤ)) = 0 := by exact_mod_cast h3
  omega

open OMA.S_mo_168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  refine ⟨key, ?_⟩
  rw [Subgroup.index_eq_zero_iff_infinite]
  refine Infinite.of_injective (fun j : ℕ => (QuotientGroup.mk (ab ^ j) : FreeGroup (Fin 2) ⧸ α.range)) ?_
  intro j k h
  by_contra hjk
  exact key j k hjk (QuotientGroup.eq.1 h)
