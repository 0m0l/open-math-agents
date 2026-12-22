import OMAStatements.S_mo_62389
import Mathlib

-- Problem: mo-62389
-- Upstream: https://mathoverflow.net/questions/62389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped Quaternion
open OMA.S_mo_62389

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62389.main) := by
  intro H
  let f : Bool → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have rel : ∀ r ∈ fillingRelators 0 1, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with rfl | hr
    · simp [knotRelator, meridianWord, secondWord, f]
    · obtain rfl : r = meridianWord ^ (0 : ℤ) * longitudeWord ^ (1 : ℤ) := hr
      simp [longitudeWord, meridianWord, secondWord, f]
      group
  let e : FillingGroup 0 1 →* Multiplicative ℤ := PresentedGroup.toGroup rel
  let m : FillingGroup 0 1 := PresentedGroup.of false
  have em : (e m).toAdd = 1 := congrArg Multiplicative.toAdd
    (PresentedGroup.toGroup.of rel (x := false))
  have unit (a : Quaternion ℝ) (ha : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1) : a ∈ unitary (Quaternion ℝ) := by
    rw [← Quaternion.normSq_def' a] at ha
    constructor
    · rw [Quaternion.star_mul_self, ha, Quaternion.coe_one]
    · rw [Quaternion.self_mul_star, ha, Quaternion.coe_one]
  let i : SU2 := ⟨⟨0,1,0,0⟩, by
    apply unit
    norm_num⟩
  let j : SU2 := ⟨⟨0,0,1,0⟩, by
    apply unit
    norm_num⟩
  let ρ : FillingGroup 0 1 →* SU2 :=
    { toFun := fun g => i ^ (e g).toAdd
      map_one' := by simp
      map_mul' := by intros; simp [zpow_add] }
  have rm : ρ m = i := by change i ^ (e m).toAdd = i; rw [em, zpow_one]
  have nc : ∃ g, ∃ u : SU2, ρ g * u ≠ u * ρ g := by
    refine ⟨m, j, ?_⟩
    rw [rm]
    intro h
    have := congrArg (fun x : SU2 => (x : Quaternion ℝ).imK) h
    change ((i : Quaternion ℝ) * (j : Quaternion ℝ)).imK = ((j : Quaternion ℝ) * (i : Quaternion ℝ)).imK at this
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at this
    norm_num [i,j] at this
  let c : FillingGroup 0 1 → Quaternion ℝ := fun g => (e g).toAdd • (i : Quaternion ℝ)
  have cr : ∀ g, (c g).re = 0 := by
    intro g
    change (e g).toAdd • (0 : ℝ) = 0
    simp
  have cc : ∀ g h, c (g * h) = c g + adjoint (ρ g) (c h) := by
    intro g h
    have hi : ρ g * i * (ρ g)⁻¹ = i := by
      rw [show ρ g * i = i * ρ g from ((Commute.refl i).zpow_left (e g).toAdd).eq,
        mul_inv_cancel_right]
    have hi' : adjoint (ρ g) i = i := congrArg Subtype.val hi
    simp only [c, map_mul, toAdd_mul, add_zsmul]
    unfold adjoint at *
    rw [mul_smul_comm, smul_mul_assoc, hi']
  obtain ⟨v, _, hv⟩ := H 0 1 (by exact ⟨0, 1, by simp⟩) ρ nc c cr cc
  have h := congrArg QuaternionAlgebra.imI (hv m)
  rw [rm, show c m = i by simp [c, em]] at h
  change (1 : ℝ) = ((i : Quaternion ℝ) * v * star (i : Quaternion ℝ)).imI - v.imI at h
  simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h
  norm_num [i] at h
