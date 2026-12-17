import OMAStatements.S_mo_342792
import Mathlib

namespace OMA.P342792
open OMA.S_mo_342792

theorem part1 {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, fun Y _ u hu => ?_⟩
  have hfix : ∀ l ∈ K.map f, l • u (QuotientGroup.mk 1) = u (QuotientGroup.mk 1) := by
    rintro l ⟨k, hk, rfl⟩
    rw [← hu k (QuotientGroup.mk 1)]
    congr 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simpa using hk
  let v : H ⧸ K.map f → Y := fun x => Quotient.liftOn' x (fun h => h • u (QuotientGroup.mk 1))
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have := hfix _ hab
      calc a • u (QuotientGroup.mk 1) = a • ((a⁻¹ * b) • u (QuotientGroup.mk 1)) := by rw [this]
        _ = b • u (QuotientGroup.mk 1) := by rw [smul_smul, mul_inv_cancel_left])
  have hv : ∀ h : H, v (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1) := fun h => rfl
  refine ⟨v, ⟨fun h x => ?_, fun a => ?_⟩, ?_⟩
  · induction x using QuotientGroup.induction_on with
    | H z => rw [MulAction.Quotient.smul_mk, hv, hv, smul_smul, smul_eq_mul]
  · rw [hv, ← hu a (QuotientGroup.mk 1), MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  · rintro w ⟨hw1, hw2⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H z =>
      have h1 : (QuotientGroup.mk z : H ⧸ K.map f) = z • (QuotientGroup.mk 1 : H ⧸ K.map f) := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [hv, h1, hw1]
      congr 1
      have h2 : (QuotientGroup.mk 1 : H ⧸ K.map f) = QuotientGroup.mk (f 1) := by rw [map_one]
      rw [h2, hw2]

end OMA.P342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => OMA.P342792.part1 f K, fun n k _ _ => ?_⟩
  have h : OMA.S_mo_342792.period (k * n) =
      (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k) := by
    unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
    rw [MonoidHom.map_zpowers]
    congr 1
    simp [zpowersHom_apply]
  rw [h]
  exact OMA.P342792.part1 _ _
