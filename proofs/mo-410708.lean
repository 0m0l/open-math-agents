import OMAStatements.S_mo_410708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410708.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Fine Selmer subgroup inclusion and exact localization kernel
    intro H S _ L _ Sel loc fine
    have hmem : ∀ x : H, x ∈ fine ↔ x ∈ Sel ∧ ∀ v : S, loc v x = 0 := fun x ↦ by
      simp [fine, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    refine ⟨inf_le_left, hmem, ?_⟩
    refine ⟨{ toFun := fun x v ↦ loc v x.1
              map_zero' := by funext v; simp
              map_add' := fun x y ↦ by funext v; simp }, fun x ↦ ?_⟩
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
      Pi.zero_apply, hmem]
    exact ⟨fun hv ↦ ⟨x.2, hv⟩, fun h ↦ h.2⟩
  · -- 2. Quotient preserves p^m-torsion and finiteness (mu = 0 monotonicity)
    intro M N _ _ f p m hsurj htor
    refine ⟨fun y ↦ ?_, fun hfin ↦ by
      have := hfin
      exact Finite.of_surjective f hsurj⟩
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← map_nsmul, htor x, map_zero]
  · -- 3. Exact cokernel factorization of dual maps
    intro M N D _ _ _ i f h0
    refine ⟨QuotientAddGroup.lift i.range f (by
      rintro _ ⟨x, rfl⟩; exact h0 x), fun _ ↦ rfl⟩
  · -- 4. Lagrange degree bound for Q(E[p]) <= GL_2(ZMod p)
    intro p hp G
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = p * (p - 1) ^ 2 * (p + 1) := by
      rw [Matrix.card_GL_field]
      simp [ZMod.card]
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
      have h2 : p ^ 2 - p = p * (p - 1) := by
        zify [show 1 ≤ p by omega, show p ≤ p ^ 2 by nlinarith]; ring
      rw [h1, h2]; ring
    have hdvd : Nat.card G ∣ p * (p - 1) ^ 2 * (p + 1) := by
      rw [← hgl]
      exact Subgroup.card_subgroup_dvd_card G
    have hpos : 0 < p * (p - 1) ^ 2 * (p + 1) := by
      have h1 : 0 < p - 1 := by have := hp.two_le; omega
      have h2 : 0 < p := hp.pos
      positivity
    exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩
