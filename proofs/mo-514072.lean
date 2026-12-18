import OMAStatements.S_mo_514072
import Mathlib

-- Problem: mo-514072
-- Upstream: https://mathoverflow.net/questions/514072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_514072

theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  have hd : ∀ (p : ℕ) [Fact p.Prime], differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
    intro p hp
    have h := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ_[p] ℤ_[p] ℤ_[p]
    change _ = _ * Ideal.map (RingHom.id ℤ_[p]) (differentIdeal ℤ_[p] ℤ_[p]) at h
    rw [Ideal.map_id] at h
    rw [← Ideal.one_eq_top]
    exact mul_left_cancel₀ (differentIdeal_ne_bot (A := ℤ_[p]) (B := ℤ_[p]))
      (h.symm.trans (mul_one _).symm)
  have hp : ∀ s : ℂ, HasProd (finiteFactor s) 1 := by
    intro s
    have hf : finiteFactor s = fun _ => 1 := by
      funext p
      let : Fact p.val.Prime := ⟨p.property⟩
      simp [finiteFactor, hd]
    rw [hf]
    exact hasProd_one
  refine ⟨hd, hp, ?_⟩
  intro s hs hs'
  dsimp only
  rw [(hp s).tprod_eq, mul_one, and_self, riemannZeta_one_sub hs hs']
  have hm := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    Real.pi_pos.le (-s)
  rw [Complex.ofReal_ofNat] at hm
  rw [hm, sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one]
  ring
