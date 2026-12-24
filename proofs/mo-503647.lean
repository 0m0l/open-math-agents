import OMAStatements.S_mo_503647
import Mathlib

namespace OMA.P_mo_503647
open OMA.S_mo_503647

theorem order_eq (s : DiscSection) : meromorphicOrderAt s.value 0 = (s.exponent : WithTop ℤ) := by
  have hm : MeromorphicAt s.value 0 := by
    have h1 : MeromorphicAt (fun z : ℂ => z ^ s.exponent) 0 := (MeromorphicAt.id 0).zpow _
    have h2 : MeromorphicAt (fun z : ℂ => Complex.exp (s.logUnit z)) 0 :=
      s.analytic.cexp.meromorphicAt
    exact h1.mul h2
  rw [meromorphicOrderAt_eq_int_iff hm]
  refine ⟨fun z => Complex.exp (s.logUnit z), s.analytic.cexp, Complex.exp_ne_zero _, ?_⟩
  exact Filter.Eventually.of_forall (fun z => by simp [DiscSection.value, smul_eq_mul])

theorem periodC_ne : periodC ≠ 0 := by
  unfold periodC; simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem winding_eq (s : DiscSection) (b : BoundaryLog)
    (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    winding b = s.exponent := by
  set g : ℝ → ℂ := fun t => b.path t - (s.exponent * (t * periodC) + s.logUnit (circleParam t))
    with hg
  have hexp : ∀ t, Complex.exp (g t) = 1 := by
    intro t
    rw [hg, Complex.exp_sub, h t, Complex.exp_add, Complex.exp_int_mul]
    unfold DiscSection.value circleParam
    rw [div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _))]
  have hcont : Continuous g := by
    have hc : Continuous circleParam := by unfold circleParam; fun_prop
    have := s.cont
    have := b.cont
    rw [hg]; fun_prop
  have hconst := Complex.isCoveringMap_exp.const_of_comp hcont
    (fun a a' => Subtype.ext (by simp only [hexp])) 1 0
  have hc1 : circleParam 1 = circleParam 0 := by
    unfold circleParam periodC
    simp [Complex.exp_two_pi_mul_I]
  have hw := Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
  have hw' : b.path 1 = b.path 0 + (winding b : ℂ) * periodC := by
    unfold periodC; exact hw
  simp only [hg] at hconst
  rw [hc1] at hconst
  have key : ((winding b : ℂ) - s.exponent) * periodC = 0 := by
    push_cast at hconst
    linear_combination hconst - hw'
  have := (mul_eq_zero.mp key).resolve_right periodC_ne
  exact_mod_cast sub_eq_zero.mp this

end OMA.P_mo_503647

open OMA.S_mo_503647 OMA.P_mo_503647 in
/-- The order of `z^e * exp(L z)` at 0 is `e`, and lifting along the exp covering map
shows the boundary winding is `e`; the rest is additivity of `FreeAbelianGroup.lift`. -/
theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  refine ⟨fun s b h => by rw [order_eq, winding_eq s b h], ?_⟩
  intro I F _ ν s b h
  have hdeg : degree s = obstruction b (curveChain ν) := by
    unfold degree obstruction curveChain
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [FreeAbelianGroup.lift_apply_of, order_eq, winding_eq (s i) (b (ν i)) (h i)]
    rfl
  refine ⟨hdeg, ?_⟩
  intro B hB hd k hk hmem
  have := hB _ hmem
  rw [map_zsmul, ← hdeg, smul_eq_mul] at this
  exact mul_ne_zero hk hd this
