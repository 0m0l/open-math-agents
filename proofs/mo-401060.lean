import OMAStatements.S_mo_401060
import Mathlib

-- Problem: mo-401060
-- Upstream: https://mathoverflow.net/questions/401060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_401060

namespace OMA.Aux_mo_401060

lemma coord (x : FiniteParticles) (n : ℕ) : includeFinite x n = x n := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    by_cases h : n = i
    · subst n
      simp [includeFinite, lp.coeFn_smul]
    · simp [includeFinite, lp.coeFn_smul, Ne.symm h]

end OMA.Aux_mo_401060

open OMA.Aux_mo_401060

theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  constructor
  · intro h
    let y : Fock := ⟨fun n => (2 : ℂ)⁻¹ ^ n, by
      apply memℓp_gen
      simp only [norm_pow, norm_inv, Complex.norm_ofNat, ENNReal.toReal_ofNat,
        Real.rpow_two]
      simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩
    let e := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0
    obtain ⟨P, _, hp⟩ := h (e.smulRight y)
    let v : FiniteParticles := Finsupp.single 0 1
    have hv : e (includeFinite v) = 1 := by
      change includeFinite v 0 = 1
      simp [coord, v]
    have he := hp v
    rw [ContinuousLinearMap.smulRight_apply, hv, one_smul] at he
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (P v).support
    have hz : y n = 0 := by
      rw [he, coord, Finsupp.notMem_support_iff.mp hn]
    exact (pow_ne_zero n (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))) hz
  · intro h
    have he := congrArg (fun x : FiniteParticles => x 1) (h 1 (Real.pi / 2) [1])
    simp only [heisenbergCreate, evolve, create, LinearMap.comp_apply,
      Finsupp.linearCombination_single, List.foldr, List.length, List.prod_cons, List.prod_nil,
      mul_one, pow_zero, one_smul, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one] at he
    simp [neg_mul, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I] at he
    have hi := congrArg Complex.im he
    norm_num at hi
