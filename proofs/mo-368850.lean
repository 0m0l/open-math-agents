import OMAStatements.S_mo_368850
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368850.main) := by
  rintro ⟨ψ, ε, hε, -, hd, heq⟩
  have ht : ε / 2 ∈ Set.Ioo 0 ε := ⟨by positivity, by linarith⟩
  set t := ε / 2 with htdef
  have he : Real.exp (-t) < 1 := by simpa using Real.exp_lt_exp.mpr (show -t < 0 by linarith [ht.1])
  have hpos : 0 < 1 - Real.exp (-t) := by linarith
  have hev : (fun u => u / (1 - Real.exp (-u))) =ᶠ[nhds t] ψ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (heq u hu).symm
  have h1 := (hd t ht).congr_of_eventuallyEq hev
  have h2 := (hasDerivAt_id t).div ((hasDerivAt_const t (1:ℝ)).sub
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))) hpos.ne'
  have := h1.unique h2
  simp only [Pi.sub_apply, Function.comp_apply] at this
  simp only [OMA.S_mo_368850.integrand₁, id, zero_sub, one_mul, sub_zero, zero_add,
    Real.log_exp, mul_neg, mul_one, neg_neg] at this
  have hne : (1 - Real.exp (-t)) ≠ 0 := hpos.ne'
  field_simp at this
  have hkey : Real.exp (-t) * (1 + t) = 1 := by nlinarith [this]
  have hlt : t + 1 < Real.exp t := Real.add_one_lt_exp (by linarith [ht.1])
  have hm : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t)]
