import OMAStatements.S_mo_327638
import Mathlib
open MeasureTheory Set
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327638.main) := by
  intro H
  obtain ⟨C, hC⟩ := H Real.exp 0 0 le_rfl Real.contDiff_exp
  have h : ∀ᵐ t : ℝ ∂volume, t ∉ range (Nat.cast : ℕ → ℝ) :=
    (Set.countable_range _).ae_notMem _
  have hg : ∀ x : ℝ, (fun t : ℝ => OMA.S_mo_327638.caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t) =ᵐ[volume] fun _ => 0 := by
    intro x
    filter_upwards [h] with t ht
    have : t ≠ (⌈t⌉₊ : ℝ) := fun e => ht ⟨_, e.symm⟩
    simp [OMA.S_mo_327638.caputo, this]
  set x : ℝ := max 1 (C+1) with hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hs : Summable (fun n : ℕ => iteratedDeriv n Real.exp 0 * (x - 0)^n / (n.factorial : ℝ)) := by
    simpa [iteratedDeriv_eq_iterate, Real.iter_deriv_exp] using Real.summable_pow_div_factorial x
  have hi : IntegrableOn (fun t : ℝ => OMA.S_mo_327638.caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t) (Ici 0) :=
    (integrable_zero _ _ _).congr (ae_restrict_of_ae (hg x).symm)
  have := hC x hx0 hs hi
  have e : ∫ t in Ici (0:ℝ), OMA.S_mo_327638.caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae (hg x))]; simp
  rw [e, sub_zero, abs_of_pos (Real.exp_pos x)] at this
  have h1 := Real.add_one_le_exp x
  have h2 : C + 1 ≤ x := le_max_right _ _
  linarith
