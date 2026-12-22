import OMAStatements.S_mo_327638

open OMA.S_mo_327638 MeasureTheory

namespace OMA.P_mo_327638

lemma key (x : ℝ) :
    (fun t : ℝ => caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t) =ᵐ[volume] (fun _ => (0:ℝ)) := by
  have h0 : volume (Set.range (Nat.cast : ℕ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero _
  rw [Filter.EventuallyEq, ae_iff]
  apply measure_mono_null _ h0
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  by_contra hn
  apply ht
  have : t ≠ (⌈t⌉₊ : ℝ) := fun e => hn ⟨_, e.symm⟩
  simp [caputo, this]

end OMA.P_mo_327638

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327638.main) := by
  intro h
  obtain ⟨C, hC⟩ := h Real.exp 0 0 le_rfl Real.contDiff_exp
  set x : ℝ := max C 0 + 1 with hx
  have hxpos : (0:ℝ) < x := by
    have := le_max_right C 0
    linarith
  have hsum : Summable (fun n : ℕ => iteratedDeriv n Real.exp 0 * (x - 0)^n / (n.factorial : ℝ)) := by
    have := Real.summable_pow_div_factorial x
    refine this.congr ?_
    intro n
    simp [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hk : (fun t : ℝ => caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t)
      =ᵐ[volume.restrict (Set.Ici 0)] (fun _ => (0:ℝ)) :=
    ae_restrict_of_ae (OMA.P_mo_327638.key x)
  have hint : IntegrableOn (fun t : ℝ => caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t)
      (Set.Ici 0) :=
    (integrable_zero _ _ _).congr (Filter.EventuallyEq.symm hk)
  have hb := hC x hxpos hsum hint
  have hz : ∫ t in Set.Ici (0:ℝ), caputo 0 Real.exp t 0 / Real.Gamma (1+t) * (x-0)^t = 0 := by
    rw [integral_congr_ae hk]
    simp
  rw [hz, sub_zero] at hb
  have h1 := Real.add_one_le_exp x
  have h2 := le_abs_self (Real.exp x)
  have := le_max_left C 0
  linarith
