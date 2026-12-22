import OMAStatements.S_mo_150441

-- Credit: @altock

open MeasureTheory OMA.S_mo_150441 Set

-- Dirac at zero; the Lp topology is T1 (via a positive-measure tail set when p = 0, the quasi-norm
-- otherwise), so the Borel space has measurable singletons and every pullback fixes the Dirac law.
theorem OMA.solution : type_of% @OMA.S_mo_150441.main := by
  intro X G _ _ _ _ _ μ h _ p T
  let _ := lpTopology μ p
  let _ := borel (Lp ℝ p μ)
  have : BorelSpace (Lp ℝ p μ) := ⟨rfl⟩
  have : T1Space (Lp ℝ p μ) := ⟨fun a => ⟨.basic _ fun f hf => ?_⟩⟩
  · exact ⟨.dirac 0, inferInstance, fun g => by simp [T], fun A _ _ => by by_cases h : 0 ∈ A <;> simp [h]⟩
  by_cases hp : p = 0
  · obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (s := fun n : ℕ => {x | 1 / (n + 1 : ℝ) ≤ ‖(f - a) x‖})
      fun h0 => hf (sub_eq_zero.1 (Lp.eq_zero_iff_ae_eq_zero.2 (measure_mono_null (fun x hx => mem_iUnion.2 ((exists_nat_one_div_lt (norm_pos_iff.2 hx)).imp fun _ => le_of_lt)) h0)))
    exact ⟨1 / (n + 1), Nat.one_div_pos_of_nat, _, hn, fun u hu (e : u = a) => by subst e; simp [basicNh, hp] at hu⟩
  · exact ⟨_, lt_of_le_of_ne' ENNReal.toReal_nonneg (mt (Lp.norm_eq_zero_iff (pos_iff_ne_zero.2 hp)).1 (sub_ne_zero.2 hf)), 1, one_pos, fun u hu (e : u = a) => by subst e; simp [basicNh, hp, Lp.norm_def] at hu⟩
