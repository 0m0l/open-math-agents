import FormalConjectures.ErdosProblems.«285»

/-! Shorter proof of `Erdos285.erdos_285.variants.lb`. -/

open Real

theorem OMA.solution : type_of% @Erdos285.erdos_285.variants.lb := by
  intro f S _ h
  have he := one_lt_exp_iff.2 one_pos
  refine ⟨fun k => -((k : ℝ) + 1)⁻¹, ?_, fun k hk => ?_⟩
  · change (fun k : ℕ => -((k : ℝ) + 1)⁻¹) =o[Filter.atTop] (fun _ => (1 : ℝ))
    simpa [Asymptotics.isLittleO_one_iff] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  · obtain ⟨n, hn, h0, hsum, hlast⟩ := (h k hk).1
    have hpos i : 1 ≤ n i := Nat.pos_of_ne_zero fun hz => h0 ⟨i, hz⟩
    have hg : ∀ d (i j : Fin (k + 1)), i.1 + d = j → n i + d ≤ n j := by
      intro d; induction d with
      | zero => intro i j e; simp [Fin.ext (by simpa using e)]
      | succ d ih =>
        intro i j e
        exact (ih i ⟨i + d, by omega⟩ rfl).trans_lt (hn (Fin.lt_def.2 (by simp; omega)))
    have hgap (i) := hlast ▸ hg _ i (Fin.last k) (Nat.add_sub_of_le i.is_le)
    have := hgap 0
    have := hpos 0
    simp only [Fin.val_zero, Fin.val_last] at *
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show k ≤ f k by omega)
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlog : log (m + (k + 1 : ℕ)) - log m ≤ 1 := by
      have := Finset.sum_range_sub (fun i : ℕ => log (m + i)) (k + 1)
      simp only [Nat.cast_zero, add_zero] at this
      rw [← this, ← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_le_sum fun i _ => ?_).trans hsum.ge
      have hx : (0 : ℝ) < m + i.1 := by positivity
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < (m + (i.1 + 1 : ℕ)) / (m + i.1) by positivity)
      rw [log_div (by positivity) hx.ne', Nat.cast_add_one, ← add_assoc, add_div, div_self hx.ne'] at h1
      have h2 := one_div_le_one_div_of_le (Nat.cast_pos.2 (hpos i))
        (show (n i : ℝ) ≤ m + i.1 by exact_mod_cast (by have := hgap i; omega : n i ≤ m + i.1))
      push_cast [← add_assoc]
      linarith
    have := exp_le_exp.2 (sub_le_iff_le_add.1 hlog)
    rw [exp_add, exp_log hmpos, exp_log (by positivity)] at this
    rw [hm, show (1 + -((k : ℝ) + 1)⁻¹) * exp 1 / (exp 1 - 1) * (k + 1) = k * exp 1 / (exp 1 - 1) by field_simp; ring,
      div_le_iff₀ (by linarith)]
    push_cast at *; linarith
