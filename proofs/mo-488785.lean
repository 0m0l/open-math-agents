import OMAStatements.S_mo_488785

open OMA.S_mo_488785
open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_488785.main := by
  constructor
  · intro s hs β hβ w hw
    let C : ℕ → ℝ := fun n => Real.exp (β * ((n : ℝ) + 1) * n)
    have hC (n : ℕ) : 0 < C n := Real.exp_pos _
    let v : (n : ℕ) → Fin (s n) → ℝ := fun n i => C n * w n i
    refine ⟨v, fun n i => mul_pos (hC n) (hw n i), ?_, ?_⟩
    · intro n i
      unfold normalized
      change C n * w n i / (∑ j, C n * w n j) = _
      rw [← Finset.mul_sum]
      exact mul_div_mul_left _ _ (hC n).ne'
    · intro E h
      obtain ⟨a, b, ha, hb⟩ := h
      have hp (n : ℕ) : 0 < partition β (E n) (w n) := by
        unfold partition
        apply Finset.sum_pos
        · intro i hi
          exact mul_pos (hw n i) (Real.exp_pos _)
        · exact ⟨⟨0, hs n⟩, Finset.mem_univ _⟩
      have hpart (n : ℕ) :
          partition β (E n) (v n) = C n * partition β (E n) (w n) := by
        unfold partition
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_assoc _ _ _
      have heq (n : ℕ) : freePerSite β ((n : ℝ) + 1) (E n) (w n) -
          freePerSite β ((n : ℝ) + 1) (E n) (v n) = (n : ℝ) := by
        unfold freePerSite
        rw [hpart n, Real.log_mul (hC n).ne' (hp n).ne']
        dsimp [C]
        rw [Real.log_exp]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hβ.ne', hn]
        <;> ring
      have hc := ha.sub hb
      have hd : Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 (a - b)) := by
        simpa only [heq] using hc
      exact not_tendsto_atTop_of_tendsto_nhds hd tendsto_natCast_atTop_atTop
  · intro k A c hA hm
    have hle : A c ≤ ∑ i, A i :=
      Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_univ c)
    have hp : 0 < ∑ i, A i := (hA c).trans_le hle
    have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt c.isLt
    have hu : (∑ i, A i) ≤ A c * k := calc
      _ ≤ ∑ i : Fin k, A c := Finset.sum_le_sum (fun i _ => hm i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
    refine ⟨Real.log_le_log (hA c) hle, ?_⟩
    calc
      Real.log (∑ i, A i) ≤ Real.log (A c * k) := Real.log_le_log hp hu
      _ = Real.log (A c) + Real.log k := Real.log_mul (hA c).ne' hk.ne'
