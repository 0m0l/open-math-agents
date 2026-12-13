import OMAStatements.S_mo_151171
import Mathlib

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151171.main) := by
  intro h
  obtain ⟨c, hc, hf⟩ := h Set.univ 1 (Filter.Eventually.of_forall
    (fun n => ⟨fun _ => n, fun _ => trivial, by simp⟩))
  have hb : ∀ n, OMA.S_mo_151171.representationCount Set.univ 1 n ≤ 2 := by
    intro n
    unfold OMA.S_mo_151171.representationCount
    calc _ ≤ ∑ j ∈ Finset.range 2, 1 := Finset.sum_le_sum (fun j hj => ?_)
      _ = 2 := by simp
    have hs : {f : Fin j → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n}.Subsingleton := by
      have : j < 2 := Finset.mem_range.mp hj
      interval_cases j
      · intro a _ b _; exact Subsingleton.elim a b
      · intro a ha b hb
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h1 := ha.2.2; have h2 := hb.2.2
        simp only [Fin.sum_univ_one] at h1 h2
        omega
    exact Set.ncard_le_one hs.finite |>.mpr (fun a ha b hb => hs ha hb)
  have ht : Tendsto (fun n : ℕ => c * Real.log n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, h1, h2⟩ := (hf.and_eventually (ht.eventually_ge_atTop 2)).exists
  have : (OMA.S_mo_151171.representationCount Set.univ 1 n : ℝ) ≤ 2 := by exact_mod_cast hb n
  linarith
