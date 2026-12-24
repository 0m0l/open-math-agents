import OMAStatements.S_mo_308954
import Mathlib

-- Credit: @AndrewG179 (first Lean counterexample using unbounded coefficients)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/171714
-- Source: https://mathoverflow.net/a/308962 (GG1, second construction)
-- Credit: @a458312 (shorter disproof with uniformly bounded coefficients on ℓ¹ × ℝ)

open Filter Topology
private abbrev H := lp (fun _ : ℕ => ℝ) 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  let e : ℕ → H × ℝ := fun i => (lp.single 1 i 1, 0)
  let f : ℕ → (H × ℝ) →L[ℝ] ℝ := fun i =>
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).comp (.fst ℝ H ℝ) + .snd ℝ H ℝ
  have hf (i : ℕ) (x : H × ℝ) : f i x = (x.1 : ℕ → ℝ) i + x.2 := rfl
  have bio (i j : ℕ) : f i (e j) = if i = j then 1 else 0 := by
    simp [hf, e, lp.single_apply, Pi.single_apply]
  obtain ⟨C, hC⟩ := (h _ e f bio).mp (by
    rintro ⟨x, t⟩ hx
    have ht : t = 0 := by
      refine Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range e)) ?_ (ContinuousLinearMap.snd ℝ H ℝ).isClosed_ker hx
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; rfl)
    subst t
    apply HasSum.tendsto_sum_nat
    simpa [hf, e, Prod.smul_mk, ← lp.single_smul] using
      (lp.hasSum_single ENNReal.one_ne_top x).prodMk (hasSum_zero (β := ℕ) (α := ℝ)))
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hs := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 1)
    (by simp) (fun _ => 1) (Finset.range n)
  simp at hs
  exact hn.not_ge (by simpa [hf, e, Prod.norm_def, Prod.fst_sum, Prod.snd_sum, hs] using hC n (0, 1))
