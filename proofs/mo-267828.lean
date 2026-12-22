import OMAStatements.S_mo_267828
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_267828.main := by
  have hlog_convex :
      ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (Ω : Set E) (K : E → ℝ),
        Convex ℝ Ω →
        (∀ x ∈ Ω, 0 < K x) →
        ConcaveOn ℝ Ω (fun x => Real.log (K x)) →
        ∀ c : ℝ, Convex ℝ {x ∈ Ω | c ≤ K x} := by
    intro E _ _ Ω K hΩ hKpos hconc c
    intro x hx y hy a b ha hb hab
    have hmem : a • x + b • y ∈ Ω := hΩ hx.1 hy.1 ha hb hab
    refine ⟨hmem, ?_⟩
    by_cases hc : c ≤ 0
    · exact le_trans hc (le_of_lt (hKpos _ hmem))
    · have hcpos : 0 < c := lt_of_not_ge hc
      have hlogx : Real.log c ≤ Real.log (K x) := Real.log_le_log hcpos hx.2
      have hlogy : Real.log c ≤ Real.log (K y) := Real.log_le_log hcpos hy.2
      have hineq := hconc.2 hx.1 hy.1 ha hb hab
      simp only [smul_eq_mul] at hineq
      have hlog_comb : Real.log c ≤ Real.log (K (a • x + b • y)) := by
        have h1 : Real.log c = a * Real.log c + b * Real.log c := by
          rw [← add_mul, hab, one_mul]
        have h2 : a * Real.log c + b * Real.log c ≤ a * Real.log (K x) + b * Real.log (K y) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogx ha) (mul_le_mul_of_nonneg_left hlogy hb)
        exact le_trans (le_of_eq h1) (le_trans h2 hineq)
      exact (Real.log_le_log_iff hcpos (hKpos _ hmem)).mp hlog_comb
  refine ⟨hlog_convex, ?_⟩
  intro E _ _ d t ht
  dsimp only
  set C : ℝ := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  set H : E × E → ℝ := fun p => C * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (4 * t))
  have hC_pos : 0 < C := by
    apply Real.rpow_pos_of_pos
    positivity
  have hH_pos : ∀ p : E × E, 0 < H p := fun p => mul_pos hC_pos (Real.exp_pos _)
  have hlogH : ∀ p : E × E, Real.log (H p) = Real.log C - ‖p.1 - p.2‖ ^ 2 / (4 * t) := by
    intro p
    simp only [H]
    rw [Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  have hconc : ConcaveOn ℝ Set.univ (fun p : E × E => Real.log (H p)) := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    simp only [hlogH, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hdiff : (a • p.1 + b • q.1) - (a • p.2 + b • q.2) =
        a • (p.1 - p.2) + b • (q.1 - q.2) := by
      rw [smul_sub, smul_sub]
      abel
    have hnorm : ‖(a • p.1 + b • q.1) - (a • p.2 + b • q.2)‖ ≤
        a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖ := by
      rw [hdiff]
      calc
        ‖a • (p.1 - p.2) + b • (q.1 - q.2)‖
            ≤ ‖a • (p.1 - p.2)‖ + ‖b • (q.1 - q.2)‖ := norm_add_le _ _
        _ = a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖(a • p.1 + b • q.1) - (a • p.2 + b • q.2)‖ ^ 2 ≤
        a * ‖p.1 - p.2‖ ^ 2 + b * ‖q.1 - q.2‖ ^ 2 := by
      have h1 : ‖(a • p.1 + b • q.1) - (a • p.2 + b • q.2)‖ ^ 2 ≤
          (a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖) ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hnorm
        simpa [sq] using this
      have h2 : (a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖) ^ 2 ≤
          a * ‖p.1 - p.2‖ ^ 2 + b * ‖q.1 - q.2‖ ^ 2 := by
        have hcross : 0 ≤ a * b * (‖p.1 - p.2‖ - ‖q.1 - q.2‖) ^ 2 := by positivity
        nlinarith [hab]
      exact le_trans h1 h2
    have hdiv : ‖(a • p.1 + b • q.1) - (a • p.2 + b • q.2)‖ ^ 2 / (4 * t) ≤
        a * (‖p.1 - p.2‖ ^ 2 / (4 * t)) + b * (‖q.1 - q.2‖ ^ 2 / (4 * t)) := by
      have h4t : 0 < 4 * t := by linarith
      have := div_le_div_of_nonneg_right hsq (le_of_lt h4t)
      have heq : (a * ‖p.1 - p.2‖ ^ 2 + b * ‖q.1 - q.2‖ ^ 2) / (4 * t) =
          a * (‖p.1 - p.2‖ ^ 2 / (4 * t)) + b * (‖q.1 - q.2‖ ^ 2 / (4 * t)) := by ring
      linarith
    have hlogC : a * Real.log C + b * Real.log C = Real.log C := by
      rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨hconc, ?_, ?_⟩
  · intro c
    have h := hlog_convex (E × E) Set.univ H convex_univ (fun p _ => hH_pos p) hconc c
    simpa using h
  · intro y c
    have hjoint := hlog_convex (E × E) Set.univ H convex_univ (fun p _ => hH_pos p) hconc c
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have h1 : (x₁, y) ∈ {p ∈ (Set.univ : Set (E × E)) | c ≤ H p} := ⟨Set.mem_univ _, hx₁⟩
    have h2 : (x₂, y) ∈ {p ∈ (Set.univ : Set (E × E)) | c ≤ H p} := ⟨Set.mem_univ _, hx₂⟩
    have hcomb := hjoint h1 h2 ha hb hab
    have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    simpa [hy] using hcomb.2
