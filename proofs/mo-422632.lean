import OMAStatements.S_mo_422632

open OMA.S_mo_422632 MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_422632.main := by
  refine ⟨fun _ _ _ _ _ μ X z f g ⟨C, hC⟩ hz hg hdom => (hC _ _).mp <| by_contra fun h => by
      obtain ⟨L, hL, hneg⟩ := C.hyperplane_separation_point h
      have hsp (x) (t : ℝ) : L (x, t) = L (x, 0) + t * L (0, 1) := by
        rw [← smul_eq_mul, ← map_smul, ← map_add]; congr 1; ext <;> simp
      obtain ⟨hAi, hAv⟩ := hz (L.comp (.inl ℝ _ ℝ))
      have hn : 0 ≤ ∫ ω, L (X ω, g ω) ∂μ := integral_nonneg_of_ae (hdom.mono fun ω hω => hL _ ((hC _ _).mpr hω))
      simp only [hsp _ (g _)] at hn; rw [hsp z] at hneg; simp at hAi hAv
      rw [integral_add hAi (hg.mul_const _), integral_mul_const] at hn; linarith,
    fun _ _ _ _ _ _ μ X hX L => ⟨L.integrable_comp hX, (L.integral_comp_comm hX).symm⟩, ?_⟩
  classical
  let v (n : ℕ) : H := if n = 0 then 0 else lp.single 2 n ((1 / 2 : ℝ) ^ n)
  let ft : Submodule ℝ H :=
    { carrier := {x | ∀ᶠ j in atTop, x j = 0}
      zero_mem' := .of_forall fun _ => rfl
      add_mem' ha hb := (ha.and hb).mono fun _ h => by simp [h]
      smul_mem' _ _ ha := ha.mono fun _ h => by simp [h] }
  let ν : Measure ℕ := (∞ : ℝ≥0∞) • Measure.dirac 0
  let μ := (Measure.count : Measure ℕ) + ν
  have hν : v =ᵐ[ν] 0 := Measure.ae_smul_measure ((ae_dirac_iff .of_discrete).mpr (by simp [v])) _
  have hνi : Integrable v ν := (integrable_congr hν).mpr (integrable_zero _ _ _)
  have hci : Integrable v Measure.count := integrable_count_iff.mpr <|
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by dsimp [v]; split_ifs <;> simp [lp.norm_single])
      summable_geometric_two
  have hev (j : ℕ) (hj : j ≠ 0) : (∫ n, v n ∂μ) j = (1 / 2 : ℝ) ^ j := by
    rw [show μ = Measure.count + ν from rfl, integral_add_measure hci hνi, integral_congr_ae hν]
    simp only [Pi.zero_apply, integral_zero, add_zero]
    let e := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
    change e (∫ n, v n ∂Measure.count) = _
    rw [← e.integral_comp_comm hci, integral_countable (e.integrable_comp hci), tsum_eq_single j]
    · change Measure.count.real {j} • (v j) j = _; simp [measureReal_def, v, hj]
    · intro n hn; change Measure.count.real {n} • (v n) j = 0
      by_cases h0 : n = 0
      · simp [v, h0]
      · rw [show v n = lp.single 2 n ((1 / 2 : ℝ) ^ n) from if_neg h0, lp.single_apply_ne _ _ _ hn.symm, smul_zero]
  have hnot : ft.mkQ (∫ n, v n ∂μ) ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    intro hm; obtain ⟨j, hj, hpos⟩ := (hm.and (eventually_gt_atTop 0)).exists
    rw [hev j hpos.ne'] at hj; exact (ne_of_gt (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ j)) hj
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℝ hnot
  let F := L.comp ft.mkQ
  have hf (n : ℕ) : F (v n) = 0 := by
    change L (Submodule.Quotient.mk (v n)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).mpr _, map_zero]
    filter_upwards [eventually_gt_atTop n] with j hj; dsimp [v]; split_ifs <;> simp [hj.ne']
  refine ⟨μ, v, F, fun _ => (measure_singleton_lt_top (μ := μ) (a := 0)).ne (by simp [μ, ν]),
    hci.add_measure hνi, hf, hL, ?_⟩
  simp only [hf, integral_zero]; change 0 < L (ft.mkQ _); rw [hL]; norm_num
