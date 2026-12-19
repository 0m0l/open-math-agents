import OMAStatements.S_mo_206861

open OMA.S_mo_206861
open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_206861

noncomputable def val (a : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -a else if i = 1 then 0 else a

lemma moment (a t q : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (hq : 0 < q) :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ q ∂(ENNReal.ofReal t • Measure.dirac (-a) +
      ENNReal.ofReal (1 - 2*t) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal t • Measure.dirac a) =
        ENNReal.ofReal (2*t*a^q) := by
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, enorm_neg,
    enorm_zero, ENNReal.zero_rpow_of_pos hq, mul_zero, add_zero,
    Real.enorm_eq_ofReal ha.le, ENNReal.ofReal_rpow_of_pos ha, smul_eq_mul]
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end OMA.P_mo_206861

open OMA.P_mo_206861

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  classical
  intro p w hp hp2 hw hw1 n a haeq
  have hp0 : 0 < p := by linarith
  have hd : 0 < 2-p := by linarith
  have he : -2 / (2-p) < 0 := div_neg_of_neg_of_pos (by norm_num) hd
  have ha : 0 < a := by rw [haeq]; positivity
  have ha1 : 1 ≤ a := by rw [haeq]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 he.le
  let t : ℝ := a^(-p)/2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 0 ≤ 1-2*t := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith : -p ≤ 0)
    dsimp [t]
    linarith
  let ν : Measure (Fin 3) := ENNReal.ofReal t • Measure.dirac 0 +
    ENNReal.ofReal (1-2*t) • Measure.dirac 1 + ENNReal.ofReal t • Measure.dirac 2
  let η : Measure ℝ := ENNReal.ofReal t • Measure.dirac (-a) +
    ENNReal.ofReal (1-2*t) • Measure.dirac 0 + ENNReal.ofReal t • Measure.dirac a
  letI : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    simp only [Measure.add_apply, MeasurableSet.univ, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht.le ht1, ← ENNReal.ofReal_add (by linarith) ht.le]
    rw [show t + (1-2*t) + t = 1 by ring]
    simp⟩
  have hg : Measurable (val a) := measurable_of_finite _
  have hg' : Measurable (fun x => -val a x) := hg.neg
  have hlaw : ν.map (val a) = η := by
    simp [ν, η, hg, Measure.map_dirac' hg, val]
  have hlaw' : ν.map (fun x => -val a x) = η := by
    simp only [ν, η, Measure.map_add _ _ hg', Measure.map_smul, Measure.map_dirac' hg']
    simp [val, add_comm, add_left_comm, add_assoc]
  let μ : Measure (Fin n → Fin 3) := Measure.pi (fun _ : Fin n => ν)
  let f : Fin n → (Fin n → Fin 3) → ℝ := fun j ω => val a (ω j)
  have hm (j : Fin n) : Measurable (f j) := hg.comp (measurable_pi_apply j)
  have hmap (j : Fin n) : μ.map (f j) = η := by
    change μ.map (val a ∘ Function.eval j) = η
    rw [← Measure.map_map hg (measurable_pi_apply j), (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq, hlaw]
  have hmap' (j : Fin n) : μ.map (fun ω => -f j ω) = η := by
    change μ.map ((fun x => -val a x) ∘ Function.eval j) = η
    rw [← Measure.map_map hg' (measurable_pi_apply j), (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq, hlaw']
  have hmoment (j : Fin n) (q : ℝ) (hq : 0 < q) :
      ∫⁻ ω, ‖f j ω‖ₑ ^ q ∂μ = ENNReal.ofReal (a ^ (q-p)) := by
    have hmeas : Measurable (fun x : ℝ => ‖x‖ₑ ^ q) := by fun_prop
    rw [← lintegral_map hmeas (hm j), hmap j]
    change _ = _
    rw [moment a t q ha ht.le hq]
    congr 1
    dsimp [t]
    rw [show 2 * (a^(-p)/2) = a^(-p) by ring, ← Real.rpow_add ha]
    congr 1
    ring
  have hnorm (j : Fin n) (q : ℝ) (hq : 0 < q) :
      eLpNorm (f j) (ENNReal.ofReal q) μ = ENNReal.ofReal (a ^ ((q-p)*(1/q))) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq.ne', hq]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le, hmoment j q hq, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ha _),
      ← Real.rpow_mul ha.le]
  refine ⟨Fin n → Fin 3, inferInstance, μ, inferInstance, f, ?_, hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (fun _ => hg.aemeasurable)
  · intro j ω
    change val a (ω j) ∈ ({-a, 0, a} : Set ℝ)
    by_cases h : ω j = 0 <;> by_cases h' : ω j = 1 <;> simp [val, h, h']
  · intro j
    rw [hmap j, hmap' j]
  · intro j
    rw [hnorm j p hp0]
    simp
  · intro j
    have h2 := hnorm j 2 (by norm_num)
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h2
    rw [h2, haeq, ← Real.rpow_mul hw.le]
    congr 1
    rw [show -2 / (2-p) * ((2-p) * (1/2)) = -1 by field_simp <;> ring, Real.rpow_neg_one, one_div]
  · intro hwlt j v hv
    have ha2 : 1 < a := by rw [haeq]; exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hw hwlt he
    have ht2 : 0 < 1-2*t := by
      have h := Real.rpow_lt_one_of_one_lt_of_neg ha2 (by linarith : -p < 0)
      dsimp [t]
      linarith
    rw [← Measure.map_apply (hm j) (MeasurableSet.singleton v), hmap j]
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · simp [η, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, ht, ha.ne', ENNReal.ofReal_pos]
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · simp [η, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, ht2, ha.ne', ENNReal.ofReal_pos]
    have hv' := Set.mem_singleton_iff.mp hv
    subst v
    simp [η, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, ht, ha.ne', ENNReal.ofReal_pos]
