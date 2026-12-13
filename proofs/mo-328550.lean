import OMAStatements.S_mo_328550
import Mathlib

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open OMA.S_mo_328550

namespace OMA.Aux328550

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def inc (W : ℕ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (i j : ℕ) (ω : Ω) :=
  W i (s+(j+1 : ℕ)) ω - W i (s+j) ω

noncomputable def entry (W : ℕ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (i k m : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range m, inc W s i j ω * inc W s k j ω

noncomputable def C := 1 + ∫ z : ℝ, (z^2-1)^2 ∂gaussianReal 0 1

theorem Cge : 1 ≤ C := by unfold C; linarith [show 0 ≤ ∫ z : ℝ, (z^2-1)^2 ∂gaussianReal 0 1 from integral_nonneg fun _ => sq_nonneg _]

variable {W : ℕ → ℝ≥0 → Ω → ℝ}

theorem law (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i j : ℕ) : HasLaw (inc W s i j) (gaussianReal 0 1) P := by
  have h := (hw i).hasLaw_sub (s+(j+1 : ℕ)) (s+j)
  convert! h using 2
  norm_num [NNReal.nndist_eq,NNReal.coe_sub]
  apply NNReal.eq
  simp [Real.dist_eq]

theorem indeps (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i : ℕ) : iIndepFun (inc W s i) P :=
  (hw i).hasIndepIncrements.nat (t := fun j => s+(j : ℝ≥0)) (fun a b h => add_le_add_right (Nat.cast_le.mpr h) s)

theorem mean0 (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i j : ℕ) : ∫ ω, inc W s i j ω ∂P = 0 := by
  rw [(law hw s i j).integral_eq,integral_id_gaussianReal]

theorem second (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i j : ℕ) : ∫ ω, (inc W s i j ω)^2 ∂P = 1 := by
  have hv := (law hw s i j).variance_eq
  rw [variance_eq_integral (law hw s i j).aemeasurable,mean0 hw,variance_id_gaussianReal] at hv
  simpa using hv

theorem between (hi : iIndepFun (fun i ω t => W i t ω) P) (s : ℝ≥0) {i k : ℕ} (hik : i ≠ k) (j l : ℕ) :
    IndepFun (fun ω => inc W s i j ω * inc W s i l ω)
      (fun ω => inc W s k j ω * inc W s k l ω) P := by
  let F := fun (b : ℝ≥0 → ℝ) => (b (s+(j+1 : ℕ))-b (s+j)) * (b (s+(l+1 : ℕ))-b (s+l))
  exact (hi.indepFun hik).comp (show Measurable F by unfold F; fun_prop) (show Measurable F by unfold F; fun_prop)

theorem mem4 (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i j : ℕ) : MemLp (inc W s i j) 4 P := by
  have hl := law hw s i j
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
  rw [← hl.map_eq] at h
  exact (memLp_map_measure_iff (by fun_prop) hl.aemeasurable).mp h

theorem pairMem (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i k j l : ℕ) :
    MemLp (fun ω => inc W s i j ω * inc W s k l ω) 2 P :=
  by
    haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
      rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    exact (mem4 hw s k l).mul (mem4 hw s i j)

theorem diagVar (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i j : ℕ) : variance (fun ω => inc W s i j ω * inc W s i j ω) P ≤ C := by
  have hl := law hw s i j
  simp_rw [← pow_two]
  rw [variance_eq_integral (hl.aemeasurable.pow_const 2),second hw]
  have he := hl.integral_comp (f := fun z : ℝ => (z^2-1)^2) (by fun_prop)
  change (∫ ω, ((inc W s i j ω)^2-1)^2 ∂P) = _ at he
  unfold C
  linarith

theorem offMean (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i : ℕ) {j l : ℕ} (hne : j ≠ l) :
    ∫ ω, inc W s i j ω * inc W s i l ω ∂P = 0 := by
  rw [((indeps hw s i).indepFun hne).integral_fun_mul_eq_mul_integral
    (law hw s i j).aemeasurable.aestronglyMeasurable (law hw s i l).aemeasurable.aestronglyMeasurable,mean0 hw,zero_mul]

theorem offProduct (hw : ∀ i, IsBrownianReal (W i) P) (hi : iIndepFun (fun i ω t => W i t ω) P) (s : ℝ≥0) {i k : ℕ} (hik : i ≠ k) (j l : ℕ) :
    (∫ ω, (inc W s i j ω * inc W s k j ω) * (inc W s i l ω * inc W s k l ω) ∂P) = if j=l then 1 else 0 := by
  simp_rw [mul_mul_mul_comm (inc W s i j _) (inc W s k j _) (inc W s i l _) (inc W s k l _)]
  rw [(between hi s hik j l).integral_fun_mul_eq_mul_integral (pairMem hw s i i j l).aestronglyMeasurable (pairMem hw s k k j l).aestronglyMeasurable]
  by_cases h : j=l
  · subst l
    simp only [← pow_two,second hw,if_true,one_pow]
  · simp [h,offMean hw s i h]

theorem offBound (hw : ∀ i, IsBrownianReal (W i) P) (hi : iIndepFun (fun i ω t => W i t ω) P) (s : ℝ≥0) {i k : ℕ} (hik : i ≠ k) (m : ℕ) :
    (∫ ω, (entry W s i k m ω)^2 ∂P) = (m : ℝ) := by
  let F := fun j ω => inc W s i j ω * inc W s k j ω
  have intg (j l : ℕ) : Integrable (fun ω => F j ω * F l ω) P :=
    ((pairMem hw s i k l l).mul (pairMem hw s i k j j)).integrable (by norm_num : 1 ≤ (1 : ℝ≥0∞))
  change (∫ ω, (∑ j ∈ Finset.range m, F j ω)^2 ∂P) = _
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => intg l j))]
  simp_rw [integral_finsetSum _ (fun l _ => intg l _)]
  simp [F,offProduct hw hi s hik]
  rw [Finset.filter_true_of_mem (fun j hj => Finset.mem_range.mp hj),Finset.card_range]

theorem diagBound (hw : ∀ i, IsBrownianReal (W i) P) (s : ℝ≥0) (i m : ℕ) :
    (∫ ω, (entry W s i i m ω - m)^2 ∂P) ≤ m * C := by
  let F := fun j ω => inc W s i j ω * inc W s i j ω
  have hm (j : ℕ) : MemLp (F j) 2 P := pairMem hw s i i j j
  have he : (∫ ω, entry W s i i m ω ∂P) = m := by
    change (∫ ω, ∑ j ∈ Finset.range m, F j ω ∂P) = _
    rw [integral_finsetSum _ (fun j _ => (hm j).integrable (by norm_num))]
    simp [F,← pow_two,second hw]
  have hd := (indeps hw s i).comp (fun (_ : ℕ) (z : ℝ) => z*z) (fun _ => by fun_prop)
  have hv := IndepFun.variance_sum (X := F) (s := Finset.range m) (fun j _ => hm j)
    (fun j _ l _ h => hd.indepFun h)
  have hv' : variance (entry W s i i m) P = ∑ j ∈ Finset.range m, variance (F j) P := by
    convert! hv using 2
    ext ω
    simp [entry,F]
  rw [variance_eq_integral (by exact (Finset.aemeasurable_fun_sum _ fun j _ => (hm j).aemeasurable)),he] at hv'
  rw [hv']
  exact (Finset.sum_le_sum (fun j _ => diagVar hw s i j)).trans_eq (by simp)


noncomputable def err (W : ℕ → ℝ≥0 → Ω → ℝ) (s : ℝ) (d m : ℕ) (ω : Ω) : ℝ :=
  ∑ ij : Fin d × Fin d, (entry W s.toNNReal ij.1 ij.2 m ω - (if ij.1=ij.2 then (m : ℝ) else 0))^2

theorem errNon (s : ℝ) (d m : ℕ) (ω : Ω) : 0 ≤ err W s d m ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem errExpect (hw : ∀ i, IsBrownianReal (W i) P) (hi : iIndepFun (fun i ω t => W i t ω) P)
    (s : ℝ) (d m : ℕ) : Integrable (err W s d m) P ∧ (∫ ω, err W s d m ω ∂P) ≤ d^2*m*C := by
  let D := fun (ij : Fin d × Fin d) (ω : Ω) => entry W s.toNNReal ij.1 ij.2 m ω - (if ij.1=ij.2 then (m : ℝ) else 0)
  have hint (ij : Fin d × Fin d) : Integrable (fun ω => (D ij ω)^2) P := by
    have hm : MemLp (entry W s.toNNReal ij.1 ij.2 m) 2 P :=
      memLp_finsetSum _ (fun j _ => pairMem hw _ _ _ j j)
    have hD : MemLp (D ij) 2 P := hm.sub (memLp_const _)
    simpa only [pow_two, Pi.mul_apply, Pi.mul_def] using ((hD.mul hD).integrable (by norm_num : 1 ≤ (1 : ℝ≥0∞)))
  refine ⟨integrable_finsetSum _ (fun ij _ => hint ij),?_⟩
  change (∫ ω, ∑ ij, (D ij ω)^2 ∂P) ≤ _
  rw [integral_finsetSum _ (fun ij _ => hint ij)]
  calc
    _ ≤ ∑ _ij : Fin d × Fin d, (m : ℝ)*C := by
      apply Finset.sum_le_sum
      rintro ⟨i,k⟩ _
      by_cases hik : i=k
      · subst k
        simpa [D] using diagBound hw s.toNNReal (i : ℕ) m
      · have h' := offBound hw hi s.toNNReal (Fin.val_ne_of_ne hik) m
        simpa [D,hik,h'] using (show (m : ℝ) ≤ m*C from by nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (sub_nonneg.mpr Cge)])
    _ = _ := by simp [pow_two]; ring

theorem frob {d m : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1) (v : ℕ → Fin d → ℝ) :
    (m : ℝ)^2 ≤ 2*m*(∑ j ∈ Finset.range m, (∑ i, x i * v j i)^2) +
      ∑ ik : Fin d × Fin d, ((∑ j ∈ Finset.range m, v j ik.1 * v j ik.2) - (if ik.1=ik.2 then (m : ℝ) else 0))^2 := by
  classical
  let A := fun (p : Fin d × Fin d) => (∑ j ∈ Finset.range m, v j p.1 * v j p.2) - (if p.1=p.2 then (m : ℝ) else 0)
  let B := fun p : Fin d × Fin d => x p.1 * x p.2
  have hB : ∑ p, (B p)^2 = 1 := by
    simp only [B,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,hx,mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ B A
  rw [hB,one_mul] at hcs
  have hAB : ∑ p, B p * A p = (∑ j ∈ Finset.range m, (∑ i, x i * v j i)^2) - m := by
    simp only [B,A,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fintype.sum_prod_type,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp [Fintype.sum_prod_type,← pow_two,← Finset.sum_mul,hx]
  rw [hAB] at hcs
  nlinarith [sq_nonneg (∑ j ∈ Finset.range m, (∑ i, x i*v j i)^2)]

theorem shiftedEnergy (f : ℝ → ℝ) (hf : Continuous f) (m : ℕ) :
    (∫ s in (0 : ℝ)..1, ∑ j ∈ Finset.range m, (f (s+(j+1 : ℕ))-f (s+j))^2) ≤
      4*(∫ t in (0 : ℝ)..((m:ℝ)+1), (f t)^2) := by
  let g := fun t => (f t)^2
  have hg : Continuous g := hf.pow _
  have hpos : ∀ t, 0 ≤ g t := fun _ => sq_nonneg _
  have hint (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_finsetSum (f := fun (j : ℕ) s => (f (s+(j+1 : ℕ))-f (s+j))^2) (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hj (j : ℕ) : (∫ s in (0 : ℝ)..1, (f (s+(j+1 : ℕ))-f (s+j))^2) ≤
      2*((∫ t in (j:ℝ)+1..((j:ℝ)+2), g t) + ∫ t in (j:ℝ)..((j:ℝ)+1), g t) := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
      (f := fun s => (f (s+(j+1 : ℕ))-f (s+j))^2) (g := fun s => 2*(g (s+(j+1 : ℕ))+g (s+j)))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun s _ => by dsimp [g]; nlinarith [sq_nonneg (f (s+(j+1 : ℕ))+f (s+j))])
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right] at hh
    convert! hh using 2 <;> push_cast <;> ring_nf
  calc
    _ ≤ ∑ j ∈ Finset.range m, 2*((∫ t in (j:ℝ)+1..((j:ℝ)+2), g t) + ∫ t in (j:ℝ)..((j:ℝ)+1), g t) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := m) (a := fun j => (j : ℝ)+1) (fun j _ => hint _ _)
      have h0 := intervalIntegral.sum_integral_adjacent_intervals (n := m) (a := fun j => (j : ℝ)) (fun j _ => hint _ _)
      push_cast at h1 h0
      simp only [zero_add, Nat.cast_zero, add_assoc,one_add_one_eq_two] at h1 h0
      rw [h1,h0]
      have a := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 (m+1))
      have b := intervalIntegral.integral_add_adjacent_intervals (hint 0 m) (hint m (m+1))
      change _ ≤ 4*(∫ t in (0:ℝ)..((m:ℝ)+1), g t)
      linarith [intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0:ℝ) ≤ 1) (fun t _ => hpos t),
        intervalIntegral.integral_nonneg (μ := volume) (show (m:ℝ) ≤ m+1 by linarith) (fun t _ => hpos t)]


theorem jointVersion (f : ℝ → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous fun t => f t ω)
    (hm : ∀ t, AEMeasurable (f t) P) : ∃ g : ℝ → Ω → ℝ, Measurable (Function.uncurry g) ∧
      (∀ ω, Continuous fun t => g t ω) ∧ ∀ᵐ ω ∂P, ∀ t, g t ω = f t ω := by
  classical
  let a := (stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ)).approx
  let Good := fun ω => Continuous (fun t => f t ω) ∧ ∀ (n : ℕ) (v : (a n).range),
    (hm v).mk (f v) ω = f v ω
  have hg : ∀ᵐ ω ∂P, Good ω := hc.and (ae_all_iff.mpr fun n => ae_all_iff.mpr fun v => (hm v).ae_eq_mk.symm)
  obtain ⟨N,hN,Nm,Nz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hgood {ω : Ω} (h : ω ∉ N) : Good ω := by by_contra! hn; exact h (hN hn)
  let g := fun t ω => if ω ∈ N then 0 else f t ω
  have gc (ω : Ω) : Continuous fun t => g t ω := by
    by_cases h : ω ∈ N
    · simpa [g,h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
    · simpa [g,h] using (hgood h).1
  refine ⟨g,measurable_uncurry_of_continuous_of_measurable gc ?_,gc,?_⟩
  · intro t
    let k := fun n => a n t
    have hk : Tendsto k atTop (𝓝 t) := stronglyMeasurable_id.tendsto_approx t
    apply measurable_of_tendsto_metrizable (f := fun n => g (k n))
    · intro n
      have he : g (k n) = N.piecewise (fun _ : Ω => (0:ℝ)) ((hm (k n)).mk (f (k n))) := by
        funext ω
        by_cases h : ω ∈ N
        · simp [g,h]
        · simpa [g,h] using ((hgood h).2 n ⟨k n,SimpleFunc.mem_range_self _ _⟩).symm
      rw [he]
      exact measurable_zero.piecewise Nm (hm _).measurable_mk
    · exact tendsto_pi_nhds.mpr fun ω => ((gc ω).tendsto _).comp hk
  · filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from compl_mem_ae_iff.mpr Nz] with ω h t
    simp [g,h]

theorem averaged (f : ℝ → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous fun t => f t ω)
    (hn : ∀ t ω, 0 ≤ f t ω) (hint : ∀ t, Integrable (f t) P) {B a : ℝ} (hB : 0 ≤ B)
    (ha : 0 < a) (hb : ∀ t, (∫ ω, f t ω ∂P) ≤ B) :
    ∃ S : Set Ω, 1-B/a ≤ P.real S ∧ ∀ᵐ ω ∂P, ω ∈ S → (∫ t in (0 : ℝ)..1, f t ω) < a := by
  obtain ⟨g,gm,gc,ge⟩ := jointVersion f hc (fun t => (hint t).aemeasurable)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let G := fun ω => ∫⁻ t, ENNReal.ofReal (g t ω) ∂μ
  have hm : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (g z.1 z.2)) := ENNReal.measurable_ofReal.comp gm
  have hG : Measurable G := hm.lintegral_prod_left'
  have htotal : (∫⁻ ω, G ω ∂P) ≤ ENNReal.ofReal B := by
    change (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (g t ω) ∂μ ∂P) ≤ _
    rw [← lintegral_lintegral_swap (μ := μ) (ν := P) (f := fun t ω => ENNReal.ofReal (g t ω)) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ _t, ENNReal.ofReal B ∂μ := by
        apply lintegral_mono
        intro t
        change (∫⁻ y, ENNReal.ofReal (g t y) ∂P) ≤ ENNReal.ofReal B
        rw [lintegral_congr_ae (ge.mono (fun ω h => congrArg ENNReal.ofReal (h t))),
          ← ofReal_integral_eq_lintegral_ofReal (hint t) (ae_of_all _ (hn t))]
        exact ENNReal.ofReal_le_ofReal (hb t)
      _ = _ := by simp [μ,Real.volume_Ioc]
  let bad := {ω | ENNReal.ofReal a ≤ G ω}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const hG
  have hp : P bad ≤ ENNReal.ofReal B / ENNReal.ofReal a :=
    (meas_ge_le_lintegral_div hG.aemeasurable (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).trans (by gcongr)
  have hp' := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha).ne') hp
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hB,ENNReal.toReal_ofReal ha.le] at hp'
  refine ⟨badᶜ,?_,?_⟩
  · rw [measureReal_compl hbad,probReal_univ]
    linarith [show P.real bad ≤ B/a from hp']
  · filter_upwards [ge,hc] with ω he hcont hmem
    have hlt : G ω < ENNReal.ofReal a := lt_of_not_ge hmem
    have heq : G ω = ENNReal.ofReal (∫ t in (0:ℝ)..1, f t ω) := by
      simp only [G,he,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
      exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ (fun t => hn t ω))).symm
    rw [heq] at hlt
    exact lt_of_not_ge (fun h => (ENNReal.ofReal_le_ofReal h).not_gt hlt)


noncomputable def comb {d : ℕ} (W : ℕ → ℝ≥0 → Ω → ℝ) (x : Fin d → ℝ) (ω : Ω) (t : ℝ) :=
  ∑ i, x i * W i t.toNNReal ω

theorem errCont {ω : Ω} (hc : ∀ i, Continuous (fun t => W i t ω)) (d m : ℕ) :
    Continuous fun s => err W s d m ω := by
  unfold err entry inc
  fun_prop

theorem lowerIntegral {d m : ℕ} (hm : 0 < m) (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    {ω : Ω} (hc : ∀ i, Continuous (fun t => W i t ω))
    (hgood : (∫ t in (0:ℝ)..1, err W t d m ω) < (m:ℝ)^2/2) :
    (m : ℝ)/16 ≤ ∫ t in (0 : ℝ)..((m:ℝ)+1), (comb W x ω t)^2 := by
  let f := comb W x ω
  have hf : Continuous f := by unfold f comb; fun_prop
  let g := fun s : ℝ => ∑ j ∈ Finset.range m, (f (s+(j+1 : ℕ))-f (s+j))^2
  have hg : Continuous g := by unfold g; fun_prop
  have he := errCont hc d m
  have hs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (m:ℝ)^2 ≤ 2*m*g s + err W s d m ω := by
    have heq (j : ℕ) : f (s+(j+1 : ℕ))-f (s+j) = ∑ i, x i * inc W s.toNNReal i j ω := by
      simp only [f,comb,inc,Real.toNNReal_add hs.1 (Nat.cast_nonneg _),Real.toNNReal_natCast,
        mul_sub,Finset.sum_sub_distrib]
    simpa only [g,heq,err,entry] using frob (m := m) x hx (fun j i => inc W s.toNNReal i j ω)
  have hI := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (m:ℝ)^2) volume 0 1)
    (((continuous_const.mul hg).add he).intervalIntegrable (μ := volume) 0 1) hs
  change (∫ _t in (0:ℝ)..1, (m:ℝ)^2) ≤ ∫ t in (0:ℝ)..1, 2*m*g t + err W t d m ω at hI
  rw [intervalIntegral.integral_add (f := fun t => 2*(m:ℝ)*g t) (g := fun t => err W t d m ω) ((continuous_const.mul hg).intervalIntegrable _ _) (he.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hI
  simp only [sub_zero,one_smul] at hI
  have hE := shiftedEnergy f hf m
  change (∫ t in (0:ℝ)..1, g t) ≤ _ at hE
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change (m:ℝ)/16 ≤ ∫ t in (0:ℝ)..((m:ℝ)+1), (f t)^2
  by_contra! hh
  nlinarith [mul_le_mul_of_nonneg_left hE hm'.le, mul_pos hm' (sub_pos.mpr hh)]

noncomputable def scaleW (c : ℝ≥0) (W : ℕ → ℝ≥0 → Ω → ℝ) := fun i t ω => (Real.sqrt c)⁻¹ * W i (c*t) ω

theorem scaleEnergy {d : ℕ} {c : ℝ≥0} (hc : c ≠ 0) (x : Fin d → ℝ) (ω : Ω) :
    (∫ t in (0:ℝ)..((c:ℝ)⁻¹), (comb (scaleW c W) x ω t)^2) =
      ((c:ℝ)⁻¹)^2*(∫ t in (0:ℝ)..1, (comb W x ω t)^2) := by
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have eqn (t : ℝ) : comb (scaleW c W) x ω t = (Real.sqrt c)⁻¹ * comb W x ω ((c:ℝ)*t) := by
    unfold comb scaleW
    rw [Real.toNNReal_mul (p := (c:ℝ)) (q := t) (show 0 ≤ (c:ℝ) from c.2),Real.toNNReal_coe]
    simp only [Finset.mul_sum,mul_left_comm]
  simp only [eqn,mul_pow,inv_pow,Real.sq_sqrt (show 0 ≤ (c:ℝ) from c.2)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun t => (comb W x ω t)^2) hc']
  simp [hc',smul_eq_mul,pow_two,mul_assoc]

theorem massBound (hw : ∀ i, IsBrownianReal (W i) P) (hi : iIndepFun (fun i ω t => W i t ω) P)
    (n m : ℕ) (hm : 0 < m) :
    1-((n+1:ℕ):ℝ)^2*m*C/((m:ℝ)^2/2) ≤ P.real {ω | 1/(64*(m:ℝ)) ≤ leastGramEigenvalue n W ω} := by
  let c : ℝ≥0 := ((m:ℝ≥0)+1)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  let V := scaleW c W
  have hv (i : ℕ) : IsBrownianReal (V i) P := (hw i).smul hc
  have hi' : iIndepFun (fun i ω t => V i t ω) P :=
    hi.comp (fun (_ : ℕ) (w : ℝ≥0 → ℝ) t => (Real.sqrt c)⁻¹*w (c*t)) (fun _ => by fun_prop)
  have hcon : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => V i t ω := ae_all_iff.mpr fun i => (hv i).cont
  have her := fun s => errExpect hv hi' s (n+1) m
  obtain ⟨S,hS,hgood⟩ := averaged (fun s ω => err V s (n+1) m ω)
    (hcon.mono (fun ω h => errCont h _ _)) (fun s ω => errNon _ _ _ _) (fun s => (her s).1)
    (a := (m:ℝ)^2/2) (by have := Cge; positivity) (by positivity) (fun s => (her s).2)
  apply hS.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hcon,hgood] with ω hcω heω hmem
  apply le_csInf
  · let x : Fin (n+1) → ℝ := fun i => if i=0 then 1 else 0
    exact ⟨_,x,by simp [x],rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have he := lowerIntegral hm x hx hcω (heω hmem)
    have hs := scaleEnergy (W := W) hc x ω
    have hci : (c:ℝ)⁻¹ = m+1 := by simp [c]
    rw [hci] at hs
    change (m:ℝ)/16 ≤ ∫ t in (0:ℝ)..((m:ℝ)+1), (comb (scaleW c W) x ω t)^2 at he
    rw [hs] at he
    change 1/(64*(m:ℝ)) ≤ ∫ t in (0:ℝ)..1, (comb W x ω t)^2
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hmp : (0:ℝ) < m := by linarith
    have hden : ((m:ℝ)+1)^2 ≤ 4*(m:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
    have hepos : 0 ≤ ∫ t in (0:ℝ)..1, (comb W x ω t)^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    rw [div_le_iff₀ (by positivity)]
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hden hepos,mul_pos hmp (sub_pos.mpr hn)]

end OMA.Aux328550

open OMA.Aux328550

theorem OMA.solution : type_of% @OMA.S_mo_328550.main := by
  refine ⟨6,by norm_num,?_⟩
  intro Ω _ P _ W hw hi ε hε
  let d := fun n : ℕ => ((n+1 : ℕ) : ℝ)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hdiv : Tendsto d atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (d n)^2) atTop atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv
  have hL : Tendsto (fun n => 1-2*C/(d n)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop h2 : Tendsto (fun n => 2*C/(d n)^2) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
  · filter_upwards [h2.eventually_gt_atTop (64*ε)] with n hn
    have hp := massBound hw hi n ((n+1)^4) (by positivity)
    have hp' : 1-2*C/(d n)^2 ≤ P.real {ω | 1/(64*(d n)^4) ≤ leastGramEigenvalue n W ω} := by
      push_cast at hp
      convert! hp using 1 <;> unfold d <;> push_cast <;> field_simp <;> ring
    apply hp'.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    change ε < (d n)^(6 : ℝ) * leastGramEigenvalue n W ω
    norm_num only [Real.rpow_ofNat]
    have h1 := mul_le_mul_of_nonneg_left hω (show 0 ≤ (d n)^6 by positivity)
    have he : (d n)^6*(1/(64*(d n)^4)) = (d n)^2/64 := by field_simp [(hd n).ne'] <;> ring
    rw [he] at h1
    linarith
  · apply Eventually.of_forall
    intro n
    change P.real {ω | ε < ((n+1:ℕ):ℝ)^(6:ℝ) * leastGramEigenvalue n W ω} ≤ 1
    exact (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ

