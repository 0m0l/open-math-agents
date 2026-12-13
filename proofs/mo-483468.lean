import OMAStatements.S_mo_483468
import Mathlib

namespace OMA.S_mo_483468_Proof

open MeasureTheory ProbabilityTheory Filter
open OMA.S_mo_483468

/-- The `n`-th harmonic number `H_n = ∑_{i=0}^{n-1} 1 / (i + 1)`. -/
noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))

private lemma log_succ_le_harmonic (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ harmonic n := by
  induction n with
  | zero =>
    simp [harmonic]
  | succ n ih =>
    rw [harmonic, Finset.sum_range_succ, ← harmonic]
    push_cast
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hsub] at hlog
    have hcast : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [hcast]
    linarith

private lemma log_le_harmonic {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ harmonic n := by
  have h1 : (0 : ℝ) < (n : ℝ) := by positivity
  exact (Real.log_le_log h1 (by linarith)).trans (log_succ_le_harmonic n)

private lemma harmonic_succ_le_one_add_log (n : ℕ) :
    harmonic (n + 1) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp [harmonic]
  | succ n ih =>
    rw [harmonic, Finset.sum_range_succ, ← harmonic]
    push_cast
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hsub : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) := by
      field_simp
      ring
    rw [hsub] at hlog
    have hcast : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [hcast]
    linarith

private lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonic n ≤ 1 + Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Nat.cast_succ] using harmonic_succ_le_one_add_log m

private lemma harmonic_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonic n := by
  rw [harmonic]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ i ∈ Finset.range n, (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by
    intro i _
    positivity
  have hle := Finset.single_le_sum hnonneg h0
  simp only [Nat.cast_zero, zero_add, div_one] at hle
  linarith

/-- Event that index `i` is a strict running maximum. -/
private def recordSet {Ω : Type} (X : ℕ → Ω → ℝ) (i : ℕ) : Set Ω :=
  {ω | ∀ j < i, X j ω < X i ω}

/-- Indicator of index `i` being a strict running maximum. -/
private noncomputable def recordInd {Ω : Type} (X : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ :=
  (recordSet X i).indicator (1 : Ω → ℝ)

/-- Number of strict running maxima among the first `n` indices (as a real number). -/
private noncomputable def strictCount {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, recordInd X i ω

private lemma measurableSet_recordSet {Ω : Type} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (i : ℕ) :
    MeasurableSet (recordSet X i) := by
  have heq : recordSet X i = ⋂ j : Fin i, {ω | X j.1 ω < X i ω} := by
    ext ω
    simp only [recordSet, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun j => measurableSet_lt (hmeas j.1) (hmeas i)

private lemma measurable_recordInd {Ω : Type} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (i : ℕ) :
    Measurable (recordInd X i) :=
  measurable_const.indicator (measurableSet_recordSet X hmeas i)

private lemma integrable_recordInd {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (i : ℕ) :
    Integrable (recordInd X i) μ := by
  rw [recordInd, integrable_indicator_iff (measurableSet_recordSet X hmeas i)]
  exact integrableOn_const (by simp)

private lemma measure_eq_zero_of_ne {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0)
    {i j : ℕ} (hij : i ≠ j) :
    μ {ω | X i ω = X j ω} = 0 := by
  set ν : Measure ℝ := μ.map (X 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  have hind : IndepFun (X i) (X j) μ := hindep.indepFun hij
  have hmap : μ.map (fun ω => (X i ω, X j ω)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hmeas i).aemeasurable (hmeas j).aemeasurable).mp hind,
      (hident i).map_eq, (hident j).map_eq]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : {ω | X i ω = X j ω} = (fun ω => (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply ((hmeas i).prodMk (hmeas j)) hdiag, hmap,
    Measure.prod_apply hdiag]
  have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    intro x
    ext y
    simp [eq_comm]
  have hzero : ∀ x : ℝ, ν {x} = 0 := by
    intro x
    rw [Measure.map_apply (hmeas 0) (measurableSet_singleton x)]
    exact hnoatom x
  simp_rw [hslice, hzero]
  simp

private lemma ae_pairwise_ne {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) :
    ∀ᵐ ω ∂μ, ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Eventually.of_forall fun _ h => (h rfl).elim
  · rw [ae_iff]
    have hset : {ω | ¬ (i ≠ j → X i ω ≠ X j ω)} = {ω | X i ω = X j ω} := by
      ext ω
      simp [hij]
    rw [hset]
    exact measure_eq_zero_of_ne μ X hmeas hindep hident hnoatom hij

private lemma map_fin_eq_pi {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (m : ℕ) :
    μ.map (fun ω (k : Fin m) => X k.1 ω) = Measure.pi (fun _ : Fin m => μ.map (X 0)) := by
  have hind_m : iIndepFun (fun k : Fin m => X k.1) μ := hindep.precomp Fin.val_injective
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun k : Fin m => (hmeas k.1).aemeasurable)).mp hind_m
  rw [hpi]
  congr 1
  funext k
  exact (hident k.1).map_eq

private lemma pi_perm_invariant {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (τ : Equiv.Perm (Fin m)) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin m => ν) {x : Fin m → ℝ | (fun k => x (τ k)) ∈ S} =
      Measure.pi (fun _ : Fin m => ν) S := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => ν) τ.symm
  have hpre : ((MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) τ.symm) ⁻¹' S) =
      {x : Fin m → ℝ | (fun k => x (τ k)) ∈ S} := by
    ext x
    have hfn : MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) τ.symm x = fun k => x (τ k) := by
      funext k
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply (fun _ : Fin m => ℝ) τ.symm x k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfn]
  rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet]

/-- Set of `m`-tuples whose strict maximum is at coordinate `a`. -/
private def maxAt (m : ℕ) (a : Fin m) : Set (Fin m → ℝ) :=
  {x | ∀ b : Fin m, b ≠ a → x b < x a}

private lemma measurableSet_maxAt (m : ℕ) (a : Fin m) : MeasurableSet (maxAt m a) := by
  have heq : maxAt m a = ⋂ b : {b : Fin m // b ≠ a}, {x : Fin m → ℝ | x b.1 < x a} := by
    ext x
    simp only [maxAt, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [heq]
  exact MeasurableSet.iInter fun b =>
    measurableSet_lt (measurable_pi_apply b.1) (measurable_pi_apply a)

private lemma pairwise_disjoint_maxAt (m : ℕ) :
    Pairwise (Function.onFun Disjoint (maxAt m)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  exact lt_asymm (hxa b hab.symm) (hxb a hab)

private lemma pi_compl_injective_eq_zero {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) (m : ℕ) :
    Measure.pi (fun _ : Fin m => μ.map (X 0)) {x : Fin m → ℝ | Function.Injective x}ᶜ = 0 := by
  have hcompl : {x : Fin m → ℝ | Function.Injective x}ᶜ =
      ⋃ a : Fin m, ⋃ b : Fin m, ⋃ (_ : a ≠ b), {x : Fin m → ℝ | x a = x b} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective, not_forall,
      exists_prop]
    constructor
    · rintro ⟨a, b, h1, h2⟩
      exact ⟨a, b, h2, h1⟩
    · rintro ⟨a, b, h1, h2⟩
      exact ⟨a, b, h2, h1⟩
  rw [hcompl]
  refine measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_
  have hY : Measurable (fun ω (k : Fin m) => X k.1 ω) := measurable_pi_lambda _ fun k => hmeas k.1
  have hS : MeasurableSet {x : Fin m → ℝ | x a = x b} :=
    measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)
  rw [← map_fin_eq_pi μ X hmeas hindep hident m, Measure.map_apply hY hS]
  exact measure_eq_zero_of_ne μ X hmeas hindep hident hnoatom (Fin.val_injective.ne hab)

private lemma measure_recordSet {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) (i : ℕ) :
    μ (recordSet X i) = ((i + 1 : ℕ) : ENNReal)⁻¹ := by
  set m := i + 1
  set ν := μ.map (X 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  set π := Measure.pi (fun _ : Fin m => ν)
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  set i₀ : Fin m := ⟨i, Nat.lt_succ_self i⟩
  have hY : Measurable (fun ω (k : Fin m) => X k.1 ω) := measurable_pi_lambda _ fun k => hmeas k.1
  have hpre : recordSet X i = (fun ω (k : Fin m) => X k.1 ω) ⁻¹' maxAt m i₀ := by
    ext ω
    simp only [recordSet, maxAt, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h b hb
      have hlt : b.1 < i := by
        have h1 : b.1 < i + 1 := b.2
        have h2 : b.1 ≠ i := fun heq => hb (Fin.ext heq)
        omega
      exact h b.1 hlt
    · intro h j hj
      exact h ⟨j, by omega⟩ (fun heq => by
        have := congrArg Fin.val heq
        dsimp [i₀] at this
        omega)
  rw [hpre, ← Measure.map_apply hY (measurableSet_maxAt m i₀),
    map_fin_eq_pi μ X hmeas hindep hident m]
  have heq_all : ∀ a : Fin m, π (maxAt m a) = π (maxAt m i₀) := by
    intro a
    let τ := Equiv.swap a i₀
    have hset : {x : Fin m → ℝ | (fun k => x (τ k)) ∈ maxAt m i₀} = maxAt m a := by
      ext x
      simp only [maxAt, Set.mem_ofPred_eq]
      constructor
      · intro h b hb
        have h1 : τ b ≠ i₀ := by
          intro hEq
          apply hb
          have := congrArg τ hEq
          simpa [τ] using this
        have h2 := h (τ b) h1
        simpa [τ] using h2
      · intro h b hb
        have h1 : τ b ≠ a := by
          intro hEq
          apply hb
          have := congrArg τ hEq
          simpa [τ] using this
        have h2 := h (τ b) h1
        simpa [τ] using h2
    rw [← hset]
    exact pi_perm_invariant ν τ (measurableSet_maxAt m i₀)
  have hunion : π (⋃ a : Fin m, maxAt m a) = 1 := by
    have hsub : (⋃ a : Fin m, maxAt m a)ᶜ ⊆ {x : Fin m → ℝ | Function.Injective x}ᶜ := by
      intro x hx hinj
      apply hx
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      refine Set.mem_iUnion.mpr ⟨a, fun b hb => ?_⟩
      exact lt_of_le_of_ne (ha b (Finset.mem_univ b)) (fun hEq => hb (hinj hEq))
    have hnull : π (⋃ a : Fin m, maxAt m a)ᶜ = 0 :=
      measure_mono_null hsub (pi_compl_injective_eq_zero μ X hmeas hindep hident hnoatom m)
    have hmeasU : MeasurableSet (⋃ a : Fin m, maxAt m a) :=
      MeasurableSet.iUnion fun a => measurableSet_maxAt m a
    have hadd := measure_add_measure_compl (μ := π) hmeasU
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hsum : ∑ a : Fin m, π (maxAt m a) = 1 := by
    rw [← hunion, measure_iUnion (pairwise_disjoint_maxAt m) (fun a => measurableSet_maxAt m a),
      tsum_fintype]
  have hmul : (m : ENNReal) * π (maxAt m i₀) = 1 := by
    calc (m : ENNReal) * π (maxAt m i₀)
        = ∑ _a : Fin m, π (maxAt m i₀) := by simp
      _ = ∑ a : Fin m, π (maxAt m a) := Finset.sum_congr rfl fun a _ => (heq_all a).symm
      _ = 1 := hsum
  have hm0 : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hmtop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  calc π (maxAt m i₀)
      = ((m : ENNReal)⁻¹ * (m : ENNReal)) * π (maxAt m i₀) := by
          rw [ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
    _ = (m : ENNReal)⁻¹ * ((m : ENNReal) * π (maxAt m i₀)) := by rw [mul_assoc]
    _ = (m : ENNReal)⁻¹ := by rw [hmul, mul_one]

private lemma measure_recordSet_inter {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) {i j : ℕ} (hij : i < j) :
    μ (recordSet X i ∩ recordSet X j) =
      ((i + 1 : ℕ) : ENNReal)⁻¹ * ((j + 1 : ℕ) : ENNReal)⁻¹ := by
  set m := j + 1
  have hle : i + 1 ≤ m := by omega
  set ν := μ.map (X 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  set π := Measure.pi (fun _ : Fin m => ν)
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  set i₀ : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  set j₀ : Fin m := ⟨j, Nat.lt_succ_self j⟩
  set B : Set (Fin m → ℝ) := maxAt m j₀
  let A : Fin (i + 1) → Set (Fin m → ℝ) :=
    fun a => {x | ∀ r : Fin (i + 1), r ≠ a → x (r.castLE hle) < x (a.castLE hle)}
  have hmeasB : MeasurableSet B := measurableSet_maxAt m j₀
  have hmeasA : ∀ a : Fin (i + 1), MeasurableSet (A a) := by
    intro a
    have heq : A a = ⋂ r : {r : Fin (i + 1) // r ≠ a},
        {x : Fin m → ℝ | x (r.1.castLE hle) < x (a.castLE hle)} := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [heq]
    exact MeasurableSet.iInter fun r =>
      measurableSet_lt (measurable_pi_apply (r.1.castLE hle)) (measurable_pi_apply (a.castLE hle))
  have hY : Measurable (fun ω (k : Fin m) => X k.1 ω) := measurable_pi_lambda _ fun k => hmeas k.1
  have hpreB : recordSet X j = (fun ω (k : Fin m) => X k.1 ω) ⁻¹' B := by
    ext ω
    simp only [recordSet, B, maxAt, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h b hb
      have hlt : b.1 < j := by
        have h1 : b.1 < j + 1 := b.2
        have h2 : b.1 ≠ j := fun hEq => hb (Fin.ext hEq)
        omega
      exact h b.1 hlt
    · intro h r hr
      exact h ⟨r, by omega⟩ (fun hEq => by
        have := congrArg Fin.val hEq
        dsimp [j₀] at this
        omega)
  have hpreA : recordSet X i = (fun ω (k : Fin m) => X k.1 ω) ⁻¹' A i₀ := by
    ext ω
    simp only [recordSet, A, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_castLE]
    constructor
    · intro h r hr
      have hlt : r.1 < i := by
        have h1 : r.1 < i + 1 := r.2
        have h2 : r.1 ≠ i := fun hEq => hr (Fin.ext hEq)
        omega
      exact h r.1 hlt
    · intro h r hr
      exact h ⟨r, by omega⟩ (fun hEq => by
        have := congrArg Fin.val hEq
        dsimp [i₀] at this
        omega)
  have hpiB : π B = ((j + 1 : ℕ) : ENNReal)⁻¹ := by
    dsimp only [π, ν]
    rw [← map_fin_eq_pi μ X hmeas hindep hident m, Measure.map_apply hY hmeasB, ← hpreB]
    exact measure_recordSet μ X hmeas hindep hident hnoatom j
  have hpreAB : recordSet X i ∩ recordSet X j =
      (fun ω (k : Fin m) => X k.1 ω) ⁻¹' (A i₀ ∩ B) := by
    rw [hpreA, hpreB, Set.preimage_inter]
  rw [hpreAB, ← Measure.map_apply hY ((hmeasA i₀).inter hmeasB),
    map_fin_eq_pi μ X hmeas hindep hident m]
  have heq_all : ∀ a : Fin (i + 1), π (A a ∩ B) = π (A i₀ ∩ B) := by
    intro a
    let τ : Equiv.Perm (Fin m) := Equiv.swap (a.castLE hle) (i₀.castLE hle)
    have hτj : τ j₀ = j₀ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro hEq
        have := congrArg Fin.val hEq
        dsimp [j₀] at this
        omega
      · intro hEq
        have := congrArg Fin.val hEq
        dsimp [i₀, j₀] at this
        omega
    have hτcast : ∀ r : Fin (i + 1),
        τ (r.castLE hle) = ((Equiv.swap a i₀) r).castLE hle := by
      intro r
      by_cases hra : r = a
      · subst hra; simp [τ]
      · by_cases hri : r = i₀
        · subst hri; simp [τ]
        · have h1 : r.castLE hle ≠ a.castLE hle := fun hEq => hra (Fin.castLE_injective hle hEq)
          have h2 : r.castLE hle ≠ i₀.castLE hle := fun hEq => hri (Fin.castLE_injective hle hEq)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hra hri]
    have hset : {x : Fin m → ℝ | (fun k => x (τ k)) ∈ A i₀ ∩ B} = A a ∩ B := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B, maxAt]
      constructor
      · rintro ⟨hA, hB⟩
        refine ⟨fun r hr => ?_, fun b hb => ?_⟩
        · have h1 : Equiv.swap a i₀ r ≠ i₀ := by
            intro hEq
            apply hr
            have := congrArg (Equiv.swap a i₀) hEq
            simpa using this
          have h2 := hA (Equiv.swap a i₀ r) h1
          rw [hτcast, hτcast] at h2
          simpa using h2
        · have h1 : τ b ≠ j₀ := by
            intro hEq
            apply hb
            have := congrArg τ hEq
            simpa [τ, hτj] using this
          have h2 := hB (τ b) h1
          simpa [τ, hτj] using h2
      · rintro ⟨hA, hB⟩
        refine ⟨fun r hr => ?_, fun b hb => ?_⟩
        · have h1 : Equiv.swap a i₀ r ≠ a := by
            intro hEq
            apply hr
            have := congrArg (Equiv.swap a i₀) hEq
            simpa using this
          have h2 := hA (Equiv.swap a i₀ r) h1
          rw [hτcast, hτcast]
          simpa using h2
        · have h1 : τ b ≠ j₀ := by
            intro hEq
            apply hb
            have := congrArg τ hEq
            simpa [τ, hτj] using this
          have h2 := hB (τ b) h1
          simpa [τ, hτj] using h2
    rw [← hset]
    exact pi_perm_invariant ν τ ((hmeasA i₀).inter hmeasB)
  have hdisj : Pairwise (Function.onFun Disjoint fun a : Fin (i + 1) => A a ∩ B) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    exact lt_asymm (hxa.1 b hab.symm) (hxb.1 a hab)
  have hunion : π (⋃ a : Fin (i + 1), (A a ∩ B)) = π B := by
    apply le_antisymm
    · exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
    · have hsub : B \ (⋃ a : Fin (i + 1), (A a ∩ B)) ⊆
          {x : Fin m → ℝ | Function.Injective x}ᶜ := by
        rintro x ⟨hxB, hxnot⟩ hinj
        apply hxnot
        obtain ⟨a, _, ha⟩ :=
          Finset.exists_max_image Finset.univ (fun r : Fin (i + 1) => x (r.castLE hle))
            Finset.univ_nonempty
        refine Set.mem_iUnion.mpr ⟨a, ⟨fun r hr => ?_, hxB⟩⟩
        refine lt_of_le_of_ne (ha r (Finset.mem_univ r)) ?_
        intro hEq
        exact hr (Fin.castLE_injective hle (hinj hEq))
      have hnull : π (B \ (⋃ a : Fin (i + 1), (A a ∩ B))) = 0 :=
        measure_mono_null hsub (pi_compl_injective_eq_zero μ X hmeas hindep hident hnoatom m)
      have hcov : B ⊆ (⋃ a : Fin (i + 1), (A a ∩ B)) ∪ (B \ (⋃ a : Fin (i + 1), (A a ∩ B))) :=
        fun x hx => by
          by_cases hmem : x ∈ ⋃ a : Fin (i + 1), (A a ∩ B)
          · exact Or.inl hmem
          · exact Or.inr ⟨hx, hmem⟩
      calc π B ≤ π ((⋃ a : Fin (i + 1), (A a ∩ B)) ∪ (B \ (⋃ a : Fin (i + 1), (A a ∩ B)))) :=
            measure_mono hcov
        _ ≤ π (⋃ a : Fin (i + 1), (A a ∩ B)) + π (B \ (⋃ a : Fin (i + 1), (A a ∩ B))) :=
            measure_union_le _ _
        _ = π (⋃ a : Fin (i + 1), (A a ∩ B)) := by rw [hnull, add_zero]
  have hsum : ∑ a : Fin (i + 1), π (A a ∩ B) = π B := by
    rw [← hunion, measure_iUnion hdisj (fun a => (hmeasA a).inter hmeasB), tsum_fintype]
  have hmul : ((i + 1 : ℕ) : ENNReal) * π (A i₀ ∩ B) = ((j + 1 : ℕ) : ENNReal)⁻¹ := by
    calc ((i + 1 : ℕ) : ENNReal) * π (A i₀ ∩ B)
        = ∑ _a : Fin (i + 1), π (A i₀ ∩ B) := by simp
      _ = ∑ a : Fin (i + 1), π (A a ∩ B) := Finset.sum_congr rfl fun a _ => (heq_all a).symm
      _ = π B := hsum
      _ = ((j + 1 : ℕ) : ENNReal)⁻¹ := hpiB
  have hi0 : ((i + 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hitop : ((i + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (i + 1)
  calc π (A i₀ ∩ B)
      = (((i + 1 : ℕ) : ENNReal)⁻¹ * ((i + 1 : ℕ) : ENNReal)) * π (A i₀ ∩ B) := by
          rw [ENNReal.inv_mul_cancel hi0 hitop, one_mul]
    _ = ((i + 1 : ℕ) : ENNReal)⁻¹ * (((i + 1 : ℕ) : ENNReal) * π (A i₀ ∩ B)) := by rw [mul_assoc]
    _ = ((i + 1 : ℕ) : ENNReal)⁻¹ * ((j + 1 : ℕ) : ENNReal)⁻¹ := by rw [hmul]

private lemma integral_recordInd {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) (i : ℕ) :
    ∫ ω, recordInd X i ω ∂μ = 1 / ((i : ℝ) + 1) := by
  rw [recordInd, integral_indicator_one (measurableSet_recordSet X hmeas i), Measure.real_def,
    measure_recordSet μ X hmeas hindep hident hnoatom i]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  push_cast
  rfl

private lemma integral_recordInd_mul {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, recordInd X i ω * recordInd X j ω ∂μ =
      (1 / ((i : ℝ) + 1)) * (1 / ((j : ℝ) + 1)) := by
  have hprod : (fun ω => recordInd X i ω * recordInd X j ω) =
      (recordSet X i ∩ recordSet X j).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hi : ω ∈ recordSet X i <;> by_cases hj : ω ∈ recordSet X j <;>
      simp [recordInd, hi, hj]
  rw [hprod, integral_indicator_one
    ((measurableSet_recordSet X hmeas i).inter (measurableSet_recordSet X hmeas j)),
    Measure.real_def]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [measure_recordSet_inter μ X hmeas hindep hident hnoatom hlt,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div, one_div]
    push_cast
    rfl
  · rw [Set.inter_comm, measure_recordSet_inter μ X hmeas hindep hident hnoatom hgt,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div, one_div, mul_comm]
    push_cast
    rfl

private lemma integrable_recordInd_mul {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (i j : ℕ) :
    Integrable (fun ω => recordInd X i ω * recordInd X j ω) μ := by
  have hprod : (fun ω => recordInd X i ω * recordInd X j ω) =
      (recordSet X i ∩ recordSet X j).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hi : ω ∈ recordSet X i <;> by_cases hj : ω ∈ recordSet X j <;>
      simp [recordInd, hi, hj]
  rw [hprod, integrable_indicator_iff
    ((measurableSet_recordSet X hmeas i).inter (measurableSet_recordSet X hmeas j))]
  exact integrableOn_const (by simp)

private lemma integral_sq_sub_harmonic_le {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) (n : ℕ) :
    ∫ ω, (strictCount X n ω - harmonic n) ^ 2 ∂μ ≤ harmonic n := by
  let p : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  let Z : ℕ → Ω → ℝ := fun i ω => recordInd X i ω - p i
  have hZZ_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ := by
    intro i j
    have heq : (fun ω => Z i ω * Z j ω) =
        fun ω => recordInd X i ω * recordInd X j ω - p j * recordInd X i ω -
          p i * recordInd X j ω + p i * p j := by
      ext ω
      dsimp [Z]
      ring
    rw [heq]
    exact (((integrable_recordInd_mul μ X hmeas i j).sub
      ((integrable_recordInd μ X hmeas i).const_mul (p j))).sub
      ((integrable_recordInd μ X hmeas j).const_mul (p i))).add
      (integrable_const (p i * p j))
  have hexpand : ∀ ω, (strictCount X n ω - harmonic n) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Z i ω * Z j ω := by
    intro ω
    have hdiff : strictCount X n ω - harmonic n = ∑ i ∈ Finset.range n, Z i ω := by
      simp [strictCount, harmonic, Z, p, Finset.sum_sub_distrib]
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hZZ_int i j]
  have hterm : ∀ i ∈ Finset.range n,
      (∫ ω, ∑ j ∈ Finset.range n, Z i ω * Z j ω ∂μ) ≤ p i := by
    intro i hi
    rw [integral_finsetSum _ fun j _ => hZZ_int i j]
    have hoff : ∀ j ∈ Finset.range n, j ≠ i → (∫ ω, Z i ω * Z j ω ∂μ) = 0 := by
      intro j _ hji
      have heq : (fun ω => Z i ω * Z j ω) =
          fun ω => recordInd X i ω * recordInd X j ω - p j * recordInd X i ω -
            p i * recordInd X j ω + p i * p j := by
        ext ω; dsimp [Z]; ring
      rw [heq, integral_add, integral_sub, integral_sub]
      · rw [integral_recordInd_mul μ X hmeas hindep hident hnoatom hji.symm,
          integral_const_mul, integral_const_mul,
          integral_recordInd μ X hmeas hindep hident hnoatom i,
          integral_recordInd μ X hmeas hindep hident hnoatom j,
          integral_const]
        simp only [probReal_univ, one_smul]
        dsimp [p]
        ring
      · exact integrable_recordInd_mul μ X hmeas i j
      · exact (integrable_recordInd μ X hmeas i).const_mul (p j)
      · exact (integrable_recordInd_mul μ X hmeas i j).sub
          ((integrable_recordInd μ X hmeas i).const_mul (p j))
      · exact (integrable_recordInd μ X hmeas j).const_mul (p i)
      · exact ((integrable_recordInd_mul μ X hmeas i j).sub
          ((integrable_recordInd μ X hmeas i).const_mul (p j))).sub
          ((integrable_recordInd μ X hmeas j).const_mul (p i))
      · exact integrable_const (p i * p j)
    rw [Finset.sum_eq_single i hoff (fun hni => (hni hi).elim)]
    have hdiag : (fun ω => Z i ω * Z i ω) =
        fun ω => (1 - 2 * p i) * recordInd X i ω + p i ^ 2 := by
      ext ω
      dsimp [Z]
      by_cases hmem : ω ∈ recordSet X i <;> simp [recordInd, hmem] <;> ring
    rw [hdiag, integral_add ((integrable_recordInd μ X hmeas i).const_mul _) (integrable_const _),
      integral_const_mul, integral_recordInd μ X hmeas hindep hident hnoatom i, integral_const]
    simp only [probReal_univ, one_smul]
    have hsq : 0 ≤ p i ^ 2 := sq_nonneg (p i)
    dsimp [p] at hsq ⊢
    linarith
  exact Finset.sum_le_sum hterm

private lemma integrable_sq_sub_harmonic {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (n : ℕ) :
    Integrable (fun ω => (strictCount X n ω - harmonic n) ^ 2) μ := by
  have hmeas_s : Measurable (fun ω => (strictCount X n ω - harmonic n) ^ 2) := by
    have h1 : Measurable (strictCount X n) :=
      Finset.measurable_sum _ fun i _ => measurable_recordInd X hmeas i
    exact (h1.sub measurable_const).pow_const 2
  refine Integrable.of_bound hmeas_s.aestronglyMeasurable (((n : ℝ) + harmonic n) ^ 2) ?_
  refine Eventually.of_forall fun ω => ?_
  have hs0 : 0 ≤ strictCount X n ω := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hmem : ω ∈ recordSet X i <;> simp [recordInd, hmem]
  have hsn : strictCount X n ω ≤ (n : ℝ) := by
    calc strictCount X n ω ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hmem : ω ∈ recordSet X i <;> simp [recordInd, hmem]
      _ = (n : ℝ) := by simp
  have hH0 : 0 ≤ harmonic n := by
    refine Finset.sum_nonneg fun i _ => ?_
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |strictCount X n ω - harmonic n| ≤ (n : ℝ) + harmonic n := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [sq_abs (strictCount X n ω - harmonic n), abs_nonneg (strictCount X n ω - harmonic n)]

private lemma measure_bad_le {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnoatom : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) {n : ℕ} (hn : 1 ≤ n) :
    μ {ω | (1 / 4 : ℝ) * harmonic n ≤ |strictCount X n ω - harmonic n|} ≤
      ENNReal.ofReal (16 / harmonic n) := by
  have hHpos : 0 < harmonic n := harmonic_pos hn
  set ε : ℝ := ((1 / 4 : ℝ) * harmonic n) ^ 2
  have hεpos : 0 < ε := by positivity
  have hsub : {ω | (1 / 4 : ℝ) * harmonic n ≤ |strictCount X n ω - harmonic n|} ⊆
      {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq, ε] at hω ⊢
    rw [← sq_abs (strictCount X n ω - harmonic n)]
    exact pow_le_pow_left₀ (by positivity) hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (strictCount X n ω - harmonic n))
    (integrable_sq_sub_harmonic μ X hmeas n) ε
  have hint := integral_sq_sub_harmonic_le μ X hmeas hindep hident hnoatom n
  have hreal : (μ {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2}).toReal ≤ 16 / harmonic n := by
    have hmul : ε * (μ {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2}).toReal ≤ harmonic n :=
      hmarkov.trans hint
    have hdiv : (μ {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2}).toReal ≤ harmonic n / ε :=
      (le_div_iff₀' hεpos).mpr hmul
    have heq : harmonic n / ε = 16 / harmonic n := by
      dsimp only [ε]
      field_simp
      ring
    rwa [heq] at hdiv
  calc μ {ω | (1 / 4 : ℝ) * harmonic n ≤ |strictCount X n ω - harmonic n|}
      ≤ μ {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (μ {ω | ε ≤ (strictCount X n ω - harmonic n) ^ 2}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (16 / harmonic n) := ENNReal.ofReal_le_ofReal hreal

private lemma runningMaxCount_eq_strictCount {Ω : Type} (X : ℕ → Ω → ℝ) {ω : Ω}
    (hinj : ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω) (n : ℕ) :
    (runningMaxCount (fun i => X i ω) n : ℝ) = strictCount X n ω := by
  unfold runningMaxCount strictCount
  let : DecidablePred (isRunningMax (fun i => X i ω)) := Classical.decPred _
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : isRunningMax (fun i => X i ω) i ↔ ω ∈ recordSet X i := by
    constructor
    · intro h j hj
      exact lt_of_le_of_ne (h j hj) (hinj j i (Nat.ne_of_lt hj))
    · intro h j hj
      exact le_of_lt (h j hj)
  by_cases h : isRunningMax (fun i => X i ω) i
  · have h' : ω ∈ recordSet X i := hiff.mp h
    rw [if_pos h, recordInd, Set.indicator_of_mem h']
    simp
  · have h' : ω ∉ recordSet X i := fun h1 => h (hiff.mpr h1)
    rw [if_neg h, recordInd, Set.indicator_of_notMem h']
    simp

private lemma strictCount_mono {Ω : Type} (X : ℕ → Ω → ℝ) (ω : Ω) {m n : ℕ} (hmn : m ≤ n) :
    strictCount X m ω ≤ strictCount X n ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ => ?_
  by_cases h : ω ∈ recordSet X i <;> simp [recordInd, h]

private lemma main_proof : type_of% @OMA.S_mo_483468.main := by
  intro Ω _ μ _ X hmeas hindep hident hnoatom
  refine ⟨1 / 2, 2, by norm_num, by norm_num, ?_⟩
  let nk : ℕ → ℕ := fun k => 2 ^ ((k + 1) * (k + 1))
  let bad : ℕ → Set Ω := fun k =>
    {ω | (1 / 4 : ℝ) * harmonic (nk k) ≤ |strictCount X (nk k) ω - harmonic (nk k)|}
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hbad_le : ∀ k : ℕ, μ (bad k) ≤
      ENNReal.ofReal ((16 / Real.log 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have hnk1 : 1 ≤ nk k := Nat.one_le_two_pow
    have h1 := measure_bad_le μ X hmeas hindep hident hnoatom hnk1
    have hlog_nk : ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 ≤ harmonic (nk k) := by
      have hlog := log_le_harmonic hnk1
      have heq : Real.log ((nk k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 := by
        dsimp only [nk]
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        push_cast
        ring
      linarith
    have hpos_lhs : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 := by positivity
    have hdiv : 16 / harmonic (nk k) ≤ (16 / Real.log 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) hpos_lhs hlog_nk
      have heq : 16 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2) =
          (16 / Real.log 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp
      linarith
    exact h1.trans (ENNReal.ofReal_le_ofReal hdiv)
  have hsummable : Summable (fun k : ℕ => (16 / Real.log 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr hp).mul_left (16 / Real.log 2)
  have htsum_ne_top : (∑' k : ℕ, μ (bad k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
    exact ENNReal.ofReal_ne_top
  have hae_bc : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ bad k := ae_eventually_notMem htsum_ne_top
  have hae_inj := ae_pairwise_ne μ X hmeas hindep hident hnoatom
  filter_upwards [hae_bc, hae_inj] with ω hbc hinj
  rw [Filter.eventually_atTop] at hbc
  obtain ⟨K, hK⟩ := hbc
  let K₀ : ℕ := max (K + 1) 10
  refine ⟨2 ^ (K₀ * K₀), fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  let k : ℕ := Nat.sqrt (Nat.log 2 n)
  have hlog_ge : K₀ * K₀ ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hk_ge : K₀ ≤ k := Nat.le_sqrt.mpr hlog_ge
  have hk10 : 10 ≤ k := le_trans (le_max_right _ _) hk_ge
  have hkK : K + 1 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hlo_n : 2 ^ (k * k) ≤ n := by
    have h1 : k * k ≤ Nat.log 2 n := Nat.sqrt_le (Nat.log 2 n)
    exact (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 2 (by omega))
  have hhi_n : n < 2 ^ ((k + 1) * (k + 1)) := by
    have h1 : Nat.log 2 n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (Nat.log 2 n)
    have h2 : Nat.log 2 n + 1 ≤ (k + 1) * (k + 1) := h1
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by norm_num) h2)
  have hM_lo : strictCount X (2 ^ (k * k)) ω ≤ (runningMaxCount (fun i => X i ω) n : ℝ) := by
    rw [runningMaxCount_eq_strictCount X hinj n]
    exact strictCount_mono X ω hlo_n
  have hM_hi : (runningMaxCount (fun i => X i ω) n : ℝ) ≤
      strictCount X (2 ^ ((k + 1) * (k + 1))) ω := by
    rw [runningMaxCount_eq_strictCount X hinj n]
    exact strictCount_mono X ω (le_of_lt hhi_n)
  have hgood_lo : |strictCount X (2 ^ (k * k)) ω - harmonic (2 ^ (k * k))| <
      (1 / 4 : ℝ) * harmonic (2 ^ (k * k)) := by
    have hkm1 : K ≤ k - 1 := by omega
    have hnot := hK (k - 1) hkm1
    have hkeq : k - 1 + 1 = k := by omega
    dsimp only [bad, nk, Set.mem_ofPred_eq] at hnot
    rw [hkeq] at hnot
    exact lt_of_not_ge hnot
  have hgood_hi : |strictCount X (2 ^ ((k + 1) * (k + 1))) ω - harmonic (2 ^ ((k + 1) * (k + 1)))| <
      (1 / 4 : ℝ) * harmonic (2 ^ ((k + 1) * (k + 1))) := by
    have hk_ge_K : K ≤ k := by omega
    have hnot := hK k hk_ge_K
    dsimp only [bad, nk, Set.mem_ofPred_eq] at hnot
    exact lt_of_not_ge hnot
  have hS_lo : (3 / 4 : ℝ) * harmonic (2 ^ (k * k)) ≤ strictCount X (2 ^ (k * k)) ω := by
    linarith [(abs_lt.mp hgood_lo).1]
  have hS_hi : strictCount X (2 ^ ((k + 1) * (k + 1))) ω ≤
      (5 / 4 : ℝ) * harmonic (2 ^ ((k + 1) * (k + 1))) := by
    linarith [(abs_lt.mp hgood_hi).2]
  have hk_real : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
  have hlog_n_le : Real.log (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * Real.log 2 := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ ((k + 1) * (k + 1)) := by
      exact_mod_cast le_of_lt hhi_n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog_n_ge : (k : ℝ) ^ 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (k * k) ≤ (n : ℝ) := by
      exact_mod_cast hlo_n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hH_lo : (k : ℝ) ^ 2 * Real.log 2 ≤ harmonic (2 ^ (k * k)) := by
    have h1 := log_le_harmonic (Nat.one_le_two_pow (n := k * k))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hH_hi : harmonic (2 ^ ((k + 1) * (k + 1))) ≤ 1 + ((k : ℝ) + 1) ^ 2 * Real.log 2 := by
    have h1 := harmonic_le_one_add_log (Nat.one_le_two_pow (n := (k + 1) * (k + 1)))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hquad : ((k : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
    nlinarith
  have hquad_one : 1 + ((k : ℝ) + 1) ^ 2 * Real.log 2 ≤ (3 / 2 : ℝ) * ((k : ℝ) ^ 2 * Real.log 2) := by
    nlinarith
  constructor
  · have h1 : (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) ^ 2 * Real.log 2 := by
      nlinarith
    nlinarith
  · nlinarith

end OMA.S_mo_483468_Proof

theorem OMA.solution : type_of% @OMA.S_mo_483468.main :=
  OMA.S_mo_483468_Proof.main_proof
