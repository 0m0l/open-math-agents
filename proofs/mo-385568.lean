import OMAStatements.S_mo_385568
import Mathlib

namespace OMA.MO385568

open OMA.S_mo_385568

open OMA.S_mo_385568

open MeasureTheory Filter Topology
open OMA.S_mo_385568
theorem main' : 
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : ℝ → X → X),
    IsProbabilityMeasure μ ∧ IsMPFlow μ T ∧
    (∃ p : X → Bool, Measurable p ∧
      Tendsto (fun n : ℕ => joinEntropy μ (T 1) p n / n) atTop (𝓝 (Real.log 2))) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → (∀ t, MeasurePreserving (T t) ν ν) →
      ¬ IsMixing ν T) ∧
    (∀ S : Set X, MeasurableSet S → (∀ t, T t ⁻¹' S = S) → μ S ≠ 0 →
      ¬ IsMixing ((μ S)⁻¹ • μ.restrict S) T)
    := by
  have h2π : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨β, hβp, hβs⟩ : ∃ β : Measure Bool, IsProbabilityMeasure β ∧ ∀ b : Bool, β {b} = 2⁻¹ := by
    refine ⟨(2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false), ⟨?_⟩, ?_⟩
    · rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    · intro b
      cases b <;> simp
  obtain ⟨P, hPp, hPpi, hPshift⟩ : ∃ P : Measure (ℝ → Bool), IsProbabilityMeasure P ∧
      (∀ (s : Finset ℝ) (u : ℝ → Set Bool), P (Set.pi (↑s) u) = ∏ i ∈ s, β (u i)) ∧
      ∀ t : ℝ, MeasurePreserving (fun ω : ℝ → Bool => fun y => ω (y + t)) P P := by
    refine ⟨Measure.infinitePi (fun _ : ℝ => β), inferInstance,
      fun s u => Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), fun t => ?_⟩
    have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℝ => β) (Equiv.addRight t)
    have hmp : MeasurePreserving (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℝ => Bool) (Equiv.addRight t)))
        (Measure.infinitePi fun _ : ℝ => β) (Measure.infinitePi fun _ : ℝ => β) :=
      ⟨(MeasurableEquiv.piCongrLeft (fun _ : ℝ => Bool) (Equiv.addRight t)).measurable, h⟩
    exact hmp.symm _
  obtain ⟨m, hmp, hmt⟩ : ∃ m : Measure (AddCircle (2 * Real.pi)), IsProbabilityMeasure m ∧
      ∀ c : AddCircle (2 * Real.pi), MeasurePreserving (fun s => s + c) m m :=
    ⟨AddCircle.haarAddCircle, inferInstance, fun c => measurePreserving_add_right _ c⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ → (ℝ → Bool) × AddCircle (2 * Real.pi) → (ℝ → Bool) × AddCircle (2 * Real.pi),
      ∀ t x, T t x = (fun y => x.1 (y + t), x.2 + (t : AddCircle (2 * Real.pi))) :=
    ⟨fun t x => (fun y => x.1 (y + t), x.2 + (t : AddCircle (2 * Real.pi))), fun _ _ => rfl⟩
  have hsA : ∀ (θ : AddCircle (2 * Real.pi)) (t : ℝ), Real.Angle.sin (θ + (t : AddCircle (2 * Real.pi))) =
      Real.Angle.sin θ * Real.cos t + Real.Angle.cos θ * Real.sin t := by
    intro θ t
    have h := Real.Angle.sin_add θ (t : Real.Angle)
    rw [Real.Angle.sin_coe, Real.Angle.cos_coe] at h
    exact h
  have hcA : ∀ (θ : AddCircle (2 * Real.pi)) (t : ℝ), Real.Angle.cos (θ + (t : AddCircle (2 * Real.pi))) =
      Real.Angle.cos θ * Real.cos t - Real.Angle.sin θ * Real.sin t := by
    intro θ t
    have h := Real.Angle.cos_add θ (t : Real.Angle)
    rw [Real.Angle.sin_coe, Real.Angle.cos_coe] at h
    exact h
  have hcs : Continuous (fun θ : AddCircle (2 * Real.pi) => Real.Angle.sin θ) := Real.Angle.continuous_sin
  have hcc : Continuous (fun θ : AddCircle (2 * Real.pi) => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hpres : ∀ t, MeasurePreserving (T t) (P.prod m) (P.prod m) := by
    intro t
    have hTt : T t = Prod.map (fun ω : ℝ → Bool => fun y => ω (y + t))
        (fun s : AddCircle (2 * Real.pi) => s + (t : AddCircle (2 * Real.pi))) := funext fun x => hT t x
    rw [hTt]
    exact (hPshift t).prod (hmt _)
  have hblock : ∀ (n : ℕ) (w : Fin n → Bool),
      P {ω | ∀ i : Fin n, ω ((i : ℕ) : ℝ) = w i} = (2⁻¹ : ENNReal) ^ n := by
    intro n w
    have hinj : Function.Injective (fun i : Fin n => ((i : ℕ) : ℝ)) :=
      fun i j h => Fin.ext (Nat.cast_injective (R := ℝ) h)
    have hset : {ω : ℝ → Bool | ∀ i : Fin n, ω ((i : ℕ) : ℝ) = w i} =
        Set.pi (↑(Finset.univ.map ⟨fun i : Fin n => ((i : ℕ) : ℝ), hinj⟩))
          (fun x => {b | ∀ i : Fin n, ((i : ℕ) : ℝ) = x → b = w i}) := by
      ext ω
      constructor
      · refine fun h => Set.mem_pi.mpr fun x hx => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        show ∀ i : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → ω ((j : ℕ) : ℝ) = w i
        intro i hi
        rw [← hi]
        exact h i
      · intro h i
        exact (Set.mem_pi.mp h) ((i : ℕ) : ℝ)
          (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)) i rfl
    have hone : ∀ j : Fin n,
        β {b : Bool | ∀ i : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → b = w i} = 2⁻¹ := by
      intro j
      have hs : {b : Bool | ∀ i : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → b = w i} = {w j} := by
        ext b
        constructor
        · intro h
          exact h j rfl
        · intro h
          show ∀ i : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → b = w i
          intro i hi
          rw [Set.mem_singleton_iff.mp h, hinj hi]
      rw [hs, hβs]
    rw [hset, hPpi, Finset.prod_map]
    calc _ = ∏ _j : Fin n, (2⁻¹ : ENNReal) := Finset.prod_congr rfl (fun j _ => hone j)
      _ = 2⁻¹ ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hiter : ∀ (i : ℕ) (x : (ℝ → Bool) × AddCircle (2 * Real.pi)),
      ((T 1)^[i] x).1 = fun y => x.1 (y + i) := by
    intro i
    induction i with
    | zero =>
      intro x
      funext y
      simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hT]
      show (fun y => ((T 1)^[k] x).1 (y + 1)) = fun y => x.1 (y + ((k + 1 : ℕ) : ℝ))
      rw [ih]
      funext y
      show x.1 (y + 1 + (k : ℝ)) = x.1 (y + ((k + 1 : ℕ) : ℝ))
      have hk : y + 1 + (k : ℝ) = y + ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hk]
  have hE : ∀ (n : ℕ) (w : Fin n → Bool),
      (P.prod m).real {x | ∀ i : Fin n, ((T 1)^[(i : ℕ)] x).1 0 = w i} = ((2 : ℝ)⁻¹) ^ n := by
    intro n w
    have hs : {x : (ℝ → Bool) × AddCircle (2 * Real.pi) | ∀ i : Fin n, ((T 1)^[(i : ℕ)] x).1 0 = w i} =
        {ω : ℝ → Bool | ∀ i : Fin n, ω ((i : ℕ) : ℝ) = w i} ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, hiter, zero_add]
    rw [measureReal_def, hs, Measure.prod_prod, hblock, measure_univ, mul_one, ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    simp
  have hent : ∀ n : ℕ, joinEntropy (P.prod m) (T 1)
      (fun x : (ℝ → Bool) × AddCircle (2 * Real.pi) => x.1 0) n = n * Real.log 2 := by
    intro n
    have h2 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [joinEntropy, hE, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_pow, Real.log_inv]
    push_cast
    linear_combination ((n : ℝ) * Real.log 2) * h2
  have hnomix : ∀ ν : Measure ((ℝ → Bool) × AddCircle (2 * Real.pi)), IsProbabilityMeasure ν →
      (∀ t, MeasurePreserving (T t) ν ν) → ¬ IsMixing ν T := by
    intro ν hν hinv hmix
    have hms : Measurable (fun x : (ℝ → Bool) × AddCircle (2 * Real.pi) => Real.Angle.sin x.2) :=
      hcs.measurable.comp measurable_snd
    have hmc : Measurable (fun x : (ℝ → Bool) × AddCircle (2 * Real.pi) => Real.Angle.cos x.2) :=
      hcc.measurable.comp measurable_snd
    have hA1 : MeasurableSet {x : (ℝ → Bool) × AddCircle (2 * Real.pi) | 0 < Real.Angle.sin x.2} :=
      measurableSet_lt measurable_const hms
    have hA2 : MeasurableSet {x : (ℝ → Bool) × AddCircle (2 * Real.pi) | 0 < Real.Angle.cos x.2} :=
      measurableSet_lt measurable_const hmc
    have hA3 : MeasurableSet {x : (ℝ → Bool) × AddCircle (2 * Real.pi) | Real.Angle.sin x.2 < 0} :=
      measurableSet_lt hms measurable_const
    have e12 : T (Real.pi / 2) ⁻¹' {x | 0 < Real.Angle.sin x.2} = {x | 0 < Real.Angle.cos x.2} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hT, hsA, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mul_zero, mul_one, zero_add]
    have e23 : T (Real.pi / 2) ⁻¹' {x | 0 < Real.Angle.cos x.2} = {x | Real.Angle.sin x.2 < 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hT, hcA, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mul_zero, mul_one, zero_sub, neg_pos]
    have e34 : T (Real.pi / 2) ⁻¹' {x | Real.Angle.sin x.2 < 0} = {x | Real.Angle.cos x.2 < 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hT, hsA, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mul_zero, mul_one, zero_add]
    have m12 : ν {x | 0 < Real.Angle.cos x.2} = ν {x | 0 < Real.Angle.sin x.2} := by
      rw [← e12]
      exact (hinv _).measure_preimage hA1.nullMeasurableSet
    have m23 : ν {x | Real.Angle.sin x.2 < 0} = ν {x | 0 < Real.Angle.cos x.2} := by
      rw [← e23]
      exact (hinv _).measure_preimage hA2.nullMeasurableSet
    have m34 : ν {x | Real.Angle.cos x.2 < 0} = ν {x | Real.Angle.sin x.2 < 0} := by
      rw [← e34]
      exact (hinv _).measure_preimage hA3.nullMeasurableSet
    have hcover : (Set.univ : Set ((ℝ → Bool) × AddCircle (2 * Real.pi))) ⊆
        (({x | 0 < Real.Angle.sin x.2} ∪ {x | 0 < Real.Angle.cos x.2}) ∪ {x | Real.Angle.sin x.2 < 0}) ∪
          {x | Real.Angle.cos x.2 < 0} := by
      intro x _
      by_contra hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hx
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      have h5 := Real.Angle.cos_sq_add_sin_sq x.2
      rw [le_antisymm h1 h3, le_antisymm h2 h4] at h5
      norm_num at h5
    have h4 : (1 : ENNReal) ≤ ν {x | 0 < Real.Angle.sin x.2} + ν {x | 0 < Real.Angle.sin x.2} +
        ν {x | 0 < Real.Angle.sin x.2} + ν {x | 0 < Real.Angle.sin x.2} := by
      calc (1 : ENNReal) = ν Set.univ := measure_univ.symm
        _ ≤ ν ((({x | 0 < Real.Angle.sin x.2} ∪ {x | 0 < Real.Angle.cos x.2}) ∪
              {x | Real.Angle.sin x.2 < 0}) ∪ {x | Real.Angle.cos x.2 < 0}) := measure_mono hcover
        _ ≤ ν (({x | 0 < Real.Angle.sin x.2} ∪ {x | 0 < Real.Angle.cos x.2}) ∪
              {x | Real.Angle.sin x.2 < 0}) + ν {x | Real.Angle.cos x.2 < 0} := measure_union_le _ _
        _ ≤ ν ({x | 0 < Real.Angle.sin x.2} ∪ {x | 0 < Real.Angle.cos x.2}) +
              ν {x | Real.Angle.sin x.2 < 0} + ν {x | Real.Angle.cos x.2 < 0} := by
          gcongr
          exact measure_union_le _ _
        _ ≤ ν {x | 0 < Real.Angle.sin x.2} + ν {x | 0 < Real.Angle.cos x.2} +
              ν {x | Real.Angle.sin x.2 < 0} + ν {x | Real.Angle.cos x.2 < 0} := by
          gcongr
          exact measure_union_le _ _
        _ = _ := by rw [m34, m23, m12]
    have h2 : ν {x | 0 < Real.Angle.sin x.2} + ν {x | 0 < Real.Angle.sin x.2} ≤ 1 := by
      have hd : Disjoint {x : (ℝ → Bool) × AddCircle (2 * Real.pi) | 0 < Real.Angle.sin x.2}
          {x | Real.Angle.sin x.2 < 0} := Set.disjoint_left.mpr
        fun x (h1 : 0 < Real.Angle.sin x.2) (h3 : Real.Angle.sin x.2 < 0) => lt_asymm h1 h3
      calc ν {x | 0 < Real.Angle.sin x.2} + ν {x | 0 < Real.Angle.sin x.2}
          = ν {x | 0 < Real.Angle.sin x.2} + ν {x | Real.Angle.sin x.2 < 0} := by rw [m23, m12]
        _ = ν ({x | 0 < Real.Angle.sin x.2} ∪ {x | Real.Angle.sin x.2 < 0}) := (measure_union hd hA3).symm
        _ ≤ 1 := prob_le_one
    have hfin : ν {x | 0 < Real.Angle.sin x.2} ≠ ⊤ := measure_ne_top ν _
    obtain ⟨c, hc⟩ : ∃ c : NNReal, ν {x | 0 < Real.Angle.sin x.2} = c :=
      ⟨_, (ENNReal.coe_toNNReal hfin).symm⟩
    rw [hc] at h4 h2
    have h4' : (1 : ℝ) ≤ c + c + c + c := by exact_mod_cast h4
    have h2' : (c : ℝ) + c ≤ 1 := by exact_mod_cast h2
    have hr : ν.real {x | 0 < Real.Angle.sin x.2} = c := by
      rw [measureReal_def, hc, ENNReal.coe_toReal]
    have hlim := hmix {x | 0 < Real.Angle.sin x.2} {x | 0 < Real.Angle.sin x.2} hA1 hA1
    have hsin0 : ∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      intro k
      have h := Real.sin_sq_add_cos_sq ((k : ℝ) * (2 * Real.pi))
      rw [Real.cos_nat_mul_two_pi, one_pow] at h
      exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have eret : ∀ k : ℕ, T ((k : ℝ) * (2 * Real.pi)) ⁻¹' {x | 0 < Real.Angle.sin x.2} =
        {x | 0 < Real.Angle.sin x.2} := by
      intro k
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hT, hsA, Real.cos_nat_mul_two_pi, hsin0, mul_one,
        mul_zero, add_zero]
    have htend : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const Real.two_pi_pos tendsto_natCast_atTop_atTop
    have hseq : Tendsto (fun _ : ℕ => ν.real {x | 0 < Real.Angle.sin x.2}) atTop
        (𝓝 (ν.real {x | 0 < Real.Angle.sin x.2} * ν.real {x | 0 < Real.Angle.sin x.2})) := by
      refine (hlim.comp htend).congr fun k => ?_
      simp only [Function.comp_apply, eret, Set.inter_self]
    have heq := tendsto_nhds_unique tendsto_const_nhds hseq
    rw [hr] at heq
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sub_nonneg.mpr h4')]
  refine ⟨(ℝ → Bool) × AddCircle (2 * Real.pi), inferInstance, P.prod m, T, inferInstance,
    ⟨?_, ?_, hpres⟩, ⟨fun x => x.1 0, (measurable_pi_apply 0).comp measurable_fst, ?_⟩, hnomix, ?_⟩
  · funext x
    rw [hT]
    exact Prod.ext (funext fun y => by simp) (by simp)
  · intro s t
    funext x
    rw [Function.comp_apply, hT, hT, hT]
    refine Prod.ext (funext fun y => ?_) ?_
    · show x.1 (y + (s + t)) = x.1 (y + s + t)
      rw [add_assoc]
    · show x.2 + ((s + t : ℝ) : AddCircle (2 * Real.pi)) =
        x.2 + (t : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi))
      rw [QuotientAddGroup.mk_add]
      abel
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hent n, mul_div_cancel_left₀ _ hn0]
  · intro S hS hSinv hS0
    refine hnomix _ ⟨?_⟩ fun t => ?_
    · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hS0 (measure_ne_top _ _)
    · have h := ((hpres t).restrict_preimage hS).smul_measure ((P.prod m) S)⁻¹
      rw [hSinv t] at h
      exact h

end OMA.MO385568

theorem OMA.solution : type_of% @OMA.S_mo_385568.main := by
  exact OMA.MO385568.main'
