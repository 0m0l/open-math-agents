import OMAReductions.R_mo_488583_R1

open OMA.S_mo_488583 MeasureTheory Filter
open scoped ENNReal Topology Pointwise

namespace MO488583_H2

/-! ## Part 1: Open simplex event and permutation symmetry -/

private def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | StrictMono u ∧ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}

private lemma isOpen_simplex (n : ℕ) : IsOpen (simplex n) := by
  have h1 : IsOpen {u : Fin n → ℝ | ∀ i j : Fin n, i < j → u i < u j} := by
    rw [show {u : Fin n → ℝ | ∀ i j : Fin n, i < j → u i < u j} =
        ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {u | u p.1.1 < u p.1.2} by
      ext u; simp [Set.mem_iInter]]
    refine isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)
  have h2 : IsOpen {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [show {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin n, (fun u : Fin n → ℝ => u i) ⁻¹' Set.Ioo (0 : ℝ) 1 by
      ext u; simp]
    refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have heq : simplex n = {u : Fin n → ℝ | ∀ i j : Fin n, i < j → u i < u j} ∩
      {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext u
    exact Iff.rfl
  rw [heq]
  exact h1.inter h2

private def inBlock (k b n : ℕ) (u : Fin n → ℝ) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin n,
    j₁.val = i₁.val + 1 → j₂.val = i₂.val + 1 →
    b ≤ i₁.val → j₁.val < b + 3 * (k + 1) →
    b ≤ i₂.val → j₂.val < b + 3 * (k + 1) →
    ¬ (j₁.val = b + k + 1 ∨ j₁.val = b + 2 * (k + 1)) →
    (j₂.val = b + k + 1 ∨ j₂.val = b + 2 * (k + 1)) →
    (k : ℝ) * (u j₁ - u i₁) < u j₂ - u i₂

private lemma isOpen_inBlock (k b n : ℕ) : IsOpen {u : Fin n → ℝ | inBlock k b n u} := by
  let P := {q : (Fin n × Fin n) × (Fin n × Fin n) //
    q.1.2.val = q.1.1.val + 1 ∧ q.2.2.val = q.2.1.val + 1 ∧
    b ≤ q.1.1.val ∧ q.1.2.val < b + 3 * (k + 1) ∧
    b ≤ q.2.1.val ∧ q.2.2.val < b + 3 * (k + 1) ∧
    ¬ (q.1.2.val = b + k + 1 ∨ q.1.2.val = b + 2 * (k + 1)) ∧
    (q.2.2.val = b + k + 1 ∨ q.2.2.val = b + 2 * (k + 1))}
  rw [show {u : Fin n → ℝ | inBlock k b n u} =
      ⋂ q : P, {u : Fin n → ℝ | (k : ℝ) * (u q.1.1.2 - u q.1.1.1) < u q.1.2.2 - u q.1.2.1} by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall, P, inBlock]
    constructor
    · intro h i₁ j₁ i₂ j₂ h1
      exact h i₁ j₁ i₂ j₂ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
        h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
    · intro h i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7 h8
      exact h i₁ j₁ i₂ j₂ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩]
  refine isOpen_iInter_of_finite fun q => isOpen_lt ?_ ?_
  · exact continuous_const.mul ((continuous_apply _).sub (continuous_apply _))
  · exact (continuous_apply _).sub (continuous_apply _)

private def Sn (n k : ℕ) : Set (Fin n → ℝ) :=
  simplex n ∩ {u | ∃ m : Fin (n / (3 * (k + 1))), inBlock k (m.val * (3 * (k + 1))) n u}

private lemma isOpen_Sn (n k : ℕ) : IsOpen (Sn n k) := by
  refine (isOpen_simplex n).inter ?_
  rw [show {u : Fin n → ℝ | ∃ m : Fin (n / (3 * (k + 1))), inBlock k (m.val * (3 * (k + 1))) n u} =
      ⋃ m : Fin (n / (3 * (k + 1))), {u | inBlock k (m.val * (3 * (k + 1))) n u} by
    ext u; simp]
  exact isOpen_iUnion fun m => isOpen_inBlock k (m.val * (3 * (k + 1))) n

private def targetEvent (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ (σ : Equiv.Perm (Fin n)) (b : ℕ) (s : ℝ),
    Monotone (x ∘ σ) ∧ b + 3 * (k + 1) ≤ n ∧ 0 < s ∧
    ∀ i j : Fin n, j.val = i.val + 1 → b ≤ i.val → j.val < b + 3 * (k + 1) →
      if j.val = b + k + 1 ∨ j.val = b + 2 * (k + 1) then
        (k : ℝ) * s < x (σ j) - x (σ i)
      else x (σ j) - x (σ i) ≤ s}

private lemma sn_subset_targetEvent {n k : ℕ} (hk : 0 < k) : Sn n k ⊆ targetEvent n k := by
  rintro u ⟨hu_simp, m, hm_block⟩
  let b := m.val * (3 * (k + 1))
  have hm_lt : m.val < n / (3 * (k + 1)) := m.isLt
  have hb_le : b + 3 * (k + 1) ≤ n := by
    have hmul : (m.val + 1) * (3 * (k + 1)) ≤ (n / (3 * (k + 1))) * (3 * (k + 1)) :=
      Nat.mul_le_mul_right _ hm_lt
    have hdiv : (n / (3 * (k + 1))) * (3 * (k + 1)) ≤ n := Nat.div_mul_le_self _ _
    dsimp [b]
    linarith
  let shortPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    p.2.val = p.1.val + 1 ∧ b ≤ p.1.val ∧ p.2.val < b + 3 * (k + 1) ∧
    ¬ (p.2.val = b + k + 1 ∨ p.2.val = b + 2 * (k + 1))
  have hp0 : (⟨b, by dsimp [b]; omega⟩, ⟨b + 1, by dsimp [b]; omega⟩) ∈ shortPairs := by
    simp only [shortPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨le_rfl, ?_, ?_⟩ <;> dsimp [b] <;> omega
  have hne : shortPairs.Nonempty := ⟨_, hp0⟩
  let s : ℝ := shortPairs.sup' hne fun p => u p.2 - u p.1
  have hs_pos : 0 < s := by
    have hle : u ⟨b + 1, by dsimp [b]; omega⟩ - u ⟨b, by dsimp [b]; omega⟩ ≤ s :=
      Finset.le_sup' (fun p : Fin n × Fin n => u p.2 - u p.1) hp0
    have hlt : u ⟨b, by dsimp [b]; omega⟩ < u ⟨b + 1, by dsimp [b]; omega⟩ :=
      hu_simp.1 (by simp [Fin.lt_def])
    linarith
  refine ⟨1, b, s, hu_simp.1.monotone, hb_le, hs_pos, ?_⟩
  intro i j hij hbi hjb
  simp only [Equiv.Perm.coe_one, id_eq]
  split_ifs with hlong
  · obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.exists_mem_eq_sup' hne (fun p : Fin n × Fin n => u p.2 - u p.1)
    dsimp only [s]
    rw [hp0_eq]
    have hp0' := (Finset.mem_filter.mp hp0_mem).2
    exact hm_block p0.1 p0.2 i j hp0'.1 hij hp0'.2.1 hp0'.2.2.1 hbi hjb hp0'.2.2.2 hlong
  · dsimp only [s]
    exact Finset.le_sup' (f := fun p : Fin n × Fin n => u p.2 - u p.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij, hbi, hjb, hlong⟩)

private lemma strictMono_perm_eq_one {n : ℕ} (π : Equiv.Perm (Fin n)) (h : StrictMono π) : π = 1 := by
  have hmain : ∀ m : ℕ, ∀ hm : m < n, (π ⟨m, hm⟩).val = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      have hval : ∀ j : Fin n, j.val < m → (π j).val = j.val := fun j hj => ih j.val hj j.isLt
      have hge : m ≤ (π i).val := by
        by_contra hlt_i
        have hlt_m : (π i).val < m := by omega
        have h1 : (π (π i)).val = (π i).val := hval (π i) hlt_m
        have h2 : π (π i) = π i := Fin.ext h1
        have h3 : π i = i := π.injective h2
        have h4 : (π i).val = i.val := congrArg Fin.val h3
        have him : i.val = m := rfl
        omega
      have hle : (π i).val ≤ m := by
        by_contra hgt_i
        let k : Fin n := π.symm i
        have hpi : π k = i := π.apply_symm_apply i
        have hk_lt : ¬ k.val < m := by
          intro hk
          have := hval k hk
          rw [hpi] at this
          have him : i.val = m := rfl
          omega
        have hik : i < k := by
          change i.val < k.val
          rcases lt_trichotomy i.val k.val with h1 | h1 | h1
          · exact h1
          · have : i = k := Fin.ext h1
            rw [← this] at hpi
            have h4 : (π i).val = i.val := congrArg Fin.val hpi
            have him : i.val = m := rfl
            omega
          · exact absurd h1 hk_lt
        have hlt_k : π i < π k := h hik
        rw [hpi] at hlt_k
        have him : i.val = m := rfl
        exact absurd (show (π i).val < i.val from hlt_k) (by omega)
      exact le_antisymm hle hge
  ext i
  exact hmain i.val i.isLt

private lemma perm_simplex_disjoint {n : ℕ} {x : Fin n → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : x ∘ σ₁ ∈ simplex n) (h₂ : x ∘ σ₂ ∈ simplex n) : σ₁ = σ₂ := by
  let π := σ₂.symm * σ₁
  have hmono : StrictMono π := by
    intro i j hij
    have hA : x (σ₁ i) < x (σ₁ j) := h₁.1 hij
    by_contra hle
    have hle' : π j ≤ π i := not_lt.mp hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact absurd (π.injective heq) hij.ne'
    · have hB : x (σ₂ (π j)) < x (σ₂ (π i)) := h₂.1 hlt
      simp only [π, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at hB
      linarith
  have h1 : π = 1 := strictMono_perm_eq_one π hmono
  calc σ₁ = σ₂ * (σ₂.symm * σ₁) := by ext i; simp [Equiv.Perm.mul_apply]
    _ = σ₂ * π := rfl
    _ = σ₂ * 1 := by rw [h1]
    _ = σ₂ := mul_one σ₂

private lemma factorial_mul_volume_Sn_le (n k : ℕ) (hk : 0 < k) :
    (n.factorial : ℝ≥0∞) * volume (Sn n k) ≤ unitSamples n (targetEvent n k) := by
  let e (τ : Equiv.Perm (Fin n)) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ.symm
  let P (τ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) := (e τ) ⁻¹' Sn n k
  have hcoe : ∀ τ x, (e τ) x = x ∘ τ := by
    intro τ x
    ext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hP_sub : ∀ τ, P τ ⊆ targetEvent n k := by
    intro τ x hx
    have hx' : x ∘ τ ∈ Sn n k := by
      change (e τ) x ∈ Sn n k at hx
      rw [hcoe] at hx
      exact hx
    obtain ⟨σ, b, s, hm, hb, hs, hgap⟩ := sn_subset_targetEvent hk hx'
    refine ⟨τ * σ, b, s, ?_, hb, hs, ?_⟩
    · simpa [Function.comp_def, Equiv.Perm.coe_mul] using hm
    · intro i j hij hbi hjb
      simpa [Function.comp_def, Equiv.Perm.coe_mul] using hgap i j hij hbi hjb
  have hP_meas : ∀ τ, MeasurableSet (P τ) := fun τ =>
    (isOpen_Sn n k).measurableSet.preimage (e τ).measurable
  have hP_disj : Pairwise (fun τ₁ τ₂ => Disjoint (P τ₁) (P τ₂)) := by
    intro τ₁ τ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h₁ : x ∘ τ₁ ∈ simplex n := by
      change (e τ₁) x ∈ Sn n k at hx₁
      rw [hcoe] at hx₁
      exact hx₁.1
    have h₂ : x ∘ τ₂ ∈ simplex n := by
      change (e τ₂) x ∈ Sn n k at hx₂
      rw [hcoe] at hx₂
      exact hx₂.1
    exact hne (perm_simplex_disjoint h₁ h₂)
  have hmp : ∀ τ, unitSamples n (P τ) = unitSamples n (Sn n k) := by
    intro τ
    have hpres := measurePreserving_piCongrLeft
      (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1)) τ.symm
    exact hpres.measure_preimage (isOpen_Sn n k).measurableSet.nullMeasurableSet
  have hSn_icc : Sn n k ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    intro u hu i _
    exact Set.Ioo_subset_Icc_self (hu.1.2 i)
  have hSn_vol : unitSamples n (Sn n k) = volume (Sn n k) := by
    unfold unitSamples
    rw [← Measure.restrict_pi_pi, Measure.restrict_apply (isOpen_Sn n k).measurableSet,
      Set.inter_eq_left.mpr hSn_icc]
    rfl
  have hunion : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), P τ) ⊆ targetEvent n k := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx
    obtain ⟨τ, hτ⟩ := hx
    exact hP_sub τ hτ
  calc (n.factorial : ℝ≥0∞) * volume (Sn n k)
      = ∑ _τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), unitSamples n (Sn n k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hSn_vol]
    _ = ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), unitSamples n (P τ) := by
          refine Finset.sum_congr rfl fun τ _ => (hmp τ).symm
    _ = unitSamples n (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), P τ) := by
          rw [measure_biUnion_finset (fun τ₁ _ τ₂ _ h => hP_disj h) (fun τ _ => hP_meas τ)]
    _ ≤ unitSamples n (targetEvent n k) := measure_mono hunion

/-! ## Part 2: Exponential(1) measure and product density -/

private noncomputable def expDensity (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (Real.exp (-t)) else 0

private lemma measurable_expDensity : Measurable expDensity :=
  Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable)
    measurable_const

private noncomputable def expMeasure : Measure ℝ :=
  volume.withDensity expDensity

private lemma lintegral_expDensity_Ioi {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi a, expDensity t ∂volume = ENNReal.ofReal (Real.exp (-a)) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi a) := by
    have h0 := Real.GammaIntegral_convergent (s := (1 : ℝ)) zero_lt_one
    simp only [sub_self, Real.rpow_zero, mul_one] at h0
    exact h0.mono_set (Set.Ioi_subset_Ioi ha)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
    intro t _
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hd2 := hd.fun_neg
    simpa using hd2
  have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  have heq_real : ∫ t in Set.Ioi a, Real.exp (-t) = Real.exp (-a) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    linarith
  rw [← heq_real, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => (Real.exp_pos (-t)).le)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := lt_of_le_of_lt ha ht
  simp [expDensity, htpos]

private lemma expMeasure_Ioi {a : ℝ} (ha : 0 ≤ a) :
    expMeasure (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [expMeasure, withDensity_apply _ measurableSet_Ioi, lintegral_expDensity_Ioi ha]

private lemma expMeasure_univ : expMeasure Set.univ = 1 := by
  rw [expMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit : ∫⁻ t, expDensity t ∂volume = ∫⁻ t in Set.Ioi (0 : ℝ), expDensity t ∂volume := by
    rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl)]
    have h0 : ∫⁻ t in Set.Iic (0 : ℝ), expDensity t ∂volume = 0 := by
      rw [setLIntegral_eq_zero_iff measurableSet_Iic measurable_expDensity]
      filter_upwards with t ht
      simp [expDensity, not_lt.mpr (Set.mem_Iic.mp ht)]
    rw [h0, zero_add]
  rw [hsplit, lintegral_expDensity_Ioi le_rfl]
  simp

private instance : IsProbabilityMeasure expMeasure := ⟨expMeasure_univ⟩

private lemma expMeasure_Ioc_zero_one :
    expMeasure (Set.Ioc 0 1) = ENNReal.ofReal (1 - Real.exp (-1)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
  have hm := measure_union (μ := expMeasure) hdisj measurableSet_Ioi
  rw [← hunion, expMeasure_Ioi le_rfl, expMeasure_Ioi zero_le_one] at hm
  have hle : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h1 : ENNReal.ofReal (Real.exp (-0)) =
      ENNReal.ofReal (1 - Real.exp (-1)) + ENNReal.ofReal (Real.exp (-1)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (Real.exp_pos _).le]
    simp
  have hfin : ENNReal.ofReal (Real.exp (-1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact WithTop.add_right_cancel hfin (hm.symm.trans h1)

private lemma setLIntegral_prod_expDensity (m : ℕ) (s : Fin m → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ y in Set.univ.pi s, (∏ i : Fin m, expDensity (y i)) ∂volume =
      ∏ i : Fin m, expMeasure (s i) := by
  induction m with
  | zero =>
    have hle : (Set.univ.pi s : Set (Fin 0 → ℝ)) = Set.univ := by ext y; simp
    rw [hle, setLIntegral_univ]
    simp only [Fin.prod_univ_zero, lintegral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
        volume_pi_pi]
      simp
    simp [hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hpre : e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)) = Set.univ.pi s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro ⟨h0, ht⟩ i
        refine Fin.cases h0 (fun j => ht j) i
      · intro h
        exact ⟨h 0, fun j => h j.succ⟩
    have hmeas_prod : MeasurableSet (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)) :=
      (hs 0).prod (MeasurableSet.univ_pi fun i => hs i.succ)
    have hfun : (fun y : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), expDensity (y i)) =
        (fun p : ℝ × (Fin m → ℝ) => expDensity p.1 * ∏ i : Fin m, expDensity (p.2 i)) ∘ e := by
      ext y
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
      rw [Fin.prod_univ_succ]
      rfl
    have hmeas_g : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)).indicator
          (fun p => expDensity p.1 * ∏ i : Fin m, expDensity (p.2 i)) p) := by
      refine Measurable.indicator ?_ hmeas_prod
      exact (measurable_expDensity.comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun i _ =>
          measurable_expDensity.comp ((measurable_pi_apply i).comp measurable_snd))
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.univ.pi s).indicator (fun y => ∏ i : Fin (m + 1), expDensity (y i)) =
        ((s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)).indicator
          (fun p : ℝ × (Fin m → ℝ) => expDensity p.1 * ∏ i : Fin m, expDensity (p.2 i))) ∘ e := by
      ext y
      rw [Function.comp_apply, ← hpre]
      by_cases hy : e y ∈ s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)
      · have h1 : y ∈ e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)) := hy
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem hy]
        have := congrFun hfun y
        simpa using this
      · have h1 : y ∉ e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)) := hy
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hy]
    rw [hind]
    simp_rw [Function.comp_apply]
    rw [he.lintegral_comp hmeas_g, lintegral_prod _ hmeas_g.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : Fin m → ℝ,
          (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)).indicator
            (fun p : ℝ × (Fin m → ℝ) => expDensity p.1 * ∏ i : Fin m, expDensity (p.2 i)) (x, y) ∂volume =
          (s 0).indicator expDensity x * ∏ i : Fin m, expMeasure (s i.succ) := by
      intro x
      by_cases hx : x ∈ s 0
      · rw [Set.indicator_of_mem hx]
        have hcongr : (fun y : Fin m → ℝ =>
            (s 0 ×ˢ Set.univ.pi (fun i : Fin m => s i.succ)).indicator
              (fun p : ℝ × (Fin m → ℝ) => expDensity p.1 * ∏ i : Fin m, expDensity (p.2 i)) (x, y)) =
            (Set.univ.pi (fun i : Fin m => s i.succ)).indicator
              (fun y => expDensity x * ∏ i : Fin m, expDensity (y i)) := by
          ext y
          by_cases hy : y ∈ Set.univ.pi (fun i : Fin m => s i.succ)
          · simp [Set.mem_prod, hx, hy]
          · simp [Set.mem_prod, hx, hy]
        have hmeas_tail : Measurable (fun y : Fin m → ℝ => ∏ i : Fin m, expDensity (y i)) :=
          Finset.measurable_prod Finset.univ fun i _ => measurable_expDensity.comp (measurable_pi_apply i)
        rw [hcongr]
        change ∫⁻ y : Fin m → ℝ, (Set.univ.pi fun i : Fin m => s i.succ).indicator
          (fun y => expDensity x * ∏ i : Fin m, expDensity (y i)) y ∂volume =
          expDensity x * ∏ i : Fin m, expMeasure (s i.succ)
        rw [lintegral_indicator (MeasurableSet.univ_pi fun i : Fin m => hs i.succ),
          lintegral_const_mul (expDensity x) hmeas_tail,
          ih (fun i : Fin m => s i.succ) (fun i : Fin m => hs i.succ)]
      · rw [Set.indicator_of_notMem hx, zero_mul]
        simp [Set.mem_prod, hx]
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((measurable_expDensity).indicator (hs 0)),
      lintegral_indicator (hs 0), ← withDensity_apply _ (hs 0)]
    change expMeasure (s 0) * ∏ i : Fin m, expMeasure (s i.succ) = ∏ i : Fin (m + 1), expMeasure (s i)
    rw [Fin.prod_univ_succ]

private lemma pi_expMeasure_eq_withDensity (m : ℕ) :
    Measure.pi (fun _ : Fin m => expMeasure) =
      volume.withDensity (fun y : Fin m → ℝ => ∏ i : Fin m, expDensity (y i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), setLIntegral_prod_expDensity m s hs]

/-! ## Part 3: Independent block event lower bound under `ν` -/

private def blockSet (k b r : ℕ) : Set ℝ :=
  if b + 1 ≤ r ∧ r < b + 3 * (k + 1) then
    if r = b + k + 1 ∨ r = b + 2 * (k + 1) then Set.Ioi (k : ℝ) else Set.Ioc 0 1
  else Set.univ

private lemma measurableSet_blockSet (k b r : ℕ) : MeasurableSet (blockSet k b r) := by
  unfold blockSet
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc
  · exact MeasurableSet.univ

private def blockRect (n k b : ℕ) : Set (Fin (n + 1) → ℝ) :=
  Set.univ.pi fun r : Fin (n + 1) => blockSet k b r.val

private lemma measurableSet_blockRect (n k b : ℕ) : MeasurableSet (blockRect n k b) :=
  MeasurableSet.univ_pi fun r => measurableSet_blockSet k b r.val

private lemma nu_blockRect {n k m : ℕ} (hk : 0 < k) (hm : (m + 1) * (3 * (k + 1)) ≤ n) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure) (blockRect n k (m * (3 * (k + 1)))) =
      ENNReal.ofReal (blockProbability k) := by
  let b := m * (3 * (k + 1))
  let f : Fin (n + 1) → ℝ≥0∞ := fun r => expMeasure (blockSet k b r.val)
  rw [blockRect, Measure.pi_pi]
  change ∏ r : Fin (n + 1), f r = ENNReal.ofReal (blockProbability k)
  let S_long : Finset (Fin (n + 1)) := Finset.univ.filter fun r =>
    (b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1)) ∧ (r.val = b + k + 1 ∨ r.val = b + 2 * (k + 1))
  let S_short : Finset (Fin (n + 1)) := Finset.univ.filter fun r =>
    (b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1)) ∧ ¬ (r.val = b + k + 1 ∨ r.val = b + 2 * (k + 1))
  let S_rest : Finset (Fin (n + 1)) := Finset.univ.filter fun r =>
    ¬ (b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1))
  have hS_long_eq : S_long = {⟨b + k + 1, by dsimp [b]; nlinarith⟩, ⟨b + 2 * (k + 1), by dsimp [b]; nlinarith⟩} := by
    ext r
    simp only [S_long, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨_, h | h⟩ <;> [left; right] <;> exact h
    · rintro (h | h) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hlong_card : S_long.card = 2 := by
    rw [hS_long_eq, Finset.card_pair]
    simp only [Fin.ext_iff, ne_eq]
    omega
  have hband_card : (Finset.univ.filter fun r : Fin (n + 1) =>
      b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1)).card = 3 * (k + 1) - 1 := by
    let g : Fin (3 * (k + 1) - 1) → Fin (n + 1) := fun j =>
      ⟨b + 1 + j.val, by have hjlt : j.val + 1 < 3 * (k + 1) := by omega
                         dsimp [b]; nlinarith⟩
    have hg_inj : Function.Injective g := fun a c h => Fin.ext (by simp [g, Fin.ext_iff] at h; omega)
    have h_eq : Finset.univ.filter (fun r : Fin (n + 1) => b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1)) =
        Finset.univ.image g := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, g]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨r.val - (b + 1), by omega⟩, by dsimp [b]; omega⟩
      · rintro ⟨j, hj⟩
        have hjlt := j.isLt
        omega
    rw [h_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hshort_card : S_short.card = 3 * k := by
    have hsplit : Finset.univ.filter (fun r : Fin (n + 1) => b + 1 ≤ r.val ∧ r.val < b + 3 * (k + 1)) =
        S_long ∪ S_short := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_long, S_short]
      tauto
    have hdisj : Disjoint S_long S_short := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hlong_card] at hband_card
    omega
  have hpart : (∏ r : Fin (n + 1), f r) =
      (∏ r ∈ S_long, f r) * (∏ r ∈ S_short, f r) * (∏ r ∈ S_rest, f r) := by
    have hu1 : Finset.univ = (S_long ∪ S_short) ∪ S_rest := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S_long, S_short, S_rest]
      tauto
    have hd1 : Disjoint S_long S_short := by
      rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hd2 : Disjoint (S_long ∪ S_short) S_rest := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
    calc (∏ r : Fin (n + 1), f r)
        = ∏ r ∈ (S_long ∪ S_short) ∪ S_rest, f r := by rw [← hu1]
      _ = (∏ r ∈ S_long, f r) * (∏ r ∈ S_short, f r) * (∏ r ∈ S_rest, f r) := by
          rw [Finset.prod_union hd2, Finset.prod_union hd1]
  have hprod_long : ∏ r ∈ S_long, f r = ENNReal.ofReal (Real.exp (-(2 * (k : ℝ)))) := by
    have hcongr : ∏ r ∈ S_long, f r = ∏ _r ∈ S_long, ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr' := (Finset.mem_filter.mp hr).2
      dsimp only [f, blockSet]
      rw [if_pos hr'.1, if_pos hr'.2, expMeasure_Ioi (Nat.cast_nonneg k)]
    rw [hcongr, Finset.prod_const, hlong_card, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    ring_nf
  have hprod_short : ∏ r ∈ S_short, f r = ENNReal.ofReal ((1 - Real.exp (-1)) ^ (3 * k)) := by
    have hcongr : ∏ r ∈ S_short, f r = ∏ _r ∈ S_short, ENNReal.ofReal (1 - Real.exp (-1)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr' := (Finset.mem_filter.mp hr).2
      dsimp only [f, blockSet]
      rw [if_pos hr'.1, if_neg hr'.2, expMeasure_Ioc_zero_one]
    have hnn : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    rw [hcongr, Finset.prod_const, hshort_card, ← ENNReal.ofReal_pow hnn]
  have hprod_rest : ∏ r ∈ S_rest, f r = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hr' := (Finset.mem_filter.mp hr).2
    dsimp only [f, blockSet]
    rw [if_neg hr', expMeasure_univ]
  rw [hpart, hprod_long, hprod_short, hprod_rest, mul_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, blockProbability, mul_comm]

private lemma nu_compl_inter_blocks {n k : ℕ} (hk : 0 < k) (r : ℕ)
    (hr : r ≤ n / (3 * (k + 1))) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure)
      (⋂ m : Fin r, (blockRect n k (m.val * (3 * (k + 1))))ᶜ) =
      (ENNReal.ofReal (1 - blockProbability k)) ^ r := by
  let ν := Measure.pi (fun _ : Fin (n + 1) => expMeasure)
  have hb_nonneg : 0 ≤ blockProbability k := by
    unfold blockProbability
    have h1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
  have hb_le_one : blockProbability k ≤ 1 := by
    unfold blockProbability
    apply mul_le_one₀
    · exact pow_le_one₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (by linarith [Real.exp_pos (-1)])
    · exact (Real.exp_pos _).le
    · exact Real.exp_le_one_iff.mpr (by norm_num)
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hr_le : r ≤ n / (3 * (k + 1)) := Nat.le_of_succ_le hr
    have hr_bound : (r + 1) * (3 * (k + 1)) ≤ n := by
      have := Nat.mul_le_mul_right (3 * (k + 1)) hr
      exact this.trans (Nat.div_mul_le_self _ _)
    let p : Fin (n + 1) → Prop := fun j => j.val < r * (3 * (k + 1))
    let μ₁ := Measure.pi fun _ : {j : Fin (n + 1) // p j} => expMeasure
    let μ₂ := Measure.pi fun _ : {j : Fin (n + 1) // ¬ p j} => expMeasure
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) p
    have he : MeasurePreserving e ν (μ₁.prod μ₂) :=
      measurePreserving_piEquivPiSubtypeProd (fun _ => expMeasure) p
    let A₁ : Set ({j : Fin (n + 1) // p j} → ℝ) :=
      {y | ∀ m : Fin r, ∃ j : {j : Fin (n + 1) // p j}, y j ∉ blockSet k (m.val * (3 * (k + 1))) j.1.val}
    let A₂ : Set ({j : Fin (n + 1) // ¬ p j} → ℝ) :=
      {y | ∃ j : {j : Fin (n + 1) // ¬ p j}, y j ∉ blockSet k (r * (3 * (k + 1))) j.1.val}
    have hA₁_meas : MeasurableSet A₁ := by
      rw [show A₁ = ⋂ m : Fin r, ⋃ j : {j : Fin (n + 1) // p j},
          (fun y : {j : Fin (n + 1) // p j} → ℝ => y j) ⁻¹'
            (blockSet k (m.val * (3 * (k + 1))) j.1.val)ᶜ by
        ext y; simp [A₁]]
      refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j => ?_
      exact (measurableSet_blockSet _ _ _).compl.preimage (measurable_pi_apply j)
    have hA₂_meas : MeasurableSet A₂ := by
      rw [show A₂ = ⋃ j : {j : Fin (n + 1) // ¬ p j},
          (fun y : {j : Fin (n + 1) // ¬ p j} → ℝ => y j) ⁻¹'
            (blockSet k (r * (3 * (k + 1))) j.1.val)ᶜ by
        ext y; simp [A₂]]
      refine MeasurableSet.iUnion fun j => ?_
      exact (measurableSet_blockSet _ _ _).compl.preimage (measurable_pi_apply j)
    let E_prev := ⋂ m : Fin r, (blockRect n k (m.val * (3 * (k + 1))))ᶜ
    let E_last := (blockRect n k (r * (3 * (k + 1))))ᶜ
    have hE_eq : (⋂ m : Fin (r + 1), (blockRect n k (m.val * (3 * (k + 1))))ᶜ) = E_prev ∩ E_last := by
      ext y
      simp only [Set.mem_iInter, Set.mem_inter_iff, E_prev, E_last]
      constructor
      · intro h
        exact ⟨fun m => h m.castSucc, h (Fin.last r)⟩
      · rintro ⟨h1, h2⟩ m
        cases m using Fin.lastCases with
        | last => exact h2
        | cast m => exact h1 m
    have hpre₁ : e ⁻¹' (A₁ ×ˢ Set.univ) = E_prev := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A₁, E_prev,
        Set.mem_iInter, Set.mem_compl_iff, blockRect, Set.mem_univ_pi, not_forall]
      constructor
      · intro h m
        obtain ⟨j, hj⟩ := h m
        exact ⟨j.1, hj⟩
      · intro h m
        obtain ⟨j, hj⟩ := h m
        have hj_p : p j := by
          by_contra hnp
          have hnp' : r * (3 * (k + 1)) ≤ j.val := not_lt.mp hnp
          have hm_lt : m.val + 1 ≤ r := m.isLt
          have hlt_bnd : m.val * (3 * (k + 1)) + 3 * (k + 1) ≤ r * (3 * (k + 1)) := by
            have := Nat.mul_le_mul_right (3 * (k + 1)) hm_lt
            linarith
          have hnot : ¬ (m.val * (3 * (k + 1)) + 1 ≤ j.val ∧
              j.val < m.val * (3 * (k + 1)) + 3 * (k + 1)) := by omega
          apply hj
          simp only [blockSet, hnot, if_false, Set.mem_univ]
        exact ⟨⟨j, hj_p⟩, hj⟩
    have hpre₂ : e ⁻¹' (Set.univ ×ˢ A₂) = E_last := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, A₂, E_last,
        Set.mem_compl_iff, blockRect, Set.mem_univ_pi, not_forall]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j.1, hj⟩
      · rintro ⟨j, hj⟩
        have hj_np : ¬ p j := by
          intro hp
          have hp' : j.val < r * (3 * (k + 1)) := hp
          have hnot : ¬ (r * (3 * (k + 1)) + 1 ≤ j.val ∧
              j.val < r * (3 * (k + 1)) + 3 * (k + 1)) := by omega
          apply hj
          simp only [blockSet, hnot, if_false, Set.mem_univ]
        exact ⟨⟨j, hj_np⟩, hj⟩
    have hpre₁₂ : e ⁻¹' (A₁ ×ˢ A₂) = E_prev ∩ E_last := by
      have hprod : A₁ ×ˢ A₂ = (A₁ ×ˢ Set.univ) ∩ (Set.univ ×ˢ A₂) := by
        rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
      rw [hprod, Set.preimage_inter, hpre₁, hpre₂]
    have hμ₁ : μ₁ A₁ = (ENNReal.ofReal (1 - blockProbability k)) ^ r := by
      have hm1 := he.measure_preimage (hA₁_meas.prod MeasurableSet.univ).nullMeasurableSet
      rw [hpre₁, Measure.prod_prod, measure_univ, mul_one] at hm1
      rw [← hm1]
      exact ih hr_le
    have hμ₂ : μ₂ A₂ = ENNReal.ofReal (1 - blockProbability k) := by
      have hm2 := he.measure_preimage (MeasurableSet.univ.prod hA₂_meas).nullMeasurableSet
      rw [hpre₂, Measure.prod_prod, measure_univ, one_mul] at hm2
      rw [← hm2]
      dsimp [E_last]
      rw [prob_compl_eq_one_sub (measurableSet_blockRect n k _), nu_blockRect hk hr_bound]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hb_nonneg]
    have hm12 := he.measure_preimage (hA₁_meas.prod hA₂_meas).nullMeasurableSet
    rw [hE_eq, ← hpre₁₂, hm12, Measure.prod_prod, hμ₁, hμ₂, pow_succ]

/-! ## Part 4: Linear change of variables and Gamma integral -/

private noncomputable def diffEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun z i := if h : i.val = 0 then z i else z i - z ⟨i.val - 1, by omega⟩
  invFun y i := ∑ j : Fin (n + 1), if j.val ≤ i.val then y j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv z := by
    ext i
    have hind : ∀ m : ℕ, ∀ hm : m < n + 1,
        (∑ j : Fin (n + 1), if j.val ≤ m then
          (if h : j.val = 0 then z j else z j - z ⟨j.val - 1, by omega⟩) else 0) = z ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
        have hite : ∀ j : Fin (n + 1),
            (if j.val ≤ 0 then (if h : j.val = 0 then z j else z j - z ⟨j.val - 1, by omega⟩) else 0) =
            if j = 0 then z 0 else 0 := by
          intro j
          by_cases hji : j = 0
          · subst hji; simp
          · have hj0 : j.val ≠ 0 := fun h => hji (Fin.ext h)
            have : ¬ j.val ≤ 0 := by omega
            simp [this, hji]
        simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
      | succ m ih =>
        intro hm
        have hm' : m < n + 1 := by omega
        have hite : ∀ j : Fin (n + 1),
            (if j.val ≤ m + 1 then (if h : j.val = 0 then z j else z j - z ⟨j.val - 1, by omega⟩) else 0) =
            (if j.val ≤ m then (if h : j.val = 0 then z j else z j - z ⟨j.val - 1, by omega⟩) else 0) +
            (if j = ⟨m + 1, hm⟩ then z ⟨m + 1, hm⟩ - z ⟨m, hm'⟩ else 0) := by
          intro j
          by_cases hji : j = ⟨m + 1, hm⟩
          · subst hji
            simp [show ¬ m + 1 ≤ m by omega]
          · have hle : j.val ≤ m + 1 ↔ j.val ≤ m := by
              constructor <;> intro h
              · have : j.val ≠ m + 1 := fun h0 => hji (Fin.ext h0)
                omega
              · omega
            by_cases h : j.val ≤ m
            · simp [h, hle.mpr h, hji]
            · simp [h, mt hle.mp h, hji]
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [ih hm']
        ring
    exact hind i.val i.isLt
  right_inv y := by
    ext i
    by_cases hi : i.val = 0
    · dsimp only
      rw [dif_pos hi]
      have hite : ∀ j : Fin (n + 1), (if j.val ≤ i.val then y j else 0) = if j = i then y i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have : ¬ j.val ≤ i.val := by intro hle; exact hji (Fin.ext (by omega))
          simp [this, hji]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp only [hi, dite_false]
      have hite : ∀ j : Fin (n + 1),
          (if j.val ≤ i.val then y j else 0) - (if j.val ≤ (⟨i.val - 1, by omega⟩ : Fin (n + 1)).val then y j else 0) =
          if j = i then y i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hnot : ¬ j.val ≤ j.val - 1 := by omega
          change (if j.val ≤ j.val then y j else 0) - (if j.val ≤ j.val - 1 then y j else 0) =
            if j = j then y j else 0
          rw [if_pos le_rfl, if_neg hnot, if_pos rfl, sub_zero]
        · have hj_ne : j.val ≠ i.val := fun h0 => hji (Fin.ext h0)
          have hle : j.val ≤ i.val ↔ j.val ≤ (⟨i.val - 1, by omega⟩ : Fin (n + 1)).val := by
            change j.val ≤ i.val ↔ j.val ≤ i.val - 1
            constructor <;> intro h <;> omega
          by_cases h : j.val ≤ i.val
          · simp [h, hle.mp h, hji]
          · simp [h, mt hle.mpr h, hji]
      simp_rw [← Finset.sum_sub_distrib, hite, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma det_diffEquiv (n : ℕ) :
    LinearMap.det (diffEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = 1 := by
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := (diffEquiv n).toLinearMap
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := LinearMap.toMatrix' L
  rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose A]
  have htri : A.transpose.BlockTriangular id := by
    intro i j hij
    change A j i = 0
    simp only [A, LinearMap.toMatrix'_apply, L, diffEquiv, LinearMap.coe_mk, AddHom.coe_mk]
    have hij_val : j.val < i.val := hij
    by_cases hj : j.val = 0
    · simp only [hj, dite_true]
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) (by intro h; subst h; omega) (1 : ℝ)
    · simp only [hj, dite_false]
      have hne1 : j ≠ i := by intro h; subst h; omega
      have hne2 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
        intro h; simp [Fin.ext_iff] at h; omega
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, sub_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  change A i i = 1
  simp only [A, LinearMap.toMatrix'_apply, L, diffEquiv, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi, dite_false]
    have hne2 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
      intro h; simp [Fin.ext_iff] at h; omega
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne2, sub_zero]

private lemma measurePreserving_diffEquiv (n : ℕ) :
    MeasurePreserving (diffEquiv n) volume volume := by
  have hcont : Continuous (diffEquiv n) := (diffEquiv n).toLinearMap.continuous_of_finiteDimensional
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs]
  have hpre := Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin (n + 1) → ℝ)) (diffEquiv n) s
  have hdet_symm : LinearMap.det ((diffEquiv n).symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = 1 := by
    have h := congrArg LinearMap.det (LinearEquiv.comp_coe (diffEquiv n).symm (diffEquiv n))
    rw [LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.det_id,
      LinearMap.det_comp, det_diffEquiv, one_mul] at h
    exact h
  rw [hpre, hdet_symm]
  simp

private lemma sum_diffEquiv {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), diffEquiv n z j = z (Fin.last n) := by
  have hlast : (∑ j : Fin (n + 1), if j.val ≤ (Fin.last n).val then diffEquiv n z j else 0) =
      z (Fin.last n) := congrFun ((diffEquiv n).left_inv z) (Fin.last n)
  have hite : ∀ j : Fin (n + 1), (if j.val ≤ (Fin.last n).val then diffEquiv n z j else 0) =
      diffEquiv n z j := by
    intro j
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    rw [Fin.val_last]
    exact if_pos hj
  have hsum : (∑ j : Fin (n + 1), if j.val ≤ (Fin.last n).val then diffEquiv n z j else 0) =
      ∑ j : Fin (n + 1), diffEquiv n z j :=
    Finset.sum_congr rfl fun j _ => hite j
  rw [hsum] at hlast
  exact hlast

private noncomputable def normPartial {n : ℕ} (y : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => (∑ j : Fin (n + 1), if j.val ≤ i.val then y j else 0) / (∑ j : Fin (n + 1), y j)

private def ESimplex (n k : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {y | (∀ j, 0 < y j) ∧ normPartial y ∈ Sn n k}

private lemma measurableSet_ESimplex (n k : ℕ) : MeasurableSet (ESimplex n k) := by
  have hpos : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ j, 0 < y j} := by
    rw [show {y : Fin (n + 1) → ℝ | ∀ j, 0 < y j} = ⋂ j, (fun y => y j) ⁻¹' Set.Ioi 0 by ext y; simp]
    exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
  have hmeas_np : Measurable (normPartial (n := n)) := by
    refine measurable_pi_lambda _ fun i => Measurable.div ?_ ?_
    · refine Finset.measurable_sum Finset.univ fun j _ => ?_
      split_ifs
      · exact measurable_pi_apply j
      · exact measurable_const
    · exact Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j
  exact hpos.inter ((isOpen_Sn n k).measurableSet.preimage hmeas_np)

private lemma egood_subset_eSimplex {n k : ℕ} :
    (⋃ m : Fin (n / (3 * (k + 1))), blockRect n k (m.val * (3 * (k + 1)))) ∩
      Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) ⊆ ESimplex n k := by
  rintro y ⟨hm, hy_pos⟩
  simp only [Set.mem_univ_pi, Set.mem_Ioi] at hy_pos
  simp only [Set.mem_iUnion] at hm
  obtain ⟨m, hm_rect⟩ := hm
  refine ⟨hy_pos, ?_⟩
  let T : ℝ := ∑ j : Fin (n + 1), y j
  have hT_pos : 0 < T := Finset.sum_pos (fun j _ => hy_pos j) Finset.univ_nonempty
  have hmono : StrictMono (normPartial y) := by
    intro i₁ i₂ hlt
    change (∑ j : Fin (n + 1), if j.val ≤ i₁.val then y j else 0) / T <
      (∑ j : Fin (n + 1), if j.val ≤ i₂.val then y j else 0) / T
    rw [div_lt_div_iff_of_pos_right hT_pos]
    refine Finset.sum_lt_sum ?_ ?_
    · intro j _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (h1.trans (Nat.le_of_lt hlt))
      · exact (hy_pos j).le
      · exact le_rfl
    · refine ⟨⟨i₂.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ (i₂.val ≤ i₁.val) := by omega
      simp [hnot, hy_pos ⟨i₂.val, by omega⟩]
  have hrange : ∀ i : Fin n, normPartial y i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    constructor
    · refine div_pos ?_ hT_pos
      refine Finset.sum_pos' (fun j _ => by split_ifs; exact (hy_pos j).le; exact le_rfl) ?_
      exact ⟨0, Finset.mem_univ _, by simp [hy_pos 0]⟩
    · dsimp only [normPartial]
      change (∑ j : Fin (n + 1), if j.val ≤ i.val then y j else 0) / T < 1
      rw [div_lt_one hT_pos]
      refine Finset.sum_lt_sum ?_ ?_
      · intro j _; split_ifs; exact le_rfl; exact (hy_pos j).le
      · refine ⟨Fin.last n, Finset.mem_univ _, ?_⟩
        have hnot : ¬ (n ≤ i.val) := by omega
        simp [hnot, hy_pos (Fin.last n)]
  refine ⟨⟨hmono, hrange⟩, m, ?_⟩
  intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7 h8
  have hm_bnd : (m.val + 1) * (3 * (k + 1)) ≤ n :=
    (Nat.mul_le_mul_right _ m.isLt).trans (Nat.div_mul_le_self _ _)
  have hdiff : ∀ i j : Fin n, j.val = i.val + 1 →
      normPartial y j - normPartial y i = y ⟨j.val, by omega⟩ / T := by
    intro i j hij
    change (∑ r : Fin (n + 1), if r.val ≤ j.val then y r else 0) / T -
      (∑ r : Fin (n + 1), if r.val ≤ i.val then y r else 0) / T = y ⟨j.val, by omega⟩ / T
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    have hite : ∀ r : Fin (n + 1),
        (if r.val ≤ j.val then y r else 0) - (if r.val ≤ i.val then y r else 0) =
        if r = ⟨j.val, by omega⟩ then y ⟨j.val, by omega⟩ else 0 := by
      intro r
      by_cases hr : r = ⟨j.val, by omega⟩
      · subst hr
        have hj_not : ¬ (j.val ≤ i.val) := by omega
        simp [hj_not]
      · have hle : r.val ≤ j.val ↔ r.val ≤ i.val := by
          have hr_ne : r.val ≠ j.val := fun h0 => hr (Fin.ext h0)
          constructor <;> intro h <;> omega
        by_cases h : r.val ≤ j.val
        · simp [h, hle.mp h, hr]
        · simp [h, mt hle.mpr h, hr]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hdiff i₁ j₁ h1, hdiff i₂ j₂ h2]
  have hy1 : y ⟨j₁.val, by omega⟩ ≤ 1 := by
    have hm1 := hm_rect ⟨j₁.val, by omega⟩ trivial
    have hband1 : m.val * (3 * (k + 1)) + 1 ≤ j₁.val ∧ j₁.val < m.val * (3 * (k + 1)) + 3 * (k + 1) := by
      omega
    dsimp only [blockSet] at hm1
    rw [if_pos hband1, if_neg h7] at hm1
    exact hm1.2
  have hy2 : (k : ℝ) < y ⟨j₂.val, by omega⟩ := by
    have hm2 := hm_rect ⟨j₂.val, by omega⟩ trivial
    have hband2 : m.val * (3 * (k + 1)) + 1 ≤ j₂.val ∧ j₂.val < m.val * (3 * (k + 1)) + 3 * (k + 1) := by
      omega
    dsimp only [blockSet] at hm2
    rw [if_pos hband2, if_pos h8] at hm2
    exact hm2
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hT_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma lintegral_exp_mul_pow (n : ℕ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * t ^ n) ∂volume = (n.factorial : ℝ≥0∞) := by
  have hint := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n = Real.Gamma ((n : ℝ) + 1) := by
    rw [Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Real.rpow_natCast]
  have hint_n : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Set.Ioi 0) := by
    refine hint.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun t : ℝ => Real.exp (-t) * t ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Set.mem_Ioi.mp ht).le n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn, hcongr, Real.Gamma_nat_eq_factorial]
  simp

private lemma nu_eSimplex_eq (n k : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure) (ESimplex n k) =
      (n.factorial : ℝ≥0∞) * volume (Sn n k) := by
  classical
  rw [pi_expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_ESimplex n k),
    ← lintegral_indicator (measurableSet_ESimplex n k)]
  have hind : (ESimplex n k).indicator (fun y => ∏ j : Fin (n + 1), expDensity (y j)) =
      (ESimplex n k).indicator (fun y => ENNReal.ofReal (Real.exp (- ∑ j : Fin (n + 1), y j))) := by
    ext y
    by_cases hy : y ∈ ESimplex n k
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hpos := hy.1
      have hprod : (∏ j : Fin (n + 1), expDensity (y j)) =
          ∏ j : Fin (n + 1), ENNReal.ofReal (Real.exp (-y j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [expDensity, hpos j]
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.sum_neg_distrib]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [hind]
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    (ESimplex n k).indicator (fun y => ENNReal.ofReal (Real.exp (- ∑ j : Fin (n + 1), y j)))
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_ESimplex n k)
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (Finset.measurable_sum Finset.univ fun j _ =>
        measurable_pi_apply j).neg)
  have hmp_diff := measurePreserving_diffEquiv n
  rw [← hmp_diff.lintegral_comp hF_meas]
  have hF_diff : F ∘ diffEquiv n =
      fun z : Fin (n + 1) → ℝ =>
        if diffEquiv n z ∈ ESimplex n k then ENNReal.ofReal (Real.exp (- z (Fin.last n))) else 0 := by
    ext z
    simp only [Function.comp_apply, F, Set.indicator, sum_diffEquiv z]
  simp_rw [← Function.comp_apply (f := F) (g := diffEquiv n), hF_diff]
  let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have heLast : MeasurePreserving eLast volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)
  let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
    if 0 < p.1 ∧ p.2 ∈ p.1 • Sn n k then ENNReal.ofReal (Real.exp (-p.1)) else 0
  have hsmul_set_eq : {p : ℝ × (Fin n → ℝ) | 0 < p.1 ∧ p.2 ∈ p.1 • Sn n k} =
      {p : ℝ × (Fin n → ℝ) | 0 < p.1 ∧ (p.1⁻¹ • p.2) ∈ Sn n k} := by
    ext ⟨t, z'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨ht, u, hu, rfl⟩
      rw [inv_smul_smul₀ ht.ne']
      exact ⟨ht, hu⟩
    · rintro ⟨ht, hu⟩
      exact ⟨ht, t⁻¹ • z', hu, smul_inv_smul₀ ht.ne' z'⟩
  have hG_meas : Measurable G := by
    have hset : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 < p.1 ∧ p.2 ∈ p.1 • Sn n k} := by
      rw [hsmul_set_eq]
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 < p.1} :=
        measurableSet_Ioi.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | (p.1⁻¹ • p.2) ∈ Sn n k} :=
        (isOpen_Sn n k).measurableSet.preimage
          ((measurable_fst.inv).smul measurable_snd)
      exact h1.inter h2
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst)
  have hFG : (fun z : Fin (n + 1) → ℝ =>
      if diffEquiv n z ∈ ESimplex n k then ENNReal.ofReal (Real.exp (- z (Fin.last n))) else 0) =
      fun z => G (eLast z) := by
    ext z
    have he1 : (eLast z).1 = z (Fin.last n) := rfl
    have he2 : (eLast z).2 = Fin.init z := by
      ext i
      simp [eLast, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
    dsimp only [G]
    rw [he1, he2]
    have hiff : diffEquiv n z ∈ ESimplex n k ↔
        0 < z (Fin.last n) ∧ Fin.init z ∈ z (Fin.last n) • Sn n k := by
      let t := z (Fin.last n)
      let z' : Fin n → ℝ := Fin.init z
      have hz'_eq : ∀ i : Fin n, z' i = z i.castSucc := fun i => rfl
      have hsum_y : ∑ j : Fin (n + 1), diffEquiv n z j = t := sum_diffEquiv z
      have hpart_y : ∀ i : Fin n,
          (∑ j : Fin (n + 1), if j.val ≤ i.val then diffEquiv n z j else 0) = z' i := by
        intro i
        have hinv := congrFun ((diffEquiv n).left_inv z) i.castSucc
        simp only [diffEquiv, LinearEquiv.invFun_eq_symm, LinearEquiv.coe_symm_mk, Fin.val_castSucc] at hinv
        rw [hz'_eq i]
        exact hinv
      have hnp : normPartial (diffEquiv n z) = t⁻¹ • z' := by
        ext i
        simp only [normPartial, hpart_y i, hsum_y, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      simp only [Set.mem_ofPred_eq, ESimplex, hnp]
      constructor
      · rintro ⟨hpos, hSn⟩
        have ht : 0 < t := by
          rw [← hsum_y]
          exact Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
        exact ⟨ht, (Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne' (Sn n k) z').mpr hSn⟩
      · rintro ⟨ht, hmem⟩
        have hSn : t⁻¹ • z' ∈ Sn n k :=
          (Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne' (Sn n k) z').mp hmem
        refine ⟨?_, hSn⟩
        have hsimp := hSn.1
        intro j
        by_cases hj0 : j.val = 0
        · simp only [diffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hj0, dite_true]
          by_cases hn0 : n = 0
          · subst hn0
            have hj_last : j = Fin.last 0 := Fin.ext hj0
            rw [hj_last]
            exact ht
          · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
            have h0 : z j = t * (t⁻¹ • z') ⟨0, hn_pos⟩ := by
              change z j = t * (t⁻¹ * z' ⟨0, hn_pos⟩)
              rw [mul_inv_cancel_left₀ ht.ne', hz'_eq ⟨0, hn_pos⟩]
              congr 1; exact Fin.ext hj0
            rw [h0]
            exact mul_pos ht (hsimp.2 ⟨0, hn_pos⟩).1
        · simp only [diffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hj0, dite_false]
          by_cases hjn : j = Fin.last n
          · subst hjn
            have hlast_val : (Fin.last n).val = n := Fin.val_last n
            have hn_pos : 0 < n := by omega
            let prev : Fin n := ⟨n - 1, by omega⟩
            have hlt1 : (t⁻¹ • z') prev < 1 := (hsimp.2 prev).2
            have hprev_eq : z ⟨(Fin.last n).val - 1, by omega⟩ = z' prev := by
              rw [hz'_eq prev]
              congr 1
            rw [hprev_eq]
            have hz'_prev : z' prev = t * (t⁻¹ • z') prev := by
              change z' prev = t * (t⁻¹ * z' prev)
              rw [mul_inv_cancel_left₀ ht.ne']
            change 0 < t - z' prev
            rw [hz'_prev]
            nlinarith
          · have hj_lt : j.val < n := by have := j.isLt; have : j.val ≠ n := fun h => hjn (Fin.ext h); omega
            let j' : Fin n := ⟨j.val, hj_lt⟩
            let prev' : Fin n := ⟨j.val - 1, by omega⟩
            have hlt : prev' < j' := by change prev'.val < j'.val; dsimp [prev', j']; omega
            have hmono := hsimp.1 hlt
            have h1 : z j = t * (t⁻¹ • z') j' := by
              change z j = t * (t⁻¹ * z' j')
              rw [mul_inv_cancel_left₀ ht.ne', hz'_eq j']
              rfl
            have h2 : z ⟨j.val - 1, by omega⟩ = t * (t⁻¹ • z') prev' := by
              change z ⟨j.val - 1, by omega⟩ = t * (t⁻¹ * z' prev')
              rw [mul_inv_cancel_left₀ ht.ne', hz'_eq prev']
              rfl
            rw [h1, h2, ← mul_sub]
            exact mul_pos ht (sub_pos.mpr hmono)
    by_cases h : diffEquiv n z ∈ ESimplex n k
    · have h' := hiff.mp h
      rw [if_pos h, if_pos h']
    · have h' : ¬ (0 < z (Fin.last n) ∧ Fin.init z ∈ z (Fin.last n) • Sn n k) :=
        fun h1 => h (hiff.mpr h1)
      rw [if_neg h, if_neg h']
  rw [hFG, heLast.lintegral_comp hG_meas, lintegral_prod _ hG_meas.aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ z' : Fin n → ℝ, G (t, z') ∂volume =
        if 0 < t then ENNReal.ofReal (Real.exp (-t) * t ^ n) * volume (Sn n k) else 0 := by
    intro t
    by_cases ht : 0 < t
    · simp only [G, ht, true_and, if_true]
      have hcongr : (fun z' : Fin n → ℝ => if z' ∈ t • Sn n k then ENNReal.ofReal (Real.exp (-t)) else 0) =
          (t • Sn n k).indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
        ext z'; simp [Set.indicator]
      rw [hcongr, lintegral_indicator ((isOpen_Sn n k).smul₀ ht.ne').measurableSet,
        setLIntegral_const, Measure.addHaar_smul volume t (Sn n k),
        Module.finrank_fin_fun ℝ, abs_of_nonneg (pow_nonneg ht.le n),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp [G, ht]
  simp_rw [hinner]
  have hind_outer : (fun t : ℝ => if 0 < t then ENNReal.ofReal (Real.exp (-t) * t ^ n) * volume (Sn n k) else 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * t ^ n) * volume (Sn n k)) := by
    ext t; simp [Set.indicator]
  have hmeas_outer : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t) * t ^ n)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp measurable_neg).mul (measurable_id.pow_const n))
  rw [hind_outer, lintegral_indicator measurableSet_Ioi,
    lintegral_mul_const _ hmeas_outer, lintegral_exp_mul_pow n]

end MO488583_H2

theorem OMA.solution : OMA.R_mo_488583_R1.H2 := by
  intro n k hk
  let M := n / (3 * (k + 1))
  by_cases hM : M = 0
  · have hM' : n / (3 * (k + 1)) = 0 := hM
    rw [hM']
    simp [ENNReal.toReal_nonneg]
  let ν := Measure.pi (fun _ : Fin (n + 1) => MO488583_H2.expMeasure)
  let P_pos : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  let U := ⋃ m : Fin M, MO488583_H2.blockRect n k (m.val * (3 * (k + 1)))
  let E_good := U ∩ P_pos
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun m => MO488583_H2.measurableSet_blockRect n k _
  have hP_pos_meas : MeasurableSet P_pos := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hP_pos_one : ν P_pos = 1 := by
    dsimp only [P_pos]
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    simpa using MO488583_H2.expMeasure_Ioi (a := 0) le_rfl
  have hb_nonneg : 0 ≤ OMA.S_mo_488583.blockProbability k := by
    unfold OMA.S_mo_488583.blockProbability
    have h1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
  have hb_le_one : OMA.S_mo_488583.blockProbability k ≤ 1 := by
    unfold OMA.S_mo_488583.blockProbability
    apply mul_le_one₀
    · exact pow_le_one₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (by linarith [Real.exp_pos (-1)])
    · exact (Real.exp_pos _).le
    · exact Real.exp_le_one_iff.mpr (by norm_num)
  have hU_val : ν U = ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ M) := by
    have hcompl : Uᶜ = ⋂ m : Fin M, (MO488583_H2.blockRect n k (m.val * (3 * (k + 1))))ᶜ := by
      simp [U]
    have hpow_nn : 0 ≤ (1 - OMA.S_mo_488583.blockProbability k) ^ M :=
      pow_nonneg (sub_nonneg.mpr hb_le_one) M
    have hnu_compl := MO488583_H2.nu_compl_inter_blocks (n := n) hk M le_rfl
    rw [← hcompl] at hnu_compl
    have h1 := MeasureTheory.prob_compl_eq_one_sub (μ := ν) hU_meas
    have hU_eq : ν U = 1 - ν Uᶜ := by
      rw [h1]
      exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top (MeasureTheory.prob_le_one)).symm
    rw [hU_eq, hnu_compl, ← ENNReal.ofReal_pow (sub_nonneg.mpr hb_le_one),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpow_nn]
  have hchain : ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ M) ≤
      OMA.S_mo_488583.unitSamples n (MO488583_H2.targetEvent n k) := by
    calc ENNReal.ofReal (1 - (1 - OMA.S_mo_488583.blockProbability k) ^ M)
        = ν U := hU_val.symm
      _ = ν E_good := by
          have hP_compl : ν P_posᶜ = 0 := by
            rw [MeasureTheory.prob_compl_eq_one_sub hP_pos_meas, hP_pos_one, tsub_self]
          have hsub1 : ν U ≤ ν E_good + ν (U \ E_good) := by
            have hsub0 : U ⊆ E_good ∪ (U \ E_good) := by
              intro x hx
              by_cases hx2 : x ∈ P_pos <;> [left; right] <;> simp [E_good, hx, hx2]
            exact (measure_mono (μ := ν) hsub0).trans (measure_union_le _ _)
          have hzero : ν (U \ E_good) = 0 :=
            measure_mono_null (fun x hx => by simp [E_good] at hx; exact hx.2) hP_compl
          rw [hzero, add_zero] at hsub1
          exact le_antisymm hsub1 (measure_mono Set.inter_subset_left)
      _ ≤ ν (MO488583_H2.ESimplex n k) := measure_mono MO488583_H2.egood_subset_eSimplex
      _ = (n.factorial : ℝ≥0∞) * MeasureTheory.volume (MO488583_H2.Sn n k) := MO488583_H2.nu_eSimplex_eq n k
      _ ≤ OMA.S_mo_488583.unitSamples n (MO488583_H2.targetEvent n k) :=
          MO488583_H2.factorial_mul_volume_Sn_le n k hk
  have h1_sub_nn : 0 ≤ 1 - (1 - OMA.S_mo_488583.blockProbability k) ^ M := by
    have : (1 - OMA.S_mo_488583.blockProbability k) ^ M ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hb_le_one) (by linarith)
    linarith
  have hfin : OMA.S_mo_488583.unitSamples n (MO488583_H2.targetEvent n k) ≠ ⊤ := by
    have : IsProbabilityMeasure (OMA.S_mo_488583.unitSamples n) := by
      let : IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
      unfold OMA.S_mo_488583.unitSamples
      infer_instance
    exact MeasureTheory.measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hfin hchain
  rwa [ENNReal.toReal_ofReal h1_sub_nn] at hreal
