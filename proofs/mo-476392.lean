import OMAStatements.S_mo_476392

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open OMA.S_mo_476392

namespace TransportProof

variable {d : ℕ}
private abbrev Pair (d : ℕ) := Space d × Space d

private theorem lipIntegrable {A : Type*} [NormedAddCommGroup A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] {m : Measure A} [IsFiniteMeasure m]
    (h : Integrable (fun x : A => ‖x‖) m) {f : A → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : Integrable f m := by
  apply ((h.const_mul (K : ℝ)).add (integrable_const ‖f 0‖)).mono'
    hf.continuous.aestronglyMeasurable
  filter_upwards with x
  have hh := hf.dist_le_mul x 0
  rw [dist_zero_right, dist_eq_norm] at hh
  calc
    ‖f x‖ = ‖f x - f 0 + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left hh _

private theorem pullIntegrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} {f : A → B} {g : B → ℝ}
    (hf : Measurable f) (hm : Measure.map f m = n) (hg : Integrable g n) :
    Integrable (fun x => g (f x)) m := by
  rw [← hm] at hg
  exact hg.comp_aemeasurable hf.aemeasurable

private theorem costIntegrable {μ ν : Measure (Space d)} {π : Measure (Pair d)}
    [IsProbabilityMeasure μ] (hp : IsCoupling μ ν π)
    (hμ : Integrable (fun x : (Space d) => ‖x‖) μ) (hν : Integrable (fun x : (Space d) => ‖x‖) ν)
    {c : (Pair d) → ℝ} {L : ℝ≥0} (hc : LipschitzWith L c) : Integrable c π := by
  have : IsProbabilityMeasure π := ⟨by
    have hh := congrArg (fun m : Measure (Space d) => m univ) hp.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hh⟩
  apply lipIntegrable _ hc
  apply ((pullIntegrable measurable_fst hp.1 hμ).add
    (pullIntegrable measurable_snd hp.2 hν)).mono'
      (continuous_norm.aestronglyMeasurable)
  filter_upwards with z
  change ‖‖z‖‖ ≤ ‖z.1‖ + ‖z.2‖
  rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_zero_right, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private theorem existsOptimal (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : (Space d) => ‖x‖) μ) (hν : Integrable (fun x : (Space d) => ‖x‖) ν)
    {c : (Pair d) → ℝ} {L : ℝ≥0} (hc : LipschitzWith L c) (hc₀ : ∀ z, 0 ≤ c z) :
    ∃ π : Measure (Pair d), IsCoupling μ ν π ∧ ∀ ρ : Measure (Pair d), IsCoupling μ ν ρ →
      (∫ z, c z ∂π) ≤ ∫ z, c z ∂ρ := by
  let S : Set (ProbabilityMeasure (Pair d)) := {p | IsCoupling μ ν p.toMeasure}
  let m : ProbabilityMeasure (Space d) := ⟨μ, inferInstance⟩
  let n : ProbabilityMeasure (Space d) := ⟨ν, inferInstance⟩
  have hclosed : IsClosed S := by
    have hf := (ProbabilityMeasure.continuous_map (continuous_fst : Continuous (Prod.fst : (Pair d) → (Space d))))
    have hg := (ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : (Pair d) → (Space d))))
    convert (isClosed_singleton (X := ProbabilityMeasure (Space d)) (x := m)).preimage hf |>.inter
      ((isClosed_singleton (X := ProbabilityMeasure (Space d)) (x := n)).preimage hg) using 1
    ext p
    change IsCoupling μ ν p.toMeasure ↔ p.map _ = m ∧ p.map _ = n
    simp only [← ProbabilityMeasure.toMeasure_injective.eq_iff]
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    rfl
  have hcompact : IsCompact S := by
    rw [← hclosed.closure_eq]
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hh : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
    obtain ⟨A, hA, hm⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton_of_innerRegular (μ := μ)) _ hh
    obtain ⟨B, hB, hn⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton_of_innerRegular (μ := ν)) _ hh
    refine ⟨A ×ˢ B, hA.prod hB, ?_⟩
    rintro ρ ⟨p, hp, rfl⟩
    have hp' : IsCoupling μ ν p.toMeasure := hp
    have he : (A ×ˢ B)ᶜ = Prod.fst ⁻¹' Aᶜ ∪ Prod.snd ⁻¹' Bᶜ := by
      ext z
      simp
      tauto
    rw [he]
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply measurable_fst hA.isClosed.measurableSet.compl,
      ← Measure.map_apply measurable_snd hB.isClosed.measurableSet.compl, hp'.1, hp'.2]
    exact (add_le_add (hm μ (by simp)) (hn ν (by simp))).trans (ENNReal.add_halves _).le
  let p₀ : ProbabilityMeasure (Pair d) := ⟨μ.prod ν, inferInstance⟩
  have hp₀ : p₀ ∈ S := by
    change IsCoupling μ ν (μ.prod ν)
    simp [IsCoupling]
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let cost (p : S) := ∫ z, c z ∂p.val.toMeasure
  let trunc (k : ℕ) (z : (Pair d)) := min (c z) (k : ℝ)
  let test (k : ℕ) : BoundedContinuousFunction (Pair d) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨trunc k, hc.continuous.min continuous_const⟩ k (by
      intro x y
      change dist (trunc k x) (trunc k y) ≤ _
      rw [Real.dist_eq, abs_le]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hx := le_min (hc₀ x) hk
      have hy := le_min (hc₀ y) hk
      have hx' := min_le_right (c x) (k : ℝ)
      have hy' := min_le_right (c y) (k : ℝ)
      change 0 ≤ trunc k x at hx
      change 0 ≤ trunc k y at hy
      change trunc k x ≤ _ at hx'
      change trunc k y ≤ _ at hy'
      constructor <;> linarith)
  have htend (p : S) : Tendsto (fun k => ∫ z, trunc k z ∂p.val.toMeasure) atTop (𝓝 (cost p)) := by
    apply tendsto_integral_of_dominated_convergence c
    · exact fun k => (hc.continuous.min continuous_const).aestronglyMeasurable
    · exact costIntegrable p.property hμ hν hc
    · intro k
      filter_upwards with z
      exact (Real.norm_of_nonneg (le_min (hc₀ z) (Nat.cast_nonneg k))).trans_le (min_le_left _ _)
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) (c z))] with k hk
      exact (min_eq_left hk).symm
  have hcont (k : ℕ) : Continuous (fun p : ProbabilityMeasure (Pair d) => ∫ z, trunc k z ∂p.toMeasure) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id (x := 𝓝 p))) (test k)
  have hsc : LowerSemicontinuous cost := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    have he : cost ⁻¹' Iic a =
        ⋂ k : ℕ, (fun p : S => ∫ z, trunc k z ∂p.val.toMeasure) ⁻¹' Iic a := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_iInter]
      constructor
      · intro hp k
        have hci := costIntegrable p.property hμ hν hc
        refine (integral_mono_ae (hci.mono' (hc.continuous.min continuous_const).aestronglyMeasurable ?_)
          hci (Eventually.of_forall fun z => min_le_left _ _)).trans hp
        filter_upwards with z
        exact (Real.norm_of_nonneg (le_min (hc₀ z) (Nat.cast_nonneg k))).trans_le (min_le_left _ _)
      · intro hp
        exact le_of_tendsto (htend p) (Eventually.of_forall hp)
    rw [he]
    exact isClosed_iInter fun k => isClosed_Iic.preimage ((hcont k).comp continuous_subtype_val)
  obtain ⟨p, _, hmin⟩ := (hsc.lowerSemicontinuousOn (s := univ)).exists_isMinOn
    (show (univ : Set S).Nonempty from ⟨⟨p₀, hp₀⟩, mem_univ _⟩) isCompact_univ
  refine ⟨p.val.toMeasure, p.property, fun ρ hρ => ?_⟩
  have hprob : IsProbabilityMeasure ρ := ⟨by
    have hh := congrArg (fun m : Measure (Space d) => m univ) hρ.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hh⟩
  exact hmin (a := ⟨⟨ρ, hprob⟩, hρ⟩) (mem_univ _)

private def along {A M : Type*} [Add M] (f : A → A → M) (p : A) (l : List A) (q : A) : M :=
  match l with
  | [] => f p q
  | r :: rs => f p r + along f r rs q

private theorem along_map {A M N : Type*} [Add M] [Add N]
    (g : M → N) (hg : ∀ a b, g (a + b) = g a + g b)
    (f : A → A → M) (p q : A) (l : List A) :
    g (along f p l q) = along (fun a b => g (f a b)) p l q := by
  induction l generalizing p with
  | nil => rfl
  | cons r rs ih => simp only [along, hg, ih]

private theorem along_append {A M : Type*} [AddSemigroup M]
    (f : A → A → M) (p q r : A) (l : List A) :
    along f p (l ++ [q]) r = along f p l q + f q r := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, along, ih, add_assoc]

private theorem along_congr {A M : Type*} [Add M] {s : Set A}
    {f g : A → A → M} (h : ∀ p ∈ s, ∀ q ∈ s, f p q = g p q)
    {p q : A} (hp : p ∈ s) (hq : q ∈ s) {l : List A} (hl : ∀ r ∈ l, r ∈ s) :
    along f p l q = along g p l q := by
  induction l generalizing p with
  | nil => exact h p hp q hq
  | cons r rs ih =>
    have hr := hl r (List.mem_cons_self ..)
    simp only [along, h p hp r hr, ih hr (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

private theorem along_sub {A : Type*} (f g : A → A → ℝ) (p q : A) (l : List A) :
    along (fun a b => f a b - g a b) p l q = along f p l q - along g p l q := by
  induction l generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [along, ih]
    ring

private theorem along_abs {A : Type*} {s : Set A} {f : A → A → ℝ} {e : ℝ}
    (h : ∀ p ∈ s, ∀ q ∈ s, |f p q| ≤ e)
    {p q : A} (hp : p ∈ s) (hq : q ∈ s) {l : List A} (hl : ∀ r ∈ l, r ∈ s) :
    |along f p l q| ≤ ((l.length : ℝ) + 1) * e := by
  induction l generalizing p with
  | nil => simpa [along] using h p hp q hq
  | cons r rs ih =>
    have hr := hl r (List.mem_cons_self ..)
    simp only [along, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le ..).trans ((add_le_add (h p hp r hr)
      (ih hr (fun a ha => hl a (List.mem_cons_of_mem _ ha)))).trans (by ring_nf; rfl))

private theorem along_last_first {A M : Type*} [AddCommMonoid M]
    (f : A → M) (p q : A) (l : List A) :
    along (fun _ b => f b) p l q = (l.map f).sum + f q ∧
    along (fun a _ => f a) p l q = f p + (l.map f).sum := by
  induction l generalizing p with
  | nil => simp [along]
  | cons r rs ih => simp [along, (ih r).1, (ih r).2, add_assoc]

private theorem replaceCost {μ ν : Measure (Space d)} {π a b : Measure (Pair d)}
    [IsProbabilityMeasure π] {c : Pair d → ℝ}
    (hp : IsCoupling μ ν π)
    (hmin : ∀ ρ, IsCoupling μ ν ρ → (∫ z, c z ∂π) ≤ ∫ z, c z ∂ρ)
    (hπ : Integrable c π) (ha : Integrable c a) (hb : Integrable c b)
    (hf : Measure.map Prod.fst a = Measure.map Prod.fst b)
    (hg : Measure.map Prod.snd a = Measure.map Prod.snd b)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : a ≤ C • π) :
    (∫ z, c z ∂a) ≤ ∫ z, c z ∂b := by
  let k := (C + 1)⁻¹
  have hk : k ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp [hC])
  have hk' : k ≠ ∞ := ENNReal.inv_ne_top.mpr (by simp)
  have hka : k • a ≤ π := by
    calc
      k • a ≤ k • ((C + 1) • π) := by
        intro s
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact (hle s).trans (by
          rw [Measure.smul_apply, smul_eq_mul]
          gcongr
          exact le_self_add)
      _ = π := by rw [smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp [hC]), one_smul]
  have : IsFiniteMeasure (k • a) := isFiniteMeasure_of_le π hka
  let r := π - k • a
  have hr : r + k • a = π := Measure.sub_add_cancel_of_le hka
  have hir : Integrable c r := hπ.mono_measure (by rw [← hr]; exact Measure.le_add_right le_rfl)
  have hia : Integrable c (k • a) := ha.smul_measure hk'
  have hib : Integrable c (k • b) := hb.smul_measure hk'
  have hcoupl : IsCoupling μ ν (r + k • b) := by
    constructor
    · simpa only [Measure.map_add _ _ measurable_fst, Measure.map_smul, hf] using
        (show Measure.map Prod.fst (r + k • a) = μ by rw [hr, hp.1])
    · simpa only [Measure.map_add _ _ measurable_snd, Measure.map_smul, hg] using
        (show Measure.map Prod.snd (r + k • a) = ν by rw [hr, hp.2])
  have hm := hmin _ hcoupl
  rw [← hr, integral_add_measure hir hia, integral_add_measure hir hib,
    integral_smul_measure, integral_smul_measure] at hm
  simp only [smul_eq_mul] at hm
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hm) (ENNReal.toReal_pos hk hk')

private theorem estimateCost {m : Measure (Pair d)} [IsProbabilityMeasure m]
    {c : Pair d → ℝ} (hc : Continuous c) {a e : ℝ}
    (h : ∀ᵐ z ∂m, |c z - a| ≤ e) :
    Integrable c m ∧ |(∫ z, c z ∂m) - a| ≤ e := by
  have hd : Integrable (fun z => c z - a) m :=
    (integrable_const e).mono' (hc.sub continuous_const).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using h)
  have hi : Integrable c m := by
    have he : (fun z => c z - a) + (fun _ => a) = c := by
      funext z
      exact sub_add_cancel _ _
    rw [← he]
    exact hd.add (integrable_const a)
  refine ⟨hi, ?_⟩
  have hnorm := norm_integral_le_of_norm_le_const
    (by simpa only [Real.norm_eq_abs] using h : ∀ᵐ z ∂m, ‖c z - a‖ ≤ e)
  rw [integral_sub hi (integrable_const a)] at hnorm
  simpa [integral_const, Measure.real, Real.norm_eq_abs] using hnorm

private theorem along_integral {A : Type*} {c : Pair d → ℝ}
    {f : A → A → Measure (Pair d)} {s : Set A}
    (h : ∀ p ∈ s, ∀ q ∈ s, Integrable c (f p q))
    {p q : A} (hp : p ∈ s) (hq : q ∈ s) {l : List A} (hl : ∀ r ∈ l, r ∈ s) :
    Integrable c (along f p l q) ∧
      (∫ z, c z ∂along f p l q) = along (fun a b => ∫ z, c z ∂f a b) p l q := by
  induction l generalizing p with
  | nil => exact ⟨h p hp q hq, rfl⟩
  | cons r rs ih =>
    have hr := hl r (List.mem_cons_self ..)
    have h₁ := h p hp r hr
    obtain ⟨h₂, he⟩ := ih hr (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    exact ⟨h₁.add_measure h₂, by rw [along, along, integral_add_measure h₁ h₂, he]⟩

private theorem along_domination {A : Type*} {π : Measure (Pair d)}
    {f : A → A → Measure (Pair d)} {s : Set A}
    (h : ∀ p ∈ s, ∀ q ∈ s, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ f p q ≤ C • π)
    {p q : A} (hp : p ∈ s) (hq : q ∈ s) {l : List A} (hl : ∀ r ∈ l, r ∈ s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ along f p l q ≤ C • π := by
  induction l generalizing p with
  | nil => exact h p hp q hq
  | cons r rs ih =>
    have hr := hl r (List.mem_cons_self ..)
    obtain ⟨C, hC, h₁⟩ := h p hp r hr
    obtain ⟨D, hD, h₂⟩ := ih hr (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    refine ⟨C + D, ENNReal.add_ne_top.mpr ⟨hC, hD⟩, ?_⟩
    rw [add_smul]
    exact add_le_add h₁ h₂

private theorem optimalCycle {μ ν : Measure (Space d)} {π : Measure (Pair d)}
    [IsProbabilityMeasure π] {c : Pair d → ℝ} {L : ℝ≥0}
    (hc : LipschitzWith L c) (hp : IsCoupling μ ν π) (hπ : Integrable c π)
    (hmin : ∀ ρ, IsCoupling μ ν ρ → (∫ z, c z ∂π) ≤ ∫ z, c z ∂ρ)
    (o : Pair d) (ho : o ∈ π.support)
    (l : List (Pair d)) (hl : ∀ r ∈ l, r ∈ π.support) :
    0 ≤ along (fun a b => c (a.1, b.2) - c a) o l o := by
  let oldC (a _ : Pair d) := c a
  let newC (a b : Pair d) := c (a.1, b.2)
  rw [along_sub]
  by_contra! h
  let n : ℝ := (l.length : ℝ) + 1
  obtain ⟨ε, hε, hgap⟩ := exists_pos_mul_lt (sub_pos.mpr h) (2 * n * (L : ℝ))
  let m (a : Pair d) := (π (Metric.ball a ε))⁻¹ • π.restrict (Metric.ball a ε)
  have hmass (a : Pair d) (ha : a ∈ π.support) : π (Metric.ball a ε) ≠ 0 :=
    ((Measure.mem_support_iff_forall a).mp ha _ (Metric.ball_mem_nhds _ hε)).ne'
  have hm (a : Pair d) (ha : a ∈ π.support) : IsProbabilityMeasure (m a) := ⟨by
    simp only [m, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hmass a ha) (measure_ne_top π _)⟩
  have hm_ae (a : Pair d) : ∀ᵐ z ∂m a, z ∈ Metric.ball a ε :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).filter_mono (Measure.ae_smul_measure_le _)
  let A (a : Pair d) := Measure.map Prod.fst (m a)
  let B (a : Pair d) := Measure.map Prod.snd (m a)
  let old (a _ : Pair d) := m a
  let new (a b : Pair d) := (A a).prod (B b)
  have hA (a : Pair d) (ha : a ∈ π.support) : IsProbabilityMeasure (A a) := by
    have := hm a ha
    exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hB (a : Pair d) (ha : a ∈ π.support) : IsProbabilityMeasure (B a) := by
    have := hm a ha
    exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hfst (a : Pair d) (b : Pair d) (hb : b ∈ π.support) :
      Measure.map Prod.fst (new a b) = A a := by
    have := hB b hb
    simp [new]
  have hsnd (a : Pair d) (ha : a ∈ π.support) (b : Pair d) (hb : b ∈ π.support) :
      Measure.map Prod.snd (new a b) = B b := by
    have := hA a ha
    have := hB b hb
    simp [new]
  have hold (a : Pair d) (ha : a ∈ π.support) (b : Pair d) :
      Integrable c (old a b) ∧ |(∫ z, c z ∂old a b) - oldC a b| ≤ (L : ℝ) * ε := by
    have := hm a ha
    apply estimateCost hc.continuous
    filter_upwards [hm_ae a] with z hz
    exact (hc.dist_le_mul z a).trans (mul_le_mul_of_nonneg_left hz.le L.coe_nonneg)
  have hnew (a : Pair d) (ha : a ∈ π.support) (b : Pair d) (hb : b ∈ π.support) :
      Integrable c (new a b) ∧ |(∫ z, c z ∂new a b) - newC a b| ≤ (L : ℝ) * ε := by
    have := hA a ha
    have := hB b hb
    have : IsProbabilityMeasure (new a b) := inferInstanceAs (IsProbabilityMeasure ((A a).prod (B b)))
    apply estimateCost hc.continuous
    have h₁ : ∀ᵐ z ∂new a b, z.1 ∈ Metric.ball a.1 ε := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rw [hfst a b hb]
      apply (ae_map_iff measurable_fst.aemeasurable Metric.isOpen_ball.measurableSet).2
      filter_upwards [hm_ae a] with z hz
      exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
    have h₂ : ∀ᵐ z ∂new a b, z.2 ∈ Metric.ball b.2 ε := by
      apply ae_of_ae_map measurable_snd.aemeasurable
      rw [hsnd a ha b hb]
      apply (ae_map_iff measurable_snd.aemeasurable Metric.isOpen_ball.measurableSet).2
      filter_upwards [hm_ae b] with z hz
      exact (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
    filter_upwards [h₁, h₂] with z h₁z h₂z
    have hz : dist z (a.1, b.2) ≤ ε := by
      rw [Prod.dist_eq]
      exact max_le h₁z.le h₂z.le
    exact (hc.dist_le_mul z (a.1, b.2)).trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
  obtain ⟨hiold, heold⟩ := along_integral (fun a ha b _ => (hold a ha b).1) ho ho hl
  obtain ⟨hinew, henew⟩ := along_integral (fun a ha b hb => (hnew a ha b hb).1) ho ho hl
  obtain ⟨C, hC, hCd⟩ := along_domination (π := π) (f := old) (fun a ha _ _ => by
    refine ⟨(π (Metric.ball a ε))⁻¹, ENNReal.inv_ne_top.mpr (hmass a ha), ?_⟩
    intro t
    simp only [old, m, Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self) ho ho hl
  have hf : Measure.map Prod.fst (along old o l o) = Measure.map Prod.fst (along new o l o) := by
    rw [along_map _ (fun a b => Measure.map_add a b measurable_fst),
      along_map _ (fun a b => Measure.map_add a b measurable_fst)]
    exact along_congr (fun a _ b hb => (hfst a b hb).symm) ho ho hl
  have hg : Measure.map Prod.snd (along old o l o) = Measure.map Prod.snd (along new o l o) := by
    rw [along_map _ (fun a b => Measure.map_add a b measurable_snd),
      along_map _ (fun a b => Measure.map_add a b measurable_snd)]
    change along (fun a _ => B a) o l o =
      along (fun a b => Measure.map Prod.snd (new a b)) o l o
    rw [along_congr hsnd ho ho hl]
    simp only [(along_last_first B o o l).1, (along_last_first B o o l).2, add_comm]
  have hopt := replaceCost hp hmin hπ hiold hinew hf hg hC hCd
  rw [heold, henew] at hopt
  have h₁ := along_abs (fun a ha b _ => (hold a ha b).2) ho ho hl
  have h₂ := along_abs (fun a ha b hb => (hnew a ha b hb).2) ho ho hl
  rw [along_sub] at h₁ h₂
  have hgap' : 2 * (n * ((L : ℝ) * ε)) < along oldC o l o - along newC o l o := by
    change 2 * n * (L : ℝ) * ε < 0 - (along newC o l o - along oldC o l o) at hgap
    linarith only [hgap, show 2 * (n * ((L : ℝ) * ε)) = 2 * n * (L : ℝ) * ε by ring]
  change along newC o l o - along oldC o l o < 0 at h
  change |along (fun a b => ∫ z, c z ∂old a b) o l o - along oldC o l o| ≤ n * ((L : ℝ) * ε) at h₁
  change |along (fun a b => ∫ z, c z ∂new a b) o l o - along newC o l o| ≤ n * ((L : ℝ) * ε) at h₂
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

private theorem lipInf {A I : Type*} [PseudoMetricSpace A] [Nonempty I]
    {L : ℝ≥0} {f : I → A → ℝ} (hf : ∀ i, LipschitzWith L (f i))
    (hb : ∀ x, BddBelow (range fun i => f i x)) :
    LipschitzWith L (fun x => sInf (range fun i => f i x)) := by
  have hh (x y : A) : sInf (range fun i => f i x) ≤
      sInf (range fun i => f i y) + (L : ℝ) * dist x y := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have hi := csInf_le (hb x) (mem_range_self i)
    have h := (le_abs_self (f i x - f i y)).trans (by
      simpa only [Real.dist_eq] using (hf i).dist_le_mul x y)
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hy := hh y x
  rw [dist_comm y x] at hy
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hh x y]

private theorem potentials {c : Pair d → ℝ} {L : ℝ≥0} (hc : LipschitzWith L c)
    {s : Set (Pair d)} (hs : s.Nonempty)
    (hcycle : ∀ p ∈ s, ∀ l : List (Pair d), (∀ r ∈ l, r ∈ s) →
      0 ≤ along (fun a b => c (a.1, b.2) - c a) p l p) :
    ∃ φ : Space d → ℝ, (∀ x, BddBelow (range fun y => c (x, y) - φ y)) ∧
      LipschitzWith L φ ∧ LipschitzWith L (cTransform c φ) ∧
      ∀ p ∈ s, cTransform c φ p.1 + φ p.2 = c p := by
  obtain ⟨o, ho⟩ := hs
  let w (a b : Pair d) := c (a.1, b.2) - c a
  let I := {l : List (Pair d) // ∀ r ∈ l, r ∈ s}
  have : Nonempty I := ⟨⟨[], by simp⟩⟩
  let f (l : I) (y : Space d) := along w o l.val (0, y)
  have hy (p : Pair d) (y y' : Space d) :
      |w p (0, y) - w p (0, y')| ≤ (L : ℝ) * dist y y' := by
    have h := hc.dist_le_mul (p.1, y) (p.1, y')
    rw [Real.dist_eq, dist_prod_same_left] at h
    convert h using 2
    dsimp [w]
    ring
  have hchange (p : Pair d) (l : List (Pair d)) (y y' : Space d) :
      |along w p l (0, y) - along w p l (0, y')| ≤ (L : ℝ) * dist y y' := by
    induction l generalizing p with
    | nil => exact hy p y y'
    | cons r l ih => simpa only [along, add_sub_add_left_eq_sub] using ih r
  have hlast (p q : Pair d) (l : List (Pair d)) :
      along w p l (0, q.2) = along w p l q := by
    induction l generalizing p with
    | nil => rfl
    | cons r l ih => simp only [along, ih]
  have hb (y : Space d) : BddBelow (range fun l => f l y) := by
    refine ⟨-(L : ℝ) * dist y o.2, ?_⟩
    rintro _ ⟨l, rfl⟩
    have h := (abs_le.mp (hchange o l.val y o.2)).1
    rw [hlast] at h
    have hh := hcycle o ho l l.property
    change 0 ≤ along w o l.val o at hh
    change _ ≤ along w o l.val (0, y)
    linarith
  let φ (y : Space d) := sInf (range fun l => f l y)
  have hφ : LipschitzWith L φ :=
    lipInf (fun l => LipschitzWith.of_dist_le_mul (fun y y' => by
      simpa only [Real.dist_eq] using hchange o l.val y y')) hb
  have hineq (p : Pair d) (hp : p ∈ s) (y : Space d) :
      φ y ≤ φ p.2 + c (p.1, y) - c p := by
    have hh : φ y - w p (0, y) ≤ φ p.2 := by
      apply le_csInf (range_nonempty _)
      rintro _ ⟨l, rfl⟩
      let l' : I := ⟨l.val ++ [p], by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact l.property r hr
        · exact hp⟩
      have hh := csInf_le (hb y) (mem_range_self (f := fun l => f l y) l')
      change φ y ≤ f l' y at hh
      change φ y ≤ along w o (l.val ++ [p]) (0, y) at hh
      rw [along_append, ← hlast] at hh
      change φ y ≤ f l p.2 + w p (0, y) at hh
      linarith
    dsimp [w] at hh
    linarith
  have hbt (x : Space d) : BddBelow (range fun y => c (x, y) - φ y) := by
    refine ⟨c o - φ o.2 - (L : ℝ) * dist x o.1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h := hc.dist_le_mul (x, y) (o.1, y)
    rw [Real.dist_eq, dist_prod_same_right] at h
    linarith [(abs_le.mp h).1, hineq o ho y]
  refine ⟨φ, hbt, hφ, ?_, ?_⟩
  · exact lipInf (fun y => LipschitzWith.of_dist_le_mul (fun x x' => by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right, dist_prod_same_right] using
        hc.dist_le_mul (x, y) (x', y))) hbt
  · intro p hp
    have h₁ := csInf_le (hbt p.1) (mem_range_self (f := fun y => c (p.1, y) - φ y) p.2)
    have h₂ : c p - φ p.2 ≤ cTransform c φ p.1 := by
      apply le_csInf (range_nonempty _)
      rintro _ ⟨y, rfl⟩
      linarith [hineq p hp y]
    change cTransform c φ p.1 ≤ c p - φ p.2 at h₁
    linarith

end TransportProof

open TransportProof in
theorem OMA.solution : type_of% @OMA.S_mo_476392.main := by
  intro d μ ν hμprob hνprob c L hμ hν hnonneg hc
  obtain ⟨π, hp, hmin⟩ := existsOptimal μ ν hμ hν hc hnonneg
  have hπ := costIntegrable hp hμ hν hc
  have : IsProbabilityMeasure π := ⟨by
    have hh := congrArg (fun m : Measure (Space d) => m univ) hp.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hh⟩
  have hsup : ∀ᵐ z ∂π, z ∈ π.support := Measure.support_mem_ae
  obtain ⟨φ, hb, hφ, ht, he⟩ :=
    potentials hc hsup.exists (optimalCycle hc hp hπ hmin)
  have hi := lipIntegrable hν hφ
  have hj := lipIntegrable hμ ht
  refine ⟨φ, hb, hφ, ht, hi, hj, ?_⟩
  have hfst : (∫ x, cTransform c φ x ∂μ) = ∫ z, cTransform c φ z.1 ∂π := by
    rw [← hp.1, integral_map measurable_fst.aemeasurable ht.continuous.aestronglyMeasurable]
  have hsnd : (∫ y, φ y ∂ν) = ∫ z, φ z.2 ∂π := by
    rw [← hp.2, integral_map measurable_snd.aemeasurable hφ.continuous.aestronglyMeasurable]
  rw [add_comm, hfst, hsnd, ← integral_add (pullIntegrable measurable_fst hp.1 hj)
    (pullIntegrable measurable_snd hp.2 hi)]
  have heq : (∫ z, cTransform c φ z.1 + φ z.2 ∂π) = ∫ z, c z ∂π :=
    integral_congr_ae (hsup.mono he)
  change (∫ z, cTransform c φ z.1 + φ z.2 ∂π) = _
  rw [heq]
  unfold transportCost
  have hmem : (∫ z, c z ∂π) ∈ {r : ℝ | ∃ ρ : Measure (Space d × Space d),
      IsCoupling μ ν ρ ∧ Integrable c ρ ∧ r = ∫ z, c z ∂ρ} := ⟨π, hp, hπ, rfl⟩
  have hlower : ∀ r ∈ {r : ℝ | ∃ ρ : Measure (Space d × Space d),
      IsCoupling μ ν ρ ∧ Integrable c ρ ∧ r = ∫ z, c z ∂ρ},
      (∫ z, c z ∂π) ≤ r := by
    rintro r ⟨ρ, hρ, _, rfl⟩
    exact hmin ρ hρ
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlower) (csInf_le ⟨_, hlower⟩ hmem)
