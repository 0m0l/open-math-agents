import OMAStatements.S_mo_441934

-- Credit: @longvvy

namespace OMA.S_mo_441934

open Set MeasureTheory MeasurableSpace Filter Topology ProbabilityTheory
open scoped BigOperators ENNReal symmDiff

private def family (X : Type) [MeasurableSpace X] [CountablyGenerated X] :=
  generateSetAlgebra (countableGeneratingSet X)

private noncomputable def classify {X : Type} [MeasurableSpace X] [CountablyGenerated X]
    (a b : family X) (x : X) : Fin 3 := by
  classical
  exact if x ∈ a.val then 0 else if x ∈ b.val then 1 else 2

/-- A fixed countable family approximates measurable classifiers in every finite measure. -/
private theorem classifier_family (X : Type) [MeasurableSpace X] [CountablyGenerated X] :
    ∃ g : ℕ → X → Fin 3, (∀ j, Measurable (g j)) ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ] (f : X → Fin 3), Measurable f →
        ∀ ε : ℝ, 0 < ε → ∃ j, μ {x | g j x ≠ f x} < ENNReal.ofReal ε := by
  classical
  have hgen : ‹MeasurableSpace X› = generateFrom (family X) := by
    rw [family, generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hcount : (family X).Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  let : Countable (family X) := hcount.to_subtype
  let : Nonempty (family X) := ⟨⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (family X × family X)
  let g : ℕ → X → Fin 3 := fun j => classify (e j).1 (e j).2
  refine ⟨g, fun j => ?_, ?_⟩
  · have hm (s : family X) : MeasurableSet s.val := by
      have hs : @MeasurableSet X (generateFrom (family X)) s.val := measurableSet_generateFrom s.property
      rwa [← hgen] at hs
    exact Measurable.ite (hm (e j).1) measurable_const
      (Measurable.ite (hm (e j).2) measurable_const measurable_const)
  intro μ _ f hf ε hε
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    isSetAlgebra_generateSetAlgebra hgen
  let S (i : Fin 3) := f ⁻¹' {i}
  have hS (i : Fin 3) : MeasurableSet (S i) := hf (measurableSet_singleton i)
  obtain ⟨a, ha, hda⟩ := hd.approx (S 0) (hS 0) (measure_ne_top _ _) (ε/2) (by positivity)
  obtain ⟨b, hb, hdb⟩ := hd.approx (S 1) (hS 1) (measure_ne_top _ _) (ε/2) (by positivity)
  obtain ⟨j, hj⟩ := he (⟨a, ha⟩, ⟨b, hb⟩)
  refine ⟨j, lt_of_le_of_lt (b := μ ((S 0 ∆ a) ∪ (S 1 ∆ b))) (measure_mono ?_) ?_⟩
  · intro x hx
    by_contra hn
    have h0 : x ∈ a ↔ f x = 0 := by
      have h := (not_or.mp (by simpa only [mem_union] using hn : ¬ (x ∈ S 0 ∆ a ∨ x ∈ S 1 ∆ b))).1
      simp only [Set.mem_symmDiff, S, mem_preimage, mem_singleton_iff] at h
      tauto
    have h1 : x ∈ b ↔ f x = 1 := by
      have h := (not_or.mp (by simpa only [mem_union] using hn : ¬ (x ∈ S 0 ∆ a ∨ x ∈ S 1 ∆ b))).2
      simp only [Set.mem_symmDiff, S, mem_preimage, mem_singleton_iff] at h
      tauto
    apply hx
    change classify (e j).1 (e j).2 x = f x
    rw [hj]
    generalize f x = i at h0 h1 ⊢
    fin_cases i <;> simp [classify, h0, h1]
  calc
    μ ((S 0 ∆ a) ∪ (S 1 ∆ b)) ≤ μ (S 0 ∆ a) + μ (S 1 ∆ b) := measure_union_le _ _
    _ < ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
      ENNReal.add_lt_add hda hdb
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

private noncomputable def loss {X : Type} (f : X → Fin 3) (z : X × Fin 3) : ℝ :=
  if f z.1 ≠ z.2 then 1 else 0

private theorem loss_measurable {X : Type} [MeasurableSpace X] {f : X → Fin 3}
    (hf : Measurable f) : Measurable (loss f) :=
  Measurable.ite (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
    measurable_const measurable_const

private theorem loss_bounds {X : Type} (f : X → Fin 3) (z : X × Fin 3) :
    0 ≤ loss f z ∧ loss f z ≤ 1 := by
  unfold loss
  split <;> norm_num

private theorem loss_integral {X : Type} [MeasurableSpace X] (μ : Measure (X × Fin 3))
    {f : X → Fin 3} (hf : Measurable f) :
    ∫ z, loss f z ∂μ = (μ {z | f z.1 ≠ z.2}).toReal := by
  classical
  have h : loss f = ({z : X × Fin 3 | f z.1 ≠ z.2} : Set _).indicator (fun _ => (1 : ℝ)) := by
    ext z
    by_cases hz : f z.1 = z.2 <;> simp [loss, hz]
  rw [h]
  have hm : MeasurableSet {z : X × Fin 3 | f z.1 ≠ z.2} :=
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
  rw [integral_indicator hm]
  simp [Measure.real]

private noncomputable def empirical {Z : Type} (l : Z → ℝ) {n : ℕ} (s : Fin n → Z) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, l (s i)

private theorem empirical_measurable {Z : Type} [MeasurableSpace Z] {l : Z → ℝ}
    (hl : Measurable l) (n : ℕ) : Measurable (empirical l : (Fin n → Z) → ℝ) := by
  unfold empirical
  fun_prop

private theorem bounded_memLp {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {l : Z → ℝ} (hl : Measurable l) {C : ℝ} (hb : ∀ z, ‖l z‖ ≤ C) (p : ℝ≥0∞) :
    MemLp l p μ :=
  (memLp_top_of_bound hl.aestronglyMeasurable C (Eventually.of_forall hb)).mono_exponent le_top

/-- Independence of the coordinates gives the mean squared error bound for empirical loss. -/
private theorem empirical_error {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {l : Z → ℝ} (hl : Measurable l) (hb : ∀ z, 0 ≤ l z ∧ l z ≤ 1)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ s, (empirical l s - ∫ z, l z ∂μ) ^ 2 ∂Measure.pi (fun _ : Fin n => μ) ≤ (n : ℝ)⁻¹ := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hm := empirical_measurable hl n
  have hp : MemLp l 2 μ := bounded_memLp μ hl (fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb z).1] using (hb z).2) 2
  have he : ∫ s, empirical l s ∂ν = ∫ z, l z ∂μ := by
    unfold empirical
    rw [integral_const_mul, integral_finsetSum]
    · have hcomp (i : Fin n) : ∫ s, l (s i) ∂ν = ∫ z, l z ∂μ :=
        integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hl.aestronglyMeasurable
      simp_rw [hcomp]
      simp [hnR]
    · intro i _
      have hp' := measurePreserving_eval (fun _ : Fin n => μ) i
      exact (hp.comp_measurePreserving hp').integrable (by norm_num)
  rw [← he, ← variance_eq_integral hm.aemeasurable]
  unfold empirical
  rw [variance_const_mul]
  have heq : (fun s : Fin n → Z => ∑ i, l (s i)) = ∑ i : Fin n, fun s => l (s i) := by
    ext s
    rw [Finset.sum_apply]
  rw [heq]
  rw [variance_sum_pi (fun _ => hp)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance l μ ≤ 1 := (variance_le_expectation_sq hl.aestronglyMeasurable).trans
    (by
      convert integral_mono_of_nonneg (μ := μ) (f := fun z => (l z) ^ 2)
        (Eventually.of_forall fun z => sq_nonneg _) (integrable_const (1 : ℝ))
        (Eventually.of_forall fun z => by nlinarith [(hb z).1, (hb z).2]) using 1
      all_goals simp)
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * 1) := by gcongr
    _ = _ := by field_simp

private noncomputable def winner {S : Type} (e : ℕ → S → ℝ) (s : S) : ℕ → ℕ
  | 0 => 0
  | k+1 => if e (k+1) s ≤ e (winner e s k) s then k+1 else winner e s k

private theorem winner_le {S : Type} (e : ℕ → S → ℝ) (s : S) (k : ℕ) :
    winner e s k ≤ k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [winner]
    split <;> omega

private theorem winner_min {S : Type} (e : ℕ → S → ℝ) (s : S) (k : ℕ) :
    ∀ j ≤ k, e (winner e s k) s ≤ e j s := by
  induction k with
  | zero =>
      intro j hj
      have : j = 0 := by omega
      subst j
      exact le_refl _
  | succ k ih =>
      intro j hj
      rw [winner]
      split_ifs with h
      · rcases eq_or_lt_of_le hj with rfl | hj
        · exact le_refl _
        · exact h.trans (ih j (by omega))
      · rcases eq_or_lt_of_le hj with rfl | hj
        · exact le_of_not_ge h
        · exact ih j (by omega)

private theorem measurable_select {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
    {a : S → ℕ} {f : ℕ → S → Y} (ha : Measurable a) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun s => f (a s) s) :=
  (measurable_from_prod_countable_right (f := Function.uncurry f) hf).comp
    (ha.prodMk measurable_id)

private theorem winner_measurable {S : Type} [MeasurableSpace S] {e : ℕ → S → ℝ}
    (he : ∀ i, Measurable (e i)) (k : ℕ) : Measurable (fun s => winner e s k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [winner]
    exact Measurable.ite (measurableSet_le (he _) (measurable_select ih he)) measurable_const ih

private theorem risk_bounds {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3))
    [IsProbabilityMeasure ρ] (f : EuclideanSpace ℝ (Fin d) → Fin 3) :
    0 ≤ risk ρ f ∧ risk ρ f ≤ 1 := by
  rw [risk]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ))

private theorem risk_approx {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3))
    [IsProbabilityMeasure ρ] {f g : EuclideanSpace ℝ (Fin d) → Fin 3}
    (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 < ε)
    (h : (ρ.map Prod.fst) {x | g x ≠ f x} < ENNReal.ofReal ε) :
    risk ρ g < risk ρ f + ε := by
  let A := {z : EuclideanSpace ℝ (Fin d) × Fin 3 | f z.1 ≠ z.2}
  let B : Set (EuclideanSpace ℝ (Fin d) × Fin 3) := Prod.fst ⁻¹' {x | g x ≠ f x}
  have hB : ρ B < ENNReal.ofReal ε := by
    have hm : MeasurableSet {x | g x ≠ f x} := (measurableSet_eq_fun hg hf).compl
    rwa [Measure.map_apply measurable_fst hm] at h
  have hs : {z : EuclideanSpace ℝ (Fin d) × Fin 3 | g z.1 ≠ z.2} ⊆ A ∪ B := by
    intro z hz
    by_cases hgf : g z.1 = f z.1
    · left
      change f z.1 ≠ z.2
      rwa [← hgf]
    · exact Or.inr hgf
  calc
    risk ρ g ≤ (ρ A + ρ B).toReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hs).trans (measure_union_le _ _))
    _ < risk ρ f + ε := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact add_lt_add_right (by simpa [ENNReal.toReal_ofReal hε.le] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hB) _

private theorem proof_main : ∀ d : ℕ,
    ∃ f : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d) × Fin 3) → EuclideanSpace ℝ (Fin d) → Fin 3,
      (∀ n, Measurable (Function.uncurry (f n))) ∧
      ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3)) [IsProbabilityMeasure ρ],
        Tendsto (fun n => (∫ s, risk ρ (f n s) ∂(Measure.pi fun _ : Fin n => ρ)) - bayesRisk ρ)
          atTop (𝓝 0) := by
  classical
  intro d
  obtain ⟨g, hgm, hga⟩ := classifier_family (EuclideanSpace ℝ (Fin d))
  let e (n : ℕ) (j : ℕ) := empirical (loss (g j)) (n := n)
  -- The number of competitors grows, while its ratio to the sample size tends to zero.
  let w (n : ℕ) (s : Fin n → EuclideanSpace ℝ (Fin d) × Fin 3) := winner (e n) s (Nat.sqrt n)
  have hw n : Measurable (w n) :=
    winner_measurable (fun j => empirical_measurable (loss_measurable (hgm j)) n) _
  refine ⟨fun n s => g (w n s), fun n => ?_, ?_⟩
  · exact (measurable_from_prod_countable_right (f := Function.uncurry g) hgm).comp
      (((hw n).comp measurable_fst).prodMk measurable_snd)
  intro ρ _
  let ν (n : ℕ) := Measure.pi (fun _ : Fin n => ρ)
  let r := risk ρ ∘ g
  have hbdd : BddBelow (Set.range (fun f : {f : EuclideanSpace ℝ (Fin d) → Fin 3 // Measurable f} =>
    risk ρ f.val)) := ⟨0, by rintro _ ⟨f, rfl⟩; exact (risk_bounds ρ _).1⟩
  have hlow n s : bayesRisk ρ ≤ r (w n s) := ciInf_le hbdd ⟨_, hgm _⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hex : ∃ j, r j < bayesRisk ρ + 2 * δ := by
    have : Nonempty {f : EuclideanSpace ℝ (Fin d) → Fin 3 // Measurable f} :=
      ⟨⟨fun _ => 0, measurable_const⟩⟩
    obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt (f := fun f : {f : EuclideanSpace ℝ (Fin d) → Fin 3 //
      Measurable f} => risk ρ f.val) (show bayesRisk ρ < bayesRisk ρ + δ by linarith)
    obtain ⟨j, hj⟩ := hga (ρ.map Prod.fst) f.val f.property δ hδ
    exact ⟨j, by have := risk_approx ρ f.property (hgm j) hδ hj; change risk ρ (g j) < _; linarith⟩
  obtain ⟨j, hj⟩ := hex
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (64 / ε ^ 2))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKε : 64 / ε ^ 2 < (K : ℝ) := (le_max_right _ _).trans_lt hK
  refine ⟨max (K ^ 2) (j ^ 2), fun n hn => ?_⟩
  have hnK : K ≤ Nat.sqrt n := Nat.le_sqrt'.2 ((le_max_left _ _).trans hn)
  have hnj : j ≤ Nat.sqrt n := Nat.le_sqrt'.2 ((le_max_right _ _).trans hn)
  have hn0 : n ≠ 0 := by
    have : 1 < K := by exact_mod_cast hK1
    intro he
    simp [he] at hnK
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hsR : (K : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hnK
  have hsqR : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  let E (s : Fin n → EuclideanSpace ℝ (Fin d) × Fin 3) :=
    ∑ i ∈ Finset.range (Nat.sqrt n + 1), (e n i s - r i) ^ 2
  have hpoint s : r (w n s) ≤ r j + 2 * δ + 2 / δ * E s := by
    have hdev (i : ℕ) (hi : i ≤ Nat.sqrt n) : |e n i s - r i| ≤ δ + E s / δ := by
      have himem : i ∈ Finset.range (Nat.sqrt n + 1) := Finset.mem_range_succ_iff.mpr hi
      have hterm : (e n i s - r i) ^ 2 ≤ E s :=
        Finset.single_le_sum (f := fun u => (e n u s - r u) ^ 2)
          (fun _ _ => sq_nonneg _) himem
      have hh : |e n i s - r i| * δ ≤ (δ + E s / δ) * δ := by
        rw [add_mul, div_mul_cancel₀ _ hδ.ne']
        have hs := sq_abs (e n i s - r i)
        nlinarith [sq_nonneg (|e n i s - r i| - δ)]
      exact le_of_mul_le_mul_right hh hδ
    have h1 := (abs_le.mp (hdev (w n s) (winner_le _ _ _))).1
    have h2 := (abs_le.mp (hdev j hnj)).2
    have h3 : e n (w n s) s ≤ e n j s := winner_min _ _ _ _ hnj
    calc
      _ ≤ r j + 2 * (δ + E s / δ) := by linarith
      _ = _ := by ring
  have hEi (i : ℕ) : Integrable (fun s => (e n i s - r i) ^ 2) (ν n) := by
    apply (bounded_memLp (ν n) (l := fun s => (e n i s - r i) ^ 2)
      (by
        have := empirical_measurable (loss_measurable (hgm i)) n
        change Measurable (fun s => (_ - _) ^ 2)
        fun_prop) (C := 1) ?_ 1).integrable (by rfl)
    intro s
    have hl (a : Fin n) := loss_bounds (g i) (s a)
    have ha : 0 ≤ e n i s := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => (hl a).1)
    have hb : e n i s ≤ 1 := by
      change (n : ℝ)⁻¹ * _ ≤ _
      rw [← div_eq_inv_mul, div_le_iff₀ hnR, one_mul]
      simpa using (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hl a).2)
    have hr := risk_bounds ρ (g i)
    change 0 ≤ r i ∧ r i ≤ 1 at hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [ha, hb, hr.1, hr.2, mul_nonneg (show 0 ≤ 1 - (e n i s - r i) by linarith)
      (show 0 ≤ 1 + (e n i s - r i) by linarith)]
  have hEi' : Integrable E (ν n) := integrable_finsetSum _ fun i _ => hEi i
  have hE : ∫ s, E s ∂ν n ≤ (Nat.sqrt n + 1 : ℕ) * (n : ℝ)⁻¹ := by
    unfold E
    rw [integral_finsetSum _ (fun i _ => hEi i)]
    calc
      _ ≤ ∑ _i ∈ Finset.range (Nat.sqrt n + 1), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ => by
          have h := empirical_error ρ (loss_measurable (hgm i)) (loss_bounds (g i)) hn0
          rwa [loss_integral ρ (hgm i)] at h
      _ = _ := by simp
  have hratio : ((Nat.sqrt n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ 2 / K := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hnR (by linarith)]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Nat.sqrt n by positivity)
        (show 0 ≤ (Nat.sqrt n : ℝ) - K by linarith),
      mul_nonneg (show (0 : ℝ) ≤ Nat.sqrt n by positivity)
        (show 0 ≤ (Nat.sqrt n : ℝ) - 1 by linarith)]
  have hri : Integrable (fun s => r (w n s)) (ν n) :=
    (bounded_memLp (ν n) ((measurable_of_countable r).comp (hw n))
      (fun s => by
        have hr := risk_bounds ρ (g (w n s))
        change 0 ≤ r (w n s) ∧ r (w n s) ≤ 1 at hr
        simpa [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2) 1).integrable (by rfl)
  have hlower : bayesRisk ρ ≤ ∫ s, r (w n s) ∂ν n := by
    simpa using integral_mono (integrable_const (bayesRisk ρ)) hri (fun s => hlow n s)
  have hupper : ∫ s, r (w n s) ∂ν n ≤ r j + 2 * δ + 2 / δ * (2 / K) := by
    calc
      _ ≤ ∫ s, (r j + 2 * δ) + (2 / δ) * E s ∂ν n :=
        integral_mono hri ((integrable_const _).add (hEi'.const_mul _)) hpoint
      _ = r j + 2 * δ + 2 / δ * ∫ s, E s ∂ν n := by
        rw [integral_add (integrable_const _) (hEi'.const_mul _), integral_const_mul]
        simp
      _ ≤ _ := by gcongr; exact hE.trans hratio
  have hsmall : 2 / δ * (2 / (K : ℝ)) < ε / 2 := by
    have hK0 : (0 : ℝ) < K := by linarith
    rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hδ hK0)]
    dsimp [δ]
    have hε2 : 0 < ε ^ 2 := by positivity
    have hk : 64 < (K : ℝ) * ε ^ 2 := by
      rwa [div_lt_iff₀ hε2] at hKε
    nlinarith
  change dist ((∫ s, r (w n s) ∂ν n) - bayesRisk ρ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hlower)]
  dsimp [δ] at hj hupper hsmall
  linarith

end OMA.S_mo_441934

open OMA.S_mo_441934 in
theorem OMA.solution : type_of% @OMA.S_mo_441934.main := proof_main
