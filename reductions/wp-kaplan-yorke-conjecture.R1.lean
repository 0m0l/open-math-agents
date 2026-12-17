import OMAStatements.S_wp_kaplan_yorke_conjecture

-- Reduction wp-kaplan-yorke-conjecture.R1 of Kaplan–Yorke conjecture
-- Credit: @lejean2000
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction of the Kaplan–Yorke conjecture to the prevalent lower information dimension bounds in
dimension 2 (`H1`) and dimension at least 3 (`H2`).

The unconditional upper bound for the upper information dimension (`upper_bound`, proved inline
below) holds for every `C²` map `F` of `ℝⁿ`, every natural measure `μ` of `F` with Lyapunov
spectrum `lam`, and every `j` with `∑_{i<j} lam i ≥ 0 > ∑_{i≤j} lam i`: only the invariance of `μ`
(which follows from its basin being nonempty) and the compactness of its support are used. This is
the entropy form of the upper bounds of Ledrappier (Comm. Math. Phys. 81, 1981) and
Douady–Oesterlé (C. R. Acad. Sci. 290, 1980). Dimensions 0 and 1 are vacuous and are proved
directly in `main`.
-/

namespace OMA.R_wp_kaplan_yorke_conjecture_R1

open MeasureTheory Filter Topology OMA.S_wp_kaplan_yorke_conjecture

-- Surfaces (Young 1982 regime): for a prevalent C2 map of the plane, every natural measure with
-- exponents lam 0 ≥ 0 > lam 0 + lam 1 has lower information dimension at least 1 + lam 0 / |lam 1|.
def H1 : Prop :=
  IsPrevalent (n := 2) fun F =>
    ∀ μ : Measure (E 2), IsAttractorNaturalMeasure F.toFun μ →
      ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
        0 ≤ lam 0 → lam 0 + lam 1 < 0 →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            1 + lam 0 / |lam 1| - δ ≤ gridEntropy μ ε / Real.log (1 / ε)

-- Dimension at least 3: the prevalent lower bound for the information dimension.
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsPrevalent fun F : C2Map n =>
    ∀ μ : Measure (E n), IsAttractorNaturalMeasure F.toFun μ →
      ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
        ∀ j : ℕ, 1 ≤ j → j < n →
          0 ≤ ∑ i ∈ Finset.range j, lam i → ∑ i ∈ Finset.range (j + 1), lam i < 0 →
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              j + (∑ i ∈ Finset.range j, lam i) / |lam j| - δ ≤ gridEntropy μ ε / Real.log (1 / ε)

section Entropy

open Real

private lemma negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  simp only [negMulLog, neg_mul]
  have h1 : Real.log x ≤ Real.log (x + y) := Real.log_le_log hx' (by linarith)
  have h2 : Real.log y ≤ Real.log (x + y) := Real.log_le_log hy' (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hy]

private lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    negMulLog (∑ i ∈ s, y i) ≤ ∑ i ∈ s, negMulLog (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hys : ∀ i ∈ s, 0 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have := negMulLog_add_le hya (Finset.sum_nonneg hys)
    linarith [ih hys]

private lemma sum_negMulLog_le {ι : Type*} (t : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ t, 0 ≤ x i) :
    ∑ i ∈ t, negMulLog (x i) ≤
      negMulLog (∑ i ∈ t, x i) + (∑ i ∈ t, x i) * Real.log t.card := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  set N : ℝ := (t.card : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast ht.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / N) (p := x)
    (fun _ _ => by positivity) (by simp [Finset.sum_const, hNdef]; field_simp)
    (fun i hi => Set.mem_Ici.mpr (hx i hi))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  set S := ∑ i ∈ t, x i
  have hmul : negMulLog (1 / N * S) = S * negMulLog (1 / N) + 1 / N * negMulLog S := by
    rw [negMulLog_mul]
  have hinv : negMulLog (1 / N) = 1 / N * Real.log N := by
    simp [negMulLog, Real.log_inv]
  rw [hmul, hinv] at hJ
  have := mul_le_mul_of_nonneg_left hJ hN.le
  have e1 : N * (1 / N * ∑ i ∈ t, negMulLog (x i)) = ∑ i ∈ t, negMulLog (x i) := by
    field_simp
  have e2 : N * (S * (1 / N * Real.log N) + 1 / N * negMulLog S) =
      negMulLog S + S * Real.log N := by
    field_simp
    ring
  linarith

variable {α ι κ : Type*} [MeasurableSpace α]

private lemma measureReal_eq_sum (μ : Measure α) [IsFiniteMeasure μ] {f : α → ι} (s : Finset ι)
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (hs : μ (f ⁻¹' (s : Set ι))ᶜ = 0)
    {A : Set α} (hA : MeasurableSet A) :
    μ.real A = ∑ a ∈ s, μ.real (f ⁻¹' {a} ∩ A) := by
  classical
  have hdisj : (s : Set ι).PairwiseDisjoint fun a => f ⁻¹' {a} ∩ A := by
    intro a _ a' _ haa'
    refine Set.disjoint_left.mpr fun x hx hx' => haa' ?_
    have h1 : f x = a := hx.1
    have h2 : f x = a' := hx'.1
    rw [← h1, ← h2]
  have hU : (⋃ a ∈ s, f ⁻¹' {a} ∩ A) = A ∩ f ⁻¹' (s : Set ι) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨h2, h1 ▸ ha⟩
    · rintro ⟨h2, h1⟩
      exact ⟨f x, h1, rfl, h2⟩
  rw [← measureReal_biUnion_finset hdisj (fun a _ => (hf a).inter hA), hU]
  simp only [Measure.real, measure_inter_conull hs]

private theorem ent_le (μ : Measure α) [IsFiniteMeasure μ] {pa : α → ι} {sg : α → κ}
    (s : Finset ι) (t : Finset κ)
    (hpa : ∀ a, MeasurableSet (pa ⁻¹' {a})) (hsg : ∀ b, MeasurableSet (sg ⁻¹' {b}))
    (hs : μ (pa ⁻¹' (s : Set ι))ᶜ = 0) (ht : μ (sg ⁻¹' (t : Set κ))ᶜ = 0)
    (N : ι → ℕ) (hN1 : ∀ a ∈ s, 1 ≤ N a)
    (hN : ∀ a ∈ s, (t.filter fun b => μ (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) ≠ 0).card ≤ N a) :
    ∑ b ∈ t, negMulLog (μ.real (sg ⁻¹' {b})) ≤
      ∑ a ∈ s, negMulLog (μ.real (pa ⁻¹' {a})) +
        ∑ a ∈ s, μ.real (pa ⁻¹' {a}) * Real.log (N a) := by
  classical
  set p : ι → κ → ℝ := fun a b => μ.real (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) with hp
  have hp0 : ∀ a b, 0 ≤ p a b := fun a b => measureReal_nonneg
  have hcol : ∀ b, μ.real (sg ⁻¹' {b}) = ∑ a ∈ s, p a b := fun b =>
    measureReal_eq_sum μ s hpa hs (hsg b)
  have hrow : ∀ a, μ.real (pa ⁻¹' {a}) = ∑ b ∈ t, p a b := by
    intro a
    rw [measureReal_eq_sum μ t hsg ht (hpa a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hp, Set.inter_comm]
  have step1 : ∑ b ∈ t, negMulLog (μ.real (sg ⁻¹' {b})) ≤
      ∑ a ∈ s, ∑ b ∈ t, negMulLog (p a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hcol b]
    exact negMulLog_sum_le s _ fun a _ => hp0 a b
  have step2 : ∀ a ∈ s, ∑ b ∈ t, negMulLog (p a b) ≤
      negMulLog (μ.real (pa ⁻¹' {a})) + μ.real (pa ⁻¹' {a}) * Real.log (N a) := by
    intro a ha
    set T := t.filter fun b => μ (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) ≠ 0 with hT
    have hzero : ∀ b ∈ t, b ∉ T → p a b = 0 := by
      intro b hb hbT
      have : μ (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) = 0 := by
        by_contra h
        exact hbT (Finset.mem_filter.mpr ⟨hb, h⟩)
      simp [hp, Measure.real, this]
    have hsumT : ∑ b ∈ T, p a b = ∑ b ∈ t, p a b :=
      Finset.sum_subset (Finset.filter_subset _ _) hzero
    have hentT : ∑ b ∈ T, negMulLog (p a b) = ∑ b ∈ t, negMulLog (p a b) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hbT => ?_
      rw [hzero b hb hbT, negMulLog_zero]
    have hJ := sum_negMulLog_le T (p a) fun b _ => hp0 a b
    rw [hentT, hsumT, ← hrow a] at hJ
    have hlog : Real.log T.card ≤ Real.log (N a) := by
      rcases Nat.eq_zero_or_pos T.card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast hN1 a ha)
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN a ha)
    have := mul_le_mul_of_nonneg_left hlog (measureReal_nonneg (μ := μ) (s := pa ⁻¹' {a}))
    linarith
  calc ∑ b ∈ t, negMulLog (μ.real (sg ⁻¹' {b}))
      ≤ ∑ a ∈ s, ∑ b ∈ t, negMulLog (p a b) := step1
    _ ≤ ∑ a ∈ s, (negMulLog (μ.real (pa ⁻¹' {a})) +
          μ.real (pa ⁻¹' {a}) * Real.log (N a)) := Finset.sum_le_sum step2
    _ = _ := Finset.sum_add_distrib

private theorem ent_le' (μ : Measure α) [IsFiniteMeasure μ] {pa : α → ι} {sg : α → κ}
    (s : Finset ι) (t : Finset κ)
    (hpa : ∀ a, MeasurableSet (pa ⁻¹' {a})) (hsg : ∀ b, MeasurableSet (sg ⁻¹' {b}))
    (hs : μ (pa ⁻¹' (s : Set ι))ᶜ = 0) (ht : μ (sg ⁻¹' (t : Set κ))ᶜ = 0)
    (c : ι → ℝ) (hc0 : ∀ a ∈ s, 0 ≤ c a)
    (hc : ∀ a ∈ s, ((t.filter fun b => μ (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) ≠ 0).card : ℝ) ≤
      Real.exp (c a)) :
    ∑ b ∈ t, negMulLog (μ.real (sg ⁻¹' {b})) ≤
      ∑ a ∈ s, negMulLog (μ.real (pa ⁻¹' {a})) + ∑ a ∈ s, μ.real (pa ⁻¹' {a}) * c a := by
  classical
  set N : ι → ℕ := fun a => max 1 (t.filter fun b => μ (pa ⁻¹' {a} ∩ sg ⁻¹' {b}) ≠ 0).card
  have h := ent_le μ s t hpa hsg hs ht N (fun a _ => le_max_left _ _) (fun a _ => le_max_right _ _)
  have hlog : ∀ a ∈ s, Real.log (N a) ≤ c a := by
    intro a ha
    have hN : ((N a : ℕ) : ℝ) ≤ Real.exp (c a) := by
      simp only [N, Nat.cast_max, Nat.cast_one, max_le_iff]
      exact ⟨Real.one_le_exp (hc0 a ha), hc a ha⟩
    have hN1 : (0 : ℝ) < N a := by
      have : 1 ≤ N a := le_max_left _ _
      exact_mod_cast this
    calc Real.log (N a) ≤ Real.log (Real.exp (c a)) := Real.log_le_log hN1 hN
      _ = c a := Real.log_exp _
  have : ∑ a ∈ s, μ.real (pa ⁻¹' {a}) * Real.log (N a) ≤ ∑ a ∈ s, μ.real (pa ⁻¹' {a}) * c a :=
    Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hlog a ha) measureReal_nonneg
  linarith

end Entropy

section UpperBound

open Real Module

private lemma cell_fiber_eq {n : ℕ} (ε : ℝ) (k : Fin n → ℤ) :
    {x : E n | ∀ i, ⌊x i / ε⌋ = k i} = (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k} := by
  ext x
  simp [funext_iff]

private lemma measurable_cell {n : ℕ} (ε : ℝ) :
    Measurable (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h : Continuous fun x : E n => x i / ε := by fun_prop
  exact Int.measurable_floor.comp h.measurable

private lemma measurableSet_cell {n : ℕ} (ε : ℝ) (k : Fin n → ℤ) :
    MeasurableSet ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) :=
  measurable_cell ε (measurableSet_singleton k)

private lemma abs_sub_lt_of_cell_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : E n}
    (h : (fun i : Fin n => ⌊x i / ε⌋) = (fun i => ⌊y i / ε⌋)) (i : Fin n) : |x i - y i| < ε := by
  have h1 : ⌊x i / ε⌋ = ⌊y i / ε⌋ := congrFun h i
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h2
  exact h2

private lemma norm_sub_le_of_cell_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : E n}
    (h : (fun i : Fin n => ⌊x i / ε⌋) = (fun i => ⌊y i / ε⌋)) : ‖x - y‖ ≤ Real.sqrt n * ε := by
  rw [EuclideanSpace.norm_eq]
  have hle : ∑ i, ‖(x - y) i‖ ^ 2 ≤ n * ε ^ 2 := by
    have : ∀ i, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
      intro i
      have h3 := abs_sub_lt_of_cell_eq hε h i
      have : ‖(x - y) i‖ = |x i - y i| := by simp [Real.norm_eq_abs]
      rw [this]
      have h4 : 0 ≤ |x i - y i| := abs_nonneg _
      nlinarith
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = n * ε ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(x - y) i‖ ^ 2) ≤ Real.sqrt (n * ε ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt n * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε.le]

private lemma cell_fiber_eq_preimage {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n → ℤ) :
    (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico ((k i : ℝ) * ε) ((k i + 1) * ε)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]

private lemma volume_cell {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n → ℤ) :
    volume ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) = ENNReal.ofReal ε ^ n := by
  rw [cell_fiber_eq_preimage hε,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Ico]
  have : ∀ i : Fin n, ((k i : ℝ) + 1) * ε - k i * ε = ε := fun i => by ring
  simp [this]

private lemma finite_cell_image {n : ℕ} {ε : ℝ} (hε : 0 < ε) {K : Set (E n)}
    (hK : Bornology.IsBounded K) : ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K).Finite := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine (Set.finite_Icc (fun _ : Fin n => ⌊-R / ε⌋) (fun _ => ⌊R / ε⌋)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa using hR hx
  have hi : ∀ i, |x i| ≤ R := fun i => (PiLp.norm_apply_le x i).trans hxR
  refine ⟨fun i => Int.floor_mono ?_, fun i => Int.floor_mono ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (x i), hi i]) hε.le
  · exact div_le_div_of_nonneg_right (by linarith [le_abs_self (x i), hi i]) hε.le

private lemma measure_compl_cell_preimage_eq_zero {n : ℕ} {μ : Measure (E n)} {K : Set (E n)}
    (hμK : μ Kᶜ = 0) {ε : ℝ} {s : Finset (Fin n → ℤ)}
    (hs : (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K ⊆ ↑s) :
    μ ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' (s : Set (Fin n → ℤ)))ᶜ = 0 := by
  refine measure_mono_null (fun x hx => ?_) hμK
  intro hxK
  exact hx (hs ⟨x, hxK, rfl⟩)

private lemma gridEntropy_eq_sum {n : ℕ} (μ : Measure (E n)) {K : Set (E n)} (hμK : μ Kᶜ = 0)
    {ε : ℝ} {s : Finset (Fin n → ℤ)}
    (hs : (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K ⊆ ↑s) :
    gridEntropy μ ε =
      ∑ k ∈ s, negMulLog (μ.real ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k})) := by
  unfold gridEntropy
  simp_rw [cell_fiber_eq]
  refine tsum_eq_sum fun k hk => ?_
  have h0 : μ ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hμK
    intro hxK
    have : (fun i : Fin n => ⌊x i / ε⌋) = k := hx
    exact hk (this ▸ hs ⟨x, hxK, rfl⟩)
  simp [Measure.real, h0]

private lemma sum_measureReal_cell {n : ℕ} (μ : Measure (E n)) [IsProbabilityMeasure μ]
    {K : Set (E n)} (hμK : μ Kᶜ = 0) {ε : ℝ} {s : Finset (Fin n → ℤ)}
    (hs : (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K ⊆ ↑s) :
    ∑ k ∈ s, μ.real ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) = 1 := by
  have := measureReal_eq_sum μ s (measurableSet_cell ε)
    (measure_compl_cell_preimage_eq_zero hμK hs) MeasurableSet.univ
  simp only [Set.inter_univ, probReal_univ] at this
  exact this.symm

private lemma floor_div_mem {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ⌊y / b⌋ = ⌊(⌊y / a⌋ : ℝ) * a / b⌋ ∨ ⌊y / b⌋ = ⌊(⌊y / a⌋ : ℝ) * a / b⌋ + 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set k : ℤ := ⌊y / a⌋
  have hk1 : (k : ℝ) * a ≤ y := by
    have := Int.floor_le (y / a)
    rwa [le_div_iff₀ ha] at this
  have hk2 : y < ((k : ℝ) + 1) * a := by
    have := Int.lt_floor_add_one (y / a)
    rwa [div_lt_iff₀ ha] at this
  set c : ℝ := (k : ℝ) * a / b
  have h1 : ⌊c⌋ ≤ ⌊y / b⌋ := Int.floor_mono (div_le_div_of_nonneg_right hk1 hb.le)
  have h2 : y / b < c + 1 := by
    have : y / b < ((k : ℝ) + 1) * a / b := div_lt_div_of_pos_right hk2 hb
    have h3 : ((k : ℝ) + 1) * a / b = c + a / b := by simp only [c]; ring
    have h4 : a / b ≤ 1 := (div_le_one hb).mpr hab
    linarith
  have h5 : ⌊y / b⌋ - 1 ≤ ⌊c⌋ := by
    rw [Int.le_floor]
    have := Int.floor_le (y / b)
    push_cast
    linarith
  omega

private lemma cell_mem_image {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : E n) :
    (fun i : Fin n => ⌊x i / b⌋) ∈ (Finset.univ : Finset (Fin n → Fin 2)).image
      (fun e i => ⌊((⌊x i / a⌋ : ℤ) : ℝ) * a / b⌋ + ((e i : ℕ) : ℤ)) := by
  classical
  rw [Finset.mem_image]
  refine ⟨fun i => if ⌊x i / b⌋ = ⌊((⌊x i / a⌋ : ℤ) : ℝ) * a / b⌋ then 0 else 1,
    Finset.mem_univ _, ?_⟩
  funext i
  rcases floor_div_mem (y := x i) ha hab with h | h
  · simp [h]
  · simp [h]

private lemma card_filter_le_two_pow {n : ℕ} (μ : Measure (E n)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (k : Fin n → ℤ) (t : Finset (Fin n → ℤ)) :
    (t.filter fun k' =>
      μ ((fun (x : E n) (i : Fin n) => ⌊x i / a⌋) ⁻¹' {k} ∩
        (fun (x : E n) (i : Fin n) => ⌊x i / b⌋) ⁻¹' {k'}) ≠ 0).card ≤ 2 ^ n := by
  classical
  set I := (Finset.univ : Finset (Fin n → Fin 2)).image
      (fun e (i : Fin n) => ⌊((k i : ℤ) : ℝ) * a / b⌋ + ((e i : ℕ) : ℤ))
  have hsub : (t.filter fun k' =>
      μ ((fun (x : E n) (i : Fin n) => ⌊x i / a⌋) ⁻¹' {k} ∩
        (fun (x : E n) (i : Fin n) => ⌊x i / b⌋) ⁻¹' {k'}) ≠ 0) ⊆ I := by
    intro k' hk'
    obtain ⟨x, hx1, hx2⟩ := nonempty_of_measure_ne_zero (Finset.mem_filter.mp hk').2
    have h1 : (fun i : Fin n => ⌊x i / a⌋) = k := hx1
    have h2 : (fun i : Fin n => ⌊x i / b⌋) = k' := hx2
    have := cell_mem_image ha hab x
    have h1i : ∀ i, ⌊x i / a⌋ = k i := congrFun h1
    simp_rw [h1i] at this
    rwa [h2] at this
  calc _ ≤ I.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n → Fin 2)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

private theorem gridEntropy_le_of_le {n : ℕ} (μ : Measure (E n)) [IsProbabilityMeasure μ]
    {K : Set (E n)} (hK : Bornology.IsBounded K) (hμK : μ Kᶜ = 0) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : gridEntropy μ b ≤ gridEntropy μ a + n * Real.log 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let cell : ℝ → E n → (Fin n → ℤ) := fun ε x i => ⌊x i / ε⌋
  set s := (finite_cell_image ha hK).toFinset
  set t := (finite_cell_image hb hK).toFinset
  have hs : cell a '' K ⊆ ↑s := by simp [s, cell]
  have ht : cell b '' K ⊆ ↑t := by simp [t, cell]
  rw [gridEntropy_eq_sum μ hμK hs, gridEntropy_eq_sum μ hμK ht]
  have key := ent_le μ s t (measurableSet_cell a) (measurableSet_cell b)
    (measure_compl_cell_preimage_eq_zero hμK hs) (measure_compl_cell_preimage_eq_zero hμK ht)
    (fun _ => 2 ^ n) (fun _ _ => Nat.one_le_two_pow)
    (fun k _ => card_filter_le_two_pow μ ha hab k t)
  have hsum : ∑ k ∈ s, μ.real (cell a ⁻¹' {k}) * Real.log ((2 ^ n : ℕ) : ℝ) = n * Real.log 2 := by
    rw [← Finset.sum_mul, sum_measureReal_cell μ hμK hs]
    push_cast
    rw [Real.log_pow]
    ring
  linarith

private theorem exists_frame {n : ℕ} (hn0 : 0 < n) (T : E n →ₗ[ℝ] E n) (hT : Function.Injective T) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (E n), ∀ (i : Fin n) (u : E n),
      |inner ℝ (e i) (T u)| ≤ T.singularValues i * ‖u‖ := by
  have hn : finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  set hS := T.isSymmetric_adjoint_comp_self
  set v := hS.eigenvectorBasis hn
  set lam := hS.eigenvalues hn
  set sg : Fin n → ℝ := fun i => T.singularValues i
  have hsg2 : ∀ i, sg i ^ 2 = lam i := fun i => T.sq_singularValues_fin hn i
  have hpos : ∀ i, 0 < sg i := fun i =>
    (T.injective_iff_forall_lt_finrank_singularValues_pos.mp hT) i (lt_of_lt_of_eq i.2 hn.symm)
  have hTv : ∀ i (u : E n), inner ℝ (T (v i)) (T u) = lam i * inner ℝ (v i) u := by
    intro i u
    rw [← LinearMap.adjoint_inner_left]
    have h := hS.apply_eigenvectorBasis hn i
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    rw [h, real_inner_smul_left]
    rfl
  set e : Fin n → E n := fun i => (sg i)⁻¹ • T (v i)
  have he : ∀ i (u : E n), inner ℝ (e i) (T u) = sg i * inner ℝ (v i) u := by
    intro i u
    simp only [e, real_inner_smul_left, hTv, ← hsg2]
    have := (hpos i).ne'
    field_simp
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [show e k = (sg k)⁻¹ • T (v k) from rfl, real_inner_smul_right, he,
      orthonormal_iff_ite.mp v.orthonormal i k]
    split_ifs with h
    · subst h
      have := (hpos i).ne'
      field_simp
    · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let B := basisOfOrthonormalOfCardEqFinrank hon (by simp [hn])
  have hB : (B : Fin n → E n) = e := coe_basisOfOrthonormalOfCardEqFinrank hon _
  refine ⟨B.toOrthonormalBasis (hB ▸ hon), fun i u => ?_⟩
  have hcoe : (B.toOrthonormalBasis (hB ▸ hon)) i = e i := by
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact congrFun hB i
  rw [hcoe, he, abs_mul, abs_of_pos (hpos i)]
  have h1 := abs_real_inner_le_norm (v i) u
  rw [v.orthonormal.1 i, one_mul] at h1
  exact mul_le_mul_of_nonneg_left h1 (hpos i).le

private lemma volume_box {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (E n)) (p : E n)
    (a : Fin n → ℝ) :
    volume {z : E n | ∀ i, |inner ℝ (e i) (z - p)| ≤ a i} = ∏ i, ENNReal.ofReal (2 * a i) := by
  have hset : {z : E n | ∀ i, |inner ℝ (e i) (z - p)| ≤ a i} =
      (fun z => e.repr (z - p)) ⁻¹'
        (WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Icc (-a i) (a i))) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    rw [← OrthonormalBasis.repr_apply_apply]
  have hmp : MeasurePreserving (fun z : E n => e.repr (z - p)) volume volume :=
    e.measurePreserving_repr.comp (measurePreserving_sub_right volume p)
  rw [hset, hmp.measure_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage,
    volume_pi_pi]
  · simp only [Real.volume_Icc]
    congr 1
    funext i
    ring_nf
  · exact (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet
  · exact ((MeasurableSet.univ_pi fun i => measurableSet_Icc).preimage
      (PiLp.volume_preserving_ofLp (Fin n)).measurable).nullMeasurableSet

private theorem card_le_prod {n : ℕ} (hn0 : 0 < n) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (T : E n →L[ℝ] E n) (hT : Function.Injective T) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, (T : E n →ₗ[ℝ] E n).singularValues i ≤ b i)
    (G : E n → E n) (x₀ : E n) (C : Set (E n)) (hC : ∀ y ∈ C, ‖y - x₀‖ ≤ Real.sqrt n * ε)
    (hG : ∀ y ∈ C, ‖G y - G x₀ - T (y - x₀)‖ ≤ s)
    (Λ : Finset (Fin n → ℤ)) (hΛ : ∀ k ∈ Λ, ∃ y ∈ C, (fun i : Fin n => ⌊G y i / s⌋) = k) :
    (Λ.card : ℝ) ≤ ∏ i, (2 * (Real.sqrt n * ε * b i / s + 1 + Real.sqrt n)) := by
  let cell : ℝ → E n → (Fin n → ℤ) := fun t x i => ⌊x i / t⌋
  obtain ⟨e, he⟩ := exists_frame hn0 (T : E n →ₗ[ℝ] E n) hT
  have hb0 : ∀ i, 0 ≤ b i := fun i => (LinearMap.singularValues_nonneg _ _).trans (hb i)
  set a : Fin n → ℝ := fun i => Real.sqrt n * ε * b i + s + Real.sqrt n * s with ha
  set R := {z : E n | ∀ i, |inner ℝ (e i) (z - G x₀)| ≤ a i}
  have hsub : ∀ k ∈ Λ, cell s ⁻¹' {k} ⊆ R := by
    intro k hk z hz
    obtain ⟨y, hyC, hyk⟩ := hΛ k hk
    have hz' : cell s z = cell s (G y) := Eq.trans hz hyk.symm
    have h1 : ‖z - G y‖ ≤ Real.sqrt n * s := norm_sub_le_of_cell_eq hs hz'
    have h2 := hG y hyC
    have h3 := hC y hyC
    intro i
    have hdec : z - G x₀ = T (y - x₀) + (G y - G x₀ - T (y - x₀)) + (z - G y) := by abel
    have hunit : ‖e i‖ = 1 := e.orthonormal.1 i
    have i1 := he i (y - x₀)
    have i2 := abs_real_inner_le_norm (e i) (G y - G x₀ - T (y - x₀))
    have i3 := abs_real_inner_le_norm (e i) (z - G y)
    rw [hunit, one_mul] at i2 i3
    have i4 : (T : E n →ₗ[ℝ] E n).singularValues i * ‖y - x₀‖ ≤ b i * (Real.sqrt n * ε) :=
      mul_le_mul (hb i) h3 (norm_nonneg _) (hb0 i)
    rw [hdec, inner_add_right, inner_add_right]
    have i5 := abs_add_le (inner ℝ (e i) (T (y - x₀)) + inner ℝ (e i) (G y - G x₀ - T (y - x₀)))
      (inner ℝ (e i) (z - G y))
    have i6 := abs_add_le (inner ℝ (e i) (T (y - x₀))) (inner ℝ (e i) (G y - G x₀ - T (y - x₀)))
    have i1' : |inner ℝ (e i) (T (y - x₀))| ≤
        (T : E n →ₗ[ℝ] E n).singularValues i * ‖y - x₀‖ := i1
    simp only [ha]
    nlinarith
  have hvol : ∑ k ∈ Λ, volume (cell s ⁻¹' {k}) ≤ volume R := by
    rw [← measure_biUnion_finset ((Set.pairwiseDisjoint_fiber _ _).subset (Set.subset_univ _))
      (fun k _ => measurableSet_cell s k)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  simp only [cell, volume_cell hs, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [volume_box] at hvol
  have ha0 : ∀ i, 0 ≤ 2 * a i := fun i => by
    have := hb0 i
    have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have := hε.le
    simp only [ha]
    positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => ha0 i), ← ENNReal.ofReal_pow hs.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => ha0 i)] at hvol
  have hsn : 0 < s ^ n := pow_pos hs n
  have hprod : ∏ i, (2 * (Real.sqrt n * ε * b i / s + 1 + Real.sqrt n)) =
      (∏ i, (2 * a i)) / s ^ n := by
    rw [eq_div_iff hsn.ne', ← Fin.prod_const n s, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ha]
    field_simp
  rw [hprod, le_div_iff₀ hsn]
  exact hvol

private theorem singularValues_le_opNorm {n : ℕ} (T : E n →L[ℝ] E n) (i : ℕ) :
    (T : E n →ₗ[ℝ] E n).singularValues i ≤ ‖T‖ := by
  have hn : finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  rcases lt_or_ge i n with hi | hi
  · set T' : E n →ₗ[ℝ] E n := ↑T
    set hS := T'.isSymmetric_adjoint_comp_self
    set v := hS.eigenvectorBasis hn
    have h2 := T'.sq_singularValues_fin hn ⟨i, hi⟩
    have hTv : inner ℝ (T' (v ⟨i, hi⟩)) (T' (v ⟨i, hi⟩)) = hS.eigenvalues hn ⟨i, hi⟩ := by
      rw [← LinearMap.adjoint_inner_left]
      have h := hS.apply_eigenvectorBasis hn ⟨i, hi⟩
      simp only [LinearMap.coe_comp, Function.comp_apply] at h
      rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, v.orthonormal.1]
      simp
    rw [real_inner_self_eq_norm_sq] at hTv
    have hle : ‖T' (v ⟨i, hi⟩)‖ ≤ ‖T‖ := by
      have := T.le_opNorm (v ⟨i, hi⟩)
      rw [v.orthonormal.1, mul_one] at this
      exact this
    have h0 := T'.singularValues_nonneg i
    have h3 : (T'.singularValues i) ^ 2 ≤ ‖T‖ ^ 2 := by
      rw [show (T'.singularValues i) = T'.singularValues ((⟨i, hi⟩ : Fin n) : ℕ) from rfl, h2,
        ← hTv]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    by_contra hlt
    have hlt' := not_le.mp hlt
    nlinarith [norm_nonneg T]
  · rw [LinearMap.singularValues_of_finrank_le _ (hn.le.trans hi)]
    exact norm_nonneg _

private lemma contDiff_iterate {n : ℕ} {F : E n → E n} (hF : ContDiff ℝ 2 F) (m : ℕ) :
    ContDiff ℝ 2 F^[m] := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    rw [Function.iterate_succ]
    exact ih.comp hF

private lemma fderiv_iterate_succ {n : ℕ} {F : E n → E n} (hF : Differentiable ℝ F) (m : ℕ)
    (x : E n) :
    fderiv ℝ F^[m + 1] x = (fderiv ℝ F^[m] (F x)).comp (fderiv ℝ F x) := by
  rw [Function.iterate_succ]
  exact fderiv_comp x ((hF.iterate m) (F x)) (hF x)

private lemma norm_fderiv_iterate_le {n : ℕ} {F : E n → E n} (hF : Differentiable ℝ F) {L : ℝ}
    (hL : 0 ≤ L) :
    ∀ (m : ℕ) (x : E n), (∀ k < m, ‖fderiv ℝ F (F^[k] x)‖ ≤ L) →
      ‖fderiv ℝ F^[m] x‖ ≤ L ^ m := by
  intro m
  induction m with
  | zero =>
    intro x _
    simp only [Function.iterate_zero, pow_zero]
    rw [fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    intro x hx
    rw [fderiv_iterate_succ hF, pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (ih (F x) fun k hk => ?_) (by simpa using hx 0 (by omega)) (norm_nonneg _)
      (pow_nonneg hL _)
    have := hx (k + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

private lemma injective_fderiv_iterate {n : ℕ} {F : E n → E n} (hF : Differentiable ℝ F) :
    ∀ (m : ℕ) (x : E n), (∀ k < m, Function.Injective (fderiv ℝ F (F^[k] x))) →
      Function.Injective (fderiv ℝ F^[m] x) := by
  intro m
  induction m with
  | zero =>
    intro x _
    simp only [Function.iterate_zero]
    rw [fderiv_id]
    exact Function.injective_id
  | succ m ih =>
    intro x hx
    rw [fderiv_iterate_succ hF, ContinuousLinearMap.coe_comp]
    have h0 : Function.Injective (fderiv ℝ F x) := by simpa using hx 0 (by omega)
    refine Function.Injective.comp (ih (F x) fun k hk => ?_) h0
    have := hx (k + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

private lemma map_iterate_eq {n : ℕ} {F : E n → E n} (hF : Measurable F) {μ : Measure (E n)}
    (hμ : Measure.map F μ = μ) (m : ℕ) : Measure.map F^[m] μ = μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ, ← Measure.map_map (hF.iterate m) hF, hμ, ih]

private lemma core_subset {n : ℕ} (F : E n → E n) (K : Set (E n)) :
    (⋂ k : ℕ, F^[k] ⁻¹' K) ⊆ K := fun x hx => by
  simpa using Set.mem_iInter.mp hx 0

private lemma mapsTo_core {n : ℕ} (F : E n → E n) (K : Set (E n)) {x : E n}
    (hx : x ∈ ⋂ k : ℕ, F^[k] ⁻¹' K) :
    F x ∈ ⋂ k : ℕ, F^[k] ⁻¹' K := by
  refine Set.mem_iInter.mpr fun k => ?_
  have := Set.mem_iInter.mp hx (k + 1)
  simpa [Function.iterate_succ_apply] using this

private lemma isCompact_core {n : ℕ} {F : E n → E n} (hF : Continuous F) {K : Set (E n)}
    (hK : IsCompact K) :
    IsCompact (⋂ k : ℕ, F^[k] ⁻¹' K) :=
  hK.of_isClosed_subset (isClosed_iInter fun k => hK.isClosed.preimage (hF.iterate k))
    (core_subset F K)

private lemma measure_compl_core {n : ℕ} {F : E n → E n} (hF : Continuous F) {μ : Measure (E n)}
    (hμ : Measure.map F μ = μ) {K : Set (E n)} (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    μ (⋂ k : ℕ, F^[k] ⁻¹' K)ᶜ = 0 := by
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun k => ?_
  rw [← Set.preimage_compl, ← Measure.map_apply (hF.iterate k).measurable
    hK.isClosed.isOpen_compl.measurableSet, map_iterate_eq hF.measurable hμ]
  exact hμK

private theorem exists_taylor_bound {n : ℕ} {G : E n → E n} (hG : ContDiff ℝ 2 G) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall (0 : E n) R, ∀ y ∈ Metric.closedBall (0 : E n) R,
      ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hD1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hcont := hD1.continuous_fderiv (by norm_num)
  have hcn : Continuous fun z => ‖fderiv ℝ (fderiv ℝ G) z‖ := by
    exact continuous_norm.comp hcont
  obtain ⟨M₀, hM₀'⟩ := ((isCompact_closedBall (0 : E n) R).image hcn).isBounded.bddAbove
  have hM₀ : ∀ w ∈ Metric.closedBall (0 : E n) R, ‖fderiv ℝ (fderiv ℝ G) w‖ ≤ M₀ :=
    fun w hw => hM₀' ⟨w, hw, rfl⟩
  set M := max M₀ 0
  refine ⟨M, le_max_right _ _, fun x hx y hy => ?_⟩
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hD1d : Differentiable ℝ (fderiv ℝ G) := hD1.differentiable one_ne_zero
  have hconv := convex_closedBall (0 : E n) R
  have hlip : ∀ z ∈ Metric.closedBall (0 : E n) R,
      ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ M * ‖z - x‖ := fun z hz =>
    hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hD1d w)
      (fun w hw => (hM₀ w hw).trans (le_max_left _ _)) hx hz
  have hseg : segment ℝ x y ⊆ Metric.closedBall (0 : E n) R := hconv.segment_subset hx hy
  have hsegn : ∀ z ∈ segment ℝ x y, ‖z - x‖ ≤ ‖y - x‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have : a • x + b • y - x = b • (y - x) := by
      rw [show a = 1 - b by linarith]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (f := G)
    (φ := fderiv ℝ G x) (C := M * ‖y - x‖) (fun w _ => hGd w)
    (fun z hz => (hlip z (hseg hz)).trans
      (mul_le_mul_of_nonneg_left (hsegn z hz) (le_max_right _ _)))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc _ ≤ M * ‖y - x‖ * ‖y - x‖ := this
    _ = M * ‖y - x‖ ^ 2 := by ring

private lemma one_lt_arg {n : ℕ} {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    1 < 2 * (Real.sqrt n * x / r + 1 + Real.sqrt n) := by
  have : 0 ≤ Real.sqrt n * x / r := by positivity
  have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  linarith

private lemma Φ_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ∑ i : Fin n, Real.log (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n)) :=
  Finset.sum_nonneg fun i _ => (Real.log_pos (one_lt_arg hr (hb i))).le

private lemma exp_Φ {n : ℕ} {r : ℝ} (hr : 0 < r) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Real.exp (∑ i : Fin n, Real.log (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n))) =
      ∏ i : Fin n, (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log (by linarith [one_lt_arg (n := n) hr (hb i)])

private theorem one_step {n : ℕ} (hn0 : 0 < n) {F : E n → E n} (hF : ContDiff ℝ 2 F)
    {μ : Measure (E n)} [IsProbabilityMeasure μ] (hinv : Measure.map F μ = μ)
    {K₀ : Set (E n)} (hK₀ : IsCompact K₀) (hμK₀ : μ K₀ᶜ = 0) (hmaps : Set.MapsTo F K₀ K₀)
    (hinj : ∀ x ∈ K₀, Function.Injective (fderiv ℝ F x))
    {L : ℝ} (hL1 : 1 ≤ L) (hL : ∀ x ∈ K₀, ‖fderiv ℝ F x‖ ≤ L)
    (m : ℕ) {r : ℝ} (hr0 : 0 < r)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (Gd : Set (E n)) (hGd : Gd ⊆ K₀)
    (hGb : ∀ x ∈ Gd, ∀ i : Fin n, sv F m x i ≤ b i)
    (Ed : Set (E n)) (hEd : Ed ⊆ Gd) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      gridEntropy μ (r * ε) ≤
        gridEntropy μ ε +
          (∑ i : Fin n, Real.log (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n))) +
          (1 - μ.real Ed) *
            (∑ _i : Fin n, Real.log (2 * (Real.sqrt n * L ^ m / r + 1 + Real.sqrt n))) := by
  classical
  let cell : ℝ → E n → (Fin n → ℤ) := fun t x i => ⌊x i / t⌋
  let Φ : (Fin n → ℝ) → ℝ := fun bb =>
    ∑ i : Fin n, Real.log (2 * (Real.sqrt n * bb i / r + 1 + Real.sqrt n))
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hFc : Continuous F := hF.continuous
  set G := F^[m] with hGdef
  have hGc : Continuous G := hFc.iterate m
  have hGC2 : ContDiff ℝ 2 G := contDiff_iterate hF m
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall 0
  obtain ⟨M, hM0, hM⟩ := exists_taylor_bound hGC2 (R₀ + 1)
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  refine ⟨min (1 / Real.sqrt n) (r / (n * (M + 1))), lt_min (by positivity) (by positivity),
    fun ε hε hεle => ?_⟩
  have hε1 : Real.sqrt n * ε ≤ 1 := by
    have := (min_le_left _ _).trans' hεle
    rw [le_div_iff₀ hsqn] at this
    linarith
  have hε2 : M * (n * ε ^ 2) ≤ r * ε := by
    have h := (min_le_right _ _).trans' hεle
    rw [le_div_iff₀ (by positivity)] at h
    have : M * (n * ε) ≤ r := by nlinarith
    nlinarith
  set s := r * ε with hsdef
  have hs : 0 < s := by positivity
  set S := (finite_cell_image hε hK₀.isBounded).toFinset
  set T := (finite_cell_image hs hK₀.isBounded).toFinset
  have hS : cell ε '' K₀ ⊆ ↑S := by simp [S, cell]
  have hT : cell s '' K₀ ⊆ ↑T := by simp [T, cell]
  set sg : E n → (Fin n → ℤ) := fun x => cell s (G x) with hsg
  have hsgm : ∀ k, MeasurableSet (sg ⁻¹' {k}) := fun k =>
    (measurableSet_cell s k).preimage hGc.measurable
  have hGmaps : Set.MapsTo G K₀ K₀ := hmaps.iterate m
  have htnull : μ (sg ⁻¹' (T : Set (Fin n → ℤ)))ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) hμK₀
    intro hxK
    exact hx (hT ⟨G x, hGmaps hxK, rfl⟩)
  have hGinv : Measure.map G μ = μ := map_iterate_eq hFc.measurable hinv m
  have hlhs : gridEntropy μ s = ∑ k ∈ T, negMulLog (μ.real (sg ⁻¹' {k})) := by
    rw [gridEntropy_eq_sum μ hμK₀ hT]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Measure.real]
    rw [show sg ⁻¹' {k} = G ⁻¹' (cell s ⁻¹' {k}) from rfl,
      ← Measure.map_apply hGc.measurable (measurableSet_cell s k), hGinv]
  set good : (Fin n → ℤ) → Prop := fun a => (cell ε ⁻¹' {a} ∩ Gd).Nonempty
  set c : (Fin n → ℤ) → ℝ := fun a => if good a then Φ b else Φ (fun _ => L ^ m)
  have hLm : 0 ≤ L ^ m := pow_nonneg (by linarith) m
  have hΦb : 0 ≤ Φ b := Φ_nonneg hr0 hb0
  have hΦL : 0 ≤ Φ (fun _ => L ^ m) := Φ_nonneg hr0 (fun _ => hLm)
  have hc0 : ∀ a ∈ S, 0 ≤ c a := fun a _ => by
    simp only [c]
    split_ifs
    · exact hΦb
    · exact hΦL
  have hcount : ∀ a ∈ S, ((T.filter fun k => μ (cell ε ⁻¹' {a} ∩ sg ⁻¹' {k}) ≠ 0).card : ℝ) ≤
      Real.exp (c a) := by
    intro a ha
    obtain ⟨x₀, hx₀a, hx₀K, bb, hbb0, hbb, hca⟩ : ∃ x₀, cell ε x₀ = a ∧ x₀ ∈ K₀ ∧
        ∃ bb : Fin n → ℝ, (∀ i, 0 ≤ bb i) ∧
          (∀ i : Fin n, sv F m x₀ i ≤ bb i) ∧ c a = Φ bb := by
      by_cases hg : good a
      · obtain ⟨x₀, hx₀a, hx₀G⟩ := id hg
        exact ⟨x₀, hx₀a, hGd hx₀G, b, hb0, hGb x₀ hx₀G, by simp [c, good, hg]⟩
      · have : a ∈ cell ε '' K₀ := by simpa [S, cell] using ha
        obtain ⟨x₀, hx₀K, hx₀a⟩ := this
        refine ⟨x₀, hx₀a, hx₀K, fun _ => L ^ m, fun _ => hLm, fun i => ?_, by simp [c, hg]⟩
        refine (singularValues_le_opNorm _ _).trans ?_
        refine norm_fderiv_iterate_le hFd (by linarith) m x₀ fun k _ => hL _ ?_
        exact hmaps.iterate k hx₀K
    set Tm := fderiv ℝ G x₀
    have hTinj : Function.Injective Tm :=
      injective_fderiv_iterate hFd m x₀ fun k _ => hinj _ (hmaps.iterate k hx₀K)
    have hC : ∀ y ∈ cell ε ⁻¹' {a}, ‖y - x₀‖ ≤ Real.sqrt n * ε := by
      intro y hy
      exact norm_sub_le_of_cell_eq hε (show cell ε y = cell ε x₀ from hy.trans hx₀a.symm)
    have hx₀B : x₀ ∈ Metric.closedBall (0 : E n) (R₀ + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) (hR₀ hx₀K)
    have hGa : ∀ y ∈ cell ε ⁻¹' {a}, ‖G y - G x₀ - Tm (y - x₀)‖ ≤ s := by
      intro y hy
      have hyx := hC y hy
      have hyB : y ∈ Metric.closedBall (0 : E n) (R₀ + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖x₀‖ ≤ R₀ := by simpa using hR₀ hx₀K
        calc ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ R₀ + 1 := by linarith
      refine (hM x₀ hx₀B y hyB).trans ?_
      have : ‖y - x₀‖ ^ 2 ≤ (Real.sqrt n * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at this
      calc M * ‖y - x₀‖ ^ 2 ≤ M * (n * ε ^ 2) := mul_le_mul_of_nonneg_left this hM0
        _ ≤ s := hε2
    have hΛ : ∀ k ∈ T.filter (fun k => μ (cell ε ⁻¹' {a} ∩ sg ⁻¹' {k}) ≠ 0),
        ∃ y ∈ cell ε ⁻¹' {a}, cell s (G y) = k := by
      intro k hk
      obtain ⟨y, hy1, hy2⟩ := nonempty_of_measure_ne_zero (Finset.mem_filter.mp hk).2
      exact ⟨y, hy1, hy2⟩
    have hcard := card_le_prod hn0 hε hs Tm hTinj bb hbb G x₀ _ hC hGa _ hΛ
    rw [hca, show Real.exp (Φ bb) = ∏ i, (2 * (Real.sqrt n * bb i / r + 1 + Real.sqrt n)) from
      exp_Φ hr0 hbb0]
    refine hcard.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [hsdef]
    field_simp
  have hmain := ent_le' μ S T (measurableSet_cell ε) hsgm
    (measure_compl_cell_preimage_eq_zero hμK₀ hS) htnull c hc0 hcount
  rw [← hlhs, ← gridEntropy_eq_sum μ hμK₀ hS] at hmain
  set Bad := S.filter fun a => ¬ good a
  have hsplit : ∀ a ∈ S, μ.real (cell ε ⁻¹' {a}) * c a ≤
      μ.real (cell ε ⁻¹' {a}) * Φ b +
        (if ¬ good a then μ.real (cell ε ⁻¹' {a}) else 0) * Φ (fun _ => L ^ m) := by
    intro a _
    have h0 : 0 ≤ μ.real (cell ε ⁻¹' {a}) := measureReal_nonneg
    simp only [c]
    split_ifs with h
    · simp
    · nlinarith
  have hsum1 : ∑ a ∈ S, μ.real (cell ε ⁻¹' {a}) * Φ b = Φ b := by
    rw [← Finset.sum_mul, sum_measureReal_cell μ hμK₀ hS, one_mul]
  have hsum2 : ∑ a ∈ S, (if ¬ good a then μ.real (cell ε ⁻¹' {a}) else 0) =
      μ.real (⋃ a ∈ Bad, cell ε ⁻¹' {a}) := by
    rw [← Finset.sum_filter, measureReal_biUnion_finset
      ((Set.pairwiseDisjoint_fiber _ _).subset (Set.subset_univ _))
      (fun k _ => measurableSet_cell ε k)]
  have hbad : μ.real (⋃ a ∈ Bad, cell ε ⁻¹' {a}) ≤ 1 - μ.real Ed := by
    have hdisj : Disjoint (⋃ a ∈ Bad, cell ε ⁻¹' {a}) Ed := by
      rw [Set.disjoint_left]
      intro x hx hxE
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨a, haB, hxa⟩ := hx
      exact (Finset.mem_filter.mp haB).2 ⟨x, hxa, hEd hxE⟩
    have hU : MeasurableSet (⋃ a ∈ Bad, cell ε ⁻¹' {a}) :=
      Finset.measurableSet_biUnion _ fun k _ => measurableSet_cell ε k
    have h := measure_union' (μ := μ) hdisj hU
    have h2 : μ ((⋃ a ∈ Bad, cell ε ⁻¹' {a}) ∪ Ed) ≤ 1 := prob_le_one
    have h3 : μ.real ((⋃ a ∈ Bad, cell ε ⁻¹' {a}) ∪ Ed) =
        μ.real (⋃ a ∈ Bad, cell ε ⁻¹' {a}) + μ.real Ed := by
      simp only [Measure.real]
      rw [h, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h4 : μ.real ((⋃ a ∈ Bad, cell ε ⁻¹' {a}) ∪ Ed) ≤ 1 := by
      simp only [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
    linarith
  have hcost : ∑ a ∈ S, μ.real (cell ε ⁻¹' {a}) * c a ≤
      Φ b + (1 - μ.real Ed) * Φ (fun _ => L ^ m) := by
    calc ∑ a ∈ S, μ.real (cell ε ⁻¹' {a}) * c a
        ≤ ∑ a ∈ S, (μ.real (cell ε ⁻¹' {a}) * Φ b +
          (if ¬ good a then μ.real (cell ε ⁻¹' {a}) else 0) * Φ (fun _ => L ^ m)) :=
          Finset.sum_le_sum hsplit
      _ = Φ b + μ.real (⋃ a ∈ Bad, cell ε ⁻¹' {a}) * Φ (fun _ => L ^ m) := by
          rw [Finset.sum_add_distrib, hsum1, ← Finset.sum_mul, hsum2]
      _ ≤ Φ b + (1 - μ.real Ed) * Φ (fun _ => L ^ m) := by
          gcongr
  change gridEntropy μ s ≤ gridEntropy μ ε + Φ b + (1 - μ.real Ed) * Φ (fun _ => L ^ m)
  linarith

private theorem iterate_bound {h : ℝ → ℝ} {r B c₀ ε₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hB : 0 ≤ B) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hstep : ∀ ε, 0 < ε → ε ≤ ε₀ → h (r * ε) ≤ h ε + B)
    (hcmp : ∀ a b, 0 < a → a ≤ b → h b ≤ h a + c₀) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε / Real.log (1 / ε) ≤ B / Real.log (1 / r) + η := by
  intro η hη
  have hlr : 0 < Real.log (1 / r) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩)
  have claim : ∀ k : ℕ, ∀ ε, r ^ (k + 1) * ε₀ < ε → ε ≤ r ^ k * ε₀ →
      h ε ≤ h ε₀ + c₀ + (k + 1) * B := by
    intro k
    induction k with
    | zero =>
      intro ε h1 h2
      simp only [pow_one, pow_zero, one_mul, Nat.cast_zero, zero_add] at h1 h2 ⊢
      have := hcmp (r * ε₀) ε (by positivity) h1.le
      have := hstep ε₀ hε₀ le_rfl
      linarith
    | succ k ih =>
      intro ε h1 h2
      have hε : 0 < ε := lt_of_le_of_lt (by positivity) h1
      set ε' := ε / r
      have he : ε = r * ε' := by simp only [ε']; field_simp
      have h1' : r ^ (k + 1) * ε₀ < ε' := by
        rw [lt_div_iff₀ hr0]
        calc r ^ (k + 1) * ε₀ * r = r ^ (k + 1 + 1) * ε₀ := by ring
          _ < ε := h1
      have h2' : ε' ≤ r ^ k * ε₀ := by
        rw [div_le_iff₀ hr0]
        calc ε ≤ r ^ (k + 1) * ε₀ := h2
          _ = r ^ k * ε₀ * r := by ring
      have hε'0 : ε' ≤ ε₀ := h2'.trans (mul_le_of_le_one_left hε₀.le (pow_le_one₀ hr0.le hr1.le))
      have := hstep ε' (by positivity) hε'0
      have := ih ε' h1' h2'
      rw [he]
      push_cast
      linarith
  set A := h ε₀ + c₀ + B
  have hpos : 0 < min ε₀ (Real.exp (-(|A| / η))) := lt_min hε₀ (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε ⟨hε0, hεlt⟩
  have hεε₀ : ε < ε₀ := hεlt.trans_le (min_le_left _ _)
  have hεexp : ε < Real.exp (-(|A| / η)) := hεlt.trans_le (min_le_right _ _)
  have hε1 : ε < 1 := hεε₀.trans_le hε₀1
  have hlε : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hε0 hε₀)
    ((div_le_one hε₀).mpr hεε₀.le) hr0 hr1
  have hk1' : r ^ (k + 1) * ε₀ < ε := by rwa [lt_div_iff₀ hε₀] at hk1
  have hk2' : ε ≤ r ^ k * ε₀ := by rwa [div_le_iff₀ hε₀] at hk2
  have hbound := claim k ε hk1' hk2'
  have hk : (k : ℝ) * Real.log (1 / r) ≤ Real.log (1 / ε) := by
    have h1 : Real.log (ε / ε₀) ≤ Real.log (r ^ k) := Real.log_le_log (div_pos hε0 hε₀) hk2
    rw [Real.log_pow, Real.log_div hε0.ne' hε₀.ne'] at h1
    have h2 : Real.log ε₀ ≤ 0 := Real.log_nonpos hε₀.le hε₀1
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    linarith
  have hkB : (k : ℝ) * B ≤ B * (Real.log (1 / ε) / Real.log (1 / r)) := by
    rw [mul_div_assoc', le_div_iff₀ hlr]
    nlinarith
  have hA : A ≤ η * Real.log (1 / ε) := by
    have : |A| / η < Real.log (1 / ε) := by
      rw [one_div, Real.log_inv, lt_neg]
      calc Real.log ε < Real.log (Real.exp (-(|A| / η))) := Real.log_lt_log hε0 hεexp
        _ = -(|A| / η) := Real.log_exp _
    rw [div_lt_iff₀ hη] at this
    linarith [le_abs_self A]
  rw [div_le_iff₀ hlε]
  have : h ε ≤ A + (k : ℝ) * B := by simp only [A]; linarith
  calc h ε ≤ A + B * (Real.log (1 / ε) / Real.log (1 / r)) := by linarith
    _ ≤ (B / Real.log (1 / r) + η) * Real.log (1 / ε) := by
      rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
      linarith

private theorem ky_identity {n : ℕ} (lam : ℕ → ℝ) (hanti : ∀ i i', i ≤ i' → i' < n → lam i' ≤ lam i)
    {j : ℕ} (hjn : j < n) (hneg : lam j < 0) :
    (∑ i : Fin n, max (lam i + -lam j) 0) / (-lam j) =
      j + (∑ i ∈ Finset.range j, lam i) / |lam j| := by
  rw [Fin.sum_univ_eq_sum_range (fun i => max (lam i + -lam j) 0) n,
    ← Finset.sum_range_add_sum_Ico _ hjn.le]
  have h1 : ∑ i ∈ Finset.range j, max (lam i + -lam j) 0 =
      ∑ i ∈ Finset.range j, lam i - j * lam j := by
    rw [Finset.sum_congr rfl fun i hi => max_eq_left (by
      have := hanti i j (Finset.mem_range.mp hi).le hjn
      linarith), Finset.sum_add_distrib]
    simp
    ring
  have h2 : ∑ i ∈ Finset.Ico j n, max (lam i + -lam j) 0 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_Ico] at hi
      exact max_eq_right (by linarith [hanti j i hi.1 hi.2])
  rw [h1, h2, add_zero, abs_of_neg hneg]
  have : lam j ≠ 0 := hneg.ne
  field_simp
  ring

private theorem map_eq_of_basin_nonempty {n : ℕ} {F : E n → E n} (hF : Continuous F)
    {μ : Measure (E n)} [IsProbabilityMeasure μ] (hb : (basin F μ).Nonempty) :
    Measure.map F μ = μ := by
  obtain ⟨x, hx⟩ := hb
  have : IsProbabilityMeasure (Measure.map F μ) := Measure.isProbabilityMeasure_map hF.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hF.aemeasurable g.continuous.aestronglyMeasurable]
  let G : BoundedContinuousFunction (E n) ℝ := g.compContinuous ⟨F, hF⟩
  have hG : ∀ y, G y = g (F y) := fun y => rfl
  set a : ℕ → ℝ := fun N => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (F^[k] x) with ha
  have h2 : Tendsto a atTop (𝓝 (∫ y, g y ∂μ)) := hx g
  have hshift : Tendsto (fun N : ℕ => a (N + 1)) atTop (𝓝 (∫ y, g y ∂μ)) :=
    h2.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) * a (N + 1) - g x * (1 / (N : ℝ)))
      atTop (𝓝 (∫ y, g y ∂μ)) := by
    have := (hratio.mul hshift).sub
      ((tendsto_const_nhds (x := g x)).mul tendsto_one_div_atTop_nhds_zero_nat)
    simpa using this
  have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, G (F^[k] x)) atTop
      (𝓝 (∫ y, G y ∂μ)) := hx G
  have heq : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, G (F^[k] x) =
      (1 + 1 / (N : ℝ)) * a (N + 1) - g x * (1 / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hsum : ∑ k ∈ Finset.range N, G (F^[k] x) =
        ∑ k ∈ Finset.range (N + 1), g (F^[k] x) - g x := by
      rw [Finset.sum_range_succ']
      simp [hG, Function.iterate_succ_apply']
    simp only [ha]
    rw [hsum]
    push_cast
    field_simp
  have := tendsto_nhds_unique (h1.congr' heq) hlim
  simpa [hG] using this

private lemma log_arg_le {n : ℕ} {r x t : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxt : x / r ≤ Real.exp t) :
    Real.log (2 * (Real.sqrt n * x / r + 1 + Real.sqrt n)) ≤
      Real.log (2 * (1 + 2 * Real.sqrt n)) + max t 0 := by
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 : Real.exp t ≤ Real.exp (max t 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have h2 : 1 ≤ Real.exp (max t 0) := Real.one_le_exp (le_max_right _ _)
  have h3 : Real.sqrt n * x / r ≤ Real.sqrt n * Real.exp (max t 0) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hxt.trans h1) hs
  have h4 : 2 * (Real.sqrt n * x / r + 1 + Real.sqrt n) ≤
      2 * (1 + 2 * Real.sqrt n) * Real.exp (max t 0) := by nlinarith
  have h5 : 0 < 2 * (Real.sqrt n * x / r + 1 + Real.sqrt n) := by
    have : 0 ≤ Real.sqrt n * x / r := by positivity
    linarith
  calc Real.log (2 * (Real.sqrt n * x / r + 1 + Real.sqrt n))
      ≤ Real.log (2 * (1 + 2 * Real.sqrt n) * Real.exp (max t 0)) := Real.log_le_log h5 h4
    _ = Real.log (2 * (1 + 2 * Real.sqrt n)) + max t 0 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

private lemma Φ_le {n : ℕ} {r : ℝ} (hr : 0 < r) (b t : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbt : ∀ i, b i / r ≤ Real.exp (t i)) :
    (∑ i : Fin n, Real.log (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n))) ≤
      n * Real.log (2 * (1 + 2 * Real.sqrt n)) + ∑ i, max (t i) 0 := by
  calc ∑ i, Real.log (2 * (Real.sqrt n * b i / r + 1 + Real.sqrt n))
      ≤ ∑ i, (Real.log (2 * (1 + 2 * Real.sqrt n)) + max (t i) 0) :=
        Finset.sum_le_sum fun i _ => log_arg_le hr (hb i) (hbt i)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Unconditional upper bound (Ledrappier / Douady–Oesterlé type): for every `C²` map and every
natural measure, the upper information dimension is at most the Kaplan–Yorke dimension. -/
theorem upper_bound : ∀ (n : ℕ) (F : C2Map n) (μ : Measure (E n)),
    IsAttractorNaturalMeasure F.toFun μ →
    ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
      ∀ j : ℕ, 1 ≤ j → j < n →
        0 ≤ ∑ i ∈ Finset.range j, lam i → ∑ i ∈ Finset.range (j + 1), lam i < 0 →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            gridEntropy μ ε / Real.log (1 / ε) ≤
              j + (∑ i ∈ Finset.range j, lam i) / |lam j| + δ := by
  intro n F μ hμ lam hlam j hj hjn hS hS1 δ hδ
  obtain ⟨hprob, hvol, K, U, hK, hμK, hU, hKU, -, hinvU⟩ := hμ
  have hn0 : 0 < n := by omega
  set f := F.toFun
  have hF : ContDiff ℝ 2 f := F.contDiff
  have hFc : Continuous f := hF.continuous
  have hinv : Measure.map f μ = μ := by
    refine map_eq_of_basin_nonempty hFc ?_
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hvol
    exact lt_irrefl _ hvol
  set K₀ := ⋂ k : ℕ, f^[k] ⁻¹' K
  have hK₀ : IsCompact K₀ := isCompact_core hFc hK
  have hμK₀ : μ K₀ᶜ = 0 := measure_compl_core hFc hinv hK hμK
  have hmaps : Set.MapsTo f K₀ K₀ := fun x hx => mapsTo_core f K hx
  have hinj : ∀ x ∈ K₀, Function.Injective (fderiv ℝ f x) := by
    intro x hx
    obtain ⟨A, hA⟩ := hinvU x (hKU (core_subset f K hx))
    rw [← hA]
    exact A.injective
  have hcont := hF.continuous_fderiv (by norm_num)
  have hcn : Continuous fun z => ‖fderiv ℝ f z‖ := by exact continuous_norm.comp hcont
  obtain ⟨L₀, hL₀⟩ := (hK₀.image hcn).isBounded.bddAbove
  set L := max 1 L₀
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : ∀ x ∈ K₀, ‖fderiv ℝ f x‖ ≤ L := fun x hx =>
    (hL₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  have hneg : lam j < 0 := by
    rw [Finset.sum_range_succ] at hS1
    linarith
  have hanti : ∀ i i', i ≤ i' → i' < n → lam i' ≤ lam i := by
    intro i i' hii' hi'
    obtain ⟨x, hx⟩ := hlam.exists
    obtain ⟨hpos', hT'⟩ := hx i' hi'
    obtain ⟨hpos, hT⟩ := hx i (lt_of_le_of_lt hii' hi')
    refine le_of_tendsto_of_tendsto' hT' hT fun m => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    exact Real.log_le_log (hpos' m) (LinearMap.singularValues_antitone _ hii')
  set α := -lam j
  have hα : 0 < α := by simp only [α]; linarith
  set D := j + (∑ i ∈ Finset.range j, lam i) / |lam j|
  have hD : (∑ i : Fin n, max (lam i + α) 0) = α * D := by
    have := ky_identity lam hanti hjn hneg
    rw [div_eq_iff hα.ne'] at this
    rw [this]
    ring
  set δ' := α * δ / (4 * n)
  have hδ' : 0 < δ' := by positivity
  set Eset : ℕ → Set (E n) := fun M =>
    {x | x ∈ K₀ ∧ ∀ m ≥ M, ∀ i : Fin n, sv f m x i ≤ Real.exp (m * (lam i + δ'))}
  have hmono : Monotone Eset := by
    intro M M' hMM' x hx
    exact ⟨hx.1, fun m hm => hx.2 m (le_trans hMM' hm)⟩
  have hunion : μ (⋃ M, Eset M)ᶜ = 0 := by
    have hnull : μ {x | ¬ ∀ i < n, (∀ m : ℕ, 0 < sv f m x i) ∧
        Tendsto (fun m : ℕ => Real.log (sv f m x i) / m) atTop (𝓝 (lam i))} = 0 :=
      ae_iff.mp hlam
    refine measure_mono_null ?_ (measure_union_null hμK₀ hnull)
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨hxK, hP⟩ := hcon
    apply hx
    have hev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        Real.log (sv f m x i) / m < lam i + δ' := by
      rw [eventually_all]
      intro i
      exact (tendsto_order.1 (hP i i.2).2).2 _ (by linarith)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    refine Set.mem_iUnion.mpr ⟨M, hxK, fun m hm i => ?_⟩
    obtain ⟨h1, h2⟩ := hM m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast h2
    have h3 := h1 i
    rw [div_lt_iff₀ hm0] at h3
    exact ((Real.log_lt_iff_lt_exp ((hP i i.2).1 m)).mp (by linarith)).le
  have hEtend : Tendsto (fun M => μ.real (Eset M)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hone : μ (⋃ M, Eset M) = 1 := by
      refine le_antisymm prob_le_one ?_
      have := measure_univ_le_add_compl (μ := μ) (⋃ M, Eset M)
      rw [hunion, add_zero, measure_univ] at this
      exact this
    rw [hone] at h
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    simpa [Measure.real, Function.comp_def] using this
  set c₁ := Real.log (2 * (1 + 2 * Real.sqrt n))
  have hc₁ : 0 ≤ c₁ := Real.log_nonneg (by
    have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    linarith)
  set K₃ := n * c₁ + n * (Real.log L + α) + 1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hK₃ : 0 < K₃ := by
    have : 0 ≤ (n : ℝ) * c₁ := by positivity
    have : 0 ≤ (n : ℝ) * (Real.log L + α) := by positivity
    linarith
  have hev1 : ∀ᶠ m : ℕ in atTop, n * c₁ ≤ α * m * δ / 8 := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [h.eventually_ge_atTop (8 * n * c₁ / (α * δ))] with m hm
    rw [div_le_iff₀ (by positivity)] at hm
    linarith
  have hev2 : ∀ᶠ m : ℕ in atTop, (1 - μ.real (Eset m)) * K₃ ≤ α * δ / 8 := by
    have h : Tendsto (fun M => 1 - μ.real (Eset M)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hEtend
    filter_upwards [(tendsto_order.1 h).2 (α * δ / 8 / K₃) (by positivity)] with m hm
    rw [lt_div_iff₀ hK₃] at hm
    exact hm.le
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((hev1.and hev2).and (eventually_ge_atTop 1)).exists
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm3
  set r := Real.exp (-(α * m))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set b : Fin n → ℝ := fun i => Real.exp (m * (lam i + δ'))
  have hb0 : ∀ i, 0 ≤ b i := fun i => (Real.exp_pos _).le
  set Gd := {x | x ∈ K₀ ∧ ∀ i : Fin n, sv f m x i ≤ b i}
  have hEd : Eset m ⊆ Gd := fun x hx => ⟨hx.1, hx.2 m le_rfl⟩
  let Φ : (Fin n → ℝ) → ℝ := fun bb =>
    ∑ i : Fin n, Real.log (2 * (Real.sqrt n * bb i / r + 1 + Real.sqrt n))
  obtain ⟨ε₀, hε₀, hstep⟩ := one_step hn0 hF hinv hK₀ hμK₀ hmaps hinj hL1 hL m hr0 b hb0 Gd
    (fun x hx => hx.1) (fun x hx => hx.2) (Eset m) hEd
  set B := Φ b + (1 - μ.real (Eset m)) * Φ (fun _ => L ^ m)
  have hEle : μ.real (Eset m) ≤ 1 := by
    simp only [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hΦb : 0 ≤ Φ b := Φ_nonneg hr0 hb0
  have hΦL : 0 ≤ Φ (fun _ => L ^ m) := Φ_nonneg hr0 (fun _ => pow_nonneg (by linarith) m)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 1 - μ.real (Eset m) := by linarith
    positivity
  have hiter := iterate_bound (h := gridEntropy μ) hr0 hr1 hB0 (lt_min hε₀ one_pos)
    (min_le_right _ _)
    (fun ε hε hεle => (hstep ε hε (hεle.trans (min_le_left _ _))).trans_eq (by simp only [B, Φ]; ring))
    (fun a b' ha hab => gridEntropy_le_of_le μ hK₀.isBounded hμK₀ ha hab)
    (δ / 2) (by positivity)
  have hlogr : Real.log (1 / r) = α * m := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have hΦb' : Φ b ≤ n * c₁ + m * (α * D + n * δ') := by
    refine (Φ_le hr0 b (fun i => m * (lam i + δ' + α)) hb0 fun i => ?_).trans ?_
    · simp only [b, r]
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (le_of_eq (by ring))
    · have : ∀ i : Fin n, max ((m : ℝ) * (lam i + δ' + α)) 0 ≤
          m * (max (lam i + α) 0 + δ') := by
        intro i
        have hmm : max ((m : ℝ) * (lam i + δ' + α)) 0 = m * max (lam i + δ' + α) 0 := by
          rw [mul_max_of_nonneg _ _ hm0.le, mul_zero]
        rw [hmm]
        refine mul_le_mul_of_nonneg_left ?_ hm0.le
        rw [max_le_iff]
        constructor
        · have := le_max_left (lam i + α) 0
          linarith
        · have := le_max_right (lam i + α) 0
          linarith
      calc (n : ℝ) * c₁ + ∑ i : Fin n, max ((m : ℝ) * (lam i + δ' + α)) 0
          ≤ n * c₁ + ∑ i : Fin n, (m : ℝ) * (max (lam i + α) 0 + δ') := by
            gcongr with i
            exact this i
        _ = n * c₁ + m * (α * D + n * δ') := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hD]
            simp
  have hΦL' : Φ (fun _ => L ^ m) ≤ n * c₁ + n * (m * (Real.log L + α)) := by
    refine (Φ_le hr0 (fun _ => L ^ m) (fun _ => m * (Real.log L + α))
      (fun _ => pow_nonneg (by linarith) m) fun i => ?_).trans ?_
    · simp only [r]
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (le_of_eq (by ring))
    · have : 0 ≤ (m : ℝ) * (Real.log L + α) := by positivity
      rw [Finset.sum_congr rfl fun i _ => max_eq_left this]
      simp [c₁]
  have hBle : B ≤ (D + δ / 2) * (α * m) := by
    have h1 : (1 - μ.real (Eset m)) * Φ (fun _ => L ^ m) ≤
        (1 - μ.real (Eset m)) * (n * c₁ + n * (m * (Real.log L + α))) :=
      mul_le_mul_of_nonneg_left hΦL' (by linarith)
    have h2 : (1 - μ.real (Eset m)) * (n * c₁ + n * (m * (Real.log L + α))) ≤
        m * ((1 - μ.real (Eset m)) * K₃) := by
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm3
      have : 0 ≤ 1 - μ.real (Eset m) := by linarith
      have : (n : ℝ) * c₁ ≤ m * (n * c₁) := le_mul_of_one_le_left (by positivity) hm1'
      simp only [K₃]
      nlinarith
    have h3 : (m : ℝ) * ((1 - μ.real (Eset m)) * K₃) ≤ m * (α * δ / 8) :=
      mul_le_mul_of_nonneg_left hm2 hm0.le
    have h4 : (m : ℝ) * (n * δ') = α * m * δ / 4 := by
      simp only [δ']
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      field_simp
    simp only [B]
    nlinarith
  filter_upwards [hiter] with ε hε
  rw [hlogr] at hε
  have : B / (α * m) ≤ D + δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hBle
  linarith

end UpperBound

private lemma tendsto_of_eventually_bounds {f : ℝ → ℝ} {D : ℝ}
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ D + δ)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), D - δ ≤ f ε) :
    Tendsto f (𝓝[>] 0) (𝓝 D) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hl ((D - a) / 2) (by linarith)] with ε hε
    linarith
  · filter_upwards [hu ((a - D) / 2) (by linarith)] with ε hε
    linarith

private lemma prevalent_mono {n : ℕ} {P Q : C2Map n → Prop} (hPQ : ∀ F, P F → Q F)
    (hP : IsPrevalent P) : IsPrevalent Q := by
  obtain ⟨ν, hν, hK, hae⟩ := hP
  exact ⟨ν, hν, hK, fun f => (hae f).mono fun h hh => hPQ _ hh⟩

private lemma prevalent_of_forall {n : ℕ} {P : C2Map n → Prop} (hP : ∀ F, P F) :
    IsPrevalent P := by
  let z : C2Map n := ⟨fun _ => 0, contDiff_const⟩
  let φ : C2Map n → ((k : Fin 3) →
      C(E n, ContinuousMultilinearMap ℝ (fun _ : Fin k.1 => E n) (E n))) :=
    fun (f : C2Map n) (k : Fin 3) =>
      (⟨fun x => iteratedFDeriv ℝ k.1 f.toFun x,
        (contDiff_nat_iff_continuous_differentiable.mp f.contDiff).1 k.1
          (Nat.le_of_lt_succ k.2)⟩ :
        C(E n, ContinuousMultilinearMap ℝ (fun _ : Fin k.1 => E n) (E n)))
  have hind : Topology.IsInducing φ := ⟨rfl⟩
  let K : Set (C2Map n) := φ ⁻¹' {φ z}
  have hzK : z ∈ K := rfl
  have hKc : IsCompact K := by
    rw [hind.isCompact_iff]
    have : φ '' K = {φ z} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨z, hzK, hy.symm⟩
    rw [this]
    exact isCompact_singleton
  have hKcl : IsClosed K := isClosed_singleton.preimage hind.continuous
  have hmeas : MeasurableSet Kᶜ :=
    MeasurableSpace.measurableSet_generateFrom hKcl.isOpen_compl
  refine ⟨Measure.dirac z, inferInstance, ⟨K, hKc, ?_⟩, fun f => Filter.Eventually.of_forall
    fun h => hP _⟩
  rw [Measure.dirac_apply' z hmeas]
  exact Set.indicator_of_notMem (fun h : z ∈ Kᶜ => h hzK) _

theorem main : H1 → H2 → type_of% @OMA.S_wp_kaplan_yorke_conjecture.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · exact prevalent_of_forall fun F μ _ lam _ j hj hjn => absurd hjn (by omega)
    · exact prevalent_of_forall fun F μ _ lam _ j hj hjn => absurd hjn (by omega)
    · refine prevalent_mono (fun F hF => ?_) h1
      intro μ hμ lam hlam j hj hjn hS hS1
      obtain rfl : j = 1 := by omega
      have hS' : 0 ≤ lam 0 := by simpa using hS
      have hS1' : lam 0 + lam 1 < 0 := by simpa [Finset.sum_range_succ] using hS1
      refine tendsto_of_eventually_bounds (upper_bound 2 F μ hμ lam hlam 1 hj hjn hS hS1)
        fun δ hδ => ?_
      filter_upwards [hF μ hμ lam hlam hS' hS1' δ hδ] with ε hε
      simpa using hε
  · refine prevalent_mono (fun F hF => ?_) (h2 n hn)
    intro μ hμ lam hlam j hj hjn hS hS1
    exact tendsto_of_eventually_bounds (upper_bound n F μ hμ lam hlam j hj hjn hS hS1)
      (hF μ hμ lam hlam j hj hjn hS hS1)

end OMA.R_wp_kaplan_yorke_conjecture_R1
