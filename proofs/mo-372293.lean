import OMAStatements.S_mo_372293

/-!
# Proof of MathOverflow 372293 — Entropy of flow and time-1 map

Credit: @Andyi955

Given a continuous flow `φ` on a compact metric space `X` and a `φ 1`-invariant Borel probability
measure `μ`, we prove `ksEntropy (φ 1) μ = ksEntropy (φ 1) (flowAverage φ μ)` by establishing both
inequalities:

1. **Core entropy machinery**: Static entropy `H_μ(P)`, conditional entropy `H_μ(P | Q)`, the
   chain rule, concavity/conditioning reduction, subadditivity, Fekete convergence of
   `partitionEntropy`, Rokhlin's inequality `h_T(μ, P) ≤ h_T(μ, Q) + H_μ(P | Q)`, and Fano's
   inequality bounding `H_μ(P | Q)` continuously in `μ {x | P x ≠ Q x}`.
2. **Mesh-to-0 generator theorem**: On any compact metric space `Y` with a `T`-invariant Borel
   probability measure `η`, if a sequence of finite measurable partitions `P_k` has mesh tending
   to `0`, then `h_T(η) = ⨆ k, h_T(η, P_k)` (using inner regularity of Borel probability measures
   to approximate each atom by a compact subset, positive separation of disjoint compacts, and
   Fano's inequality).
3. **Upper bound (`h(ν) ≤ h(μ)`)**: Realize `ν = flowAverage φ μ` as the factor of
   `(I × X, λ_I ⊗ μ, id × φ 1)` via `(t, x) ↦ φ t x`, where `I = Set.Icc (0 : ℝ) 1`. Applying the
   mesh-to-0 generator theorem on the compact metric space `I × X` to product partitions
   `I_k × P_k` gives `h_{id × φ 1}(λ_I ⊗ μ, I_k × P_k) = h_{φ 1}(μ, P_k) ≤ h_{φ 1}(μ)`.
4. **Lower bound (`h(μ) ≤ h(ν)`)**: By concavity of `Real.negMulLog` (Jensen's inequality) and
   dominated convergence, `∫ t, h_{φ 1}(μ_t, P) dλ ≤ h_{φ 1}(ν, P)` for every finite measurable
   partition `P`, where `μ_t = μ.map (φ t)`. Applying this along a refining mesh-to-0 sequence
   `P_k` of `X` and using monotone convergence (`lintegral_iSup`) together with conjugacy
   invariance `h_{φ 1}(μ_t) = h_{φ 1}(μ)` yields `h_{φ 1}(μ) ≤ h_{φ 1}(ν)`.
-/

namespace MO372293Proof

open MeasureTheory Filter Topology Finset
open OMA.S_mo_372293

section StaticAndConditionalEntropy

private lemma sum_measure_preimage_inter {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsFiniteMeasure μ] (P : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) {s : Set X} (hs : MeasurableSet s) :
    ∑ a : α, (μ (P ⁻¹' {a} ∩ s)).toReal = (μ s).toReal := by
  have hdisj : Pairwise (Function.onFun Disjoint fun a : α => P ⁻¹' {a} ∩ s) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    exact hab (hx1.1.symm.trans hx2.1)
  have hmeas : ∀ a : α, MeasurableSet (P ⁻¹' {a} ∩ s) := fun a => (hP a).inter hs
  have hunion : (⋃ a : α, P ⁻¹' {a} ∩ s) = s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨P x, rfl, hx⟩⟩
  have hsum : ∑ a : α, μ (P ⁻¹' {a} ∩ s) = μ s := by
    calc ∑ a : α, μ (P ⁻¹' {a} ∩ s)
        = ∑' a : α, μ (P ⁻¹' {a} ∩ s) := (tsum_fintype _).symm
      _ = μ (⋃ a : α, P ⁻¹' {a} ∩ s) := (measure_iUnion hdisj hmeas).symm
      _ = μ s := by rw [hunion]
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), hsum]

private lemma sum_measure_preimage {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) :
    ∑ a : α, (μ (P ⁻¹' {a})).toReal = 1 := by
  have h := sum_measure_preimage_inter μ P hP MeasurableSet.univ
  simp only [Set.inter_univ, measure_univ, ENNReal.toReal_one] at h
  exact h

private lemma measure_toReal_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X) :
    (μ s).toReal ≤ 1 := by
  calc (μ s).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ s))
    _ = 1 := by simp

private lemma staticEntropy_nonneg {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : X → α) :
    0 ≤ staticEntropy μ P := by
  unfold staticEntropy
  exact Finset.sum_nonneg fun a _ =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (measure_toReal_le_one μ _)

private lemma sum_negMulLog_le_log_card {α : Type*} [Fintype α]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) :
    ∑ a : α, Real.negMulLog (p a) ≤ Real.log (Fintype.card α : ℝ) := by
  by_cases hα : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp1
    norm_num at hp1
  · have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
    have hw0 : ∀ a ∈ (Finset.univ : Finset α), (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ :=
      fun _ _ => inv_nonneg.mpr hpos.le
    have hw1 : ∑ _a ∈ (Finset.univ : Finset α), (Fintype.card α : ℝ)⁻¹ = 1 := by
      simp [hpos.ne']
    have hconc := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 (fun a _ => hp0 a)
    simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hconc
    have hmul : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ)⁻¹ *
        ∑ a : α, Real.negMulLog (p a)) ≤
        (Fintype.card α : ℝ) * Real.negMulLog ((Fintype.card α : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hconc hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    unfold Real.negMulLog
    rw [Real.log_inv]
    field_simp [hpos.ne']

private lemma staticEntropy_le_log_card {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) :
    staticEntropy μ P ≤ Real.log (Fintype.card α : ℝ) :=
  sum_negMulLog_le_log_card (fun _ => ENNReal.toReal_nonneg) (sum_measure_preimage μ P hP)

private lemma staticEntropy_comp_injective {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) (P : X → α) {f : α → β}
    (hf : Function.Injective f) :
    staticEntropy μ (f ∘ P) = staticEntropy μ P := by
  classical
  unfold staticEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpre : (f ∘ P) ⁻¹' {f a} = P ⁻¹' {a} := by
      ext x
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
      exact hf.eq_iff
    rw [hpre]
  · intro b _ hb
    have hpre : (f ∘ P) ⁻¹' {b} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro hfx
      exact hb (Finset.mem_image.mpr ⟨P x, Finset.mem_univ _, hfx⟩)
    rw [hpre, measure_empty, ENNReal.toReal_zero, Real.negMulLog_zero]

private lemma staticEntropy_map {X Y α : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype α] {μ : Measure X} {f : X → Y} (hf : Measurable f) (P : Y → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) :
    staticEntropy (μ.map f) P = staticEntropy μ (P ∘ f) := by
  unfold staticEntropy
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.map_apply hf (hP a)]
  rfl

private lemma staticEntropy_prod_pair {X Y α β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype α] [Fintype β] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : X → α) (B : Y → β)
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hB : ∀ b, MeasurableSet (B ⁻¹' {b})) :
    staticEntropy (μ.prod ν) (fun p : X × Y => (A p.1, B p.2)) =
      staticEntropy μ A + staticEntropy ν B := by
  unfold staticEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      Real.negMulLog ((μ.prod ν) ((fun p : X × Y => (A p.1, B p.2)) ⁻¹' {(a, b)})).toReal =
        (ν (B ⁻¹' {b})).toReal * Real.negMulLog (μ (A ⁻¹' {a})).toReal +
        (μ (A ⁻¹' {a})).toReal * Real.negMulLog (ν (B ⁻¹' {b})).toReal := by
    intro a b
    have hpre : (fun p : X × Y => (A p.1, B p.2)) ⁻¹' {(a, b)} =
        (A ⁻¹' {a}) ×ˢ (B ⁻¹' {b}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul, sum_measure_preimage ν B hB, one_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_measure_preimage μ A hA, one_mul]

/-- Conditional static Shannon entropy `H_μ(P | Q)`. -/
private noncomputable def condEntropy {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (P : X → α) (Q : X → β) : ℝ :=
  ∑ b : β, (μ (Q ⁻¹' {b})).toReal *
    ∑ a : α, Real.negMulLog ((μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal)

private lemma mul_negMulLog_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.negMulLog (x / y) = Real.negMulLog x + x * Real.log y := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    unfold Real.negMulLog
    rw [Real.log_div hxpos.ne' hy.ne']
    field_simp [hy.ne']
    ring

private lemma staticEntropy_pair_eq_add_condEntropy {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    staticEntropy μ (fun x => (P x, Q x)) = staticEntropy μ Q + condEntropy μ P Q := by
  unfold staticEntropy condEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpre : ∀ a : α, (fun x => (P x, Q x)) ⁻¹' {(a, b)} = P ⁻¹' {a} ∩ Q ⁻¹' {b} := by
    intro a; ext x; simp [Prod.ext_iff]
  simp_rw [hpre]
  by_cases hb : (μ (Q ⁻¹' {b})).toReal = 0
  · have hzero : ∀ a : α, (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal = 0 := by
      intro a
      apply le_antisymm _ ENNReal.toReal_nonneg
      calc (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal
          ≤ (μ (Q ⁻¹' {b})).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
        _ = 0 := hb
    simp [hb, hzero]
  · have hbpos : 0 < (μ (Q ⁻¹' {b})).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    rw [Finset.mul_sum]
    have hsum : ∑ a : α, (μ (Q ⁻¹' {b})).toReal *
        Real.negMulLog ((μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal) =
        ∑ a : α, (Real.negMulLog (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal +
          (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal * Real.log (μ (Q ⁻¹' {b})).toReal) :=
      Finset.sum_congr rfl fun a _ => mul_negMulLog_div ENNReal.toReal_nonneg hbpos
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_measure_preimage_inter μ P hP (hQ b)]
    unfold Real.negMulLog
    ring

private lemma condEntropy_nonneg {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsFiniteMeasure μ] (P : X → α) (Q : X → β) :
    0 ≤ condEntropy μ P Q := by
  unfold condEntropy
  refine Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hb : (μ (Q ⁻¹' {b})).toReal = 0
  · simp [hb]
  · have hbpos : 0 < (μ (Q ⁻¹' {b})).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    refine Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg hbpos.le) ?_
    rw [div_le_one hbpos]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)

private lemma condEntropy_le_staticEntropy {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    condEntropy μ P Q ≤ staticEntropy μ P := by
  unfold condEntropy staticEntropy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hw0 : ∀ b ∈ (Finset.univ : Finset β), 0 ≤ (μ (Q ⁻¹' {b})).toReal :=
    fun _ _ => ENNReal.toReal_nonneg
  have hw1 : ∑ b ∈ (Finset.univ : Finset β), (μ (Q ⁻¹' {b})).toReal = 1 :=
    sum_measure_preimage μ Q hQ
  have hp0 : ∀ b ∈ (Finset.univ : Finset β),
      (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal ∈ Set.Ici (0 : ℝ) :=
    fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hconc := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hp0
  simp only [smul_eq_mul] at hconc
  refine hconc.trans_eq ?_
  congr 1
  have hterm : ∀ b : β,
      (μ (Q ⁻¹' {b})).toReal * ((μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal) =
        (μ (Q ⁻¹' {b} ∩ P ⁻¹' {a})).toReal := by
    intro b
    by_cases hb : (μ (Q ⁻¹' {b})).toReal = 0
    · rw [hb, zero_mul]
      symm
      apply le_antisymm _ ENNReal.toReal_nonneg
      calc (μ (Q ⁻¹' {b} ∩ P ⁻¹' {a})).toReal
          ≤ (μ (Q ⁻¹' {b})).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_left)
        _ = 0 := hb
    · rw [mul_div_cancel₀ _ hb, Set.inter_comm]
  simp_rw [hterm]
  exact sum_measure_preimage_inter μ Q hQ (hP a)

private lemma staticEntropy_pair_le {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    staticEntropy μ (fun x => (P x, Q x)) ≤ staticEntropy μ P + staticEntropy μ Q := by
  rw [staticEntropy_pair_eq_add_condEntropy μ P Q hP hQ]
  linarith [condEntropy_le_staticEntropy μ P Q hP hQ]

private lemma condEntropy_pair_right_le {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ] (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → α) (Q : X → β) (R : X → γ)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b}))
    (hR : ∀ c, MeasurableSet (R ⁻¹' {c})) :
    condEntropy μ P (fun x => (Q x, R x)) ≤ condEntropy μ P Q := by
  unfold condEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : (μ (Q ⁻¹' {b})).toReal = 0
  · rw [hb, zero_mul]
    have hzero : ∀ c : γ, (μ ((fun x => (Q x, R x)) ⁻¹' {(b, c)})).toReal = 0 := by
      intro c
      apply le_antisymm _ ENNReal.toReal_nonneg
      calc (μ ((fun x => (Q x, R x)) ⁻¹' {(b, c)})).toReal
          ≤ (μ (Q ⁻¹' {b})).toReal := by
            refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
            intro x hx
            exact congrArg Prod.fst hx
        _ = 0 := hb
    simp [hzero]
  · have hbpos : 0 < (μ (Q ⁻¹' {b})).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    have hpre_qr : ∀ c : γ, (fun x => (Q x, R x)) ⁻¹' {(b, c)} = R ⁻¹' {c} ∩ Q ⁻¹' {b} := by
      intro c; ext x; simp [Prod.ext_iff, and_comm]
    simp_rw [hpre_qr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    let w : γ → ℝ := fun c => (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal
    have hw0 : ∀ c ∈ (Finset.univ : Finset γ), 0 ≤ w c :=
      fun _ _ => div_nonneg ENNReal.toReal_nonneg hbpos.le
    have hw1 : ∑ c ∈ (Finset.univ : Finset γ), w c = 1 := by
      simp only [w, ← Finset.sum_div, sum_measure_preimage_inter μ R hR (hQ b), div_self hb]
    have hp0 : ∀ c ∈ (Finset.univ : Finset γ),
        (μ (P ⁻¹' {a} ∩ (R ⁻¹' {c} ∩ Q ⁻¹' {b}))).toReal /
          (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal ∈ Set.Ici (0 : ℝ) :=
      fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hconc := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hp0
    simp only [smul_eq_mul] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hbpos.le
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ c : γ, (μ (Q ⁻¹' {b})).toReal * (w c *
        Real.negMulLog ((μ (P ⁻¹' {a} ∩ (R ⁻¹' {c} ∩ Q ⁻¹' {b}))).toReal /
          (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal)) =
        ∑ c : γ, (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal *
          Real.negMulLog ((μ (P ⁻¹' {a} ∩ (R ⁻¹' {c} ∩ Q ⁻¹' {b}))).toReal /
            (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [w, ← mul_assoc, mul_div_cancel₀ _ hb]
    rw [hlhs] at hmul
    refine hmul.trans_eq ?_
    congr 2
    have hrhs : ∀ c : γ, w c *
        ((μ (P ⁻¹' {a} ∩ (R ⁻¹' {c} ∩ Q ⁻¹' {b}))).toReal /
          (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal) =
        (μ (R ⁻¹' {c} ∩ (P ⁻¹' {a} ∩ Q ⁻¹' {b}))).toReal / (μ (Q ⁻¹' {b})).toReal := by
      intro c
      by_cases hrc : (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal = 0
      · simp only [w, hrc, zero_div, zero_mul]
        symm
        have hzero : (μ (R ⁻¹' {c} ∩ (P ⁻¹' {a} ∩ Q ⁻¹' {b}))).toReal = 0 := by
          apply le_antisymm _ ENNReal.toReal_nonneg
          calc (μ (R ⁻¹' {c} ∩ (P ⁻¹' {a} ∩ Q ⁻¹' {b}))).toReal
              ≤ (μ (R ⁻¹' {c} ∩ Q ⁻¹' {b})).toReal := by
                refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
                intro x hx; exact ⟨hx.1, hx.2.2⟩
            _ = 0 := hrc
        rw [hzero, zero_div]
      · simp only [w]
        have hset : P ⁻¹' {a} ∩ (R ⁻¹' {c} ∩ Q ⁻¹' {b}) =
            R ⁻¹' {c} ∩ (P ⁻¹' {a} ∩ Q ⁻¹' {b}) := by
          ext x; simp only [Set.mem_inter_iff]; tauto
        rw [hset]
        field_simp [hb, hrc]
    simp_rw [hrhs, ← Finset.sum_div, sum_measure_preimage_inter μ R hR ((hP a).inter (hQ b))]

private lemma condEntropy_comp_eq_zero {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : X → β) (f : β → α) :
    condEntropy μ (f ∘ Q) Q = 0 := by
  unfold condEntropy
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : (μ (Q ⁻¹' {b})).toReal = 0
  · simp [hb]
  · suffices h : ∑ a : α, Real.negMulLog
        ((μ ((f ∘ Q) ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hfa : f b = a
    · have hset : (f ∘ Q) ⁻¹' {a} ∩ Q ⁻¹' {b} = Q ⁻¹' {b} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
          Set.mem_singleton_iff, and_iff_right_iff_imp]
        intro hqx
        rw [hqx, hfa]
      rw [hset, div_self hb, Real.negMulLog_one]
    · have hset : (f ∘ Q) ⁻¹' {a} ∩ Q ⁻¹' {b} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hfx hqx
        rw [hqx] at hfx
        exact hfa hfx
      rw [hset, measure_empty, ENNReal.toReal_zero, zero_div, Real.negMulLog_zero]

private lemma condEntropy_le_of_factor {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ] (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → α) (Q : X → β) (R : X → γ) (f : γ → β) (hf : Q = f ∘ R)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b}))
    (hR : ∀ c, MeasurableSet (R ⁻¹' {c})) :
    condEntropy μ P R ≤ condEntropy μ P Q := by
  have h1 : condEntropy μ P (fun x => (Q x, R x)) ≤ condEntropy μ P Q :=
    condEntropy_pair_right_le μ P Q R hP hQ hR
  have h2 : condEntropy μ P (fun x => (Q x, R x)) = condEntropy μ P R := by
    have hinj : Function.Injective (fun c : γ => (f c, c)) := fun _ _ h => congrArg Prod.snd h
    have hcomp : (fun x => (Q x, R x)) = (fun c => (f c, c)) ∘ R := by
      ext x <;> simp [hf]
    have hleft := staticEntropy_pair_eq_add_condEntropy μ P (fun x => (Q x, R x)) hP
      (fun p => by
        have : (fun x => (Q x, R x)) ⁻¹' {p} = Q ⁻¹' {p.1} ∩ R ⁻¹' {p.2} := by
          ext x; simp [Prod.ext_iff]
        rw [this]; exact (hQ p.1).inter (hR p.2))
    have hright := staticEntropy_pair_eq_add_condEntropy μ P R hP hR
    have hs1 : staticEntropy μ (fun x => (Q x, R x)) = staticEntropy μ R := by
      rw [hcomp, staticEntropy_comp_injective μ R hinj]
    have hinj2 : Function.Injective (fun p : α × γ => (p.1, (f p.2, p.2))) := by
      intro p1 p2 h
      exact Prod.ext (congrArg (fun q : α × (β × γ) => q.1) h)
        (congrArg (fun q : α × (β × γ) => q.2.2) h)
    have hs2 : staticEntropy μ (fun x => (P x, (Q x, R x))) =
        staticEntropy μ (fun x => (P x, R x)) := by
      have : (fun x => (P x, (Q x, R x))) =
          (fun p : α × γ => (p.1, (f p.2, p.2))) ∘ (fun x => (P x, R x)) := by
        ext x <;> simp [hf]
      rw [this, staticEntropy_comp_injective μ _ hinj2]
    linarith
  linarith

private lemma condEntropy_pair_left_le {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ] (μ : Measure X) [IsFiniteMeasure μ]
    (P₁ : X → α) (P₂ : X → β) (Q : X → γ)
    (hP₁ : ∀ a, MeasurableSet (P₁ ⁻¹' {a})) (hP₂ : ∀ b, MeasurableSet (P₂ ⁻¹' {b}))
    (hQ : ∀ c, MeasurableSet (Q ⁻¹' {c})) :
    condEntropy μ (fun x => (P₁ x, P₂ x)) Q ≤ condEntropy μ P₁ Q + condEntropy μ P₂ Q := by
  have hP12 : ∀ p : α × β, MeasurableSet ((fun x => (P₁ x, P₂ x)) ⁻¹' {p}) := by
    intro p
    have : (fun x => (P₁ x, P₂ x)) ⁻¹' {p} = P₁ ⁻¹' {p.1} ∩ P₂ ⁻¹' {p.2} := by
      ext x; simp [Prod.ext_iff]
    rw [this]; exact (hP₁ p.1).inter (hP₂ p.2)
  have hP2Q : ∀ p : β × γ, MeasurableSet ((fun x => (P₂ x, Q x)) ⁻¹' {p}) := by
    intro p
    have : (fun x => (P₂ x, Q x)) ⁻¹' {p} = P₂ ⁻¹' {p.1} ∩ Q ⁻¹' {p.2} := by
      ext x; simp [Prod.ext_iff]
    rw [this]; exact (hP₂ p.1).inter (hQ p.2)
  have h1 := staticEntropy_pair_eq_add_condEntropy μ (fun x => (P₁ x, P₂ x)) Q hP12 hQ
  have h2 := staticEntropy_pair_eq_add_condEntropy μ P₁ (fun x => (P₂ x, Q x)) hP₁ hP2Q
  have h3 := staticEntropy_pair_eq_add_condEntropy μ P₂ Q hP₂ hQ
  have hassoc : staticEntropy μ (fun x => ((P₁ x, P₂ x), Q x)) =
      staticEntropy μ (fun x => (P₁ x, (P₂ x, Q x))) := by
    let e : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    have : (fun x => (P₁ x, (P₂ x, Q x))) = e ∘ (fun x => ((P₁ x, P₂ x), Q x)) := rfl
    rw [this, staticEntropy_comp_injective μ _ e.injective]
  have h4 := condEntropy_le_of_factor μ P₁ Q (fun x => (P₂ x, Q x)) Prod.snd rfl hP₁ hQ hP2Q
  linarith

private lemma staticEntropy_le_of_factor {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → α) (Q : X → β) (f : β → α) (hf : P = f ∘ Q)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    staticEntropy μ P ≤ staticEntropy μ Q := by
  have h1 := staticEntropy_pair_eq_add_condEntropy μ P Q hP hQ
  have h2 := staticEntropy_pair_eq_add_condEntropy μ Q P hQ hP
  have hcomm : staticEntropy μ (fun x => (P x, Q x)) =
      staticEntropy μ (fun x => (Q x, P x)) := by
    have : (fun x => (Q x, P x)) = Prod.swap ∘ (fun x => (P x, Q x)) := rfl
    rw [this, staticEntropy_comp_injective μ _ Prod.swap_injective]
  have h0 : condEntropy μ P Q = 0 := by rw [hf]; exact condEntropy_comp_eq_zero μ Q f
  have hnn : 0 ≤ condEntropy μ Q P := condEntropy_nonneg μ Q P
  linarith

private lemma staticEntropy_le_add_condEntropy {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    staticEntropy μ P ≤ staticEntropy μ Q + condEntropy μ P Q := by
  have h1 := staticEntropy_pair_eq_add_condEntropy μ P Q hP hQ
  have h2 := staticEntropy_pair_eq_add_condEntropy μ Q P hQ hP
  have hcomm : staticEntropy μ (fun x => (P x, Q x)) =
      staticEntropy μ (fun x => (Q x, P x)) := by
    have : (fun x => (Q x, P x)) = Prod.swap ∘ (fun x => (P x, Q x)) := rfl
    rw [this, staticEntropy_comp_injective μ _ Prod.swap_injective]
  have hnn : 0 ≤ condEntropy μ Q P := condEntropy_nonneg μ Q P
  linarith

private lemma condEntropy_comp_measurePreserving {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) :
    condEntropy μ (P ∘ T) (Q ∘ T) = condEntropy μ P Q := by
  unfold condEntropy
  refine Finset.sum_congr rfl fun b _ => ?_
  have hqb : μ ((Q ∘ T) ⁻¹' {b}) = μ (Q ⁻¹' {b}) := by
    simpa [Set.preimage_comp] using hT.measure_preimage (hQ b).nullMeasurableSet
  rw [hqb]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hab : μ ((P ∘ T) ⁻¹' {a} ∩ (Q ∘ T) ⁻¹' {b}) = μ (P ⁻¹' {a} ∩ Q ⁻¹' {b}) := by
    have hset : (P ∘ T) ⁻¹' {a} ∩ (Q ∘ T) ⁻¹' {b} = T ⁻¹' (P ⁻¹' {a} ∩ Q ⁻¹' {b}) := by
      ext x; simp
    rw [hset]
    exact hT.measure_preimage ((hP a).inter (hQ b)).nullMeasurableSet
  rw [hab]

/-- Fano's inequality: `H_μ(P | Q) ≤ η(δ) + η(1 - δ) + δ log |α|`, where
`δ = (μ {x | P x ≠ Q x}).toReal`. -/
private lemma condEntropy_le_fano {X α : Type*} [MeasurableSpace X] [Fintype α] [DecidableEq α]
    (μ : Measure X) [IsProbabilityMeasure μ] (P Q : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ a, MeasurableSet (Q ⁻¹' {a})) :
    condEntropy μ P Q ≤
      Real.negMulLog (μ {x | P x ≠ Q x}).toReal +
      Real.negMulLog (1 - (μ {x | P x ≠ Q x}).toReal) +
      (μ {x | P x ≠ Q x}).toReal * Real.log (Fintype.card α : ℝ) := by
  let E : X → Bool := fun x => decide (P x = Q x)
  have hEeq : E ⁻¹' {true} = ⋃ a : α, P ⁻¹' {a} ∩ Q ⁻¹' {a} := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨P x, rfl, h.symm⟩, fun ⟨a, h1, h2⟩ => h1.trans h2.symm⟩
  have hEne : E ⁻¹' {false} = {x | P x ≠ Q x} := by
    ext x
    simp [E]
  have hE : ∀ e : Bool, MeasurableSet (E ⁻¹' {e}) := by
    intro e
    cases e
    · have : E ⁻¹' {false} = (E ⁻¹' {true})ᶜ := by
        ext x; simp [E]
      rw [this, hEeq]
      exact (MeasurableSet.iUnion fun a => (hP a).inter (hQ a)).compl
    · rw [hEeq]
      exact MeasurableSet.iUnion fun a => (hP a).inter (hQ a)
  have hEQ : ∀ p : Bool × α, MeasurableSet ((fun x => (E x, Q x)) ⁻¹' {p}) := by
    intro p
    have : (fun x => (E x, Q x)) ⁻¹' {p} = E ⁻¹' {p.1} ∩ Q ⁻¹' {p.2} := by
      ext x; simp [Prod.ext_iff]
    rw [this]; exact (hE p.1).inter (hQ p.2)
  have hPE : ∀ p : α × Bool, MeasurableSet ((fun x => (P x, E x)) ⁻¹' {p}) := by
    intro p
    have : (fun x => (P x, E x)) ⁻¹' {p} = P ⁻¹' {p.1} ∩ E ⁻¹' {p.2} := by
      ext x; simp [Prod.ext_iff]
    rw [this]; exact (hP p.1).inter (hE p.2)
  have hchain : condEntropy μ (fun x => (P x, E x)) Q =
      condEntropy μ E Q + condEntropy μ P (fun x => (E x, Q x)) := by
    have h1 := staticEntropy_pair_eq_add_condEntropy μ (fun x => (P x, E x)) Q hPE hQ
    have h2 := staticEntropy_pair_eq_add_condEntropy μ P (fun x => (E x, Q x)) hP hEQ
    have h3 := staticEntropy_pair_eq_add_condEntropy μ E Q hE hQ
    have hassoc : staticEntropy μ (fun x => ((P x, E x), Q x)) =
        staticEntropy μ (fun x => (P x, (E x, Q x))) := by
      let e : (α × Bool) × α ≃ α × (Bool × α) := Equiv.prodAssoc α Bool α
      have : (fun x => (P x, (E x, Q x))) = e ∘ (fun x => ((P x, E x), Q x)) := rfl
      rw [this, staticEntropy_comp_injective μ _ e.injective]
    linarith
  have hle_pe : condEntropy μ P Q ≤ condEntropy μ (fun x => (P x, E x)) Q := by
    have h1 := staticEntropy_pair_eq_add_condEntropy μ P Q hP hQ
    have h2 := staticEntropy_pair_eq_add_condEntropy μ (fun x => (P x, E x)) Q hPE hQ
    have h3 := staticEntropy_le_of_factor μ (fun x => (P x, Q x)) (fun x => ((P x, E x), Q x))
      (fun p => (p.1.1, p.2)) rfl
      (fun p => by
        have : (fun x => (P x, Q x)) ⁻¹' {p} = P ⁻¹' {p.1} ∩ Q ⁻¹' {p.2} := by
          ext x; simp [Prod.ext_iff]
        rw [this]; exact (hP p.1).inter (hQ p.2))
      (fun p => by
        have : (fun x => ((P x, E x), Q x)) ⁻¹' {p} =
            (fun x => (P x, E x)) ⁻¹' {p.1} ∩ Q ⁻¹' {p.2} := by
          ext x; simp [Prod.ext_iff]
        rw [this]; exact (hPE p.1).inter (hQ p.2))
    linarith
  have hE_bound : condEntropy μ E Q ≤
      Real.negMulLog (μ {x | P x ≠ Q x}).toReal +
      Real.negMulLog (1 - (μ {x | P x ≠ Q x}).toReal) := by
    refine (condEntropy_le_staticEntropy μ E Q hE hQ).trans_eq ?_
    unfold staticEntropy
    rw [Fintype.sum_bool]
    have hsum1 : (μ (E ⁻¹' {true})).toReal + (μ (E ⁻¹' {false})).toReal = 1 := by
      have := sum_measure_preimage μ E hE
      rwa [Fintype.sum_bool] at this
    rw [hEne] at hsum1 ⊢
    have htrue : (μ (E ⁻¹' {true})).toReal = 1 - (μ {x | P x ≠ Q x}).toReal := by linarith
    rw [htrue, add_comm]
  have hP_EQ : condEntropy μ P (fun x => (E x, Q x)) ≤
      (μ {x | P x ≠ Q x}).toReal * Real.log (Fintype.card α : ℝ) := by
    unfold condEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue_zero : ∑ b : α, (μ ((fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal *
        ∑ a : α, Real.negMulLog ((μ (P ⁻¹' {a} ∩ (fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal /
          (μ ((fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : (μ ((fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal = 0
      · simp [hb]
      · suffices h : ∑ a : α, Real.negMulLog
            ((μ (P ⁻¹' {a} ∩ (fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal /
              (μ ((fun x => (E x, Q x)) ⁻¹' {(true, b)})).toReal) = 0 by
          rw [h, mul_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hab : a = b
        · subst hab
          have hset : P ⁻¹' {a} ∩ (fun x => (E x, Q x)) ⁻¹' {(true, a)} =
              (fun x => (E x, Q x)) ⁻¹' {(true, a)} := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Prod.mk.injEq, and_iff_right_iff_imp]
            intro ⟨he, hq⟩
            have hpeq : P x = Q x := decide_eq_true_eq.mp he
            exact hpeq.trans hq
          rw [hset, div_self hb, Real.negMulLog_one]
        · have hset : P ⁻¹' {a} ∩ (fun x => (E x, Q x)) ⁻¹' {(true, b)} = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hp, he, hq⟩
            have hpeq : P x = Q x := decide_eq_true_eq.mp he
            exact hab (hp.symm.trans (hpeq.trans hq))
          rw [hset, measure_empty, ENNReal.toReal_zero, zero_div, Real.negMulLog_zero]
    rw [htrue_zero, zero_add]
    have hfalse_le : ∑ b : α, (μ ((fun x => (E x, Q x)) ⁻¹' {(false, b)})).toReal *
        ∑ a : α, Real.negMulLog ((μ (P ⁻¹' {a} ∩ (fun x => (E x, Q x)) ⁻¹' {(false, b)})).toReal /
          (μ ((fun x => (E x, Q x)) ⁻¹' {(false, b)})).toReal) ≤
        ∑ b : α, (μ ((fun x => (E x, Q x)) ⁻¹' {(false, b)})).toReal *
          Real.log (Fintype.card α : ℝ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : (μ ((fun x => (E x, Q x)) ⁻¹' {(false, b)})).toReal = 0
      · simp [hb]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine sum_negMulLog_le_log_card
          (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
        rw [← Finset.sum_div, sum_measure_preimage_inter μ P hP (hEQ (false, b)), div_self hb]
    refine hfalse_le.trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    have hpre : ∀ b : α, (fun x => (E x, Q x)) ⁻¹' {(false, b)} = Q ⁻¹' {b} ∩ E ⁻¹' {false} := by
      intro b; ext x; simp [Prod.ext_iff, and_comm]
    simp_rw [hpre]
    rw [sum_measure_preimage_inter μ Q hQ (hE false), hEne]
  linarith

end StaticAndConditionalEntropy

section DynamicalEntropy

private lemma measurableSet_dynPartition_preimage {X α : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) (P : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (n : ℕ) (w : Fin n → α) :
    MeasurableSet (dynPartition T P n ⁻¹' {w}) := by
  have hpre : dynPartition T P n ⁻¹' {w} = ⋂ j : Fin n, T^[j.val] ⁻¹' (P ⁻¹' {w j}) := by
    ext x
    simp [dynPartition, funext_iff]
  rw [hpre]
  exact MeasurableSet.iInter fun j => (hT.iterate j.val) (hP (w j))

private lemma dynPartition_subadditive {X α : Type*} [MeasurableSpace X] [Fintype α]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → α)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) :
    Subadditive (fun n => staticEntropy μ (dynPartition T P n)) := by
  intro n k
  let e : (Fin (n + k) → α) ≃ (Fin n → α) × (Fin k → α) :=
    { toFun := fun w => (fun i => w (Fin.castAdd k i), fun j => w (Fin.natAdd n j))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun w => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp
        · simp
      right_inv := fun ⟨w1, w2⟩ => by
        ext i <;> simp }
  have hcomp : e ∘ dynPartition T P (n + k) =
      fun x => (dynPartition T P n x, dynPartition T P k (T^[n] x)) := by
    funext x
    refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, dynPartition, Fin.val_natAdd]
    rw [add_comm, Function.iterate_add_apply]
  have heq : staticEntropy μ (dynPartition T P (n + k)) =
      staticEntropy μ (fun x => (dynPartition T P n x, dynPartition T P k (T^[n] x))) := by
    rw [← hcomp, staticEntropy_comp_injective μ _ e.injective]
  dsimp only
  rw [heq]
  have h1 := staticEntropy_pair_le μ (dynPartition T P n) (dynPartition T P k ∘ T^[n])
    (measurableSet_dynPartition_preimage hT.measurable P hP n)
    (fun w => (hT.measurable.iterate n)
      (measurableSet_dynPartition_preimage hT.measurable P hP k w))
  have hshift : staticEntropy μ (dynPartition T P k ∘ T^[n]) =
      staticEntropy μ (dynPartition T P k) := by
    rw [← staticEntropy_map (hT.measurable.iterate n) (dynPartition T P k)
      (measurableSet_dynPartition_preimage hT.measurable P hP k),
      (hT.iterate n).map_eq]
  exact h1.trans (by rw [hshift])

private lemma tendsto_partitionEntropy {X : Type*} [MeasurableSpace X] {m : ℕ}
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → Fin m) (hP : Measurable P) :
    Tendsto (fun n : ℕ => staticEntropy μ (dynPartition T P n) / (n : ℝ))
      atTop (𝓝 (partitionEntropy T μ P)) := by
  have hPm : ∀ a, MeasurableSet (P ⁻¹' {a}) := fun a => hP (measurableSet_singleton a)
  have hsub := dynPartition_subadditive hT P hPm
  have hbdd : BddBelow (Set.range fun n : ℕ => staticEntropy μ (dynPartition T P n) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (staticEntropy_nonneg μ _) (Nat.cast_nonneg n)
  have ht := hsub.tendsto_lim hbdd
  have hlim : partitionEntropy T μ P = hsub.lim := ht.limUnder_eq
  rwa [hlim]

private lemma partitionEntropy_nonneg {X : Type*} [MeasurableSpace X] {m : ℕ}
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → Fin m) (hP : Measurable P) :
    0 ≤ partitionEntropy T μ P := by
  exact ge_of_tendsto' (tendsto_partitionEntropy hT P hP) fun n =>
    div_nonneg (staticEntropy_nonneg μ _) (Nat.cast_nonneg n)

private lemma condEntropy_dynPartition_le {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → α) (Q : X → β)
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b})) (n : ℕ) :
    condEntropy μ (dynPartition T P n) (dynPartition T Q n) ≤ n * condEntropy μ P Q := by
  induction n with
  | zero =>
    have h0 : condEntropy μ (dynPartition T P 0) (dynPartition T Q 0) = 0 := by
      have : dynPartition T P 0 = (fun _ => Fin.elim0) ∘ dynPartition T Q 0 := by
        funext x j; exact Fin.elim0 j
      rw [this]
      exact condEntropy_comp_eq_zero μ _ _
    simp [h0]
  | succ n ih =>
    let eA : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨w1, a⟩ => by
          ext i
          · simp
          · simp }
    have hPA : ∀ w, MeasurableSet (dynPartition T P n ⁻¹' {w}) :=
      measurableSet_dynPartition_preimage hT.measurable P hP n
    have hPn : ∀ a, MeasurableSet ((P ∘ T^[n]) ⁻¹' {a}) :=
      fun a => (hT.measurable.iterate n) (hP a)
    have hQA : ∀ w, MeasurableSet (dynPartition T Q n ⁻¹' {w}) :=
      measurableSet_dynPartition_preimage hT.measurable Q hQ n
    have hQn : ∀ b, MeasurableSet ((Q ∘ T^[n]) ⁻¹' {b}) :=
      fun b => (hT.measurable.iterate n) (hQ b)
    have hQA1 : ∀ w, MeasurableSet (dynPartition T Q (n + 1) ⁻¹' {w}) :=
      measurableSet_dynPartition_preimage hT.measurable Q hQ (n + 1)
    have hPA1 : ∀ w, MeasurableSet (dynPartition T P (n + 1) ⁻¹' {w}) :=
      measurableSet_dynPartition_preimage hT.measurable P hP (n + 1)
    have heq_cond : condEntropy μ (dynPartition T P (n + 1)) (dynPartition T Q (n + 1)) =
        condEntropy μ (fun x => (dynPartition T P n x, (P ∘ T^[n]) x))
          (dynPartition T Q (n + 1)) := by
      have h1 := staticEntropy_pair_eq_add_condEntropy μ (dynPartition T P (n + 1))
        (dynPartition T Q (n + 1)) hPA1 hQA1
      have h2 := staticEntropy_pair_eq_add_condEntropy μ
        (fun x => (dynPartition T P n x, (P ∘ T^[n]) x)) (dynPartition T Q (n + 1))
        (fun p => by
          have : (fun x => (dynPartition T P n x, (P ∘ T^[n]) x)) ⁻¹' {p} =
              dynPartition T P n ⁻¹' {p.1} ∩ (P ∘ T^[n]) ⁻¹' {p.2} := by
            ext x; simp [Prod.ext_iff]
          rw [this]; exact (hPA p.1).inter (hPn p.2))
        hQA1
      have hcomp : (fun x => ((dynPartition T P n x, (P ∘ T^[n]) x), dynPartition T Q (n + 1) x)) =
          (Prod.map eA id) ∘ (fun x => (dynPartition T P (n + 1) x, dynPartition T Q (n + 1) x)) := by
        funext x
        refine Prod.ext (Prod.ext (funext fun i => rfl) rfl) rfl
      have hst : staticEntropy μ
          (fun x => ((dynPartition T P n x, (P ∘ T^[n]) x), dynPartition T Q (n + 1) x)) =
          staticEntropy μ (fun x => (dynPartition T P (n + 1) x, dynPartition T Q (n + 1) x)) := by
        rw [hcomp, staticEntropy_comp_injective μ _ (eA.injective.prodMap Function.injective_id)]
      linarith
    rw [heq_cond]
    have hsplit := condEntropy_pair_left_le μ (dynPartition T P n) (P ∘ T^[n])
      (dynPartition T Q (n + 1)) hPA hPn hQA1
    have hfac1 : condEntropy μ (dynPartition T P n) (dynPartition T Q (n + 1)) ≤
        condEntropy μ (dynPartition T P n) (dynPartition T Q n) :=
      condEntropy_le_of_factor μ (dynPartition T P n) (dynPartition T Q n)
        (dynPartition T Q (n + 1)) (fun w i => w i.castSucc) rfl hPA hQA hQA1
    have hfac2 : condEntropy μ (P ∘ T^[n]) (dynPartition T Q (n + 1)) ≤
        condEntropy μ (P ∘ T^[n]) (Q ∘ T^[n]) :=
      condEntropy_le_of_factor μ (P ∘ T^[n]) (Q ∘ T^[n])
        (dynPartition T Q (n + 1)) (fun w => w (Fin.last n)) rfl hPn hQn hQA1
    have hinv : condEntropy μ (P ∘ T^[n]) (Q ∘ T^[n]) = condEntropy μ P Q :=
      condEntropy_comp_measurePreserving (hT.iterate n) P Q hP hQ
    push_cast
    linarith

/-- Rokhlin's inequality: `h_T(μ, P) ≤ h_T(μ, Q) + H_μ(P | Q)`. -/
private lemma partitionEntropy_le_add_condEntropy {X : Type*} [MeasurableSpace X] {m₁ m₂ : ℕ}
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → Fin m₁) (Q : X → Fin m₂)
    (hP : Measurable P) (hQ : Measurable Q) :
    partitionEntropy T μ P ≤ partitionEntropy T μ Q + condEntropy μ P Q := by
  have hPm : ∀ a, MeasurableSet (P ⁻¹' {a}) := fun a => hP (measurableSet_singleton a)
  have hQm : ∀ b, MeasurableSet (Q ⁻¹' {b}) := fun b => hQ (measurableSet_singleton b)
  have htP := tendsto_partitionEntropy hT P hP
  have htQ := (tendsto_partitionEntropy hT Q hQ).add_const (condEntropy μ P Q)
  refine le_of_tendsto_of_tendsto' htP htQ fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero, zero_add]
    exact condEntropy_nonneg μ P Q
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 := staticEntropy_le_add_condEntropy μ (dynPartition T P n) (dynPartition T Q n)
      (measurableSet_dynPartition_preimage hT.measurable P hPm n)
      (measurableSet_dynPartition_preimage hT.measurable Q hQm n)
    have h2 := condEntropy_dynPartition_le hT P Q hPm hQm n
    have h3 : staticEntropy μ (dynPartition T P n) ≤
        staticEntropy μ (dynPartition T Q n) + (n : ℝ) * condEntropy μ P Q := by linarith
    have h4 := div_le_div_of_nonneg_right h3 hn0.le
    rwa [add_div, mul_div_cancel_left₀ _ hn0.ne'] at h4

private lemma partitionEntropy_le_of_factor {X : Type*} [MeasurableSpace X] {m₁ m₂ : ℕ}
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (P : X → Fin m₁) (Q : X → Fin m₂)
    (hP : Measurable P) (hQ : Measurable Q) (f : Fin m₂ → Fin m₁) (hf : P = f ∘ Q) :
    partitionEntropy T μ P ≤ partitionEntropy T μ Q := by
  have h := partitionEntropy_le_add_condEntropy hT P Q hP hQ
  have h0 : condEntropy μ P Q = 0 := by rw [hf]; exact condEntropy_comp_eq_zero μ Q f
  linarith

end DynamicalEntropy

section CompactMetricGenerator

/-- Two disjoint compact sets in a metric space have a strictly positive separation distance. -/
private lemma exists_pos_dist_of_disjoint_compact {Y : Type*} [MetricSpace Y]
    {K₁ K₂ : Set Y} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, r ≤ dist x y := by
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · have hcomp : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
    have hcont : ContinuousOn (fun p : Y × Y => dist p.1 p.2) (K₁ ×ˢ K₂) :=
      continuous_dist.continuousOn
    obtain ⟨⟨x₀, y₀⟩, hxy₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hne_xy : x₀ ≠ y₀ := fun heq =>
      Set.disjoint_left.mp hdisj hxy₀.1 (heq ▸ hxy₀.2)
    refine ⟨dist x₀ y₀, dist_pos.mpr hne_xy, fun x hx y hy =>
      hmin (show (x, y) ∈ K₁ ×ˢ K₂ from ⟨hx, hy⟩)⟩
  · refine ⟨1, zero_lt_one, fun x hx y hy => ?_⟩
    exact False.elim (hne ⟨(x, y), hx, hy⟩)

/-- Mesh-to-0 generator theorem: on any compact metric space `Y` with a `T`-invariant Borel
probability measure `η`, if `P_k` is a sequence of finite measurable partitions whose mesh tends
to `0`, then `ksEntropy T η = ⨆ k, ENNReal.ofReal (partitionEntropy T η (P k))`. -/
private lemma ksEntropy_eq_iSup_mesh_zero {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {T : Y → Y} {η : Measure Y} [IsProbabilityMeasure η]
    (hT : MeasurePreserving T η η)
    {M : ℕ → ℕ} (P : ∀ k, Y → Fin (M k)) (hPm : ∀ k, Measurable (P k))
    (hmesh : ∀ r : ℝ, 0 < r → ∃ K : ℕ, ∀ k ≥ K, ∀ x y : Y, P k x = P k y → dist x y < r) :
    ksEntropy T η = ⨆ k : ℕ, ENNReal.ofReal (partitionEntropy T η (P k)) := by
  classical
  refine le_antisymm ?_ ?_
  · unfold ksEntropy
    refine iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => ?_
    by_cases hm : m = 0
    · subst hm
      have hne : Nonempty Y := MeasureTheory.nonempty_of_isProbabilityMeasure η
      exact Fin.elim0 (Q (Classical.arbitrary Y))
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have happrox : ∀ ε : ℝ, 0 < ε →
          ∃ k : ℕ, partitionEntropy T η Q ≤ partitionEntropy T η (P k) + ε := by
        intro ε hε
        let fano : ℝ → ℝ := fun d =>
          Real.negMulLog d + Real.negMulLog (1 - d) + d * Real.log (m : ℝ)
        have hfano_cont : Continuous fano := by
          refine ((Real.continuous_negMulLog.add
            (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).add
            (continuous_id.mul continuous_const))
        have hfano0 : fano 0 = 0 := by simp [fano]
        have htend : Tendsto fano (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa [hfano0] using (hfano_cont.continuousAt (x := (0 : ℝ))).tendsto
        obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
        have hδ'_pos : (0 : ℝ) < δ / (m + 1 : ℝ) := by positivity
        have hδ'_ne : ENNReal.ofReal (δ / (m + 1 : ℝ)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hδ'_pos).ne'
        -- By inner regularity on the compact metric space `Y`, approximate each fiber by a compact.
        have hcomp_exists : ∀ i : Fin m,
            ∃ K : Set Y, K ⊆ Q ⁻¹' {i} ∧ IsCompact K ∧
              η (Q ⁻¹' {i} \ K) < ENNReal.ofReal (δ / (m + 1 : ℝ)) := by
          intro i
          exact (hQ (measurableSet_singleton i)).exists_isCompact_sdiff_lt (measure_ne_top η _)
            hδ'_ne
        choose K hKsub hKcomp hKdiff using hcomp_exists
        -- Find a uniform positive separation `r` between distinct compact sets `K i` and `K j`.
        have hsep : ∀ p : Fin m × Fin m,
            ∃ r : ℝ, 0 < r ∧ (p.1 ≠ p.2 → ∀ x ∈ K p.1, ∀ y ∈ K p.2, r ≤ dist x y) := by
          intro ⟨i, j⟩
          by_cases hij : i = j
          · exact ⟨1, zero_lt_one, fun h => False.elim (h hij)⟩
          · have hdisj : Disjoint (K i) (K j) := by
              rw [Set.disjoint_left]
              intro x hx1 hx2
              have h1 : Q x = i := hKsub i hx1
              have h2 : Q x = j := hKsub j hx2
              exact hij (h1.symm.trans h2)
            obtain ⟨r, hrpos, hr⟩ :=
              exists_pos_dist_of_disjoint_compact (hKcomp i) (hKcomp j) hdisj
            exact ⟨r, hrpos, fun _ => hr⟩
        choose r_pair hr_pos hr_dist using hsep
        let S : Finset (Fin m × Fin m) := Finset.univ
        have hSne : S.Nonempty := ⟨(⟨0, hm_pos⟩, ⟨0, hm_pos⟩), Finset.mem_univ _⟩
        let r : ℝ := S.inf' hSne r_pair
        have hrpos : 0 < r := (Finset.lt_inf'_iff hSne).mpr fun p _ => hr_pos p
        obtain ⟨k, hk⟩ := hmesh r hrpos
        have hk_mesh : ∀ x y : Y, P k x = P k y → dist x y < r := hk k le_rfl
        -- Define `f : Fin (M k) → Fin m` mapping each cell of `P k` that meets `K i` to `i`.
        let f : Fin (M k) → Fin m := fun c =>
          if h : ∃ i : Fin m, ∃ x ∈ K i, P k x = c then Classical.choose h else ⟨0, hm_pos⟩
        let Q' : Y → Fin m := f ∘ P k
        have hQ'_meas : Measurable Q' := (measurable_of_countable f).comp (hPm k)
        have hagree : ∀ i : Fin m, ∀ x ∈ K i, Q' x = Q x := by
          intro i x hx
          have hex : ∃ j : Fin m, ∃ y ∈ K j, P k y = P k x := ⟨i, x, hx, rfl⟩
          have hchoose : ∃ y ∈ K (Classical.choose hex), P k y = P k x := Classical.choose_spec hex
          obtain ⟨y, hy, hpy⟩ := hchoose
          have heq_ij : Classical.choose hex = i := by
            by_contra hne_ij
            have hd1 : r ≤ dist y x :=
              (Finset.inf'_le r_pair (Finset.mem_univ (Classical.choose hex, i))).trans
                (hr_dist (Classical.choose hex, i) hne_ij y hy x hx)
            have hd2 : dist y x < r := hk_mesh y x hpy
            linarith
          have hQx : Q x = i := hKsub i hx
          simp only [Q', Function.comp_apply, f, dif_pos hex, heq_ij, hQx]
        have hdiff_sub : {x : Y | Q x ≠ Q' x} ⊆ ⋃ i : Fin m, Q ⁻¹' {i} \ K i := by
          intro x hx
          simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨Q x, rfl, fun hxK => hx (hagree (Q x) x hxK).symm⟩
        have hdiff_lt : (η {x : Y | Q x ≠ Q' x}).toReal < δ := by
          have hle1 : η {x : Y | Q x ≠ Q' x} ≤ ∑ i : Fin m, η (Q ⁻¹' {i} \ K i) := by
            calc η {x : Y | Q x ≠ Q' x}
                ≤ η (⋃ i : Fin m, Q ⁻¹' {i} \ K i) := measure_mono hdiff_sub
              _ ≤ ∑' i : Fin m, η (Q ⁻¹' {i} \ K i) := measure_iUnion_le _
              _ = ∑ i : Fin m, η (Q ⁻¹' {i} \ K i) := tsum_fintype _
          have hle2 : (η {x : Y | Q x ≠ Q' x}).toReal ≤
              ∑ i : Fin m, (η (Q ⁻¹' {i} \ K i)).toReal := by
            rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top η _)]
            exact ENNReal.toReal_mono
              (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top η _) hle1
          have hlt_i : ∀ i : Fin m, (η (Q ⁻¹' {i} \ K i)).toReal < δ / (m + 1 : ℝ) := by
            intro i
            have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hKdiff i)
            rwa [ENNReal.toReal_ofReal hδ'_pos.le] at h
          have hlt2 : ∑ i : Fin m, (η (Q ⁻¹' {i} \ K i)).toReal <
              ∑ _i : Fin m, (δ / (m + 1 : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty
              ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i _ => hlt_i i)
          have hsum_eq : ∑ _i : Fin m, (δ / (m + 1 : ℝ)) =
              (m : ℝ) * (δ / (m + 1 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hfrac : (m : ℝ) * (δ / (m + 1 : ℝ)) < δ := by
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hm1]
            nlinarith
          linarith
        have hcond_lt : condEntropy η Q Q' < ε := by
          have hfano_le := condEntropy_le_fano η Q Q'
            (fun a => hQ (measurableSet_singleton a))
            (fun a => hQ'_meas (measurableSet_singleton a))
          simp only [Fintype.card_fin] at hfano_le
          have hdist_d : dist (η {x : Y | Q x ≠ Q' x}).toReal 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
            exact hdiff_lt
          have hfano_eps : |fano (η {x : Y | Q x ≠ Q' x}).toReal| < ε := by
            simpa [Real.dist_eq] using hδ hdist_d
          have hfano_lt : fano (η {x : Y | Q x ≠ Q' x}).toReal < ε :=
            (le_abs_self _).trans_lt hfano_eps
          exact hfano_le.trans_lt hfano_lt
        refine ⟨k, ?_⟩
        have hrokh := partitionEntropy_le_add_condEntropy hT Q Q' hQ hQ'_meas
        have hfac := partitionEntropy_le_of_factor hT Q' (P k) hQ'_meas (hPm k) f rfl
        linarith
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      obtain ⟨k, hk⟩ := happrox (δ : ℝ) hδpos
      calc ENNReal.ofReal (partitionEntropy T η Q)
          ≤ ENNReal.ofReal (partitionEntropy T η (P k) + (δ : ℝ)) :=
            ENNReal.ofReal_le_ofReal hk
        _ ≤ ENNReal.ofReal (partitionEntropy T η (P k)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (partitionEntropy T η (P k)) + (δ : ENNReal) := by
            rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ j : ℕ, ENNReal.ofReal (partitionEntropy T η (P j))) + (δ : ENNReal) :=
            add_le_add_left (le_iSup (fun j => ENNReal.ofReal (partitionEntropy T η (P j))) k) _
  · refine iSup_le fun k => ?_
    unfold ksEntropy
    exact le_iSup_of_le (M k) (le_iSup_of_le (P k) (le_iSup_of_le (hPm k) le_rfl))

/-- Existence of a single finite measurable partition of a compact metric space with mesh `< ε`. -/
private lemma exists_finite_partition_mesh {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (B : Y → Fin N), Measurable B ∧
      ∀ x y : Y, B x = B y → dist x y < ε := by
  classical
  have hcov : (Set.univ : Set Y) ⊆ ⋃ x : Y, Metric.ball x (ε / 2) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover
    (fun x : Y => Metric.ball x (ε / 2)) (fun _ => Metric.isOpen_ball) hcov
  let N := t.card
  let e : Fin N ≃ t := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let c : Fin N → Y := fun i => (e i).val
  have hcov_c : ∀ x : Y, ∃ i : Fin N, x ∈ Metric.ball (c i) (ε / 2) := by
    intro x
    have hx : x ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) := ht (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨y, hyt, hyx⟩ := hx
    refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
    simpa [c] using hyx
  let B : Y → Fin N := fun x =>
    ⟨Nat.find (show ∃ k : ℕ, ∃ hk : k < N, x ∈ Metric.ball (c ⟨k, hk⟩) (ε / 2) from by
      obtain ⟨i, hi⟩ := hcov_c x; exact ⟨i.val, i.isLt, hi⟩),
      (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < N, x ∈ Metric.ball (c ⟨k, hk⟩) (ε / 2) from by
        obtain ⟨i, hi⟩ := hcov_c x; exact ⟨i.val, i.isLt, hi⟩)).1⟩
  have hB_mem : ∀ x : Y, x ∈ Metric.ball (c (B x)) (ε / 2) := fun x =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < N, x ∈ Metric.ball (c ⟨k, hk⟩) (ε / 2) from by
      obtain ⟨i, hi⟩ := hcov_c x; exact ⟨i.val, i.isLt, hi⟩)).2
  have hB_min : ∀ (x : Y) (j : Fin N), j < B x → x ∉ Metric.ball (c j) (ε / 2) := by
    intro x j hj hxj
    have hspec := Nat.find_min (show ∃ k : ℕ, ∃ hk : k < N, x ∈ Metric.ball (c ⟨k, hk⟩) (ε / 2) from by
      obtain ⟨i, hi⟩ := hcov_c x; exact ⟨i.val, i.isLt, hi⟩) hj
    exact hspec ⟨j.isLt, hxj⟩
  have hB_pre : ∀ i : Fin N,
      B ⁻¹' {i} = Metric.ball (c i) (ε / 2) \ ⋃ (j : Fin N) (_ : j < i), Metric.ball (c j) (ε / 2) := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    constructor
    · intro hBx
      rw [← hBx]
      exact ⟨hB_mem x, fun j hj => hB_min x j hj⟩
    · rintro ⟨hxi, hnot⟩
      apply Fin.ext
      apply le_antisymm
      · exact Nat.find_min' _ ⟨i.isLt, hxi⟩
      · by_contra hlt
        push Not at hlt
        exact hnot (B x) hlt (hB_mem x)
  have hB_meas : Measurable B := by
    refine measurable_to_countable' fun i => ?_
    rw [hB_pre i]
    refine Metric.isOpen_ball.measurableSet.diff ?_
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet
  refine ⟨N, B, hB_meas, fun x y hxy => ?_⟩
  have hx := hB_mem x
  have hy := hB_mem y
  rw [hxy] at hx
  rw [Metric.mem_ball] at hx hy
  calc dist x y ≤ dist x (c (B y)) + dist (c (B y)) y := dist_triangle _ _ _
    _ = dist x (c (B y)) + dist y (c (B y)) := by rw [dist_comm (c (B y)) y]
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := add_halves ε

/-- Refining sequence of finite measurable partitions of a compact metric space with mesh `→ 0`. -/
private structure RefiningPartitionSeq (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] where
  M : ℕ → ℕ
  P : ∀ k, Y → Fin (M k)
  meas : ∀ k, Measurable (P k)
  factor : ∀ k, ∃ f : Fin (M (k + 1)) → Fin (M k), P k = f ∘ P (k + 1)
  mesh : ∀ k, ∀ x y : Y, P k x = P k y → dist x y < 1 / ((k : ℝ) + 1)

private noncomputable def buildRefining {Y : Type*} {N : ℕ → ℕ}
    (B : ∀ k, Y → Fin (N k)) : (k : ℕ) → Σ m : ℕ, Y → Fin m
  | 0 => ⟨N 0, B 0⟩
  | k + 1 =>
    let prev := buildRefining B k
    ⟨prev.1 * N (k + 1), fun y => finProdFinEquiv (prev.2 y, B (k + 1) y)⟩

private noncomputable def mkRefiningPartitionSeq (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : RefiningPartitionSeq Y := by
  have hex : ∀ k : ℕ, ∃ (N : ℕ) (B : Y → Fin N),
      Measurable B ∧ ∀ x y : Y, B x = B y → dist x y < 1 / ((k : ℝ) + 1) :=
    fun k => exists_finite_partition_mesh (1 / ((k : ℝ) + 1)) (by positivity)
  let N : ℕ → ℕ := fun k => (hex k).choose
  let B : ∀ k, Y → Fin (N k) := fun k => (hex k).choose_spec.choose
  have hBm : ∀ k, Measurable (B k) := fun k => (hex k).choose_spec.choose_spec.1
  have hBmesh : ∀ k, ∀ x y : Y, B k x = B k y → dist x y < 1 / ((k : ℝ) + 1) :=
    fun k => (hex k).choose_spec.choose_spec.2
  have hmeas : ∀ k, Measurable (buildRefining B k).2 := by
    intro k
    induction k with
    | zero => exact hBm 0
    | succ k ih =>
      exact (measurable_of_countable finProdFinEquiv).comp (ih.prodMk (hBm (k + 1)))
  have hfac : ∀ k, ∃ f : Fin (buildRefining B (k + 1)).1 → Fin (buildRefining B k).1,
      (buildRefining B k).2 = f ∘ (buildRefining B (k + 1)).2 := by
    intro k
    refine ⟨fun c => (finProdFinEquiv.symm c).1, ?_⟩
    funext y
    simp only [buildRefining, Function.comp_apply, Equiv.symm_apply_apply]
  have hmesh : ∀ k, ∀ x y : Y, (buildRefining B k).2 x = (buildRefining B k).2 y →
      dist x y < 1 / ((k : ℝ) + 1) := by
    intro k x y hxy
    cases k with
    | zero => exact hBmesh 0 x y hxy
    | succ k =>
      have hpair : ((buildRefining B k).2 x, B (k + 1) x) =
          ((buildRefining B k).2 y, B (k + 1) y) :=
        finProdFinEquiv.injective hxy
      exact hBmesh (k + 1) x y (congrArg Prod.snd hpair)
  exact ⟨fun k => (buildRefining B k).1, fun k => (buildRefining B k).2, hmeas, hfac, hmesh⟩

private lemma refiningPartitionSeq_mesh_zero {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (S : RefiningPartitionSeq Y) :
    ∀ r : ℝ, 0 < r → ∃ K : ℕ, ∀ k ≥ K, ∀ x y : Y, S.P k x = S.P k y → dist x y < r := by
  intro r hr
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
  refine ⟨K, fun k hk x y hxy => (S.mesh k x y hxy).trans_le ?_⟩
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact hle.trans hK.le

end CompactMetricGenerator

section FlowEntropyEquality

private abbrev UnitI := Set.Icc (0 : ℝ) 1

private noncomputable def lambdaR : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure lambdaR := by
  constructor
  simp [lambdaR, Real.volume_Icc]

private noncomputable def lambdaI : Measure UnitI :=
  Measure.comap (Subtype.val : UnitI → ℝ) lambdaR

private lemma map_val_lambdaI : lambdaI.map (Subtype.val : UnitI → ℝ) = lambdaR := by
  have hemb : MeasurableEmbedding (Subtype.val : UnitI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  ext s hs
  rw [Measure.map_apply hemb.measurable hs]
  unfold lambdaI
  rw [Measure.comap_apply _ hemb.injective (fun t ht => hemb.measurableSet_image.mpr ht) _
    (hemb.measurable hs)]
  have himg : Subtype.val '' (Subtype.val ⁻¹' s : Set UnitI) = s ∩ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [UnitI, and_comm]
  rw [himg, lambdaR, Measure.restrict_apply hs, Measure.restrict_apply (hs.inter measurableSet_Icc),
    Set.inter_assoc, Set.inter_self]

private instance : IsProbabilityMeasure lambdaI := by
  constructor
  have hemb : MeasurableEmbedding (Subtype.val : UnitI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h := congrArg (fun m : Measure ℝ => m Set.univ) map_val_lambdaI
  rw [Measure.map_apply hemb.measurable MeasurableSet.univ, Set.preimage_univ] at h
  rwa [measure_univ (μ := lambdaR)] at h

private lemma flow_comm {X : Type*} (φ : ℝ → X → X)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (s t : ℝ) (x : X) :
    φ s (φ t x) = φ t (φ s x) := by
  rw [← hadd, add_comm, hadd]

private lemma flow_iterate_one {X : Type*} (φ : ℝ → X → X)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (t : ℝ) (n : ℕ) (x : X) :
    (φ 1)^[n] (φ t x) = φ t ((φ 1)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [flow_comm φ hadd 1 t x, ih]

private lemma flow_measurePreserving_map {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) (hinv : MeasurePreserving (φ 1) μ μ) (t : ℝ) :
    MeasurePreserving (φ 1) (μ.map (φ t)) (μ.map (φ t)) := by
  have hmt : Measurable (φ t) := (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  have hm1 : Measurable (φ 1) := (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm1, ?_⟩
  rw [Measure.map_map hm1 hmt]
  have hcomp : φ 1 ∘ φ t = φ t ∘ φ 1 := funext fun x => flow_comm φ hadd 1 t x
  rw [hcomp, ← Measure.map_map hmt hm1, hinv.map_eq]

private lemma flowAverage_eq_map_unitI {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    flowAverage φ μ = (lambdaI.prod μ).map (fun p : UnitI × X => φ p.1.val p.2) := by
  unfold flowAverage
  have hpi : Measurable (fun p : ℝ × X => φ p.1 p.2) := hcont.measurable
  have hval : Measurable (Prod.map (Subtype.val : UnitI → ℝ) (id : X → X)) :=
    measurable_subtype_coe.prodMap measurable_id
  have hprod : (lambdaI.prod μ).map (Prod.map (Subtype.val : UnitI → ℝ) (id : X → X)) =
      lambdaR.prod μ := by
    have hmp := (MeasurePreserving.mk measurable_subtype_coe map_val_lambdaI).prod
      (MeasurePreserving.id μ)
    exact hmp.map_eq
  rw [← lambdaR, ← hprod, Measure.map_map hpi hval]
  rfl

private lemma flowAverage_isProbability {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (flowAverage φ μ) := by
  change IsProbabilityMeasure ((lambdaR.prod μ).map (fun p : ℝ × X => φ p.1 p.2))
  exact Measure.isProbabilityMeasure_map hcont.measurable.aemeasurable

private lemma flowAverage_measurePreserving {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : MeasurePreserving (φ 1) μ μ) :
    MeasurePreserving (φ 1) (flowAverage φ μ) (flowAverage φ μ) := by
  have hm1 : Measurable (φ 1) := (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  have hpi : Measurable (fun p : ℝ × X => φ p.1 p.2) := hcont.measurable
  refine ⟨hm1, ?_⟩
  unfold flowAverage
  rw [Measure.map_map hm1 hpi]
  have hcomp : (φ 1) ∘ (fun p : ℝ × X => φ p.1 p.2) =
      (fun p : ℝ × X => φ p.1 p.2) ∘ Prod.map id (φ 1) := by
    funext ⟨t, x⟩
    exact flow_comm φ hadd 1 t x
  rw [hcomp, ← Measure.map_map hpi (measurable_id.prodMap hm1)]
  have hprod : MeasurePreserving (Prod.map id (φ 1)) (lambdaR.prod μ) (lambdaR.prod μ) :=
    (MeasurePreserving.id lambdaR).prod hinv
  change ((lambdaR.prod μ).map (Prod.map id (φ 1))).map (fun p : ℝ × X => φ p.1 p.2) = _
  rw [hprod.map_eq]
  rfl

/-- Product partition entropy under `id × T` equals the second-factor partition entropy. -/
private lemma partitionEntropy_prod_id {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {m₁ m₂ : ℕ} {T : X → X} {muA : Measure A} {μ : Measure X}
    [IsProbabilityMeasure muA] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (P₁ : A → Fin m₁) (P₂ : X → Fin m₂) (hP₁ : Measurable P₁) (hP₂ : Measurable P₂) :
    partitionEntropy (Prod.map id T) (muA.prod μ)
        (fun p : A × X => finProdFinEquiv (P₁ p.1, P₂ p.2)) =
      partitionEntropy T μ P₂ := by
  have hS : MeasurePreserving (Prod.map id T) (muA.prod μ) (muA.prod μ) :=
    (MeasurePreserving.id muA).prod hT
  have hP12 : Measurable (fun p : A × X => finProdFinEquiv (P₁ p.1, P₂ p.2)) :=
    (measurable_of_countable finProdFinEquiv).comp ((hP₁.comp measurable_fst).prodMk
      (hP₂.comp measurable_snd))
  have ht1 := tendsto_partitionEntropy hS _ hP12
  have ht2 : Tendsto (fun n : ℕ =>
      staticEntropy muA P₁ / (n : ℝ) + staticEntropy μ (dynPartition T P₂ n) / (n : ℝ))
      atTop (𝓝 (0 + partitionEntropy T μ P₂)) := by
    refine Filter.Tendsto.add ?_ (tendsto_partitionEntropy hT P₂ hP₂)
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [zero_add] at ht2
  have hev : (fun n : ℕ => staticEntropy (muA.prod μ)
      (dynPartition (Prod.map id T) (fun p => finProdFinEquiv (P₁ p.1, P₂ p.2)) n) / (n : ℝ))
      =ᶠ[atTop]
      (fun n : ℕ => staticEntropy muA P₁ / (n : ℝ) +
        staticEntropy μ (dynPartition T P₂ n) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    let ι : Fin m₁ × (Fin n → Fin m₂) → (Fin n → Fin (m₁ * m₂)) :=
      fun p j => finProdFinEquiv (p.1, p.2 j)
    have hι_inj : Function.Injective ι := by
      intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ h
      have h0 : finProdFinEquiv (a₁, w₁ ⟨0, hn_pos⟩) = finProdFinEquiv (a₂, w₂ ⟨0, hn_pos⟩) :=
        congrFun h ⟨0, hn_pos⟩
      have ha : a₁ = a₂ := congrArg Prod.fst (finProdFinEquiv.injective h0)
      have hw : w₁ = w₂ := funext fun j =>
        congrArg Prod.snd (finProdFinEquiv.injective (congrFun h j))
      exact Prod.ext ha hw
    have hcomp : dynPartition (Prod.map id T) (fun p => finProdFinEquiv (P₁ p.1, P₂ p.2)) n =
        ι ∘ (fun p : A × X => (P₁ p.1, dynPartition T P₂ n p.2)) := by
      funext ⟨a, x⟩ j
      have hiter : (Prod.map (id : A → A) T)^[j.val] (a, x) = (a, T^[j.val] x) := by
        induction j.val with
        | zero => rfl
        | succ k ih =>
          simp only [Function.iterate_succ_apply', ih, Prod.map_apply, id_eq]
      simp only [dynPartition, Function.comp_apply, ι, hiter]
    rw [hcomp, staticEntropy_comp_injective _ _ hι_inj,
      staticEntropy_prod_pair muA μ P₁ (dynPartition T P₂ n)
        (fun a => hP₁ (measurableSet_singleton a))
        (measurableSet_dynPartition_preimage hT.measurable P₂
          (fun b => hP₂ (measurableSet_singleton b)) n),
      add_div]
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

/-- Upper bound: `h_{φ 1}(flowAverage φ μ) ≤ h_{φ 1}(μ)`. -/
private lemma ksEntropy_flowAverage_le {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : MeasurePreserving (φ 1) μ μ) :
    ksEntropy (φ 1) (flowAverage φ μ) ≤ ksEntropy (φ 1) μ := by
  have : IsProbabilityMeasure (flowAverage φ μ) := flowAverage_isProbability φ hcont μ
  have hpiI_meas : Measurable (fun p : UnitI × X => φ p.1.val p.2) :=
    (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
  have hS : MeasurePreserving (Prod.map (id : UnitI → UnitI) (φ 1))
      (lambdaI.prod μ) (lambdaI.prod μ) :=
    (MeasurePreserving.id lambdaI).prod hinv
  have hSI := mkRefiningPartitionSeq UnitI
  have hSX := mkRefiningPartitionSeq X
  let R : ∀ k, UnitI × X → Fin (hSI.M k * hSX.M k) :=
    fun k p => finProdFinEquiv (hSI.P k p.1, hSX.P k p.2)
  have hRm : ∀ k, Measurable (R k) := fun k =>
    (measurable_of_countable finProdFinEquiv).comp
      ((hSI.meas k).comp measurable_fst |>.prodMk ((hSX.meas k).comp measurable_snd))
  have hRmesh : ∀ r : ℝ, 0 < r → ∃ K : ℕ, ∀ k ≥ K, ∀ p q : UnitI × X,
      R k p = R k q → dist p q < r := by
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    refine ⟨K, fun k hk p q hpq => ?_⟩
    have hpair := finProdFinEquiv.injective hpq
    have h1 := hSI.mesh k p.1 q.1 (congrArg Prod.fst hpair)
    have h2 := hSX.mesh k p.2 q.2 (congrArg Prod.snd hpair)
    have hmax : dist p q < 1 / ((k : ℝ) + 1) := max_lt h1 h2
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact hmax.trans_le (hle.trans hK.le)
  have hgen := ksEntropy_eq_iSup_mesh_zero hS R hRm hRmesh
  have hprod_le : ksEntropy (Prod.map (id : UnitI → UnitI) (φ 1)) (lambdaI.prod μ) ≤
      ksEntropy (φ 1) μ := by
    rw [hgen]
    refine iSup_le fun k => ?_
    rw [partitionEntropy_prod_id hinv (hSI.P k) (hSX.P k) (hSI.meas k) (hSX.meas k)]
    unfold ksEntropy
    exact le_iSup_of_le (hSX.M k) (le_iSup_of_le (hSX.P k) (le_iSup_of_le (hSX.meas k) le_rfl))
  refine le_trans ?_ hprod_le
  unfold ksEntropy
  refine iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => ?_
  let Q' : UnitI × X → Fin m := Q ∘ (fun p : UnitI × X => φ p.1.val p.2)
  have hQ' : Measurable Q' := hQ.comp hpiI_meas
  have hpeq : partitionEntropy (φ 1) (flowAverage φ μ) Q =
      partitionEntropy (Prod.map (id : UnitI → UnitI) (φ 1)) (lambdaI.prod μ) Q' := by
    unfold partitionEntropy
    congr 1
    funext n
    congr 1
    rw [flowAverage_eq_map_unitI φ hcont μ,
      staticEntropy_map hpiI_meas (dynPartition (φ 1) Q n)
        (measurableSet_dynPartition_preimage hinv.measurable Q
          (fun a => hQ (measurableSet_singleton a)) n)]
    congr 1
    funext ⟨t, x⟩ j
    have hiter : (Prod.map (id : UnitI → UnitI) (φ 1))^[j.val] (t, x) =
        (t, (φ 1)^[j.val] x) := by
      induction j.val with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, Prod.map_apply, id_eq]
    simp only [Function.comp_apply, dynPartition, Q', hiter, flow_iterate_one φ hadd]
  rw [hpeq]
  exact le_iSup_of_le m (le_iSup_of_le Q' (le_iSup_of_le hQ' le_rfl))

/-- Conjugacy invariance: `h_{φ 1}(μ.map (φ t)) = h_{φ 1}(μ)`. -/
private lemma ksEntropy_map_flow {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : MeasurePreserving (φ 1) μ μ) (t : ℝ) :
    ksEntropy (φ 1) (μ.map (φ t)) = ksEntropy (φ 1) μ := by
  have hmt : ∀ s : ℝ, Measurable (φ s) :=
    fun s => (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  have hle_dir : ∀ (η : Measure X) [IsProbabilityMeasure η],
      MeasurePreserving (φ 1) η η → ∀ s : ℝ,
      ksEntropy (φ 1) (η.map (φ s)) ≤ ksEntropy (φ 1) η := by
    intro η _ hη s
    unfold ksEntropy
    refine iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => ?_
    have hQs : Measurable (Q ∘ φ s) := hQ.comp (hmt s)
    have hpeq : partitionEntropy (φ 1) (η.map (φ s)) Q =
        partitionEntropy (φ 1) η (Q ∘ φ s) := by
      unfold partitionEntropy
      congr 1
      funext n
      congr 1
      rw [staticEntropy_map (hmt s) (dynPartition (φ 1) Q n)
        (measurableSet_dynPartition_preimage hη.measurable Q
          (fun a => hQ (measurableSet_singleton a)) n)]
      congr 1
      funext x j
      simp only [Function.comp_apply, dynPartition, flow_iterate_one φ hadd]
    rw [hpeq]
    exact le_iSup_of_le m (le_iSup_of_le (Q ∘ φ s) (le_iSup_of_le hQs le_rfl))
  refine le_antisymm (hle_dir μ hinv t) ?_
  have : IsProbabilityMeasure (μ.map (φ t)) :=
    Measure.isProbabilityMeasure_map (hmt t).aemeasurable
  have hinv_t := flow_measurePreserving_map φ hcont hadd μ hinv t
  have hback : (μ.map (φ t)).map (φ (-t)) = μ := by
    rw [Measure.map_map (hmt (-t)) (hmt t)]
    have hid : φ (-t) ∘ φ t = id := by
      funext x
      simp only [Function.comp_apply, id_eq, ← hadd, neg_add_cancel, h0]
    rw [hid, Measure.map_id]
  simpa [hback] using hle_dir (μ.map (φ t)) hinv_t (-t)

/-- Jensen's inequality + dominated convergence for partition entropy under flow averaging. -/
private lemma lintegral_partitionEntropy_le_flowAverage {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : MeasurePreserving (φ 1) μ μ)
    {m : ℕ} (P : X → Fin m) (hP : Measurable P) :
    Measurable (fun t : ℝ => partitionEntropy (φ 1) (μ.map (φ t)) P) ∧
    ∫⁻ t : ℝ, ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) P) ∂lambdaR ≤
      ENNReal.ofReal (partitionEntropy (φ 1) (flowAverage φ μ) P) := by
  have : IsProbabilityMeasure (flowAverage φ μ) := flowAverage_isProbability φ hcont μ
  have hinv_nu := flowAverage_measurePreserving φ hcont hadd μ hinv
  have hmt : ∀ t : ℝ, Measurable (φ t) :=
    fun t => (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  have hpi : Measurable (fun p : ℝ × X => φ p.1 p.2) := hcont.measurable
  have hm_set : ∀ {A : Set X}, MeasurableSet A →
      Measurable (fun t : ℝ => ((μ.map (φ t)) A).toReal) := by
    intro A hA
    have hpre : MeasurableSet ((fun p : ℝ × X => φ p.1 p.2) ⁻¹' A) := hpi hA
    have h1 : Measurable (fun t : ℝ =>
        μ (Prod.mk t ⁻¹' ((fun p : ℝ × X => φ p.1 p.2) ⁻¹' A))) :=
      measurable_measure_prodMk_left hpre
    have h2 : (fun t : ℝ => ((μ.map (φ t)) A).toReal) =
        fun t : ℝ => (μ (Prod.mk t ⁻¹' ((fun p : ℝ × X => φ p.1 p.2) ⁻¹' A))).toReal := by
      funext t
      rw [Measure.map_apply (hmt t) hA]
      rfl
    rw [h2]
    exact h1.ennreal_toReal
  have hint_set : ∀ {A : Set X}, MeasurableSet A →
      ∫ t : ℝ, ((μ.map (φ t)) A).toReal ∂lambdaR = ((flowAverage φ μ) A).toReal := by
    intro A hA
    have hpre : MeasurableSet ((fun p : ℝ × X => φ p.1 p.2) ⁻¹' A) := hpi hA
    have hlin : (flowAverage φ μ) A = ∫⁻ t : ℝ, (μ.map (φ t)) A ∂lambdaR := by
      unfold flowAverage
      rw [Measure.map_apply hpi hA, Measure.prod_apply hpre]
      refine lintegral_congr fun t => ?_
      rw [Measure.map_apply (hmt t) hA]
      rfl
    rw [hlin]
    have hlt : ∀ᵐ t ∂lambdaR, (μ.map (φ t)) A < ⊤ := Filter.Eventually.of_forall fun t => by
      have : IsProbabilityMeasure (μ.map (φ t)) :=
        Measure.isProbabilityMeasure_map (hmt t).aemeasurable
      exact measure_lt_top _ _
    rw [integral_toReal (by
      have h1 : Measurable (fun t : ℝ =>
          μ (Prod.mk t ⁻¹' ((fun p : ℝ × X => φ p.1 p.2) ⁻¹' A))) :=
        measurable_measure_prodMk_left hpre
      exact h1.aemeasurable.congr (Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [Measure.map_apply (hmt t) hA]; rfl)) hlt]
  have hmeas_n : ∀ n : ℕ, Measurable (fun t : ℝ =>
      staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ)) := by
    intro n
    unfold staticEntropy
    refine (Finset.measurable_sum Finset.univ fun w _ => ?_).div_const (n : ℝ)
    exact Real.continuous_negMulLog.measurable.comp
      (hm_set (measurableSet_dynPartition_preimage hinv.measurable P
        (fun a => hP (measurableSet_singleton a)) n w))
  have htend_pt : ∀ t : ℝ, Tendsto
      (fun n : ℕ => staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ))
      atTop (𝓝 (partitionEntropy (φ 1) (μ.map (φ t)) P)) := by
    intro t
    have : IsProbabilityMeasure (μ.map (φ t)) :=
      Measure.isProbabilityMeasure_map (hmt t).aemeasurable
    exact tendsto_partitionEntropy (flow_measurePreserving_map φ hcont hadd μ hinv t) P hP
  have hmeas_lim : Measurable (fun t : ℝ => partitionEntropy (φ 1) (μ.map (φ t)) P) :=
    measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr htend_pt)
  refine ⟨hmeas_lim, ?_⟩
  -- For each n ≥ 1, Jensen's inequality gives ∫ H_{μ_t}(P^(n)) / n ≤ H_ν(P^(n)) / n.
  have hjensen_n : ∀ n : ℕ,
      ∫ t : ℝ, (staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ)) ∂lambdaR ≤
        staticEntropy (flowAverage φ μ) (dynPartition (φ 1) P n) / (n : ℝ) := by
    intro n
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    unfold staticEntropy
    have hint_w : ∀ w : Fin n → Fin m,
        Integrable (fun t : ℝ =>
          Real.negMulLog (((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal)) lambdaR := by
      intro w
      have hA := measurableSet_dynPartition_preimage hinv.measurable P
        (fun a => hP (measurableSet_singleton a)) n w
      refine Integrable.of_bound
        (Real.continuous_negMulLog.measurable.comp (hm_set hA)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      have : IsProbabilityMeasure (μ.map (φ t)) :=
        Measure.isProbabilityMeasure_map (hmt t).aemeasurable
      have h0 := Real.negMulLog_nonneg (x := ((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal)
        ENNReal.toReal_nonneg (measure_toReal_le_one _ _)
      have hle : Real.negMulLog (((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal) ≤ 1 := by
        have hx := measure_toReal_le_one (μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})
        by_cases hx0 : ((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal = 0
        · simp [hx0]
        · have hxpos : 0 < ((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
          -- `-x log x = x log (1/x) ≤ x * (1/x - 1) = 1 - x ≤ 1`
          have hlog : Real.log (((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal)⁻¹ ≤
              (((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
          rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hxpos.ne', mul_one] at hmul
          unfold Real.negMulLog
          linarith
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle
    rw [integral_finsetSum Finset.univ (fun w _ => hint_w w)]
    refine Finset.sum_le_sum fun w _ => ?_
    have hA := measurableSet_dynPartition_preimage hinv.measurable P
      (fun a => hP (measurableSet_singleton a)) n w
    have hint_f : Integrable (fun t : ℝ => ((μ.map (φ t)) (dynPartition (φ 1) P n ⁻¹' {w})).toReal)
        lambdaR := by
      refine Integrable.of_bound (hm_set hA).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => ?_)
      have : IsProbabilityMeasure (μ.map (φ t)) :=
        Measure.isProbabilityMeasure_map (hmt t).aemeasurable
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact measure_toReal_le_one _ _
    have hj := Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hint_f (hint_w w)
    rwa [hint_set hA] at hj
  -- Pass to `n → ∞` by dominated convergence with constant bound `max 0 (Real.log m)`.
  have hbound_n : ∀ n : ℕ, ∀ t : ℝ,
      ‖staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ)‖ ≤
        max 0 (Real.log (m : ℝ)) := by
    intro n t
    have : IsProbabilityMeasure (μ.map (φ t)) :=
      Measure.isProbabilityMeasure_map (hmt t).aemeasurable
    have h0 : 0 ≤ staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ) :=
      div_nonneg (staticEntropy_nonneg _ _) (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine le_trans ?_ (le_max_right 0 _)
      rw [div_le_iff₀ hn0]
      have hcard : Fintype.card (Fin n → Fin m) = m ^ n := by simp
      have hle := staticEntropy_le_log_card (μ.map (φ t)) (dynPartition (φ 1) P n)
        (measurableSet_dynPartition_preimage hinv.measurable P
          (fun a => hP (measurableSet_singleton a)) n)
      rw [hcard, Nat.cast_pow, Real.log_pow] at hle
      linarith
  have htend_int : Tendsto (fun n : ℕ =>
      ∫ t : ℝ, (staticEntropy (μ.map (φ t)) (dynPartition (φ 1) P n) / (n : ℝ)) ∂lambdaR)
      atTop (𝓝 (∫ t : ℝ, partitionEntropy (φ 1) (μ.map (φ t)) P ∂lambdaR)) :=
    tendsto_integral_of_dominated_convergence (fun _ => max 0 (Real.log (m : ℝ)))
      (fun n => (hmeas_n n).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Filter.Eventually.of_forall (hbound_n n))
      (Filter.Eventually.of_forall htend_pt)
  have hint_le : ∫ t : ℝ, partitionEntropy (φ 1) (μ.map (φ t)) P ∂lambdaR ≤
      partitionEntropy (φ 1) (flowAverage φ μ) P :=
    le_of_tendsto_of_tendsto' htend_int (tendsto_partitionEntropy hinv_nu P hP) hjensen_n
  have hint_lim : Integrable (fun t : ℝ => partitionEntropy (φ 1) (μ.map (φ t)) P) lambdaR := by
    refine Integrable.of_bound hmeas_lim.aestronglyMeasurable (max 0 (Real.log (m : ℝ)))
      (Filter.Eventually.of_forall fun t => ?_)
    have : IsProbabilityMeasure (μ.map (φ t)) :=
      Measure.isProbabilityMeasure_map (hmt t).aemeasurable
    have h0 := partitionEntropy_nonneg (flow_measurePreserving_map φ hcont hadd μ hinv t) P hP
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact le_of_tendsto' (htend_pt t) fun n => by
      have h := hbound_n n t
      rwa [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (staticEntropy_nonneg _ _) (Nat.cast_nonneg n))] at h
  have hnonneg_lim : ∀ᵐ t ∂lambdaR, 0 ≤ partitionEntropy (φ 1) (μ.map (φ t)) P :=
    Filter.Eventually.of_forall fun t => by
      have : IsProbabilityMeasure (μ.map (φ t)) :=
        Measure.isProbabilityMeasure_map (hmt t).aemeasurable
      exact partitionEntropy_nonneg (flow_measurePreserving_map φ hcont hadd μ hinv t) P hP
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lim hnonneg_lim]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- Lower bound: `h_{φ 1}(μ) ≤ h_{φ 1}(flowAverage φ μ)`. -/
private lemma ksEntropy_le_flowAverage {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (φ : ℝ → X → X) (hcont : Continuous (fun p : ℝ × X => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : MeasurePreserving (φ 1) μ μ) :
    ksEntropy (φ 1) μ ≤ ksEntropy (φ 1) (flowAverage φ μ) := by
  have hmt : ∀ t : ℝ, Measurable (φ t) :=
    fun t => (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  let S := mkRefiningPartitionSeq X
  have hmesh := refiningPartitionSeq_mesh_zero S
  have hmeas_k : ∀ k : ℕ, Measurable (fun t : ℝ =>
      ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) (S.P k))) := fun k =>
    ENNReal.measurable_ofReal.comp
      (lintegral_partitionEntropy_le_flowAverage φ hcont hadd μ hinv (S.P k) (S.meas k)).1
  have hmono : Monotone (fun k : ℕ => fun t : ℝ =>
      ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) (S.P k))) := by
    refine monotone_nat_of_le_succ fun k t => ?_
    have : IsProbabilityMeasure (μ.map (φ t)) :=
      Measure.isProbabilityMeasure_map (hmt t).aemeasurable
    obtain ⟨f, hf⟩ := S.factor k
    exact ENNReal.ofReal_le_ofReal
      (partitionEntropy_le_of_factor (flow_measurePreserving_map φ hcont hadd μ hinv t)
        (S.P k) (S.P (k + 1)) (S.meas k) (S.meas (k + 1)) f hf)
  have hgen_t : ∀ t : ℝ, ksEntropy (φ 1) μ =
      ⨆ k : ℕ, ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) (S.P k)) := by
    intro t
    have : IsProbabilityMeasure (μ.map (φ t)) :=
      Measure.isProbabilityMeasure_map (hmt t).aemeasurable
    rw [← ksEntropy_map_flow φ hcont h0 hadd μ hinv t]
    exact ksEntropy_eq_iSup_mesh_zero (flow_measurePreserving_map φ hcont hadd μ hinv t)
      S.P S.meas hmesh
  calc ksEntropy (φ 1) μ
      = ∫⁻ _t : ℝ, ksEntropy (φ 1) μ ∂lambdaR := by simp
    _ = ∫⁻ t : ℝ, (⨆ k : ℕ, ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) (S.P k)))
          ∂lambdaR := lintegral_congr hgen_t
    _ = ⨆ k : ℕ, ∫⁻ t : ℝ, ENNReal.ofReal (partitionEntropy (φ 1) (μ.map (φ t)) (S.P k))
          ∂lambdaR := lintegral_iSup hmeas_k hmono
    _ ≤ ⨆ k : ℕ, ENNReal.ofReal (partitionEntropy (φ 1) (flowAverage φ μ) (S.P k)) := by
        refine iSup_mono fun k => ?_
        exact (lintegral_partitionEntropy_le_flowAverage φ hcont hadd μ hinv
          (S.P k) (S.meas k)).2
    _ ≤ ksEntropy (φ 1) (flowAverage φ μ) := by
        refine iSup_le fun k => ?_
        unfold ksEntropy
        exact le_iSup_of_le (S.M k) (le_iSup_of_le (S.P k) (le_iSup_of_le (S.meas k) le_rfl))

end FlowEntropyEquality

end MO372293Proof

theorem OMA.solution : type_of% @OMA.S_mo_372293.main := by
  intro X _ _ _ _ φ hcont h0 hadd μ _ hinv
  exact le_antisymm
    (MO372293Proof.ksEntropy_le_flowAverage φ hcont h0 hadd μ hinv)
    (MO372293Proof.ksEntropy_flowAverage_le φ hcont hadd μ hinv)
