import OMAReductions.R_arxiv_2504_12293_R1

/-!
# Proof of arxiv-2504.12293.R1.H1 (strip-confined bigeodesics have Hausdorff dimension zero)

We prove that almost surely under the dynamical exponential LPP law, the set of times
admitting a nontrivial bigeodesic confined to a horizontal or vertical strip has Hausdorff
dimension zero.

1. By measure-preserving coordinate swap symmetry of the i.i.d. product law, vertical
   strips reduce to horizontal strips.
2. On the full-measure event of strictly positive weights, any horizontal-strip nontrivial
   bigeodesic stabilizes on some rows `y0 < y1` for `x ≤ x0` and `x ≥ x1`, forcing two
   independent 1D Laplace(1) random walks to remain bounded above by `K` for all steps `n ≥ 1`.
3. For a 1D symmetric continuous i.i.d. random walk, pairwise disjointness of strict peak
   events gives `(N + 1) * q_N^2 ≤ 1`, hence `q_N ≤ 1 / sqrt (N + 1)`; prepending a single
   step `≤ -K` extends this to `P(∀ k ≤ N, S_k ≤ K) ≤ C_K / sqrt (N + 1)`.
4. For each Poisson ring clock, Erlang induction and Tonelli in `ℝ≥0∞` give
   `E[ringCount(b) - ringCount(a)] = b - a`.
5. Splitting the law into independent marks and rings and using monotonicity of `ringCount`
   on each deterministic grid interval of length `1 / (N + 1)`, the probability that the
   length-`N` event occurs in the interval is `O(1 / (N + 1))`.
6. Applying `hausdorffMeasure_le_liminf_sum` and Fatou's lemma gives `μH[s] = 0` a.s. for
   every `s = 1 / (r + 1)`, hence `dimH = 0` a.s.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal NNReal BigOperators Classical

namespace OMA.P_arxiv_2504_12293_R1_H1

open OMA.S_arxiv_2504_12293
open OMA.R_arxiv_2504_12293_R1

/-! ### Section 1: Basic properties of the rate-1 exponential measure -/

private noncomputable abbrev μE : Measure ℝ := ProbabilityTheory.expMeasure 1

private instance instIsProbμE : IsProbabilityMeasure μE :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

private lemma μE_eq_withDensity :
    μE = volume.withDensity (ProbabilityTheory.exponentialPDF 1) := rfl

private lemma μE_singleton (c : ℝ) : μE ({c} : Set ℝ) = 0 := by
  rw [μE_eq_withDensity, withDensity_apply _ (measurableSet_singleton c)]
  exact setLIntegral_measure_zero {c} _ Real.volume_singleton

private lemma μE_Iic (x : ℝ) :
    μE (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-x) else 0) := by
  rw [μE_eq_withDensity, withDensity_apply _ measurableSet_Iic]
  simpa using ProbabilityTheory.lintegral_exponentialPDF_eq_antiDeriv zero_lt_one x

private lemma μE_Iic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    μE (Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  rw [μE_Iic, if_pos hx]

private lemma μE_Iio_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    μE (Iio x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  have hsplit : Iic x = Iio x ∪ {x} := (Iio_union_right (a := x)).symm
  have hdisj : Disjoint (Iio x) ({x} : Set ℝ) := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have h := measure_union hdisj (measurableSet_singleton x) (μ := μE)
  rw [← hsplit, μE_singleton, add_zero] at h
  rw [← h, μE_Iic_of_nonneg hx]

private lemma μE_Iic_zero : μE (Iic (0 : ℝ)) = 0 := by
  simp [μE_Iic]

private lemma ae_pos_μE : ∀ᵐ x ∂μE, (0 : ℝ) < x := by
  rw [ae_iff]
  have h : {x : ℝ | ¬ (0 : ℝ) < x} = Iic (0 : ℝ) := by
    ext x; simp [not_lt]
  rw [h, μE_Iic_zero]

private lemma μE_Ici_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    μE (Ici x) = ENNReal.ofReal (Real.exp (-x)) := by
  have hcompl : (Iio x)ᶜ = Ici x := compl_Iio
  rw [← hcompl, prob_compl_eq_one_sub measurableSet_Iio, μE_Iio_of_nonneg hx]
  have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  ring_nf

/-! ### Section 2: 1D Laplace(1) random walk staying below a threshold -/

private noncomputable abbrev μStep : Measure (ℝ × ℝ) := μE.prod μE

private noncomputable abbrev μWalk : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ => μStep)

private def stepVal (p : ℝ × ℝ) : ℝ := p.1 - p.2

private def walkSum (ω : ℕ → ℝ × ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, stepVal (ω i)

private def stayStrict (N : ℕ) : Set (ℕ → ℝ × ℝ) :=
  {ω | ∀ k ∈ Finset.Icc 1 N, walkSum ω k < 0}

private def stayBelow (N : ℕ) (C : ℝ) : Set (ℕ → ℝ × ℝ) :=
  {ω | ∀ k ∈ Finset.Icc 1 N, walkSum ω k ≤ C}

private def peakEvent (N k : ℕ) : Set (ℕ → ℝ × ℝ) :=
  {ω | ∀ j ∈ Finset.range (N + 1), j ≠ k → walkSum ω j < walkSum ω k}

private lemma measurable_walkSum (k : ℕ) : Measurable (fun ω : ℕ → ℝ × ℝ => walkSum ω k) := by
  unfold walkSum stepVal
  fun_prop

private lemma measurableSet_stayBelow (N : ℕ) (C : ℝ) : MeasurableSet (stayBelow N C) := by
  unfold stayBelow
  have h : {ω : ℕ → ℝ × ℝ | ∀ k ∈ Finset.Icc 1 N, walkSum ω k ≤ C} =
      ⋂ k ∈ Finset.Icc 1 N, {ω | walkSum ω k ≤ C} := by ext ω; simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun k _ => measurableSet_le (measurable_walkSum k) measurable_const

private lemma measurableSet_peakEvent (N k : ℕ) : MeasurableSet (peakEvent N k) := by
  unfold peakEvent
  have h : {ω : ℕ → ℝ × ℝ | ∀ j ∈ Finset.range (N + 1), j ≠ k → walkSum ω j < walkSum ω k} =
      ⋂ j ∈ Finset.range (N + 1), ⋂ (_ : j ≠ k), {ω | walkSum ω j < walkSum ω k} := by
    ext ω; simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun j _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_walkSum j) (measurable_walkSum k)

private lemma walkSum_sub_eq (ω : ℕ → ℝ × ℝ) {a b : ℕ} (hab : a ≤ b) :
    walkSum ω b - walkSum ω a = ∑ r ∈ Finset.range (b - a), stepVal (ω (a + r)) := by
  unfold walkSum
  have hadd : Finset.sum (Finset.range b) (fun i => stepVal (ω i)) =
      Finset.sum (Finset.range a) (fun i => stepVal (ω i)) +
      Finset.sum (Finset.range (b - a)) (fun r => stepVal (ω (a + r))) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hab]
  linarith

private lemma μStep_sub_eq_const (c : ℝ) : μStep {p : ℝ × ℝ | p.1 - p.2 = c} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = c} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  rw [Measure.prod_apply_symm hm]
  have hslice : ∀ y : ℝ, μE ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = c}) = 0 := by
    intro y
    have hs : ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = c}) = {c + y} := by
      ext x; simp [sub_eq_iff_eq_add]
    rw [hs, μE_singleton]
  have hslice' : ∀ y : ℝ, μE {x : ℝ | x - y = c} = 0 := hslice
  simp [hslice']

private lemma μWalk_walkSum_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    μWalk {ω | walkSum ω k = 0} = 0 := by
  let f : (ℕ → ℝ × ℝ) → (Fin k → ℝ × ℝ) := fun ω i => ω i.1
  have hmap : μWalk.map f = Measure.pi (fun _ : Fin k => μStep) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin k => i.1) Fin.val_injective
  let A : Set (Fin k → ℝ × ℝ) := {v | ∑ i : Fin k, stepVal (v i) = 0}
  have hAm : MeasurableSet A := by
    apply measurableSet_eq_fun _ measurable_const
    unfold stepVal; fun_prop
  have hpre : f ⁻¹' A = {ω | walkSum ω k = 0} := by
    ext ω
    simp only [mem_preimage, A, mem_ofPred_eq, f, walkSum]
    rw [Fin.sum_univ_eq_sum_range (fun i => stepVal (ω i)) k]
  rw [← hpre, ← Measure.map_apply (by fun_prop) hAm, hmap]
  cases k with
  | zero => omega
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μStep) 0
    let B : Set ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
      {q | stepVal q.1 + ∑ i : Fin m, stepVal (q.2 i) = 0}
    have hBm : MeasurableSet B := by
      apply measurableSet_eq_fun _ measurable_const
      unfold stepVal; fun_prop
    have hpreB : e ⁻¹' B = A := by
      ext v
      simp [A, B, e, Fin.sum_univ_succ, Fin.tail]
    rw [← hpreB, hmp.measure_preimage hBm.nullMeasurableSet]
    rw [Measure.prod_apply_symm hBm]
    have hzero : ∀ tail : Fin m → ℝ × ℝ,
        μStep ((fun p => (p, tail)) ⁻¹' B) = 0 := by
      intro tail
      have hs : ((fun p => (p, tail)) ⁻¹' B) =
          {p : ℝ × ℝ | p.1 - p.2 = -(∑ i : Fin m, stepVal (tail i))} := by
        ext p; simp [B, stepVal, add_eq_zero_iff_eq_neg]
      rw [hs, μStep_sub_eq_const]
    simp_rw [hzero]
    simp

private lemma stayStrict_eq_stayBelow_ae (N : ℕ) :
    μWalk (stayStrict N) = μWalk (stayBelow N 0) := by
  have hsub : stayStrict N ⊆ stayBelow N 0 := fun ω h k hk => (h k hk).le
  have hdiff : stayBelow N 0 \ stayStrict N ⊆ ⋃ k ∈ Finset.Icc 1 N, {ω | walkSum ω k = 0} := by
    intro ω ⟨hle, hnot⟩
    simp only [stayStrict, mem_ofPred_eq, not_forall, not_lt] at hnot
    rcases hnot with ⟨k, hk, hge⟩
    exact mem_biUnion hk (le_antisymm (hle k hk) hge)
  have hnull : μWalk (stayBelow N 0 \ stayStrict N) = 0 := by
    refine measure_mono_null hdiff ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro k hk
    exact μWalk_walkSum_eq_zero (Finset.mem_Icc.mp hk).1
  have hu : stayBelow N 0 = stayStrict N ∪ (stayBelow N 0 \ stayStrict N) :=
    (union_sdiff_cancel hsub).symm
  have hle1 : μWalk (stayStrict N) ≤ μWalk (stayBelow N 0) := measure_mono hsub
  have hle2 : μWalk (stayBelow N 0) ≤ μWalk (stayStrict N) := by
    calc μWalk (stayBelow N 0)
        = μWalk (stayStrict N ∪ (stayBelow N 0 \ stayStrict N)) := by nth_rw 1 [hu]
      _ ≤ μWalk (stayStrict N) + μWalk (stayBelow N 0 \ stayStrict N) := measure_union_le _ _
      _ = μWalk (stayStrict N) := by rw [hnull, add_zero]
  exact le_antisymm hle1 hle2

private lemma stayStrict_antitone : Antitone (fun N => μWalk (stayStrict N)) := by
  intro a b hab
  apply measure_mono
  intro ω h k hk
  exact h k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hab⟩)

private lemma peakEvent_measure_eq (N k : ℕ) (hk : k ≤ N) :
    μWalk (peakEvent N k) = μWalk (stayStrict k) * μWalk (stayStrict (N - k)) := by
  let idx : Fin k ⊕ Fin (N - k) → ℕ :=
    Sum.elim (fun r => k - 1 - r.1) (fun r => k + r.1)
  have hinj : Function.Injective idx := by
    intro a b hab
    cases a with
    | inl r =>
      cases b with
      | inl s =>
        simp only [idx, Sum.elim_inl] at hab
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr s =>
        simp only [idx, Sum.elim_inl, Sum.elim_inr] at hab
        omega
    | inr r =>
      cases b with
      | inl s =>
        simp only [idx, Sum.elim_inl, Sum.elim_inr] at hab
        omega
      | inr s =>
        simp only [idx, Sum.elim_inr] at hab
        exact congrArg Sum.inr (Fin.ext (by omega))
  let Φ₁ : (ℕ → ℝ × ℝ) → (Fin k ⊕ Fin (N - k) → ℝ × ℝ) := fun ω i => ω (idx i)
  have hmap₁ : μWalk.map Φ₁ = Measure.pi (fun _ : Fin k ⊕ Fin (N - k) => μStep) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj hinj
  let swapLeft : (Fin k → ℝ × ℝ) → (Fin k → ℝ × ℝ) := fun u r => Prod.swap (u r)
  have hmpSwap : MeasurePreserving swapLeft (Measure.pi (fun _ : Fin k => μStep))
      (Measure.pi (fun _ : Fin k => μStep)) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ => Measure.measurePreserving_swap)
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (N - k) => ℝ × ℝ)
  have hmpSum : MeasurePreserving eSum (Measure.pi (fun _ : Fin k ⊕ Fin (N - k) => μStep))
      ((Measure.pi (fun _ : Fin k => μStep)).prod (Measure.pi (fun _ : Fin (N - k) => μStep))) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => μStep)
  let Ψ : (ℕ → ℝ × ℝ) → (Fin k → ℝ × ℝ) × (Fin (N - k) → ℝ × ℝ) :=
    fun ω => (fun r => Prod.swap (ω (k - 1 - r.1)), fun r => ω (k + r.1))
  have hΨ_eq : Ψ = (Prod.map swapLeft id) ∘ eSum ∘ Φ₁ := by
    ext ω r <;> rfl
  have hmapΨ : μWalk.map Ψ =
      (Measure.pi (fun _ : Fin k => μStep)).prod (Measure.pi (fun _ : Fin (N - k) => μStep)) := by
    have hΦm : Measurable Φ₁ := by fun_prop
    have hpm : Measurable (Prod.map swapLeft (id : (Fin (N - k) → ℝ × ℝ) → _)) :=
      hmpSwap.measurable.prodMap measurable_id
    rw [hΨ_eq, ← Measure.map_map hpm (eSum.measurable.comp hΦm),
      ← Measure.map_map eSum.measurable hΦm, hmap₁, hmpSum.map_eq]
    exact (hmpSwap.prod (MeasurePreserving.id _)).map_eq
  let Lset : Set (Fin k → ℝ × ℝ) :=
    {u | ∀ m ∈ Finset.Icc 1 k, ∑ r : Fin k, (if r.1 < m then stepVal (u r) else 0) < 0}
  let Rset : Set (Fin (N - k) → ℝ × ℝ) :=
    {v | ∀ m ∈ Finset.Icc 1 (N - k), ∑ r : Fin (N - k), (if r.1 < m then stepVal (v r) else 0) < 0}
  have hLm : MeasurableSet Lset := by
    have h : Lset = ⋂ m ∈ Finset.Icc 1 k,
        {u : Fin k → ℝ × ℝ | ∑ r : Fin k, (if r.1 < m then stepVal (u r) else 0) < 0} := by
      ext u; simp [Lset]
    rw [h]
    refine Finset.measurableSet_biInter _ fun m _ => measurableSet_lt ?_ measurable_const
    refine Finset.measurable_sum _ fun r _ => ?_
    by_cases hrm : r.1 < m
    · simp only [hrm, ite_true, stepVal]; fun_prop
    · simp only [hrm, ite_false]; exact measurable_const
  have hRm : MeasurableSet Rset := by
    have h : Rset = ⋂ m ∈ Finset.Icc 1 (N - k),
        {v : Fin (N - k) → ℝ × ℝ | ∑ r : Fin (N - k), (if r.1 < m then stepVal (v r) else 0) < 0} := by
      ext v; simp [Rset]
    rw [h]
    refine Finset.measurableSet_biInter _ fun m _ => measurableSet_lt ?_ measurable_const
    refine Finset.measurable_sum _ fun r _ => ?_
    by_cases hrm : r.1 < m
    · simp only [hrm, ite_true, stepVal]; fun_prop
    · simp only [hrm, ite_false]; exact measurable_const
  have hpre : Ψ ⁻¹' (Lset ×ˢ Rset) = peakEvent N k := by
    ext ω
    simp only [mem_preimage, mem_prod, Lset, Rset, peakEvent, mem_ofPred_eq, Ψ]
    constructor
    · rintro ⟨hL, hR⟩ j hj hjk
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hm : k - j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hstep := hL (k - j) hm
        have hsum : (∑ r : Fin k, if r.1 < k - j then stepVal (Prod.swap (ω (k - 1 - r.1))) else 0) =
            walkSum ω j - walkSum ω k := by
          have hsub := walkSum_sub_eq ω hlt.le
          have h1 : (∑ r : Fin k, if r.1 < k - j then stepVal (Prod.swap (ω (k - 1 - r.1))) else 0) =
              ∑ r ∈ Finset.range (k - j), stepVal (Prod.swap (ω (k - 1 - r))) := by
            rw [Fin.sum_univ_eq_sum_range (fun r => if r < k - j then stepVal (Prod.swap (ω (k - 1 - r))) else 0)]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range k).filter (fun r => r < k - j) = Finset.range (k - j) := by
              ext r; simp; omega
            rw [hfilt]
          rw [h1]
          have h2 : (∑ r ∈ Finset.range (k - j), stepVal (Prod.swap (ω (k - 1 - r)))) =
              -(∑ r ∈ Finset.range (k - j), stepVal (ω (j + r))) := by
            rw [← Finset.sum_neg_distrib]
            rw [← Finset.sum_range_reflect (fun r => -stepVal (ω (j + r))) (k - j)]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r < k - j := Finset.mem_range.mp hr
            have hidx : j + (k - j - 1 - r) = k - 1 - r := by omega
            rw [hidx]; simp [stepVal]
          linarith
        linarith
      · have hm : j - k ∈ Finset.Icc 1 (N - k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hstep := hR (j - k) hm
        have hsum : (∑ r : Fin (N - k), if r.1 < j - k then stepVal (ω (k + r.1)) else 0) =
            walkSum ω j - walkSum ω k := by
          rw [walkSum_sub_eq ω hgt.le]
          rw [Fin.sum_univ_eq_sum_range (fun r => if r < j - k then stepVal (ω (k + r)) else 0)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (N - k)).filter (fun r => r < j - k) = Finset.range (j - k) := by
            ext r; simp; omega
          rw [hfilt]
        linarith
    · intro hpeak
      constructor
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hlt := hpeak (k - m) (Finset.mem_range.mpr (by omega)) (by omega)
        have hsub := walkSum_sub_eq ω (show k - m ≤ k by omega)
        have h1 : (∑ r : Fin k, if r.1 < m then stepVal (Prod.swap (ω (k - 1 - r.1))) else 0) =
            ∑ r ∈ Finset.range m, stepVal (Prod.swap (ω (k - 1 - r))) := by
          rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then stepVal (Prod.swap (ω (k - 1 - r))) else 0)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range k).filter (fun r => r < m) = Finset.range m := by
            ext r; simp; omega
          rw [hfilt]
        rw [h1]
        have h2 : (∑ r ∈ Finset.range m, stepVal (Prod.swap (ω (k - 1 - r)))) =
            -(∑ r ∈ Finset.range m, stepVal (ω (k - m + r))) := by
          rw [← Finset.sum_neg_distrib]
          rw [← Finset.sum_range_reflect (fun r => -stepVal (ω (k - m + r))) m]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' : r < m := Finset.mem_range.mp hr
          have hidx : k - m + (m - 1 - r) = k - 1 - r := by omega
          rw [hidx]; simp [stepVal]
        have hkm : k - (k - m) = m := by omega
        rw [hkm] at hsub
        linarith
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N - k := (Finset.mem_Icc.mp hm).2
        have hlt := hpeak (k + m) (Finset.mem_range.mpr (by omega)) (by omega)
        have hsub := walkSum_sub_eq ω (show k ≤ k + m by omega)
        rw [Nat.add_sub_cancel_left] at hsub
        have h1 : (∑ r : Fin (N - k), if r.1 < m then stepVal (ω (k + r.1)) else 0) =
            ∑ r ∈ Finset.range m, stepVal (ω (k + r)) := by
          rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then stepVal (ω (k + r)) else 0)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (N - k)).filter (fun r => r < m) = Finset.range m := by
            ext r; simp; omega
          rw [hfilt]
        linarith
  have hΨm : Measurable Ψ := by unfold Ψ; fun_prop
  have hL_eq : (Measure.pi (fun _ : Fin k => μStep)) Lset = μWalk (stayStrict k) := by
    let p : (ℕ → ℝ × ℝ) → (Fin k → ℝ × ℝ) := fun ω r => ω r.1
    have hmp : μWalk.map p = Measure.pi (fun _ : Fin k => μStep) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (f := fun r : Fin k => r.1) Fin.val_injective
    have hp_pre : p ⁻¹' Lset = stayStrict k := by
      ext ω
      simp only [mem_preimage, Lset, stayStrict, mem_ofPred_eq, p, walkSum]
      refine forall₂_congr fun m hm => ?_
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then stepVal (ω r) else 0),
        ← Finset.sum_filter]
      have hfilt : (Finset.range k).filter (fun r => r < m) = Finset.range m := by
        ext r; simp; omega
      rw [hfilt]
    rw [← hmp, Measure.map_apply (by fun_prop) hLm, hp_pre]
  have hR_eq : (Measure.pi (fun _ : Fin (N - k) => μStep)) Rset = μWalk (stayStrict (N - k)) := by
    let p : (ℕ → ℝ × ℝ) → (Fin (N - k) → ℝ × ℝ) := fun ω r => ω r.1
    have hmp : μWalk.map p = Measure.pi (fun _ : Fin (N - k) => μStep) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (f := fun r : Fin (N - k) => r.1) Fin.val_injective
    have hp_pre : p ⁻¹' Rset = stayStrict (N - k) := by
      ext ω
      simp only [mem_preimage, Rset, stayStrict, mem_ofPred_eq, p, walkSum]
      refine forall₂_congr fun m hm => ?_
      have hmk : m ≤ N - k := (Finset.mem_Icc.mp hm).2
      rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then stepVal (ω r) else 0),
        ← Finset.sum_filter]
      have hfilt : (Finset.range (N - k)).filter (fun r => r < m) = Finset.range m := by
        ext r; simp; omega
      rw [hfilt]
    rw [← hmp, Measure.map_apply (by fun_prop) hRm, hp_pre]
  rw [← hpre, ← Measure.map_apply hΨm (hLm.prod hRm), hmapΨ, Measure.prod_prod, hL_eq, hR_eq]

private lemma stayBelow_zero_sq_le (N : ℕ) :
    ((N + 1 : ℕ) : ℝ≥0∞) * (μWalk (stayBelow N 0) * μWalk (stayBelow N 0)) ≤ 1 := by
  rw [← stayStrict_eq_stayBelow_ae N]
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) (peakEvent N) := by
    intro a _ b _ hab
    change Disjoint (peakEvent N a) (peakEvent N b)
    rw [Set.disjoint_left]
    intro ω ha hb
    have h1 := ha b (by simp_all) hab.symm
    have h2 := hb a (by simp_all) hab
    linarith
  have hsum_le : ∑ k ∈ Finset.range (N + 1), μWalk (peakEvent N k) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun k _ => measurableSet_peakEvent N k)]
    exact prob_le_one
  calc ((N + 1 : ℕ) : ℝ≥0∞) * (μWalk (stayStrict N) * μWalk (stayStrict N))
      = ∑ _k ∈ Finset.range (N + 1), (μWalk (stayStrict N) * μWalk (stayStrict N)) := by simp
    _ ≤ ∑ k ∈ Finset.range (N + 1), (μWalk (stayStrict k) * μWalk (stayStrict (N - k))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul' (stayStrict_antitone hkN) (stayStrict_antitone (Nat.sub_le N k))
    _ = ∑ k ∈ Finset.range (N + 1), μWalk (peakEvent N k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact (peakEvent_measure_eq N k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
    _ ≤ 1 := hsum_le

private noncomputable def walkConst (K : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.exp (-1)) * Real.exp (-((K : ℝ) + 1)))

private lemma walkConst_pos (K : ℕ) : 0 < walkConst K := by
  unfold walkConst
  rw [ENNReal.ofReal_pos]
  have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (by linarith) (Real.exp_pos _)

private lemma walkConst_ne_zero (K : ℕ) : walkConst K ≠ 0 := (walkConst_pos K).ne'

private lemma walkConst_ne_top (K : ℕ) : walkConst K ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma stayBelow_const_le (N K : ℕ) :
    walkConst K * μWalk (stayBelow N (K : ℝ)) ≤ μWalk (stayBelow (N + 1) 0) := by
  have hstep_lb : walkConst K ≤ μStep {p : ℝ × ℝ | stepVal p ≤ -(K : ℝ)} := by
    have hsub : Iic (1 : ℝ) ×ˢ Ici ((K : ℝ) + 1) ⊆ {p : ℝ × ℝ | stepVal p ≤ -(K : ℝ)} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Iic, mem_Ici, mem_ofPred_eq, stepVal] at hx hy ⊢
      linarith
    calc walkConst K
        = μE (Iic 1) * μE (Ici ((K : ℝ) + 1)) := by
          rw [μE_Iic_of_nonneg (by norm_num), μE_Ici_of_nonneg (by positivity)]
          unfold walkConst
          rw [ENNReal.ofReal_mul]
          have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          linarith
      _ = μStep (Iic (1 : ℝ) ×ˢ Ici ((K : ℝ) + 1)) := (Measure.prod_prod _ _).symm
      _ ≤ μStep {p : ℝ × ℝ | stepVal p ≤ -(K : ℝ)} := measure_mono hsub
  let proj : (ℕ → ℝ × ℝ) → (Fin (N + 1) → ℝ × ℝ) := fun ω i => ω i.1
  have hmapProj : μWalk.map proj = Measure.pi (fun _ : Fin (N + 1) => μStep) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (N + 1) => i.1) Fin.val_injective
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ × ℝ) 0
  have hmpE := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μStep) 0
  let A : Set (ℝ × ℝ) := {p | stepVal p ≤ -(K : ℝ)}
  let B : Set (Fin N → ℝ × ℝ) :=
    {v | ∀ m ∈ Finset.Icc 1 N, ∑ r : Fin N, (if r.1 < m then stepVal (v r) else 0) ≤ (K : ℝ)}
  have hAm : MeasurableSet A := measurableSet_le (by unfold stepVal; fun_prop) measurable_const
  have hBm : MeasurableSet B := by
    have h : B = ⋂ m ∈ Finset.Icc 1 N,
        {v : Fin N → ℝ × ℝ | ∑ r : Fin N, (if r.1 < m then stepVal (v r) else 0) ≤ (K : ℝ)} := by
      ext v; simp [B]
    rw [h]
    refine Finset.measurableSet_biInter _ fun m _ => measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ fun r _ => ?_
    by_cases hrm : r.1 < m
    · simp only [hrm, ite_true, stepVal]; fun_prop
    · simp only [hrm, ite_false]; exact measurable_const
  have hB_eq : (Measure.pi (fun _ : Fin N => μStep)) B = μWalk (stayBelow N (K : ℝ)) := by
    let pN : (ℕ → ℝ × ℝ) → (Fin N → ℝ × ℝ) := fun ω r => ω r.1
    have hmp : μWalk.map pN = Measure.pi (fun _ : Fin N => μStep) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (f := fun r : Fin N => r.1) Fin.val_injective
    have hp_pre : pN ⁻¹' B = stayBelow N (K : ℝ) := by
      ext ω
      simp only [mem_preimage, B, stayBelow, mem_ofPred_eq, pN, walkSum]
      refine forall₂_congr fun m hm => ?_
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then stepVal (ω r) else 0),
        ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun r => r < m) = Finset.range m := by
        ext r; simp; omega
      rw [hfilt]
    rw [← hmp, Measure.map_apply (by fun_prop) hBm, hp_pre]
  have hsub : (e ∘ proj) ⁻¹' (A ×ˢ B) ⊆ stayBelow (N + 1) 0 := by
    intro ω hω
    simp only [Set.mem_preimage, Function.comp_apply, mem_prod, A, B, mem_ofPred_eq] at hω
    rcases hω with ⟨h0, htail⟩
    have h0' : stepVal (ω 0) ≤ -(K : ℝ) := h0
    have htail' : ∀ m ∈ Finset.Icc 1 N,
        (∑ r : Fin N, if r.1 < m then stepVal (ω (r.1 + 1)) else 0) ≤ (K : ℝ) := htail
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N + 1 := (Finset.mem_Icc.mp hm).2
    cases m with
    | zero => omega
    | succ r =>
      unfold walkSum
      rw [Finset.sum_range_succ']
      cases r with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        linarith
      | succ s =>
        have hs : s + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hstep := htail' (s + 1) hs
        have hsum : (∑ i : Fin N, if i.1 < s + 1 then stepVal (ω (i.1 + 1)) else 0) =
            ∑ i ∈ Finset.range (s + 1), stepVal (ω (i + 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => if i < s + 1 then stepVal (ω (i + 1)) else 0),
            ← Finset.sum_filter]
          have hfilt : (Finset.range N).filter (fun i => i < s + 1) = Finset.range (s + 1) := by
            ext i; simp; omega
          rw [hfilt]
        linarith
  calc walkConst K * μWalk (stayBelow N (K : ℝ))
      ≤ μStep A * (Measure.pi (fun _ : Fin N => μStep)) B := by
        rw [hB_eq]; exact mul_le_mul' hstep_lb le_rfl
    _ = (μStep.prod (Measure.pi (fun _ : Fin N => μStep))) (A ×ˢ B) := (Measure.prod_prod _ _).symm
    _ = (μWalk.map (e ∘ proj)) (A ×ˢ B) := by
        rw [← Measure.map_map e.measurable (by fun_prop), hmapProj, hmpE.map_eq]
    _ = μWalk ((e ∘ proj) ⁻¹' (A ×ˢ B)) := Measure.map_apply (e.measurable.comp (by fun_prop)) (hAm.prod hBm)
    _ ≤ μWalk (stayBelow (N + 1) 0) := measure_mono hsub

private lemma stayBelow_const_sq_le (N K : ℕ) :
    μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ)) ≤
      ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞) := by
  have h1 := stayBelow_const_le N K
  have h2 := stayBelow_zero_sq_le (N + 1)
  have hmono : ((N + 1 : ℕ) : ℝ≥0∞) *
      (μWalk (stayBelow (N + 1) 0) * μWalk (stayBelow (N + 1) 0)) ≤ 1 := by
    have hleN : ((N + 1 : ℕ) : ℝ≥0∞) ≤ ((N + 1 + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show N + 1 ≤ N + 1 + 1 by omega)
    exact le_trans (mul_le_mul' hleN le_rfl) h2
  have hprod : ((N + 1 : ℕ) : ℝ≥0∞) *
      ((walkConst K * μWalk (stayBelow N (K : ℝ))) *
       (walkConst K * μWalk (stayBelow N (K : ℝ)))) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl (mul_le_mul' h1 h1)) hmono
  have hwc2_ne0 : walkConst K * walkConst K ≠ 0 := mul_ne_zero (walkConst_ne_zero K) (walkConst_ne_zero K)
  have hwc2_top : walkConst K * walkConst K ≠ ⊤ := ENNReal.mul_ne_top (walkConst_ne_top K) (walkConst_ne_top K)
  have hN_ne0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hN_top : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hN_ne0) (Or.inl hN_top)]
  have hmul : (walkConst K * walkConst K) *
      ((μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ))) * ((N + 1 : ℕ) : ℝ≥0∞)) ≤ 1 := by
    calc (walkConst K * walkConst K) *
          ((μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ))) * ((N + 1 : ℕ) : ℝ≥0∞))
        = ((N + 1 : ℕ) : ℝ≥0∞) *
          ((walkConst K * μWalk (stayBelow N (K : ℝ))) *
           (walkConst K * μWalk (stayBelow N (K : ℝ)))) := by ring
      _ ≤ 1 := hprod
  have hinv := mul_le_mul' (le_refl (walkConst K * walkConst K)⁻¹) hmul
  rw [← mul_assoc, ENNReal.inv_mul_cancel hwc2_ne0 hwc2_top, one_mul, mul_one,
    ENNReal.mul_inv (Or.inl (walkConst_ne_zero K)) (Or.inl (walkConst_ne_top K))] at hinv
  exact hinv

/-! ### Section 3: Erlang distribution and exact expectation of ring counts -/

private noncomputable abbrev μSeq : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μE)

private def erlangSum (k : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range k, ω j

private lemma measurable_erlangSum (k : ℕ) : Measurable (erlangSum k) := by
  unfold erlangSum; fun_prop

private noncomputable def erlangTail (k : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) * ∑ j ∈ Finset.range (k + 1), u ^ j / (Nat.factorial j : ℝ)

private lemma erlangTail_le_one (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : erlangTail k u ≤ 1 := by
  unfold erlangTail
  have hsum : ∑ j ∈ Finset.range (k + 1), u ^ j / (Nat.factorial j : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu (k + 1)
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul

private lemma erlangTail_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ erlangTail k u := by
  unfold erlangTail
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => by positivity)

private lemma μSeq_erlangSum_eq_const (k : ℕ) (u : ℝ) :
    μSeq {ω | erlangSum (k + 1) ω = u} = 0 := by
  let proj : (ℕ → ℝ) → (Fin (k + 1) → ℝ) := fun ω i => ω i.1
  have hmap : μSeq.map proj = Measure.pi (fun _ : Fin (k + 1) => μE) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (k + 1) => i.1) Fin.val_injective
  let A : Set (Fin (k + 1) → ℝ) := {v | ∑ i : Fin (k + 1), v i = u}
  have hAm : MeasurableSet A := measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : proj ⁻¹' A = {ω | erlangSum (k + 1) ω = u} := by
    ext ω
    simp only [mem_preimage, A, mem_ofPred_eq, proj, erlangSum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ω i) (k + 1)]
  rw [← hpre, ← Measure.map_apply (by fun_prop) hAm, hmap]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μE) 0
  let B : Set (ℝ × (Fin k → ℝ)) := {q | q.1 + ∑ i : Fin k, q.2 i = u}
  have hBm : MeasurableSet B := measurableSet_eq_fun (by fun_prop) measurable_const
  have hpreB : e ⁻¹' B = A := by ext v; simp [A, B, e, Fin.sum_univ_succ, Fin.tail]
  rw [← hpreB, hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm hBm]
  have hzero : ∀ tail : Fin k → ℝ, μE ((fun x => (x, tail)) ⁻¹' B) = 0 := by
    intro tail
    have hs : ((fun x => (x, tail)) ⁻¹' B) = {u - ∑ i : Fin k, tail i} := by
      ext x; simp [B, eq_sub_iff_add_eq]
    rw [hs, μE_singleton]
  simp_rw [hzero]
  simp

private lemma μSeq_erlangSum_le_zero (k : ℕ) {u : ℝ} (hu : u ≤ 0) :
    μSeq {ω | erlangSum (k + 1) ω ≤ u} = 0 := by
  have hae : ∀ᵐ ω ∂μSeq, 0 < erlangSum (k + 1) ω := by
    have hcoord : ∀ j : ℕ, ∀ᵐ ω ∂μSeq, (0 : ℝ) < ω j := fun j => by
      have hmp : MeasurePreserving (fun ω : ℕ → ℝ => ω j) μSeq μE :=
        measurePreserving_eval_infinitePi (μ := fun _ : ℕ => μE) j
      exact hmp.quasiMeasurePreserving.ae ae_pos_μE
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    unfold erlangSum
    exact Finset.sum_pos (fun j _ => hω j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with ω hω
  simp only [not_le]
  linarith

private lemma erlang_conv_integral (k : ℕ) (u : ℝ) :
    ∫ x in (0 : ℝ)..u, Real.exp (-x) * (1 - erlangTail k (u - x)) = 1 - erlangTail (k + 1) u := by
  let F : ℝ → ℝ := fun x =>
    -Real.exp (-x) + Real.exp (-u) * ∑ j ∈ Finset.range (k + 1),
      (u - x) ^ (j + 1) / ((Nat.factorial (j + 1)) : ℝ)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt F (Real.exp (-x) * (1 - erlangTail k (u - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * -1)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).fun_neg
      rwa [show -(Real.exp (-x) * -1) = Real.exp (-x) by ring] at hexp
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), (u - t) ^ (j + 1) / ((Nat.factorial (j + 1)) : ℝ))
        (∑ j ∈ Finset.range (k + 1), -((u - x) ^ j / (Nat.factorial j : ℝ))) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => u - t) (-1) x := by
        simpa using (hasDerivAt_const x u).fun_sub (hasDerivAt_id x)
      have hpow : HasDerivAt (fun t : ℝ => (u - t) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (u - x) ^ j * (-1)) x := by
        simpa using hlin.fun_pow (j + 1)
      have hdiv := hpow.div_const ((Nat.factorial (j + 1)) : ℝ)
      have hval : ((j + 1 : ℕ) : ℝ) * (u - x) ^ j * (-1) / ((Nat.factorial (j + 1)) : ℝ) =
          -((u - x) ^ j / (Nat.factorial j : ℝ)) := by
        have hfac : ((Nat.factorial (j + 1)) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp [hjne, hfj]
      rwa [hval] at hdiv
    have h2 := hsum.const_mul (Real.exp (-u))
    have htot := h1.fun_add h2
    have hval : Real.exp (-x) + Real.exp (-u) *
        (∑ j ∈ Finset.range (k + 1), -((u - x) ^ j / (Nat.factorial j : ℝ))) =
        Real.exp (-x) * (1 - erlangTail k (u - x)) := by
      unfold erlangTail
      rw [Finset.sum_neg_distrib, mul_neg, mul_sub, mul_one, ← mul_assoc, ← Real.exp_add,
        show -x + -(u - x) = -u by ring]
      ring
    rwa [hval] at htot
  have hint : IntervalIntegrable (fun x => Real.exp (-x) * (1 - erlangTail k (u - x))) volume 0 u := by
    refine Continuous.intervalIntegrable ?_ 0 u
    unfold erlangTail
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFu : F u = -Real.exp (-u) := by
    simp [F]
  have hF0 : F 0 = -1 + Real.exp (-u) * ∑ j ∈ Finset.range (k + 1),
      u ^ (j + 1) / ((Nat.factorial (j + 1)) : ℝ) := by
    simp [F]
  rw [hFu, hF0]
  unfold erlangTail
  have hsum_eq : ∑ j ∈ Finset.range (k + 1 + 1), u ^ j / (Nat.factorial j : ℝ) =
      1 + ∑ j ∈ Finset.range (k + 1), u ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp
    ring
  rw [hsum_eq]
  ring

private lemma μSeq_erlangSum_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    μSeq {ω | erlangSum (k + 1) ω ≤ u} = ENNReal.ofReal (1 - erlangTail k u) := by
  induction k generalizing u with
  | zero =>
    have heq : {ω : ℕ → ℝ | erlangSum 1 ω ≤ u} = (fun ω : ℕ → ℝ => ω 0) ⁻¹' Iic u := by
      ext ω; simp [erlangSum]
    rw [heq, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => μE) 0, μE_Iic_of_nonneg hu]
    simp [erlangTail]
  | succ k ih =>
    let proj : (ℕ → ℝ) → (Fin (k + 2) → ℝ) := fun ω i => ω i.1
    have hmap : μSeq.map proj = Measure.pi (fun _ : Fin (k + 2) => μE) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (k + 2) => i.1) Fin.val_injective
    let A : Set (Fin (k + 2) → ℝ) := {v | ∑ i : Fin (k + 2), v i ≤ u}
    have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hpre : proj ⁻¹' A = {ω | erlangSum (k + 2) ω ≤ u} := by
      ext ω
      simp only [mem_preimage, A, mem_ofPred_eq, proj, erlangSum]
      rw [Fin.sum_univ_eq_sum_range (fun i => ω i) (k + 2)]
    rw [← hpre, ← Measure.map_apply (by fun_prop) hAm, hmap]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => μE) 0
    let B : Set (ℝ × (Fin (k + 1) → ℝ)) := {q | q.1 + ∑ i : Fin (k + 1), q.2 i ≤ u}
    have hBm : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    have hpreB : e ⁻¹' B = A := by ext v; simp [A, B, e, Fin.sum_univ_succ, Fin.tail]
    rw [← hpreB, hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply hBm]
    have hslice : ∀ x : ℝ, (Measure.pi (fun _ : Fin (k + 1) => μE))
        ((fun tail => (x, tail)) ⁻¹' B) =
        if x ≤ u then ENNReal.ofReal (1 - erlangTail k (u - x)) else 0 := by
      intro x
      let p : (ℕ → ℝ) → (Fin (k + 1) → ℝ) := fun ω i => ω i.1
      have hmpP : μSeq.map p = Measure.pi (fun _ : Fin (k + 1) => μE) := by
        rw [← Measure.infinitePi_eq_pi]
        exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (k + 1) => i.1) Fin.val_injective
      have hBm_slice : MeasurableSet ((fun tail : Fin (k + 1) → ℝ => (x, tail)) ⁻¹' B) :=
        hBm.preimage (measurable_const.prodMk measurable_id)
      have hp_pre : p ⁻¹' ((fun tail : Fin (k + 1) → ℝ => (x, tail)) ⁻¹' B) =
          {ω | erlangSum (k + 1) ω ≤ u - x} := by
        ext ω
        simp only [Set.mem_preimage, B, mem_ofPred_eq, p, erlangSum]
        rw [Fin.sum_univ_eq_sum_range (fun i => ω i) (k + 1)]
        constructor <;> intro h <;> linarith
      rw [← hmpP, Measure.map_apply (by fun_prop) hBm_slice, hp_pre]
      by_cases hxu : x ≤ u
      · rw [if_pos hxu, ih (by linarith)]
      · rw [if_neg hxu, μSeq_erlangSum_le_zero k (by linarith)]
    simp_rw [hslice]
    have hpdf_ae : AEMeasurable (ProbabilityTheory.exponentialPDF 1) volume :=
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
    rw [μE_eq_withDensity, lintegral_withDensity_eq_lintegral_mul₀ hpdf_ae]
    · have hzero_out : ∀ x : ℝ, x ∉ Icc (0 : ℝ) u →
          (ProbabilityTheory.exponentialPDF 1 *
            fun x => if x ≤ u then ENNReal.ofReal (1 - erlangTail k (u - x)) else 0) x = 0 := by
        intro x hx
        simp only [Pi.mul_apply]
        by_cases hx0 : x < 0
        · rw [ProbabilityTheory.exponentialPDF_of_neg hx0, zero_mul]
        · have hxu : ¬ x ≤ u := by
            intro hle; exact hx ⟨not_lt.mp hx0, hle⟩
          rw [if_neg hxu, mul_zero]
      rw [← setLIntegral_eq_of_support_subset (s := Icc (0 : ℝ) u)]
      · have hcongr : ∀ x ∈ Icc (0 : ℝ) u,
            (ProbabilityTheory.exponentialPDF 1 *
              fun x => if x ≤ u then ENNReal.ofReal (1 - erlangTail k (u - x)) else 0) x =
            ENNReal.ofReal (Real.exp (-x) * (1 - erlangTail k (u - x))) := by
          intro x ⟨hx0, hxu⟩
          simp only [Pi.mul_apply, if_pos hxu, ProbabilityTheory.exponentialPDF_of_nonneg hx0,
            one_mul]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
        have hnonneg : ∀ x ∈ Icc (0 : ℝ) u, 0 ≤ Real.exp (-x) * (1 - erlangTail k (u - x)) := by
          intro x ⟨_, hxu⟩
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (erlangTail_le_one k (by linarith)))
        have hint : IntegrableOn (fun x => Real.exp (-x) * (1 - erlangTail k (u - x))) (Icc 0 u) volume := by
          refine ContinuousOn.integrableOn_Icc ?_
          unfold erlangTail; fun_prop
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hnonneg))]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu,
          erlang_conv_integral k u]
      · intro x hx
        by_contra hnot
        exact hx (hzero_out x hnot)
    · refine (Measurable.ite measurableSet_Iic ?_ measurable_const).aemeasurable
      unfold erlangTail; fun_prop

private lemma μSeq_erlangSum_lt (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    μSeq {ω | erlangSum (k + 1) ω < u} = ENNReal.ofReal (1 - erlangTail k u) := by
  have hsplit : {ω : ℕ → ℝ | erlangSum (k + 1) ω ≤ u} =
      {ω : ℕ → ℝ | erlangSum (k + 1) ω < u} ∪ {ω : ℕ → ℝ | erlangSum (k + 1) ω = u} := by
    ext ω
    simp only [mem_union, mem_ofPred_eq]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint {ω : ℕ → ℝ | erlangSum (k + 1) ω < u} {ω : ℕ → ℝ | erlangSum (k + 1) ω = u} := by
    rw [Set.disjoint_left]
    intro ω hlt heq
    simp only [mem_ofPred_eq] at hlt heq
    linarith
  have hmEq : MeasurableSet {ω | erlangSum (k + 1) ω = u} :=
    measurableSet_eq_fun (measurable_erlangSum (k + 1)) measurable_const
  have h := measure_union hdisj hmEq (μ := μSeq)
  rw [← hsplit, μSeq_erlangSum_eq_const, add_zero] at h
  rw [← h, μSeq_erlangSum_le k hu]

private lemma tsum_erlang_cdf {u : ℝ} (hu : 0 ≤ u) :
    ∑' k : ℕ, ENNReal.ofReal (1 - erlangTail k u) = ENNReal.ofReal u := by
  let a : ℕ → ℝ := fun j => Real.exp (-u) * (u ^ j / (Nat.factorial j : ℝ))
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by unfold a; positivity
  have hsum_exp : HasSum (fun j : ℕ => u ^ j / (Nat.factorial j : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hsum_a : HasSum a 1 := by
    have h := hsum_exp.mul_left (Real.exp (-u))
    simpa [a, ← Real.exp_add] using h
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (1 - erlangTail k u) =
      ∑' j : ℕ, if k < j then ENNReal.ofReal (a j) else 0 := by
    intro k
    have hsplit : ∑' j : ℕ, (if k < j then a j else 0) = 1 - erlangTail k u := by
      have h1 := hsum_a.tsum_eq
      have hpart := (hsum_a.summable).sum_add_tsum_nat_add (k + 1)
      rw [h1] at hpart
      have htail_eq : ∑ j ∈ Finset.range (k + 1), a j = erlangTail k u := by
        unfold a erlangTail; rw [Finset.mul_sum]
      have hshift : ∑' j : ℕ, (if k < j then a j else 0) = ∑' j : ℕ, a (j + (k + 1)) := by
        have hs : Summable (fun j : ℕ => if k < j then a j else 0) :=
          hsum_a.summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact ha_nn j; exact le_rfl])
            (fun j => by split_ifs <;> [exact le_rfl; exact ha_nn j])
        rw [← hs.sum_add_tsum_nat_add (k + 1)]
        have hzero : ∑ j ∈ Finset.range (k + 1), (if k < j then a j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)
        rw [hzero, zero_add]
        refine tsum_congr fun j => if_pos (by omega)
      rw [hshift]
      linarith
    rw [← hsplit, ENNReal.ofReal_tsum_of_nonneg]
    · refine tsum_congr fun j => by split_ifs <;> simp
    · intro j; split_ifs <;> [exact ha_nn j; exact le_rfl]
    · exact hsum_a.summable.of_nonneg_of_le
        (fun j => by split_ifs <;> [exact ha_nn j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact ha_nn j])
  simp_rw [hterm]
  rw [ENNReal.tsum_comm]
  have hinner : ∀ j : ℕ,
      (∑' k : ℕ, if k < j then ENNReal.ofReal (a j) else 0) = (j : ℝ≥0∞) * ENNReal.ofReal (a j) := by
    intro j
    rw [tsum_eq_sum (s := Finset.range j)]
    · rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))]
      simp
    · intro k hk; exact if_neg (by simp at hk; omega)
  simp_rw [hinner]
  have hsum_ua : HasSum (fun j : ℕ => u * a j) u := by
    simpa using hsum_a.mul_left u
  have hsum_ja : HasSum (fun j : ℕ => (j : ℝ) * a j) u := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hcongr : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * a (j + 1)) = fun j : ℕ => u * a j := by
      funext j
      unfold a
      have hfac : ((Nat.factorial (j + 1)) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      rw [pow_succ, hfac]
      field_simp [hjne, hfj]
    rw [hcongr]
    exact hsum_ua
  have hcoe_ja : ∀ j : ℕ, (j : ℝ≥0∞) * ENNReal.ofReal (a j) = ENNReal.ofReal ((j : ℝ) * a j) := by
    intro j
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
  simp_rw [hcoe_ja]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j) (ha_nn j)) hsum_ja.summable,
    hsum_ja.tsum_eq]

private lemma ae_good_seq :
    ∀ᵐ ω ∂μSeq, (∀ j : ℕ, (0 : ℝ) < ω j) ∧ (∀ u : ℕ, ∃ k : ℕ, (u : ℝ) < erlangSum (k + 1) ω) := by
  have hpos : ∀ᵐ ω ∂μSeq, ∀ j : ℕ, (0 : ℝ) < ω j :=
    ae_all_iff.mpr fun j =>
      (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => μE) j).quasiMeasurePreserving.ae ae_pos_μE
  have hunb : ∀ u : ℕ, ∀ᵐ ω ∂μSeq, ∃ k : ℕ, (u : ℝ) < erlangSum (k + 1) ω := by
    intro u
    rw [ae_iff]
    have hset : {ω : ℕ → ℝ | ¬ ∃ k : ℕ, (u : ℝ) < erlangSum (k + 1) ω} =
        ⋂ k : ℕ, {ω | erlangSum (k + 1) ω ≤ (u : ℝ)} := by
      ext ω; simp [not_lt]
    rw [hset]
    have hle : ∀ k : ℕ, μSeq (⋂ k : ℕ, {ω | erlangSum (k + 1) ω ≤ (u : ℝ)}) ≤
        ENNReal.ofReal (1 - erlangTail k (u : ℝ)) := fun k => by
      rw [← μSeq_erlangSum_le k (Nat.cast_nonneg u)]
      exact measure_mono (iInter_subset _ k)
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - erlangTail k (u : ℝ))) atTop (𝓝 0) := by
      have hsum : HasSum (fun j : ℕ => (u : ℝ) ^ j / (Nat.factorial j : ℝ)) (Real.exp (u : ℝ)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (u : ℝ)
      have ht1 : Tendsto (fun k : ℕ => erlangTail k (u : ℝ)) atTop (𝓝 1) := by
        have h2 := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp (-(u : ℝ)))
        simpa [erlangTail, ← Real.exp_add] using h2
      have ht2 : Tendsto (fun k : ℕ => 1 - erlangTail k (u : ℝ)) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ht1
        simpa using hsub
      have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - erlangTail k (u : ℝ))) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp ht2
      rwa [ENNReal.ofReal_zero] at h3
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le
  filter_upwards [hpos, ae_all_iff.mpr hunb] with ω h1 h2 using ⟨h1, h2⟩

private lemma erlangSum_strictMono {ω : ℕ → ℝ} (hpos : ∀ j, 0 < ω j) :
    StrictMono (fun k => erlangSum k ω) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold erlangSum
  rw [Finset.sum_range_succ]
  linarith [hpos k]

private lemma ringCountSeq_eq_tsum {ω : ℕ → ℝ} (hpos : ∀ j, 0 < ω j)
    (hunb : ∀ u : ℕ, ∃ k, (u : ℝ) < erlangSum (k + 1) ω) (fwd : Bool) (u : ℝ) :
    (({k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.ncard : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, Set.indicator
        {ω' : ℕ → ℝ | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u} 1 ω := by
  obtain ⟨m, hm⟩ := exists_nat_ge u
  obtain ⟨K, hK⟩ := hunb m
  have hsub : {k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u} ⊆
      (Finset.range (K + 1) : Set ℕ) := by
    intro k hk
    simp only [mem_ofPred_eq] at hk
    have hlt_u : erlangSum (k + 1) ω < erlangSum (K + 1) ω := by
      cases fwd <;> simp at hk <;> linarith
    have hklt : k + 1 < K + 1 := (erlangSum_strictMono hpos).lt_iff_lt.mp hlt_u
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  have hfin : {k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.Finite :=
    (Finset.finite_toSet _).subset hsub
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · have hfilter : (Finset.range (K + 1)).filter
        (fun k => if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u) = hfin.toFinset := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.Finite.mem_toFinset, mem_ofPred_eq,
        and_iff_right_iff_imp]
      intro hk
      exact Finset.mem_range.mp (Finset.mem_coe.mp (hsub hk))
    rw [Set.ncard_eq_toFinset_card _ hfin, ← hfilter]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u)
    · simp [Set.indicator_of_mem, hk]
    · simp [Set.indicator_of_notMem, hk]
  · intro k hk
    have hnot : ω ∉ {ω' : ℕ → ℝ | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u} := by
      intro hmem
      exact hk (Finset.mem_coe.mp (hsub hmem))
    exact Set.indicator_of_notMem hnot _

private lemma lintegral_ringCountSeq (fwd : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ ω, (({k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.ncard : ℕ) : ℝ≥0∞)
      ∂μSeq = ENNReal.ofReal u := by
  have hae : (fun ω => (({k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.ncard : ℕ) : ℝ≥0∞))
      =ᵐ[μSeq] fun ω => ∑' k : ℕ, Set.indicator
        {ω' : ℕ → ℝ | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u} 1 ω := by
    filter_upwards [ae_good_seq] with ω ⟨hpos, hunb⟩
    exact ringCountSeq_eq_tsum hpos hunb fwd u
  rw [lintegral_congr_ae hae, lintegral_tsum]
  · have hmeas : ∀ k : ℕ,
        μSeq {ω' | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u} =
        ENNReal.ofReal (1 - erlangTail k u) := by
      intro k
      cases fwd
      · simpa using μSeq_erlangSum_lt k hu
      · simpa using μSeq_erlangSum_le k hu
    have hms : ∀ k : ℕ,
        MeasurableSet {ω' | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u} := by
      intro k
      cases fwd
      · simpa using measurableSet_lt (measurable_erlangSum (k + 1)) measurable_const
      · simpa using measurableSet_le (measurable_erlangSum (k + 1)) measurable_const
    simp only [lintegral_indicator (hms _), Pi.one_apply, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
    simp_rw [hmeas]
    exact tsum_erlang_cdf hu
  · intro k
    refine (measurable_const.indicator ?_).aemeasurable
    cases fwd
    · simpa using measurableSet_lt (measurable_erlangSum (k + 1)) measurable_const
    · simpa using measurableSet_le (measurable_erlangSum (k + 1)) measurable_const

/-! ### Section 4: Independent Marks × Rings decomposition of `law` -/

private abbrev Marks := (Site × ℤ) → ℝ
private abbrev Rings := (Site × (Bool × ℕ)) → ℝ

private noncomputable abbrev lawMarks : Measure Marks :=
  Measure.infinitePi (fun _ : Site × ℤ => μE)

private noncomputable abbrev lawRings : Measure Rings :=
  Measure.infinitePi (fun _ : Site × (Bool × ℕ) => μE)

private def eIdx : (Site × ℤ) ⊕ (Site × (Bool × ℕ)) ≃ Site × (ℤ ⊕ (Bool × ℕ)) :=
  (Equiv.prodSumDistrib Site ℤ (Bool × ℕ)).symm

private def eSplit : Sample ≃ᵐ Marks × Rings :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

private lemma eSplit_apply_fst (input : Sample) (p : Site × ℤ) :
    (eSplit input).1 p = input (p.1, Sum.inl p.2) := rfl

private lemma eSplit_apply_snd (input : Sample) (p : Site × (Bool × ℕ)) :
    (eSplit input).2 p = input (p.1, Sum.inr p.2) := rfl

private lemma eSplit_symm_apply_inl (m : Marks) (r : Rings) (z : Site) (idx : ℤ) :
    eSplit.symm (m, r) (z, Sum.inl idx) = m (z, idx) := rfl

private lemma eSplit_symm_apply_inr (m : Marks) (r : Rings) (z : Site) (tag : Bool × ℕ) :
    eSplit.symm (m, r) (z, Sum.inr tag) = r (z, tag) := rfl

private lemma map_eSplit_symm : (lawMarks.prod lawRings).map eSplit.symm = law := by
  refine Measure.eq_infinitePi (fun _ => μE) fun s t ht => ?_
  rw [Measure.map_apply eSplit.symm.measurable (.pi s.countable_toSet fun _ _ => ht _)]
  let fL : Site × ℤ → Site × (ℤ ⊕ (Bool × ℕ)) := fun p => (p.1, Sum.inl p.2)
  let fR : Site × (Bool × ℕ) → Site × (ℤ ⊕ (Bool × ℕ)) := fun p => (p.1, Sum.inr p.2)
  have hfL : Function.Injective fL := fun a b h => by
    cases a; cases b; simp [fL] at h; exact Prod.ext h.1 h.2
  have hfR : Function.Injective fR := fun a b h => by
    cases a; cases b; simp [fR] at h; exact Prod.ext h.1 h.2
  let sL : Finset (Site × ℤ) := s.preimage fL (fun a _ b _ h => hfL h)
  let sR : Finset (Site × (Bool × ℕ)) := s.preimage fR (fun a _ b _ h => hfR h)
  have hpre : eSplit.symm ⁻¹' ((s : Set _).pi t) =
      ((sL : Set _).pi (fun p => t (fL p))) ×ˢ
      ((sR : Set _).pi (fun p => t (fR p))) := by
    ext ⟨m, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun p hp => h (fL p) (Finset.mem_preimage.mp hp),
             fun p hp => h (fR p) (Finset.mem_preimage.mp hp)⟩
    · rintro ⟨hL, hR⟩ ⟨z, tag⟩ hmem
      cases tag with
      | inl idx => exact hL (z, idx) (Finset.mem_preimage.mpr hmem)
      | inr b => exact hR (z, b) (Finset.mem_preimage.mpr hmem)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => ht _),
    Measure.infinitePi_pi _ (fun _ _ => ht _)]
  have hcard : s = sL.image fL ∪ sR.image fR := by
    ext ⟨z, tag⟩
    simp only [Finset.mem_union, Finset.mem_image]
    cases tag with
    | inl idx =>
      constructor
      · intro h; left; exact ⟨(z, idx), Finset.mem_preimage.mpr h, rfl⟩
      · rintro (⟨⟨z', i'⟩, h1, h2⟩ | ⟨⟨z', b'⟩, _, h2⟩)
        · simp [fL] at h2; rcases h2 with ⟨rfl, rfl⟩
          exact (Finset.mem_preimage (f := fL)).mp h1
        · simp [fR] at h2
    | inr b =>
      constructor
      · intro h; right; exact ⟨(z, b), Finset.mem_preimage.mpr h, rfl⟩
      · rintro (⟨⟨z', i'⟩, _, h2⟩ | ⟨⟨z', b'⟩, h1, h2⟩)
        · simp [fL] at h2
        · simp [fR] at h2; rcases h2 with ⟨rfl, rfl⟩
          exact (Finset.mem_preimage (f := fR)).mp h1
  have hdisj : Disjoint (sL.image fL) (sR.image fR) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨⟨z1, i1⟩, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨⟨z2, b2⟩, _, h2⟩
    simp [fL, fR] at h2
  rw [hcard, Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h => hfL h),
    Finset.prod_image (fun a _ b _ h => hfR h)]

private lemma measurePreserving_eSplit :
    MeasurePreserving eSplit law (lawMarks.prod lawRings) :=
  (MeasurePreserving.mk eSplit.symm.measurable map_eSplit_symm).symm

/-! ### Section 5: Ring counts on `Rings`, monotonicity bound, and Tonelli estimate -/

private def ringTimeR (r : Rings) (z : Site) (fwd : Bool) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, r (z, (fwd, j))

private noncomputable def ringCountR (r : Rings) (z : Site) (fwd : Bool) (u : ℝ) : ℕ :=
  {k : ℕ | if fwd then ringTimeR r z fwd (k + 1) ≤ u else ringTimeR r z fwd (k + 1) < u}.ncard

private lemma ringTime_eq_ringTimeR (input : Sample) (z : Site) (fwd : Bool) (k : ℕ) :
    ringTime input z fwd k = ringTimeR (eSplit input).2 z fwd k := rfl

private lemma ringCount_eq_ringCountR (input : Sample) (z : Site) (fwd : Bool) (u : ℝ) :
    ringCount input z fwd u = ringCountR (eSplit input).2 z fwd u := rfl

private def goodRings : Set Rings :=
  {r | ∀ z : Site, ∀ fwd : Bool,
    (∀ j : ℕ, (0 : ℝ) < r (z, (fwd, j))) ∧
    (∀ u : ℕ, ∃ k : ℕ, (u : ℝ) < ringTimeR r z fwd (k + 1))}

private lemma measurableSet_goodRings : MeasurableSet goodRings := by
  unfold goodRings
  have h : {r : Rings | ∀ z : Site, ∀ fwd : Bool,
      (∀ j : ℕ, (0 : ℝ) < r (z, (fwd, j))) ∧
      (∀ u : ℕ, ∃ k : ℕ, (u : ℝ) < ringTimeR r z fwd (k + 1))} =
      ⋂ z : Site, ⋂ fwd : Bool,
        ((⋂ j : ℕ, {r : Rings | (0 : ℝ) < r (z, (fwd, j))}) ∩
         (⋂ u : ℕ, ⋃ k : ℕ, {r : Rings | (u : ℝ) < ringTimeR r z fwd (k + 1)})) := by
    ext r; simp
  rw [h]
  refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun fwd => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (by fun_prop)
  · refine MeasurableSet.iInter fun u => MeasurableSet.iUnion fun k => ?_
    refine measurableSet_lt measurable_const ?_
    unfold ringTimeR; fun_prop

private lemma ringSeq_map (z : Site) (fwd : Bool) :
    lawRings.map (fun r : Rings => fun j : ℕ => r (z, (fwd, j))) = μSeq := by
  refine Measure.map_infinitePi_infinitePi_of_inj (f := fun j : ℕ => (z, (fwd, j))) ?_
  intro a b h; simp at h; exact h

private lemma ae_goodRings : ∀ᵐ r ∂lawRings, r ∈ goodRings := by
  have h1 : ∀ (z : Site) (fwd : Bool), ∀ᵐ r ∂lawRings,
      (∀ j : ℕ, (0 : ℝ) < r (z, (fwd, j))) ∧
      (∀ u : ℕ, ∃ k : ℕ, (u : ℝ) < ringTimeR r z fwd (k + 1)) := by
    intro z fwd
    have hmp : MeasurePreserving (fun r : Rings => fun j : ℕ => r (z, (fwd, j))) lawRings μSeq :=
      ⟨by fun_prop, ringSeq_map z fwd⟩
    exact hmp.quasiMeasurePreserving.ae ae_good_seq
  unfold goodRings
  exact ae_all_iff.mpr fun z => ae_all_iff.mpr fun fwd => h1 z fwd

private lemma ringCountR_mono {r : Rings} (hr : r ∈ goodRings) (z : Site) (fwd : Bool)
    {a b : ℝ} (hab : a ≤ b) : ringCountR r z fwd a ≤ ringCountR r z fwd b := by
  obtain ⟨hpos, hunb⟩ := hr z fwd
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨K, hK⟩ := hunb m
  have hfin : {k : ℕ | if fwd then ringTimeR r z fwd (k + 1) ≤ b else ringTimeR r z fwd (k + 1) < b}.Finite := by
    refine (Finset.finite_toSet (Finset.range (K + 1))).subset fun k hk => ?_
    simp only [mem_ofPred_eq] at hk
    have hlt : ringTimeR r z fwd (k + 1) < ringTimeR r z fwd (K + 1) := by
      cases fwd <;> simp at hk <;> linarith
    have hklt : k + 1 < K + 1 := (erlangSum_strictMono hpos).lt_iff_lt.mp hlt
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  refine Set.ncard_le_ncard (fun k hk => ?_) hfin
  cases fwd <;> simp at hk ⊢ <;> linarith

private lemma ringCountR_eq_iff {r : Rings} (hr : r ∈ goodRings) (z : Site) (fwd : Bool)
    (u : ℝ) (n : ℕ) :
    ringCountR r z fwd u = n ↔
      (∀ k < n, if fwd then ringTimeR r z fwd (k + 1) ≤ u else ringTimeR r z fwd (k + 1) < u) ∧
      ¬ (if fwd then ringTimeR r z fwd (n + 1) ≤ u else ringTimeR r z fwd (n + 1) < u) := by
  obtain ⟨hpos, hunb⟩ := hr z fwd
  have hmono : StrictMono (fun k => ringTimeR r z fwd (k + 1)) :=
    (erlangSum_strictMono hpos).comp (fun a b hab => Nat.add_lt_add_right hab 1)
  obtain ⟨m, hm⟩ := exists_nat_ge u
  obtain ⟨K, hK⟩ := hunb m
  let P : ℕ → Prop := fun k => if fwd then ringTimeR r z fwd (k + 1) ≤ u else ringTimeR r z fwd (k + 1) < u
  have hdown : ∀ a b, a ≤ b → P b → P a := by
    intro a b hab hb
    have hle : ringTimeR r z fwd (a + 1) ≤ ringTimeR r z fwd (b + 1) := hmono.monotone hab
    cases fwd <;> simp [P] at hb ⊢ <;> linarith
  have hnotK : ¬ P K := by
    cases fwd <;> simp [P] <;> linarith
  have hfin : {k : ℕ | P k}.Finite := by
    refine (Finset.finite_toSet (Finset.range K)).subset fun k hk => ?_
    by_contra hge
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
    exact hnotK (hdown K k hge hk)
  change {k : ℕ | P k}.ncard = n ↔ (∀ k < n, P k) ∧ ¬ P n
  constructor
  · intro hcard
    have hex : ∃ t, ¬ P t := ⟨K, hnotK⟩
    let t₀ := Nat.find hex
    have ht0 : ¬ P t₀ := Nat.find_spec hex
    have hbelow : ∀ k < t₀, P k := fun k hk => of_not_not (Nat.find_min hex hk)
    have hset : {k : ℕ | P k} = (Finset.range t₀ : Set ℕ) := by
      ext k
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hk
        by_contra hge
        exact ht0 (hdown t₀ k (not_lt.mp hge) hk)
      · exact hbelow k
    rw [hset, Set.ncard_coe_finset, Finset.card_range] at hcard
    subst hcard
    exact ⟨hbelow, ht0⟩
  · rintro ⟨hbelow, hnot⟩
    have hset : {k : ℕ | P k} = (Finset.range n : Set ℕ) := by
      ext k
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hk
        by_contra hge
        exact hnot (hdown n k (not_lt.mp hge) hk)
      · exact hbelow k
    rw [hset, Set.ncard_coe_finset, Finset.card_range]

private lemma ringCountR_right_const_true {r : Rings} (hr : r ∈ goodRings) (z : Site) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t' : ℝ, t ≤ t' → t' < t + ε → ringCountR r z true t' = ringCountR r z true t := by
  let n := ringCountR r z true t
  have hspec := (ringCountR_eq_iff hr z true t n).mp rfl
  simp only [ite_true, not_le] at hspec
  refine ⟨ringTimeR r z true (n + 1) - t, sub_pos.mpr hspec.2, fun t' h1 h2 => ?_⟩
  rw [ringCountR_eq_iff hr z true t' n]
  simp only [ite_true, not_le]
  exact ⟨fun k hk => le_trans (hspec.1 k hk) h1, by linarith⟩

private lemma ringCountR_left_const_false {r : Rings} (hr : r ∈ goodRings) (z : Site) {u : ℝ} (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u' : ℝ, u - ε < u' → u' ≤ u → ringCountR r z false u' = ringCountR r z false u := by
  generalize hn : ringCountR r z false u = n
  have hspec := (ringCountR_eq_iff hr z false u n).mp hn
  simp only [Bool.false_eq_true, ite_false, not_lt] at hspec
  cases n with
  | zero =>
    refine ⟨u, hu, fun u' _ h2 => ?_⟩
    rw [ringCountR_eq_iff hr z false u' 0]
    simp only [Bool.false_eq_true, ite_false, not_lt]
    exact ⟨fun k hk => by omega, le_trans h2 hspec.2⟩
  | succ m =>
    have hm_lt : ringTimeR r z false (m + 1) < u := hspec.1 m (Nat.lt_succ_self m)
    refine ⟨u - ringTimeR r z false (m + 1), sub_pos.mpr hm_lt, fun u' h1 h2 => ?_⟩
    rw [ringCountR_eq_iff hr z false u' (m + 1)]
    simp only [Bool.false_eq_true, ite_false, not_lt]
    have hpos := (hr z false).1
    have hmono : StrictMono (fun k => ringTimeR r z false (k + 1)) :=
      (erlangSum_strictMono hpos).comp (fun a b hab => Nat.add_lt_add_right hab 1)
    refine ⟨fun k hk => ?_, le_trans h2 hspec.2⟩
    have hkm : k ≤ m := Nat.lt_succ_iff.mp hk
    have hle : ringTimeR r z false (k + 1) ≤ ringTimeR r z false (m + 1) := hmono.monotone hkm
    linarith

private lemma aemeasurable_ringCountSeq (fwd : Bool) (u : ℝ) :
    AEMeasurable
      (fun ω : ℕ → ℝ => (({k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.ncard : ℕ) : ℝ≥0∞))
      μSeq := by
  have hm : AEMeasurable
      (fun ω : ℕ → ℝ => ∑' k : ℕ, Set.indicator
        {ω' : ℕ → ℝ | if fwd then erlangSum (k + 1) ω' ≤ u else erlangSum (k + 1) ω' < u}
        (fun _ => (1 : ℝ≥0∞)) ω)
      μSeq := by
    refine AEMeasurable.tsum fun k => (measurable_const.indicator ?_).aemeasurable
    cases fwd
    · simpa using measurableSet_lt (measurable_erlangSum (k + 1)) measurable_const
    · simpa using measurableSet_le (measurable_erlangSum (k + 1)) measurable_const
  refine hm.congr ?_
  filter_upwards [ae_good_seq] with ω ⟨hpos, hunb⟩
  exact (ringCountSeq_eq_tsum hpos hunb fwd u).symm

private lemma lintegral_ringCountR (z : Site) (fwd : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ r, (ringCountR r z fwd u : ℝ≥0∞) ∂lawRings = ENNReal.ofReal u := by
  have hmp : MeasurePreserving (fun r : Rings => fun j : ℕ => r (z, (fwd, j))) lawRings μSeq :=
    ⟨by fun_prop, ringSeq_map z fwd⟩
  have hmeas_seq : AEMeasurable
      (fun ω : ℕ → ℝ => (({k : ℕ | if fwd then erlangSum (k + 1) ω ≤ u else erlangSum (k + 1) ω < u}.ncard : ℕ) : ℝ≥0∞))
      (lawRings.map (fun r : Rings => fun j : ℕ => r (z, (fwd, j)))) := by
    rw [hmp.map_eq]
    exact aemeasurable_ringCountSeq fwd u
  change ∫⁻ r,
      (({k : ℕ | if fwd then erlangSum (k + 1) (fun j => r (z, (fwd, j))) ≤ u
        else erlangSum (k + 1) (fun j => r (z, (fwd, j))) < u}.ncard : ℕ) : ℝ≥0∞)
      ∂lawRings = ENNReal.ofReal u
  rw [← lintegral_map' hmeas_seq hmp.measurable.aemeasurable, hmp.map_eq]
  exact lintegral_ringCountSeq fwd hu

private lemma lintegral_ringCountR_sub (z : Site) (fwd : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ r, ((ringCountR r z fwd b - ringCountR r z fwd a : ℕ) : ℝ≥0∞) ∂lawRings =
      ENNReal.ofReal (b - a) := by
  have hadd : (fun r : Rings => (ringCountR r z fwd b : ℝ≥0∞)) =ᵐ[lawRings]
      (fun r : Rings => ((ringCountR r z fwd b - ringCountR r z fwd a : ℕ) : ℝ≥0∞) +
        (ringCountR r z fwd a : ℝ≥0∞)) := by
    filter_upwards [ae_goodRings] with r hr
    have hle := ringCountR_mono hr z fwd hab
    exact_mod_cast (Nat.sub_add_cancel hle).symm
  have hae_meas_u : ∀ u : ℝ, AEMeasurable (fun r : Rings => (ringCountR r z fwd u : ℝ≥0∞)) lawRings := by
    intro u
    have hmp : MeasurePreserving (fun r : Rings => fun j : ℕ => r (z, (fwd, j))) lawRings μSeq :=
      ⟨by fun_prop, ringSeq_map z fwd⟩
    have hm1 := aemeasurable_ringCountSeq fwd u
    rw [← hmp.map_eq] at hm1
    exact hm1.comp_measurable hmp.measurable
  have heq := lintegral_congr_ae hadd
  rw [lintegral_add_right' (f := fun r : Rings => ((ringCountR r z fwd b - ringCountR r z fwd a : ℕ) : ℝ≥0∞))
    (hae_meas_u a), lintegral_ringCountR z fwd (le_trans ha hab),
    lintegral_ringCountR z fwd ha] at heq
  have hba : ENNReal.ofReal b = ENNReal.ofReal (b - a) + ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hab) ha, sub_add_cancel]
  rw [hba] at heq
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq.symm

/-! ### Section 6: Two-sided walk geometry and grid interval probability estimate -/

private abbrev WalkIdx (N : ℕ) := Fin 2 × Fin N × Fin 2

private def siteFn (x₀ x₁ y₀ y₁ : ℤ) (N : ℕ) (i : WalkIdx N) : Site :=
  match i with
  | (0, k, 0) => (x₁ + 1 + (k.1 : ℤ), y₀)
  | (0, k, 1) => (x₁ + 1 + (k.1 : ℤ), y₁)
  | (1, k, 0) => (x₀ - 1 - (k.1 : ℤ), y₁)
  | (1, k, 1) => (x₀ - 1 - (k.1 : ℤ), y₀)

private lemma siteFn_injective {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁) (N : ℕ) :
    Function.Injective (siteFn x₀ x₁ y₀ y₁ N) := by
  rintro ⟨s1, k1, c1⟩ ⟨s2, k2, c2⟩ h
  fin_cases s1 <;> fin_cases c1 <;> fin_cases s2 <;> fin_cases c2 <;>
    simp [siteFn] at h <;>
    first
    | omega
    | (ext <;> first | rfl | omega)

private def twoWalkOk (x₀ x₁ y₀ y₁ : ℤ) (N K : ℕ) (m : Marks) (v : WalkIdx N → ℤ) : Prop :=
  (∀ n ∈ Finset.Icc 1 N,
    ∑ k : Fin N, (if k.1 < n then
      m (siteFn x₀ x₁ y₀ y₁ N (0, k, 0), v (0, k, 0)) -
      m (siteFn x₀ x₁ y₀ y₁ N (0, k, 1), v (0, k, 1)) else 0) ≤ (K : ℝ)) ∧
  (∀ n ∈ Finset.Icc 1 N,
    ∑ k : Fin N, (if k.1 < n then
      m (siteFn x₀ x₁ y₀ y₁ N (1, k, 0), v (1, k, 0)) -
      m (siteFn x₀ x₁ y₀ y₁ N (1, k, 1), v (1, k, 1)) else 0) ≤ (K : ℝ))

private lemma measurableSet_twoWalkOk (x₀ x₁ y₀ y₁ : ℤ) (N K : ℕ) (v : WalkIdx N → ℤ) :
    MeasurableSet {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m v} := by
  have hsplit : {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m v} =
      (⋂ n ∈ Finset.Icc 1 N, {m : Marks |
        ∑ k : Fin N, (if k.1 < n then
          m (siteFn x₀ x₁ y₀ y₁ N (0, k, 0), v (0, k, 0)) -
          m (siteFn x₀ x₁ y₀ y₁ N (0, k, 1), v (0, k, 1)) else 0) ≤ (K : ℝ)}) ∩
      (⋂ n ∈ Finset.Icc 1 N, {m : Marks |
        ∑ k : Fin N, (if k.1 < n then
          m (siteFn x₀ x₁ y₀ y₁ N (1, k, 0), v (1, k, 0)) -
          m (siteFn x₀ x₁ y₀ y₁ N (1, k, 1), v (1, k, 1)) else 0) ≤ (K : ℝ)}) := by
    ext m; simp [twoWalkOk]
  rw [hsplit]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun n _ => measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases hkn : k.1 < n
    · simp only [hkn, ite_true]; fun_prop
    · simp only [hkn, ite_false]; exact measurable_const
  · refine Finset.measurableSet_biInter _ fun n _ => measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases hkn : k.1 < n
    · simp only [hkn, ite_true]; fun_prop
    · simp only [hkn, ite_false]; exact measurable_const

private lemma lawMarks_twoWalkOk {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁)
    (N K : ℕ) (v : WalkIdx N → ℤ) :
    lawMarks {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m v} =
      μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ)) := by
  let g : WalkIdx N → Site × ℤ := fun i => (siteFn x₀ x₁ y₀ y₁ N i, v i)
  have hginj : Function.Injective g := by
    intro a b hab
    exact siteFn_injective hx hy N (Prod.mk.inj hab).1
  let Φ : Marks → (WalkIdx N → ℝ) := fun m i => m (g i)
  have hmapΦ : lawMarks.map Φ = Measure.pi (fun _ : WalkIdx N => μE) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj hginj
  let ePairs : (WalkIdx N → ℝ) ≃ᵐ (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) :=
    { toFun := fun u => (fun k => (u (0, k, 0), u (0, k, 1)), fun k => (u (1, k, 0), u (1, k, 1)))
      invFun := fun p i => match i with
        | (0, k, 0) => (p.1 k).1
        | (0, k, 1) => (p.1 k).2
        | (1, k, 0) => (p.2 k).1
        | (1, k, 1) => (p.2 k).2
      left_inv := fun u => by
        funext ⟨s, k, c⟩
        fin_cases s <;> fin_cases c <;> rfl
      right_inv := fun ⟨p1, p2⟩ => by
        ext k <;> rfl
      measurable_toFun :=
        (measurable_pi_lambda _ fun k =>
          (measurable_pi_apply (0, k, 0)).prodMk (measurable_pi_apply (0, k, 1))).prodMk
        (measurable_pi_lambda _ fun k =>
          (measurable_pi_apply (1, k, 0)).prodMk (measurable_pi_apply (1, k, 1)))
      measurable_invFun := by
        rw [measurable_pi_iff]
        rintro ⟨s, k, c⟩
        fin_cases s <;> fin_cases c <;> dsimp only
        · exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)
        · exact measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)
        · exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
        · exact measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd) }
  have hmpPairs : MeasurePreserving ePairs (Measure.pi (fun _ : WalkIdx N => μE))
      ((Measure.pi (fun _ : Fin N => μStep)).prod (Measure.pi (fun _ : Fin N => μStep))) := by
    refine ⟨ePairs.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun S1 S2 hS1 hS2 => ?_
    rw [Measure.map_apply ePairs.measurable (hS1.prod hS2)]
    -- Split WalkIdx N = (Fin N × Fin 2) ⊕ (Fin N × Fin 2)
    let eSumIdx : (Fin N × Fin 2) ⊕ (Fin N × Fin 2) ≃ WalkIdx N :=
      { toFun := Sum.elim (fun p => (0, p.1, p.2)) (fun p => (1, p.1, p.2))
        invFun := fun ⟨s, k, c⟩ => if s = 0 then Sum.inl (k, c) else Sum.inr (k, c)
        left_inv := fun x => by cases x <;> simp
        right_inv := fun ⟨s, k, c⟩ => by fin_cases s <;> simp }
    have hmp1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : WalkIdx N => μE) eSumIdx
    have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin N × Fin 2) ⊕ (Fin N × Fin 2) => μE)
    let eSide : (Fin N × Fin 2 → ℝ) ≃ᵐ (Fin N → ℝ × ℝ) :=
      { toFun := fun u k => (u (k, 0), u (k, 1))
        invFun := fun v p => if p.2 = 0 then (v p.1).1 else (v p.1).2
        left_inv := fun u => by funext ⟨k, c⟩; fin_cases c <;> rfl
        right_inv := fun v => by funext k; ext <;> rfl
        measurable_toFun :=
          measurable_pi_lambda _ fun k =>
            (measurable_pi_apply (k, 0)).prodMk (measurable_pi_apply (k, 1))
        measurable_invFun := by
          rw [measurable_pi_iff]
          rintro ⟨k, c⟩
          fin_cases c <;> dsimp only
          · exact measurable_fst.comp (measurable_pi_apply k)
          · exact measurable_snd.comp (measurable_pi_apply k) }
    have hmpSide : MeasurePreserving eSide (Measure.pi (fun _ : Fin N × Fin 2 => μE))
        (Measure.pi (fun _ : Fin N => μStep)) := by
      refine ⟨eSide.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun t ht => ?_
      rw [Measure.map_apply eSide.measurable (MeasurableSet.univ_pi ht)]
      -- Split Fin N × Fin 2 into Fin N ⊕ Fin N via pi_eq on rectangles
      let eP : (Fin N ⊕ Fin N) ≃ Fin N × Fin 2 :=
        { toFun := Sum.elim (fun k => (k, 0)) (fun k => (k, 1))
          invFun := fun ⟨k, c⟩ => if c = 0 then Sum.inl k else Sum.inr k
          left_inv := fun x => by cases x <;> simp
          right_inv := fun ⟨k, c⟩ => by fin_cases c <;> simp }
      let eSwap : (Fin N → ℝ × ℝ) ≃ᵐ (Fin N → ℝ) × (Fin N → ℝ) :=
        MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
      have hmpSwap := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
        ℝ ℝ (Fin N) (fun _ => μE) (fun _ => μE)
      have hmpP := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N × Fin 2 => μE) eP
      have hmpSP := MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N => μE)
      have hcomp : (eSwap ∘ eSide) ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) eP =
          MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N => ℝ) := by
        ext u k <;> rfl
      have hmapSide : (Measure.pi (fun _ : Fin N × Fin 2 => μE)).map eSide =
          Measure.pi (fun _ : Fin N => μStep) := by
        have h1 : ((Measure.pi (fun _ : Fin N × Fin 2 => μE)).map eSide).map eSwap =
            (Measure.pi (fun _ : Fin N => μStep)).map eSwap := by
          rw [Measure.map_map eSwap.measurable eSide.measurable, ← hmpP.map_eq,
            Measure.map_map (eSwap.measurable.comp eSide.measurable)
              (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eP).measurable,
            hcomp, hmpSP.map_eq, hmpSwap.map_eq]
        exact eSwap.map_measurableEquiv_injective h1
      rw [← Measure.map_apply eSide.measurable (MeasurableSet.univ_pi ht), hmapSide,
        Measure.pi_pi]
    have hcompAll : ePairs ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) eSumIdx =
        Prod.map eSide eSide ∘ MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) := by
      ext u k <;> rfl
    have hmapAll : (Measure.pi (fun _ : WalkIdx N => μE)).map ePairs =
        (Measure.pi (fun _ : Fin N => μStep)).prod (Measure.pi (fun _ : Fin N => μStep)) := by
      rw [← hmp1.map_eq, Measure.map_map ePairs.measurable
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eSumIdx).measurable, hcompAll,
        ← Measure.map_map (hmpSide.measurable.prodMap hmpSide.measurable)
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).measurable,
        hmp2.map_eq, (hmpSide.prod hmpSide).map_eq]
    rw [← Measure.map_apply ePairs.measurable (hS1.prod hS2), hmapAll, Measure.prod_prod]
  let B : Set (Fin N → ℝ × ℝ) :=
    {u | ∀ n ∈ Finset.Icc 1 N, ∑ k : Fin N, (if k.1 < n then stepVal (u k) else 0) ≤ (K : ℝ)}
  have hBm : MeasurableSet B := by
    have h : B = ⋂ n ∈ Finset.Icc 1 N,
        {u : Fin N → ℝ × ℝ | ∑ k : Fin N, (if k.1 < n then stepVal (u k) else 0) ≤ (K : ℝ)} := by
      ext u; simp [B]
    rw [h]
    refine Finset.measurableSet_biInter _ fun n _ => measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases hkn : k.1 < n
    · simp only [hkn, ite_true, stepVal]; fun_prop
    · simp only [hkn, ite_false]; exact measurable_const
  have hB_eq : (Measure.pi (fun _ : Fin N => μStep)) B = μWalk (stayBelow N (K : ℝ)) := by
    let pN : (ℕ → ℝ × ℝ) → (Fin N → ℝ × ℝ) := fun ω k => ω k.1
    have hmp : μWalk.map pN = Measure.pi (fun _ : Fin N => μStep) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (f := fun k : Fin N => k.1) Fin.val_injective
    have hpre : pN ⁻¹' B = stayBelow N (K : ℝ) := by
      ext ω
      simp only [mem_preimage, B, stayBelow, mem_ofPred_eq, pN, walkSum]
      refine forall₂_congr fun n hn => ?_
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < n then stepVal (ω k) else 0),
        ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun k => k < n) = Finset.range n := by
        ext k; simp; omega
      rw [hfilt]
    rw [← hmp, Measure.map_apply (by fun_prop) hBm, hpre]
  have hpre : (ePairs ∘ Φ) ⁻¹' (B ×ˢ B) = {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m v} := by
    ext m
    simp [B, ePairs, Φ, g, twoWalkOk, stepVal]
  rw [← hpre, ← Measure.map_apply (ePairs.measurable.comp (by fun_prop)) (hBm.prod hBm),
    ← Measure.map_map ePairs.measurable (by fun_prop), hmapΦ, hmpPairs.map_eq,
    Measure.prod_prod, hB_eq]

private def idxCond (r : Rings) (z : Site) (fwd : Bool) (u : ℝ) (n : ℕ) : Prop :=
  (∀ k < n, if fwd then ringTimeR r z fwd (k + 1) ≤ u else ringTimeR r z fwd (k + 1) < u) ∧
  ¬ (if fwd then ringTimeR r z fwd (n + 1) ≤ u else ringTimeR r z fwd (n + 1) < u)

private lemma measurableSet_idxCond (z : Site) (fwd : Bool) (u : ℝ) (n : ℕ) :
    MeasurableSet {r : Rings | idxCond r z fwd u n} := by
  have hrt : ∀ m : ℕ, Measurable (fun r : Rings => ringTimeR r z fwd m) := fun m => by
    unfold ringTimeR; fun_prop
  have hsplit : {r : Rings | idxCond r z fwd u n} =
      (⋂ k : Fin n, {r : Rings | if fwd then ringTimeR r z fwd (k.1 + 1) ≤ u else ringTimeR r z fwd (k.1 + 1) < u}) ∩
      ({r : Rings | if fwd then ringTimeR r z fwd (n + 1) ≤ u else ringTimeR r z fwd (n + 1) < u})ᶜ := by
    ext r
    simp only [idxCond, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun k => h1 k.1 k.2, h2⟩, fun ⟨h1, h2⟩ => ⟨fun k hk => h1 ⟨k, hk⟩, h2⟩⟩
  rw [hsplit]
  refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_) (MeasurableSet.compl ?_)
  · cases fwd
    · simpa using measurableSet_lt (hrt (k.1 + 1)) measurable_const
    · simpa using measurableSet_le (hrt (k.1 + 1)) measurable_const
  · cases fwd
    · simpa using measurableSet_lt (hrt (n + 1)) measurable_const
    · simpa using measurableSet_le (hrt (n + 1)) measurable_const

private def goodInterval (x₀ x₁ y₀ y₁ : ℤ) (N K : ℕ) (posSide : Bool) (a b : ℝ) : Set Sample :=
  {input | (eSplit input).2 ∈ goodRings ∧
    ∃ q : ℚ,
      (if posSide then a ≤ (q : ℝ) ∧ (q : ℝ) < b else -b ≤ (q : ℝ) ∧ (q : ℝ) < -a) ∧
      twoWalkOk x₀ x₁ y₀ y₁ N K (eSplit input).1
        (fun i => if posSide then (ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) true (q : ℝ) : ℤ)
          else -(ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) false (-(q : ℝ)) : ℤ))}

private lemma measurableSet_goodInterval (x₀ x₁ y₀ y₁ : ℤ) (N K : ℕ) (posSide : Bool) (a b : ℝ) :
    MeasurableSet (goodInterval x₀ x₁ y₀ y₁ N K posSide a b) := by
  have heq : goodInterval x₀ x₁ y₀ y₁ N K posSide a b =
      eSplit ⁻¹' (⋃ q : ℚ, ⋃ (_ : if posSide then a ≤ (q : ℝ) ∧ (q : ℝ) < b else -b ≤ (q : ℝ) ∧ (q : ℝ) < -a),
        ⋃ v : WalkIdx N → ℕ,
          {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m (fun i => if posSide then (v i : ℤ) else -(v i : ℤ))} ×ˢ
          (goodRings ∩ ⋂ i : WalkIdx N,
            {r : Rings | idxCond r (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then (q : ℝ) else -(q : ℝ)) (v i)})) := by
    ext input
    simp only [goodInterval, mem_ofPred_eq, mem_preimage, mem_iUnion, mem_prod, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hr, q, hq, hok⟩
      refine ⟨q, hq, fun i => ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide
        (if posSide then (q : ℝ) else -(q : ℝ)), ?_, hr, ?_⟩
      · cases posSide <;> simpa using hok
      · intro i
        exact (ringCountR_eq_iff hr (siteFn x₀ x₁ y₀ y₁ N i) posSide _ _).mp rfl
    · rintro ⟨q, hq, v, hok, hr, hidx⟩
      refine ⟨hr, q, hq, ?_⟩
      have hv : ∀ i, ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide
          (if posSide then (q : ℝ) else -(q : ℝ)) = v i := fun i =>
        (ringCountR_eq_iff hr (siteFn x₀ x₁ y₀ y₁ N i) posSide _ _).mpr (hidx i)
      cases posSide
      · simp only [Bool.false_eq_true, ite_false] at hv hok ⊢
        simpa only [hv] using hok
      · simp only [ite_true] at hv hok ⊢
        simpa only [hv] using hok
  rw [heq]
  refine (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun v => ?_).preimage eSplit.measurable
  refine (measurableSet_twoWalkOk _ _ _ _ _ _ _).prod ?_
  exact measurableSet_goodRings.inter (MeasurableSet.iInter fun i => measurableSet_idxCond _ _ _ _)

private lemma monotone_vec_card_le' {ι : Type*} [Fintype ι] {T : Type*} [LinearOrder T]
    (f : T → ι → ℕ) (hmono : ∀ i : ι, Monotone (fun t => f t i))
    (lo hi : ι → ℕ) (hlo : ∀ t i, lo i ≤ f t i) (hhi : ∀ t i, f t i ≤ hi i)
    (hlohi : ∀ i, lo i ≤ hi i) :
    (Set.range f).Finite ∧ (Set.range f).ncard ≤ 1 + ∑ i : ι, (hi i - lo i) := by
  let S : Set ℕ := (Finset.Icc (∑ i : ι, lo i) (∑ i : ι, hi i) : Set ℕ)
  let sumFn : (ι → ℕ) → ℕ := fun v => ∑ i : ι, v i
  have hinj : Set.InjOn sumFn (Set.range f) := by
    rintro _ ⟨t1, rfl⟩ _ ⟨t2, rfl⟩ hsum
    rcases le_total t1 t2 with hle | hle
    · funext i
      by_contra hne
      have hlt : f t1 i < f t2 i := lt_of_le_of_ne (hmono i hle) hne
      have hslt : ∑ j : ι, f t1 j < ∑ j : ι, f t2 j :=
        Finset.sum_lt_sum (fun j _ => hmono j hle) ⟨i, Finset.mem_univ i, hlt⟩
      exact hslt.ne hsum
    · funext i
      by_contra hne
      have hlt : f t2 i < f t1 i := lt_of_le_of_ne (hmono i hle) (Ne.symm hne)
      have hslt : ∑ j : ι, f t2 j < ∑ j : ι, f t1 j :=
        Finset.sum_lt_sum (fun j _ => hmono j hle) ⟨i, Finset.mem_univ i, hlt⟩
      exact hslt.ne hsum.symm
  have hmaps : Set.MapsTo sumFn (Set.range f) S := by
    rintro _ ⟨t, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Finset.sum_le_sum fun i _ => hlo t i, Finset.sum_le_sum fun i _ => hhi t i⟩)
  have hSfin : S.Finite := Finset.finite_toSet _
  have hfin : (Set.range f).Finite :=
    Set.Finite.of_finite_image (hSfin.subset hmaps.image_subset) hinj
  have hcard : (Set.range f).ncard ≤ S.ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard hmaps.image_subset hSfin
  refine ⟨hfin, le_trans hcard ?_⟩
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  have hsub_eq : ∑ i : ι, (hi i - lo i) + ∑ i : ι, lo i = ∑ i : ι, hi i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hlohi i)
  omega

private lemma measure_goodInterval_le {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁)
    (N K : ℕ) (posSide : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    law (goodInterval x₀ x₁ y₀ y₁ N K posSide a b) ≤
      (1 + ((4 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b - a)) *
        (μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ))) := by
  let E : Set (Marks × Rings) := eSplit.symm ⁻¹' goodInterval x₀ x₁ y₀ y₁ N K posSide a b
  have hEm : MeasurableSet E :=
    (measurableSet_goodInterval x₀ x₁ y₀ y₁ N K posSide a b).preimage eSplit.symm.measurable
  have hlaw : law (goodInterval x₀ x₁ y₀ y₁ N K posSide a b) = (lawMarks.prod lawRings) E := by
    rw [← map_eSplit_symm, Measure.map_apply eSplit.symm.measurable
      (measurableSet_goodInterval x₀ x₁ y₀ y₁ N K posSide a b)]
  rw [hlaw, Measure.prod_apply_symm hEm]
  let p2 : ℝ≥0∞ := μWalk (stayBelow N (K : ℝ)) * μWalk (stayBelow N (K : ℝ))
  have hslice : ∀ r : Rings, lawMarks ((fun m => (m, r)) ⁻¹' E) ≤
      (1 + ∑ i : WalkIdx N, ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
        ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) * p2 := by
    intro r
    by_cases hr : r ∈ goodRings
    · let T := {u : ℝ // a ≤ u ∧ u ≤ b}
      let f : T → WalkIdx N → ℕ := fun u i => ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide u.1
      have hmono : ∀ i : WalkIdx N, Monotone (fun u : T => f u i) := fun i u1 u2 hu =>
        ringCountR_mono hr (siteFn x₀ x₁ y₀ y₁ N i) posSide hu
      have hlo : ∀ (u : T) (i : WalkIdx N),
          ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a ≤ f u i := fun u i =>
        ringCountR_mono hr (siteFn x₀ x₁ y₀ y₁ N i) posSide u.2.1
      have hhi : ∀ (u : T) (i : WalkIdx N),
          f u i ≤ ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b := fun u i =>
        ringCountR_mono hr (siteFn x₀ x₁ y₀ y₁ N i) posSide u.2.2
      have hlohi : ∀ i : WalkIdx N,
          ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a ≤
          ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b := fun i =>
        ringCountR_mono hr (siteFn x₀ x₁ y₀ y₁ N i) posSide hab
      obtain ⟨hVfin, hVcard⟩ := monotone_vec_card_le' f hmono _ _ hlo hhi hlohi
      have hsub : (fun m => (m, r)) ⁻¹' E ⊆
          ⋃ v ∈ hVfin.toFinset, {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m
            (fun i => if posSide then (v i : ℤ) else -(v i : ℤ))} := by
        intro m hm
        simp only [mem_preimage, E, goodInterval, mem_ofPred_eq, MeasurableEquiv.apply_symm_apply] at hm
        rcases hm with ⟨_, q, hq, hok⟩
        have hu_mem : (if posSide then (q : ℝ) else -(q : ℝ)) ∈ Set.Icc a b := by
          cases posSide <;> simp at hq ⊢ <;> constructor <;> linarith
        let u : T := ⟨if posSide then (q : ℝ) else -(q : ℝ), hu_mem.1, hu_mem.2⟩
        refine mem_biUnion (hVfin.mem_toFinset.mpr ⟨u, rfl⟩) ?_
        cases posSide <;> simpa [u, f] using hok
      calc lawMarks ((fun m => (m, r)) ⁻¹' E)
          ≤ lawMarks (⋃ v ∈ hVfin.toFinset, {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m
              (fun i => if posSide then (v i : ℤ) else -(v i : ℤ))}) := measure_mono hsub
        _ ≤ ∑ v ∈ hVfin.toFinset, lawMarks {m : Marks | twoWalkOk x₀ x₁ y₀ y₁ N K m
              (fun i => if posSide then (v i : ℤ) else -(v i : ℤ))} := measure_biUnion_finset_le _ _
        _ = ∑ _v ∈ hVfin.toFinset, p2 := Finset.sum_congr rfl fun v _ => lawMarks_twoWalkOk hx hy N K _
        _ = (hVfin.toFinset.card : ℝ≥0∞) * p2 := by simp
        _ ≤ (1 + ∑ i : WalkIdx N, ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
              ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) * p2 := by
            refine mul_le_mul' ?_ le_rfl
            rw [← Set.ncard_eq_toFinset_card _ hVfin]
            exact_mod_cast hVcard
    · have hempty : (fun m => (m, r)) ⁻¹' E = ∅ := by
        ext m
        simp only [mem_preimage, E, goodInterval, mem_ofPred_eq, MeasurableEquiv.apply_symm_apply,
          mem_empty_iff_false, iff_false, not_and]
        intro h; exact (hr h).elim
      rw [hempty, measure_empty]
      exact bot_le
  calc ∫⁻ r, lawMarks ((fun m => (m, r)) ⁻¹' E) ∂lawRings
      ≤ ∫⁻ r, (1 + ∑ i : WalkIdx N, ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
          ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) * p2 ∂lawRings :=
        lintegral_mono hslice
    _ = (∫⁻ r, (1 + ∑ i : WalkIdx N, ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
          ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) ∂lawRings) * p2 :=
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    _ = (1 + ∑ i : WalkIdx N, ENNReal.ofReal (b - a)) * p2 := by
        congr 1
        have hms : ∀ i : WalkIdx N, AEMeasurable
            (fun r : Rings => ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
              ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) lawRings := by
          intro i
          have hm_u : ∀ u : ℝ, AEMeasurable (fun r : Rings =>
              (ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide u : ℝ≥0∞)) lawRings := fun u => by
            have hmp : MeasurePreserving (fun r : Rings => fun j : ℕ =>
                r (siteFn x₀ x₁ y₀ y₁ N i, (posSide, j))) lawRings μSeq :=
              ⟨by fun_prop, ringSeq_map _ _⟩
            have hm1 := aemeasurable_ringCountSeq posSide u
            rw [← hmp.map_eq] at hm1
            exact hm1.comp_measurable hmp.measurable
          have hfn : (fun r : Rings => ((ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b -
              ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℕ) : ℝ≥0∞)) =
              (fun r => (ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide b : ℝ≥0∞) -
                (ringCountR r (siteFn x₀ x₁ y₀ y₁ N i) posSide a : ℝ≥0∞)) := by
            ext r; exact ENNReal.natCast_sub _ _
          rw [hfn]
          exact (hm_u b).sub (hm_u a)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum' _ fun i _ => hms i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => lintegral_ringCountR_sub _ posSide ha hab
    _ = (1 + ((4 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b - a)) * p2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1; congr 1; congr 1
        exact_mod_cast (show 2 * (N * 2) = 4 * N by ring)

/-! ### Section 7: Hausdorff dimension zero for bounded two-sided walk times -/

private def walkTimeSet (x₀ x₁ y₀ y₁ : ℤ) (M K : ℕ) (posSide : Bool) (input : Sample) : Set ℝ :=
  {t : ℝ | (if posSide then 0 ≤ t ∧ t < (M : ℝ) else -(M : ℝ) ≤ t ∧ t < 0) ∧
    ∀ N : ℕ, 1 ≤ N →
      (∑ r ∈ Finset.range N, (weights input t (x₁ + 1 + (r : ℤ), y₀) -
        weights input t (x₁ + 1 + (r : ℤ), y₁)) ≤ (K : ℝ)) ∧
      (∑ r ∈ Finset.range N, (weights input t (x₀ - 1 - (r : ℤ), y₁) -
        weights input t (x₀ - 1 - (r : ℤ), y₀)) ≤ (K : ℝ))}

private lemma ediam_Ico_le (a b : ℝ) :
    Metric.ediam (Ico a b) ≤ ENNReal.ofReal (b - a) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma walkTimeSet_covered {x₀ x₁ y₀ y₁ : ℤ} {M K : ℕ} {posSide : Bool}
    {input : Sample} (hr : (eSplit input).2 ∈ goodRings) (N : ℕ) (hN : 1 ≤ N) :
    walkTimeSet x₀ x₁ y₀ y₁ M K posSide input ⊆
      ⋃ j : Fin (M * (N + 1)),
        if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
            ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
        then (if posSide then Ico ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
              else Ico (-(((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) (-((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ))))
        else ∅ := by
  intro t ht
  rcases ht with ⟨htRange, hwalk⟩
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  let u : ℝ := if posSide then t else -t
  have hu0 : 0 ≤ u := by
    cases posSide <;> simp [u] at htRange ⊢ <;> linarith
  have huM : u ≤ (M : ℝ) := by
    cases posSide <;> simp [u] at htRange ⊢ <;> linarith
  have hj_lt : ∃ j : Fin (M * (N + 1)),
      (if posSide then (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t ∧ t < ((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
       else -(((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ t ∧ t < -((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ))) := by
    cases posSide
    · simp only [Bool.false_eq_true, ite_false] at htRange ⊢
      let jNat : ℕ := ⌈(-t) * ((N + 1 : ℕ) : ℝ)⌉₊ - 1
      have hpos_prod : 0 < (-t) * ((N + 1 : ℕ) : ℝ) := mul_pos (by linarith) hNpos
      have hceil_pos : 1 ≤ ⌈(-t) * ((N + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr hpos_prod
      have hceil_le : ⌈(-t) * ((N + 1 : ℕ) : ℝ)⌉₊ ≤ M * (N + 1) := by
        rw [Nat.ceil_le]
        have : (-t) * ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) * ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hNpos.le
        exact_mod_cast this
      have hjlt : jNat < M * (N + 1) := by omega
      refine ⟨⟨jNat, hjlt⟩, ?_, ?_⟩
      · have h1 : (-t) * ((N + 1 : ℕ) : ℝ) ≤ ((jNat + 1 : ℕ) : ℝ) := by
          have : jNat + 1 = ⌈(-t) * ((N + 1 : ℕ) : ℝ)⌉₊ := by omega
          rw [this]; exact Nat.le_ceil _
        have h2 := (le_div_iff₀ hNpos).mpr h1
        linarith
      · have h1 : (jNat : ℝ) < (-t) * ((N + 1 : ℕ) : ℝ) := by
          have : jNat < ⌈(-t) * ((N + 1 : ℕ) : ℝ)⌉₊ := by omega
          exact (Nat.lt_ceil).mp this
        have h2 := (div_lt_iff₀ hNpos).mpr h1
        linarith
    · simp only [ite_true] at htRange ⊢
      let jNat : ℕ := ⌊t * ((N + 1 : ℕ) : ℝ)⌋₊
      have hjlt : jNat < M * (N + 1) := by
        have hprod : t * ((N + 1 : ℕ) : ℝ) < ((M * (N + 1) : ℕ) : ℝ) := by
          have hmcast : ((M * (N + 1) : ℕ) : ℝ) = (M : ℝ) * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hmcast]
          exact mul_lt_mul_of_pos_right htRange.2 hNpos
        exact (Nat.floor_lt (mul_nonneg htRange.1 hNpos.le)).mpr hprod
      refine ⟨⟨jNat, hjlt⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hNpos).mpr (Nat.floor_le (mul_nonneg htRange.1 hNpos.le))
      · have hlt : t * ((N + 1 : ℕ) : ℝ) < ((jNat + 1 : ℕ) : ℝ) := by
          conv_rhs => rw [Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (t * ((N + 1 : ℕ) : ℝ))
        exact (lt_div_iff₀ hNpos).mpr hlt
  rcases hj_lt with ⟨j, hj⟩
  let a : ℝ := (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hgood : input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide a b := by
    refine ⟨hr, ?_⟩
    -- Pick a rational strictly to the right of t inside the same interval with identical ring counts
    have hconst : ∃ ε : ℝ, 0 < ε ∧ ∀ t' : ℝ, t ≤ t' → t' < t + ε →
        ∀ i : WalkIdx N,
          ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then t' else -t') =
          ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then t else -t) := by
      have hsingle : ∀ i : WalkIdx N, ∃ ε : ℝ, 0 < ε ∧ ∀ t' : ℝ, t ≤ t' → t' < t + ε →
          ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then t' else -t') =
          ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then t else -t) := by
        intro i
        cases posSide
        · simp only [Bool.false_eq_true, ite_false] at htRange ⊢
          obtain ⟨ε, hε, hεSpec⟩ :=
            ringCountR_left_const_false hr (siteFn x₀ x₁ y₀ y₁ N i) (neg_pos.mpr htRange.2)
          exact ⟨ε, hε, fun t' h1 h2 => hεSpec (-t') (by linarith) (by linarith)⟩
        · simp only [ite_true]
          exact ringCountR_right_const_true hr (siteFn x₀ x₁ y₀ y₁ N i) t
      choose ε hε_pos hε_spec using hsingle
      let S : Finset (WalkIdx N) := Finset.univ
      have hSne : S.Nonempty := ⟨(0, ⟨0, hN⟩, 0), Finset.mem_univ _⟩
      let ε₀ := S.inf' hSne ε
      have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hSne).mpr fun i _ => hε_pos i
      refine ⟨ε₀, hε₀_pos, fun t' h1 h2 i => hε_spec i t' h1 (lt_of_lt_of_le h2 ?_)⟩
      linarith [Finset.inf'_le ε (Finset.mem_univ i)]
    rcases hconst with ⟨ε, hε_pos, hε_spec⟩
    have hhi : t < (if posSide then b else -a) := by
      cases posSide <;> simpa [a, b] using hj.2
    obtain ⟨q, hqt, hqhi⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hε_pos) hhi)
    have hq_range : if posSide then a ≤ (q : ℝ) ∧ (q : ℝ) < b else -b ≤ (q : ℝ) ∧ (q : ℝ) < -a := by
      cases posSide <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hj hqhi ⊢
      · exact ⟨le_trans hj.1 hqt.le, lt_of_lt_of_le hqhi (min_le_right _ _)⟩
      · exact ⟨le_trans hj.1 hqt.le, lt_of_lt_of_le hqhi (min_le_right _ _)⟩
    refine ⟨q, hq_range, ?_⟩
    have hrc_eq : ∀ i : WalkIdx N,
        ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then (q : ℝ) else -(q : ℝ)) =
        ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) posSide (if posSide then t else -t) :=
      hε_spec (q : ℝ) hqt.le (lt_of_lt_of_le hqhi (min_le_left _ _))
    have hwt : ∀ i : WalkIdx N,
        (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N i,
          if posSide then (ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) true (q : ℝ) : ℤ)
          else -(ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) false (-(q : ℝ)) : ℤ)) =
        weights input t (siteFn x₀ x₁ y₀ y₁ N i) := by
      intro i
      cases posSide
      · simp only [Bool.false_eq_true, ite_false] at htRange hrc_eq ⊢
        rw [hrc_eq i]
        unfold weights
        rw [if_neg (not_le.mpr htRange.2), ringCount_eq_ringCountR, eSplit_apply_fst]
      · simp only [ite_true] at htRange hrc_eq ⊢
        rw [hrc_eq i]
        unfold weights
        rw [if_pos htRange.1, ringCount_eq_ringCountR, eSplit_apply_fst]
    let vIdx : WalkIdx N → ℤ := fun i =>
      if posSide then (ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) true (q : ℝ) : ℤ)
      else -(ringCountR (eSplit input).2 (siteFn x₀ x₁ y₀ y₁ N i) false (-(q : ℝ)) : ℤ)
    unfold twoWalkOk
    constructor
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hconv : (∑ k : Fin N, if k.1 < n then
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 0), vIdx (0, k, 0)) -
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 1), vIdx (0, k, 1)) else 0) =
          ∑ r ∈ Finset.range n, (weights input t (x₁ + 1 + (r : ℤ), y₀) -
            weights input t (x₁ + 1 + (r : ℤ), y₁)) := by
        have h1 : ∀ k : Fin N,
            (if k.1 < n then
              (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 0), vIdx (0, k, 0)) -
              (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 1), vIdx (0, k, 1)) else 0) =
            if k.1 < n then
              weights input t (x₁ + 1 + (k.1 : ℤ), y₀) - weights input t (x₁ + 1 + (k.1 : ℤ), y₁)
            else 0 := fun k => by
          dsimp only [vIdx]
          rw [hwt (0, k, 0), hwt (0, k, 1)]; rfl
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun r => if r < n then
            weights input t (x₁ + 1 + (r : ℤ), y₀) - weights input t (x₁ + 1 + (r : ℤ), y₁) else 0),
          ← Finset.sum_filter]
        have hfilt : (Finset.range N).filter (fun r => r < n) = Finset.range n := by
          ext r; simp; omega
        rw [hfilt]
      change (∑ k : Fin N, if k.1 < n then
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 0), vIdx (0, k, 0)) -
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (0, k, 1), vIdx (0, k, 1)) else 0) ≤ (K : ℝ)
      rw [hconv]
      exact (hwalk n hn1).1
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hconv : (∑ k : Fin N, if k.1 < n then
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 0), vIdx (1, k, 0)) -
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 1), vIdx (1, k, 1)) else 0) =
          ∑ r ∈ Finset.range n, (weights input t (x₀ - 1 - (r : ℤ), y₁) -
            weights input t (x₀ - 1 - (r : ℤ), y₀)) := by
        have h1 : ∀ k : Fin N,
            (if k.1 < n then
              (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 0), vIdx (1, k, 0)) -
              (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 1), vIdx (1, k, 1)) else 0) =
            if k.1 < n then
              weights input t (x₀ - 1 - (k.1 : ℤ), y₁) - weights input t (x₀ - 1 - (k.1 : ℤ), y₀)
            else 0 := fun k => by
          dsimp only [vIdx]
          rw [hwt (1, k, 0), hwt (1, k, 1)]; rfl
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun r => if r < n then
            weights input t (x₀ - 1 - (r : ℤ), y₁) - weights input t (x₀ - 1 - (r : ℤ), y₀) else 0),
          ← Finset.sum_filter]
        have hfilt : (Finset.range N).filter (fun r => r < n) = Finset.range n := by
          ext r; simp; omega
        rw [hfilt]
      change (∑ k : Fin N, if k.1 < n then
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 0), vIdx (1, k, 0)) -
          (eSplit input).1 (siteFn x₀ x₁ y₀ y₁ N (1, k, 1), vIdx (1, k, 1)) else 0) ≤ (K : ℝ)
      rw [hconv]
      exact (hwalk n hn1).2
  refine mem_iUnion.mpr ⟨j, ?_⟩
  rw [if_pos hgood]
  cases posSide <;> simpa [a, b] using hj

private lemma ae_hausdorffMeasure_walkTimeSet_zero {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁)
    (M K : ℕ) (posSide : Bool) {d : ℝ≥0} (hd : 0 < d) :
    ∀ᵐ input ∂law, μH[(d : ℝ)] (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) = 0 := by
  let F : ℕ → Sample → ℝ≥0∞ := fun N input =>
    ∑ j : Fin (M * (N + 1)),
      if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
          ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      then ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) else 0
  have hFmeas : ∀ N : ℕ, Measurable (F N) := by
    intro N
    refine Finset.measurable_sum _ fun j _ => ?_
    exact Measurable.ite (measurableSet_goodInterval _ _ _ _ _ _ _ _ _) measurable_const measurable_const
  have hFint : ∀ N : ℕ, ∫⁻ input, F N input ∂law ≤
      ((5 * M : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) *
        ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) := by
    intro N
    unfold F
    rw [lintegral_finsetSum (f := fun (j : Fin (M * (N + 1))) (input : Sample) =>
      if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
          ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      then ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) else 0) _ fun j _ =>
      Measurable.ite (measurableSet_goodInterval _ _ _ _ _ _ _ _ _) measurable_const measurable_const]
    have hterm : ∀ j : Fin (M * (N + 1)),
        ∫⁻ input,
          (if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
              ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
           then ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) else 0) ∂law ≤
        (((5 : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞)) *
          ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) := by
      intro j
      let a : ℝ := (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)
      let b : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
      have ha : 0 ≤ a := by positivity
      have hba : b - a = 1 / ((N + 1 : ℕ) : ℝ) := by
        simp only [a, b, Nat.cast_add, Nat.cast_one]
        ring
      have hab : a ≤ b := by linarith [show (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) by positivity]
      have hint_ite : ∫⁻ input,
          (if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide a b
           then ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) else 0) ∂law =
          ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) *
            law (goodInterval x₀ x₁ y₀ y₁ N K posSide a b) := by
        have hfn : (fun input => if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide a b
              then ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) else 0) =
            Set.indicator (goodInterval x₀ x₁ y₀ y₁ N K posSide a b)
              (fun _ => ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ)) := by
          ext input; by_cases h : input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide a b <;> simp [h]
        rw [hfn, lintegral_indicator (measurableSet_goodInterval _ _ _ _ _ _ _ _ _),
          lintegral_const, Measure.restrict_apply_univ]
      rw [hint_ite, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      have hm1 := measure_goodInterval_le hx hy N K posSide ha hab
      rw [hba] at hm1
      have h5 : 1 + ((4 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((N + 1 : ℕ) : ℝ)) ≤ (5 : ℕ) := by
        have hle1 : ((4 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((N + 1 : ℕ) : ℝ)) ≤ 4 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          push_cast; linarith
        calc 1 + ((4 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((N + 1 : ℕ) : ℝ))
            ≤ 1 + 4 := add_le_add le_rfl hle1
          _ = ((5 : ℕ) : ℝ≥0∞) := by norm_num
      have hsq := stayBelow_const_sq_le N K
      calc law (goodInterval x₀ x₁ y₀ y₁ N K posSide a b)
          ≤ ((5 : ℕ) : ℝ≥0∞) * (((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞)) :=
            le_trans hm1 (mul_le_mul' h5 hsq)
        _ = ((5 : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞) := by
            simp only [div_eq_mul_inv, mul_assoc]
    calc ∑ j : Fin (M * (N + 1)), _
        ≤ ∑ _j : Fin (M * (N + 1)),
            (((5 : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞)) *
              ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = ((M * (N + 1) : ℕ) : ℝ≥0∞) *
            ((((5 : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N + 1 : ℕ) : ℝ≥0∞)) *
              ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ)) := by simp
      _ = ((5 * M : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) *
            ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ) := by
          have hN0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
          have hNt : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          push_cast
          calc ((M : ℝ≥0∞) * ((N : ℝ≥0∞) + 1)) *
                ((5 * ((walkConst K)⁻¹ * (walkConst K)⁻¹) / ((N : ℝ≥0∞) + 1)) *
                  ((1 : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) ^ (d : ℝ))
              = (M : ℝ≥0∞) * (5 * ((walkConst K)⁻¹ * (walkConst K)⁻¹)) *
                (((N : ℝ≥0∞) + 1) * ((N : ℝ≥0∞) + 1)⁻¹) *
                ((1 : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) ^ (d : ℝ) := by
                  rw [div_eq_mul_inv]; ring
            _ = (5 * (M : ℝ≥0∞)) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) *
                ((1 : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) ^ (d : ℝ) := by
                  rw [ENNReal.mul_inv_cancel (by exact_mod_cast hN0) (by exact_mod_cast hNt),
                    mul_one]
                  ring
  have htend0 : Tendsto (fun N : ℕ => ∫⁻ input, F N input ∂law) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hFint
    have hpow : Tendsto (fun N : ℕ => ((1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ^ (d : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
          ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (⊤ : ℝ≥0∞)⁻¹) :=
          tendsto_inv_iff.mpr h1
        simpa [one_div] using h2
      have hcont : Tendsto (fun x : ℝ≥0∞ => x ^ (d : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ≥0∞) ^ (d : ℝ))) :=
        (ENNReal.continuous_rpow_const (y := (d : ℝ))).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hd)] at hcont
      exact hcont.comp hinv
    have hCne : ((5 * M : ℕ) : ℝ≥0∞) * ((walkConst K)⁻¹ * (walkConst K)⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (walkConst_ne_zero K))
          (ENNReal.inv_ne_top.mpr (walkConst_ne_zero K)))
    simpa using ENNReal.Tendsto.const_mul hpow (Or.inr hCne)
  have hfatou : ∫⁻ input, liminf (fun N => F N input) atTop ∂law = 0 := by
    have hle : ∫⁻ input, liminf (fun N => F N input) atTop ∂law ≤
        liminf (fun N => ∫⁻ input, F N input ∂law) atTop := lintegral_liminf_le hFmeas
    rw [htend0.liminf_eq] at hle
    exact le_antisymm hle bot_le
  have hae_liminf : ∀ᵐ input ∂law, liminf (fun N => F N input) atTop = 0 := by
    have hmeas_liminf : Measurable (fun input => liminf (fun N => F N input) atTop) :=
      Measurable.liminf hFmeas
    exact (lintegral_eq_zero_iff hmeas_liminf).mp hfatou
  have hae_rings : ∀ᵐ input ∂law, (eSplit input).2 ∈ goodRings := by
    have hmp : MeasurePreserving (fun input => (eSplit input).2) law lawRings :=
      MeasureTheory.measurePreserving_snd.comp measurePreserving_eSplit
    exact hmp.quasiMeasurePreserving.ae ae_goodRings
  filter_upwards [hae_liminf, hae_rings] with input hlim hr
  have hmu_le : μH[(d : ℝ)] (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) ≤
      liminf (fun N => F N input) atTop := by
    let r : ℕ → ℝ≥0∞ := fun N => (1 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (⊤ : ℝ≥0∞)⁻¹) :=
        tendsto_inv_iff.mpr h1
      simpa [r, one_div] using h2
    let t : ∀ N : ℕ, Fin (M * (N + 1)) → Set ℝ := fun N j =>
      if input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
          ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      then (if posSide then Ico ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
            else Ico (-(((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) (-((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ))))
      else ∅
    have hdiam : ∀ N : ℕ, ∀ j : Fin (M * (N + 1)), Metric.ediam (t N j) ≤ r N := by
      intro N j
      dsimp only [t, r]
      split_ifs with hgood hpos
      · have hba : ((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ) =
            1 / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
        have hle := ediam_Ico_le ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
        rw [hba, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hle
        exact hle
      · have hba : -((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) - (-(((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) =
            1 / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
        have hle := ediam_Ico_le (-(((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)))
          (-((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)))
        rw [hba, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hle
        exact hle
      · simp
    have hcov : ∀ᶠ N in atTop, walkTimeSet x₀ x₁ y₀ y₁ M K posSide input ⊆ ⋃ j, t N j := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact walkTimeSet_covered hr N hN
    have h1 := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input)
      r hr_tend t (Eventually.of_forall hdiam) hcov
    refine le_trans h1 (liminf_le_liminf ?_ (by isBoundedDefault))
    refine Eventually.of_forall fun N => Finset.sum_le_sum fun j _ => ?_
    dsimp only [t, F]
    by_cases hgood : input ∈ goodInterval x₀ x₁ y₀ y₁ N K posSide
        ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
    · rw [if_pos hgood, if_pos hgood]
      have hdle := hdiam N j
      simp only [t, if_pos hgood] at hdle
      exact ENNReal.rpow_le_rpow hdle (NNReal.coe_nonneg d)
    · rw [if_neg hgood, if_neg hgood, Metric.ediam_empty,
        ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hd)]
  rw [hlim] at hmu_le
  exact le_antisymm hmu_le bot_le

private lemma ae_dimH_walkTimeSet_zero {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁)
    (M K : ℕ) (posSide : Bool) :
    ∀ᵐ input ∂law, dimH (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) = 0 := by
  let dr : ℕ → ℝ≥0 := fun r => (1 : ℝ≥0) / ((r + 1 : ℕ) : ℝ≥0)
  have hdr_pos : ∀ r : ℕ, (0 : ℝ≥0) < dr r := fun r =>
    div_pos (zero_lt_one : (0 : ℝ≥0) < 1) (Nat.cast_pos.mpr (Nat.succ_pos r))
  have hall : ∀ r : ℕ, ∀ᵐ input ∂law,
      μH[(dr r : ℝ)] (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) = 0 :=
    fun r => ae_hausdorffMeasure_walkTimeSet_zero hx hy M K posSide (d := dr r) (hdr_pos r)
  filter_upwards [ae_all_iff.mpr hall] with input hinput
  refine le_antisymm ?_ bot_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  by_cases hεtop : ε = ⊤
  · rw [hεtop]; exact le_top
  · obtain ⟨r, hr⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hεtop)
    have hdim : dimH (walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) ≤ (dr r : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top (by rw [hinput r]; exact ENNReal.zero_ne_top)
    refine le_trans hdim ?_
    rw [← ENNReal.ofReal_toReal hεtop]
    have hcoe : (dr r : ℝ≥0∞) = ENNReal.ofReal (1 / ((r : ℝ) + 1)) := by
      dsimp only [dr]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      simp
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal hr.le

/-! ### Section 8: Strip-confined bigeodesics and Prod.swap symmetry -/

private lemma path_shift_right {path : ℤ → Site}
    (hstep : ∀ j, Step (path j) (path (j + 1))) {j₁ : ℤ}
    (hconst : ∀ j, j₁ ≤ j → (path j).2 = (path j₁).2) (n : ℕ) :
    path (j₁ + (n : ℤ)) = ((path j₁).1 + (n : ℤ), (path j₁).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep (j₁ + (n : ℤ))
    have h2 : (path (j₁ + (n : ℤ) + 1)).2 = (path j₁).2 := hconst _ (by omega)
    have hidx : j₁ + ((n + 1 : ℕ) : ℤ) = j₁ + (n : ℤ) + 1 := by omega
    rw [hidx]
    rcases h1 with hr | hu
    · rw [hr, ih]; ext
      · simp; omega
      · simp
    · rw [hu, ih] at h2; simp at h2

private lemma path_shift_left {path : ℤ → Site}
    (hstep : ∀ j, Step (path j) (path (j + 1))) {j₀ : ℤ}
    (hconst : ∀ j, j ≤ j₀ → (path j).2 = (path j₀).2) (n : ℕ) :
    path (j₀ - (n : ℤ)) = ((path j₀).1 - (n : ℤ), (path j₀).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : j₀ - ((n + 1 : ℕ) : ℤ) + 1 = j₀ - (n : ℤ) := by omega
    have h1 := hstep (j₀ - ((n + 1 : ℕ) : ℤ))
    rw [hidx, ih] at h1
    have h2 : (path (j₀ - ((n + 1 : ℕ) : ℤ))).2 = (path j₀).2 := hconst _ (by omega)
    rcases h1 with hr | hu
    · have hx : (path (j₀ - ((n + 1 : ℕ) : ℤ))).1 + 1 = (path j₀).1 - (n : ℤ) := by
        have := congrArg Prod.fst hr; simpa using this.symm
      ext
      · omega
      · exact h2
    · have hy : (path (j₀ - ((n + 1 : ℕ) : ℤ))).2 + 1 = (path j₀).2 := by
        have := congrArg Prod.snd hu; simpa using this.symm
      omega

private lemma path_coord_sum {path : ℤ → Site}
    (hstep : ∀ j, Step (path j) (path (j + 1))) (j : ℤ) (n : ℕ) :
    ((path (j + (n : ℤ))).1 - (path j).1) + ((path (j + (n : ℤ))).2 - (path j).2) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 := by omega
    rw [hidx]
    rcases hstep (j + (n : ℤ)) with hr | hu
    · rw [hr]; simp; omega
    · rw [hu]; simp; omega

private lemma horiz_bigeodesic_mem_walkTimeSet {input : Sample}
    (hpos : ∀ z : Site, ∀ idx : ℤ, 0 < input (z, Sum.inl idx))
    {t : ℝ} {path : ℤ → Site}
    (hbg : NontrivialBigeodesic (weights input t) path)
    (hfin : (Set.range (fun j : ℤ => (path j).2)).Finite) :
    ∃ x₀ x₁ y₀ y₁ : ℤ, ∃ M K : ℕ, ∃ posSide : Bool,
      x₀ ≤ x₁ ∧ y₀ < y₁ ∧
      (t = (M : ℝ) ∨ t ∈ walkTimeSet x₀ x₁ y₀ y₁ M K posSide input) := by
  rcases hbg with ⟨hstep, _, ⟨jv, hjv⟩, hgeo⟩
  have hwt_pos : ∀ z : Site, 0 < weights input t z := fun z => by
    unfold weights; exact hpos z _
  have hmono_y : Monotone (fun j : ℤ => (path j).2) := monotone_snd_of_step hstep
  have hmono_x : Monotone (fun j : ℤ => (path j).1) := monotone_fst_of_step hstep
  have hne : (Set.range (fun j : ℤ => (path j).2)).Nonempty := ⟨(path 0).2, 0, rfl⟩
  let y₀ := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  let y₁ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hy0_mem : y₀ ∈ Set.range (fun j : ℤ => (path j).2) :=
    hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hy1_mem : y₁ ∈ Set.range (fun j : ℤ => (path j).2) :=
    hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨j₀, hj₀⟩ := hy0_mem
  obtain ⟨j₁, hj₁⟩ := hy1_mem
  dsimp only at hj₀ hj₁
  have hy_le : ∀ j : ℤ, y₀ ≤ (path j).2 ∧ (path j).2 ≤ y₁ := fun j =>
    ⟨Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨j, rfl⟩),
     Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨j, rfl⟩)⟩
  have hy01 : y₀ < y₁ := by
    have h1 := (hy_le jv).1
    have h2 := (hy_le (jv + 1)).2
    have h3 : (path (jv + 1)).2 = (path jv).2 + 1 := by rw [hjv]; simp
    omega
  have hj01 : j₀ < j₁ := by
    by_contra hge
    have := hmono_y (not_lt.mp hge)
    dsimp only at this
    omega
  have hleft_y : ∀ j, j ≤ j₀ → (path j).2 = y₀ := fun j hj =>
    le_antisymm (hj₀ ▸ hmono_y hj) (hy_le j).1
  have hright_y : ∀ j, j₁ ≤ j → (path j).2 = y₁ := fun j hj =>
    le_antisymm (hy_le j).2 (hj₁ ▸ hmono_y hj)
  let x₀ := (path j₀).1
  let x₁ := (path j₁).1
  have hx01 : x₀ ≤ x₁ := hmono_x hj01.le
  let D : ℕ := Int.toNat (j₁ - j₀)
  have hD : j₁ = j₀ + (D : ℤ) := by omega
  let wh : ℕ := Int.toNat (x₁ - x₀)
  let hh : ℕ := Int.toNat (y₁ - y₀)
  have hwh : (wh : ℤ) = x₁ - x₀ := by omega
  have hhh : (hh : ℤ) = y₁ - y₀ := by omega
  have hD_eq : D = wh + hh := by
    have hs := path_coord_sum hstep j₀ D
    rw [← hD] at hs
    change (x₁ - x₀) + ((path j₁).2 - (path j₀).2) = (D : ℤ) at hs
    rw [hj₀, hj₁] at hs
    omega
  let W₀ : ℝ := weightSum (weights input t) (fun k => path (j₀ + (k : ℤ))) D
  obtain ⟨K, hK⟩ := exists_nat_ge W₀
  obtain ⟨M, hM⟩ := exists_nat_ge (|t| + 1)
  have htM : -(M : ℝ) ≤ t ∧ t < (M : ℝ) := by
    have habs : |t| < (M : ℝ) := by linarith
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  have hwalk : ∀ N : ℕ, 1 ≤ N →
      (∑ r ∈ Finset.range N, (weights input t (x₁ + 1 + (r : ℤ), y₀) -
        weights input t (x₁ + 1 + (r : ℤ), y₁)) ≤ (K : ℝ)) ∧
      (∑ r ∈ Finset.range N, (weights input t (x₀ - 1 - (r : ℤ), y₁) -
        weights input t (x₀ - 1 - (r : ℤ), y₀)) ≤ (K : ℝ)) := by
    intro N _
    constructor
    · -- Right competitor path from path j₀ to path (j₁ + N)
      let p : ℕ → Site := fun k =>
        if k ≤ wh + N then (x₀ + (k : ℤ), y₀) else (x₁ + (N : ℤ), y₀ + ((k - (wh + N) : ℕ) : ℤ))
      have hp0 : p 0 = path j₀ := by
        simp [p]; exact Prod.ext rfl hj₀.symm
      have hpEnd : p (D + N) = path (j₀ + ((D + N : ℕ) : ℤ)) := by
        have hidx : j₀ + ((D + N : ℕ) : ℤ) = j₁ + (N : ℤ) := by omega
        rw [hidx, path_shift_right hstep (fun j hj => hj₁ ▸ hright_y j hj) N, hj₁]
        simp only [p]
        have hnot : ¬ (D + N ≤ wh + N) := by omega
        rw [if_neg hnot]
        ext
        · rfl
        · dsimp only; omega
      have hpStep : ∀ k < D + N, Step (p k) (p (k + 1)) := by
        intro k hk
        simp only [p]
        by_cases h1 : k + 1 ≤ wh + N
        · rw [if_pos (by omega), if_pos h1]
          left; ext
          · simp; omega
          · simp
        · by_cases h2 : k ≤ wh + N
          · rw [if_pos h2, if_neg h1]
            right; ext
            · simp; omega
            · simp; omega
          · rw [if_neg h2, if_neg h1]
            right; ext
            · simp
            · simp; omega
      have hgeoR := hgeo j₀ (D + N) p hp0 hpEnd hpStep
      have hLHS : ∑ r ∈ Finset.range N, weights input t (x₁ + 1 + (r : ℤ), y₀) ≤
          weightSum (weights input t) p (D + N) := by
        unfold weightSum
        let fIdx : ℕ → ℕ := fun r => wh + 1 + r
        have hsum_sub : ∑ r ∈ Finset.range N, weights input t (p (fIdx r)) ≤
            ∑ k ∈ Finset.range (D + N + 1), weights input t (p k) := by
          rw [← Finset.sum_image (f := fun k => weights input t (p k)) (g := fIdx)
            (fun a _ b _ h => by simp [fIdx] at h; omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (hwt_pos _).le)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; dsimp only [fIdx]; omega)
        refine le_trans (le_of_eq ?_) hsum_sub
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        congr 1
        simp only [p, fIdx, if_pos (show wh + 1 + r ≤ wh + N by omega)]
        ext
        · dsimp only; omega
        · rfl
      have hRHS : weightSum (weights input t) (fun k => path (j₀ + (k : ℤ))) (D + N) =
          W₀ + ∑ r ∈ Finset.range N, weights input t (x₁ + 1 + (r : ℤ), y₁) := by
        unfold weightSum W₀
        rw [show D + N + 1 = (D + 1) + N by omega, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        congr 1
        have hidx : j₀ + ((D + 1 + r : ℕ) : ℤ) = j₁ + ((r + 1 : ℕ) : ℤ) := by omega
        rw [hidx, path_shift_right hstep (fun j hj => hj₁ ▸ hright_y j hj) (r + 1), hj₁]
        ext
        · dsimp only; omega
        · rfl
      rw [Finset.sum_sub_distrib]
      linarith
    · -- Left competitor path from path (j₀ - N) to path j₁
      let q : ℕ → Site := fun k =>
        if k ≤ hh then (x₀ - (N : ℤ), y₀ + (k : ℤ))
        else (x₀ - (N : ℤ) + ((k - hh : ℕ) : ℤ), y₁)
      have hq0 : q 0 = path (j₀ - (N : ℤ)) := by
        rw [path_shift_left hstep (fun j hj => hj₀ ▸ hleft_y j hj) N, hj₀]
        simp [q, x₀]
      have hqEnd : q (N + D) = path (j₀ - (N : ℤ) + ((N + D : ℕ) : ℤ)) := by
        have hidx : j₀ - (N : ℤ) + ((N + D : ℕ) : ℤ) = j₁ := by omega
        rw [hidx]
        simp only [q]
        by_cases hle : N + D ≤ hh
        · omega
        · rw [if_neg hle]
          ext
          · dsimp only; omega
          · exact hj₁.symm
      have hqStep : ∀ k < N + D, Step (q k) (q (k + 1)) := by
        intro k hk
        simp only [q]
        by_cases h1 : k + 1 ≤ hh
        · rw [if_pos (by omega), if_pos h1]
          right; ext
          · simp
          · simp; omega
        · by_cases h2 : k ≤ hh
          · rw [if_pos h2, if_neg h1]
            left; ext
            · simp; omega
            · simp; omega
          · rw [if_neg h2, if_neg h1]
            left; ext
            · simp; omega
            · simp
      have hgeoL := hgeo (j₀ - (N : ℤ)) (N + D) q hq0 hqEnd hqStep
      have hLHS : ∑ r ∈ Finset.range N, weights input t (x₀ - 1 - (r : ℤ), y₁) ≤
          weightSum (weights input t) q (N + D) := by
        unfold weightSum
        let fIdx : ℕ → ℕ := fun r => hh + (N - 1 - r)
        have hsum_sub : ∑ r ∈ Finset.range N, weights input t (q (fIdx r)) ≤
            ∑ k ∈ Finset.range (N + D + 1), weights input t (q k) := by
          rw [← Finset.sum_image (f := fun k => weights input t (q k)) (g := fIdx)
            (fun a ha b hb h => by
              have ha' := Finset.mem_range.mp ha
              have hb' := Finset.mem_range.mp hb
              simp [fIdx] at h; omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (hwt_pos _).le)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; dsimp only [fIdx]; omega)
        -- Note when r = N - 1, fIdx (N - 1) = hh, where q hh = (x₀ - N, y₁)!
        refine le_trans (le_of_eq ?_) hsum_sub
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        congr 1
        simp only [q, fIdx]
        by_cases hle : hh + (N - 1 - r) ≤ hh
        · rw [if_pos hle]; ext
          · dsimp only; omega
          · dsimp only; omega
        · rw [if_neg hle]; ext
          · dsimp only; omega
          · rfl
      have hRHS : weightSum (weights input t) (fun k => path (j₀ - (N : ℤ) + (k : ℤ))) (N + D) =
          (∑ r ∈ Finset.range N, weights input t (x₀ - 1 - (r : ℤ), y₀)) + W₀ := by
        unfold weightSum W₀
        rw [show N + D + 1 = N + (D + 1) by omega, Finset.sum_range_add]
        congr 1
        · rw [← Finset.sum_range_reflect (fun k => weights input t (path (j₀ - (N : ℤ) + (k : ℤ)))) N]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := Finset.mem_range.mp hr
          congr 1
          have hidx : j₀ - (N : ℤ) + ((N - 1 - r : ℕ) : ℤ) = j₀ - ((r + 1 : ℕ) : ℤ) := by omega
          rw [hidx, path_shift_left hstep (fun j hj => hj₀ ▸ hleft_y j hj) (r + 1), hj₀]
          ext
          · dsimp only; omega
          · rfl
        · refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          congr 1
          have hidx : j₀ - (N : ℤ) + ((N + k : ℕ) : ℤ) = j₀ + (k : ℤ) := by omega
          rw [hidx]
      rw [Finset.sum_sub_distrib]
      linarith
  by_cases ht0 : 0 ≤ t
  · exact ⟨x₀, x₁, y₀, y₁, M, K, true, hx01, hy01, Or.inr ⟨⟨ht0, htM.2⟩, hwalk⟩⟩
  · exact ⟨x₀, x₁, y₀, y₁, M, K, false, hx01, hy01, Or.inr ⟨⟨htM.1, not_le.mp ht0⟩, hwalk⟩⟩

private def horizSet (input : Sample) : Set ℝ :=
  {t : ℝ | ∃ path : ℤ → Site, NontrivialBigeodesic (weights input t) path ∧
    (Set.range (fun j : ℤ => (path j).2)).Finite}

private def vertSet (input : Sample) : Set ℝ :=
  {t : ℝ | ∃ path : ℤ → Site, NontrivialBigeodesic (weights input t) path ∧
    (Set.range (fun j : ℤ => (path j).1)).Finite}

private lemma ae_dimH_horizSet_zero : ∀ᵐ input ∂law, dimH (horizSet input) = 0 := by
  have hpos : ∀ᵐ input ∂law, ∀ z : Site, ∀ idx : ℤ, 0 < input (z, Sum.inl idx) := by
    refine ae_all_iff.mpr fun z => ae_all_iff.mpr fun idx => ?_
    exact (measurePreserving_eval_infinitePi (μ := fun _ => μE) (z, Sum.inl idx)).quasiMeasurePreserving.ae
      ae_pos_μE
  let Param := {p : ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool // p.1 ≤ p.2.1 ∧ p.2.2.1 < p.2.2.2.1}
  have hall : ∀ p : Param, ∀ᵐ input ∂law,
      dimH (walkTimeSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
        p.1.2.2.2.2.2.2 input) = 0 := fun p =>
    ae_dimH_walkTimeSet_zero p.2.1 p.2.2 _ _ _
  filter_upwards [hpos, ae_all_iff.mpr hall] with input hpos_in hall_in
  have hsub : horizSet input ⊆
      (⋃ M : ℕ, ({(M : ℝ)} : Set ℝ)) ∪
      ⋃ p : Param, walkTimeSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
        p.1.2.2.2.2.2.2 input := by
    intro t ⟨path, hbg, hfin⟩
    obtain ⟨x₀, x₁, y₀, y₁, M, K, posSide, hx, hy, ht⟩ :=
      horiz_bigeodesic_mem_walkTimeSet hpos_in hbg hfin
    rcases ht with rfl | hmem
    · left; exact mem_iUnion.mpr ⟨M, rfl⟩
    · right; exact mem_iUnion.mpr ⟨⟨(x₀, x₁, y₀, y₁, M, K, posSide), hx, hy⟩, hmem⟩
  refine le_antisymm ?_ bot_le
  calc dimH (horizSet input)
      ≤ dimH ((⋃ M : ℕ, ({(M : ℝ)} : Set ℝ)) ∪
          ⋃ p : Param, walkTimeSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
            p.1.2.2.2.2.2.2 input) := dimH_mono hsub
    _ = max (dimH (⋃ M : ℕ, ({(M : ℝ)} : Set ℝ)))
          (dimH (⋃ p : Param, walkTimeSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
            p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2 input)) := dimH_union _ _
    _ = 0 := by
        rw [dimH_iUnion, dimH_iUnion]
        simp [hall_in]

private def swapSample (input : Sample) : Sample :=
  fun p => input (Prod.swap p.1, p.2)

private lemma measurePreserving_swapSample : MeasurePreserving swapSample law law := by
  refine ⟨by unfold swapSample; fun_prop, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (f := fun p : Site × (ℤ ⊕ (Bool × ℕ)) => (Prod.swap p.1, p.2))
    (fun a b h => by
      cases a with | mk z1 t1 =>
      cases b with | mk z2 t2 =>
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.swap_injective h.1) h.2)

private lemma vertSet_eq_horizSet_swap (input : Sample) :
    vertSet input = horizSet (swapSample input) := by
  have hwt : ∀ t z, weights (swapSample input) t z = weights input t (Prod.swap z) := by
    intro t z
    unfold weights ringCount ringTime swapSample
    rfl
  ext t
  simp only [vertSet, horizSet, mem_ofPred_eq]
  constructor
  · rintro ⟨path, ⟨hstep, ⟨jh, hjh⟩, ⟨jv, hjv⟩, hgeo⟩, hfin⟩
    refine ⟨fun j => Prod.swap (path j), ⟨fun j => step_swap (hstep j), ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨jv, ?_⟩
      dsimp only; rw [hjv]; ext <;> simp
    · refine ⟨jh, ?_⟩
      dsimp only; rw [hjh]; ext <;> simp
    · intro j n p hp0 hpn hpstep
      let q : ℕ → Site := fun k => Prod.swap (p k)
      have hq0 : q 0 = path j := by simp [q, hp0]
      have hqn : q n = path (j + (n : ℤ)) := by simp [q, hpn]
      have hqstep : ∀ k < n, Step (q k) (q (k + 1)) := fun k hk => step_swap (hpstep k hk)
      have h := hgeo j n q hq0 hqn hqstep
      unfold weightSum at h ⊢
      simpa [q, hwt] using h
    · simpa using hfin
  · rintro ⟨path, ⟨hstep, ⟨jh, hjh⟩, ⟨jv, hjv⟩, hgeo⟩, hfin⟩
    refine ⟨fun j => Prod.swap (path j), ⟨fun j => step_swap (hstep j), ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨jv, ?_⟩
      dsimp only; rw [hjv]; ext <;> simp
    · refine ⟨jh, ?_⟩
      dsimp only; rw [hjh]; ext <;> simp
    · intro j n p hp0 hpn hpstep
      let q : ℕ → Site := fun k => Prod.swap (p k)
      have hq0 : q 0 = path j := by simp [q, hp0]
      have hqn : q n = path (j + (n : ℤ)) := by simp [q, hpn]
      have hqstep : ∀ k < n, Step (q k) (q (k + 1)) := fun k hk => step_swap (hpstep k hk)
      have h := hgeo j n q hq0 hqn hqstep
      unfold weightSum at h ⊢
      simpa [q, hwt] using h
    · simpa using hfin

private lemma ae_dimH_vertSet_zero : ∀ᵐ input ∂law, dimH (vertSet input) = 0 := by
  have h := measurePreserving_swapSample.quasiMeasurePreserving.ae ae_dimH_horizSet_zero
  filter_upwards [h] with input hinput
  rwa [vertSet_eq_horizSet_swap]

end OMA.P_arxiv_2504_12293_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_12293_R1.H1 := by
  filter_upwards [OMA.P_arxiv_2504_12293_R1_H1.ae_dimH_horizSet_zero,
    OMA.P_arxiv_2504_12293_R1_H1.ae_dimH_vertSet_zero] with input hh hv
  have hunion : {t : ℝ | ∃ path : ℤ → OMA.S_arxiv_2504_12293.Site,
      OMA.S_arxiv_2504_12293.NontrivialBigeodesic
        (OMA.S_arxiv_2504_12293.weights input t) path ∧
      ((Set.range (fun j : ℤ => (path j).2)).Finite ∨
        (Set.range (fun j : ℤ => (path j).1)).Finite)} =
      OMA.P_arxiv_2504_12293_R1_H1.horizSet input ∪
      OMA.P_arxiv_2504_12293_R1_H1.vertSet input := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, OMA.P_arxiv_2504_12293_R1_H1.horizSet,
      OMA.P_arxiv_2504_12293_R1_H1.vertSet]
    constructor
    · rintro ⟨path, hbg, hfin | hfin⟩
      · exact Or.inl ⟨path, hbg, hfin⟩
      · exact Or.inr ⟨path, hbg, hfin⟩
    · rintro (⟨path, hbg, hfin⟩ | ⟨path, hbg, hfin⟩)
      · exact ⟨path, hbg, Or.inl hfin⟩
      · exact ⟨path, hbg, Or.inr hfin⟩
  rw [hunion, dimH_union, hh, hv, max_self]
