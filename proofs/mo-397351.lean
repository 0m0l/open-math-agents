import OMAStatements.S_mo_397351
import Mathlib

/-!
Proof for mo-397351. The hypothesis `IsDirichletEigenbasis` can never hold: its completeness
(Parseval) clause is asserted for every function `v` with `v ^ 2` integrable on `Ω`, measurable
or not. With `v = 1` on a Vitali set `V ⊆ Ω` and `v = -1` elsewhere, the clause applied to `v`
and to `w = S.indicator v` (where `S` is the open set on which some integrable `v * ψ i` has
`ψ i ≠ 0`) forces `S` to have full measure in `Ω`, which makes `v`, hence `V`, measurable.
-/

open MeasureTheory Set OMA.S_mo_397351

namespace OMAPf397351

/-- The relation `x - y ∈ ℚ e` on a closed ball. -/
def vSetoid {n : ℕ} (c : Euc n) (r : ℝ) (e : Euc n) : Setoid (Metric.closedBall c r) where
  r x y := ∃ q : ℚ, (x : Euc n) - y = (q : ℝ) • e
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
     fun ⟨q, hq⟩ => ⟨-q, by rw [Rat.cast_neg, neg_smul, ← hq, neg_sub]⟩,
     fun ⟨q, hq⟩ ⟨q', hq'⟩ => ⟨q + q', by rw [Rat.cast_add, add_smul, ← hq, ← hq']; abel⟩⟩

/-- A Vitali set: one representative in the ball of every class modulo `ℚ e`. -/
def vSet {n : ℕ} (c : Euc n) (r : ℝ) (e : Euc n) : Set (Euc n) :=
  range fun k : Quotient (vSetoid c r e) => ((Quotient.out k : Metric.closedBall c r) : Euc n)

theorem vSet_subset {n : ℕ} (c : Euc n) (r : ℝ) (e : Euc n) :
    vSet c r e ⊆ Metric.closedBall c r := by
  rintro _ ⟨k, rfl⟩
  exact (Quotient.out k).2

theorem vSet_cover {n : ℕ} (c : Euc n) (r : ℝ) (e : Euc n) {x : Euc n}
    (hx : x ∈ Metric.closedBall c r) :
    ∃ v ∈ vSet c r e, ∃ q : ℚ, x - v = (q : ℝ) • e := by
  obtain ⟨q, hq⟩ := Quotient.mk_out (s := vSetoid c r e) (⟨x, hx⟩ : Metric.closedBall c r)
  refine ⟨_, ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩, -q, ?_⟩
  have hq' : ((Quotient.out (Quotient.mk (vSetoid c r e) ⟨x, hx⟩) : Metric.closedBall c r) :
      Euc n) - x = (q : ℝ) • e := hq
  rw [Rat.cast_neg, neg_smul, ← hq', neg_sub]

theorem vSet_inj {n : ℕ} (c : Euc n) (r : ℝ) (e : Euc n) {v w : Euc n}
    (hv : v ∈ vSet c r e) (hw : w ∈ vSet c r e)
    (q : ℚ) (h : v - w = (q : ℝ) • e) : v = w := by
  obtain ⟨k, rfl⟩ := hv
  obtain ⟨l, rfl⟩ := hw
  have hkl : k = l := by
    rw [← Quotient.out_eq k, ← Quotient.out_eq l]
    exact Quotient.sound ⟨q, h⟩
  rw [hkl]

theorem vSet_not_nullMeasurable {n : ℕ} (c : Euc n) {r : ℝ} (hr : 0 < r) (e : Euc n)
    (he : ‖e‖ = 2 * r) :
    ¬ NullMeasurableSet (vSet c r e) (volume : Measure (Euc n)) := by
  intro hV
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    linarith
  let T : Icc (-1 : ℚ) 1 → Set (Euc n) := fun q =>
    (fun x : Euc n => x + (-(((q : ℚ) : ℝ) • e))) ⁻¹' vSet c r e
  have hT_meas : ∀ q, NullMeasurableSet (T q) volume := fun q =>
    hV.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hT_vol : ∀ q, volume (T q) = volume (vSet c r e) := fun q =>
    measure_preimage_add_right volume _ _
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro q q' hqq'
    rw [Function.onFun, Set.disjoint_left]
    intro x hxq hxq'
    apply hqq'
    have hm : x + (-(((q : ℚ) : ℝ) • e)) ∈ vSet c r e := hxq
    have hm' : x + (-(((q' : ℚ) : ℝ) • e)) ∈ vSet c r e := hxq'
    have h := vSet_inj c r e hm hm' ((q' : ℚ) - q) (by push_cast; rw [sub_smul]; abel)
    have h2 : ((q : ℚ) : ℝ) • e = ((q' : ℚ) : ℝ) • e := neg_inj.1 (add_left_cancel h)
    have h3 : ((q : ℚ) : ℝ) = ((q' : ℚ) : ℝ) := smul_left_injective ℝ he0 h2
    exact Subtype.ext (by exact_mod_cast h3)
  have hcover : Metric.closedBall c r ⊆ ⋃ q, T q := by
    intro x hx
    obtain ⟨v, hv, q, hq⟩ := vSet_cover c r e hx
    have hvb := Metric.mem_closedBall.1 (vSet_subset c r e hv)
    have hxb := Metric.mem_closedBall.1 hx
    have hnorm : ‖x - v‖ ≤ 2 * r := by
      calc ‖x - v‖ = dist x v := (dist_eq_norm x v).symm
        _ ≤ dist x c + dist v c := dist_triangle_right x v c
        _ ≤ 2 * r := by linarith
    have hq1 : |(q : ℝ)| ≤ 1 := by
      rw [hq, norm_smul, Real.norm_eq_abs, he] at hnorm
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_right hcon (by linarith : (0 : ℝ) < 2 * r)
      linarith
    have hq1' : q ∈ Icc (-1 : ℚ) 1 := by
      rw [abs_le] at hq1
      exact ⟨by exact_mod_cast hq1.1, by exact_mod_cast hq1.2⟩
    refine mem_iUnion.2 ⟨⟨q, hq1'⟩, ?_⟩
    show x + (-((q : ℝ) • e)) ∈ vSet c r e
    have h3 : x + (-((q : ℝ) • e)) = v := by rw [← hq]; abel
    rw [h3]
    exact hv
  have hsub : (⋃ q, T q) ⊆ Metric.closedBall c (3 * r) := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    have hm : x + (-(((q : ℚ) : ℝ) • e)) ∈ vSet c r e := hq
    have h01 := Metric.mem_closedBall.1 (vSet_subset c r e hm)
    have hqabs : |((q : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩
    have hd : dist x (x + (-(((q : ℚ) : ℝ) • e))) ≤ 2 * r := by
      rw [dist_eq_norm, show x - (x + (-(((q : ℚ) : ℝ) • e))) = ((q : ℚ) : ℝ) • e by abel,
        norm_smul, Real.norm_eq_abs, he]
      calc |((q : ℚ) : ℝ)| * (2 * r) ≤ 1 * (2 * r) :=
            mul_le_mul_of_nonneg_right hqabs (by linarith)
        _ = 2 * r := one_mul _
    rw [Metric.mem_closedBall]
    calc dist x c ≤ dist x (x + (-(((q : ℚ) : ℝ) • e))) + dist (x + (-(((q : ℚ) : ℝ) • e))) c :=
          dist_triangle _ _ _
      _ ≤ 3 * r := by linarith
  have hsum : volume (⋃ q, T q) = ∑' _ : Icc (-1 : ℚ) 1, volume (vSet c r e) := by
    rw [measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) hT_meas]
    exact tsum_congr hT_vol
  have h1 : 0 < volume (⋃ q, T q) :=
    lt_of_lt_of_le (Metric.measure_closedBall_pos volume c hr) (measure_mono hcover)
  have h3 : volume (⋃ q, T q) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  haveI : Infinite (Icc (-1 : ℚ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  by_cases h0 : volume (vSet c r e) = 0
  · rw [hsum, h0] at h1
    simp at h1
  · rw [hsum, ENNReal.tsum_const_eq_top_of_ne_zero h0] at h3
    simp at h3

theorem key {n : ℕ} {Ω : Set (Euc n)} (hO : IsOpen Ω) (hfin : volume Ω ≠ ⊤)
    (ψ : ℕ → Euc n → ℝ) (hc : ∀ i, ContinuousOn (ψ i) Ω)
    (V : Set (Euc n)) (hVΩ : V ⊆ Ω) (hV : ¬ NullMeasurableSet V (volume : Measure (Euc n)))
    (hP : ∀ v : Euc n → ℝ, IntegrableOn (fun x => (v x) ^ 2) Ω volume →
      ∫ x in Ω, (v x) ^ 2 = ∑' i : ℕ, (∫ x in Ω, v x * ψ i x) ^ 2) : False := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Euc n → ℝ, ∀ x, v x = if x ∈ V then 1 else -1 := ⟨_, fun x => rfl⟩
  have hv2 : ∀ x, v x ^ 2 = 1 := by
    intro x
    rw [hv x]
    split_ifs <;> norm_num
  have hvV : v ⁻¹' {1} = V := by
    ext x
    rw [mem_preimage, mem_singleton_iff, hv x]
    by_cases h : x ∈ V
    · rw [if_pos h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [if_neg h]
      constructor
      · intro h'
        norm_num at h'
      · intro h'
        exact absurd h' h
  have hΩm : MeasurableSet Ω := hO.measurableSet
  obtain ⟨S, hS⟩ : ∃ S : Set (Euc n), S = ⋃ j : {i : ℕ // IntegrableOn (fun x => v x * ψ i x) Ω volume},
      Ω ∩ ψ j ⁻¹' {0}ᶜ := ⟨_, rfl⟩
  have hSopen : IsOpen S := by
    rw [hS]
    exact isOpen_iUnion fun j => (hc j).isOpen_inter_preimage hO isOpen_compl_singleton
  have hSm : MeasurableSet S := hSopen.measurableSet
  have hSΩ : S ⊆ Ω := by
    rw [hS]
    exact iUnion_subset fun j => inter_subset_left
  have hSfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSΩ hfin
  -- `v` is a.e.-measurable on `S`
  have hvS : AEMeasurable v (volume.restrict S) := by
    rw [hS]
    refine aemeasurable_iUnion_iff.2 fun j => ?_
    have hTm : MeasurableSet (Ω ∩ ψ j ⁻¹' {0}ᶜ) :=
      ((hc j).isOpen_inter_preimage hO isOpen_compl_singleton).measurableSet
    have hsub : Ω ∩ ψ j ⁻¹' {0}ᶜ ⊆ Ω := inter_subset_left
    have hGj : IntegrableOn (fun x => v x * ψ j x) Ω volume := j.2
    have h1 : AEMeasurable (fun x => v x * ψ j x) (volume.restrict (Ω ∩ ψ j ⁻¹' {0}ᶜ)) :=
      (Integrable.aemeasurable hGj).mono_measure (Measure.restrict_mono hsub le_rfl)
    have h2 : AEMeasurable (ψ j) (volume.restrict (Ω ∩ ψ j ⁻¹' {0}ᶜ)) :=
      ((hc j).aemeasurable hΩm).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (h1.mul h2.inv).congr ?_
    filter_upwards [ae_restrict_mem hTm] with x hx
    have hx0 : ψ j x ≠ 0 := hx.2
    show v x * ψ j x * (ψ j x)⁻¹ = v x
    exact mul_inv_cancel_right₀ hx0 (v x)
  -- Parseval for `v`
  have hv2f : (fun x => v x ^ 2) = fun _ => (1 : ℝ) := funext hv2
  have hintv : IntegrableOn (fun x => v x ^ 2) Ω volume := by
    rw [hv2f]
    exact integrableOn_const hfin
  have hIv : ∫ x in Ω, v x ^ 2 = volume.real Ω := by
    rw [hv2f, setIntegral_const, smul_eq_mul, mul_one]
  -- Parseval for `w = S.indicator v`
  have hw2 : (fun x => (S.indicator v x) ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx, hv2]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      norm_num
  have hint2 : IntegrableOn (fun x => (S.indicator v x) ^ 2) Ω volume := by
    rw [hw2]
    exact (integrableOn_const hfin).indicator hSm
  have hIw : ∫ x in Ω, (S.indicator v x) ^ 2 = volume.real S := by
    rw [hw2, setIntegral_indicator hSm, setIntegral_const, inter_eq_right.2 hSΩ, smul_eq_mul,
      mul_one]
  have hab : ∀ i, (∫ x in Ω, v x * ψ i x) ^ 2 ≤ (∫ x in Ω, S.indicator v x * ψ i x) ^ 2 := by
    intro i
    by_cases hG : IntegrableOn (fun x => v x * ψ i x) Ω volume
    · have heq : ∫ x in Ω, v x * ψ i x = ∫ x in Ω, S.indicator v x * ψ i x := by
        refine setIntegral_congr_fun hΩm fun x hx => ?_
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS]
        · have hψ : ψ i x = 0 := by
            by_contra hne
            apply hxS
            rw [hS]
            exact mem_iUnion.2 ⟨⟨i, hG⟩, hx, hne⟩
          rw [hψ, mul_zero, mul_zero]
      rw [heq]
    · rw [integral_undef hG, sq (0 : ℝ), mul_zero]
      exact sq_nonneg _
  have hPv := hP v hintv
  have hPw := hP (S.indicator v) hint2
  rw [hIv] at hPv
  rw [hIw] at hPw
  have hle : volume.real Ω ≤ volume.real S := by
    by_cases hsum : Summable (fun i => (∫ x in Ω, S.indicator v x * ψ i x) ^ 2)
    · rw [hPv, hPw]
      have hsa : Summable (fun i => (∫ x in Ω, v x * ψ i x) ^ 2) :=
        Summable.of_nonneg_of_le (fun i => sq_nonneg _) hab hsum
      exact hsa.tsum_le_tsum hab hsum
    · exfalso
      apply hsum
      rw [tsum_eq_zero_of_not_summable hsum] at hPw
      have hS0 : volume S = 0 := (measureReal_eq_zero_iff hSfin).1 hPw
      have h0 : ∀ᵐ x ∂(volume : Measure (Euc n)), x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
      have hb0 : ∀ i, (∫ x in Ω, S.indicator v x * ψ i x) = 0 := by
        intro i
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae h0] with x hx
        rw [indicator_of_notMem hx, zero_mul]
        rfl
      have hfun : (fun i => (∫ x in Ω, S.indicator v x * ψ i x) ^ 2) = fun _ => (0 : ℝ) := by
        funext i
        rw [hb0 i]
        norm_num
      rw [hfun]
      exact summable_zero
  have hle' : volume Ω ≤ volume S := by
    rw [measureReal_def, measureReal_def] at hle
    exact (ENNReal.toReal_le_toReal hfin hSfin).1 hle
  have hae : S =ᵐ[volume] Ω := ae_eq_of_subset_of_measure_ge hSΩ hle' hSm.nullMeasurableSet hfin
  have hvΩ : AEMeasurable v (volume.restrict Ω) := by
    rw [← Measure.restrict_congr_set hae]
    exact hvS
  have hVn : NullMeasurableSet V (volume.restrict Ω) := by
    rw [← hvV]
    exact hvΩ.nullMeasurableSet_preimage (measurableSet_singleton 1)
  exact hV ((nullMeasurableSet_restrict_of_subset hVΩ).1 hVn)

end OMAPf397351

theorem OMA.solution : type_of% @OMA.S_mo_397351.main := by
  intro n hn s hs Ω hΩ ψ lam hE
  exfalso
  obtain ⟨hO, hConn, hBdd, -⟩ := hΩ
  obtain ⟨-, -, -, -, hPars, hCont, -⟩ := hE
  obtain ⟨c, hc⟩ := hConn.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO c hc
  obtain ⟨e, he_def⟩ : ∃ e : Euc n, e = ε • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) :=
    ⟨_, rfl⟩
  have he : ‖e‖ = 2 * (ε / 2) := by
    have h1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
    rw [he_def, norm_smul, h1, Real.norm_eq_abs, abs_of_pos hε]
    ring
  have hV := OMAPf397351.vSet_not_nullMeasurable c (by linarith : (0 : ℝ) < ε / 2) e he
  have hVΩ : OMAPf397351.vSet c (ε / 2) e ⊆ Ω :=
    (OMAPf397351.vSet_subset c (ε / 2) e).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  exact OMAPf397351.key hO hBdd.measure_lt_top.ne ψ (fun i => (hCont i).1.mono subset_closure) _
    hVΩ hV hPars
