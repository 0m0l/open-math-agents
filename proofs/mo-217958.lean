import OMAStatements.S_mo_217958
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli

universe u

namespace OMA.Mo217958

open Set Filter Topology MeasureTheory OMA.S_mo_217958

section LorentzianAlgebra

abbrev Vec (n : ℕ) := Fin (n + 2) → ℝ

lemma spatial_cauchy_schwarz {m : ℕ} (a b : Fin m → ℝ) :
    (∑ i : Fin m, a i * b i) ^ 2 ≤
      (∑ i : Fin m, a i ^ 2) * (∑ i : Fin m, b i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

lemma lorentz_symm {m : ℕ} {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) (v w : Fin (m + 1) → ℝ) :
    g v w = g w v := by
  rcases hg with ⟨A, hA⟩
  rw [hA v w, hA w v]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma lorentz_timelike_orth_causal_eq_zero {m : ℕ}
    {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) {T v : Fin (m + 1) → ℝ}
    (hT : g T T < 0) (hv : g v v ≤ 0) (hTv : g T v = 0) : v = 0 := by
  rcases hg with ⟨A, hA⟩
  have hT' : ∑ i : Fin m, (A T i.succ) ^ 2 < (A T 0) ^ 2 := by
    have := hT; rw [hA T T] at this
    have hs : ∑ i : Fin m, A T i.succ * A T i.succ = ∑ i : Fin m, (A T i.succ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have hv' : ∑ i : Fin m, (A v i.succ) ^ 2 ≤ (A v 0) ^ 2 := by
    have := hv; rw [hA v v] at this
    have hs : ∑ i : Fin m, A v i.succ * A v i.succ = ∑ i : Fin m, (A v i.succ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have h0 : A T 0 * A v 0 = ∑ i : Fin m, A T i.succ * A v i.succ := by
    have := hTv; rw [hA T v] at this; linarith
  have hcs := spatial_cauchy_schwarz (fun i : Fin m => A T i.succ) (fun i : Fin m => A v i.succ)
  rw [← h0, mul_pow] at hcs
  have hv0 : (A v 0) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < (A v 0) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hmul : (∑ i : Fin m, (A T i.succ) ^ 2) * (∑ i : Fin m, (A v i.succ) ^ 2) <
        (A T 0) ^ 2 * (A v 0) ^ 2 := by
      have h1 : (∑ i : Fin m, (A T i.succ) ^ 2) * (∑ i : Fin m, (A v i.succ) ^ 2) ≤
          (∑ i : Fin m, (A T i.succ) ^ 2) * (A v 0) ^ 2 :=
        mul_le_mul_of_nonneg_left hv' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : (∑ i : Fin m, (A T i.succ) ^ 2) * (A v 0) ^ 2 <
          (A T 0) ^ 2 * (A v 0) ^ 2 := mul_lt_mul_of_pos_right hT' hpos
      exact lt_of_le_of_lt h1 h2
    linarith
  have hAv0 : A v 0 = 0 := sq_eq_zero_iff.mp hv0
  have hsum0 : ∑ i : Fin m, (A v i.succ) ^ 2 = 0 :=
    le_antisymm (hv'.trans (le_of_eq hv0)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAv : A v = 0 := by
    ext k
    refine Fin.cases hAv0 (fun i => ?_) k
    have hi : (A v i.succ) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j _ => sq_nonneg (A v j.succ))
          (Finset.mem_univ i)).trans (le_of_eq hsum0))
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp hi
  exact A.injective (hAv.trans (map_zero A).symm)

lemma lorentz_reverse_cs {m : ℕ}
    {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) {T v w : Fin (m + 1) → ℝ}
    (hT : g T T < 0)
    (hv : g v v ≤ 0) (hTv : 0 ≤ g T v)
    (hw : g w w ≤ 0) (hTw : 0 ≤ g T w) :
    Real.sqrt (-(g v v)) * Real.sqrt (-(g w w)) ≤ -(g v w) := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hTv' : 0 < g T v :=
    lt_of_le_of_ne hTv (fun h => hv0 (lorentz_timelike_orth_causal_eq_zero hg hT hv h.symm))
  have hTw' : 0 < g T w :=
    lt_of_le_of_ne hTw (fun h => hw0 (lorentz_timelike_orth_causal_eq_zero hg hT hw h.symm))
  rcases hg with ⟨A, hA⟩
  have sq_sum : ∀ u : Fin (m + 1) → ℝ,
      ∑ i : Fin m, (A u i.succ) ^ 2 = (A u 0) ^ 2 + g u u := fun u => by
    rw [hA u u]
    have hs : ∑ i : Fin m, A u i.succ * A u i.succ = ∑ i : Fin m, (A u i.succ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have same_sign : ∀ u : Fin (m + 1) → ℝ, g u u ≤ 0 → 0 < g T u → 0 < -(A T 0 * A u 0) := by
    intro u hu hTu
    have h1 : ∑ i : Fin m, A T i.succ * A u i.succ - A T 0 * A u 0 > 0 := by
      rw [hA T u] at hTu; linarith
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ A T 0 * A u 0 := by linarith
    have hpos_sum : 0 < ∑ i : Fin m, A T i.succ * A u i.succ := by linarith
    have hcs := spatial_cauchy_schwarz (fun i : Fin m => A T i.succ) (fun i : Fin m => A u i.succ)
    rw [sq_sum T, sq_sum u] at hcs
    have hlt_sq : (∑ i : Fin m, A T i.succ * A u i.succ) ^ 2 ≥ (A T 0 * A u 0) ^ 2 := by
      nlinarith
    have hTnn : 0 ≤ (A T 0) ^ 2 + g T T := by
      rw [← sq_sum T]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hunn : 0 ≤ (A u 0) ^ 2 + g u u := by
      rw [← sq_sum u]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul : ((A T 0) ^ 2 + g T T) * ((A u 0) ^ 2 + g u u) ≤
        ((A T 0) ^ 2 + g T T) * (A u 0) ^ 2 := by nlinarith
    have hAv2 : 0 < (A u 0) ^ 2 := by nlinarith
    nlinarith
  have hsv := same_sign v hv hTv'
  have hsw := same_sign w hw hTw'
  have hAT2 : 0 < (A T 0) ^ 2 := sq_pos_of_ne_zero fun h0 => by rw [h0] at hsv; simp at hsv
  have hvw0 : 0 < A v 0 * A w 0 := by
    have hprod : 0 < (-(A T 0 * A v 0)) * (-(A T 0 * A w 0)) := mul_pos hsv hsw
    have heq : (-(A T 0 * A v 0)) * (-(A T 0 * A w 0)) = (A T 0) ^ 2 * (A v 0 * A w 0) := by ring
    rw [heq] at hprod
    exact (mul_pos_iff_of_pos_left hAT2).mp hprod
  let Sv := ∑ i : Fin m, (A v i.succ) ^ 2
  let Sw := ∑ i : Fin m, (A w i.succ) ^ 2
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSw : 0 ≤ Sw := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdot : ∑ i : Fin m, A v i.succ * A w i.succ ≤ Real.sqrt (Sv * Sw) := by
    have hcs := spatial_cauchy_schwarz (fun i : Fin m => A v i.succ) (fun i : Fin m => A w i.succ)
    exact Real.le_sqrt_of_sq_le hcs
  have hkey : (Real.sqrt (Sv * Sw) + Real.sqrt (-(g v v)) * Real.sqrt (-(g w w))) ^ 2 ≤
      (A v 0 * A w 0) ^ 2 := by
    have hgv : 0 ≤ -(g v v) := neg_nonneg.mpr hv
    have hgw : 0 ≤ -(g w w) := neg_nonneg.mpr hw
    have h2 : (Real.sqrt (-(g v v))) ^ 2 = -(g v v) := Real.sq_sqrt hgv
    have h3 : (Real.sqrt (-(g w w))) ^ 2 = -(g w w) := Real.sq_sqrt hgw
    have h4 : Real.sqrt (Sv * Sw) = Real.sqrt Sv * Real.sqrt Sw := Real.sqrt_mul hSv Sw
    have hdiff : 0 ≤ (Real.sqrt Sv * Real.sqrt (-(g w w)) -
        Real.sqrt Sw * Real.sqrt (-(g v v))) ^ 2 := sq_nonneg _
    have hSv_eq : (A v 0) ^ 2 = Sv + -(g v v) := by linarith [sq_sum v]
    have hSw_eq : (A w 0) ^ 2 = Sw + -(g w w) := by linarith [sq_sum w]
    have h5 : (Real.sqrt Sv) ^ 2 = Sv := Real.sq_sqrt hSv
    have h6 : (Real.sqrt Sw) ^ 2 = Sw := Real.sq_sqrt hSw
    have hid : (A v 0 * A w 0) ^ 2 -
        (Real.sqrt Sv * Real.sqrt Sw + Real.sqrt (-(g v v)) * Real.sqrt (-(g w w))) ^ 2 =
        (Real.sqrt Sv * Real.sqrt (-(g w w)) - Real.sqrt Sw * Real.sqrt (-(g v v))) ^ 2 := by
      calc (A v 0 * A w 0) ^ 2 -
            (Real.sqrt Sv * Real.sqrt Sw + Real.sqrt (-(g v v)) * Real.sqrt (-(g w w))) ^ 2
          = ((A v 0) ^ 2) * ((A w 0) ^ 2) -
              ((Real.sqrt Sv) ^ 2 * (Real.sqrt Sw) ^ 2 +
                2 * (Real.sqrt Sv * Real.sqrt Sw) * (Real.sqrt (-(g v v)) * Real.sqrt (-(g w w))) +
                (Real.sqrt (-(g v v))) ^ 2 * (Real.sqrt (-(g w w))) ^ 2) := by ring
        _ = (Sv + -(g v v)) * (Sw + -(g w w)) -
              (Sv * Sw +
                2 * (Real.sqrt Sv * Real.sqrt Sw) * (Real.sqrt (-(g v v)) * Real.sqrt (-(g w w))) +
                (-(g v v)) * (-(g w w))) := by rw [hSv_eq, hSw_eq, h5, h6, h2, h3]
        _ = Sv * (-(g w w)) -
              2 * (Real.sqrt Sv * Real.sqrt (-(g w w))) * (Real.sqrt Sw * Real.sqrt (-(g v v))) +
              Sw * (-(g v v)) := by ring
        _ = (Real.sqrt Sv) ^ 2 * (Real.sqrt (-(g w w))) ^ 2 -
              2 * (Real.sqrt Sv * Real.sqrt (-(g w w))) * (Real.sqrt Sw * Real.sqrt (-(g v v))) +
              (Real.sqrt Sw) ^ 2 * (Real.sqrt (-(g v v))) ^ 2 := by rw [h5, h6, h2, h3]
        _ = _ := by ring
    rw [h4]; linarith
  have hsum_le : Real.sqrt (Sv * Sw) + Real.sqrt (-(g v v)) * Real.sqrt (-(g w w)) ≤
      A v 0 * A w 0 := by
    have hnn : 0 ≤ Real.sqrt (Sv * Sw) + Real.sqrt (-(g v v)) * Real.sqrt (-(g w w)) :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact (abs_le_of_sq_le_sq' hkey (le_of_lt hvw0)).2
  rw [hA v w]
  linarith

lemma lorentz_past_cone_add {m : ℕ}
    {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) {T v w : Fin (m + 1) → ℝ}
    (hT : g T T < 0)
    (hv : g v v ≤ 0) (hTv : 0 ≤ g T v)
    (hw : g w w ≤ 0) (hTw : 0 ≤ g T w) :
    g (v + w) (v + w) ≤ 0 ∧ 0 ≤ g T (v + w) ∧
      Real.sqrt (-(g v v)) + Real.sqrt (-(g w w)) ≤ Real.sqrt (-(g (v + w) (v + w))) := by
  have hrcs := lorentz_reverse_cs hg hT hv hTv hw hTw
  have hnn : 0 ≤ Real.sqrt (-(g v v)) * Real.sqrt (-(g w w)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hexp : g (v + w) (v + w) = g v v + 2 * g v w + g w w := by
    simp only [map_add, LinearMap.add_apply]
    have hsym := lorentz_symm hg w v
    linarith
  have hle0 : g (v + w) (v + w) ≤ 0 := by linarith
  have hTadd : 0 ≤ g T (v + w) := by rw [map_add]; linarith
  refine ⟨hle0, hTadd, ?_⟩
  have hsq : (Real.sqrt (-(g v v)) + Real.sqrt (-(g w w))) ^ 2 ≤ -(g (v + w) (v + w)) := by
    have h1 : (Real.sqrt (-(g v v))) ^ 2 = -(g v v) := Real.sq_sqrt (neg_nonneg.mpr hv)
    have h2 : (Real.sqrt (-(g w w))) ^ 2 = -(g w w) := Real.sq_sqrt (neg_nonneg.mpr hw)
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

lemma lorentz_past_cone_sum {m : ℕ}
    {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) {T : Fin (m + 1) → ℝ} (hT : g T T < 0)
    {ι : Type*} (s : Finset ι) (v : ι → Fin (m + 1) → ℝ)
    (hv : ∀ i ∈ s, g (v i) (v i) ≤ 0) (hTv : ∀ i ∈ s, 0 ≤ g T (v i)) :
    g (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤ 0 ∧
      0 ≤ g T (∑ i ∈ s, v i) ∧
      ∑ i ∈ s, Real.sqrt (-(g (v i) (v i))) ≤
        Real.sqrt (-(g (∑ i ∈ s, v i) (∑ i ∈ s, v i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hih := ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))
      (fun i hi => hTv i (Finset.mem_insert_of_mem hi))
    have ha1 := hv a (Finset.mem_insert_self a s)
    have ha2 := hTv a (Finset.mem_insert_self a s)
    have hadd := lorentz_past_cone_add hg hT ha1 ha2 hih.1 hih.2.1
    simp only [Finset.sum_insert ha]
    exact ⟨hadd.1, hadd.2.1, (add_le_add_right hih.2.2 _).trans hadd.2.2⟩

lemma riemann_sum_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto
      (fun N : ℕ => ∑ j : Fin (N + 1),
        ((b - a) / (N + 1 : ℝ)) • f (a + (j.1 : ℝ) * ((b - a) / (N + 1 : ℝ))))
      atTop (nhds (∫ t in a..b, f t)) := by
  by_cases hab' : a = b
  · subst hab'; simp
  have hlt : a < b := lt_of_le_of_ne hab hab'
  have huc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (mul_pos two_pos hba)
  rcases huc (ε / (2 * (b - a))) hε' with ⟨δ, hδ, hδf⟩
  rcases exists_nat_gt ((b - a) / δ) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hNp : (0 : ℝ) < (N + 1 : ℝ) := Nat.cast_add_one_pos N
  let h : ℝ := (b - a) / (N + 1 : ℝ)
  have hh_pos : 0 < h := div_pos hba hNp
  have hh_lt : h < δ := by
    have h1 : (b - a) / δ < (N + 1 : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    rw [div_lt_iff₀ hδ] at h1
    exact (div_lt_iff₀ hNp).mpr (by linarith)
  let pt : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have hpt_mem : ∀ k ≤ N + 1, pt k ∈ Icc a b := fun k hk => by
    refine ⟨by dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    dsimp [pt, h]
    have hk' : (k : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk
    have : (k : ℝ) * ((b - a) / (N + 1 : ℝ)) ≤ b - a := by
      rw [← mul_div_assoc, div_le_iff₀ hNp]; nlinarith
    linarith
  have hsplit : ∫ t in a..b, f t =
      ∑ j : Fin (N + 1), ∫ t in pt j.1..pt (j.1 + 1), f t := by
    have hrec : ∀ K ≤ N + 1,
        ∫ t in pt 0..pt K, f t =
          ∑ j ∈ Finset.range K, ∫ t in pt j..pt (j + 1), f t := by
      intro K hK
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hK)]
        have h0K : Icc (pt 0) (pt K) ⊆ Icc a b :=
          Icc_subset_Icc (hpt_mem 0 (Nat.zero_le _)).1
            (hpt_mem K (Nat.le_of_succ_le hK)).2
        have hK1 : Icc (pt K) (pt (K + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (hpt_mem K (Nat.le_of_succ_le hK)).1 (hpt_mem (K + 1) hK).2
        have hle1 : pt 0 ≤ pt K := by
          dsimp [pt]; push_cast
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (le_of_lt hh_pos)]
        have hle2 : pt K ≤ pt (K + 1) := by dsimp [pt]; push_cast; linarith [hh_pos]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hf.mono h0K).intervalIntegrable_of_Icc hle1)
          ((hf.mono hK1).intervalIntegrable_of_Icc hle2)).symm
    have hmain := hrec (N + 1) le_rfl
    have hp0 : pt 0 = a := by simp [pt]
    have hpN : pt (N + 1) = b := by
      dsimp [pt, h]; push_cast; rw [mul_div_cancel₀ _ (ne_of_gt hNp)]; ring
    rw [hp0, hpN, ← Fin.sum_univ_eq_sum_range] at hmain
    exact hmain
  rw [dist_eq_norm, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (N + 1),
      ‖h • f (pt j.1) - ∫ t in pt j.1..pt (j.1 + 1), f t‖ ≤
        h * (ε / (2 * (b - a))) := by
    intro j
    have hstep : pt (j.1 + 1) - pt j.1 = h := by dsimp [pt]; push_cast; ring
    have hle_j : pt j.1 ≤ pt (j.1 + 1) := by linarith
    have hsub_j : Icc (pt j.1) (pt (j.1 + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hpt_mem j.1 (Nat.le_of_lt j.2)).1 (hpt_mem (j.1 + 1) j.2).2
    have hconst : h • f (pt j.1) = ∫ _ in pt j.1..pt (j.1 + 1), f (pt j.1) := by
      rw [intervalIntegral.integral_const, hstep]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      ((hf.mono hsub_j).intervalIntegrable_of_Icc hle_j)]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := pt j.1) (b := pt (j.1 + 1)) (f :=
        fun t => f (pt j.1) - f t) (C := ε / (2 * (b - a))) fun t ht => by
        rw [uIoc_of_le hle_j] at ht
        have hdist : dist (pt j.1) t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1])]; linarith [ht.2]
        rw [← dist_eq_norm]
        exact le_of_lt (hδf (pt j.1) (hpt_mem j.1 (Nat.le_of_lt j.2))
          t (hsub_j ⟨le_of_lt ht.1, ht.2⟩) hdist)
    rw [hstep, abs_of_pos hh_pos] at hle_int
    simpa only [mul_comm] using hle_int
  have hsum : ∑ j : Fin (N + 1),
      ‖h • f (pt j.1) - ∫ t in pt j.1..pt (j.1 + 1), f t‖ ≤ ε / 2 := by
    refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [h]; push_cast
    have hne : b - a ≠ 0 := ne_of_gt hba
    field_simp
  exact lt_of_le_of_lt ((norm_sum_le _ _).trans hsum) (by linarith)

lemma continuous_bilin_diag {m : ℕ}
    (g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    Continuous fun v : Fin m → ℝ => g v v := by
  have hEq : (fun v : Fin m → ℝ => g v v) =
      fun v => ∑ i : Fin m, ∑ j : Fin m,
        v i * v j * g (Pi.single i 1) (Pi.single j 1) := by
    funext v
    have expand : ∀ u w : Fin m → ℝ,
        g u w = ∑ i : Fin m, ∑ j : Fin m,
          u i * w j * g (Pi.single i 1) (Pi.single j 1) := fun u w => by
      have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hu, hw]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact expand v v
  rw [hEq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

lemma continuous_bilin_pair {m : ℕ}
    (g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => g p.1 p.2 := by
  have hEq : (fun p : (Fin m → ℝ) × (Fin m → ℝ) => g p.1 p.2) =
      fun p => ∑ i : Fin m, ∑ j : Fin m,
        p.1 i * p.2 j * g (Pi.single i 1) (Pi.single j 1) := by
    funext ⟨v, w⟩
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv, hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)).mul continuous_const

lemma lorentz_past_cone_integral {m : ℕ}
    {g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ}
    (hg : HasLorentzianSignature m g) {T : Fin (m + 1) → ℝ} (hT : g T T < 0)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → Fin (m + 1) → ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hgu : ∀ t ∈ Icc a b, g (u t) (u t) ≤ 0)
    (hTu : ∀ t ∈ Icc a b, 0 ≤ g T (u t)) :
    g (∫ t in a..b, u t) (∫ t in a..b, u t) ≤ 0 ∧
      0 ≤ g T (∫ t in a..b, u t) ∧
      ∫ t in a..b, Real.sqrt (-(g (u t) (u t))) ≤
        Real.sqrt (-(g (∫ t in a..b, u t) (∫ t in a..b, u t))) := by
  have hR := riemann_sum_tendsto hab hu
  have hF : ContinuousOn (fun t => Real.sqrt (-(g (u t) (u t)))) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn ((continuous_bilin_diag g).neg.comp_continuousOn hu)
  have hRF := riemann_sum_tendsto hab hF
  have hstep : ∀ N : ℕ,
      let R := ∑ j : Fin (N + 1),
        ((b - a) / (N + 1 : ℝ)) • u (a + (j.1 : ℝ) * ((b - a) / (N + 1 : ℝ)))
      g R R ≤ 0 ∧ 0 ≤ g T R ∧
        ∑ j : Fin (N + 1),
          ((b - a) / (N + 1 : ℝ)) •
            Real.sqrt (-(g (u (a + (j.1 : ℝ) * ((b - a) / (N + 1 : ℝ))))
              (u (a + (j.1 : ℝ) * ((b - a) / (N + 1 : ℝ)))))) ≤
          Real.sqrt (-(g R R)) := by
    intro N
    have hNp : (0 : ℝ) < (N + 1 : ℝ) := Nat.cast_add_one_pos N
    let h : ℝ := (b - a) / (N + 1 : ℝ)
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hNp)
    have hmem : ∀ j : Fin (N + 1), a + (j.1 : ℝ) * h ∈ Icc a b := fun j => by
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.1], ?_⟩
      have hj : (j.1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.le_of_lt j.2
      have : (j.1 : ℝ) * ((b - a) / (N + 1 : ℝ)) ≤ b - a := by
        rw [← mul_div_assoc, div_le_iff₀ hNp]; nlinarith
      dsimp [h]; linarith
    have hs := lorentz_past_cone_sum hg hT Finset.univ
      (fun j : Fin (N + 1) => h • u (a + (j.1 : ℝ) * h))
      (fun j _ => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hh
          (mul_nonpos_of_nonneg_of_nonpos hh (hgu _ (hmem j))))
      (fun j _ => by
        simp only [map_smul, smul_eq_mul]
        exact mul_nonneg hh (hTu _ (hmem j)))
    refine ⟨hs.1, hs.2.1, (le_of_eq ?_).trans hs.2.2⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, map_smul, LinearMap.smul_apply]
    have hEq : -(h * (h * g (u (a + (j.1 : ℝ) * h)) (u (a + (j.1 : ℝ) * h)))) =
        h ^ 2 * -(g (u (a + (j.1 : ℝ) * h)) (u (a + (j.1 : ℝ) * h))) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]
  have hdiag := continuous_bilin_diag g
  have hTcont : Continuous fun v : Fin (m + 1) → ℝ => g T v :=
    (g T).toContinuousLinearMap.continuous
  refine ⟨le_of_tendsto (hdiag.continuousAt.tendsto.comp hR)
      (Eventually.of_forall fun N => (hstep N).1),
    ge_of_tendsto (hTcont.continuousAt.tendsto.comp hR)
      (Eventually.of_forall fun N => (hstep N).2.1),
    le_of_tendsto_of_tendsto hRF
      ((Real.continuous_sqrt.comp hdiag.neg).continuousAt.tendsto.comp hR)
      (Eventually.of_forall fun N => (hstep N).2.2)⟩

lemma exists_boundary_tangent_past_timelike {n : ℕ}
    {g : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ} {T : Vec n}
    (hg : HasLorentzianSignature (n + 1) g)
    (hb : HasTimelikeBoundaryAt n g) (hT : g T T < 0) :
    ∃ w : Vec n, w (Fin.last (n + 1)) = 0 ∧ ‖w‖ = 1 ∧ g w w < 0 ∧ 0 < g T w := by
  rcases hb with ⟨A, hA⟩
  let v₀ : Fin (n + 1) → ℝ := A.symm (Pi.single 0 1)
  let u₀ : Vec n := Fin.snoc v₀ 0
  have hu_last : u₀ (Fin.last (n + 1)) = 0 := by simp [u₀]
  have hu_neg : g u₀ u₀ < 0 := by
    dsimp [u₀]
    rw [hA v₀ v₀]
    have hAv : A v₀ = Pi.single 0 1 := A.apply_symm_apply _
    rw [hAv]
    simp [Fin.succ_ne_zero]
  have hu_ne : u₀ ≠ 0 := fun h => by simp [h] at hu_neg
  have hTu_ne : g T u₀ ≠ 0 :=
    fun h => hu_ne (lorentz_timelike_orth_causal_eq_zero hg hT (le_of_lt hu_neg) h)
  let u₁ : Vec n := if 0 < g T u₀ then u₀ else -u₀
  have hu₁_last : u₁ (Fin.last (n + 1)) = 0 := by
    by_cases h : 0 < g T u₀ <;> simp [u₁, h, hu_last]
  have hu₁_neg : g u₁ u₁ < 0 := by
    by_cases h : 0 < g T u₀ <;> simp [u₁, h, hu_neg]
  have hu₁_pos : 0 < g T u₁ := by
    by_cases h : 0 < g T u₀
    · simp [u₁, h]
    · simp only [u₁, if_neg h, map_neg]
      have : g T u₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hTu_ne
      linarith
  have hnorm : 0 < ‖u₁‖ := norm_pos_iff.mpr fun h => by simp [h] at hu₁_neg
  refine ⟨‖u₁‖⁻¹ • u₁, ?_, ?_, ?_, ?_⟩
  · simp [hu₁_last]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hnorm)]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm)
      (mul_neg_of_pos_of_neg (inv_pos.mpr hnorm) hu₁_neg)
  · simp only [map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hnorm) hu₁_pos

end LorentzianAlgebra

section LocalVariation

structure LocalBoxData (n : ℕ) where
  g : Vec n → Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ
  T : Vec n → Vec n
  z : Vec n
  r : ℝ
  w₀ : Vec n
  c₀ : ℝ
  κ : ℝ
  Cg : ℝ
  Mg : ℝ
  hr : 0 < r
  hc₀ : 0 < c₀
  hκ : 0 < κ
  hCg : 0 < Cg
  hMg : 0 < Mg
  hw_norm : ‖w₀‖ = 1
  hw_preserve : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    ∀ s : ℝ, x + s • w₀ ∈ Metric.closedBall z (2 * r) → x + s • w₀ ∈ HalfSpace n
  hg_lor : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    HasLorentzianSignature (n + 1) (g x)
  hT_time : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    g x (T x) (T x) < 0
  hg_cont : ContinuousOn (fun p : Vec n × Vec n × Vec n => g p.1 p.2.1 p.2.2)
    ((Metric.closedBall z (2 * r) ∩ HalfSpace n) ×ˢ univ)
  hT_cont : ContinuousOn T (Metric.closedBall z (2 * r) ∩ HalfSpace n)
  hg_bound : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    ∀ v w : Vec n, |g x v w| ≤ Mg * ‖v‖ * ‖w‖
  hg_lip : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    ∀ y ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    ∀ v w : Vec n, |g x v w - g y v w| ≤ Cg * ‖x - y‖ * ‖v‖ * ‖w‖
  hw_time : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    g x w₀ w₀ ≤ -(2 * c₀)
  hw_past : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    0 < g x (T x) w₀
  hw_pair : ∀ x ∈ Metric.closedBall z (2 * r) ∩ HalfSpace n,
    ∀ v : Vec n, g x v v ≤ 0 → 0 ≤ g x (T x) v → κ * ‖v‖ ≤ -(g x v w₀)

lemma LocalBoxData.timelike_past_of_homotopy {n : ℕ} (B : LocalBoxData n)
    {x v : Vec n} {φ q η : ℝ}
    (hx_mem : ∀ θ ∈ Icc (0 : ℝ) 1,
      x + (θ * η * φ) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (htime : ∀ θ ∈ Ioc (0 : ℝ) 1,
      B.g (x + (θ * η * φ) • B.w₀) (v + (θ * η * q) • B.w₀)
        (v + (θ * η * q) • B.w₀) < 0)
    (hinit : 0 < B.g x (B.T x) v ∨ (v = 0 ∧ 0 < η * q)) :
    0 < B.g (x + (η * φ) • B.w₀) (B.T (x + (η * φ) • B.w₀)) (v + (η * q) • B.w₀) := by
  let ψ : ℝ → ℝ := fun θ =>
    B.g (x + (θ * η * φ) • B.w₀) (B.T (x + (θ * η * φ) • B.w₀)) (v + (θ * η * q) • B.w₀)
  have hx_cont : Continuous fun θ : ℝ => x + (θ * η * φ) • B.w₀ :=
    continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).smul
      continuous_const)
  have hv_cont : Continuous fun θ : ℝ => v + (θ * η * q) • B.w₀ :=
    continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).smul
      continuous_const)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    refine B.hg_cont.comp (hx_cont.continuousOn.prodMk
      ((B.hT_cont.comp hx_cont.continuousOn fun θ hθ => hx_mem θ hθ).prodMk hv_cont.continuousOn))
      fun θ hθ => ⟨hx_mem θ hθ, trivial⟩
  have hψ_ne : ∀ θ ∈ Ioc (0 : ℝ) 1, ψ θ ≠ 0 := by
    intro θ hθ h0
    have hm := hx_mem θ ⟨le_of_lt hθ.1, hθ.2⟩
    have hlt := htime θ hθ
    have hveq := lorentz_timelike_orth_causal_eq_zero (B.hg_lor _ hm) (B.hT_time _ hm)
      (le_of_lt hlt) h0
    rw [hveq] at hlt; simp at hlt
  have hψ1 : ψ 1 = B.g (x + (η * φ) • B.w₀) (B.T (x + (η * φ) • B.w₀))
      (v + (η * q) • B.w₀) := by simp [ψ]
  rw [← hψ1]
  rcases hinit with hpos0 | ⟨rfl, hqpos⟩
  · have hψ0 : 0 < ψ 0 := by simpa [ψ] using hpos0
    by_contra hle
    have hlt1 : ψ 1 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hψ_ne 1 ⟨zero_lt_one, le_rfl⟩)
    have h0mem : (0 : ℝ) ∈ Icc (ψ 1) (ψ 0) := ⟨le_of_lt hlt1, le_of_lt hψ0⟩
    rcases intermediate_value_Icc' zero_le_one hψ_cont h0mem with ⟨θ, hθ, h0⟩
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 fun he => by rw [← he] at h0; linarith
    exact hψ_ne θ ⟨hθpos, hθ.2⟩ h0
  · have hpos_half : 0 < ψ 1 := by
      have hm1 := hx_mem 1 ⟨zero_le_one, le_rfl⟩
      simp only [one_mul] at hm1
      simp only [ψ, zero_add, one_mul, map_smul, smul_eq_mul]
      exact mul_pos hqpos (B.hw_past _ hm1)
    exact hpos_half

lemma LocalBoxData.pos_drift_quad {n : ℕ} (B : LocalBoxData n)
    {x v : Vec n} {L₀ μE φ q η err_p : ℝ}
    (hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hxη : x + (η * φ) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hv_norm : ‖v‖ ≤ L₀) (hφ : |φ| ≤ μE) (hμE : 0 < μE)
    (hq : B.Cg * L₀ / B.κ * μE ≤ q)
    (hη_pos : 0 < η) (hη_small : η ≤ B.κ / (4 * B.Cg * μE))
    (hv_pair : B.κ * ‖v‖ ≤ -(B.g x v B.w₀) + err_p)
    : -(B.g x v v) + q * B.κ / 2 * η * ‖v‖ + 2 * B.c₀ * q ^ 2 * η ^ 2 -
        2 * η * q * err_p ≤
      -(B.g (x + (η * φ) • B.w₀) (v + (η * q) • B.w₀) (v + (η * q) • B.w₀)) := by
  have hBr := B.hr; have hBc₀ := B.hc₀; have hBκ := B.hκ
  have hBCg := B.hCg; have hBMg := B.hMg
  have hLnn : 0 ≤ L₀ := (norm_nonneg v).trans hv_norm
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  let xη := x + (η * φ) • B.w₀
  have hdx : ‖xη - x‖ ≤ η * μE := by
    simp only [xη, add_sub_cancel_left, norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos hη_pos]
    exact mul_le_mul_of_nonneg_left hφ (le_of_lt hη_pos)
  have hsym := lorentz_symm (B.hg_lor xη hxη) B.w₀ v
  have hexp : B.g xη (v + (η * q) • B.w₀) (v + (η * q) • B.w₀) =
      B.g xη v v + 2 * (η * q) * B.g xη v B.w₀ + (η * q) ^ 2 * B.g xη B.w₀ B.w₀ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  have h1 : B.g xη v v ≤ B.g x v v + B.Cg * L₀ * μE * η * ‖v‖ := by
    have hl := (abs_le.mp (B.hg_lip xη hxη x hx v v)).2
    have hsub : B.Cg * ‖xη - x‖ * ‖v‖ * ‖v‖ ≤ B.Cg * (η * μE) * L₀ * ‖v‖ := by
      have ha : B.Cg * ‖xη - x‖ ≤ B.Cg * (η * μE) :=
        mul_le_mul_of_nonneg_left hdx (le_of_lt B.hCg)
      have hb : ‖v‖ * ‖v‖ ≤ L₀ * ‖v‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg v)
      calc B.Cg * ‖xη - x‖ * ‖v‖ * ‖v‖
          = (B.Cg * ‖xη - x‖) * (‖v‖ * ‖v‖) := by ring
        _ ≤ (B.Cg * (η * μE)) * (L₀ * ‖v‖) :=
            mul_le_mul ha hb (mul_nonneg (norm_nonneg v) (norm_nonneg v))
              (mul_nonneg (le_of_lt B.hCg) (mul_nonneg (le_of_lt hη_pos) (le_of_lt hμE)))
        _ = B.Cg * (η * μE) * L₀ * ‖v‖ := by ring
    linarith
  have h2 : B.g xη v B.w₀ ≤ -B.κ * ‖v‖ + err_p + B.Cg * μE * η * ‖v‖ := by
    have hl := (abs_le.mp (B.hg_lip xη hxη x hx v B.w₀)).2
    rw [B.hw_norm, mul_one] at hl
    have hsub : B.Cg * ‖xη - x‖ * ‖v‖ ≤ B.Cg * (η * μE) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdx (le_of_lt B.hCg)) (norm_nonneg v)
    linarith
  have h3 : (η * q) ^ 2 * B.g xη B.w₀ B.w₀ ≤ -(2 * B.c₀ * q ^ 2 * η ^ 2) := by
    have := mul_le_mul_of_nonneg_left (B.hw_time xη hxη) (sq_nonneg (η * q))
    linarith
  have hqnn : 0 ≤ η * q := mul_nonneg (le_of_lt hη_pos) (by
    have hLnn : 0 ≤ L₀ := (norm_nonneg v).trans hv_norm
    exact le_trans (mul_nonneg (div_nonneg (mul_nonneg (le_of_lt B.hCg) hLnn)
      (le_of_lt B.hκ)) (le_of_lt hμE)) hq)
  have h2' : 2 * (η * q) * B.g xη v B.w₀ ≤
      2 * (η * q) * (-B.κ * ‖v‖ + err_p + B.Cg * μE * η * ‖v‖) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hqnn)
  have hcoeff : B.Cg * L₀ * μE + 2 * q * B.Cg * μE * η ≤ 3 / 2 * q * B.κ := by
    have hc1 : B.Cg * L₀ * μE ≤ q * B.κ := by
      have := mul_le_mul_of_nonneg_right hq (le_of_lt B.hκ)
      have hne : B.κ ≠ 0 := ne_of_gt B.hκ
      have heq : B.Cg * L₀ / B.κ * μE * B.κ = B.Cg * L₀ * μE := by field_simp
      linarith
    have hc2 : 2 * B.Cg * μE * η ≤ B.κ / 2 := by
      have hpos4 : 0 < 4 * B.Cg * μE := by positivity
      have := (le_div_iff₀ hpos4).mp hη_small
      linarith
    have _hq0 : 0 ≤ q := hq0
    have hc2' : q * (2 * B.Cg * μE * η) ≤ q * (B.κ / 2) := mul_le_mul_of_nonneg_left hc2 hq0
    linarith
  have hcoeff_mul : η * ‖v‖ * (B.Cg * L₀ * μE + 2 * q * B.Cg * μE * η) ≤
      η * ‖v‖ * (3 / 2 * q * B.κ) :=
    mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (le_of_lt hη_pos) (norm_nonneg v))
  linarith

lemma LocalBoxData.pos_drift_past {n : ℕ} (B : LocalBoxData n)
    {x d : Vec n} {L₀ μE φ q η α₀ h Cp Cw : ℝ}
    (hx0 : x ∈ Metric.closedBall B.z B.r ∩ HalfSpace n)
    (hxθ : ∀ θ ∈ Icc (0 : ℝ) 1,
      x + (η * (θ * φ)) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hd : ‖d‖ ≤ L₀) (hφ : |φ| ≤ μE) (hμE : 0 < μE)
    (hq_pos : 0 < q) (hq : B.Cg * L₀ / B.κ * μE ≤ q)
    (hη : 0 < η) (hη_κE : η ≤ B.κ / (4 * B.Cg * μE))
    (hpe : B.κ * ‖d‖ ≤ -(B.g x d B.w₀) + Cp * h)
    (hgw : -(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀)) ≤ -(B.g x d d) + Cw * h)
    (hw_causal : B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) ≤ 0 ∧
      0 ≤ B.g x (B.T x) (d + (α₀ * h) • B.w₀))
    (herr : 2 * η * q * (Cp * h) + Cw * h ≤ B.c₀ * q ^ 2 * η ^ 2)
    (hCp_nn : 0 ≤ Cp * h) (hCw_pos : 0 < Cw * h) :
    0 < B.g (x + (η * φ) • B.w₀) (B.T (x + (η * φ) • B.w₀)) (d + (η * q) • B.w₀) := by
  have hBc₀ := B.hc₀; have hBκ := B.hκ; have hBr := B.hr
  have hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
    ⟨Metric.closedBall_subset_closedBall (by linarith) hx0.1, hx0.2⟩
  have hgd : 0 ≤ -(B.g x d d) + Cw * h :=
    (neg_nonneg.mpr hw_causal.1).trans hgw
  have hpos_0 : 0 < B.g x (B.T x) (d + (η * q) • B.w₀) := by
    rcases le_or_gt (α₀ * h) (η * q) with hleα | hgtα
    · have hEq : d + (η * q) • B.w₀ =
          (d + (α₀ * h) • B.w₀) + (η * q - α₀ * h) • B.w₀ := by
        rw [sub_smul]; abel
      rw [hEq, map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le (sub_nonneg.mpr hleα) with heq0 | hpos'
      · rw [← heq0, zero_mul, add_zero]
        have hweq : d + (α₀ * h) • B.w₀ = d + (η * q) • B.w₀ := by
          rw [hEq, ← heq0, zero_smul, add_zero]
        refine lt_of_le_of_ne hw_causal.2 fun h0 => ?_
        have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor x hx) (B.hT_time x hx)
          hw_causal.1 h0.symm
        have hpd0 := B.pos_drift_quad hx (by simpa using hx) hd
          (show |(0 : ℝ)| ≤ μE by simpa using le_of_lt hμE) hμE hq hη hη_κE hpe
        simp only [mul_zero, zero_smul, add_zero] at hpd0
        rw [← hweq, hv0] at hpd0; simp at hpd0
        have hnn : 0 ≤ q * B.κ / 2 * η * ‖d‖ := by positivity
        have hcpos : 0 < B.c₀ * q ^ 2 * η ^ 2 := by positivity
        linarith
      · linarith [hw_causal.2, mul_pos hpos' (B.hw_past x hx)]
    · have hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
          B.g x (d + ((1 - θ) * (η * q) + θ * (α₀ * h)) • B.w₀)
            (d + ((1 - θ) * (η * q) + θ * (α₀ * h)) • B.w₀) < 0 := by
        intro θ hθ
        let sθ := (1 - θ) * (η * q) + θ * (α₀ * h)
        have hsθ_ge' : η * q ≤ sθ := by dsimp [sθ]; nlinarith [hθ.1, hθ.2]
        have hsθ_pos : 0 < sθ := lt_of_lt_of_le (mul_pos hη hq_pos) hsθ_ge'
        have hsθ_ge : B.Cg * L₀ / B.κ * μE ≤ sθ / η :=
          hq.trans ((le_div_iff₀ hη).mpr (by linarith))
        have hEq : sθ = η * (sθ / η) := (mul_div_cancel₀ _ (ne_of_gt hη)).symm
        have hpd0 := B.pos_drift_quad hx (by simpa using hx) hd
          (show |(0 : ℝ)| ≤ μE by simpa using le_of_lt hμE) hμE hsθ_ge hη hη_κE hpe
        simp only [mul_zero, zero_smul, add_zero, ← hEq] at hpd0
        have hsq_eq : 2 * B.c₀ * (sθ / η) ^ 2 * η ^ 2 = 2 * B.c₀ * sθ ^ 2 := by
          have hne : η ≠ 0 := ne_of_gt hη; field_simp
        have hlin_eq : 2 * η * (sθ / η) * (Cp * h) = 2 * sθ * (Cp * h) := by
          have hne : η ≠ 0 := ne_of_gt hη; field_simp
        rw [hsq_eq, hlin_eq] at hpd0
        have hdiv : 2 * (Cp * h) ≤ B.c₀ * sθ := by
          have h1 : 2 * (η * q) * (Cp * h) ≤ (η * q) * (B.c₀ * (η * q)) := by linarith
          have h2 : 2 * (Cp * h) ≤ B.c₀ * (η * q) :=
            le_of_mul_le_mul_left (by linarith) (mul_pos hη hq_pos)
          exact h2.trans (mul_le_mul_of_nonneg_left hsθ_ge' (le_of_lt hBc₀))
        have h1 : 2 * sθ * (Cp * h) ≤ B.c₀ * sθ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdiv (le_of_lt hsθ_pos); linarith
        have hnn : 0 ≤ sθ / η * B.κ / 2 * η * ‖d‖ := by positivity
        have h1' : 2 * sθ * (Cp * h) < B.c₀ * sθ ^ 2 := by
          have h1a : 2 * (η * q) * (Cp * h) < (η * q) * (B.c₀ * (η * q)) := by linarith
          have h2a : 2 * (Cp * h) < B.c₀ * (η * q) :=
            lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ η * q)
          have h3a : 2 * (Cp * h) < B.c₀ * sθ :=
            lt_of_lt_of_le h2a (mul_le_mul_of_nonneg_left hsθ_ge' (le_of_lt hBc₀))
          have := mul_lt_mul_of_pos_left h3a hsθ_pos; linarith
        have hcw_le : Cw * h ≤ B.c₀ * sθ ^ 2 := by
          have : (η * q) ^ 2 ≤ sθ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (by positivity) hsθ_ge'
          have := mul_le_mul_of_nonneg_left this (le_of_lt hBc₀)
          have : 0 ≤ 2 * η * q * (Cp * h) := by positivity
          linarith
        linarith
      have hw_pos : 0 < B.g x (B.T x) (d + (α₀ * h) • B.w₀) :=
        lt_of_le_of_ne hw_causal.2 fun h0 => by
          have hlt1 := hseg 1 ⟨zero_le_one, le_rfl⟩
          simp only [sub_self, zero_mul, one_mul, zero_add] at hlt1
          have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor x hx) (B.hT_time x hx)
            (le_of_lt hlt1) h0.symm
          rw [hv0] at hlt1; simp at hlt1
      let ψ : ℝ → ℝ := fun θ =>
        B.g x (B.T x) (d + ((1 - θ) * (η * q) + θ * (α₀ * h)) • B.w₀)
      have hψc : ContinuousOn ψ (Icc 0 1) :=
        ((B.g x (B.T x)).toContinuousLinearMap.continuous.comp
          (continuous_const.add ((((continuous_const.sub continuous_id).mul
            continuous_const).add (continuous_id.mul continuous_const)).smul
            continuous_const))).continuousOn
      have hne : ∀ θ ∈ Icc (0 : ℝ) 1, ψ θ ≠ 0 := fun θ hθ h0 => by
        have hlt' := hseg θ hθ
        have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor x hx) (B.hT_time x hx)
          (le_of_lt hlt') h0
        rw [hv0] at hlt'; simp at hlt'
      by_contra hle
      have hψ0 : ψ 0 < 0 := lt_of_le_of_ne (not_lt.mp (by simpa [ψ] using hle))
        (hne 0 ⟨le_rfl, zero_le_one⟩)
      have hψ1 : 0 < ψ 1 := by simpa [ψ] using hw_pos
      rcases intermediate_value_Icc zero_le_one hψc ⟨le_of_lt hψ0, le_of_lt hψ1⟩ with
        ⟨θ, hθ, h0⟩
      exact hne θ hθ h0
  have hseg_x : ∀ θ ∈ Icc (0 : ℝ) 1,
      B.g (x + (η * (θ * φ)) • B.w₀) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀) < 0 := by
    intro θ hθ
    have hθφ : |θ * φ| ≤ μE := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)).trans (by simpa using hφ)
    have hpdθ := B.pos_drift_quad hx (hxθ θ hθ) hd hθφ hμE hq hη hη_κE hpe
    have hnn : 0 ≤ q * B.κ / 2 * η * ‖d‖ := by positivity
    have hcpos : 0 < B.c₀ * q ^ 2 * η ^ 2 := by positivity
    linarith
  let ψ : ℝ → ℝ := fun θ =>
    B.g (x + (η * (θ * φ)) • B.w₀) (B.T (x + (η * (θ * φ)) • B.w₀)) (d + (η * q) • B.w₀)
  have hxc : Continuous fun θ : ℝ => x + (η * (θ * φ)) • B.w₀ :=
    continuous_const.add ((continuous_const.mul
      (continuous_id.mul continuous_const)).smul continuous_const)
  have hψc : ContinuousOn ψ (Icc 0 1) :=
    B.hg_cont.comp (hxc.continuousOn.prodMk
      ((B.hT_cont.comp hxc.continuousOn hxθ).prodMk continuousOn_const))
      fun θ hθ => ⟨hxθ θ hθ, trivial⟩
  have hne : ∀ θ ∈ Icc (0 : ℝ) 1, ψ θ ≠ 0 := fun θ hθ h0 => by
    have hlt' := hseg_x θ hθ
    have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor _ (hxθ θ hθ))
      (B.hT_time _ (hxθ θ hθ)) (le_of_lt hlt') h0
    rw [hv0] at hlt'; simp at hlt'
  by_contra hle
  have hψ1 : ψ 1 < 0 := lt_of_le_of_ne (not_lt.mp (by simpa [ψ] using hle))
    (hne 1 ⟨zero_le_one, le_rfl⟩)
  have hψ0 : 0 < ψ 0 := by simpa [ψ] using hpos_0
  rcases intermediate_value_Icc' zero_le_one hψc ⟨le_of_lt hψ1, le_of_lt hψ0⟩ with
    ⟨θ, hθ, h0⟩
  exact hne θ hθ h0

lemma LocalBoxData.pair_err_bound {n : ℕ} (B : LocalBoxData n)
    {α₀ h : ℝ} {x d : Vec n}
    (hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hα₀ : 0 < α₀) (hh : 0 < h)
    (hw1 : B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) ≤ 0)
    (hw2 : 0 ≤ B.g x (B.T x) (d + (α₀ * h) • B.w₀)) :
    B.κ * ‖d‖ - α₀ * (B.κ + B.Mg) * h ≤ -(B.g x d B.w₀) := by
  have hp := B.hw_pair x hx _ hw1 hw2
  have hn : ‖d‖ ≤ ‖d + (α₀ * h) • B.w₀‖ + α₀ * h := by
    have h1 := norm_sub_le (d + (α₀ * h) • B.w₀) ((α₀ * h) • B.w₀)
    rw [add_sub_cancel_right, norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos hα₀ hh)] at h1
    exact h1
  have hkm := mul_le_mul_of_nonneg_left hn (le_of_lt B.hκ)
  have hb := (abs_le.mp (B.hg_bound x hx B.w₀ B.w₀)).1
  rw [B.hw_norm, mul_one, mul_one] at hb
  have hbm := mul_le_mul_of_nonneg_left hb (le_of_lt (mul_pos hα₀ hh))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hp
  linarith [show B.κ * (‖d + (α₀ * h) • B.w₀‖ + α₀ * h) =
      B.κ * ‖d + (α₀ * h) • B.w₀‖ + B.κ * (α₀ * h) by ring,
    show α₀ * (B.κ + B.Mg) * h = B.κ * (α₀ * h) + α₀ * h * B.Mg by ring]

lemma LocalBoxData.gw_diff_bound {n : ℕ} (B : LocalBoxData n)
    {L₀ α₀ h : ℝ} {x d : Vec n}
    (hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hα₀ : 0 < α₀) (hd : ‖d‖ ≤ L₀) (hh : 0 < h) (hαh : α₀ * h ≤ 1) :
    |B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) - B.g x d d| ≤
      (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) * h := by
  have hBMg := B.hMg
  have hsym := lorentz_symm (B.hg_lor x hx) B.w₀ d
  have hexp : B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) - B.g x d d =
      2 * (α₀ * h) * B.g x d B.w₀ + (α₀ * h) ^ 2 * B.g x B.w₀ B.w₀ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  have hb1 := B.hg_bound x hx d B.w₀; rw [B.hw_norm, mul_one] at hb1
  have hb2 := B.hg_bound x hx B.w₀ B.w₀; rw [B.hw_norm, mul_one, mul_one] at hb2
  have h1 : |2 * (α₀ * h) * B.g x d B.w₀| ≤ 2 * α₀ * B.Mg * (L₀ + 1) * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (α₀ * h))]
    have hm := hb1.trans (mul_le_mul_of_nonneg_left
      (show ‖d‖ ≤ L₀ + 1 by linarith only [hd]) (le_of_lt hBMg))
    have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (α₀ * h))
    linarith [show 2 * (α₀ * h) * (B.Mg * (L₀ + 1)) = 2 * α₀ * B.Mg * (L₀ + 1) * h by ring]
  have h2 : |(α₀ * h) ^ 2 * B.g x B.w₀ B.w₀| ≤ α₀ * B.Mg * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (α₀ * h) ^ 2)]
    have hm1 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (α₀ * h))
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (le_of_lt hh) hαh) (by positivity : 0 ≤ α₀ * B.Mg)
    linarith [show (α₀ * h) ^ 2 * B.Mg = α₀ * B.Mg * ((α₀ * h) * h) by ring]
  rw [hexp]
  linarith [abs_add_le (2 * (α₀ * h) * B.g x d B.w₀) ((α₀ * h) ^ 2 * B.g x B.w₀ B.w₀)]

lemma LocalBoxData.neg_drift_quad {n : ℕ} (B : LocalBoxData n)
    {L₀ T₁ α₀ h₁ η φ θ : ℝ} {x d : Vec n}
    (hT₁ : 0 < T₁) (hα₀ : 0 < α₀) (hh₁ : 0 < h₁) (hαh : α₀ * h₁ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hθ : θ ∈ Icc (0 : ℝ) 1) (hφ : |φ| ≤ T₁) (hd : ‖d‖ ≤ L₀)
    (hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hxθ : x + (θ * η * φ) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :
    -(B.g x (d + (α₀ * h₁) • B.w₀) (d + (α₀ * h₁) • B.w₀)) -
      (B.Cg * T₁ * (L₀ + 1) ^ 2 + 2 * B.Mg * (L₀ + 1) + B.Mg) * (θ * η) -
      (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) * h₁ ≤
      -(B.g (x + (θ * η * φ) • B.w₀) (d + (θ * η * (-1)) • B.w₀)
          (d + (θ * η * (-1)) • B.w₀)) := by
  have hBCg := B.hCg; have hBMg := B.hMg
  let x' := x + (θ * η * φ) • B.w₀
  have hθη : 0 ≤ θ * η := mul_nonneg hθ.1 (le_of_lt hη)
  have hθη1 : θ * η ≤ 1 := mul_le_one₀ hθ.2 (le_of_lt hη) hη1
  have hsym := lorentz_symm (B.hg_lor x' hxθ) B.w₀ d
  have hexp : B.g x' (d + (θ * η * (-1)) • B.w₀) (d + (θ * η * (-1)) • B.w₀) =
      B.g x' d d - 2 * (θ * η) * B.g x' d B.w₀ + (θ * η) ^ 2 * B.g x' B.w₀ B.w₀ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  have hdx : ‖x' - x‖ ≤ θ * η * T₁ := by
    dsimp [x']; rw [add_sub_cancel_left, norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hθη]
    exact mul_le_mul_of_nonneg_left hφ hθη
  have hdn : ‖d‖ * ‖d‖ ≤ (L₀ + 1) ^ 2 := by
    rw [sq]; exact mul_self_le_mul_self (norm_nonneg d) (by linarith)
  have hb1 : B.g x' d d - B.g x d d ≤ B.Cg * T₁ * (L₀ + 1) ^ 2 * (θ * η) := by
    have hl := (abs_le.mp (B.hg_lip x' hxθ x hx d d)).2
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hdx (le_of_lt hBCg)) hdn
      (by positivity) (by positivity)
    linarith [show B.Cg * ‖x' - x‖ * ‖d‖ * ‖d‖ = (B.Cg * ‖x' - x‖) * (‖d‖ * ‖d‖) by ring,
      show (B.Cg * (θ * η * T₁)) * (L₀ + 1) ^ 2 = B.Cg * T₁ * (L₀ + 1) ^ 2 * (θ * η) by ring]
  have hb2 : -(2 * (θ * η) * B.g x' d B.w₀) ≤ 2 * B.Mg * (L₀ + 1) * (θ * η) := by
    have hb := (abs_le.mp (B.hg_bound x' hxθ d B.w₀)).1; rw [B.hw_norm, mul_one] at hb
    have hm := mul_le_mul_of_nonneg_left (show ‖d‖ ≤ L₀ + 1 by linarith) (le_of_lt hBMg)
    nlinarith only [hb, hm, hθη]
  have hb3 : (θ * η) ^ 2 * B.g x' B.w₀ B.w₀ ≤ B.Mg * (θ * η) := by
    have hb := (abs_le.mp (B.hg_bound x' hxθ B.w₀ B.w₀)).2
    rw [B.hw_norm, mul_one, mul_one] at hb
    have hm1 := mul_le_mul_of_nonneg_left hb (sq_nonneg (θ * η))
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hθη hθη1) (le_of_lt hBMg)
    linarith [show (θ * η) ^ 2 * B.Mg = (θ * η * (θ * η)) * B.Mg by ring,
      show B.Mg * (θ * η) = (θ * η) * B.Mg by ring]
  have hgw := (abs_le.mp (B.gw_diff_bound hx hα₀ hd hh₁ hαh)).1
  linarith

lemma sqrt_sub_sub_ge {g₀ σ₀ a b : ℝ} (hσ₀ : 0 < σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : σ₀ ≤ Real.sqrt g₀) (hc : 0 ≤ g₀ - a - b) :
    Real.sqrt g₀ - a / σ₀ - Real.sqrt b ≤ Real.sqrt (g₀ - a - b) := by
  have hcm : 0 ≤ g₀ - a := by linarith
  have hg₀ : 0 ≤ g₀ := by linarith
  have h1 : Real.sqrt g₀ - Real.sqrt (g₀ - a) ≤ a / σ₀ := by
    rw [le_div_iff₀ hσ₀]
    have hnn : 0 ≤ Real.sqrt g₀ - Real.sqrt (g₀ - a) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hden : σ₀ ≤ Real.sqrt g₀ + Real.sqrt (g₀ - a) :=
      by linarith [Real.sqrt_nonneg (g₀ - a)]
    refine (mul_le_mul_of_nonneg_left hden hnn).trans (le_of_eq ?_)
    nlinarith [Real.sq_sqrt hg₀, Real.sq_sqrt hcm]
  have h2 : Real.sqrt (g₀ - a) ≤ Real.sqrt (g₀ - a - b) + Real.sqrt b := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hnn : 0 ≤ Real.sqrt (g₀ - a - b) * Real.sqrt b := by positivity
    nlinarith [Real.sq_sqrt hc, Real.sq_sqrt hb, hnn]
  linarith

lemma LocalBoxData.seg_slip_bound {n : ℕ} (B : LocalBoxData n)
    {a b vmax : ℝ} {x₀ v : Vec n} {yt : ℝ → Vec n}
    (hab : a ≤ b) (hvmax : 0 < vmax) (hvn : ‖v‖ ≤ vmax)
    (hseg : ∀ s ∈ Icc a b, yt s = x₀ + (s - a) • v)
    (hmem : ∀ s ∈ Icc a b, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hx₀ : x₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :
    ∀ s ∈ Icc a b, |B.g (yt s) v v - B.g x₀ v v| ≤ B.Cg * vmax ^ 3 * (b - a) := by
  intro s hs
  have hl := B.hg_lip (yt s) (hmem s hs) x₀ hx₀ v v
  have hdist : ‖yt s - x₀‖ ≤ (b - a) * vmax := by
    rw [hseg s hs, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact mul_le_mul (sub_le_sub_right hs.2 a) hvn (norm_nonneg v) (sub_nonneg.mpr hab)
  have h1 : B.Cg * ‖yt s - x₀‖ ≤ B.Cg * ((b - a) * vmax) :=
    mul_le_mul_of_nonneg_left hdist (le_of_lt B.hCg)
  have h2 : ‖v‖ * ‖v‖ ≤ vmax * vmax := mul_le_mul hvn hvn (norm_nonneg v) (le_of_lt hvmax)
  refine hl.trans ?_
  calc B.Cg * ‖yt s - x₀‖ * ‖v‖ * ‖v‖
      = (B.Cg * ‖yt s - x₀‖) * (‖v‖ * ‖v‖) := by ring
    _ ≤ (B.Cg * ((b - a) * vmax)) * (vmax * vmax) :=
        mul_le_mul h1 h2 (by positivity)
          (mul_nonneg (le_of_lt B.hCg) (mul_nonneg (sub_nonneg.mpr hab) (le_of_lt hvmax)))
    _ = B.Cg * vmax ^ 3 * (b - a) := by ring

lemma LocalBoxData.seg_integral_ge {n : ℕ} (B : LocalBoxData n)
    {a b c : ℝ} {v : Vec n} {yt : ℝ → Vec n} (hab : a ≤ b)
    (hseg : ∀ s ∈ Icc a b, yt s = yt a + (s - a) • v)
    (hmem : ∀ s ∈ Icc a b, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hsc : ∀ s ∈ Icc a b, c ≤ -(B.g (yt s) v v)) :
    (b - a) * Real.sqrt c ≤ ∫ s in a..b, Real.sqrt (-(B.g (yt s) v v)) := by
  have hconst : (b - a) * Real.sqrt c = ∫ _ in a..b, Real.sqrt c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  have hyt_c : ContinuousOn yt (Icc a b) :=
    (continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)).congr hseg
  have hgc : ContinuousOn (fun s => Real.sqrt (-(B.g (yt s) v v))) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn
      ((B.hg_cont.comp (hyt_c.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs => ⟨hmem s hs, trivial⟩).neg)
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hgc.intervalIntegrable_of_Icc hab) fun s hs => Real.sqrt_le_sqrt (hsc s hs)

lemma LocalBoxData.seg_past_of_node {n : ℕ} (B : LocalBoxData n)
    {a b : ℝ} {v : Vec n} {yt : ℝ → Vec n}
    (hseg : ∀ s ∈ Icc a b, yt s = yt a + (s - a) • v)
    (hmem : ∀ s ∈ Icc a b, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hneg : ∀ s ∈ Icc a b, B.g (yt s) v v < 0)
    (hpos0 : 0 < B.g (yt a) (B.T (yt a)) v) :
    ∀ s ∈ Icc a b, B.g (yt s) v v < 0 ∧ 0 < B.g (yt s) (B.T (yt s)) v := by
  intro s hs
  refine ⟨hneg s hs, ?_⟩
  let ψ : ℝ → ℝ := fun u => B.g (yt u) (B.T (yt u)) v
  have hyt_c : ContinuousOn yt (Icc a s) :=
    (continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)).congr
      fun u hu => hseg u ⟨hu.1, hu.2.trans hs.2⟩
  have hψ_c : ContinuousOn ψ (Icc a s) :=
    B.hg_cont.comp (hyt_c.prodMk
      ((B.hT_cont.comp hyt_c fun u hu => hmem u ⟨hu.1, hu.2.trans hs.2⟩).prodMk
        continuousOn_const)) fun u hu => ⟨hmem u ⟨hu.1, hu.2.trans hs.2⟩, trivial⟩
  have hψ0 : 0 < ψ a := hpos0
  by_contra hle
  have hne : ∀ u ∈ Icc a s, ψ u ≠ 0 := fun u hu h0 => by
    have hm := hmem u ⟨hu.1, hu.2.trans hs.2⟩
    have hlt := hneg u ⟨hu.1, hu.2.trans hs.2⟩
    have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor _ hm) (B.hT_time _ hm)
      (le_of_lt hlt) h0
    simp [hv0] at hlt
  have hψs : ψ s < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne s ⟨hs.1, le_rfl⟩)
  rcases intermediate_value_Icc' hs.1 hψ_c ⟨le_of_lt hψs, le_of_lt hψ0⟩ with ⟨u, hu, hu0⟩
  exact hne u hu hu0

lemma LocalBoxData.build_variation_grid {n : ℕ} (B : LocalBoxData n)
    {L₀ T₁ T₂ η μE qmax : ℝ} {M : ℕ} {y : ℝ → Vec n}
    {q₁ : Fin (M + 1) → ℝ} {φ₁ : ℕ → ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hη : 0 < η) (hη_lt1 : η ≤ 1) (hη_r : η * T₁ ≤ B.r / 2)
    (hμE_le : μE ≤ T₁)
    (hy_mem : ∀ s ∈ Icc 0 (T₁ + T₂), y s ∈ Metric.closedBall B.z B.r ∩ HalfSpace n)
    (hy_lip : ∀ s ∈ Icc 0 (T₁ + T₂), ∀ t ∈ Icc 0 (T₁ + T₂), ‖y t - y s‖ ≤ L₀ * |t - s|)
    (hφ₁_0 : φ₁ 0 = 0)
    (hφ₁_step : ∀ j : Fin (M + 1), φ₁ (j.1 + 1) = φ₁ j.1 + T₁ / (M + 1 : ℝ) * q₁ j)
    (hφ₁_abs : ∀ i ≤ M + 1, |φ₁ i| ≤ μE)
    (hMdrop_pos : 0 < -(φ₁ (M + 1)))
    (hq₁_le : ∀ j : Fin (M + 1), |q₁ j| ≤ qmax)
    (hρ_le : (-(φ₁ (M + 1))) / T₂ ≤ qmax) :
    let h₁ := T₁ / (M + 1 : ℝ)
    let h₂ := T₂ / (M + 1 : ℝ)
    let Mdrop := -(φ₁ (M + 1))
    let ρ := Mdrop / T₂
    let d₁ : Fin (M + 1) → Vec n := fun j =>
      h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁))
    let d₂ : Fin (M + 1) → Vec n := fun j =>
      h₂⁻¹ • (y (T₁ + ((j.1 : ℝ) + 1) * h₂) - y (T₁ + (j.1 : ℝ) * h₂))
    let k : ℕ := 2 * (M + 1) - 1
    ∃ (pts : Fin (k + 2) → ℝ) (vel : Fin (k + 1) → Vec n)
      (node : ℕ → Vec n) (yt : ℝ → Vec n),
      k + 1 = 2 * (M + 1) ∧
      pts 0 = 0 ∧ pts (Fin.last (k + 1)) = T₁ + T₂ ∧ StrictMono pts ∧
      yt 0 = y 0 ∧ yt (T₁ + T₂) = y (T₁ + T₂) ∧
      (∀ j : Fin (k + 1), pts j.succ - pts j.castSucc = if j.1 < M + 1 then h₁ else h₂) ∧
      (∀ j : Fin (k + 1), vel j = if hj : j.1 < M + 1 then
        d₁ ⟨j.1, hj⟩ + (η * q₁ ⟨j.1, hj⟩) • B.w₀ else
        d₂ ⟨j.1 - (M + 1), by omega⟩ + (η * ρ) • B.w₀) ∧
      (∀ j : Fin (k + 1), node j.1 = if j.1 < M + 1 then
        y ((j.1 : ℝ) * h₁) + (η * φ₁ j.1) • B.w₀ else
        y (T₁ + ((j.1 - (M + 1) : ℕ) : ℝ) * h₂) +
          (η * (-Mdrop + ((j.1 - (M + 1) : ℕ) : ℝ) * h₂ * ρ)) • B.w₀) ∧
      (∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        yt s = node j.1 + (s - pts j.castSucc) • vel j) ∧
      (∀ j : Fin (k + 1), yt (pts j.castSucc) = node j.1) ∧
      (∀ j : Fin (k + 1), node j.1 ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) ∧
      (∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) ∧
      (∀ s ∈ Icc 0 (T₁ + T₂), ∃ j : Fin (k + 1), s ∈ Icc (pts j.castSucc) (pts j.succ)) ∧
      (∀ j : Fin (k + 1), ‖vel j‖ ≤ L₀ + qmax) := by
  intro h₁ h₂ Mdrop ρ d₁ d₂ k
  have hBr := B.hr
  have hMp : 0 < (M + 1 : ℝ) := by positivity
  have hh₁_pos : 0 < h₁ := div_pos hT₁ hMp
  have hh₂_pos : 0 < h₂ := div_pos hT₂ hMp
  have hρ_pos : 0 < ρ := div_pos hMdrop_pos hT₂
  have hMdrop_le : Mdrop ≤ μE := (le_abs_self Mdrop).trans
    (by simpa only [Mdrop, abs_neg] using hφ₁_abs (M + 1) le_rfl)
  have ht₁_mem : ∀ i ≤ M + 1, (i : ℝ) * h₁ ∈ Icc 0 (T₁ + T₂) := fun i hi => by
    have hi' : (i : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hi
    have hle : (i : ℝ) * h₁ ≤ T₁ := by
      dsimp [h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp, mul_comm T₁]
      exact mul_le_mul_of_nonneg_right hi' (le_of_lt hT₁)
    exact ⟨mul_nonneg (Nat.cast_nonneg i) (le_of_lt hh₁_pos), by linarith⟩
  have ht₂_mem : ∀ i ≤ M + 1, T₁ + (i : ℝ) * h₂ ∈ Icc 0 (T₁ + T₂) := fun i hi => by
    have hi' : (i : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hi
    have hle : (i : ℝ) * h₂ ≤ T₂ := by
      dsimp [h₂]; rw [← mul_div_assoc, div_le_iff₀ hMp, mul_comm T₂]
      exact mul_le_mul_of_nonneg_right hi' (le_of_lt hT₂)
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (le_of_lt hh₂_pos)], by linarith⟩
  have hd₁_norm : ∀ j : Fin (M + 1), ‖d₁ j‖ ≤ L₀ := fun j => by
    dsimp [d₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh₁_pos]
    have h1 := hy_lip _ (ht₁_mem j.1 (Nat.le_of_lt j.2)) _ (ht₁_mem (j.1 + 1) j.2)
    push_cast at h1
    rw [show ((j.1 : ℝ) + 1) * h₁ - (j.1 : ℝ) * h₁ = h₁ by ring, abs_of_pos hh₁_pos] at h1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hh₁_pos))).trans
      (by rw [mul_comm L₀ h₁, inv_mul_cancel_left₀ (ne_of_gt hh₁_pos)])
  have hd₂_norm : ∀ j : Fin (M + 1), ‖d₂ j‖ ≤ L₀ := fun j => by
    dsimp [d₂]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh₂_pos]
    have h1 := hy_lip _ (ht₂_mem j.1 (Nat.le_of_lt j.2)) _ (ht₂_mem (j.1 + 1) j.2)
    push_cast at h1
    rw [show T₁ + ((j.1 : ℝ) + 1) * h₂ - (T₁ + (j.1 : ℝ) * h₂) = h₂ by ring,
      abs_of_pos hh₂_pos] at h1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hh₂_pos))).trans
      (by rw [mul_comm L₀ h₂, inv_mul_cancel_left₀ (ne_of_gt hh₂_pos)])
  have hk1 : k + 1 = 2 * (M + 1) := by omega
  let ptsNat : ℕ → ℝ := fun i =>
    if i ≤ M + 1 then (i : ℝ) * h₁ else T₁ + ((i - (M + 1) : ℕ) : ℝ) * h₂
  let node : ℕ → Vec n := fun i =>
    if i ≤ M + 1 then y ((i : ℝ) * h₁) + (η * φ₁ i) • B.w₀
    else y (T₁ + ((i - (M + 1) : ℕ) : ℝ) * h₂) +
      (η * (-Mdrop + ((i - (M + 1) : ℕ) : ℝ) * h₂ * ρ)) • B.w₀
  have hpts_0 : ptsNat 0 = 0 := by simp [ptsNat]
  have hpts_M : ptsNat (M + 1) = T₁ := by
    simp only [ptsNat, le_rfl, ↓reduceIte]; push_cast; dsimp [h₁]
    exact mul_div_cancel₀ T₁ (ne_of_gt hMp)
  have hpts_end : ptsNat (2 * (M + 1)) = T₁ + T₂ := by
    have hnot : ¬ 2 * (M + 1) ≤ M + 1 := by omega
    have hsub : 2 * (M + 1) - (M + 1) = M + 1 := by omega
    simp only [ptsNat, hnot, ↓reduceIte, hsub]; push_cast; dsimp [h₂]
    rw [mul_div_cancel₀ T₂ (ne_of_gt hMp)]
  have hpts_step : ∀ i < 2 * (M + 1),
      ptsNat (i + 1) - ptsNat i = if i < M + 1 then h₁ else h₂ := fun i _ => by
    by_cases hlt : i < M + 1
    · have h1 : i ≤ M + 1 := Nat.le_of_lt hlt; have h2 : i + 1 ≤ M + 1 := hlt
      simp only [ptsNat, h1, h2, hlt, ↓reduceIte]; push_cast; ring
    · rw [if_neg hlt]
      have hnot2 : ¬ i + 1 ≤ M + 1 := by omega
      by_cases heq : i = M + 1
      · subst heq; rw [hpts_M]
        simp [ptsNat, hnot2, show M + 1 + 1 - (M + 1) = 1 by omega]
      · have hnot1 : ¬ i ≤ M + 1 := by omega
        have hsub : ((i + 1 - (M + 1) : ℕ) : ℝ) = ((i - (M + 1) : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - (M + 1) = (i - (M + 1)) + 1 by omega]; push_cast; rfl
        simp only [ptsNat, hnot1, hnot2, ↓reduceIte, hsub]; ring
  have hpts_strict : StrictMonoOn ptsNat (Iic (2 * (M + 1))) := fun a _ b hb hab => by
    have hrec : ∀ d : ℕ, a + d < 2 * (M + 1) → ptsNat a < ptsNat (a + d + 1) := by
      intro d hd; induction d with
      | zero =>
        have hs := hpts_step a (by simpa using hd)
        by_cases h : a < M + 1
        · rw [if_pos h] at hs; linarith only [hs, hh₁_pos]
        · rw [if_neg h] at hs; linarith only [hs, hh₂_pos]
      | succ d ih =>
        have h1 := ih (by omega); have hs := hpts_step (a + d + 1) (by omega)
        by_cases h : a + d + 1 < M + 1
        · rw [if_pos h] at hs
          have h2 : ptsNat (a + d + 1) < ptsNat (a + d + 1 + 1) := by
            linarith only [hs, hh₁_pos]
          exact h1.trans h2
        · rw [if_neg h] at hs
          have h2 : ptsNat (a + d + 1) < ptsNat (a + d + 1 + 1) := by
            linarith only [hs, hh₂_pos]
          exact h1.trans h2
    rw [show b = a + (b - a - 1) + 1 by omega]
    exact hrec (b - a - 1) (by have : b ≤ 2 * (M + 1) := hb; omega)
  let pts : Fin (k + 2) → ℝ := fun i => ptsNat i.1
  have hpts_mono : StrictMono pts := fun i j hij =>
    hpts_strict (show i.1 ≤ 2 * (M + 1) by omega) (show j.1 ≤ 2 * (M + 1) by omega) hij
  let vel : Fin (k + 1) → Vec n := fun j =>
    if hj : j.1 < M + 1 then d₁ ⟨j.1, hj⟩ + (η * q₁ ⟨j.1, hj⟩) • B.w₀
    else d₂ ⟨j.1 - (M + 1), by omega⟩ + (η * ρ) • B.w₀
  have hnode_def : ∀ j : Fin (k + 1), node j.1 = if j.1 < M + 1 then
      y ((j.1 : ℝ) * h₁) + (η * φ₁ j.1) • B.w₀ else
      y (T₁ + ((j.1 - (M + 1) : ℕ) : ℝ) * h₂) +
        (η * (-Mdrop + ((j.1 - (M + 1) : ℕ) : ℝ) * h₂ * ρ)) • B.w₀ := fun j => by
    by_cases hj : j.1 < M + 1
    · simp [node, hj, Nat.le_of_lt hj]
    · rw [if_neg hj]
      by_cases heq : j.1 = M + 1
      · simp only [node, heq, le_rfl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        rw [show ((M + 1 : ℕ) : ℝ) * h₁ = T₁ by
          push_cast; dsimp [h₁]; exact mul_div_cancel₀ T₁ (ne_of_gt hMp)]
        simp only [Mdrop, neg_neg]
      · have hnot : ¬ j.1 ≤ M + 1 := by omega
        simp [node, hnot]
  have hnode_step : ∀ j : Fin (k + 1),
      node (j.1 + 1) = node j.1 + (ptsNat (j.1 + 1) - ptsNat j.1) • vel j := fun j => by
    rw [hpts_step j.1 (by omega)]
    by_cases hlt : j.1 < M + 1
    · have h1 : j.1 ≤ M + 1 := Nat.le_of_lt hlt; have h2 : j.1 + 1 ≤ M + 1 := hlt
      simp only [hlt, ↓reduceIte, ↓reduceDIte, vel, node, h1, h2, hφ₁_step ⟨j.1, hlt⟩, d₁]
      push_cast
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hh₁_pos), one_smul, smul_smul,
        show η * (φ₁ j.1 + h₁ * q₁ ⟨j.1, hlt⟩) =
          η * φ₁ j.1 + h₁ * (η * q₁ ⟨j.1, hlt⟩) by ring, add_smul]; abel
    · have hnot2 : ¬ j.1 + 1 ≤ M + 1 := by omega
      let i : Fin (M + 1) := ⟨j.1 - (M + 1), by omega⟩
      have hsub2 : j.1 + 1 - (M + 1) = i.1 + 1 := by dsimp [i]; omega
      have hnj := hnode_def j; rw [if_neg hlt] at hnj
      simp only [hlt, ↓reduceIte, ↓reduceDIte, vel, hnj, node, hnot2, hsub2, d₂]
      push_cast
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hh₂_pos), one_smul, smul_smul,
        show η * (-Mdrop + ((i.1 : ℝ) + 1) * h₂ * ρ) =
          η * (-Mdrop + (i.1 : ℝ) * h₂ * ρ) + h₂ * (η * ρ) by ring, add_smul]; abel
  have hnode_0 : node 0 = y 0 := by simp [node, hφ₁_0]
  have hnode_end : node (2 * (M + 1)) = y (T₁ + T₂) := by
    have hnot : ¬ 2 * (M + 1) ≤ M + 1 := by omega
    have hsub : 2 * (M + 1) - (M + 1) = M + 1 := by omega
    simp only [node, hnot, ↓reduceIte, hsub]
    have hT2 : ((M + 1 : ℕ) : ℝ) * h₂ = T₂ := by
      push_cast; dsimp [h₂]; exact mul_div_cancel₀ T₂ (ne_of_gt hMp)
    rw [hT2, show -Mdrop + T₂ * ρ = 0 by
      dsimp [ρ]; rw [mul_div_cancel₀ _ (ne_of_gt hT₂)]; ring, mul_zero, zero_smul, add_zero]
  let segIdx : ℝ → Fin (k + 1) := fun s =>
    if hex : ∃ j : Fin (k + 1), s ≤ pts j.succ then
      Finset.min' (Finset.univ.filter fun j : Fin (k + 1) => s ≤ pts j.succ)
        (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    else ⟨k, Nat.lt_succ_self k⟩
  let yt : ℝ → Vec n := fun s => node (segIdx s).1 + (s - pts (segIdx s).castSucc) • vel (segIdx s)
  have hyt_seg : ∀ (j : Fin (k + 1)) (s : ℝ), s ∈ Icc (pts j.castSucc) (pts j.succ) →
      yt s = node j.1 + (s - pts j.castSucc) • vel j := fun j s hs => by
    have hex : ∃ i : Fin (k + 1), s ≤ pts i.succ := ⟨j, hs.2⟩
    let j₀ := segIdx s
    have hj₀_mem : s ≤ pts j₀.succ := by
      have hm : j₀ ∈ Finset.univ.filter fun i : Fin (k + 1) => s ≤ pts i.succ := by
        dsimp [j₀, segIdx]; rw [dif_pos hex]; exact Finset.min'_mem _ _
      exact (Finset.mem_filter.mp hm).2
    have hj₀_le : j₀ ≤ j := by
      dsimp [j₀, segIdx]; rw [dif_pos hex]
      exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs.2⟩)
    rcases eq_or_lt_of_le hj₀_le with heq | hlt
    · change node j₀.1 + (s - pts j₀.castSucc) • vel j₀ = _; rw [heq]
    · have hple : pts j₀.succ ≤ pts j.castSucc := hpts_mono.monotone hlt
      have hseq : s = pts j.castSucc := le_antisymm (hj₀_mem.trans hple) hs.1
      have hseq' : s = pts j₀.succ := le_antisymm hj₀_mem (hple.trans hs.1)
      have hnat : j₀.1 + 1 = j.1 := congr_arg Fin.val
        (hpts_mono.injective (hseq'.symm.trans hseq))
      change node j₀.1 + (s - pts j₀.castSucc) • vel j₀ = _
      rw [hseq, sub_self, zero_smul, add_zero, ← hseq, hseq']
      have hst : node (j₀.1 + 1) = node j₀.1 + (pts j₀.succ - pts j₀.castSucc) • vel j₀ :=
        hnode_step j₀
      rw [hnat] at hst; exact hst.symm
  have hyt_node : ∀ j : Fin (k + 1), yt (pts j.castSucc) = node j.1 := fun j => by
    rw [hyt_seg j _ ⟨le_rfl, le_of_lt (hpts_mono j.castSucc_lt_succ)⟩,
      sub_self, zero_smul, add_zero]
  have hpts_last : pts (Fin.last (k + 1)) = T₁ + T₂ := by
    change ptsNat (k + 1) = T₁ + T₂; rw [hk1, hpts_end]
  have hpts_first : pts 0 = 0 := hpts_0
  have hyt_0 : yt 0 = y 0 := by
    have := hyt_node 0; change yt (pts 0) = node 0 at this
    rwa [hpts_first, hnode_0] at this
  have hyt_end : yt (T₁ + T₂) = y (T₁ + T₂) := by
    let jl : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hjl : jl.succ = Fin.last (k + 1) := Fin.ext rfl
    have h1 := hyt_seg jl (pts jl.succ) ⟨le_of_lt (hpts_mono jl.castSucc_lt_succ), le_rfl⟩
    have h2 : yt (pts jl.succ) = y (T₁ + T₂) := by
      rw [h1, (show node jl.1 + (pts jl.succ - pts jl.castSucc) • vel jl = node (jl.1 + 1) from
        (hnode_step jl).symm), hk1, hnode_end]
    rwa [hjl, hpts_last] at h2
  have hnode_mem : ∀ i ≤ 2 * (M + 1),
      node i ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun i hi => by
    have haux : ∀ (x : Vec n) (φv : ℝ), x ∈ Metric.closedBall B.z B.r ∩ HalfSpace n →
        |φv| ≤ μE → x + (η * φv) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
      intro x φv hx hφv
      have habs : |η * φv| ≤ B.r / 2 := by
        rw [abs_mul, abs_of_pos hη]
        exact (mul_le_mul_of_nonneg_left (hφv.trans hμE_le) (le_of_lt hη)).trans hη_r
      have hcb : x + (η * φv) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hx1 : ‖x - B.z‖ ≤ B.r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
        rw [show x + (η * φv) • B.w₀ - B.z = (x - B.z) + (η * φv) • B.w₀ by abel]
        have hn := norm_add_le (x - B.z) ((η * φv) • B.w₀)
        rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs] at hn; linarith
      exact ⟨hcb, B.hw_preserve x
        ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩ (η * φv) hcb⟩
    by_cases hle : i ≤ M + 1
    · simp only [node, hle, ↓reduceIte]
      exact haux _ _ (hy_mem _ (ht₁_mem i hle)) (hφ₁_abs i hle)
    · simp only [node, hle, ↓reduceIte]
      have hsub : i - (M + 1) ≤ M + 1 := by omega
      have hleT : ((i - (M + 1) : ℕ) : ℝ) * h₂ ≤ T₂ := by
        have hc : ((i - (M + 1) : ℕ) : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hsub
        dsimp [h₂]; rw [← mul_div_assoc, div_le_iff₀ hMp, mul_comm T₂]
        exact mul_le_mul_of_nonneg_right hc (le_of_lt hT₂)
      have hleM : ((i - (M + 1) : ℕ) : ℝ) * h₂ * ρ ≤ Mdrop :=
        (mul_le_mul_of_nonneg_right hleT (le_of_lt hρ_pos)).trans
          (by dsimp [ρ]; exact le_of_eq (mul_div_cancel₀ _ (ne_of_gt hT₂)))
      have hnn : 0 ≤ ((i - (M + 1) : ℕ) : ℝ) * h₂ * ρ := by positivity
      exact haux _ _ (hy_mem _ (ht₂_mem (i - (M + 1)) hsub))
        (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hch : Convex ℝ (HalfSpace n) := fun x hx x' hx' a b ha hb _ =>
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hx')
  have hconv : Convex ℝ (Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :=
    (convex_closedBall B.z (2 * B.r)).inter hch
  have hyt_mem_seg : ∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
      yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun j s hs => by
    have hlt := hpts_mono j.castSucc_lt_succ
    let θ := (s - pts j.castSucc) / (pts j.succ - pts j.castSucc)
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) (le_of_lt (sub_pos.mpr hlt)),
      (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hs.2])⟩
    have hEq : yt s = (1 - θ) • node j.1 + θ • node (j.1 + 1) := by
      rw [hyt_seg j s hs, hnode_step j]
      have hm : θ * (ptsNat (j.1 + 1) - ptsNat j.1) = s - pts j.castSucc :=
        div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))
      rw [← hm, sub_smul, one_smul, smul_add, smul_smul]; abel
    rw [hEq]
    exact hconv (hnode_mem j.1 (by omega)) (hnode_mem (j.1 + 1) (by omega))
      (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  have hcover : ∀ s ∈ Icc 0 (T₁ + T₂), ∃ j : Fin (k + 1),
      s ∈ Icc (pts j.castSucc) (pts j.succ) := fun s hs => by
    have hex : ∃ j : Fin (k + 1), s ≤ pts j.succ := ⟨⟨k, Nat.lt_succ_self k⟩, by
      have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.ext rfl
      rw [this, hpts_last]; exact hs.2⟩
    let S' := Finset.univ.filter fun j : Fin (k + 1) => s ≤ pts j.succ
    let j := Finset.min' S'
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem S' _)).2⟩
    by_cases hj0 : j.1 = 0
    · rw [show j.castSucc = 0 from Fin.ext hj0, hpts_first]; exact hs.1
    · let jp : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
      have hlt : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
      have hgt : pts jp.succ < s := not_le.mp fun hle =>
        not_le.mpr hlt (Finset.min'_le S' jp (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩))
      rw [show jp.succ = j.castSucc from Fin.ext (by dsimp [jp]; omega)] at hgt
      exact le_of_lt hgt
  have hvel_norm : ∀ j : Fin (k + 1), ‖vel j‖ ≤ L₀ + qmax := fun j => by
    dsimp [vel]; split_ifs with hlt
    · refine (norm_add_le _ _).trans ?_
      have hns : ‖(η * q₁ ⟨j.1, hlt⟩) • B.w₀‖ = η * |q₁ ⟨j.1, hlt⟩| := by
        rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
      rw [hns]
      linarith [hd₁_norm ⟨j.1, hlt⟩, mul_le_of_le_one_left (abs_nonneg (q₁ ⟨j.1, hlt⟩)) hη_lt1,
        hq₁_le ⟨j.1, hlt⟩]
    · refine (norm_add_le _ _).trans ?_
      have hns : ‖(η * ρ) • B.w₀‖ = η * ρ := by
        rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hη hρ_pos)]
      rw [hns]
      linarith [hd₂_norm ⟨j.1 - (M + 1), by omega⟩,
        mul_le_of_le_one_left (le_of_lt hρ_pos) hη_lt1]
  exact ⟨pts, vel, node, yt, hk1, hpts_0, hpts_last, hpts_mono, hyt_0, hyt_end,
    fun j => hpts_step j.1 (by omega), fun _ => rfl, hnode_def, hyt_seg, hyt_node,
    fun j => hnode_mem j.1 (by omega), hyt_mem_seg, hcover, hvel_norm⟩

lemma LocalBoxData.pos_drift_seg_step {n : ℕ} (B : LocalBoxData n)
    {L₀ α₀ h η μE q φ Slip Herr a b : ℝ} {x d : Vec n} {yt : ℝ → Vec n}
    (hα₀ : 0 < α₀) (hh : 0 < h) (hh_α : α₀ * h ≤ 1)
    (hη : 0 < η) (hμE : 0 < μE) (hq : 0 < q) (hq_ge : B.Cg * L₀ / B.κ * μE ≤ q)
    (hη_κE : η ≤ B.κ / (4 * B.Cg * μE)) (hd : ‖d‖ ≤ L₀) (hφ : |φ| ≤ μE)
    (hx0 : x ∈ Metric.closedBall B.z B.r ∩ HalfSpace n)
    (hxθ : ∀ θ ∈ Icc (0 : ℝ) 1,
      x + (η * (θ * φ)) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hw : B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) ≤ 0 ∧
      0 ≤ B.g x (B.T x) (d + (α₀ * h) • B.w₀))
    (hSlip : 0 < Slip) (hHerr : 0 < Herr)
    (hHerr_ge : 2 * η * q * (α₀ * (B.κ + B.Mg)) +
      (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) + Slip ≤ Herr)
    (hHerr_c : Herr * h ≤ B.c₀ * q ^ 2 * η ^ 2)
    (hlen : b - a = h)
    (hyt_seg : ∀ s ∈ Icc a b, yt s = yt a + (s - a) • (d + (η * q) • B.w₀))
    (hyt_a : yt a = x + (η * φ) • B.w₀)
    (hyt_mem : ∀ s ∈ Icc a b, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hslip : ∀ s ∈ Icc a b,
      |B.g (yt s) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀) -
        B.g (x + (η * φ) • B.w₀) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀)| ≤ Slip * h) :
    (∀ s ∈ Icc a b,
      B.g (yt s) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀) < 0 ∧
      0 < B.g (yt s) (B.T (yt s)) (d + (η * q) • B.w₀)) ∧
    h * Real.sqrt (-(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀))) -
      h * Real.sqrt (Herr * h) ≤
      ∫ s in a..b, Real.sqrt (-(B.g (yt s) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀))) ∧
    h * Real.sqrt (q * B.κ / 2) * Real.sqrt ‖d‖ * Real.sqrt η ≤
      ∫ s in a..b, Real.sqrt (-(B.g (yt s) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀))) := by
  have hBc₀ := B.hc₀; have hBκ := B.hκ; have hBMg := B.hMg; have hBr := B.hr
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg d).trans hd
  have hab : a ≤ b := by linarith
  have hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
    ⟨Metric.closedBall_subset_closedBall (by linarith) hx0.1, hx0.2⟩
  have hx1 : x + (η * φ) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
    simpa only [one_mul] using hxθ 1 ⟨zero_le_one, le_rfl⟩
  let Cp : ℝ := α₀ * (B.κ + B.Mg)
  let Cw : ℝ := 2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg
  have hpe : B.κ * ‖d‖ ≤ -(B.g x d B.w₀) + Cp * h := by
    have hp := B.pair_err_bound hx hα₀ hh hw.1 hw.2
    dsimp [Cp]; linarith only [hp]
  have hgw : -(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀)) ≤ -(B.g x d d) + Cw * h := by
    have hg := (abs_le.mp (B.gw_diff_bound hx hα₀ hd hh hh_α)).1
    dsimp [Cw]; linarith only [hg]
  have hpd := B.pos_drift_quad hx hx1 hd hφ hμE hq_ge hη hη_κE hpe
  have herr_tot : 2 * η * q * (Cp * h) + Cw * h + Slip * h ≤ Herr * h := by
    have hm := mul_le_mul_of_nonneg_right hHerr_ge (le_of_lt hh)
    linarith [show (2 * η * q * Cp + Cw + Slip) * h =
      2 * η * q * (Cp * h) + Cw * h + Slip * h by ring]
  have hc0_pos : 0 < B.c₀ * q ^ 2 * η ^ 2 := by positivity
  have hnn_d : 0 ≤ q * B.κ / 2 * η * ‖d‖ := by positivity
  have hgd : 0 ≤ -(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀)) := neg_nonneg.mpr hw.1
  let cval : ℝ := max (q * B.κ / 2 * η * ‖d‖ + B.c₀ * q ^ 2 * η ^ 2)
    (-(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀)) + B.c₀ * q ^ 2 * η ^ 2 - Herr * h)
  have hcval_pos : 0 < cval := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsc : ∀ s ∈ Icc a b,
      cval ≤ -(B.g (yt s) (d + (η * q) • B.w₀) (d + (η * q) • B.w₀)) := fun s hs => by
    have hsl := (abs_le.mp (hslip s hs)).2
    exact max_le (by linarith) (by linarith)
  have hpos0 : 0 < B.g (yt a) (B.T (yt a)) (d + (η * q) • B.w₀) := by
    rw [hyt_a]
    exact B.pos_drift_past hx0 hxθ hd hφ hμE hq hq_ge hη hη_κE hpe hgw hw
      (by linarith [mul_pos hSlip hh]) (by dsimp [Cp]; positivity) (by dsimp [Cw]; positivity)
  have hall := B.seg_past_of_node hyt_seg hyt_mem (fun s hs => by linarith [hsc s hs]) hpos0
  have hint := B.seg_integral_ge hab hyt_seg hyt_mem hsc
  rw [hlen] at hint
  refine ⟨hall, le_trans ?_ hint, le_trans ?_ hint⟩
  · have hsq : Real.sqrt (-(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀))) ≤
        Real.sqrt cval + Real.sqrt (Herr * h) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hs1 : Real.sqrt cval ^ 2 = cval := Real.sq_sqrt (le_of_lt hcval_pos)
      have hs2 : Real.sqrt (Herr * h) ^ 2 = Herr * h := Real.sq_sqrt (by positivity)
      have hc2 : -(B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀)) - Herr * h ≤ cval :=
        (by linarith : _ ≤ _).trans (le_max_right _ _)
      nlinarith only [hs1, hs2, hc2, Real.sqrt_nonneg cval, Real.sqrt_nonneg (Herr * h)]
    linarith [mul_le_mul_of_nonneg_left hsq (le_of_lt hh)]
  · have hsub : Real.sqrt (q * B.κ / 2) * Real.sqrt ‖d‖ * Real.sqrt η ≤ Real.sqrt cval := by
      rw [mul_assoc, ← Real.sqrt_mul (norm_nonneg d), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (le_trans ?_ (le_max_left _ _))
      linarith [show q * B.κ / 2 * (‖d‖ * η) = q * B.κ / 2 * η * ‖d‖ by ring]
    have hm := mul_le_mul_of_nonneg_left hsub (le_of_lt hh)
    linarith [show h * (Real.sqrt (q * B.κ / 2) * Real.sqrt ‖d‖ * Real.sqrt η) =
      h * Real.sqrt (q * B.κ / 2) * Real.sqrt ‖d‖ * Real.sqrt η by ring]

lemma LocalBoxData.neg_drift_seg_step {n : ℕ} (B : LocalBoxData n)
    {L₀ T₁ α₀ h₁ η σ₀ φ Slip Herr a b : ℝ} {x d : Vec n} {yt : ℝ → Vec n}
    (hT₁ : 0 < T₁) (hα₀ : 0 < α₀) (hh₁ : 0 < h₁) (hh₁_α : α₀ * h₁ ≤ 1)
    (hη : 0 < η) (hη_lt1 : η ≤ 1) (hσ₀ : 0 < σ₀) (hd : ‖d‖ ≤ L₀) (hφ : |φ| ≤ T₁)
    (hx : x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hxθ : ∀ θ ∈ Icc (0 : ℝ) 1,
      x + (θ * η * φ) • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hw : B.g x (d + (α₀ * h₁) • B.w₀) (d + (α₀ * h₁) • B.w₀) ≤ 0 ∧
      0 ≤ B.g x (B.T x) (d + (α₀ * h₁) • B.w₀))
    (hσ_ge : σ₀ ≤ Real.sqrt (-(B.g x (d + (α₀ * h₁) • B.w₀) (d + (α₀ * h₁) • B.w₀))))
    (hη_E : (B.Cg * T₁ * (L₀ + 1) ^ 2 + 2 * B.Mg * (L₀ + 1) + B.Mg) * η ≤ σ₀ ^ 2 / 4)
    (hHerr : 0 < Herr)
    (hHerr_ge : (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) + Slip ≤ Herr)
    (hSlip : 0 < Slip) (hHerr_h1 : Herr * h₁ ≤ σ₀ ^ 2 / 4)
    (hlen : b - a = h₁)
    (hyt_seg : ∀ s ∈ Icc a b, yt s = yt a + (s - a) • (d + (η * (-1)) • B.w₀))
    (hyt_a : yt a = x + (η * φ) • B.w₀)
    (hyt_mem : ∀ s ∈ Icc a b, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hslip : ∀ s ∈ Icc a b,
      |B.g (yt s) (d + (η * (-1)) • B.w₀) (d + (η * (-1)) • B.w₀) -
        B.g (x + (η * φ) • B.w₀) (d + (η * (-1)) • B.w₀) (d + (η * (-1)) • B.w₀)| ≤
        Slip * h₁) :
    let CE := B.Cg * T₁ * (L₀ + 1) ^ 2 + 2 * B.Mg * (L₀ + 1) + B.Mg
    (∀ s ∈ Icc a b,
      B.g (yt s) (d + (η * (-1)) • B.w₀) (d + (η * (-1)) • B.w₀) < 0 ∧
      0 < B.g (yt s) (B.T (yt s)) (d + (η * (-1)) • B.w₀)) ∧
    h₁ * Real.sqrt (-(B.g x (d + (α₀ * h₁) • B.w₀) (d + (α₀ * h₁) • B.w₀))) -
      h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁) ≤
      ∫ s in a..b,
        Real.sqrt (-(B.g (yt s) (d + (η * (-1)) • B.w₀) (d + (η * (-1)) • B.w₀))) := by
  intro CE
  have hBCg := B.hCg; have hBMg := B.hMg
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg d).trans hd
  have hab : a ≤ b := by linarith
  have hs0p : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  let w : Vec n := d + (α₀ * h₁) • B.w₀
  let Cw : ℝ := 2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg
  have hCE : 0 < CE := by dsimp [CE]; positivity
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  have hbase : ∀ θ ∈ Icc (0 : ℝ) 1,
      -(B.g x w w) - CE * (θ * η) - Cw * h₁ ≤
        -(B.g (x + (θ * η * φ) • B.w₀)
            (d + (θ * η * (-1)) • B.w₀) (d + (θ * η * (-1)) • B.w₀)) :=
    fun θ hθ => B.neg_drift_quad hT₁ hα₀ hh₁ hh₁_α hη hη_lt1 hθ hφ hd hx (hxθ θ hθ)
  have hσ2 : σ₀ ^ 2 ≤ -(B.g x w w) := by
    have h1 := mul_self_le_mul_self (le_of_lt hσ₀) hσ_ge
    rwa [← sq, Real.mul_self_sqrt (neg_nonneg.mpr hw.1)] at h1
  let cval : ℝ := -(B.g x w w) - CE * η - Herr * h₁
  have hcval_pos : σ₀ ^ 2 / 2 ≤ cval := by dsimp [cval]; linarith
  have hsc : ∀ s ∈ Icc a b,
      cval ≤ -(B.g (yt s) (d + (η * (-1)) • B.w₀) (d + (η * (-1)) • B.w₀)) := fun s hs => by
    have hb1 := hbase 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul] at hb1
    have hsl := (abs_le.mp (hslip s hs)).2
    have hcs := mul_le_mul_of_nonneg_right hHerr_ge (le_of_lt hh₁)
    dsimp [cval, Cw] at hb1 hcs ⊢
    linarith only [hb1, hsl, hcs]
  have hgw1 : -(Cw * h₁) ≤ B.g x w w - B.g x d d :=
    (abs_le.mp (B.gw_diff_bound hx hα₀ hd hh₁ hh₁_α)).1
  have hCw_h1 : Cw * h₁ ≤ Herr * h₁ :=
    mul_le_mul_of_nonneg_right (by dsimp [Cw]; linarith only [hHerr_ge, hSlip]) (le_of_lt hh₁)
  have hd_pos : 0 < B.g x (B.T x) d := by
    have hdi_neg : B.g x d d < -(σ₀ ^ 2 / 2) := by
      linarith only [hgw1, hσ2, hCw_h1, hHerr_h1, hs0p]
    have hd_hom : ∀ θ ∈ Icc (0 : ℝ) 1,
        B.g x (d + (θ * (α₀ * h₁)) • B.w₀) (d + (θ * (α₀ * h₁)) • B.w₀) < 0 := fun θ hθ => by
      rcases eq_or_lt_of_le hθ.1 with rfl | hθp
      · simp only [zero_mul, zero_smul, add_zero]; linarith only [hdi_neg, hs0p]
      · have hθh : 0 < θ * h₁ := mul_pos hθp hh₁
        have hθh_le : θ * h₁ ≤ h₁ := mul_le_of_le_one_left (le_of_lt hh₁) hθ.2
        have hbd := (abs_le.mp (B.gw_diff_bound hx hα₀ hd hθh
          ((mul_le_mul_of_nonneg_left hθh_le (le_of_lt hα₀)).trans hh₁_α))).2
        rw [show α₀ * (θ * h₁) = θ * (α₀ * h₁) by ring] at hbd
        have hcle : Cw * (θ * h₁) ≤ Cw * h₁ := mul_le_mul_of_nonneg_left hθh_le (le_of_lt hCw)
        dsimp [Cw] at hcle hbd
        linarith only [hbd, hcle, hgw1, hσ2, hCw_h1, hHerr_h1, hs0p]
    have hw_pos : 0 < B.g x (B.T x) w := lt_of_le_of_ne hw.2 fun h0 => by
      have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor x hx)
        (B.hT_time x hx) hw.1 h0.symm
      have hz : Real.sqrt (-(B.g x w w)) = 0 := by simp [w, hv0]
      linarith only [hσ₀, hσ_ge, hz]
    by_contra hle
    let ψ : ℝ → ℝ := fun θ => B.g x (B.T x) (d + (θ * (α₀ * h₁)) • B.w₀)
    have hψc : ContinuousOn ψ (Icc 0 1) :=
      ((B.g x (B.T x)).toContinuousLinearMap.continuous.comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const))).continuousOn
    have hne : ∀ θ ∈ Icc (0 : ℝ) 1, ψ θ ≠ 0 := fun θ hθ h0 => by
      have hlt' := hd_hom θ hθ
      have hv0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor x hx)
        (B.hT_time x hx) (le_of_lt hlt') h0
      rw [hv0] at hlt'; simp at hlt'
    have hψ0 : ψ 0 < 0 := lt_of_le_of_ne (not_lt.mp (by simpa [ψ] using hle))
      (hne 0 ⟨le_rfl, zero_le_one⟩)
    have hψ1 : 0 < ψ 1 := by simpa [ψ, w] using hw_pos
    rcases intermediate_value_Icc zero_le_one hψc ⟨le_of_lt hψ0, le_of_lt hψ1⟩ with ⟨θ, hθ, h0⟩
    exact hne θ hθ h0
  have hpos0 : 0 < B.g (yt a) (B.T (yt a)) (d + (η * (-1)) • B.w₀) := by
    rw [hyt_a]
    refine B.timelike_past_of_homotopy hxθ (fun θ hθ => ?_) (Or.inl hd_pos)
    have hbθ := hbase θ ⟨le_of_lt hθ.1, hθ.2⟩
    have hCEθ : CE * (θ * η) ≤ CE * η := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hθ.2 (le_of_lt hη)).trans (by rw [one_mul])) (le_of_lt hCE)
    linarith only [hbθ, hσ2, hCEθ, hη_E, hCw_h1, hHerr_h1, hs0p]
  have hall := B.seg_past_of_node hyt_seg hyt_mem
    (fun s hs => by linarith only [hsc s hs, hcval_pos, hs0p]) hpos0
  have hint := B.seg_integral_ge hab hyt_seg hyt_mem hsc
  rw [hlen] at hint
  refine ⟨hall, le_trans ?_ hint⟩
  have hsqrt : Real.sqrt (-(B.g x w w)) - CE / σ₀ * η - Real.sqrt (Herr * h₁) ≤
      Real.sqrt cval := by
    have h := sqrt_sub_sub_ge hσ₀ (mul_nonneg (le_of_lt hCE) (le_of_lt hη))
      (mul_nonneg (le_of_lt hHerr) (le_of_lt hh₁)) hσ_ge (by linarith only [hcval_pos, hs0p])
    rwa [show CE * η / σ₀ = CE / σ₀ * η by ring] at h
  have hm := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hh₁)
  linarith [show h₁ * (Real.sqrt (-(B.g x w w)) - CE / σ₀ * η - Real.sqrt (Herr * h₁)) =
    h₁ * Real.sqrt (-(B.g x w w)) - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁) by ring]

lemma variation_part2_lower {n : ℕ} {M : ℕ} {L₀ T₁ T₂ D ρmin κ η : ℝ} {y : ℝ → Vec n}
    (hL₀ : 0 < L₀) (hT₂ : 0 < T₂) (hD : 0 < D) (hρmin : 0 < ρmin) (hκ : 0 < κ) (hη : 0 < η)
    (hDeq : D = ‖y (T₁ + T₂) - y T₁‖)
    (hd₂ : ∀ i : Fin (M + 1),
      let h₂ := T₂ / (M + 1 : ℝ)
      ‖h₂⁻¹ • (y (T₁ + ((i.1 : ℝ) + 1) * h₂) - y (T₁ + (i.1 : ℝ) * h₂))‖ ≤ L₀) :
    let h₂ := T₂ / (M + 1 : ℝ)
    Real.sqrt (ρmin * κ / (4 * L₀)) * D * Real.sqrt η ≤
      ∑ i : Fin (M + 1),
        h₂ * Real.sqrt (ρmin * κ / 2) *
          Real.sqrt ‖h₂⁻¹ • (y (T₁ + ((i.1 : ℝ) + 1) * h₂) - y (T₁ + (i.1 : ℝ) * h₂))‖ *
          Real.sqrt η := by
  intro h₂
  have hMp : (0 : ℝ) < (M + 1 : ℝ) := Nat.cast_add_one_pos M
  have hh₂ : 0 < h₂ := div_pos hT₂ hMp
  let d₂ : Fin (M + 1) → Vec n := fun i =>
    h₂⁻¹ • (y (T₁ + ((i.1 : ℝ) + 1) * h₂) - y (T₁ + (i.1 : ℝ) * h₂))
  have hpt : ∀ i : Fin (M + 1), ‖d₂ i‖ / Real.sqrt L₀ ≤ Real.sqrt ‖d₂ i‖ := fun i => by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hL₀)]
    conv_lhs => rw [(Real.mul_self_sqrt (norm_nonneg (d₂ i))).symm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd₂ i)) (Real.sqrt_nonneg _)
  have htel : D ≤ ∑ i : Fin (M + 1), h₂ * ‖d₂ i‖ := by
    have hsum_eq : ∑ i : Fin (M + 1), h₂ • d₂ i = y (T₁ + T₂) - y T₁ := by
      have hterm : ∀ i : Fin (M + 1),
          h₂ • d₂ i = y (T₁ + ((i.1 : ℝ) + 1) * h₂) - y (T₁ + (i.1 : ℝ) * h₂) := fun i => by
        dsimp [d₂]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hh₂), one_smul]
      simp only [hterm, Fin.sum_univ_eq_sum_range
        (fun j : ℕ => y (T₁ + ((j : ℝ) + 1) * h₂) - y (T₁ + (j : ℝ) * h₂)) (M + 1)]
      have hrec : ∀ K : ℕ,
          ∑ j ∈ Finset.range K, (y (T₁ + ((j : ℝ) + 1) * h₂) - y (T₁ + (j : ℝ) * h₂)) =
            y (T₁ + (K : ℝ) * h₂) - y T₁ := fun K => by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; abel
      rw [hrec (M + 1), show ((M + 1 : ℕ) : ℝ) * h₂ = T₂ by
        push_cast; dsimp [h₂]; exact mul_div_cancel₀ T₂ (ne_of_gt hMp)]
    rw [hDeq, ← hsum_eq]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh₂]
  have hsum_sq : D / Real.sqrt L₀ ≤ ∑ i : Fin (M + 1), h₂ * Real.sqrt ‖d₂ i‖ :=
    calc D / Real.sqrt L₀
        ≤ (∑ i : Fin (M + 1), h₂ * ‖d₂ i‖) / Real.sqrt L₀ :=
          div_le_div_of_nonneg_right htel (Real.sqrt_nonneg _)
      _ = ∑ i : Fin (M + 1), h₂ * (‖d₂ i‖ / Real.sqrt L₀) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
      _ ≤ ∑ i : Fin (M + 1), h₂ * Real.sqrt ‖d₂ i‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (le_of_lt hh₂)
  have hfactor : ∑ i : Fin (M + 1),
      h₂ * Real.sqrt (ρmin * κ / 2) * Real.sqrt ‖d₂ i‖ * Real.sqrt η =
      Real.sqrt (ρmin * κ / 2) * Real.sqrt η *
        ∑ i : Fin (M + 1), h₂ * Real.sqrt ‖d₂ i‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  change Real.sqrt (ρmin * κ / (4 * L₀)) * D * Real.sqrt η ≤
    ∑ i : Fin (M + 1), h₂ * Real.sqrt (ρmin * κ / 2) * Real.sqrt ‖d₂ i‖ * Real.sqrt η
  rw [hfactor]
  have hsr : Real.sqrt (ρmin * κ / (4 * L₀)) ≤ Real.sqrt (ρmin * κ / 2) / Real.sqrt L₀ := by
    rw [← Real.sqrt_div (by positivity), div_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
  calc Real.sqrt (ρmin * κ / (4 * L₀)) * D * Real.sqrt η
      ≤ (Real.sqrt (ρmin * κ / 2) / Real.sqrt L₀) * D * Real.sqrt η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsr (le_of_lt hD))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (ρmin * κ / 2) * Real.sqrt η * (D / Real.sqrt L₀) := by ring

lemma LocalBoxData.exists_strictly_longer_piecewise_affine {n : ℕ} (B : LocalBoxData n)
    {L₀ T₁ T₂ A : ℝ} (hL₀ : 0 < L₀) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hA : 0 < A)
    (hTsum : T₁ + T₂ ≤ B.κ / (4 * B.Cg * L₀))
    {y : ℝ → Vec n}
    (hy_mem : ∀ s ∈ Icc 0 (T₁ + T₂), y s ∈ Metric.closedBall B.z B.r ∩ HalfSpace n)
    (hy_lip : ∀ s ∈ Icc 0 (T₁ + T₂), ∀ t ∈ Icc 0 (T₁ + T₂), ‖y t - y s‖ ≤ L₀ * |t - s|)
    (hy_chord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T₁ + T₂ →
      let w := (t - s)⁻¹ • (y t - y s) + (B.Cg * L₀ ^ 2 / B.κ * (t - s)) • B.w₀
      B.g (y s) w w ≤ 0 ∧ 0 ≤ B.g (y s) (B.T (y s)) w)
    (hy_disp : y (T₁ + T₂) ≠ y T₁)
    (hy_len : ∀ M : ℕ,
      let h₁ := T₁ / (M + 1 : ℝ)
      A ≤ ∑ j : Fin (M + 1),
        h₁ * Real.sqrt (-(B.g (y ((j.1 : ℝ) * h₁))
          (h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * h₁) • B.w₀)
          (h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * h₁) • B.w₀)))) :
    ∃ (δ : ℝ) (k : ℕ) (pts : Fin (k + 2) → ℝ) (vel : Fin (k + 1) → Vec n)
      (yt : ℝ → Vec n),
      0 < δ ∧ pts 0 = 0 ∧ pts (Fin.last (k + 1)) = T₁ + T₂ ∧ StrictMono pts ∧
      yt 0 = y 0 ∧ yt (T₁ + T₂) = y (T₁ + T₂) ∧
      (∀ s ∈ Icc 0 (T₁ + T₂), yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) ∧
      (∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        yt s = yt (pts j.castSucc) + (s - pts j.castSucc) • vel j ∧
        B.g (yt s) (vel j) (vel j) < 0 ∧
        0 < B.g (yt s) (B.T (yt s)) (vel j)) ∧
      A + 3 * δ ≤ ∑ j : Fin (k + 1),
        ∫ s in pts j.castSucc..pts j.succ,
          Real.sqrt (-(B.g (yt s) (vel j) (vel j))) := by
  have hBr := B.hr; have hBc₀ := B.hc₀; have hBκ := B.hκ
  have hBCg := B.hCg; have hBMg := B.hMg
  let α₀ : ℝ := B.Cg * L₀ ^ 2 / B.κ
  have hα₀ : 0 < α₀ := by positivity
  let Msp : ℝ := Real.sqrt B.Mg * (L₀ + 1)
  have hMsp : 0 < Msp := by positivity
  let σ₀ : ℝ := A / (4 * T₁)
  have hσ₀ : 0 < σ₀ := by positivity
  let μ₀ : ℝ := A / (4 * Msp)
  have hμ₀ : 0 < μ₀ := by positivity
  let D : ℝ := ‖y (T₁ + T₂) - y T₁‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hy_disp)
  let Kmin : ℝ := B.Cg * L₀ / B.κ * μ₀
  have hKmin : 0 < Kmin := by positivity
  let Kmax : ℝ := B.Cg * L₀ / B.κ * T₁
  have hKmax : 0 < Kmax := by positivity
  let ρmin : ℝ := 3 * μ₀ / (4 * T₂)
  have hρmin : 0 < ρmin := by positivity
  let ρmax : ℝ := T₁ / T₂
  have hρmax : 0 < ρmax := by positivity
  let cstar : ℝ := Real.sqrt (ρmin * B.κ / (4 * L₀)) * D
  have hcstar : 0 < cstar := by positivity
  let CE : ℝ := B.Cg * T₁ * (L₀ + 1) ^ 2 + 2 * B.Mg * (L₀ + 1) + B.Mg
  have hCE : 0 < CE := by positivity
  let Cstar : ℝ := T₁ * (CE / σ₀)
  have hCstar : 0 < Cstar := by positivity
  let η₁ : ℝ := min 1 (min (B.r / (2 * T₁)) (B.κ / (4 * B.Cg * T₁)))
  have hη₁ : 0 < η₁ := by positivity
  let η₂ : ℝ := min (σ₀ ^ 2 / (4 * CE)) ((cstar / (2 * Cstar)) ^ 2)
  have hη₂ : 0 < η₂ := by positivity
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < min η₁ η₂ :=
    ⟨min η₁ η₂ / 2, half_pos (lt_min hη₁ hη₂), half_lt_self (lt_min hη₁ hη₂)⟩
  rcases hη_ex with ⟨η, hη, hη_lt_min⟩
  have hη_lt1 : η ≤ 1 := (le_of_lt hη_lt_min).trans
    ((min_le_left _ _).trans (min_le_left _ _))
  have hη_r : η * T₁ ≤ B.r / 2 := by
    have h : η ≤ B.r / (2 * T₁) := (le_of_lt hη_lt_min).trans
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (by positivity : 0 < 2 * T₁)).mp h
    linarith
  have hη_κ : η ≤ B.κ / (4 * B.Cg * T₁) := (le_of_lt hη_lt_min).trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_E : CE * η ≤ σ₀ ^ 2 / 4 := by
    have h : η ≤ σ₀ ^ 2 / (4 * CE) := (le_of_lt hη_lt_min).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : 0 < 4 * CE)).mp h
    linarith
  have hη_gain : Cstar * η ≤ cstar / 2 * Real.sqrt η := by
    have h : η ≤ (cstar / (2 * Cstar)) ^ 2 := (le_of_lt hη_lt_min).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : Real.sqrt η ≤ cstar / (2 * Cstar) :=
      (Real.sqrt_le_left (by positivity)).mpr h
    have h1 : Cstar * Real.sqrt η ≤ cstar / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * Cstar)).mp hsq
      linarith
    have h2 : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt (le_of_lt hη)).symm
    calc Cstar * η = (Cstar * Real.sqrt η) * Real.sqrt η := by nth_rw 1 [h2]; ring
      _ ≤ (cstar / 2) * Real.sqrt η := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  let qmax : ℝ := max 1 (max Kmax ρmax)
  have hqmax : 0 < qmax := by positivity
  let vmax : ℝ := L₀ + qmax
  have hvmax : 0 < vmax := by positivity
  let Cp : ℝ := α₀ * (B.κ + B.Mg)
  have hCp : 0 < Cp := by positivity
  let Cw : ℝ := 2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg
  have hCw : 0 < Cw := by positivity
  let Slip : ℝ := B.Cg * vmax ^ 3
  have hSlip : 0 < Slip := by positivity
  let Herr : ℝ := 2 * η * qmax * Cp + Cw + Slip
  have hHerr : 0 < Herr := by positivity
  let qmin : ℝ := min Kmin ρmin
  have hqmin : 0 < qmin := by positivity
  let hbound1 : ℝ := min 1 (min (1 / α₀) (min (B.r / (2 * vmax)) (σ₀ ^ 2 / (4 * Herr))))
  have hhbound1 : 0 < hbound1 := by positivity
  let hbound2 : ℝ := min (B.c₀ * qmin ^ 2 * η ^ 2 / Herr)
    (min ((cstar * Real.sqrt η / (8 * T₁)) ^ 2 / Herr)
      (ρmin * B.κ * η / (4 * (2 * η * ρmax * Cp + Slip)) * (D / (2 * T₂))))
  have hhbound2 : 0 < hbound2 := by positivity
  let hmax : ℝ := min hbound1 hbound2 / 2
  have hhmax : 0 < hmax := half_pos (lt_min hhbound1 hhbound2)
  rcases exists_nat_gt (max T₁ T₂ / hmax) with ⟨M, hM⟩
  have hMp : (0 : ℝ) < (M + 1 : ℝ) := Nat.cast_add_one_pos M
  let h₁ : ℝ := T₁ / (M + 1 : ℝ)
  let h₂ : ℝ := T₂ / (M + 1 : ℝ)
  have hh₁_pos : 0 < h₁ := div_pos hT₁ hMp
  have hh₂_pos : 0 < h₂ := div_pos hT₂ hMp
  have hh_le : ∀ T : ℝ, T ≤ max T₁ T₂ → T / (M + 1 : ℝ) ≤ min hbound1 hbound2 := by
    intro T hT
    have h1 : max T₁ T₂ / hmax < (M + 1 : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
    rw [div_lt_iff₀ hhmax] at h1
    have h2 : T / (M + 1 : ℝ) < hmax := (div_lt_iff₀ hMp).mpr (by linarith)
    exact (le_of_lt h2).trans (le_of_lt (half_lt_self (lt_min hhbound1 hhbound2)))
  have hh₁_b1 : h₁ ≤ hbound1 := (hh_le T₁ (le_max_left _ _)).trans (min_le_left _ _)
  have hh₁_b2 : h₁ ≤ hbound2 := (hh_le T₁ (le_max_left _ _)).trans (min_le_right _ _)
  have hh₂_b1 : h₂ ≤ hbound1 := (hh_le T₂ (le_max_right _ _)).trans (min_le_left _ _)
  have hh₂_b2 : h₂ ≤ hbound2 := (hh_le T₂ (le_max_right _ _)).trans (min_le_right _ _)
  clear hh_le hM hhmax hmax
  have hh₁_α : α₀ * h₁ ≤ 1 := by
    have : h₁ ≤ 1 / α₀ := hh₁_b1.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (by rw [mul_comm]; exact (le_div_iff₀ hα₀).mp this)
  have hh₂_α : α₀ * h₂ ≤ 1 := by
    have : h₂ ≤ 1 / α₀ := hh₂_b1.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (by rw [mul_comm]; exact (le_div_iff₀ hα₀).mp this)
  have h2ball : ∀ x ∈ Metric.closedBall B.z B.r ∩ HalfSpace n,
      x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun x hx =>
    ⟨Metric.closedBall_subset_closedBall (by linarith [B.hr]) hx.1, hx.2⟩
  have hshift_mem : ∀ x ∈ Metric.closedBall B.z B.r ∩ HalfSpace n, ∀ s : ℝ,
      |s| ≤ B.r → x + s • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
    intro x hx s hs
    have hcb : x + s • B.w₀ ∈ Metric.closedBall B.z (2 * B.r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx1 : ‖x - B.z‖ ≤ B.r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
      have hEq : x + s • B.w₀ - B.z = (x - B.z) + s • B.w₀ := by abel
      rw [hEq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs]
      linarith
    exact ⟨hcb, B.hw_preserve x (h2ball x hx) s hcb⟩
  let d₁ : Fin (M + 1) → Vec n := fun j =>
    h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁))
  let w₁ : Fin (M + 1) → Vec n := fun j => d₁ j + (α₀ * h₁) • B.w₀
  let σ₁ : Fin (M + 1) → ℝ := fun j =>
    Real.sqrt (-(B.g (y ((j.1 : ℝ) * h₁)) (w₁ j) (w₁ j)))
  let d₂ : Fin (M + 1) → Vec n := fun j =>
    h₂⁻¹ • (y (T₁ + ((j.1 : ℝ) + 1) * h₂) - y (T₁ + (j.1 : ℝ) * h₂))
  let w₂ : Fin (M + 1) → Vec n := fun j => d₂ j + (α₀ * h₂) • B.w₀
  have ht₁_mem : ∀ k ≤ M + 1, (k : ℝ) * h₁ ∈ Icc 0 (T₁ + T₂) := fun k hk => by
    have hk' : (k : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hk
    have hle : (k : ℝ) * h₁ ≤ T₁ := by
      dsimp [h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp]; rw [mul_comm T₁]
      exact mul_le_mul_of_nonneg_right (by assumption) (le_of_lt hT₁)
    exact ⟨mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh₁_pos), by linarith⟩
  have ht₂_mem : ∀ k ≤ M + 1, T₁ + (k : ℝ) * h₂ ∈ Icc 0 (T₁ + T₂) := fun k hk => by
    have hk' : (k : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hk
    have hle : (k : ℝ) * h₂ ≤ T₂ := by
      dsimp [h₂]; rw [← mul_div_assoc, div_le_iff₀ hMp]; rw [mul_comm T₂]
      exact mul_le_mul_of_nonneg_right (by assumption) (le_of_lt hT₂)
    have hnn : 0 ≤ (k : ℝ) * h₂ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh₂_pos)
    exact ⟨by linarith, by linarith⟩
  have hd₁_norm : ∀ j : Fin (M + 1), ‖d₁ j‖ ≤ L₀ := fun j => by
    dsimp [d₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh₁_pos]
    have h1 := hy_lip _ (ht₁_mem j.1 (Nat.le_of_lt j.2)) _ (ht₁_mem (j.1 + 1) j.2)
    push_cast at h1
    have hdiff : ((j.1 : ℝ) + 1) * h₁ - (j.1 : ℝ) * h₁ = h₁ := by ring
    rw [hdiff, abs_of_pos hh₁_pos] at h1
    calc h₁⁻¹ * ‖y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁)‖
        ≤ h₁⁻¹ * (L₀ * h₁) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hh₁_pos))
      _ = L₀ := by field_simp
  have hd₂_norm : ∀ j : Fin (M + 1), ‖d₂ j‖ ≤ L₀ := fun j => by
    dsimp [d₂]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh₂_pos]
    have h1 := hy_lip _ (ht₂_mem j.1 (Nat.le_of_lt j.2)) _ (ht₂_mem (j.1 + 1) j.2)
    push_cast at h1
    have hdiff : T₁ + ((j.1 : ℝ) + 1) * h₂ - (T₁ + (j.1 : ℝ) * h₂) = h₂ := by ring
    rw [hdiff, abs_of_pos hh₂_pos] at h1
    calc h₂⁻¹ * ‖y (T₁ + ((j.1 : ℝ) + 1) * h₂) - y (T₁ + (j.1 : ℝ) * h₂)‖
        ≤ h₂⁻¹ * (L₀ * h₂) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hh₂_pos))
      _ = L₀ := by field_simp
  have hw₁_causal : ∀ j : Fin (M + 1),
      B.g (y ((j.1 : ℝ) * h₁)) (w₁ j) (w₁ j) ≤ 0 ∧
        0 ≤ B.g (y ((j.1 : ℝ) * h₁)) (B.T (y ((j.1 : ℝ) * h₁))) (w₁ j) := fun j => by
    have hlt : (j.1 : ℝ) * h₁ < ((j.1 : ℝ) + 1) * h₁ := by linarith
    have hdiff : ((j.1 : ℝ) + 1) * h₁ - (j.1 : ℝ) * h₁ = h₁ := by ring
    have hc := hy_chord ((j.1 : ℝ) * h₁) (((j.1 : ℝ) + 1) * h₁)
      (ht₁_mem j.1 (Nat.le_of_lt j.2)).1 hlt (by
        have := (ht₁_mem (j.1 + 1) j.2).2; push_cast at this; exact this)
    simpa only [w₁, d₁, α₀, hdiff] using hc
  have hw₂_causal : ∀ j : Fin (M + 1),
      B.g (y (T₁ + (j.1 : ℝ) * h₂)) (w₂ j) (w₂ j) ≤ 0 ∧
        0 ≤ B.g (y (T₁ + (j.1 : ℝ) * h₂)) (B.T (y (T₁ + (j.1 : ℝ) * h₂))) (w₂ j) := fun j => by
    have hlt : T₁ + (j.1 : ℝ) * h₂ < T₁ + ((j.1 : ℝ) + 1) * h₂ := by linarith
    have hdiff : T₁ + ((j.1 : ℝ) + 1) * h₂ - (T₁ + (j.1 : ℝ) * h₂) = h₂ := by ring
    have hc := hy_chord (T₁ + (j.1 : ℝ) * h₂) (T₁ + ((j.1 : ℝ) + 1) * h₂)
      (ht₂_mem j.1 (Nat.le_of_lt j.2)).1 hlt (by
        have := (ht₂_mem (j.1 + 1) j.2).2; push_cast at this; exact this)
    simpa only [w₂, d₂, α₀, hdiff] using hc
  have hσ₁_le : ∀ j : Fin (M + 1), σ₁ j ≤ Msp := fun j => by
    have hwn : ‖w₁ j‖ ≤ L₀ + 1 := by
      have h1 : ‖(α₀ * h₁) • B.w₀‖ = α₀ * h₁ := by
        rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hα₀ hh₁_pos)]
      linarith only [norm_add_le (d₁ j) ((α₀ * h₁) • B.w₀), hd₁_norm j, h1, hh₁_α]
    have hx := h2ball _ (hy_mem _ (ht₁_mem j.1 (Nat.le_of_lt j.2)))
    have hgb : -(B.g (y ((j.1 : ℝ) * h₁)) (w₁ j) (w₁ j)) ≤ B.Mg * (L₀ + 1) ^ 2 := by
      have := (abs_le.mp (B.hg_bound _ hx (w₁ j) (w₁ j))).1
      have hmul : B.Mg * ‖w₁ j‖ * ‖w₁ j‖ ≤ B.Mg * (L₀ + 1) ^ 2 := by
        have hsq : ‖w₁ j‖ * ‖w₁ j‖ ≤ (L₀ + 1) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hwn
        have := mul_le_mul_of_nonneg_left hsq (le_of_lt hBMg); linarith only [this]
      linarith
    dsimp [σ₁, Msp]
    calc Real.sqrt (-(B.g (y ((j.1 : ℝ) * h₁)) (w₁ j) (w₁ j)))
        ≤ Real.sqrt (B.Mg * (L₀ + 1) ^ 2) := Real.sqrt_le_sqrt hgb
      _ = Real.sqrt B.Mg * (L₀ + 1) := by
          rw [Real.sqrt_mul (le_of_lt B.hMg), Real.sqrt_sq (by positivity)]
  classical
  let E : Finset (Fin (M + 1)) := Finset.univ.filter fun j => σ₀ ≤ σ₁ j
  let μE : ℝ := (E.card : ℝ) * h₁
  have hμE_le : μE ≤ T₁ := by
    have hc : (E.card : ℝ) ≤ (M + 1 : ℝ) := by
      exact_mod_cast (Finset.card_le_univ E).trans (le_of_eq (Fintype.card_fin (M + 1)))
    dsimp [μE, h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp]; rw [mul_comm T₁]
    exact mul_le_mul_of_nonneg_right hc (le_of_lt hT₁)
  have hμE_ge : μ₀ ≤ μE := by
    have hsumA : A ≤ ∑ j : Fin (M + 1), h₁ * σ₁ j := hy_len M
    have hsplit : ∑ j : Fin (M + 1), h₁ * σ₁ j =
        (∑ j ∈ E, h₁ * σ₁ j) + ∑ j ∈ Finset.univ \ E, h₁ * σ₁ j :=
      by
        have hnotE : Finset.univ \ E = Finset.univ.filter (fun j => ¬ σ₀ ≤ σ₁ j) := by
          ext j; simp [E]
        rw [hnotE]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => σ₀ ≤ σ₁ j) _).symm
    have hs1 : ∑ j ∈ E, h₁ * σ₁ j ≤ μE * Msp := by
      refine (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hσ₁_le j) (le_of_lt hh₁_pos)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, μE]; ring
    have hs2 : ∑ j ∈ Finset.univ \ E, h₁ * σ₁ j ≤ T₁ * σ₀ := by
      have hsub : ∑ j ∈ Finset.univ \ E, h₁ * σ₁ j ≤ ∑ _j : Fin (M + 1), h₁ * σ₀ := by
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
        have hlt : σ₁ j < σ₀ := not_le.mp (by simpa [E] using (Finset.mem_sdiff.mp hj).2)
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hh₁_pos)
      refine hsub.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; dsimp [h₁]; rw [← mul_assoc, mul_div_cancel₀ T₁ (ne_of_gt hMp)]
    have hTσ : T₁ * σ₀ = A / 4 := by dsimp [σ₀]; field_simp
    have h34 : 3 * A / 4 ≤ μE * Msp := by linarith
    dsimp [μ₀]
    rw [div_le_iff₀ (by positivity : 0 < 4 * Msp)]
    linarith
  have hμE_pos : 0 < μE := lt_of_lt_of_le hμ₀ hμE_ge
  let K₀ : ℝ := B.Cg * L₀ / B.κ * μE
  have hK₀_ge : Kmin ≤ K₀ :=
    mul_le_mul_of_nonneg_left hμE_ge (by positivity)
  have hK₀_le : K₀ ≤ Kmax :=
    mul_le_mul_of_nonneg_left hμE_le (by positivity)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le hKmin hK₀_ge
  let q₁ : Fin (M + 1) → ℝ := fun j => if j ∈ E then -1 else K₀
  let φ₁ : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun i : Fin (M + 1) => i.1 < k), h₁ * q₁ j
  have hφ₁_step : ∀ j : Fin (M + 1), φ₁ (j.1 + 1) = φ₁ j.1 + h₁ * q₁ j := fun j => by
    have hEq : Finset.univ.filter (fun i : Fin (M + 1) => i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin (M + 1) => i.1 < j.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt
      · intro h; rcases h with rfl | hlt
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hlt
    have hnot : j ∉ Finset.univ.filter (fun i : Fin (M + 1) => i.1 < j.1) := by simp
    dsimp [φ₁]; rw [hEq, Finset.sum_insert hnot, add_comm]
  have hKT : K₀ * T₁ ≤ μE / 4 := by
    have h1 : T₁ ≤ B.κ / (4 * B.Cg * L₀) := by linarith
    have h2 : B.Cg * L₀ / B.κ * T₁ ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * B.Cg * L₀)).mp h1
      rw [div_mul_eq_mul_div, div_le_iff₀ B.hκ]
      linarith
    calc K₀ * T₁ = μE * (B.Cg * L₀ / B.κ * T₁) := by dsimp [K₀]; ring
      _ ≤ μE * (1 / 4) := mul_le_mul_of_nonneg_left h2 (le_of_lt hμE_pos)
      _ = μE / 4 := by ring
  have hφ₁_abs : ∀ k ≤ M + 1, |φ₁ k| ≤ μE := by
    intro k _
    let S := Finset.univ.filter (fun i : Fin (M + 1) => i.1 < k)
    have hsplit : φ₁ k = (∑ j ∈ S.filter (· ∈ E), h₁ * (-1)) +
        ∑ j ∈ S.filter (· ∉ E), h₁ * K₀ := by
      dsimp [φ₁, S, q₁]
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ E)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    have hneg : -(μE) ≤ ∑ j ∈ S.filter (· ∈ E), h₁ * (-1) := by
      have hcard : ((S.filter (· ∈ E)).card : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff, μE]
      exact mul_le_mul_of_nonneg_right hcard (le_of_lt hh₁_pos)
    have hneg_le : ∑ j ∈ S.filter (· ∈ E), h₁ * (-1) ≤ 0 :=
      Finset.sum_nonpos fun _ _ => by linarith
    have hpos_ge : 0 ≤ ∑ j ∈ S.filter (· ∉ E), h₁ * K₀ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hpos_le : ∑ j ∈ S.filter (· ∉ E), h₁ * K₀ ≤ K₀ * T₁ := by
      have hcard : ((S.filter (· ∉ E)).card : ℝ) ≤ (M + 1 : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin (M + 1)))
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : ((S.filter (· ∉ E)).card : ℝ) * h₁ ≤ T₁ := by
        dsimp [h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp]; rw [mul_comm T₁]
        exact mul_le_mul_of_nonneg_right (by assumption) (le_of_lt hT₁)
      calc ((S.filter (· ∉ E)).card : ℝ) * (h₁ * K₀)
          = (((S.filter (· ∉ E)).card : ℝ) * h₁) * K₀ := by ring
        _ ≤ T₁ * K₀ := mul_le_mul_of_nonneg_right this (le_of_lt hK₀_pos)
        _ = K₀ * T₁ := mul_comm _ _
    rw [abs_le, hsplit]; constructor <;> linarith only [hneg, hneg_le, hpos_ge, hpos_le, hKT]
  let Mdrop : ℝ := -(φ₁ (M + 1))
  have hMdrop_ge : 3 * μE / 4 ≤ Mdrop := by
    have hall : Finset.univ.filter (fun i : Fin (M + 1) => i.1 < M + 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
    have hsplit : φ₁ (M + 1) = (∑ j ∈ E, h₁ * (-1)) +
        ∑ j ∈ Finset.univ \ E, h₁ * K₀ := by
      dsimp [φ₁, q₁]; rw [hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E)]
      congr 1
      · refine Finset.sum_congr (by ext j; simp) fun j hj => by simp [hj]
      · refine Finset.sum_congr (by ext j; simp) fun j hj => by
          simp [(Finset.mem_sdiff.mp hj).2]
    have hs1 : ∑ j ∈ E, h₁ * (-1) = -μE := by
      simp [Finset.sum_const, nsmul_eq_mul, μE]
    have hs2 : ∑ j ∈ Finset.univ \ E, h₁ * K₀ ≤ K₀ * T₁ := by
      have hcard : ((Finset.univ \ E).card : ℝ) ≤ (M + 1 : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin (M + 1)))
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : ((Finset.univ \ E).card : ℝ) * h₁ ≤ T₁ := by
        dsimp [h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp]; rw [mul_comm T₁]
        exact mul_le_mul_of_nonneg_right (by assumption) (le_of_lt hT₁)
      calc ((Finset.univ \ E).card : ℝ) * (h₁ * K₀)
          = (((Finset.univ \ E).card : ℝ) * h₁) * K₀ := by ring
        _ ≤ T₁ * K₀ := mul_le_mul_of_nonneg_right this (le_of_lt hK₀_pos)
        _ = K₀ * T₁ := mul_comm _ _
    dsimp [Mdrop]; linarith only [hsplit, hs1, hs2, hKT]
  have hMdrop_le : Mdrop ≤ μE := (le_abs_self Mdrop).trans (by
    simpa [Mdrop, abs_neg] using hφ₁_abs (M + 1) le_rfl)
  let ρ : ℝ := Mdrop / T₂
  have hρ_ge_K : K₀ ≤ ρ := by
    have hT2 : T₂ ≤ B.κ / (4 * B.Cg * L₀) := by linarith
    have h1 : B.Cg * L₀ / B.κ * T₂ ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * B.Cg * L₀)).mp hT2
      rw [div_mul_eq_mul_div, div_le_iff₀ B.hκ]; linarith
    have h2 : K₀ * T₂ ≤ 3 * μE / 4 := by
      calc K₀ * T₂ = μE * (B.Cg * L₀ / B.κ * T₂) := by dsimp [K₀]; ring
        _ ≤ μE * (1 / 4) := mul_le_mul_of_nonneg_left h1 (le_of_lt hμE_pos)
        _ ≤ 3 * μE / 4 := by linarith
    exact (le_div_iff₀ hT₂).mpr (h2.trans hMdrop_ge)
  have hρ_ge : ρmin ≤ ρ := by
    dsimp [ρmin, ρ]
    rw [div_le_div_iff₀ (by positivity) hT₂]
    have h1 : 3 * μ₀ ≤ 3 * μE := by linarith only [hμE_ge]
    have h2 : 3 * μE ≤ 4 * Mdrop := by linarith only [hMdrop_ge]
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (le_of_lt hT₂)
    linarith only [h4]
  have hρ_le : ρ ≤ ρmax :=
    div_le_div_of_nonneg_right (hMdrop_le.trans hμE_le) (le_of_lt hT₂)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρmin hρ_ge
  rcases B.build_variation_grid hT₁ hT₂ hη hη_lt1 hη_r hμE_le hy_mem hy_lip
    (by simp [φ₁]) hφ₁_step hφ₁_abs (by linarith only [hMdrop_ge, hμE_pos])
    (fun j => by
      dsimp [q₁]; split_ifs
      · rw [abs_neg, abs_one]; exact le_max_left _ _
      · rw [abs_of_pos hK₀_pos]
        exact hK₀_le.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hρ_le.trans ((le_max_right _ _).trans (le_max_right _ _))) with
    ⟨pts, vel, node, yt, hk1, hpts_first, hpts_last, hpts_mono, hyt_0, hyt_end,
      hpts_step_f, hvel_def, hnode_def, hyt_seg, hyt_node, hnode_mem_f,
      hyt_mem_seg, hcover, hvel_norm⟩
  let k : ℕ := 2 * (M + 1) - 1
  have hη_κE_pre : η ≤ B.κ / (4 * B.Cg * μE) :=
    hη_κ.trans (div_le_div_of_nonneg_left (le_of_lt hBκ)
      (mul_pos (mul_pos (by norm_num) hBCg) hμE_pos)
      (mul_le_mul_of_nonneg_left hμE_le (le_of_lt (mul_pos (by norm_num) hBCg))))
  have hpair_err : ∀ (x d : Vec n) (h : ℝ),
      x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n → 0 < h →
      B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) ≤ 0 →
      0 ≤ B.g x (B.T x) (d + (α₀ * h) • B.w₀) →
      B.κ * ‖d‖ - Cp * h ≤ -(B.g x d B.w₀) :=
    fun _ _ _ hx hh h1 h2 => B.pair_err_bound hx hα₀ hh h1 h2
  have hgw_diff : ∀ (x d : Vec n) (h : ℝ),
      x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n →
      ‖d‖ ≤ L₀ → 0 < h → α₀ * h ≤ 1 →
      |B.g x (d + (α₀ * h) • B.w₀) (d + (α₀ * h) • B.w₀) - B.g x d d| ≤ Cw * h :=
    fun _ _ _ hx hd hh hαh => B.gw_diff_bound hx hα₀ hd hh hαh
  have hh₁_Herr : Herr * h₁ ≤ σ₀ ^ 2 / 4 := by
    have h := hh₁_b1.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * Herr)).mp h]
  have hh₁_c0 : Herr * h₁ ≤ B.c₀ * qmin ^ 2 * η ^ 2 :=
    by linarith [(le_div_iff₀ hHerr).mp (hh₁_b2.trans (min_le_left _ _))]
  have hh₁_tail : h₁ ≤ (cstar * Real.sqrt η / (8 * T₁)) ^ 2 / Herr :=
    hh₁_b2.trans ((min_le_right _ _).trans (min_le_left _ _))
  clear hη_κ hKT hMdrop_ge hφ₁_step hy_chord hy_lip hσ₁_le hh₁_b1 hh₁_b2 hh₂_b1 hhbound1 hbound1
  have hseg_props : ∀ j : Fin (k + 1),
      (∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        B.g (yt s) (vel j) (vel j) < 0 ∧ 0 < B.g (yt s) (B.T (yt s)) (vel j)) ∧
      (if hj : j.1 < M + 1 then
        if (⟨j.1, hj⟩ : Fin (M + 1)) ∈ E then
          h₁ * σ₁ ⟨j.1, hj⟩ - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁)
        else
          h₁ * σ₁ ⟨j.1, hj⟩ - h₁ * Real.sqrt (Herr * h₁)
      else
        h₂ * Real.sqrt (ρmin * B.κ / 2) *
          Real.sqrt ‖d₂ ⟨j.1 - (M + 1), by omega⟩‖ * Real.sqrt η) ≤
        ∫ s in pts j.castSucc..pts j.succ,
          Real.sqrt (-(B.g (yt s) (vel j) (vel j))) := by
    intro j
    have hstep_j := hpts_step_f j
    have hslip : ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        |B.g (yt s) (vel j) (vel j) - B.g (node j.1) (vel j) (vel j)| ≤
          Slip * (pts j.succ - pts j.castSucc) := B.seg_slip_bound
      (le_of_lt (hpts_mono j.castSucc_lt_succ)) hvmax (hvel_norm j)
      (hyt_seg j) (hyt_mem_seg j) (hnode_mem_f j)
    have hyt_seg_node : ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
        yt s = yt (pts j.castSucc) + (s - pts j.castSucc) • vel j := fun s hs => by
      rw [hyt_node j]; exact hyt_seg j s hs
    have hη_κE : η ≤ B.κ / (4 * B.Cg * μE) := hη_κE_pre
    by_cases hlt : j.1 < M + 1
    · let i : Fin (M + 1) := ⟨j.1, hlt⟩
      have hlen : pts j.succ - pts j.castSucc = h₁ := by rw [hstep_j, if_pos hlt]
      have hnode_eq : node j.1 = y ((i.1 : ℝ) * h₁) + (η * φ₁ i.1) • B.w₀ := by
        rw [hnode_def j, if_pos hlt]
      have hvel_eq : vel j = d₁ i + (η * q₁ i) • B.w₀ := by rw [hvel_def j, dif_pos hlt]
      have hx0 := hy_mem _ (ht₁_mem i.1 (Nat.le_of_lt i.2))
      have hx := h2ball _ hx0
      have hφi : |φ₁ i.1| ≤ μE := hφ₁_abs i.1 (Nat.le_of_lt i.2)
      have hxθ : ∀ θ ∈ Icc (0 : ℝ) 1,
          y ((i.1 : ℝ) * h₁) + (θ * η * φ₁ i.1) • B.w₀ ∈
            Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
        intro θ hθ
        refine hshift_mem _ hx0 _ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_pos hη]
        calc θ * η * |φ₁ i.1| ≤ 1 * η * T₁ := by
              have h1 : θ * η ≤ 1 * η := mul_le_mul_of_nonneg_right hθ.2 (le_of_lt hη)
              exact mul_le_mul h1 (hφi.trans hμE_le) (abs_nonneg _) (by linarith only [hη])
          _ ≤ B.r / 2 := by rw [one_mul]; exact hη_r
          _ ≤ B.r := by linarith [B.hr]
      have hgw_i := (abs_le.mp (hgw_diff _ (d₁ i) h₁ hx (hd₁_norm i) hh₁_pos hh₁_α))
      by_cases hiE : i ∈ E
      · have hσ_ge : σ₀ ≤ σ₁ i := (Finset.mem_filter.mp hiE).2
        have hvelE : vel j = d₁ i + (η * (-1)) • B.w₀ := by
          rw [hvel_eq, show q₁ i = -1 from if_pos hiE]
        have hHerr_ge : (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) + Slip ≤ Herr := by
          have hp : 0 < 2 * η * qmax * Cp := by positivity
          dsimp [Herr, Cw]; linarith only [hp]
        have hst := B.neg_drift_seg_step hT₁ hα₀ hh₁_pos hh₁_α hη hη_lt1 hσ₀ (hd₁_norm i)
          (hφi.trans hμE_le) hx hxθ (hw₁_causal i) hσ_ge hη_E hHerr hHerr_ge hSlip hh₁_Herr hlen
          (fun s hs => by rw [← hvelE]; exact hyt_seg_node s hs)
          (by rw [hyt_node j, hnode_eq]) (hyt_mem_seg j)
          (fun s hs => by rw [← hvelE, ← hnode_eq, ← hlen]; exact hslip s hs)
        rw [← hvelE] at hst
        rw [dif_pos hlt, if_pos hiE]
        exact hst
      · have hqi : q₁ i = K₀ := if_neg hiE
        have hvelK : vel j = d₁ i + (η * K₀) • B.w₀ := by rw [hvel_eq, hqi]
        have hK_qmax : K₀ ≤ qmax :=
          hK₀_le.trans ((le_max_left _ _).trans (le_max_right _ _))
        have hHerr_ge : 2 * η * K₀ * (α₀ * (B.κ + B.Mg)) +
            (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) + Slip ≤ Herr := by
          have hm : 2 * η * K₀ * Cp ≤ 2 * η * qmax * Cp :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_qmax (by positivity)) (le_of_lt hCp)
          dsimp [Herr, Cp, Cw] at hm ⊢; linarith only [hm]
        have hHerr_c : Herr * h₁ ≤ B.c₀ * K₀ ^ 2 * η ^ 2 := by
          have hqk : qmin ≤ K₀ := (min_le_left _ _).trans hK₀_ge
          have hsq : qmin ^ 2 ≤ K₀ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (le_of_lt hqmin) hqk
          exact hh₁_c0.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (le_of_lt hBc₀)) (sq_nonneg η))
        have hxθ' : ∀ θ ∈ Icc (0 : ℝ) 1,
            y ((i.1 : ℝ) * h₁) + (η * (θ * φ₁ i.1)) • B.w₀ ∈
              Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun θ hθ => by
          simpa only [mul_left_comm η θ (φ₁ i.1), mul_assoc] using hxθ θ hθ
        have hst := B.pos_drift_seg_step hα₀ hh₁_pos hh₁_α hη hμE_pos hK₀_pos (le_refl K₀)
          hη_κE (hd₁_norm i) hφi hx0 hxθ' (hw₁_causal i) hSlip hHerr hHerr_ge hHerr_c hlen
          (fun s hs => by rw [← hvelK]; exact hyt_seg_node s hs)
          (by rw [hyt_node j, hnode_eq]) (hyt_mem_seg j)
          (fun s hs => by rw [← hvelK, ← hnode_eq, ← hlen]; exact hslip s hs)
        rw [← hvelK] at hst
        rw [dif_pos hlt, if_neg hiE]
        exact ⟨hst.1, hst.2.1⟩
    · let i : Fin (M + 1) := ⟨j.1 - (M + 1), by omega⟩
      have hlen : pts j.succ - pts j.castSucc = h₂ := by rw [hstep_j, if_neg hlt]
      let φv : ℝ := -Mdrop + (i.1 : ℝ) * h₂ * ρ
      have hnode_eq : node j.1 = y (T₁ + (i.1 : ℝ) * h₂) + (η * φv) • B.w₀ := by
        rw [hnode_def j, if_neg hlt]
      have hvel_eq : vel j = d₂ i + (η * ρ) • B.w₀ := by rw [hvel_def j, dif_neg hlt]
      have hx0 := hy_mem _ (ht₂_mem i.1 (Nat.le_of_lt i.2))
      have hφv : |φv| ≤ μE := by
        have hnn : 0 ≤ (i.1 : ℝ) * h₂ * ρ := by positivity
        have hleT : (i.1 : ℝ) * h₂ ≤ T₂ := by
          have hc : (i.1 : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast Nat.le_of_lt i.2
          dsimp [h₂]; rw [← mul_div_assoc, div_le_iff₀ hMp, mul_comm T₂]
          exact mul_le_mul_of_nonneg_right hc (le_of_lt hT₂)
        have hleM : (i.1 : ℝ) * h₂ * ρ ≤ Mdrop :=
          (mul_le_mul_of_nonneg_right hleT (le_of_lt hρ_pos)).trans
            (by dsimp [ρ]; rw [mul_div_cancel₀ _ (ne_of_gt hT₂)])
        dsimp [φv]; rw [abs_le]; constructor <;> linarith [hMdrop_le]
      have hxθ : ∀ θ ∈ Icc (0 : ℝ) 1,
          y (T₁ + (i.1 : ℝ) * h₂) + (η * (θ * φv)) • B.w₀ ∈
            Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun θ hθ => by
        refine hshift_mem _ hx0 _ ?_
        rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hθ.1]
        have hθT : θ * |φv| ≤ T₁ :=
          (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)).trans
            (by rw [one_mul]; exact hφv.trans hμE_le)
        exact (mul_le_mul_of_nonneg_left hθT (le_of_lt hη)).trans
          (hη_r.trans (by linarith [B.hr]))
      have hρ_qmax : ρ ≤ qmax :=
        hρ_le.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hHerr_ge : 2 * η * ρ * (α₀ * (B.κ + B.Mg)) +
          (2 * α₀ * B.Mg * (L₀ + 1) + α₀ * B.Mg) + Slip ≤ Herr := by
        have hm : 2 * η * ρ * Cp ≤ 2 * η * qmax * Cp :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ_qmax (by positivity)) (le_of_lt hCp)
        dsimp [Herr, Cp, Cw] at hm ⊢; linarith only [hm]
      have hHerr_c : Herr * h₂ ≤ B.c₀ * ρ ^ 2 * η ^ 2 := by
        have hh2c : Herr * h₂ ≤ B.c₀ * qmin ^ 2 * η ^ 2 := by
          have := (le_div_iff₀ hHerr).mp (hh₂_b2.trans (min_le_left _ _))
          linarith only [this]
        have hqρ : qmin ≤ ρ := (min_le_right _ _).trans hρ_ge
        have hsq : qmin ^ 2 ≤ ρ ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (le_of_lt hqmin) hqρ
        exact hh2c.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (le_of_lt hBc₀)) (sq_nonneg η))
      have hst := B.pos_drift_seg_step hα₀ hh₂_pos hh₂_α hη hμE_pos hρ_pos hρ_ge_K
        hη_κE (hd₂_norm i) hφv hx0 hxθ (hw₂_causal i) hSlip hHerr hHerr_ge hHerr_c hlen
        (fun s hs => by rw [← hvel_eq]; exact hyt_seg_node s hs)
        (by rw [hyt_node j, hnode_eq]) (hyt_mem_seg j)
        (fun s hs => by rw [← hvel_eq, ← hnode_eq, ← hlen]; exact hslip s hs)
      rw [← hvel_eq] at hst
      rw [dif_neg hlt]
      refine ⟨hst.1, le_trans ?_ hst.2.2⟩
      have hsr : Real.sqrt (ρmin * B.κ / 2) ≤ Real.sqrt (ρ * B.κ / 2) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hρ_ge (le_of_lt hBκ)) zero_le_two)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsr (le_of_lt hh₂_pos)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
  let δ : ℝ := cstar * Real.sqrt η / 12
  refine ⟨δ, k, pts, vel, yt, by positivity, hpts_first, hpts_last, hpts_mono,
    hyt_0, hyt_end, fun s hs => let ⟨j, hj⟩ := hcover s hs; hyt_mem_seg j s hj,
    fun j s hs => ⟨by rw [hyt_seg j s hs, hyt_node j], (hseg_props j).1 s hs⟩, ?_⟩
  have hsum_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hseg_props j).2
  refine le_trans ?_ hsum_ge
  have hsplit_sum : ∑ j : Fin (k + 1),
      (if hj : j.1 < M + 1 then
        if (⟨j.1, hj⟩ : Fin (M + 1)) ∈ E then
          h₁ * σ₁ ⟨j.1, hj⟩ - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁)
        else
          h₁ * σ₁ ⟨j.1, hj⟩ - h₁ * Real.sqrt (Herr * h₁)
      else
        h₂ * Real.sqrt (ρmin * B.κ / 2) *
          Real.sqrt ‖d₂ ⟨j.1 - (M + 1), by omega⟩‖ * Real.sqrt η) =
      (∑ i : Fin (M + 1),
        (if i ∈ E then h₁ * σ₁ i - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁)
         else h₁ * σ₁ i - h₁ * Real.sqrt (Herr * h₁))) +
      ∑ i : Fin (M + 1),
        h₂ * Real.sqrt (ρmin * B.κ / 2) * Real.sqrt ‖d₂ i‖ * Real.sqrt η := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k + 1) => j.1 < M + 1)]
    congr 1
    · refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (M + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congr_arg (Fin.val : Fin (M + 1) → ℕ) h))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    · refine Finset.sum_bij (fun j hj => ⟨j.1 - (M + 1), by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' : ¬ a.1 < M + 1 := (Finset.mem_filter.mp ha).2
          have hb' : ¬ b.1 < M + 1 := (Finset.mem_filter.mp hb).2
          have hv : a.1 - (M + 1) = b.1 - (M + 1) := congr_arg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨M + 1 + i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ M + 1 + i.1 < M + 1 by omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  rw [hsplit_sum]
  have hpart1 : A - Cstar * η - cstar * Real.sqrt η / 8 ≤
      ∑ i : Fin (M + 1),
        (if i ∈ E then h₁ * σ₁ i - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁)
         else h₁ * σ₁ i - h₁ * Real.sqrt (Herr * h₁)) := by
    have h1 : ∀ i : Fin (M + 1),
        h₁ * σ₁ i - (if i ∈ E then h₁ * (CE / σ₀) * η else 0) - h₁ * Real.sqrt (Herr * h₁) =
        (if i ∈ E then h₁ * σ₁ i - h₁ * (CE / σ₀) * η - h₁ * Real.sqrt (Herr * h₁)
         else h₁ * σ₁ i - h₁ * Real.sqrt (Herr * h₁)) := fun i => by split_ifs <;> ring
    simp only [← h1, Finset.sum_sub_distrib]
    have hsA : A ≤ ∑ i : Fin (M + 1), h₁ * σ₁ i := hy_len M
    have hsE : ∑ i : Fin (M + 1), (if i ∈ E then h₁ * (CE / σ₀) * η else 0) ≤ Cstar * η := by
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (· ∈ E) = E := by ext i; simp
      rw [this, Finset.sum_const, nsmul_eq_mul]
      have : (E.card : ℝ) * (h₁ * (CE / σ₀) * η) = μE * (CE / σ₀) * η := by dsimp [μE]; ring
      rw [this]; dsimp [Cstar]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hμE_le (by positivity)) (le_of_lt hη)
    have hsH : ∑ _i : Fin (M + 1), h₁ * Real.sqrt (Herr * h₁) ≤ cstar * Real.sqrt η / 8 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hT : ((M + 1 : ℕ) : ℝ) * (h₁ * Real.sqrt (Herr * h₁)) =
          T₁ * Real.sqrt (Herr * h₁) := by
        push_cast; dsimp [h₁]; rw [← mul_assoc, mul_div_cancel₀ T₁ (ne_of_gt hMp)]
      rw [hT]
      have hh1_s : h₁ ≤ (cstar * Real.sqrt η / (8 * T₁)) ^ 2 / Herr := hh₁_tail
      have hmul : Herr * h₁ ≤ (cstar * Real.sqrt η / (8 * T₁)) ^ 2 := by
        have := (le_div_iff₀ hHerr).mp hh1_s; linarith
      have hsq : Real.sqrt (Herr * h₁) ≤ cstar * Real.sqrt η / (8 * T₁) :=
        (Real.sqrt_le_left (by positivity)).mpr hmul
      calc T₁ * Real.sqrt (Herr * h₁) ≤ T₁ * (cstar * Real.sqrt η / (8 * T₁)) :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt hT₁)
        _ = cstar * Real.sqrt η / 8 := by field_simp
    linarith
  have hpart2 : cstar * Real.sqrt η ≤
      ∑ i : Fin (M + 1),
        h₂ * Real.sqrt (ρmin * B.κ / 2) * Real.sqrt ‖d₂ i‖ * Real.sqrt η :=
    variation_part2_lower hL₀ hT₂ hD hρmin hBκ hη rfl hd₂_norm
  have hcsη : 0 < cstar * Real.sqrt η := by positivity
  have hg' : Cstar * η ≤ cstar * Real.sqrt η / 2 := by linarith only [hη_gain]
  dsimp only [δ]
  linarith only [hpart1, hpart2, hg', hcsη]

end LocalVariation

section CurveOperations

lemma convex_halfSpace (n : ℕ) : Convex ℝ (HalfSpace n) := by
  intro x hx y hy a b ha hb _
  show 0 ≤ (a • x + b • y) (Fin.last (n + 1))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma uniqueDiffOn_halfSpace (n : ℕ) : UniqueDiffOn ℝ (HalfSpace n) := by
  refine uniqueDiffOn_convex (convex_halfSpace n) ?_
  refine ⟨fun _ => (1 : ℝ), mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy => ?_⟩
  have h : |y (Fin.last (n + 1)) - 1| < 1 / 2 :=
    lt_of_le_of_lt (norm_le_pi_norm (y - fun _ => (1 : ℝ)) (Fin.last (n + 1)))
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  show 0 ≤ y (Fin.last (n + 1))
  linarith [(abs_lt.mp h).1]

lemma uniqueDiffOn_of_relOpen {n : ℕ} {W : Set (Vec n)}
    (hW : ∃ U : Set (Vec n), IsOpen U ∧ W = U ∩ HalfSpace n) :
    UniqueDiffOn ℝ W := by
  rcases hW with ⟨U, hU, rfl⟩
  rw [inter_comm]
  exact (uniqueDiffOn_halfSpace n).inter hU

lemma BoundaryChart.uniqueDiffOn_target {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : BoundaryChart n M) : UniqueDiffOn ℝ e.target :=
  uniqueDiffOn_of_relOpen e.isOpen_target

lemma BoundaryChart.isOpen_preimage_invFun {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : BoundaryChart n M) {V : Set M} (hV : IsOpen V) :
    ∃ U : Set (Vec n), IsOpen U ∧ e.target ∩ e.invFun ⁻¹' V = U ∩ HalfSpace n := by
  rcases e.isOpen_target with ⟨U₀, hU₀, hEq₀⟩
  have hcont : ContinuousOn (fun y : HalfSpace n => e.invFun y.1) (Subtype.val ⁻¹' e.target) :=
    e.continuousOn_invFun.comp continuous_subtype_val.continuousOn fun _ h => h
  have hop_sub : IsOpen (Subtype.val ⁻¹' e.target : Set (HalfSpace n)) :=
    isOpen_induced_iff.mpr ⟨U₀, hU₀, by
      ext ⟨y, hy⟩; change y ∈ U₀ ↔ y ∈ e.target; rw [hEq₀]
      exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩⟩
  have hop_inter : IsOpen ((Subtype.val ⁻¹' e.target) ∩
      (fun y : HalfSpace n => e.invFun y.1) ⁻¹' V) :=
    hcont.isOpen_inter_preimage hop_sub hV
  rcases isOpen_induced_iff.mp hop_inter with ⟨U₁, hU₁, hEq₁⟩
  refine ⟨U₁, hU₁, ?_⟩
  ext y
  constructor
  · intro hy
    have hys : y ∈ HalfSpace n := e.target_subset hy.1
    have hm : (⟨y, hys⟩ : HalfSpace n) ∈ Subtype.val ⁻¹' U₁ := by
      rw [hEq₁]; exact hy
    exact ⟨hm, hys⟩
  · rintro ⟨hyU, hys⟩
    have hm : (⟨y, hys⟩ : HalfSpace n) ∈
        (Subtype.val ⁻¹' e.target) ∩ (fun z : HalfSpace n => e.invFun z.1) ⁻¹' V := by
      rw [← hEq₁]; exact hyU
    exact hm

lemma BoundaryChart.target_mem_nhdsWithin {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : BoundaryChart n M) {y : Vec n} (hy : y ∈ e.target) :
    e.target ∈ nhdsWithin y (HalfSpace n) := by
  rcases e.isOpen_target with ⟨U, hU, hEq⟩
  rw [hEq, inter_comm]
  exact inter_mem_nhdsWithin _ (hU.mem_nhds (by rw [hEq] at hy; exact hy.1))

lemma chart_derivWithin_transition {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b t : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) (ht : t ∈ Icc a b)
    {e₁ e₂ : BoundaryChart n M} (he₁ : e₁ ∈ S.atlas) (he₂ : e₂ ∈ S.atlas)
    (hc₁ : c t ∈ e₁.source) (hc₂ : c t ∈ e₂.source) :
    derivWithin (e₂.toFun ∘ c) (Icc a b) t =
      fderivWithin ℝ (e₂.toFun ∘ e₁.invFun) (e₁.target ∩ e₁.invFun ⁻¹' e₂.source)
        (e₁.toFun (c t)) (derivWithin (e₁.toFun ∘ c) (Icc a b) t) := by
  rcases hs.2.2 e₁ he₁ t ht hc₁ with ⟨δ₁, hδ₁, hm₁, hcd₁⟩
  rcases hs.2.2 e₂ he₂ t ht hc₂ with ⟨δ₂, hδ₂, hm₂, _⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let J := Icc a b ∩ Ioo (t - δ) (t + δ)
  have htJ : t ∈ J := ⟨ht, by linarith, by linarith⟩
  have hJ_nhds : J ∈ nhdsWithin t (Icc a b) :=
    inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith))
  have hsub₁ : J ⊆ Icc a b ∩ Ioo (t - δ₁) (t + δ₁) := fun s hs =>
    ⟨hs.1, lt_of_le_of_lt (by linarith [min_le_left δ₁ δ₂]) hs.2.1,
      lt_of_lt_of_le hs.2.2 (by linarith [min_le_left δ₁ δ₂])⟩
  have hsub₂ : J ⊆ Icc a b ∩ Ioo (t - δ₂) (t + δ₂) := fun s hs =>
    ⟨hs.1, lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) hs.2.1,
      lt_of_lt_of_le hs.2.2 (by linarith [min_le_right δ₁ δ₂])⟩
  let W := e₁.target ∩ e₁.invFun ⁻¹' e₂.source
  have hyW : e₁.toFun (c t) ∈ W :=
    ⟨e₁.mapsTo hc₁, by simp [e₁.left_inv (c t) hc₁, hc₂]⟩
  have hmapsW : MapsTo (e₁.toFun ∘ c) J W := fun s hs =>
    ⟨e₁.mapsTo (hm₁ (hsub₁ hs)), by
      simp [e₁.left_inv (c s) (hm₁ (hsub₁ hs)), hm₂ (hsub₂ hs)]⟩
  have htr : HasFDerivWithinAt (e₂.toFun ∘ e₁.invFun)
      (fderivWithin ℝ (e₂.toFun ∘ e₁.invFun) W (e₁.toFun (c t))) W (e₁.toFun (c t)) :=
    ((S.smooth_transition e₁ he₁ e₂ he₂).differentiableOn (by simp) _ hyW).hasFDerivWithinAt
  have hudJ : UniqueDiffWithinAt ℝ J t :=
    (uniqueDiffOn_Icc hs.1).uniqueDiffWithinAt ht |>.inter (isOpen_Ioo.mem_nhds htJ.2)
  have hd₁ : HasDerivWithinAt (e₁.toFun ∘ c) (derivWithin (e₁.toFun ∘ c) J t) J t :=
    ((hcd₁.mono hsub₁).differentiableOn (by simp) t htJ).hasDerivWithinAt
  have hcomp : HasDerivWithinAt ((e₂.toFun ∘ e₁.invFun) ∘ (e₁.toFun ∘ c))
      (fderivWithin ℝ (e₂.toFun ∘ e₁.invFun) W (e₁.toFun (c t))
        (derivWithin (e₁.toFun ∘ c) J t)) J t :=
    htr.comp_hasDerivWithinAt t hd₁ hmapsW
  have hcongr : HasDerivWithinAt (e₂.toFun ∘ c)
      (fderivWithin ℝ (e₂.toFun ∘ e₁.invFun) W (e₁.toFun (c t))
        (derivWithin (e₁.toFun ∘ c) J t)) J t :=
    hcomp.congr (fun s hs => by
      simp [Function.comp, e₁.left_inv (c s) (hm₁ (hsub₁ hs))])
      (by simp [Function.comp, e₁.left_inv (c t) hc₁])
  have heq₁ : derivWithin (e₁.toFun ∘ c) J t = derivWithin (e₁.toFun ∘ c) (Icc a b) t :=
    derivWithin_inter (Ioo_mem_nhds htJ.2.1 htJ.2.2)
  have heq₂ : derivWithin (e₂.toFun ∘ c) J t = derivWithin (e₂.toFun ∘ c) (Icc a b) t :=
    derivWithin_inter (Ioo_mem_nhds htJ.2.1 htJ.2.2)
  rw [← heq₂, ← heq₁]
  exact hcongr.derivWithin hudJ

lemma chart_metric_vel_eq {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b t : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) (ht : t ∈ Icc a b)
    {e₁ e₂ : BoundaryChart n M} (he₁ : e₁ ∈ S.atlas) (he₂ : e₂ ∈ S.atlas)
    (hc₁ : c t ∈ e₁.source) (hc₂ : c t ∈ e₂.source) :
    let v₁ := derivWithin (e₁.toFun ∘ c) (Icc a b) t
    let v₂ := derivWithin (e₂.toFun ∘ c) (Icc a b) t
    S.metric e₂ (e₂.toFun (c t)) v₂ v₂ = S.metric e₁ (e₁.toFun (c t)) v₁ v₁ ∧
      S.metric e₂ (e₂.toFun (c t)) (S.timeOrient e₂ (e₂.toFun (c t))) v₂ =
        S.metric e₁ (e₁.toFun (c t)) (S.timeOrient e₁ (e₁.toFun (c t))) v₁ := by
  have hdv := chart_derivWithin_transition S hs ht he₁ he₂ hc₁ hc₂
  refine ⟨?_, ?_⟩
  · rw [hdv]
    exact S.metric_compat e₁ he₁ e₂ he₂ (c t) ⟨hc₁, hc₂⟩ _ _
  · rw [hdv, ← S.timeOrient_compat e₁ he₁ e₂ he₂ (c t) ⟨hc₁, hc₂⟩]
    exact S.metric_compat e₁ he₁ e₂ he₂ (c t) ⟨hc₁, hc₂⟩ _ _

lemma pastCausalVel_any_chart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b t : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) (ht : t ∈ Icc a b)
    (hex : ∃ e₁ ∈ S.atlas, c t ∈ e₁.source ∧
      IsPastCausalVel S e₁ (e₁.toFun (c t)) (derivWithin (e₁.toFun ∘ c) (Icc a b) t))
    {e₂ : BoundaryChart n M} (he₂ : e₂ ∈ S.atlas) (hc₂ : c t ∈ e₂.source) :
    IsPastCausalVel S e₂ (e₂.toFun (c t)) (derivWithin (e₂.toFun ∘ c) (Icc a b) t) := by
  rcases hex with ⟨e₁, he₁, hc₁, h1, h2⟩
  have h := chart_metric_vel_eq S hs ht he₁ he₂ hc₁ hc₂
  exact ⟨h.1.symm ▸ h1, h.2.symm ▸ h2⟩

lemma lorentzianSpeed_eq_chart_on_piece {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b a₁ b₁ t : ℝ} {c : ℝ → M}
    (ha : a ≤ a₁) (hb : b₁ ≤ b) (hs : IsSmoothCurveOn S a₁ b₁ c)
    (ht : t ∈ Ioo a₁ b₁) {e : BoundaryChart n M} (he : e ∈ S.atlas) (hct : c t ∈ e.source) :
    lorentzianSpeed S c a b t =
      Real.sqrt (-(S.metric e (e.toFun (c t))
        (derivWithin (e.toFun ∘ c) (Icc a₁ b₁) t)
        (derivWithin (e.toFun ∘ c) (Icc a₁ b₁) t))) := by
  let e₀ := Classical.choose (S.cover (c t))
  have he₀ : e₀ ∈ S.atlas := (Classical.choose_spec (S.cover (c t))).1
  have hc₀ : c t ∈ e₀.source := (Classical.choose_spec (S.cover (c t))).2
  have h1 : derivWithin (e₀.toFun ∘ c) (Icc a b) t = deriv (e₀.toFun ∘ c) t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha ht.1) (lt_of_lt_of_le ht.2 hb))
  have h2 : derivWithin (e₀.toFun ∘ c) (Icc a₁ b₁) t = deriv (e₀.toFun ∘ c) t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hm := (chart_metric_vel_eq S hs ⟨le_of_lt ht.1, le_of_lt ht.2⟩ he he₀ hct hc₀).1
  show Real.sqrt (-(S.metric e₀ (e₀.toFun (c t))
      (derivWithin (e₀.toFun ∘ c) (Icc a b) t)
      (derivWithin (e₀.toFun ∘ c) (Icc a b) t))) = _
  rw [h1, ← h2, hm]

lemma continuousOn_derivWithin_smooth_piece {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) {e : BoundaryChart n M} (he : e ∈ S.atlas) :
    ContinuousOn (fun t => derivWithin (e.toFun ∘ c) (Icc a b) t)
      (Icc a b ∩ c ⁻¹' e.source) := by
  intro t ht
  rcases hs.2.2 e he t ht.1 ht.2 with ⟨δ, hδ, hm, hcd⟩
  let J := Icc a b ∩ Ioo (t - δ) (t + δ)
  have htJ : t ∈ J := ⟨ht.1, by linarith, by linarith⟩
  have hudJ : UniqueDiffOn ℝ J := (uniqueDiffOn_Icc hs.1).inter isOpen_Ioo
  have hcJ : ContinuousOn (derivWithin (e.toFun ∘ c) J) J := by
    have hf : ContinuousOn (fun s => (fderivWithin ℝ (e.toFun ∘ c) J s) 1) J :=
      ContinuousLinearMap.apply ℝ (Vec n) 1 |>.continuous.comp_continuousOn
        (hcd.continuousOn_fderivWithin hudJ (by simp))
    exact hf.congr fun s _ => rfl
  have heq : ∀ s ∈ J, derivWithin (e.toFun ∘ c) J s = derivWithin (e.toFun ∘ c) (Icc a b) s :=
    fun s hs' => derivWithin_inter (Ioo_mem_nhds hs'.2.1 hs'.2.2)
  have hcw : ContinuousWithinAt (derivWithin (e.toFun ∘ c) (Icc a b)) J t :=
    (hcJ t htJ).congr (fun s hs' => (heq s hs').symm) (heq t htJ).symm
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin hcw ?_
  exact inter_mem (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (nhdsWithin_le_nhds (Ioo_mem_nhds htJ.2.1 htJ.2.2))

lemma continuousOn_metric_entry {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas) :
    ContinuousOn (fun p : Vec n × Vec n × Vec n => S.metric e p.1 p.2.1 p.2.2)
      (e.target ×ˢ univ) := by
  have hEq : (fun p : Vec n × Vec n × Vec n => S.metric e p.1 p.2.1 p.2.2) =
      fun p => ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        p.2.1 i * p.2.2 j * S.metric e p.1 (Pi.single i 1) (Pi.single j 1) := by
    funext ⟨y, v, w⟩
    have hv : v = ∑ i : Fin (n + 2), v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hw : w = ∑ j : Fin (n + 2), w j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv, hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  refine continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => ?_
  have hc1 : ContinuousOn (fun p : Vec n × Vec n × Vec n => p.2.1 i * p.2.2 j)
      (e.target ×ˢ univ) :=
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))).continuousOn
  have hc2 : ContinuousOn
      (fun p : Vec n × Vec n × Vec n => S.metric e p.1 (Pi.single i 1) (Pi.single j 1))
      (e.target ×ˢ univ) :=
    (S.metric_smooth e he _ _).continuousOn.comp continuous_fst.continuousOn fun _ h => h.1
  exact hc1.mul hc2

lemma continuousOn_speed_piece {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) :
    ContinuousOn (lorentzianSpeed S c a b) (Icc a b) := by
  intro t ht
  rcases S.cover (c t) with ⟨e, he, hct⟩
  let W := Icc a b ∩ c ⁻¹' e.source
  have htW : t ∈ W := ⟨ht, hct⟩
  have hdv := continuousOn_derivWithin_smooth_piece S hs he
  have hyc : ContinuousOn (e.toFun ∘ c) W :=
    e.continuousOn_toFun.comp (hs.2.1.mono inter_subset_left) fun _ h => h.2
  have hmc : ContinuousOn (fun s => Real.sqrt (-(S.metric e (e.toFun (c s))
      (derivWithin (e.toFun ∘ c) (Icc a b) s) (derivWithin (e.toFun ∘ c) (Icc a b) s)))) W :=
    Real.continuous_sqrt.comp_continuousOn
      (((continuousOn_metric_entry S he).comp (hyc.prodMk (hdv.prodMk hdv))
        fun _ h => ⟨e.mapsTo h.2, trivial⟩).neg)
  have heq : ∀ s ∈ W, lorentzianSpeed S c a b s =
      Real.sqrt (-(S.metric e (e.toFun (c s))
        (derivWithin (e.toFun ∘ c) (Icc a b) s)
        (derivWithin (e.toFun ∘ c) (Icc a b) s))) := fun s hs' => by
    let e₀ := Classical.choose (S.cover (c s))
    have he₀ := (Classical.choose_spec (S.cover (c s))).1
    have hc₀ := (Classical.choose_spec (S.cover (c s))).2
    have hm := (chart_metric_vel_eq S hs hs'.1 he he₀ hs'.2 hc₀).1
    show Real.sqrt (-(S.metric e₀ (e₀.toFun (c s)) _ _)) = _
    rw [hm]
  have hW_nhds : W ∈ nhdsWithin t (Icc a b) := by
    have hc_at : ContinuousWithinAt c (Icc a b) t := hs.2.1 t ht
    exact inter_mem self_mem_nhdsWithin (hc_at.preimage_mem_nhdsWithin (e.isOpen_source.mem_nhds
      hct))
  exact ((hmc t htW).congr (fun s hs' => heq s hs') (heq t htW)).mono_of_mem_nhdsWithin hW_nhds

lemma speed_ae_eq_on_sub {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b a₁ b₁ : ℝ} {c : ℝ → M}
    (ha : a ≤ a₁) (hb : b₁ ≤ b) (hs : IsSmoothCurveOn S a₁ b₁ c) :
    lorentzianSpeed S c a b =ᵐ[volume.restrict (Icc a₁ b₁)] lorentzianSpeed S c a₁ b₁ := by
  have hsub : ∀ t ∈ Ioo a₁ b₁, lorentzianSpeed S c a b t = lorentzianSpeed S c a₁ b₁ t := by
    intro t ht
    rcases S.cover (c t) with ⟨e, he, hct⟩
    rw [lorentzianSpeed_eq_chart_on_piece S ha hb hs ht he hct,
      lorentzianSpeed_eq_chart_on_piece S le_rfl le_rfl hs ht he hct]
  change ∀ᵐ t ∂volume.restrict (Icc a₁ b₁), _ = _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hdiff : (Icc a₁ b₁ \ Ioo a₁ b₁ : Set ℝ) ⊆ ({a₁} ∪ {b₁}) := fun t ht => by
    rcases eq_or_lt_of_le ht.1.1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm ht.1.2 (not_lt.mp fun h2 => ht.2 ⟨hlt, h2⟩))
  have hnull : volume (Icc a₁ b₁ \ Ioo a₁ b₁) = 0 :=
    measure_mono_null hdiff (measure_union_null (by simp) (by simp))
  refine measure_mono_null (fun t ht => ?_) hnull
  rcases Classical.not_imp.mp ht with ⟨ht1, ht2⟩
  exact ⟨ht1, fun hio => ht2 (hsub t hio)⟩

lemma integrableOn_speed_of_pieces {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b : ℝ} {c : ℝ → M}
    {k : ℕ} {pts : Fin (k + 2) → ℝ}
    (hp0 : pts 0 = a) (hpl : pts (Fin.last (k + 1)) = b) (hpm : StrictMono pts)
    (hs : ∀ j : Fin (k + 1), IsSmoothCurveOn S (pts j.castSucc) (pts j.succ) c) :
    IntegrableOn (lorentzianSpeed S c a b) (Icc a b) ∧
      lorentzianLength S a b c =
        ∑ j : Fin (k + 1), lorentzianLength S (pts j.castSucc) (pts j.succ) c := by
  have hint_j : ∀ j : Fin (k + 1),
      IntegrableOn (lorentzianSpeed S c a b) (Icc (pts j.castSucc) (pts j.succ)) ∧
        ∫ t in Icc (pts j.castSucc) (pts j.succ), lorentzianSpeed S c a b t =
          lorentzianLength S (pts j.castSucc) (pts j.succ) c := fun j => by
    have ha : a ≤ pts j.castSucc := hp0 ▸ hpm.monotone (Fin.zero_le _)
    have hb : pts j.succ ≤ b := hpl ▸ hpm.monotone (Fin.le_last _)
    have hae := speed_ae_eq_on_sub S ha hb (hs j)
    have hi : IntegrableOn (lorentzianSpeed S c (pts j.castSucc) (pts j.succ))
        (Icc (pts j.castSucc) (pts j.succ)) :=
      (continuousOn_speed_piece S (hs j)).integrableOn_Icc
    exact ⟨hi.congr (Filter.EventuallyEq.symm hae), integral_congr_ae hae⟩
  have hrec : ∀ m : ℕ, (hm : m ≤ k + 1) →
      IntegrableOn (lorentzianSpeed S c a b) (Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩)) ∧
        ∫ t in Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩), lorentzianSpeed S c a b t =
          ∑ j ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m),
            lorentzianLength S (pts j.castSucc) (pts j.succ) c := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 2)) = 0 := Fin.ext rfl
      rw [h0, Icc_self]
      have hnull : volume ({pts 0} : Set ℝ) = 0 := by simp
      refine ⟨by simp [IntegrableOn, Measure.restrict_eq_zero.mpr hnull], ?_⟩
      simp [Measure.restrict_eq_zero.mpr hnull]
    | succ m ih =>
      have hm' : m ≤ k + 1 := Nat.le_of_succ_le hm
      rcases ih hm' with ⟨hi1, he1⟩
      let jm : Fin (k + 1) := ⟨m, hm⟩
      have hcs : jm.castSucc = ⟨m, Nat.lt_succ_of_le hm'⟩ := Fin.ext rfl
      have hsc : jm.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
      have hle1 : pts 0 ≤ pts jm.castSucc := hpm.monotone (Fin.zero_le _)
      have hle2 : pts jm.castSucc ≤ pts jm.succ := le_of_lt (hpm jm.castSucc_lt_succ)
      have hunion : Icc (pts 0) (pts jm.succ) =
          Icc (pts 0) (pts jm.castSucc) ∪ Icc (pts jm.castSucc) (pts jm.succ) :=
        (Icc_union_Icc_eq_Icc hle1 hle2).symm
      rw [← hsc, hunion]
      rw [← hcs] at hi1 he1
      have hi_tot : IntegrableOn (lorentzianSpeed S c a b)
          (Icc (pts 0) (pts jm.castSucc) ∪ Icc (pts jm.castSucc) (pts jm.succ)) :=
        hi1.union (hint_j jm).1
      refine ⟨hi_tot, ?_⟩
      have haed : AEDisjoint volume (Icc (pts 0) (pts jm.castSucc))
          (Icc (pts jm.castSucc) (pts jm.succ)) := by
        have hsub : Icc (pts 0) (pts jm.castSucc) ∩ Icc (pts jm.castSucc) (pts jm.succ) ⊆
            {pts jm.castSucc} := fun t ht => mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1)
        exact measure_mono_null hsub (by simp)
      rw [MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet hi1 (hint_j
        jm).1, he1, (hint_j jm).2]
      have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m + 1) =
          insert jm (Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr hlt
        · intro hi; rcases hi with rfl | hlt
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt hlt
      have hnot : jm ∉ Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m) := by simp [jm]
      rw [hfilt, Finset.sum_insert hnot, add_comm]
  rcases hrec (k + 1) le_rfl with ⟨hi, he⟩
  have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
  have hall : Finset.univ.filter (fun i : Fin (k + 1) => i.1 < k + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
  rw [hlast, hp0, hpl] at hi he
  rw [hall] at he
  exact ⟨hi, he⟩

lemma lorentzianLength_nonneg {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) :
    0 ≤ lorentzianLength S a b c :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => Real.sqrt_nonneg _

lemma pastCausal_lt {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) : a < b := by
  rcases hc with ⟨k, pts, hp0, hpl, hpm, _⟩
  rw [← hp0, ← hpl]
  exact hpm (Fin.lt_def.mpr (Nat.succ_pos k))

lemma pastCausal_continuousOn {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) : ContinuousOn c (Icc a b) := by
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hrec : ∀ m : ℕ, (hm : m ≤ k + 1) →
      ContinuousOn c (Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩)) := by
    intro m hm
    induction m with
    | zero =>
      have : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 2)) = 0 := Fin.ext rfl
      rw [this, Icc_self]; exact continuousOn_singleton _ _
    | succ m ih =>
      let jm : Fin (k + 1) := ⟨m, hm⟩
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := (hseg jm).1.2.1
      have hle1 : pts 0 ≤ pts jm.castSucc := hpm.monotone (Fin.zero_le _)
      have hle2 : pts jm.castSucc ≤ pts jm.succ := le_of_lt (hpm jm.castSucc_lt_succ)
      change ContinuousOn c (Icc (pts 0) (pts jm.succ))
      rw [← Icc_union_Icc_eq_Icc hle1 hle2]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
  have h := hrec (k + 1) le_rfl
  rw [hlast, hp0, hpl] at h; exact h

lemma pastTimelike_to_pastCausal_and_pos {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastTimelike S a b c) :
    IsPiecewiseSmoothPastCausal S a b c ∧ 0 < lorentzianLength S a b c := by
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hpc : IsPiecewiseSmoothPastCausal S a b c :=
    ⟨k, pts, hp0, hpl, hpm, fun j => ⟨(hseg j).1, fun t ht =>
      let ⟨e, he, hct, h1, h2⟩ := (hseg j).2 t ht
      ⟨e, he, hct, le_of_lt h1, h2⟩⟩⟩
  refine ⟨hpc, ?_⟩
  rw [(integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).2]
  refine Finset.sum_pos' (fun j _ => lorentzianLength_nonneg S _ _ _) ⟨0, Finset.mem_univ 0, ?_⟩
  let a₀ := pts (0 : Fin (k + 1)).castSucc
  let b₀ := pts (0 : Fin (k + 1)).succ
  have hlt : a₀ < b₀ := hpm (Fin.castSucc_lt_succ)
  have hcont := continuousOn_speed_piece S (hseg 0).1
  have hpos_all : ∀ t ∈ Icc a₀ b₀, 0 < lorentzianSpeed S c a₀ b₀ t := fun t ht => by
    rcases (hseg 0).2 t ht with ⟨e, he, hct, hneg, _⟩
    let e₀ := Classical.choose (S.cover (c t))
    have he₀ := (Classical.choose_spec (S.cover (c t))).1
    have hc₀ := (Classical.choose_spec (S.cover (c t))).2
    have hm := (chart_metric_vel_eq S (hseg 0).1 ht he he₀ hct hc₀).1
    show 0 < Real.sqrt (-(S.metric e₀ (e₀.toFun (c t)) _ _))
    rw [hm]; exact Real.sqrt_pos.mpr (neg_pos.mpr hneg)
  rcases isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_of_lt hlt)) hcont with ⟨tm, htm, hmin⟩
  have hm_pos : 0 < lorentzianSpeed S c a₀ b₀ tm := hpos_all tm htm
  have hle : ∫ _ in a₀..b₀, lorentzianSpeed S c a₀ b₀ tm ≤
      ∫ t in a₀..b₀, lorentzianSpeed S c a₀ b₀ t :=
    intervalIntegral.integral_mono_on (le_of_lt hlt) intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc (le_of_lt hlt)) fun t ht => hmin ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have heq : lorentzianLength S a₀ b₀ c = ∫ t in a₀..b₀, lorentzianSpeed S c a₀ b₀ t := by
    dsimp [lorentzianLength]
    rw [intervalIntegral.integral_of_le (le_of_lt hlt), MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) hm_pos) hle

lemma smoothCurveOn_restrict {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b a' b' : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) (ha : a ≤ a') (hlt : a' < b') (hb : b' ≤ b) :
    IsSmoothCurveOn S a' b' c ∧
      ∀ e ∈ S.atlas, ∀ t ∈ Icc a' b', c t ∈ e.source →
        derivWithin (e.toFun ∘ c) (Icc a' b') t = derivWithin (e.toFun ∘ c) (Icc a b) t := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨⟨hlt, hs.2.1.mono hsub, fun e he t ht hct => ?_⟩, fun e he t ht hct => ?_⟩
  · rcases hs.2.2 e he t (hsub ht) hct with ⟨δ, hδ, hm, hcd⟩
    have hsub' : Icc a' b' ∩ Ioo (t - δ) (t + δ) ⊆ Icc a b ∩ Ioo (t - δ) (t + δ) :=
      inter_subset_inter_left _ hsub
    exact ⟨δ, hδ, hm.mono hsub' Subset.rfl, hcd.mono hsub'⟩
  · rcases hs.2.2 e he t (hsub ht) hct with ⟨δ, hδ, _, hcd⟩
    let J := Icc a b ∩ Ioo (t - δ) (t + δ)
    let J' := Icc a' b' ∩ Ioo (t - δ) (t + δ)
    have htJ : t ∈ J := ⟨hsub ht, by linarith, by linarith⟩
    have htJ' : t ∈ J' := ⟨ht, by linarith, by linarith⟩
    have hd : HasDerivWithinAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) J t) J t :=
      (hcd.differentiableOn (by simp) t htJ).hasDerivWithinAt
    have hd' : HasDerivWithinAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) J t) J' t :=
      hd.mono (inter_subset_inter_left _ hsub)
    have hud' : UniqueDiffWithinAt ℝ J' t :=
      ((uniqueDiffOn_Icc hlt).uniqueDiffWithinAt ht).inter (isOpen_Ioo.mem_nhds htJ'.2)
    have h1 : derivWithin (e.toFun ∘ c) J' t = derivWithin (e.toFun ∘ c) (Icc a' b') t :=
      derivWithin_inter (Ioo_mem_nhds htJ'.2.1 htJ'.2.2)
    have h2 : derivWithin (e.toFun ∘ c) J t = derivWithin (e.toFun ∘ c) (Icc a b) t :=
      derivWithin_inter (Ioo_mem_nhds htJ.2.1 htJ.2.2)
    rw [← h1, ← h2, hd'.derivWithin hud']

lemma pastCausal_restrict {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b a' b' : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) (ha : a ≤ a') (hlt : a' < b') (hb : b' ≤ b) :
    IsPiecewiseSmoothPastCausal S a' b' c ∧
      lorentzianLength S a' b' c = ∫ t in Icc a' b', lorentzianSpeed S c a b t := by
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  classical
  let raw : Finset ℝ := insert a' (insert b'
    ((Finset.univ.image pts).filter fun x => a' < x ∧ x < b'))
  have ha_mem : a' ∈ raw := Finset.mem_insert_self _ _
  have hb_mem : b' ∈ raw := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard_ge : 2 ≤ raw.card := by
    have : ({a', b'} : Finset ℝ) ⊆ raw := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha_mem
      · exact hb_mem
    have hc2 : ({a', b'} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hlt)
    exact hc2 ▸ Finset.card_le_card this
  let m : ℕ := raw.card - 2
  have hm_card : raw.card = m + 2 := by omega
  let qts : Fin (m + 2) → ℝ := fun i => raw.orderEmbOfFin hm_card i
  have hqm : StrictMono qts := (raw.orderEmbOfFin hm_card).strictMono
  have hraw_bounds : ∀ x ∈ raw, a' ≤ x ∧ x ≤ b' := fun x hx => by
    simp only [raw, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, le_of_lt hlt⟩
    · exact ⟨le_of_lt hlt, le_rfl⟩
    · exact ⟨le_of_lt h1, le_of_lt h2⟩
  have hq0 : qts 0 = a' := by
    have ha_rng : a' ∈ range (raw.orderEmbOfFin hm_card) := by
      rw [Finset.range_orderEmbOfFin raw hm_card]; exact ha_mem
    rcases ha_rng with ⟨i, hi⟩
    exact le_antisymm (by rw [← hi]; exact hqm.monotone (Fin.zero_le i))
      (hraw_bounds (qts 0) (Finset.orderEmbOfFin_mem raw hm_card 0)).1
  have hql : qts (Fin.last (m + 1)) = b' := by
    have hb_rng : b' ∈ range (raw.orderEmbOfFin hm_card) := by
      rw [Finset.range_orderEmbOfFin raw hm_card]; exact hb_mem
    rcases hb_rng with ⟨i, hi⟩
    exact le_antisymm
      (hraw_bounds (qts (Fin.last (m + 1))) (Finset.orderEmbOfFin_mem raw hm_card _)).2
      (by rw [← hi]; exact hqm.monotone (Fin.le_last i))
  have hsub_piece : ∀ r : Fin (m + 1), ∃ j : Fin (k + 1),
      pts j.castSucc ≤ qts r.castSucc ∧ qts r.succ ≤ pts j.succ := by
    intro r
    have hr1 : a ≤ qts r.castSucc :=
      ha.trans (hq0 ▸ hqm.monotone (Fin.zero_le r.castSucc))
    have hr2 : qts r.succ ≤ b :=
      (hql ▸ hqm.monotone (Fin.le_last r.succ)).trans hb
    have hrl : qts r.castSucc < qts r.succ := hqm r.castSucc_lt_succ
    let mid := (qts r.castSucc + qts r.succ) / 2
    have hmid_lt1 : qts r.castSucc < mid := by dsimp [mid]; linarith
    have hmid_lt2 : mid < qts r.succ := by dsimp [mid]; linarith
    have hmid_mem : mid ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hex : ∃ j : Fin (k + 1), mid ≤ pts j.succ :=
      ⟨⟨k, Nat.lt_succ_self k⟩, by
        have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.ext rfl
        rw [this, hpl]; exact hmid_mem.2⟩
    let S' := Finset.univ.filter fun j : Fin (k + 1) => mid ≤ pts j.succ
    let j := Finset.min' S' (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hj_hi : mid ≤ pts j.succ := (Finset.mem_filter.mp (Finset.min'_mem S' _)).2
    have hj_lo : pts j.castSucc ≤ mid := by
      by_cases hj0 : j.1 = 0
      · have : j.castSucc = 0 := Fin.ext hj0
        rw [this, hp0]; exact hmid_mem.1
      · let jp : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
        have hltj : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
        have hnot : jp ∉ S' := fun hm => not_le.mpr hltj (Finset.min'_le S' jp hm)
        have hgt : pts jp.succ < mid := not_le.mp fun hle =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩)
        have heq : jp.succ = j.castSucc := Fin.ext (by dsimp [jp]; omega)
        rw [heq] at hgt; exact le_of_lt hgt
    have hno_between : ∀ x ∈ raw, ¬ (qts r.castSucc < x ∧ x < qts r.succ) := by
      intro x hx ⟨h1, h2⟩
      have hx_rng : x ∈ range (raw.orderEmbOfFin hm_card) := by
        rw [Finset.range_orderEmbOfFin raw hm_card]; exact hx
      rcases hx_rng with ⟨i, rfl⟩
      have hi1 : r.1 < i.1 := hqm.lt_iff_lt.mp h1
      have hi2 : i.1 < r.1 + 1 := hqm.lt_iff_lt.mp h2
      omega
    refine ⟨j, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hraw_p : pts j.castSucc ∈ raw := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem pts (Finset.mem_univ _), ?_, ?_⟩))
        · exact lt_of_le_of_lt (hq0 ▸ hqm.monotone (Fin.zero_le _)) hgt
        · exact lt_of_le_of_lt hj_lo (lt_of_lt_of_le (by linarith)
            (hql ▸ hqm.monotone (Fin.le_last r.succ)))
      exact hno_between _ hraw_p ⟨hgt, by linarith⟩
    · by_contra hlt'; push Not at hlt'
      have hraw_p : pts j.succ ∈ raw := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem pts (Finset.mem_univ _), ?_, ?_⟩))
        · exact lt_of_le_of_lt (hq0 ▸ hqm.monotone (Fin.zero_le r.castSucc)) (by linarith)
        · exact lt_of_lt_of_le hlt' (hql ▸ hqm.monotone (Fin.le_last r.succ))
      exact hno_between _ hraw_p ⟨by linarith, hlt'⟩
  have hqseg : ∀ r : Fin (m + 1),
      IsSmoothCurveOn S (qts r.castSucc) (qts r.succ) c ∧
        ∀ t ∈ Icc (qts r.castSucc) (qts r.succ),
          ∃ e ∈ S.atlas, c t ∈ e.source ∧
            IsPastCausalVel S e (e.toFun (c t))
              (derivWithin (e.toFun ∘ c) (Icc (qts r.castSucc) (qts r.succ)) t) := fun r => by
    rcases hsub_piece r with ⟨j, hj1, hj2⟩
    have hsr := smoothCurveOn_restrict (hseg j).1 hj1 (hqm r.castSucc_lt_succ) hj2
    refine ⟨hsr.1, fun t ht => ?_⟩
    rcases (hseg j).2 t ⟨hj1.trans ht.1, ht.2.trans hj2⟩ with ⟨e, he, hct, hvel⟩
    refine ⟨e, he, hct, ?_⟩
    rw [hsr.2 e he t ht hct]; exact hvel
  refine ⟨⟨m, qts, hq0, hql, hqm, hqseg⟩, ?_⟩
  rw [(integrableOn_speed_of_pieces S hq0 hql hqm fun r => (hqseg r).1).2]
  have hint_ab := (integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).1
  have hsplit_ab : ∫ t in Icc a' b', lorentzianSpeed S c a b t =
      ∑ r : Fin (m + 1), ∫ t in Icc (qts r.castSucc) (qts r.succ), lorentzianSpeed S c a b t := by
    have hrec : ∀ l : ℕ, (hl : l ≤ m + 1) →
        ∫ t in Icc (qts 0) (qts ⟨l, Nat.lt_succ_of_le hl⟩), lorentzianSpeed S c a b t =
          ∑ r ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < l),
            ∫ t in Icc (qts r.castSucc) (qts r.succ), lorentzianSpeed S c a b t := by
      intro l hl
      induction l with
      | zero =>
        have h0 : (⟨0, Nat.lt_succ_of_le hl⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
        rw [h0, Icc_self]
        have hnull : volume ({qts 0} : Set ℝ) = 0 := by simp
        simp [Measure.restrict_eq_zero.mpr hnull]
      | succ l ih =>
        let rl : Fin (m + 1) := ⟨l, hl⟩
        have hle1 : qts 0 ≤ qts rl.castSucc := hqm.monotone (Fin.zero_le _)
        have hle2 : qts rl.castSucc ≤ qts rl.succ := le_of_lt (hqm rl.castSucc_lt_succ)
        have hsub1 : Icc (qts 0) (qts rl.castSucc) ⊆ Icc a b :=
          Icc_subset_Icc (ha.trans (le_of_eq hq0.symm))
            ((hql ▸ hqm.monotone (Fin.le_last rl.castSucc)).trans hb)
        have hsub2 : Icc (qts rl.castSucc) (qts rl.succ) ⊆ Icc a b :=
          Icc_subset_Icc (ha.trans (hq0 ▸ hqm.monotone (Fin.zero_le rl.castSucc)))
            ((hql ▸ hqm.monotone (Fin.le_last rl.succ)).trans hb)
        have haed : AEDisjoint volume (Icc (qts 0) (qts rl.castSucc))
            (Icc (qts rl.castSucc) (qts rl.succ)) :=
          measure_mono_null (fun t ht => mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1))
            (by simp)
        change ∫ t in Icc (qts 0) (qts rl.succ), _ = _
        rw [← Icc_union_Icc_eq_Icc hle1 hle2,
          MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet
            (hint_ab.mono_set hsub1) (hint_ab.mono_set hsub2)]
        have hih : (∫ t in Icc (qts 0) (qts rl.castSucc), lorentzianSpeed S c a b t) = _ :=
          ih (Nat.le_of_succ_le hl)
        rw [hih]
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => i.1 < l + 1) =
            insert rl (Finset.univ.filter (fun i : Fin (m + 1) => i.1 < l)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hi
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt'
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr hlt'
          · intro h'; rcases h' with rfl | hlt'
            · exact Nat.lt_succ_self l
            · exact Nat.lt_succ_of_lt hlt'
        rw [hfilt, Finset.sum_insert (by simp [rl]), add_comm]
    have := hrec (m + 1) le_rfl
    have hlast : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext rfl
    have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.1 < m + 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
    rw [hlast, hq0, hql, hall] at this; exact this
  rw [hsplit_ab]
  refine Finset.sum_congr rfl fun r _ => ?_
  have ha_r : a ≤ qts r.castSucc := ha.trans (hq0 ▸ hqm.monotone (Fin.zero_le _))
  have hb_r : qts r.succ ≤ b := (hql ▸ hqm.monotone (Fin.le_last r.succ)).trans hb
  exact (integral_congr_ae (speed_ae_eq_on_sub S ha_r hb_r (hqseg r).1)).symm

lemma lorentzianLength_split {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a m b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) (ham : a ≤ m) (hmb : m ≤ b) :
    lorentzianLength S a b c = lorentzianLength S a m c + lorentzianLength S m b c := by
  have hzero : ∀ x : ℝ, lorentzianLength S x x c = 0 := fun x => by
    dsimp [lorentzianLength]
    rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
  rcases eq_or_lt_of_le ham with rfl | hlt1
  · rw [hzero a, zero_add]
  rcases eq_or_lt_of_le hmb with rfl | hlt2
  · rw [hzero m, add_zero]
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hint := (integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).1
  have hc' : IsPiecewiseSmoothPastCausal S a b c := ⟨k, pts, hp0, hpl, hpm, hseg⟩
  rw [(pastCausal_restrict hc' le_rfl hlt1 hmb).2, (pastCausal_restrict hc' ham hlt2 le_rfl).2]
  dsimp [lorentzianLength]
  have haed : AEDisjoint volume (Icc a m) (Icc m b) :=
    measure_mono_null (fun t ht => mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1)) (by simp)
  rw [← Icc_union_Icc_eq_Icc ham hmb,
    MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet
      (hint.mono_set (Icc_subset_Icc le_rfl hmb)) (hint.mono_set (Icc_subset_Icc ham le_rfl))]

lemma pastCausal_rescale {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b a' b' : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) (h' : a' < b') :
    let φ : ℝ → ℝ := fun s => a + (b - a) / (b' - a') * (s - a')
    IsPiecewiseSmoothPastCausal S a' b' (c ∘ φ) ∧
      (c ∘ φ) a' = c a ∧ (c ∘ φ) b' = c b ∧
      lorentzianLength S a' b' (c ∘ φ) = lorentzianLength S a b c := by
  intro φ
  have hab : a < b := pastCausal_lt hc
  let lam : ℝ := (b - a) / (b' - a')
  have hlam : 0 < lam := div_pos (sub_pos.mpr hab) (sub_pos.mpr h')
  have hφa : φ a' = a := by simp [φ]
  have hφb : φ b' = b := by
    dsimp [φ]; rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr h'))]; ring
  have hφ_mono : StrictMono φ := fun x y hxy => by
    dsimp [φ]; linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a') hlam]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  let qts : Fin (k + 2) → ℝ := fun i => a' + (pts i - a) / lam
  have hφq : ∀ i : Fin (k + 2), φ (qts i) = pts i := fun i => by
    dsimp [φ, qts, lam]
    have h1 : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have h2 : b' - a' ≠ 0 := ne_of_gt (sub_pos.mpr h')
    field_simp; ring
  have hq0 : qts 0 = a' := by simp [qts, hp0]
  have hql : qts (Fin.last (k + 1)) = b' := by
    dsimp [qts, lam]; rw [hpl]
    have h1 : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have h2 : b' - a' ≠ 0 := ne_of_gt (sub_pos.mpr h')
    field_simp; ring
  have hqm : StrictMono qts := fun i j hij => by
    dsimp [qts]; linarith [div_lt_div_of_pos_right (sub_lt_sub_right (hpm hij) a) hlam]
  have hmaps_j : ∀ j : Fin (k + 1),
      MapsTo φ (Icc (qts j.castSucc) (qts j.succ)) (Icc (pts j.castSucc) (pts j.succ)) :=
    fun j s hs => ⟨hφq j.castSucc ▸ hφ_mono.monotone hs.1, hφq j.succ ▸ hφ_mono.monotone hs.2⟩
  have hderiv_j : ∀ (j : Fin (k + 1)) (e : BoundaryChart n M), e ∈ S.atlas →
      ∀ s ∈ Icc (qts j.castSucc) (qts j.succ), c (φ s) ∈ e.source →
        derivWithin (e.toFun ∘ c ∘ φ) (Icc (qts j.castSucc) (qts j.succ)) s =
          lam • derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s) := by
    intro j e he s hs hcs
    rcases (hseg j).1.2.2 e he (φ s) (hmaps_j j hs) hcs with ⟨δ, hδ, _, hcd⟩
    have hδ' : 0 < δ / lam := div_pos hδ hlam
    let Jq := Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ / lam) (s + δ / lam)
    let Jp := Icc (pts j.castSucc) (pts j.succ) ∩ Ioo (φ s - δ) (φ s + δ)
    have hmJ : MapsTo φ Jq Jp := fun u hu => by
      refine ⟨hmaps_j j hu.1, ?_, ?_⟩
      · have : -(δ / lam) < u - s := by linarith [hu.2.1]
        have := mul_lt_mul_of_pos_left this hlam
        rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hlam)] at this
        have hdiff : φ u - φ s = lam * (u - s) := by dsimp [φ, lam]; ring
        linarith
      · have : u - s < δ / lam := by linarith [hu.2.2]
        have := mul_lt_mul_of_pos_left this hlam
        rw [mul_div_cancel₀ _ (ne_of_gt hlam)] at this
        have hdiff : φ u - φ s = lam * (u - s) := by dsimp [φ, lam]; ring
        linarith
    have hsJq : s ∈ Jq := ⟨hs, by linarith, by linarith⟩
    have hφsJp : φ s ∈ Jp := hmJ hsJq
    have hd_ec : HasDerivWithinAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) Jp (φ s)) Jp (φ s) :=
      (hcd.differentiableOn (by simp) (φ s) hφsJp).hasDerivWithinAt
    have hd_φ : HasDerivWithinAt φ lam Jq s := by
      have h1 : HasDerivAt φ lam s := by
        simpa [φ, lam] using ((hasDerivAt_id s).sub_const a').const_mul lam |>.const_add a
      exact h1.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (e.toFun ∘ c ∘ φ)
        (lam • derivWithin (e.toFun ∘ c) Jp (φ s)) Jq s := hd_ec.scomp s hd_φ hmJ
    have hud : UniqueDiffWithinAt ℝ Jq s :=
      ((uniqueDiffOn_Icc (hqm j.castSucc_lt_succ)).uniqueDiffWithinAt hs).inter
        (isOpen_Ioo.mem_nhds hsJq.2)
    have h1 : derivWithin (e.toFun ∘ c ∘ φ) Jq s =
        derivWithin (e.toFun ∘ c ∘ φ) (Icc (qts j.castSucc) (qts j.succ)) s :=
      derivWithin_inter (Ioo_mem_nhds hsJq.2.1 hsJq.2.2)
    have h2 : derivWithin (e.toFun ∘ c) Jp (φ s) =
        derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s) :=
      derivWithin_inter (Ioo_mem_nhds hφsJp.2.1 hφsJp.2.2)
    rw [← h1, ← h2]
    exact hcomp.derivWithin hud
  have hqseg : ∀ j : Fin (k + 1),
      IsSmoothCurveOn S (qts j.castSucc) (qts j.succ) (c ∘ φ) ∧
        ∀ s ∈ Icc (qts j.castSucc) (qts j.succ),
          ∃ e ∈ S.atlas, (c ∘ φ) s ∈ e.source ∧
            IsPastCausalVel S e (e.toFun ((c ∘ φ) s))
              (derivWithin (e.toFun ∘ c ∘ φ) (Icc (qts j.castSucc) (qts j.succ)) s) := fun j => by
    refine ⟨⟨hqm j.castSucc_lt_succ,
        (hseg j).1.2.1.comp hφ_cd.continuous.continuousOn (hmaps_j j),
        fun e he s hs hcs => ?_⟩, fun s hs => ?_⟩
    · rcases (hseg j).1.2.2 e he (φ s) (hmaps_j j hs) hcs with ⟨δ, hδ, hm, hcd⟩
      have hδ' : 0 < δ / lam := div_pos hδ hlam
      have hmJ : MapsTo φ (Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ / lam) (s + δ / lam))
          (Icc (pts j.castSucc) (pts j.succ) ∩ Ioo (φ s - δ) (φ s + δ)) := fun u hu => by
        have hdiff : φ u - φ s = lam * (u - s) := by dsimp [φ, lam]; ring
        refine ⟨hmaps_j j hu.1, ?_, ?_⟩
        · have := mul_lt_mul_of_pos_left (show -(δ / lam) < u - s by linarith [hu.2.1]) hlam
          rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hlam)] at this; linarith
        · have := mul_lt_mul_of_pos_left (show u - s < δ / lam by linarith [hu.2.2]) hlam
          rw [mul_div_cancel₀ _ (ne_of_gt hlam)] at this; linarith
      exact ⟨δ / lam, hδ', hm.comp hmJ, hcd.comp hφ_cd.contDiffOn hmJ⟩
    · rcases (hseg j).2 (φ s) (hmaps_j j hs) with ⟨e, he, hcs, hv1, hv2⟩
      refine ⟨e, he, hcs, ?_⟩
      rw [hderiv_j j e he s hs hcs]
      refine ⟨?_, ?_⟩
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam)
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam) hv1)
      · simp only [map_smul, smul_eq_mul]; exact mul_pos hlam hv2
  refine ⟨⟨k, qts, hq0, hql, hqm, hqseg⟩, by simp [Function.comp, hφa],
    by simp [Function.comp, hφb], ?_⟩
  rw [(integrableOn_speed_of_pieces S hq0 hql hqm fun j => (hqseg j).1).2,
    (integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsp_eq : ∀ s ∈ Icc (qts j.castSucc) (qts j.succ),
      lorentzianSpeed S (c ∘ φ) (qts j.castSucc) (qts j.succ) s =
        lam * lorentzianSpeed S c (pts j.castSucc) (pts j.succ) (φ s) := fun s hs => by
    let e := Classical.choose (S.cover (c (φ s)))
    have he := (Classical.choose_spec (S.cover (c (φ s)))).1
    have hcs := (Classical.choose_spec (S.cover (c (φ s)))).2
    show Real.sqrt (-(S.metric e (e.toFun (c (φ s)))
        (derivWithin (e.toFun ∘ c ∘ φ) (Icc (qts j.castSucc) (qts j.succ)) s) _)) =
      lam * Real.sqrt (-(S.metric e (e.toFun (c (φ s)))
        (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s)) _))
    rw [hderiv_j j e he s hs hcs]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hEq : -(lam * (lam * S.metric e (e.toFun (c (φ s)))
        (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s))
        (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s)))) =
        lam ^ 2 * -(S.metric e (e.toFun (c (φ s)))
          (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s))
          (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) (φ s))) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam)]
  have hle_q := le_of_lt (hqm j.castSucc_lt_succ)
  have hle_p := le_of_lt (hpm j.castSucc_lt_succ)
  dsimp [lorentzianLength]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_q,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_p]
  have hcongr : ∫ s in qts j.castSucc..qts j.succ,
      lorentzianSpeed S (c ∘ φ) (qts j.castSucc) (qts j.succ) s =
      ∫ s in qts j.castSucc..qts j.succ,
        lorentzianSpeed S c (pts j.castSucc) (pts j.succ) (lam * s + (a - lam * a')) * lam := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hle_q] at hs
    have hφs : φ s = lam * s + (a - lam * a') := by dsimp [φ, lam]; ring
    rw [hsp_eq s hs, hφs, mul_comm]
  rw [hcongr, intervalIntegral.integral_comp_mul_add
    (fun u => lorentzianSpeed S c (pts j.castSucc) (pts j.succ) u * lam) (ne_of_gt hlam)]
  simp only [intervalIntegral.integral_mul_const, smul_eq_mul]
  rw [mul_comm _ lam, inv_mul_cancel_left₀ (ne_of_gt hlam)]
  have h1 : lam * qts j.castSucc + (a - lam * a') = pts j.castSucc := by
    rw [← hφq j.castSucc]; dsimp [φ, lam]; ring
  have h2 : lam * qts j.succ + (a - lam * a') = pts j.succ := by
    rw [← hφq j.succ]; dsimp [φ, lam]; ring
  rw [h1, h2]

lemma pastCausal_concat {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a m b : ℝ} {c₁ c₂ : ℝ → M}
    (hc₁ : IsPiecewiseSmoothPastCausal S a m c₁)
    (hc₂ : IsPiecewiseSmoothPastCausal S m b c₂)
    (hjoin : c₁ m = c₂ m) :
    let c : ℝ → M := fun t => if t ≤ m then c₁ t else c₂ t
    IsPiecewiseSmoothPastCausal S a b c ∧
      c a = c₁ a ∧ c b = c₂ b ∧
      lorentzianLength S a b c = lorentzianLength S a m c₁ + lorentzianLength S m b c₂ := by
  intro c
  have ham : a < m := pastCausal_lt hc₁
  have hmb : m < b := pastCausal_lt hc₂
  have hcongr1 : ∀ t ∈ Icc a m, c t = c₁ t := fun t ht => if_pos ht.2
  have hcongr2 : ∀ t ∈ Icc m b, c t = c₂ t := fun t ht => by
    by_cases h : t ≤ m
    · have : t = m := le_antisymm h ht.1; subst this; simp [c, hjoin]
    · exact if_neg h
  have hpiece_congr : ∀ {x y : ℝ} {f g : ℝ → M}, (∀ t ∈ Icc x y, f t = g t) →
      IsSmoothCurveOn S x y g →
      IsSmoothCurveOn S x y f ∧
        ∀ e ∈ S.atlas, ∀ t ∈ Icc x y,
          derivWithin (e.toFun ∘ f) (Icc x y) t = derivWithin (e.toFun ∘ g) (Icc x y) t := by
    intro x y f g hfg hs
    refine ⟨⟨hs.1, hs.2.1.congr hfg, fun e he t ht hft => ?_⟩, fun e _ t ht =>
      derivWithin_congr (fun s hs' => by simp [hfg s hs']) (by simp [hfg t ht])⟩
    rw [hfg t ht] at hft
    rcases hs.2.2 e he t ht hft with ⟨δ, hδ, hm, hcd⟩
    refine ⟨δ, hδ, fun s hs' => by rw [hfg s hs'.1]; exact hm hs',
      hcd.congr fun s hs' => by simp [hfg s hs'.1]⟩
  rcases hc₁ with ⟨k₁, p₁, hp₁0, hp₁l, hp₁m, hs₁⟩
  rcases hc₂ with ⟨k₂, p₂, hp₂0, hp₂l, hp₂m, hs₂⟩
  let k : ℕ := k₁ + 1 + k₂
  let pts : Fin (k + 2) → ℝ := fun i =>
    if hi : i.1 ≤ k₁ + 1 then p₁ ⟨i.1, Nat.lt_succ_of_le hi⟩
    else p₂ ⟨i.1 - (k₁ + 1), by omega⟩
  have hp0 : pts 0 = a := by simp [pts, hp₁0]
  have hpl : pts (Fin.last (k + 1)) = b := by
    have hnot : ¬ k + 1 ≤ k₁ + 1 := by omega
    have hsub : k + 1 - (k₁ + 1) = k₂ + 1 := by omega
    have hnot' : ¬ (Fin.last (k + 1)).1 ≤ k₁ + 1 := by dsimp; omega
    dsimp only [pts]; rw [dif_neg hnot']
    exact (congr_arg p₂ (Fin.ext (show (Fin.last (k + 1)).1 - (k₁ + 1) = k₂ + 1 by
      dsimp; omega))).trans hp₂l
  have hpm : StrictMono pts := fun i j hij => by
    have hij' : i.1 < j.1 := hij
    dsimp [pts]
    split_ifs with hi hj hj
    · exact hp₁m (Fin.lt_def.mpr hij')
    · have h1 : p₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ m :=
        hp₁l ▸ hp₁m.monotone (Fin.le_last _)
      have h2 : m < p₂ ⟨j.1 - (k₁ + 1), by omega⟩ :=
        hp₂0 ▸ hp₂m (Fin.lt_def.mpr (by dsimp; omega))
      exact lt_of_le_of_lt h1 h2
    · omega
    · exact hp₂m (Fin.lt_def.mpr (by dsimp; omega))
  have hseg : ∀ j : Fin (k + 1),
      IsSmoothCurveOn S (pts j.castSucc) (pts j.succ) c ∧
        ∀ t ∈ Icc (pts j.castSucc) (pts j.succ),
          ∃ e ∈ S.atlas, c t ∈ e.source ∧
            IsPastCausalVel S e (e.toFun (c t))
              (derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) t) := fun j => by
    by_cases hj : j.1 < k₁ + 1
    · let j₁ : Fin (k₁ + 1) := ⟨j.1, hj⟩
      have hc1 : pts j.castSucc = p₁ j₁.castSucc := dif_pos (Nat.le_of_lt hj)
      have hc2 : pts j.succ = p₁ j₁.succ := dif_pos hj
      rw [hc1, hc2]
      have hsub : Icc (p₁ j₁.castSucc) (p₁ j₁.succ) ⊆ Icc a m :=
        Icc_subset_Icc (hp₁0 ▸ hp₁m.monotone (Fin.zero_le _))
          (hp₁l ▸ hp₁m.monotone (Fin.le_last _))
      have hpc := hpiece_congr (fun t ht => hcongr1 t (hsub ht)) (hs₁ j₁).1
      refine ⟨hpc.1, fun t ht => ?_⟩
      rcases (hs₁ j₁).2 t ht with ⟨e, he, hct, hv⟩
      refine ⟨e, he, by rw [hcongr1 t (hsub ht)]; exact hct, ?_⟩
      rw [hcongr1 t (hsub ht), hpc.2 e he t ht]; exact hv
    · let j₂ : Fin (k₂ + 1) := ⟨j.1 - (k₁ + 1), by omega⟩
      have hc1 : pts j.castSucc = p₂ j₂.castSucc := by
        by_cases heq : j.1 = k₁ + 1
        · dsimp [pts]; rw [dif_pos (le_of_eq heq)]
          have hl1 : (⟨j.1, Nat.lt_succ_of_le (le_of_eq heq)⟩ : Fin (k₁ + 2)) =
              Fin.last (k₁ + 1) := Fin.ext heq
          have hl2 : j₂.castSucc = 0 := Fin.ext (by dsimp [j₂]; omega)
          rw [hl1, hl2, hp₁l, hp₂0]
        · have hnot' : ¬ j.castSucc.1 ≤ k₁ + 1 := by simp only [Fin.val_castSucc]; omega
          dsimp only [pts]; rw [dif_neg hnot']
          exact congr_arg p₂ (Fin.ext rfl)
      have hc2 : pts j.succ = p₂ j₂.succ := by
        dsimp [pts]; rw [dif_neg (by omega)]
        exact congr_arg p₂ (Fin.ext (by dsimp [j₂]; omega))
      rw [hc1, hc2]
      have hsub : Icc (p₂ j₂.castSucc) (p₂ j₂.succ) ⊆ Icc m b :=
        Icc_subset_Icc (hp₂0 ▸ hp₂m.monotone (Fin.zero_le _))
          (hp₂l ▸ hp₂m.monotone (Fin.le_last _))
      have hpc := hpiece_congr (fun t ht => hcongr2 t (hsub ht)) (hs₂ j₂).1
      refine ⟨hpc.1, fun t ht => ?_⟩
      rcases (hs₂ j₂).2 t ht with ⟨e, he, hct, hv⟩
      refine ⟨e, he, by rw [hcongr2 t (hsub ht)]; exact hct, ?_⟩
      rw [hcongr2 t (hsub ht), hpc.2 e he t ht]; exact hv
  have hpc_tot : IsPiecewiseSmoothPastCausal S a b c := ⟨k, pts, hp0, hpl, hpm, hseg⟩
  refine ⟨hpc_tot, if_pos (le_of_lt ham), if_neg (not_le.mpr hmb), ?_⟩
  rw [lorentzianLength_split hpc_tot (le_of_lt ham) (le_of_lt hmb)]
  have hl1 : lorentzianLength S a m c = lorentzianLength S a m c₁ := by
    dsimp [lorentzianLength]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    dsimp [lorentzianSpeed]
    have hct := hcongr1 t ht
    have hdv : ∀ e : BoundaryChart n M,
        derivWithin (e.toFun ∘ c) (Icc a m) t = derivWithin (e.toFun ∘ c₁) (Icc a m) t :=
      fun e => derivWithin_congr (fun s hs => by simp [hcongr1 s hs]) (by simp [hct])
    simp only [hdv, hct]
  have hl2 : lorentzianLength S m b c = lorentzianLength S m b c₂ := by
    dsimp [lorentzianLength]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    dsimp [lorentzianSpeed]
    have hct := hcongr2 t ht
    have hdv : ∀ e : BoundaryChart n M,
        derivWithin (e.toFun ∘ c) (Icc m b) t = derivWithin (e.toFun ∘ c₂) (Icc m b) t :=
      fun e => derivWithin_congr (fun s hs => by simp [hcongr2 s hs]) (by simp [hct])
    simp only [hdv, hct]
  rw [hl1, hl2]

lemma mem_causalFuture_iff_mem_causalPast {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (p q : M) :
    q ∈ causalFuture S p ↔ p ∈ causalPast S q := by
  have hrev_past : ∀ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c →
      IsPiecewiseSmoothFutureCausal S 0 1 (fun s => c (1 - s)) := by
    rintro c ⟨k, pts, hp0, hpl, hpm, hseg⟩
    let qts : Fin (k + 2) → ℝ := fun i => 1 - pts i.rev
    have hq0 : qts 0 = 0 := by simp [qts, hpl]
    have hql : qts (Fin.last (k + 1)) = 1 := by simp [qts, hp0]
    have hqm : StrictMono qts := fun i j hij =>
      sub_lt_sub_left (hpm (Fin.rev_lt_rev.mpr hij)) 1
    refine ⟨k, qts, hq0, hql, hqm, fun j => ?_⟩
    let jr : Fin (k + 1) := j.rev
    have h1 : 1 - qts j.succ = pts jr.castSucc := by
      dsimp [qts, jr]; rw [Fin.rev_succ]; ring
    have h2 : 1 - qts j.castSucc = pts jr.succ := by
      dsimp [qts, jr]; rw [Fin.rev_castSucc]; ring
    have hmaps : MapsTo (fun s : ℝ => 1 - s) (Icc (qts j.castSucc) (qts j.succ))
        (Icc (pts jr.castSucc) (pts jr.succ)) :=
          fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcd_r : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
    refine ⟨⟨hqm j.castSucc_lt_succ,
        (hseg jr).1.2.1.comp hcd_r.continuous.continuousOn hmaps, fun e he s hs hcs => ?_⟩,
      fun s hs => ?_⟩
    · rcases (hseg jr).1.2.2 e he (1 - s) (hmaps hs) hcs with ⟨δ, hδ, hm, hcd⟩
      have hm' : MapsTo (fun u : ℝ => 1 - u)
          (Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ) (s + δ))
          (Icc (pts jr.castSucc) (pts jr.succ) ∩ Ioo (1 - s - δ) (1 - s + δ)) :=
        fun u hu => ⟨hmaps hu.1, by linarith [hu.2.2], by linarith [hu.2.1]⟩
      exact ⟨δ, hδ, hm.comp hm', hcd.comp hcd_r.contDiffOn hm'⟩
    · rcases (hseg jr).2 (1 - s) (hmaps hs) with ⟨e, he, hcs, hv1, hv2⟩
      rcases (hseg jr).1.2.2 e he (1 - s) (hmaps hs) hcs with ⟨δ, hδ, _, hcd⟩
      let Jq := Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ) (s + δ)
      let Jp := Icc (pts jr.castSucc) (pts jr.succ) ∩ Ioo (1 - s - δ) (1 - s + δ)
      have hm' : MapsTo (fun u : ℝ => 1 - u) Jq Jp :=
        fun u hu => ⟨hmaps hu.1, by linarith [hu.2.2], by linarith [hu.2.1]⟩
      have hsJq : s ∈ Jq := ⟨hs, by linarith, by linarith⟩
      have hd1 : HasDerivWithinAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) Jp (1 - s)) Jp (1 - s) :=
        (hcd.differentiableOn (by simp) _ (hm' hsJq)).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun u : ℝ => (1 : ℝ) - u) (-1 : ℝ) Jq s :=
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ) :
          HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1 : ℝ) s).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (e.toFun ∘ fun u => c (1 - u))
          ((-1 : ℝ) • derivWithin (e.toFun ∘ c) Jp (1 - s)) Jq s := hd1.scomp s hd2 hm'
      have hud : UniqueDiffWithinAt ℝ Jq s :=
        ((uniqueDiffOn_Icc (hqm j.castSucc_lt_succ)).uniqueDiffWithinAt hs).inter
          (isOpen_Ioo.mem_nhds hsJq.2)
      have heq1 : derivWithin (e.toFun ∘ fun u => c (1 - u)) Jq s =
          derivWithin (e.toFun ∘ fun u => c (1 - u)) (Icc (qts j.castSucc) (qts j.succ)) s :=
        derivWithin_inter (Ioo_mem_nhds hsJq.2.1 hsJq.2.2)
      have heq2 : derivWithin (e.toFun ∘ c) Jp (1 - s) =
          derivWithin (e.toFun ∘ c) (Icc (pts jr.castSucc) (pts jr.succ)) (1 - s) :=
        derivWithin_inter (Ioo_mem_nhds (hm' hsJq).2.1 (hm' hsJq).2.2)
      have hdv : derivWithin (e.toFun ∘ fun u => c (1 - u)) (Icc (qts j.castSucc) (qts j.succ)) s =
          -(derivWithin (e.toFun ∘ c) (Icc (pts jr.castSucc) (pts jr.succ)) (1 - s)) := by
        rw [← heq1, ← heq2, hcomp.derivWithin hud, neg_one_smul]
      exact ⟨e, he, hcs, by rw [hdv]; simpa using hv1, by rw [hdv]; simpa using hv2⟩
  have hrev_fut : ∀ c : ℝ → M, IsPiecewiseSmoothFutureCausal S 0 1 c →
      IsPiecewiseSmoothPastCausal S 0 1 (fun s => c (1 - s)) := by
    rintro c ⟨k, pts, hp0, hpl, hpm, hseg⟩
    let qts : Fin (k + 2) → ℝ := fun i => 1 - pts i.rev
    have hq0 : qts 0 = 0 := by simp [qts, hpl]
    have hql : qts (Fin.last (k + 1)) = 1 := by simp [qts, hp0]
    have hqm : StrictMono qts := fun i j hij =>
      sub_lt_sub_left (hpm (Fin.rev_lt_rev.mpr hij)) 1
    refine ⟨k, qts, hq0, hql, hqm, fun j => ?_⟩
    let jr : Fin (k + 1) := j.rev
    have h1 : 1 - qts j.succ = pts jr.castSucc := by dsimp [qts, jr]; rw [Fin.rev_succ]; ring
    have h2 : 1 - qts j.castSucc = pts jr.succ := by dsimp [qts, jr]; rw [Fin.rev_castSucc]; ring
    have hmaps : MapsTo (fun s : ℝ => 1 - s) (Icc (qts j.castSucc) (qts j.succ))
        (Icc (pts jr.castSucc) (pts jr.succ)) :=
          fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcd_r : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
    refine ⟨⟨hqm j.castSucc_lt_succ,
        (hseg jr).1.2.1.comp hcd_r.continuous.continuousOn hmaps, fun e he s hs hcs => ?_⟩,
      fun s hs => ?_⟩
    · rcases (hseg jr).1.2.2 e he (1 - s) (hmaps hs) hcs with ⟨δ, hδ, hm, hcd⟩
      have hm' : MapsTo (fun u : ℝ => 1 - u)
          (Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ) (s + δ))
          (Icc (pts jr.castSucc) (pts jr.succ) ∩ Ioo (1 - s - δ) (1 - s + δ)) :=
        fun u hu => ⟨hmaps hu.1, by linarith [hu.2.2], by linarith [hu.2.1]⟩
      exact ⟨δ, hδ, hm.comp hm', hcd.comp hcd_r.contDiffOn hm'⟩
    · rcases (hseg jr).2 (1 - s) (hmaps hs) with ⟨e, he, hcs, hv1, hv2⟩
      rcases (hseg jr).1.2.2 e he (1 - s) (hmaps hs) hcs with ⟨δ, hδ, _, hcd⟩
      let Jq := Icc (qts j.castSucc) (qts j.succ) ∩ Ioo (s - δ) (s + δ)
      let Jp := Icc (pts jr.castSucc) (pts jr.succ) ∩ Ioo (1 - s - δ) (1 - s + δ)
      have hm' : MapsTo (fun u : ℝ => 1 - u) Jq Jp :=
        fun u hu => ⟨hmaps hu.1, by linarith [hu.2.2], by linarith [hu.2.1]⟩
      have hsJq : s ∈ Jq := ⟨hs, by linarith, by linarith⟩
      have hd1 : HasDerivWithinAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) Jp (1 - s)) Jp (1 - s) :=
        (hcd.differentiableOn (by simp) _ (hm' hsJq)).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun u : ℝ => (1 : ℝ) - u) (-1 : ℝ) Jq s :=
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ) :
          HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1 : ℝ) s).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (e.toFun ∘ fun u => c (1 - u))
          ((-1 : ℝ) • derivWithin (e.toFun ∘ c) Jp (1 - s)) Jq s := hd1.scomp s hd2 hm'
      have hud : UniqueDiffWithinAt ℝ Jq s :=
        ((uniqueDiffOn_Icc (hqm j.castSucc_lt_succ)).uniqueDiffWithinAt hs).inter
          (isOpen_Ioo.mem_nhds hsJq.2)
      have heq1 : derivWithin (e.toFun ∘ fun u => c (1 - u)) Jq s =
          derivWithin (e.toFun ∘ fun u => c (1 - u)) (Icc (qts j.castSucc) (qts j.succ)) s :=
        derivWithin_inter (Ioo_mem_nhds hsJq.2.1 hsJq.2.2)
      have heq2 : derivWithin (e.toFun ∘ c) Jp (1 - s) =
          derivWithin (e.toFun ∘ c) (Icc (pts jr.castSucc) (pts jr.succ)) (1 - s) :=
        derivWithin_inter (Ioo_mem_nhds (hm' hsJq).2.1 (hm' hsJq).2.2)
      have hdv : derivWithin (e.toFun ∘ fun u => c (1 - u)) (Icc (qts j.castSucc) (qts j.succ)) s =
          -(derivWithin (e.toFun ∘ c) (Icc (pts jr.castSucc) (pts jr.succ)) (1 - s)) := by
        rw [← heq1, ← heq2, hcomp.derivWithin hud, neg_one_smul]
      exact ⟨e, he, hcs, by rw [hdv]; simpa using hv1, by rw [hdv]; simpa using hv2⟩
  constructor
  · rintro (rfl | ⟨c, hc, h0, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun s => c (1 - s), hrev_fut c hc, by simpa using h1, by simpa using h0⟩
  · rintro (rfl | ⟨c, hc, h0, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun s => c (1 - s), hrev_past c hc, by simpa using h1, by simpa using h0⟩

lemma pastCausal_trans_diamond {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) {p q : M}
    (hp : c a ∈ causalPast S p) (hq : c b ∈ causalFuture S q) :
    ∀ t ∈ Icc a b, c t ∈ causalPast S p ∩ causalFuture S q := by
  have htrans : ∀ x y z : M, y ∈ causalPast S x → z ∈ causalPast S y → z ∈ causalPast S x := by
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨c₁, hc₁, h10, h11⟩
    · exact hyz
    rcases hyz with rfl | ⟨c₂, hc₂, h20, h21⟩
    · exact Or.inr ⟨c₁, hc₁, h10, h11⟩
    rcases pastCausal_rescale hc₂ (show (1 : ℝ) < 2 by norm_num) with ⟨hc₂', h2a, h2b, _⟩
    rcases pastCausal_concat hc₁ hc₂' (h11.trans (h20.symm.trans h2a.symm)) with
      ⟨hc₁₂, ha0, hb2, _⟩
    rcases pastCausal_rescale hc₁₂ zero_lt_one with ⟨hfin, hf0, hf1, _⟩
    exact Or.inr ⟨_, hfin, hf0.trans (ha0.trans h10), hf1.trans (hb2.trans (h2b.trans h21))⟩
  intro t ht
  have h1 : c t ∈ causalPast S (c a) := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact Or.inl rfl
    · rcases pastCausal_rescale (pastCausal_restrict hc le_rfl hlt ht.2).1 zero_lt_one with
        ⟨hr, hr0, hr1, _⟩
      exact Or.inr ⟨_, hr, hr0, hr1⟩
  have h2 : c b ∈ causalPast S (c t) := by
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq]; exact Or.inl rfl
    · rcases pastCausal_rescale (pastCausal_restrict hc ht.1 hlt le_rfl).1 zero_lt_one with
        ⟨hr, hr0, hr1, _⟩
      exact Or.inr ⟨_, hr, hr0, hr1⟩
  refine ⟨htrans p (c a) (c t) hp h1, (mem_causalFuture_iff_mem_causalPast S q (c t)).mpr
    (htrans (c t) (c b) q h2 ((mem_causalFuture_iff_mem_causalPast S q (c b)).mp hq))⟩

lemma pastCausal_of_chart_affine {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    {a b : ℝ} (hab : a < b) {x₀ v : Vec n}
    (hmem : ∀ s ∈ Icc a b, x₀ + (s - a) • v ∈ e.target)
    (hvel : ∀ s ∈ Icc a b, IsPastCausalVel S e (x₀ + (s - a) • v) v) :
    let c : ℝ → M := fun s => e.invFun (x₀ + (s - a) • v)
    IsPiecewiseSmoothPastCausal S a b c ∧
      lorentzianLength S a b c =
        ∫ s in a..b, Real.sqrt (-(S.metric e (x₀ + (s - a) • v) v v)) := by
  intro c
  let y : ℝ → Vec n := fun s => x₀ + (s - a) • v
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) y :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hy_eq : ∀ s ∈ Icc a b, e.toFun (c s) = y s := fun s hs => e.right_inv (y s) (hmem s hs)
  have hderiv : ∀ s ∈ Icc a b, derivWithin (e.toFun ∘ c) (Icc a b) s = v := fun s hs => by
    have hd : HasDerivAt y v s := by
      simpa [y] using ((hasDerivAt_id s).sub_const a).smul_const v |>.const_add x₀
    have hdw : HasDerivWithinAt (e.toFun ∘ c) v (Icc a b) s :=
      hd.hasDerivWithinAt.congr (fun u hu => hy_eq u hu) (hy_eq s hs)
    exact hdw.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hs)
  have hsmooth : IsSmoothCurveOn S a b c := by
    refine ⟨hab, e.continuousOn_invFun.comp hy_cd.continuous.continuousOn hmem,
      fun e₂ he₂ s hs hcs => ?_⟩
    have hc_cont : ContinuousOn c (Icc a b) :=
      e.continuousOn_invFun.comp hy_cd.continuous.continuousOn hmem
    have hpre : Icc a b ∩ c ⁻¹' e₂.source ∈ nhdsWithin s (Icc a b) :=
      inter_mem self_mem_nhdsWithin
        ((hc_cont s hs).preimage_mem_nhdsWithin (e₂.isOpen_source.mem_nhds hcs))
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδsub⟩
    let J := Icc a b ∩ Ioo (s - δ) (s + δ)
    have hJsub : J ⊆ Icc a b ∩ c ⁻¹' e₂.source := fun u hu =>
      hδsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
        ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩, hu.1⟩
    have hmW : MapsTo y J (e.target ∩ e.invFun ⁻¹' e₂.source) := fun u hu =>
      ⟨hmem u hu.1, (hJsub hu).2⟩
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) ((e₂.toFun ∘ e.invFun) ∘ y) J :=
      (S.smooth_transition e he e₂ he₂).comp hy_cd.contDiffOn hmW
    exact ⟨δ, hδ, fun u hu => (hJsub hu).2, hcd⟩
  let pts : Fin 2 → ℝ := ![a, b]
  have hp0 : pts 0 = a := rfl
  have hpl : pts (Fin.last 1) = b := rfl
  have hpm : StrictMono pts := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [pts]
  have hpc : IsPiecewiseSmoothPastCausal S a b c :=
    ⟨0, pts, hp0, hpl, hpm, fun j => by
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj0
      change IsSmoothCurveOn S a b c ∧
        ∀ s ∈ Icc a b, ∃ e' ∈ S.atlas, c s ∈ e'.source ∧
          IsPastCausalVel S e' (e'.toFun (c s)) (derivWithin (e.toFun ∘ c) (Icc a b) s |> fun _ =>
            derivWithin (e'.toFun ∘ c) (Icc a b) s)
      refine ⟨hsmooth, fun s hs => ⟨e, he, e.inv_mapsTo (hmem s hs), ?_⟩⟩
      rw [hy_eq s hs, hderiv s hs]; exact hvel s hs⟩
  refine ⟨hpc, ?_⟩
  have hsp : ∀ s ∈ Icc a b, lorentzianSpeed S c a b s =
      Real.sqrt (-(S.metric e (y s) v v)) := fun s hs => by
    let e₀ := Classical.choose (S.cover (c s))
    have he₀ := (Classical.choose_spec (S.cover (c s))).1
    have hc₀ := (Classical.choose_spec (S.cover (c s))).2
    have hm := (chart_metric_vel_eq S hsmooth hs he he₀ (e.inv_mapsTo (hmem s hs)) hc₀).1
    show Real.sqrt (-(S.metric e₀ (e₀.toFun (c s)) _ _)) = _
    rw [hm, hy_eq s hs, hderiv s hs]
  dsimp [lorentzianLength]
  rw [setIntegral_congr_fun measurableSet_Icc hsp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt hab)]

lemma pastCausal_of_chart_piecewise_affine {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    {k : ℕ} {pts : Fin (k + 2) → ℝ} {vel : Fin (k + 1) → Vec n} {yt : ℝ → Vec n}
    (hpm : StrictMono pts)
    (hmem : ∀ s ∈ Icc (pts 0) (pts (Fin.last (k + 1))), yt s ∈ e.target)
    (hseg : ∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
      yt s = yt (pts j.castSucc) + (s - pts j.castSucc) • vel j ∧
      IsPastCausalVel S e (yt s) (vel j)) :
    IsPiecewiseSmoothPastCausal S (pts 0) (pts (Fin.last (k + 1))) (e.invFun ∘ yt) ∧
      lorentzianLength S (pts 0) (pts (Fin.last (k + 1))) (e.invFun ∘ yt) =
        ∑ j : Fin (k + 1), ∫ s in pts j.castSucc..pts j.succ,
          Real.sqrt (-(S.metric e (yt s) (vel j) (vel j))) := by
  have hrec : ∀ m : ℕ, (hm : m < k + 1) →
      IsPiecewiseSmoothPastCausal S (pts 0) (pts ⟨m + 1, Nat.succ_lt_succ hm⟩) (e.invFun ∘ yt) ∧
        lorentzianLength S (pts 0) (pts ⟨m + 1, Nat.succ_lt_succ hm⟩) (e.invFun ∘ yt) =
          ∑ j ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.1 ≤ m),
            ∫ s in pts j.castSucc..pts j.succ,
              Real.sqrt (-(S.metric e (yt s) (vel j) (vel j))) := by
    intro m hm
    have hpiece : ∀ j : Fin (k + 1),
        IsPiecewiseSmoothPastCausal S (pts j.castSucc) (pts j.succ) (e.invFun ∘ yt) ∧
          lorentzianLength S (pts j.castSucc) (pts j.succ) (e.invFun ∘ yt) =
            ∫ s in pts j.castSucc..pts j.succ,
              Real.sqrt (-(S.metric e (yt s) (vel j) (vel j))) := fun j => by
      have hsub : Icc (pts j.castSucc) (pts j.succ) ⊆
          Icc (pts 0) (pts (Fin.last (k + 1))) :=
        Icc_subset_Icc (hpm.monotone (Fin.zero_le _)) (hpm.monotone (Fin.le_last _))
      have hlt := hpm j.castSucc_lt_succ
      rcases pastCausal_of_chart_affine S he hlt (x₀ := yt (pts j.castSucc)) (v := vel j)
        (fun s hs => (hseg j s hs).1 ▸ hmem s (hsub hs))
        (fun s hs => (hseg j s hs).1 ▸ (hseg j s hs).2) with ⟨hpc, hlen⟩
      have hceq : ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
          (e.invFun ∘ yt) s = e.invFun (yt (pts j.castSucc) + (s - pts j.castSucc) • vel j) :=
        fun s hs => congr_arg e.invFun (hseg j s hs).1
      rcases hpc with ⟨kp, pp, hpp0, hppl, hppm, hpseg⟩
      refine ⟨⟨kp, pp, hpp0, hppl, hppm, fun r => ?_⟩, ?_⟩
      · have hrsub : Icc (pp r.castSucc) (pp r.succ) ⊆ Icc (pts j.castSucc) (pts j.succ) :=
          Icc_subset_Icc (hpp0 ▸ hppm.monotone (Fin.zero_le _))
            (hppl ▸ hppm.monotone (Fin.le_last _))
        have hdv : ∀ (e' : BoundaryChart n M) s, s ∈ Icc (pp r.castSucc) (pp r.succ) →
            derivWithin (e'.toFun ∘ e.invFun ∘ yt) (Icc (pp r.castSucc) (pp r.succ)) s =
              derivWithin (e'.toFun ∘ fun u =>
                e.invFun (yt (pts j.castSucc) + (u - pts j.castSucc) • vel j))
                (Icc (pp r.castSucc) (pp r.succ)) s :=
          fun e' s hs => derivWithin_congr (fun u hu => congr_arg e'.toFun (hceq u (hrsub hu)))
            (congr_arg e'.toFun (hceq s (hrsub hs)))
        refine ⟨⟨(hpseg r).1.1, (hpseg r).1.2.1.congr fun u hu => hceq u (hrsub hu),
          fun e' he' s hs hcs => ?_⟩, fun s hs => ?_⟩
        · rw [hceq s (hrsub hs)] at hcs
          rcases (hpseg r).1.2.2 e' he' s hs hcs with ⟨δ, hδ, hm', hcd'⟩
          exact ⟨δ, hδ, fun u hu => by rw [hceq u (hrsub hu.1)]; exact hm' hu,
            hcd'.congr fun u hu => congr_arg e'.toFun (hceq u (hrsub hu.1))⟩
        · rcases (hpseg r).2 s hs with ⟨e', he', hcs, hv⟩
          exact ⟨e', he', by rw [hceq s (hrsub hs)]; exact hcs,
            by rw [hceq s (hrsub hs), hdv e' s hs]; exact hv⟩
      · have hleq : lorentzianLength S (pts j.castSucc) (pts j.succ) (e.invFun ∘ yt) =
            lorentzianLength S (pts j.castSucc) (pts j.succ)
              (fun u => e.invFun (yt (pts j.castSucc) + (u - pts j.castSucc) • vel j)) := by
          dsimp [lorentzianLength]
          refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          dsimp [lorentzianSpeed]
          have hdv : ∀ e' : BoundaryChart n M,
              derivWithin (e'.toFun ∘ e.invFun ∘ yt) (Icc (pts j.castSucc) (pts j.succ)) s =
                derivWithin (e'.toFun ∘ fun u =>
                  e.invFun (yt (pts j.castSucc) + (u - pts j.castSucc) • vel j))
                  (Icc (pts j.castSucc) (pts j.succ)) s :=
            fun e' => derivWithin_congr (fun u hu => congr_arg e'.toFun (hceq u hu))
              (congr_arg e'.toFun (hceq s hs))
          have hcs := hceq s hs
          exact by simp only [Function.comp_apply] at hcs; simp only [hdv, hcs]
        rw [hleq, hlen]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (le_of_lt hlt)] at hs
        rw [← (hseg j s hs).1]
    induction m with
    | zero =>
      have hf : Finset.univ.filter (fun i : Fin (k + 1) => i.1 ≤ 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.le_zero, Fin.ext_iff, Fin.val_zero]
      rw [hf, Finset.sum_singleton]
      exact hpiece 0
    | succ m ih =>
      rcases ih (Nat.lt_of_succ_lt hm) with ⟨hc1, hl1⟩
      let jm : Fin (k + 1) := ⟨m + 1, hm⟩
      rcases hpiece jm with ⟨hc2, hl2⟩
      rcases pastCausal_concat hc1 hc2 rfl with ⟨hcc, _, _, hlc⟩
      have hce : ∀ s ∈ Icc (pts 0) (pts jm.succ),
          (e.invFun ∘ yt) s = (if s ≤ pts jm.castSucc then (e.invFun ∘ yt) s
            else (e.invFun ∘ yt) s) := fun s _ => by split_ifs <;> rfl
      have hcs_eq : (⟨m + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hm)⟩ : Fin (k + 2)) =
          jm.castSucc := Fin.ext rfl
      rw [hcs_eq] at hc1 hl1
      rcases pastCausal_concat hc1 hc2 rfl with ⟨hcc2, _, _, hlc2⟩
      have hfn2 : (fun t => if t ≤ pts jm.castSucc then (e.invFun ∘ yt) t
          else (e.invFun ∘ yt) t) = e.invFun ∘ yt := funext fun _ => by split_ifs <;> rfl
      rw [hfn2] at hcc2 hlc2
      refine ⟨hcc2, ?_⟩
      change lorentzianLength S (pts 0) (pts jm.succ) (e.invFun ∘ yt) = _
      rw [hlc2, hl1, hl2]
      have hf : Finset.univ.filter (fun i : Fin (k + 1) => i.1 ≤ m + 1) =
          insert jm (Finset.univ.filter (fun i : Fin (k + 1) => i.1 ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.eq_or_lt_of_le hi with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Nat.lt_succ_iff.mp hlt)
        · intro h'; rcases h' with rfl | hle
          · exact le_rfl
          · exact Nat.le_succ_of_le hle
      rw [hf, Finset.sum_insert (by simp [jm]), add_comm]
  rcases hrec k (Nat.lt_succ_self k) with ⟨hc, hl⟩
  have hlast : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_self k)⟩ : Fin (k + 2)) =
      Fin.last (k + 1) := Fin.ext rfl
  have hall : Finset.univ.filter (fun i : Fin (k + 1) => i.1 ≤ k) = Finset.univ := by
    ext i; simp [Nat.lt_succ_iff.mp i.2]
  rw [hlast] at hc hl; rw [hall] at hl
  exact ⟨hc, hl⟩

end CurveOperations

section GlobalHyperbolicMonotonicity

lemma isCompact_closedBall_inter_halfSpace (n : ℕ) (z : Vec n) (R : ℝ) :
    IsCompact (Metric.closedBall z R ∩ HalfSpace n) :=
  (isCompact_closedBall z R).inter_right
    (isClosed_le continuous_const (continuous_apply (Fin.last (n + 1))))

lemma exists_localBoxData {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    {p₀ : M} (hp₀ : p₀ ∈ e.source) :
    ∃ B : LocalBoxData n,
      B.g = S.metric e ∧ B.T = S.timeOrient e ∧ B.z = e.toFun p₀ ∧
      B.r ≤ B.κ / (4 * B.Cg) ∧
      Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n ⊆ e.target := by
  let z : Vec n := e.toFun p₀
  have hz_t : z ∈ e.target := e.mapsTo hp₀
  have hz_h : z ∈ HalfSpace n := e.target_subset hz_t
  rcases e.isOpen_target with ⟨U₀, hU₀, hEq₀⟩
  have hz_U : z ∈ U₀ := by rw [hEq₀] at hz_t; exact hz_t.1
  rcases Metric.isOpen_iff.mp hU₀ z hz_U with ⟨R₀, hR₀, hR₀_sub⟩
  let rt : ℝ := R₀ / 3
  have hrt : 0 < rt := by positivity
  have hrt_sub : Metric.closedBall z (2 * rt) ∩ HalfSpace n ⊆ e.target := fun y hy => by
    rw [hEq₀]
    have h1 : dist y z ≤ 2 * rt := hy.1
    exact ⟨hR₀_sub (lt_of_le_of_lt h1 (show 2 * rt < R₀ by dsimp [rt]; linarith)), hy.2⟩
  have hw_ex : ∃ (w₀ : Vec n) (r₁ : ℝ),
      0 < r₁ ∧ r₁ ≤ rt ∧ ‖w₀‖ = 1 ∧
      S.metric e z w₀ w₀ < 0 ∧ 0 < S.metric e z (S.timeOrient e z) w₀ ∧
      (∀ x ∈ Metric.closedBall z (2 * r₁) ∩ HalfSpace n, ∀ s : ℝ,
        x + s • w₀ ∈ Metric.closedBall z (2 * r₁) → x + s • w₀ ∈ HalfSpace n) := by
    have hz_nn : 0 ≤ z (Fin.last (n + 1)) := hz_h
    rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
    · rcases exists_boundary_tangent_past_timelike
        (S.metric_lorentzian e he z hz_t)
        (S.boundary_timelike e he z hz_t hz0.symm)
        (S.timeOrient_timelike e he z hz_t) with ⟨w₀, hw_l, hw_n, hw_g, hw_T⟩
      refine ⟨w₀, rt, hrt, le_rfl, hw_n, hw_g, hw_T, fun x hx s _ => ?_⟩
      show 0 ≤ (x + s • w₀) (Fin.last (n + 1))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw_l, mul_zero, add_zero]
      exact hx.2
    · let u₁ : Vec n := -(S.timeOrient e z)
      have hTT : S.metric e z (S.timeOrient e z) (S.timeOrient e z) < 0 :=
        S.timeOrient_timelike e he z hz_t
      have hu_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr fun h => by
        have : S.timeOrient e z = 0 := neg_eq_zero.mp h
        simp [this] at hTT
      let w₀ : Vec n := ‖u₁‖⁻¹ • u₁
      let r₁ : ℝ := min rt (z (Fin.last (n + 1)) / 4)
      have hr₁ : 0 < r₁ := lt_min hrt (by linarith)
      refine ⟨w₀, r₁, hr₁, min_le_left _ _, ?_, ?_, ?_, fun x _ s hcb => ?_⟩
      · dsimp [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hu_pos)]
      · dsimp [w₀, u₁]; simp only [map_smul, map_neg, LinearMap.smul_apply,
          LinearMap.neg_apply, smul_eq_mul, mul_neg, neg_neg]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hu_pos)
          (mul_neg_of_pos_of_neg (inv_pos.mpr hu_pos) hTT)
      · dsimp [w₀, u₁]; simp only [map_smul, map_neg, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hu_pos) (neg_pos.mpr hTT)
      · have hle : ‖(x + s • w₀) - z‖ ≤ z (Fin.last (n + 1)) / 2 := by
          have h1 : ‖(x + s • w₀) - z‖ ≤ 2 * r₁ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hcb
          have h2 : r₁ ≤ z (Fin.last (n + 1)) / 4 := min_le_right _ _
          linarith
        have hcoord : |(x + s • w₀) (Fin.last (n + 1)) - z (Fin.last (n + 1))| ≤
            z (Fin.last (n + 1)) / 2 :=
          (norm_le_pi_norm ((x + s • w₀) - z) (Fin.last (n + 1))).trans hle
        show 0 ≤ (x + s • w₀) (Fin.last (n + 1))
        linarith [(abs_le.mp hcoord).1]
  rcases hw_ex with ⟨w₀, r₁, hr₁, hr₁_le, hw_n, hw_g, hw_T, hw_pres⟩
  let c₀ : ℝ := -(S.metric e z w₀ w₀) / 4
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  have hmc : ContinuousOn (fun p : Vec n × Vec n × Vec n => S.metric e p.1 p.2.1 p.2.2)
      (e.target ×ˢ univ) := continuousOn_metric_entry S he
  have hTc : ContinuousOn (S.timeOrient e) e.target := (S.timeOrient_smooth e he).continuousOn
  have hgww_c : ContinuousOn (fun y => S.metric e y w₀ w₀) e.target :=
    (S.metric_smooth e he w₀ w₀).continuousOn
  have hgTw_c : ContinuousOn (fun y => S.metric e y (S.timeOrient e y) w₀) e.target :=
    hmc.comp (continuousOn_id.prodMk (hTc.prodMk continuousOn_const))
      fun y hy => ⟨hy, trivial⟩
  have hnhds1 : { y | S.metric e y w₀ w₀ < -(2 * c₀) } ∈ nhdsWithin z e.target :=
    (hgww_c z hz_t).preimage_mem_nhdsWithin
      ((isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp [c₀]; linarith))
  have hnhds2 : { y | 0 < S.metric e y (S.timeOrient e y) w₀ } ∈ nhdsWithin z e.target :=
    (hgTw_c z hz_t).preimage_mem_nhdsWithin
      ((isOpen_lt continuous_const continuous_id).mem_nhds hw_T)
  rcases Metric.mem_nhdsWithin_iff.mp (inter_mem hnhds1 hnhds2) with ⟨δw, hδw, hδw_sub⟩
  let r₂ : ℝ := min r₁ (δw / 3)
  have hr₂ : 0 < r₂ := lt_min hr₁ (by linarith)
  have hr₂_r₁ : r₂ ≤ r₁ := min_le_left _ _
  let K₂ : Set (Vec n) := Metric.closedBall z (2 * r₂) ∩ HalfSpace n
  have hK₂_sub : K₂ ⊆ e.target := fun y hy =>
    hrt_sub ⟨Metric.closedBall_subset_closedBall (by linarith) hy.1, hy.2⟩
  have hK₂_comp : IsCompact K₂ := isCompact_closedBall_inter_halfSpace n z (2 * r₂)
  have hK₂_conv : Convex ℝ K₂ := (convex_closedBall z (2 * r₂)).inter (convex_halfSpace n)
  have hz_K₂ : z ∈ K₂ := ⟨Metric.mem_closedBall_self (by linarith), hz_h⟩
  have hw_on_K₂ : ∀ y ∈ K₂,
      S.metric e y w₀ w₀ ≤ -(2 * c₀) ∧ 0 < S.metric e y (S.timeOrient e y) w₀ := by
    intro y hy
    have hball : y ∈ Metric.ball z δw := by
      have h1 : dist y z ≤ 2 * r₂ := hy.1
      have h2 : r₂ ≤ δw / 3 := min_le_right _ _
      exact lt_of_le_of_lt h1 (by linarith)
    have h := hδw_sub ⟨hball, hK₂_sub hy⟩
    exact ⟨le_of_lt h.1, h.2⟩
  have hentry_bnd : ∀ i j : Fin (n + 2), ∃ Mij Cij : ℝ, 0 ≤ Mij ∧ 0 ≤ Cij ∧
      (∀ y ∈ K₂, |S.metric e y (Pi.single i 1) (Pi.single j 1)| ≤ Mij) ∧
      (∀ x ∈ K₂, ∀ y ∈ K₂,
        |S.metric e x (Pi.single i 1) (Pi.single j 1) -
          S.metric e y (Pi.single i 1) (Pi.single j 1)| ≤ Cij * ‖x - y‖) := by
    intro i j
    let fij : Vec n → ℝ := fun y => S.metric e y (Pi.single i 1) (Pi.single j 1)
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) fij e.target := S.metric_smooth e he _ _
    have hfc : ContinuousOn (fun y => |fij y|) K₂ :=
      (continuous_abs.comp_continuousOn hcd.continuousOn).mono hK₂_sub
    have hdfc : ContinuousOn (fun y => ‖fderivWithin ℝ fij e.target y‖) K₂ :=
      (continuous_norm.comp_continuousOn
        (hcd.continuousOn_fderivWithin (uniqueDiffOn_of_relOpen e.isOpen_target) (by simp))).mono
          hK₂_sub
    rcases hK₂_comp.exists_isMaxOn ⟨z, hz_K₂⟩ hfc with ⟨ym, hym, hmax_m⟩
    rcases hK₂_comp.exists_isMaxOn ⟨z, hz_K₂⟩ hdfc with ⟨yc, hyc, hmax_c⟩
    refine ⟨|fij ym|, ‖fderivWithin ℝ fij e.target yc‖, abs_nonneg _, norm_nonneg _,
      fun y hy => hmax_m hy, fun x hx y hy => ?_⟩
    have hlip := hK₂_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fij) (f' := fderivWithin ℝ fij e.target) (C := ‖fderivWithin ℝ fij e.target yc‖)
      (fun u hu => ((hcd.differentiableOn (by simp) u (hK₂_sub hu)).hasFDerivWithinAt).mono
        hK₂_sub)
      (fun u hu => hmax_c hu) hy hx
    simpa [Real.norm_eq_abs] using hlip
  choose Mij Cij hMij hCij hM_le hC_le using hentry_bnd
  let Mg : ℝ := 1 + ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Mij i j
  let Cg : ℝ := 1 + ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j
  have hMg : 0 < Mg := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMij i j)
  have hCg : 0 < Cg := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCij i j)
  have hbilin_expand : ∀ (h : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) (v w : Vec n),
      h v w = ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        v i * w j * h (Pi.single i 1) (Pi.single j 1) := by
    intro h v w
    have hv : v = ∑ i : Fin (n + 2), v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hw : w = ∑ j : Fin (n + 2), w j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv, hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hg_bnd : ∀ y ∈ K₂, ∀ v w : Vec n, |S.metric e y v w| ≤ Mg * ‖v‖ * ‖w‖ := by
    intro y hy v w
    rw [hbilin_expand]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∑ i : Fin (n + 2),
        |∑ j : Fin (n + 2), v i * w j * S.metric e y (Pi.single i 1) (Pi.single j 1)| ≤
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Mij i j * (‖v‖ * ‖w‖) := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      have hvi : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
      have hwj : |w j| ≤ ‖w‖ := norm_le_pi_norm w j
      have h1 : |v i| * |w j| ≤ ‖v‖ * ‖w‖ := mul_le_mul hvi hwj (abs_nonneg _) (norm_nonneg _)
      calc |v i| * |w j| * |S.metric e y (Pi.single i 1) (Pi.single j 1)|
          ≤ (‖v‖ * ‖w‖) * Mij i j :=
            mul_le_mul h1 (hM_le i j y hy) (abs_nonneg _) (by positivity)
        _ = Mij i j * (‖v‖ * ‖w‖) := mul_comm _ _
    refine hstep.trans ?_
    have hfac : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Mij i j * (‖v‖ * ‖w‖)) =
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Mij i j) * (‖v‖ * ‖w‖) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [Mg]; linarith) (by positivity)
  have hg_lip : ∀ x ∈ K₂, ∀ y ∈ K₂, ∀ v w : Vec n,
      |S.metric e x v w - S.metric e y v w| ≤ Cg * ‖x - y‖ * ‖v‖ * ‖w‖ := by
    intro x hx y hy v w
    rw [hbilin_expand (S.metric e x), hbilin_expand (S.metric e y), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∑ i : Fin (n + 2),
        |(∑ j : Fin (n + 2), v i * w j * S.metric e x (Pi.single i 1) (Pi.single j 1)) -
          ∑ j : Fin (n + 2), v i * w j * S.metric e y (Pi.single i 1) (Pi.single j 1)| ≤
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j * (‖x - y‖ * ‖v‖ * ‖w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_mul]
      have h1 : |v i| * |w j| ≤ ‖v‖ * ‖w‖ :=
        mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w j) (abs_nonneg _) (norm_nonneg _)
      calc |v i| * |w j| * |S.metric e x (Pi.single i 1) (Pi.single j 1) -
            S.metric e y (Pi.single i 1) (Pi.single j 1)|
          ≤ (‖v‖ * ‖w‖) * (Cij i j * ‖x - y‖) :=
            mul_le_mul h1 (hC_le i j x hx y hy) (abs_nonneg _) (by positivity)
        _ = Cij i j * (‖x - y‖ * ‖v‖ * ‖w‖) := by ring
    refine hstep.trans ?_
    have hfac : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j * (‖x - y‖ * ‖v‖ * ‖w‖)) =
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j) * (‖x - y‖ * ‖v‖ * ‖w‖) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hfac]
    have hle : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j) ≤ Cg := by dsimp [Cg]; linarith
    calc (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), Cij i j) * (‖x - y‖ * ‖v‖ * ‖w‖)
        ≤ Cg * (‖x - y‖ * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Cg * ‖x - y‖ * ‖v‖ * ‖w‖ := by ring
  let P : Set (Vec n × Vec n) := K₂ ×ˢ Metric.sphere (0 : Vec n) 1
  have hP_comp : IsCompact P := hK₂_comp.prod (isCompact_sphere 0 1)
  let Q : Set (Vec n × Vec n) :=
    { p ∈ P | S.metric e p.1 p.2 p.2 ≤ 0 ∧ 0 ≤ S.metric e p.1 (S.timeOrient e p.1) p.2 }
  have hf1 : ContinuousOn (fun p : Vec n × Vec n => S.metric e p.1 p.2 p.2) P :=
    hmc.comp (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk continuous_snd.continuousOn))
      fun p hp => ⟨hK₂_sub hp.1, trivial⟩
  have hf2 : ContinuousOn (fun p : Vec n × Vec n =>
      S.metric e p.1 (S.timeOrient e p.1) p.2) P :=
    hmc.comp (continuous_fst.continuousOn.prodMk
      ((hTc.comp continuous_fst.continuousOn fun p hp => hK₂_sub hp.1).prodMk
        continuous_snd.continuousOn)) fun p hp => ⟨hK₂_sub hp.1, trivial⟩
  have hf3 : ContinuousOn (fun p : Vec n × Vec n => -(S.metric e p.1 p.2 w₀)) P :=
    (hmc.comp (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk continuousOn_const))
      fun p hp => ⟨hK₂_sub hp.1, trivial⟩).neg
  have hQ_comp : IsCompact Q := by
    have h1 : IsClosed (P ∩ (fun p : Vec n × Vec n => S.metric e p.1 p.2 p.2) ⁻¹' Iic 0) :=
      hf1.preimage_isClosed_of_isClosed hP_comp.isClosed isClosed_Iic
    have h2 : IsClosed (P ∩ (fun p : Vec n × Vec n =>
        S.metric e p.1 (S.timeOrient e p.1) p.2) ⁻¹' Ici 0) :=
      hf2.preimage_isClosed_of_isClosed hP_comp.isClosed isClosed_Ici
    have hQeq : Q = (P ∩ (fun p : Vec n × Vec n => S.metric e p.1 p.2 p.2) ⁻¹' Iic 0) ∩
        (P ∩ (fun p : Vec n × Vec n =>
          S.metric e p.1 (S.timeOrient e p.1) p.2) ⁻¹' Ici 0) := by
      ext p; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    rw [hQeq]
    exact hP_comp.of_isClosed_subset (h1.inter h2) fun _ h => h.1.1
  have hQ_ne : Q.Nonempty := ⟨(z, w₀), ⟨hz_K₂, by simp [hw_n]⟩, le_of_lt hw_g, le_of_lt hw_T⟩
  rcases hQ_comp.exists_isMinOn hQ_ne (hf3.mono fun _ h => h.1) with ⟨pm, hpm, hmin_κ⟩
  let κ : ℝ := -(S.metric e pm.1 pm.2 w₀)
  have hκ : 0 < κ := by
    have hyt : pm.1 ∈ e.target := hK₂_sub hpm.1.1
    have hlor := S.metric_lorentzian e he pm.1 hyt
    have hTt := S.timeOrient_timelike e he pm.1 hyt
    have hwt : S.metric e pm.1 w₀ w₀ < 0 :=
      lt_of_le_of_lt (hw_on_K₂ pm.1 hpm.1.1).1 (by linarith)
    have hwp : 0 ≤ S.metric e pm.1 (S.timeOrient e pm.1) w₀ :=
      le_of_lt (hw_on_K₂ pm.1 hpm.1.1).2
    have hrcs := lorentz_reverse_cs hlor hTt hpm.2.1 hpm.2.2 (le_of_lt hwt) hwp
    have hle0 : S.metric e pm.1 pm.2 w₀ ≤ 0 := by
      have : 0 ≤ Real.sqrt (-(S.metric e pm.1 pm.2 pm.2)) *
          Real.sqrt (-(S.metric e pm.1 w₀ w₀)) := by positivity
      linarith
    have hne0 : S.metric e pm.1 pm.2 w₀ ≠ 0 := fun h0 => by
      have hsym : S.metric e pm.1 w₀ pm.2 = 0 := by rw [lorentz_symm hlor]; exact h0
      have hv0 := lorentz_timelike_orth_causal_eq_zero hlor hwt hpm.2.1 hsym
      have hn1 : ‖pm.2‖ = 1 := by simpa using hpm.1.2
      simp [hv0] at hn1
    exact neg_pos.mpr (lt_of_le_of_ne hle0 hne0)
  have hpair_K₂ : ∀ y ∈ K₂, ∀ v : Vec n,
      S.metric e y v v ≤ 0 → 0 ≤ S.metric e y (S.timeOrient e y) v →
      κ * ‖v‖ ≤ -(S.metric e y v w₀) := by
    intro y hy v hvv hTv
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Vec n := ‖v‖⁻¹ • v
      have huQ : (y, u) ∈ Q := by
        refine ⟨⟨hy, ?_⟩, ?_, ?_⟩
        · simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hvn)]
        · dsimp [u]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hvn))
            (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hvn)) hvv)
        · dsimp [u]; simp only [map_smul, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hvn)) hTv
      have hm : κ ≤ -(S.metric e y u w₀) := hmin_κ huQ
      have hEq : -(S.metric e y u w₀) = ‖v‖⁻¹ * -(S.metric e y v w₀) := by
        dsimp [u]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [hEq] at hm
      have := mul_le_mul_of_nonneg_left hm (le_of_lt hvn)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hvn), one_mul, mul_comm] at this
  let r : ℝ := min r₂ (κ / (4 * Cg))
  have hr : 0 < r := lt_min hr₂ (by positivity)
  have hr_r₂ : r ≤ r₂ := min_le_left _ _
  have hsub_K₂ : Metric.closedBall z (2 * r) ∩ HalfSpace n ⊆ K₂ := fun y hy =>
    ⟨Metric.closedBall_subset_closedBall (by linarith) hy.1, hy.2⟩
  refine ⟨{
    g := S.metric e
    T := S.timeOrient e
    z := z
    r := r
    w₀ := w₀
    c₀ := c₀
    κ := κ
    Cg := Cg
    Mg := Mg
    hr := hr
    hc₀ := hc₀
    hκ := hκ
    hCg := hCg
    hMg := hMg
    hw_norm := hw_n
    hw_preserve := fun x hx s hcb =>
      hw_pres x ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩ s
        (Metric.closedBall_subset_closedBall (by linarith) hcb)
    hg_lor := fun x hx => S.metric_lorentzian e he x (hK₂_sub (hsub_K₂ hx))
    hT_time := fun x hx => S.timeOrient_timelike e he x (hK₂_sub (hsub_K₂ hx))
    hg_cont := hmc.mono fun p hp => ⟨hK₂_sub (hsub_K₂ hp.1), trivial⟩
    hT_cont := hTc.mono fun x hx => hK₂_sub (hsub_K₂ hx)
    hg_bound := fun x hx => hg_bnd x (hsub_K₂ hx)
    hg_lip := fun x hx y hy => hg_lip x (hsub_K₂ hx) y (hsub_K₂ hy)
    hw_time := fun x hx => (hw_on_K₂ x (hsub_K₂ hx)).1
    hw_past := fun x hx => (hw_on_K₂ x (hsub_K₂ hx)).2
    hw_pair := fun x hx => hpair_K₂ x (hsub_K₂ hx)
  }, rfl, rfl, rfl, min_le_right _ _, fun x hx => hK₂_sub (hsub_K₂ hx)⟩

lemma smooth_piece_ftc {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b : ℝ} {c : ℝ → M}
    (hs : IsSmoothCurveOn S a b c) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (hmem : ∀ t ∈ Icc a b, c t ∈ e.source) :
    ContinuousOn (derivWithin (e.toFun ∘ c) (Icc a b)) (Icc a b) ∧
      (∫ t in a..b, derivWithin (e.toFun ∘ c) (Icc a b) t) =
        e.toFun (c b) - e.toFun (c a) := by
  have hsub : Icc a b ⊆ Icc a b ∩ c ⁻¹' e.source := fun t ht => ⟨ht, hmem t ht⟩
  have hdv_c : ContinuousOn (derivWithin (e.toFun ∘ c) (Icc a b)) (Icc a b) :=
    (continuousOn_derivWithin_smooth_piece S hs he).mono hsub
  refine ⟨hdv_c, ?_⟩
  have hy_c : ContinuousOn (e.toFun ∘ c) (Icc a b) :=
    e.continuousOn_toFun.comp hs.2.1 hmem
  have hda : ∀ t ∈ Ioo a b,
      HasDerivAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) (Icc a b) t) t := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rcases hs.2.2 e he t htI (hmem t htI) with ⟨δ, hδ, _, hcd⟩
    let J := Icc a b ∩ Ioo (t - δ) (t + δ)
    have htJ : t ∈ J := ⟨htI, by linarith, by linarith⟩
    have hJ_nhds : J ∈ nhds t := inter_mem (Icc_mem_nhds ht.1 ht.2)
      (Ioo_mem_nhds htJ.2.1 htJ.2.2)
    have hd : HasDerivAt (e.toFun ∘ c) (derivWithin (e.toFun ∘ c) J t) t :=
      (hcd.differentiableOn (by simp) t htJ).hasDerivWithinAt.hasDerivAt hJ_nhds
    have heq : derivWithin (e.toFun ∘ c) J t = derivWithin (e.toFun ∘ c) (Icc a b) t :=
      derivWithin_inter (Ioo_mem_nhds htJ.2.1 htJ.2.2)
    rwa [heq] at hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hs.1) hy_c hda
    (hdv_c.intervalIntegrable_of_Icc (le_of_lt hs.1))

lemma piecewise_integral_split {a b : ℝ} {k : ℕ} {pts : Fin (k + 2) → ℝ}
    (hp0 : pts 0 = a) (hpl : pts (Fin.last (k + 1)) = b) (hpm : StrictMono pts)
    {f : ℝ → ℝ}
    (hint : ∀ j : Fin (k + 1), IntegrableOn f (Icc (pts j.castSucc) (pts j.succ))) :
    IntegrableOn f (Icc a b) ∧
      (∫ t in Icc a b, f t) =
        ∑ j : Fin (k + 1), ∫ t in Icc (pts j.castSucc) (pts j.succ), f t := by
  have hrec : ∀ m : ℕ, (hm : m ≤ k + 1) →
      IntegrableOn f (Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩)) ∧
        (∫ t in Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩), f t) =
          ∑ j ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m),
            ∫ t in Icc (pts j.castSucc) (pts j.succ), f t := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 2)) = 0 := Fin.ext rfl
      rw [h0, Icc_self]
      have hnull : volume ({pts 0} : Set ℝ) = 0 := by simp
      exact ⟨by simp [IntegrableOn, Measure.restrict_eq_zero.mpr hnull],
        by simp [Measure.restrict_eq_zero.mpr hnull]⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hi1, he1⟩
      let jm : Fin (k + 1) := ⟨m, hm⟩
      have hle1 : pts 0 ≤ pts jm.castSucc := hpm.monotone (Fin.zero_le _)
      have hle2 : pts jm.castSucc ≤ pts jm.succ := le_of_lt (hpm jm.castSucc_lt_succ)
      have haed : AEDisjoint volume (Icc (pts 0) (pts jm.castSucc))
          (Icc (pts jm.castSucc) (pts jm.succ)) :=
        measure_mono_null (fun t ht => mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1))
          (by simp)
      change IntegrableOn f (Icc (pts 0) (pts jm.succ)) ∧
        (∫ t in Icc (pts 0) (pts jm.succ), f t) = _
      rw [← Icc_union_Icc_eq_Icc hle1 hle2]
      refine ⟨hi1.union (hint jm), ?_⟩
      have hi1' : IntegrableOn f (Icc (pts 0) (pts jm.castSucc)) := hi1
      have he1' : (∫ t in Icc (pts 0) (pts jm.castSucc), f t) = _ := he1
      rw [MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet hi1' (hint
        jm), he1']
      have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m + 1) =
          insert jm (Finset.univ.filter (fun i : Fin (k + 1) => i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr hlt
        · intro hi; rcases hi with rfl | hlt
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt hlt
      rw [hfilt, Finset.sum_insert (by simp [jm]), add_comm]
  rcases hrec (k + 1) le_rfl with ⟨hi, he⟩
  have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
    Fin.ext rfl
  have hall : Finset.univ.filter (fun i : Fin (k + 1) => i.1 < k + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
  rw [hlast, hp0, hpl] at hi he; rw [hall] at he
  exact ⟨hi, he⟩

lemma derivWithin_ae_eq_on_sub {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : BoundaryChart n M) (c : ℝ → M) {a b a₁ b₁ : ℝ} (ha : a ≤ a₁) (hb : b₁ ≤ b) :
    (fun t => derivWithin (e.toFun ∘ c) (Icc a b) t) =ᵐ[volume.restrict (Icc a₁ b₁)]
      (fun t => derivWithin (e.toFun ∘ c) (Icc a₁ b₁) t) := by
  have hsub : ∀ t ∈ Ioo a₁ b₁,
      derivWithin (e.toFun ∘ c) (Icc a b) t = derivWithin (e.toFun ∘ c) (Icc a₁ b₁) t := by
    intro t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha ht.1) (lt_of_lt_of_le ht.2 hb)),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  change ∀ᵐ t ∂volume.restrict (Icc a₁ b₁), _ = _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hdiff : (Icc a₁ b₁ \ Ioo a₁ b₁ : Set ℝ) ⊆ ({a₁} ∪ {b₁}) := fun t ht => by
    rcases eq_or_lt_of_le ht.1.1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm ht.1.2 (not_lt.mp fun h2 => ht.2 ⟨hlt, h2⟩))
  refine measure_mono_null (fun t ht => ?_)
    (measure_mono_null hdiff (measure_union_null (by simp) (by simp)))
  rcases Classical.not_imp.mp ht with ⟨ht1, ht2⟩
  exact ⟨ht1, fun hio => ht2 (hsub t hio)⟩

lemma fin_sum_telescope {G : Type*} [AddCommGroup G] {k : ℕ} (f : Fin (k + 2) → G) :
    (∑ j : Fin (k + 1), (f j.succ - f j.castSucc)) = f (Fin.last (k + 1)) - f 0 := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    have h1 : (∑ i : Fin (k + 1), (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last (k + 1)).castSucc - f 0 := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using h
    rw [h1]; abel

lemma pastCausal_chart_ftc_norm {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (hmem : ∀ t ∈ Icc a b, c t ∈ e.source) :
    IntegrableOn (fun t => ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) (Icc a b) ∧
      ‖e.toFun (c b) - e.toFun (c a)‖ ≤
        ∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖ := by
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hsub_j : ∀ j : Fin (k + 1), Icc (pts j.castSucc) (pts j.succ) ⊆ Icc a b := fun j =>
    Icc_subset_Icc (hp0 ▸ hpm.monotone (Fin.zero_le _)) (hpl ▸ hpm.monotone (Fin.le_last _))
  have hftc_j := fun j : Fin (k + 1) =>
    smooth_piece_ftc S (hseg j).1 he fun t ht => hmem t (hsub_j j ht)
  have hint_j : ∀ j : Fin (k + 1),
      IntegrableOn (fun t => ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖)
        (Icc (pts j.castSucc) (pts j.succ)) ∧
        (∫ t in Icc (pts j.castSucc) (pts j.succ),
          ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) =
        ∫ t in pts j.castSucc..pts j.succ,
          ‖derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) t‖ := fun j => by
    have hae := (derivWithin_ae_eq_on_sub e c (hp0 ▸ hpm.monotone (Fin.zero_le j.castSucc))
      (hpl ▸ hpm.monotone (Fin.le_last j.succ))).mono fun _ ht => congr_arg norm ht
    have hi : IntegrableOn
        (fun t => ‖derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) t‖)
        (Icc (pts j.castSucc) (pts j.succ)) :=
      (continuous_norm.comp_continuousOn (hftc_j j).1).integrableOn_Icc
    refine ⟨hi.congr (Filter.EventuallyEq.symm hae), (integral_congr_ae hae).trans ?_⟩
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt (hpm j.castSucc_lt_succ))]
  have hsp := piecewise_integral_split hp0 hpl hpm fun j => (hint_j j).1
  refine ⟨hsp.1, ?_⟩
  rw [hsp.2]
  have htel : e.toFun (c b) - e.toFun (c a) =
      ∑ j : Fin (k + 1), (e.toFun (c (pts j.succ)) - e.toFun (c (pts j.castSucc))) := by
    rw [fin_sum_telescope (fun i => e.toFun (c (pts i))), hpl, hp0]
  rw [htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [(hint_j j).2, ← (hftc_j j).2]
  exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt (hpm j.castSucc_lt_succ))

lemma box_pastCausal_arclength {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (B : LocalBoxData n) (hBg : B.g = S.metric e) (hBT : B.T = S.timeOrient e)
    (hz_h : B.z ∈ HalfSpace n) (hBr : B.r ≤ B.κ / (4 * B.Cg))
    {a b : ℝ} {c : ℝ → M} (hc : IsPiecewiseSmoothPastCausal S a b c)
    (hmem : ∀ t ∈ Icc a b,
      c t ∈ e.source ∧ e.toFun (c t) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :
    B.κ / 2 * (∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤
        -(B.g B.z (e.toFun (c b) - e.toFun (c a)) B.w₀) ∧
      (∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤
        8 * B.Mg * B.r / B.κ := by
  have hz_K : B.z ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
    ⟨Metric.mem_closedBall_self (by linarith [B.hr]), hz_h⟩
  have hlin : ∀ x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n, ∀ v : Vec n,
      B.g x v v ≤ 0 → 0 ≤ B.g x (B.T x) v →
      B.κ / 2 * ‖v‖ ≤ -(B.g B.z v B.w₀) := by
    intro x hx v hvv hTv
    have hp := B.hw_pair x hx v hvv hTv
    have hlip := (abs_le.mp (B.hg_lip B.z hz_K x hx v B.w₀)).2
    rw [B.hw_norm, mul_one] at hlip
    have hd : ‖B.z - x‖ ≤ 2 * B.r := by
      rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    have hCr : B.Cg * ‖B.z - x‖ ≤ B.κ / 2 := by
      have h1 : B.Cg * ‖B.z - x‖ ≤ B.Cg * (2 * B.r) :=
        mul_le_mul_of_nonneg_left hd (le_of_lt B.hCg)
      have h2 : B.r * (4 * B.Cg) ≤ B.κ :=
        (le_div_iff₀ (by linarith [B.hCg] : 0 < 4 * B.Cg)).mp hBr
      linarith
    have hmul : B.Cg * ‖B.z - x‖ * ‖v‖ ≤ B.κ / 2 * ‖v‖ :=
      mul_le_mul_of_nonneg_right hCr (norm_nonneg v)
    linarith
  let φ : Vec n →L[ℝ] ℝ := (-((B.g B.z).flip B.w₀)).toContinuousLinearMap
  have hφ_apply : ∀ v : Vec n, φ v = -(B.g B.z v B.w₀) := fun _ => rfl
  have hfirst : B.κ / 2 * (∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤
      -(B.g B.z (e.toFun (c b) - e.toFun (c a)) B.w₀) := by
    rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
    have hsub_j : ∀ j : Fin (k + 1), Icc (pts j.castSucc) (pts j.succ) ⊆ Icc a b := fun j =>
      Icc_subset_Icc (hp0 ▸ hpm.monotone (Fin.zero_le _)) (hpl ▸ hpm.monotone (Fin.le_last _))
    have hftc_j := fun j : Fin (k + 1) =>
      smooth_piece_ftc S (hseg j).1 he fun t ht => (hmem t (hsub_j j ht)).1
    have hpiece : ∀ j : Fin (k + 1),
        IntegrableOn (fun t => ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖)
          (Icc (pts j.castSucc) (pts j.succ)) ∧
        B.κ / 2 * (∫ t in Icc (pts j.castSucc) (pts j.succ),
          ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤
          φ (e.toFun (c (pts j.succ)) - e.toFun (c (pts j.castSucc))) := fun j => by
      have hle_j := le_of_lt (hpm j.castSucc_lt_succ)
      have hae := (derivWithin_ae_eq_on_sub e c (hp0 ▸ hpm.monotone (Fin.zero_le j.castSucc))
        (hpl ▸ hpm.monotone (Fin.le_last j.succ))).mono fun _ ht => congr_arg norm ht
      have hnc : ContinuousOn
          (fun t => ‖derivWithin (e.toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) t‖)
          (Icc (pts j.castSucc) (pts j.succ)) :=
        continuous_norm.comp_continuousOn (hftc_j j).1
      refine ⟨hnc.integrableOn_Icc.congr (Filter.EventuallyEq.symm hae), ?_⟩
      rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle_j,
        ← intervalIntegral.integral_const_mul, ← (hftc_j j).2,
        ← φ.intervalIntegral_comp_comm ((hftc_j j).1.intervalIntegrable_of_Icc hle_j)]
      refine intervalIntegral.integral_mono_on hle_j
        ((continuousOn_const.mul hnc).intervalIntegrable_of_Icc hle_j)
        ((φ.continuous.comp_continuousOn (hftc_j j).1).intervalIntegrable_of_Icc hle_j)
        fun t ht => ?_
      have hvel := pastCausalVel_any_chart S (hseg j).1 ht ((hseg j).2 t ht) he
        (hmem t (hsub_j j ht)).1
      exact hlin _ (hmem t (hsub_j j ht)).2 _ (hBg ▸ hvel.1)
        (le_of_lt (by rw [hBg, hBT]; exact hvel.2))
    rw [(piecewise_integral_split hp0 hpl hpm fun j => (hpiece j).1).2, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => (hpiece j).2).trans (le_of_eq ?_)
    rw [← map_sum, fin_sum_telescope (fun i => e.toFun (c (pts i))), hpl, hp0, hφ_apply]
  refine ⟨hfirst, ?_⟩
  have hab := le_of_lt (pastCausal_lt hc)
  have hd : ‖e.toFun (c b) - e.toFun (c a)‖ ≤ 4 * B.r := by
    have h1 : ‖e.toFun (c b) - B.z‖ ≤ 2 * B.r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hmem b ⟨hab, le_rfl⟩).2.1
    have h2 : ‖e.toFun (c a) - B.z‖ ≤ 2 * B.r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hmem a ⟨le_rfl, hab⟩).2.1
    have hEq : e.toFun (c b) - e.toFun (c a) =
        (e.toFun (c b) - B.z) - (e.toFun (c a) - B.z) := by abel
    rw [hEq]; linarith [norm_sub_le (e.toFun (c b) - B.z) (e.toFun (c a) - B.z)]
  have hgb : -(B.g B.z (e.toFun (c b) - e.toFun (c a)) B.w₀) ≤ 4 * B.Mg * B.r := by
    have hbnd := (abs_le.mp (B.hg_bound B.z hz_K (e.toFun (c b) - e.toFun (c a)) B.w₀)).1
    rw [B.hw_norm, mul_one] at hbnd
    have hm := mul_le_mul_of_nonneg_left hd (le_of_lt B.hMg)
    linarith
  rw [le_div_iff₀ B.hκ]
  linarith [hfirst.trans hgb]

lemma no_closed_past_causal {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} (hsc : IsStronglyCausal S)
    {a b : ℝ} {c : ℝ → M} (hc : IsPiecewiseSmoothPastCausal S a b c) : c a ≠ c b := by
  intro heq
  rcases S.cover (c a) with ⟨e, he, hca⟩
  rcases exists_localBoxData S he hca with ⟨B, hBg, hBT, hBz, hBr, _⟩
  have hz_h : B.z ∈ HalfSpace n := hBz ▸ e.target_subset (e.mapsTo hca)
  let U : Set M := e.source ∩ e.toFun ⁻¹' Metric.ball B.z (2 * B.r)
  have hU_open : IsOpen U :=
    e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
  have hca_U : c a ∈ U := ⟨hca, by
    rw [mem_preimage, ← hBz]; exact Metric.mem_ball_self (by linarith [B.hr])⟩
  rcases hsc (c a) U (hU_open.mem_nhds hca_U) with ⟨V, hV, _, hV_sc⟩
  have hca_V : c a ∈ V := mem_of_mem_nhds hV
  have hmem : ∀ t ∈ Icc a b,
      c t ∈ e.source ∧ e.toFun (c t) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
    intro t ht
    have htU := hV_sc a b c hc hca_V (heq ▸ hca_V) t ht
    exact ⟨htU.1, Metric.ball_subset_closedBall htU.2, e.target_subset (e.mapsTo htU.1)⟩
  have harc := (box_pastCausal_arclength S he B hBg hBT hz_h hBr hc hmem).1
  rw [heq, sub_self, map_zero, LinearMap.zero_apply, neg_zero] at harc
  have hint_le0 : (∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤ 0 :=
    nonpos_of_mul_nonpos_right harc (half_pos B.hκ)
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hlt0 : pts (0 : Fin (k + 1)).castSucc < pts (0 : Fin (k + 1)).succ :=
    hpm Fin.castSucc_lt_succ
  have ha0 : a ≤ pts (0 : Fin (k + 1)).castSucc := hp0 ▸ hpm.monotone (Fin.zero_le _)
  have hb0 : pts (0 : Fin (k + 1)).succ ≤ b := hpl ▸ hpm.monotone (Fin.le_last _)
  have hsub0 : Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ) ⊆ Icc a b :=
    Icc_subset_Icc ha0 hb0
  have hnc : ContinuousOn
      (fun t => ‖derivWithin (e.toFun ∘ c)
        (Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ)) t‖)
      (Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ)) :=
    continuous_norm.comp_continuousOn
      (smooth_piece_ftc S (hseg 0).1 he fun t ht => (hmem t (hsub0 ht)).1).1
  rcases isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_of_lt hlt0)) hnc with ⟨tm, htm, hmin⟩
  have hpos_tm : 0 < ‖derivWithin (e.toFun ∘ c)
      (Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ)) tm‖ := by
    have hv := (pastCausalVel_any_chart S (hseg 0).1 htm ((hseg 0).2 tm htm) he
      (hmem tm (hsub0 htm)).1).2
    exact norm_pos_iff.mpr fun h0 => by
      change 0 < S.metric e _ _ _ at hv; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  have hpos_sub : 0 < ∫ t in Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ),
      ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖ := by
    rw [integral_congr_ae ((derivWithin_ae_eq_on_sub e c ha0 hb0).mono fun _ ht => congr_arg norm
      ht),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hlt0)]
    let mval : ℝ := ‖derivWithin (e.toFun ∘ c)
      (Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ)) tm‖
    have hle : (∫ _ in pts (0 : Fin (k + 1)).castSucc..pts (0 : Fin (k + 1)).succ, mval) ≤ _ :=
      intervalIntegral.integral_mono_on (le_of_lt hlt0) intervalIntegrable_const
        (hnc.intervalIntegrable_of_Icc (le_of_lt hlt0)) fun t ht => hmin ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt0) hpos_tm) hle
  have hint_all := (pastCausal_chart_ftc_norm S ⟨k, pts, hp0, hpl, hpm, hseg⟩ he
    fun t ht => (hmem t ht).1).1
  have hle_all : (∫ t in Icc (pts (0 : Fin (k + 1)).castSucc) (pts (0 : Fin (k + 1)).succ),
      ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤
      ∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖ :=
    setIntegral_mono_set hint_all (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => hsub0 h)
  linarith

lemma box_chord_law {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (B : LocalBoxData n) (hBg : B.g = S.metric e) (hBT : B.T = S.timeOrient e)
    {a b L₀ h : ℝ} {c : ℝ → M} (hc : IsPiecewiseSmoothPastCausal S a b c)
    (hL₀ : 0 < L₀) (hh : 0 < h) (hh_sm : h ≤ B.κ / (4 * B.Cg * L₀))
    (hmem : ∀ t ∈ Icc a b,
      c t ∈ e.source ∧ e.toFun (c t) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (harc : (∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖) ≤ L₀ * h) :
    let x₀ := e.toFun (c a)
    let w := h⁻¹ • (e.toFun (c b) - e.toFun (c a)) + (B.Cg * L₀ ^ 2 / B.κ * h) • B.w₀
    B.g x₀ w w ≤ 0 ∧ 0 ≤ B.g x₀ (B.T x₀) w ∧
      lorentzianLength S a b c ≤ h * Real.sqrt (-(B.g x₀ w w)) := by
  intro x₀ w
  have hBκ := B.hκ; have hBCg := B.hCg; have hBc₀ := B.hc₀
  have hab : a < b := pastCausal_lt hc
  have hx₀ : x₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
    (hmem a ⟨le_rfl, le_of_lt hab⟩).2
  have hK_conv : Convex ℝ (Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :=
    (convex_closedBall B.z (2 * B.r)).inter (convex_halfSpace n)
  let s₀ : ℝ := B.Cg * L₀ * h / B.κ
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_le : s₀ ≤ 1 / 4 := by
    dsimp [s₀]
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * B.Cg * L₀)).mp hh_sm
    rw [div_le_iff₀ hBκ]; linarith
  have hCLh : B.Cg * (L₀ * h) = s₀ * B.κ := by
    dsimp [s₀]; rw [div_mul_cancel₀ _ (ne_of_gt hBκ)]; ring
  have hint_all := (pastCausal_chart_ftc_norm S hc he fun t ht => (hmem t ht).1).1
  have hdist_x₀ : ∀ t ∈ Icc a b, ‖e.toFun (c t) - x₀‖ ≤ L₀ * h := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [x₀]; positivity
    · have hrc := (pastCausal_restrict hc le_rfl hlt ht.2).1
      have h1 := (pastCausal_chart_ftc_norm S hrc he
        fun s hs => (hmem s ⟨hs.1, hs.2.trans ht.2⟩).1).2
      have hae := (derivWithin_ae_eq_on_sub e c (a := a) (b := b) (a₁ := a) (b₁ := t)
        le_rfl ht.2).mono fun _ h => congr_arg (fun v : Vec n => ‖v‖) h
      rw [← integral_congr_ae hae] at h1
      have h2 : (∫ s in Icc a t, ‖derivWithin (e.toFun ∘ c) (Icc a b) s‖) ≤
          ∫ s in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) s‖ :=
        setIntegral_mono_set hint_all (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)
      exact h1.trans (h2.trans harc)
  have hshift_vel : ∀ x ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n,
      ‖x - x₀‖ ≤ L₀ * h → ∀ v : Vec n, B.g x v v ≤ 0 → 0 < B.g x (B.T x) v →
      let u := v + (s₀ * ‖v‖) • B.w₀
      B.g x₀ u u ≤ B.g x v v ∧ 0 < B.g x₀ (B.T x₀) u := by
    intro x hx hdx v hvv hTv u
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 => by simp [h0] at hTv
    have hquad : ∀ y ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n,
        ‖y - x‖ ≤ L₀ * h →
        B.g y u u ≤ B.g x v v - 2 * B.c₀ * (s₀ * ‖v‖) ^ 2 := by
      intro y hy hdy
      have hsym := lorentz_symm (B.hg_lor y hy)
      have hexp : B.g y u u = B.g y v v + 2 * (s₀ * ‖v‖) * B.g y v B.w₀ +
          (s₀ * ‖v‖) ^ 2 * B.g y B.w₀ B.w₀ := by
        dsimp [u]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hsym B.w₀ v]; ring
      have h1 : B.g y v v ≤ B.g x v v + s₀ * B.κ * ‖v‖ ^ 2 := by
        have hl := (abs_le.mp (B.hg_lip y hy x hx v v)).2
        have hm : B.Cg * ‖y - x‖ * ‖v‖ * ‖v‖ ≤ B.Cg * (L₀ * h) * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy (le_of_lt hBCg))
              (norm_nonneg v)) (norm_nonneg v)
        rw [hCLh] at hm; nlinarith only [hl, hm]
      have h2 : B.g y v B.w₀ ≤ -(B.κ / 2) * ‖v‖ := by
        have hp := B.hw_pair x hx v hvv (le_of_lt hTv)
        have hl := (abs_le.mp (B.hg_lip y hy x hx v B.w₀)).2
        rw [B.hw_norm, mul_one] at hl
        have hm : B.Cg * ‖y - x‖ * ‖v‖ ≤ s₀ * B.κ * ‖v‖ := by
          rw [← hCLh]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy (le_of_lt hBCg))
            (norm_nonneg v)
        have hsκ : s₀ * B.κ ≤ B.κ / 2 := by nlinarith only [hs₀_le, hBκ]
        have hm2 : s₀ * B.κ * ‖v‖ ≤ B.κ / 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_right hsκ (norm_nonneg v)
        linarith only [hp, hl, hm, hm2]
      have h2' : 2 * (s₀ * ‖v‖) * B.g y v B.w₀ ≤ -(s₀ * B.κ * ‖v‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (s₀ * ‖v‖))
        linarith [show 2 * (s₀ * ‖v‖) * (-(B.κ / 2) * ‖v‖) = -(s₀ * B.κ * ‖v‖ ^ 2) by ring]
      have h3 : (s₀ * ‖v‖) ^ 2 * B.g y B.w₀ B.w₀ ≤ -(2 * B.c₀ * (s₀ * ‖v‖) ^ 2) := by
        have := mul_le_mul_of_nonneg_left (B.hw_time y hy) (sq_nonneg (s₀ * ‖v‖))
        linarith
      linarith only [hexp, h1, h2', h3]
    have hle_x₀ : B.g x₀ u u ≤ B.g x v v :=
      (hquad x₀ hx₀ (by rwa [norm_sub_rev])).trans (by
        have : 0 ≤ 2 * B.c₀ * (s₀ * ‖v‖) ^ 2 := by positivity
        linarith)
    refine ⟨hle_x₀, ?_⟩
    let γx : ℝ → Vec n := fun τ => (1 - τ) • x + τ • x₀
    have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1,
        γx τ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun τ hτ =>
      hK_conv hx hx₀ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    have hγ_c : Continuous γx :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let ψ : ℝ → ℝ := fun τ => B.g (γx τ) (B.T (γx τ)) u
    have hψ_c : ContinuousOn ψ (Icc 0 1) :=
      B.hg_cont.comp (hγ_c.continuousOn.prodMk
        ((B.hT_cont.comp hγ_c.continuousOn hγ_mem).prodMk continuousOn_const))
        fun τ hτ => ⟨hγ_mem τ hτ, trivial⟩
    have hψ_ne : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ ≠ 0 := fun τ hτ h0 => by
      have hdτ : ‖γx τ - x‖ ≤ L₀ * h := by
        have hEq : γx τ - x = τ • (x₀ - x) := by dsimp [γx]; module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1, norm_sub_rev]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hdx
      have hneg : B.g (γx τ) u u < 0 := by
        have hq := hquad (γx τ) (hγ_mem τ hτ) hdτ
        have hp : 0 < 2 * B.c₀ * (s₀ * ‖v‖) ^ 2 := by positivity
        linarith
      have hu0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor _ (hγ_mem τ hτ))
        (B.hT_time _ (hγ_mem τ hτ)) (le_of_lt hneg) h0
      simp [hu0] at hneg
    have hψ0 : 0 < ψ 0 := by
      have hg0 : γx 0 = x := by simp [γx]
      dsimp [ψ, u]; rw [hg0, map_add, map_smul, smul_eq_mul]
      exact add_pos hTv (mul_pos (mul_pos hs₀_pos hv_pos) (B.hw_past x hx))
    by_contra hnot
    have hg1 : γx 1 = x₀ := by simp [γx]
    have hψ1_le : ψ 1 ≤ 0 := not_lt.mp (by dsimp [ψ]; rw [hg1]; exact hnot)
    have hψ1 : ψ 1 < 0 := lt_of_le_of_ne hψ1_le (hψ_ne 1 ⟨zero_le_one, le_rfl⟩)
    rcases intermediate_value_Icc' zero_le_one hψ_c ⟨le_of_lt hψ1, le_of_lt hψ0⟩ with
      ⟨τ, hτ, hτ0⟩
    exact hψ_ne τ hτ hτ0
  rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hsub_j : ∀ j : Fin (k + 1), Icc (pts j.castSucc) (pts j.succ) ⊆ Icc a b := fun j =>
    Icc_subset_Icc (hp0 ▸ hpm.monotone (Fin.zero_le _)) (hpl ▸ hpm.monotone (Fin.le_last _))
  let Ij : Fin (k + 1) → ℝ := fun j =>
    ∫ t in Icc (pts j.castSucc) (pts j.succ), ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖
  let Uj : Fin (k + 1) → Vec n := fun j =>
    (e.toFun (c (pts j.succ)) - e.toFun (c (pts j.castSucc))) + (s₀ * Ij j) • B.w₀
  have hUj : ∀ j : Fin (k + 1),
      B.g x₀ (Uj j) (Uj j) ≤ 0 ∧ 0 ≤ B.g x₀ (B.T x₀) (Uj j) ∧
      lorentzianLength S (pts j.castSucc) (pts j.succ) c ≤
        Real.sqrt (-(B.g x₀ (Uj j) (Uj j))) := fun j => by
    let aj := pts j.castSucc; let bj := pts j.succ
    have hlt_j : aj < bj := hpm j.castSucc_lt_succ
    have hle_j : aj ≤ bj := le_of_lt hlt_j
    have hftc := smooth_piece_ftc S (hseg j).1 he fun t ht => (hmem t (hsub_j j ht)).1
    let vj : ℝ → Vec n := derivWithin (e.toFun ∘ c) (Icc aj bj)
    let uj : ℝ → Vec n := fun t => vj t + (s₀ * ‖vj t‖) • B.w₀
    have huj_c : ContinuousOn uj (Icc aj bj) :=
      hftc.1.add ((continuousOn_const.mul (continuous_norm.comp_continuousOn hftc.1)).smul
        continuousOn_const)
    have hpt : ∀ t ∈ Icc aj bj,
        B.g x₀ (uj t) (uj t) ≤ S.metric e (e.toFun (c t)) (vj t) (vj t) ∧
        S.metric e (e.toFun (c t)) (vj t) (vj t) ≤ 0 ∧
        0 ≤ B.g x₀ (B.T x₀) (uj t) := fun t ht => by
      have hvel := pastCausalVel_any_chart S (hseg j).1 ht ((hseg j).2 t ht) he
        (hmem t (hsub_j j ht)).1
      have h1 : B.g (e.toFun (c t)) (vj t) (vj t) ≤ 0 := hBg ▸ hvel.1
      have h2 : 0 < B.g (e.toFun (c t)) (B.T (e.toFun (c t))) (vj t) := by
        rw [hBg, hBT]; exact hvel.2
      have hsv := hshift_vel _ (hmem t (hsub_j j ht)).2 (hdist_x₀ t (hsub_j j ht)) _ h1 h2
      exact ⟨hBg ▸ hsv.1, hvel.1, le_of_lt hsv.2⟩
    have hcone := lorentz_past_cone_integral (B.hg_lor x₀ hx₀) (B.hT_time x₀ hx₀) hle_j huj_c
      (fun t ht => (hpt t ht).1.trans (hpt t ht).2.1) (fun t ht => (hpt t ht).2.2)
    have hint_eq : (∫ t in aj..bj, uj t) = Uj j := by
      have hi1 : IntervalIntegrable vj volume aj bj := hftc.1.intervalIntegrable_of_Icc hle_j
      have hnc : ContinuousOn (fun t => s₀ * ‖vj t‖) (Icc aj bj) :=
        continuousOn_const.mul (continuous_norm.comp_continuousOn hftc.1)
      have hi2 : IntervalIntegrable (fun t => (s₀ * ‖vj t‖) • B.w₀) volume aj bj :=
        (hnc.smul (continuousOn_const (c := B.w₀))).intervalIntegrable_of_Icc hle_j
      dsimp [uj]
      rw [intervalIntegral.integral_add hi1 hi2, hftc.2,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
      have hae := (derivWithin_ae_eq_on_sub e c (hp0 ▸ hpm.monotone (Fin.zero_le j.castSucc))
        (hpl ▸ hpm.monotone (Fin.le_last j.succ))).mono fun _ ht => congr_arg norm ht
      have hIj : Ij j = ∫ t in aj..bj, ‖vj t‖ := by
        dsimp [Ij, aj, bj, vj]
        rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle_j]
      rw [← hIj]
    rw [hint_eq] at hcone
    refine ⟨hcone.1, hcone.2.1, ?_⟩
    have hlen_le : lorentzianLength S aj bj c ≤
        ∫ t in aj..bj, Real.sqrt (-(B.g x₀ (uj t) (uj t))) := by
      have hsc1 : IntervalIntegrable (lorentzianSpeed S c aj bj) volume aj bj :=
        (continuousOn_speed_piece S (hseg j).1).intervalIntegrable_of_Icc hle_j
      have hsc2 : IntervalIntegrable (fun t => Real.sqrt (-(B.g x₀ (uj t) (uj t))))
          volume aj bj :=
        ((Real.continuous_sqrt.comp (continuous_bilin_diag (B.g x₀)).neg).comp_continuousOn
          huj_c).intervalIntegrable_of_Icc hle_j
      have heq_l : lorentzianLength S aj bj c = ∫ t in aj..bj, lorentzianSpeed S c aj bj t := by
        dsimp [lorentzianLength]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_j]
      rw [heq_l]
      refine intervalIntegral.integral_mono_on hle_j hsc1 hsc2 fun t ht => ?_
      let e₀ := Classical.choose (S.cover (c t))
      have he₀ := (Classical.choose_spec (S.cover (c t))).1
      have hc₀ := (Classical.choose_spec (S.cover (c t))).2
      have hm := (chart_metric_vel_eq S (hseg j).1 ht he he₀ (hmem t (hsub_j j ht)).1 hc₀).1
      show Real.sqrt (-(S.metric e₀ (e₀.toFun (c t)) _ _)) ≤ _
      rw [hm]
      exact Real.sqrt_le_sqrt (neg_le_neg (hpt t ht).1)
    exact hlen_le.trans hcone.2.2
  have hsum_cone := lorentz_past_cone_sum (B.hg_lor x₀ hx₀) (B.hT_time x₀ hx₀) Finset.univ Uj
    (fun j _ => (hUj j).1) (fun j _ => (hUj j).2.1)
  let Itot : ℝ := ∫ t in Icc a b, ‖derivWithin (e.toFun ∘ c) (Icc a b) t‖
  have hsum_U : (∑ j : Fin (k + 1), Uj j) =
      (e.toFun (c b) - e.toFun (c a)) + (s₀ * Itot) • B.w₀ := by
    dsimp [Uj]
    rw [Finset.sum_add_distrib, fin_sum_telescope (fun i => e.toFun (c (pts i))), hpl, hp0,
      ← Finset.sum_smul, ← Finset.mul_sum]
    have hsp := (piecewise_integral_split hp0 hpl hpm fun j =>
      hint_all.mono_set (hsub_j j)).2
    dsimp [Ij, Itot]; rw [← hsp]
  rw [hsum_U] at hsum_cone
  let U : Vec n := (e.toFun (c b) - e.toFun (c a)) + (s₀ * Itot) • B.w₀
  let Δ : ℝ := B.Cg * L₀ ^ 2 / B.κ * h ^ 2 - s₀ * Itot
  have hΔ_nn : 0 ≤ Δ := by
    have hm : s₀ * Itot ≤ s₀ * (L₀ * h) := mul_le_mul_of_nonneg_left harc (le_of_lt hs₀_pos)
    have hEq : s₀ * (L₀ * h) = B.Cg * L₀ ^ 2 / B.κ * h ^ 2 := by dsimp [s₀]; ring
    dsimp [Δ]; linarith
  have hΔ_g : B.g x₀ (Δ • B.w₀) (Δ • B.w₀) ≤ 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hΔ_nn
      (mul_nonpos_of_nonneg_of_nonpos hΔ_nn ((B.hw_time x₀ hx₀).trans (by linarith)))
  have hΔ_T : 0 ≤ B.g x₀ (B.T x₀) (Δ • B.w₀) := by
    simp only [map_smul, smul_eq_mul]
    exact mul_nonneg hΔ_nn (le_of_lt (B.hw_past x₀ hx₀))
  have htop := lorentz_past_cone_add (B.hg_lor x₀ hx₀) (B.hT_time x₀ hx₀)
    hsum_cone.1 hsum_cone.2.1 hΔ_g hΔ_T
  have hhw : U + Δ • B.w₀ = h • w := by
    dsimp [U, Δ, w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hh), one_smul, smul_smul,
      add_assoc, ← add_smul]
    congr 2; ring
  rw [hhw] at htop
  have htop1 : B.g x₀ (h • w) (h • w) ≤ 0 := htop.1
  have htop2 : 0 ≤ B.g x₀ (B.T x₀) (h • w) := htop.2.1
  have hw1 : B.g x₀ w w ≤ 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at htop1
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right htop1 hh) hh
  have hw2 : 0 ≤ B.g x₀ (B.T x₀) w := by
    simp only [map_smul, smul_eq_mul] at htop2
    exact nonneg_of_mul_nonneg_right htop2 hh
  refine ⟨hw1, hw2, ?_⟩
  have hlen_tot : lorentzianLength S a b c ≤ Real.sqrt (-(B.g x₀ U U)) := by
    rw [(integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).2]
    exact (Finset.sum_le_sum fun j _ => (hUj j).2.2).trans hsum_cone.2.2
  have hsqrt_hw : Real.sqrt (-(B.g x₀ (h • w) (h • w))) = h * Real.sqrt (-(B.g x₀ w w)) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hEq : -(h * (h * B.g x₀ w w)) = h ^ 2 * -(B.g x₀ w w) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq (le_of_lt hh)]
  rw [← hsqrt_hw]
  exact hlen_tot.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans htop.2.2)

lemma LocalBoxData.straddle_chord {n : ℕ} (B : LocalBoxData n)
    {L₀ d₁ d₂ : ℝ} (hL₀ : 0 < L₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd_sm : d₁ + d₂ ≤ B.κ / (4 * B.Cg * L₀))
    {x₀ x₁ x₂ : Vec n}
    (hx₀ : x₀ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hx₁ : x₁ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hlip₁ : ‖x₁ - x₀‖ ≤ L₀ * d₁) (hlip₂ : ‖x₂ - x₁‖ ≤ L₀ * d₂)
    (hc₁ : let w₁ := d₁⁻¹ • (x₁ - x₀) + (B.Cg * L₀ ^ 2 / B.κ * d₁) • B.w₀
      B.g x₀ w₁ w₁ ≤ 0 ∧ 0 ≤ B.g x₀ (B.T x₀) w₁)
    (hc₂ : let w₂ := d₂⁻¹ • (x₂ - x₁) + (B.Cg * L₀ ^ 2 / B.κ * d₂) • B.w₀
      B.g x₁ w₂ w₂ ≤ 0 ∧ 0 ≤ B.g x₁ (B.T x₁) w₂) :
    let w := (d₁ + d₂)⁻¹ • (x₂ - x₀) + (B.Cg * L₀ ^ 2 / B.κ * (d₁ + d₂)) • B.w₀
    B.g x₀ w w ≤ 0 ∧ 0 ≤ B.g x₀ (B.T x₀) w := by
  intro w
  have hBκ := B.hκ; have hBCg := B.hCg; have hBc₀ := B.hc₀
  let α₀ : ℝ := B.Cg * L₀ ^ 2 / B.κ
  have hα₀ : 0 < α₀ := by positivity
  let w₁ : Vec n := d₁⁻¹ • (x₁ - x₀) + (α₀ * d₁) • B.w₀
  let w₂ : Vec n := d₂⁻¹ • (x₂ - x₁) + (α₀ * d₂) • B.w₀
  have hCL : ∀ t : ℝ, 0 ≤ t → t ≤ d₁ + d₂ → B.Cg * L₀ * t ≤ B.κ / 4 := fun t _ ht => by
    have h1 : t ≤ B.κ / (4 * B.Cg * L₀) := ht.trans hd_sm
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * B.Cg * L₀)).mp h1
    linarith
  have hw₂_norm : ‖w₂‖ ≤ 2 * L₀ := by
    have h1 : ‖d₂⁻¹ • (x₂ - x₁)‖ ≤ L₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd₂]
      calc d₂⁻¹ * ‖x₂ - x₁‖ ≤ d₂⁻¹ * (L₀ * d₂) :=
            mul_le_mul_of_nonneg_left hlip₂ (inv_nonneg.mpr (le_of_lt hd₂))
        _ = L₀ := by field_simp
    have h2 : ‖(α₀ * d₂) • B.w₀‖ ≤ L₀ := by
      rw [norm_smul, B.hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hα₀ hd₂)]
      have hc := hCL d₂ (le_of_lt hd₂) (by linarith)
      have hEq : α₀ * d₂ = L₀ * (B.Cg * L₀ * d₂ / B.κ) := by dsimp [α₀]; ring
      rw [hEq]
      have hle1 : B.Cg * L₀ * d₂ / B.κ ≤ 1 := by rw [div_le_iff₀ hBκ]; linarith
      exact mul_le_of_le_one_right (le_of_lt hL₀) hle1
    exact (norm_add_le _ _).trans (by linarith)
  let s' : ℝ := 2 * α₀ * d₁
  have hs'_pos : 0 < s' := by positivity
  let u₂ : Vec n := w₂ + s' • B.w₀
  have hu₂_quad : ∀ y ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n,
      ‖y - x₁‖ ≤ L₀ * d₁ → B.g y u₂ u₂ ≤ -(2 * B.c₀ * s' ^ 2) := by
    intro y hy hdy
    have hsym := lorentz_symm (B.hg_lor y hy)
    have hexp : B.g y u₂ u₂ = B.g y w₂ w₂ + 2 * s' * B.g y w₂ B.w₀ +
        s' ^ 2 * B.g y B.w₀ B.w₀ := by
      dsimp [u₂]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsym B.w₀ w₂]; ring
    have h1 : B.g y w₂ w₂ ≤ B.Cg * L₀ * d₁ * ‖w₂‖ * (2 * L₀) := by
      have hl := (abs_le.mp (B.hg_lip y hy x₁ hx₁ w₂ w₂)).2
      have hm1 : B.Cg * ‖y - x₁‖ ≤ B.Cg * (L₀ * d₁) :=
        mul_le_mul_of_nonneg_left hdy (le_of_lt hBCg)
      have hm2 : B.Cg * ‖y - x₁‖ * ‖w₂‖ * ‖w₂‖ ≤ B.Cg * (L₀ * d₁) * ‖w₂‖ * (2 * L₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hm1 (norm_nonneg w₂)) hw₂_norm
          (norm_nonneg w₂) (by positivity)
      linarith [hc₂.1, hl, hm2]
    have h2 : B.g y w₂ B.w₀ ≤ -(3 * B.κ / 4) * ‖w₂‖ := by
      have hp := B.hw_pair x₁ hx₁ w₂ hc₂.1 hc₂.2
      have hl := (abs_le.mp (B.hg_lip y hy x₁ hx₁ w₂ B.w₀)).2
      rw [B.hw_norm, mul_one] at hl
      have hcd1 := hCL d₁ (le_of_lt hd₁) (by linarith)
      have hm : B.Cg * ‖y - x₁‖ ≤ B.κ / 4 :=
        (mul_le_mul_of_nonneg_left hdy (le_of_lt hBCg)).trans (by linarith)
      have hm2 := mul_le_mul_of_nonneg_right hm (norm_nonneg w₂)
      linarith only [hp, hl, hm2]
    have h2' : 2 * s' * B.g y w₂ B.w₀ ≤ -(3 * (B.Cg * L₀ * d₁ * ‖w₂‖ * L₀)) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * s')
      have hEq : 2 * s' * (-(3 * B.κ / 4) * ‖w₂‖) = -(3 * (B.Cg * L₀ * d₁ * ‖w₂‖ * L₀)) := by
        dsimp [s', α₀]
        have : B.κ ≠ 0 := ne_of_gt hBκ
        field_simp; ring
      rwa [hEq] at hm
    have h12 : B.g y w₂ w₂ + 2 * s' * B.g y w₂ B.w₀ ≤ 0 := by
      have hnn : 0 ≤ B.Cg * L₀ * d₁ * ‖w₂‖ * L₀ := by positivity
      linarith only [h1, h2', hnn]
    have h3 : s' ^ 2 * B.g y B.w₀ B.w₀ ≤ -(2 * B.c₀ * s' ^ 2) := by
      have := mul_le_mul_of_nonneg_left (B.hw_time y hy) (sq_nonneg s')
      linarith
    linarith only [hexp, h12, h3]
  have hu₂_g : B.g x₀ u₂ u₂ ≤ 0 :=
    (hu₂_quad x₀ hx₀ (by rwa [norm_sub_rev])).trans (by
      have : 0 ≤ 2 * B.c₀ * s' ^ 2 := by positivity
      linarith)
  have hu₂_T : 0 ≤ B.g x₀ (B.T x₀) u₂ := by
    have hconv : Convex ℝ (Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) :=
      (convex_closedBall B.z (2 * B.r)).inter (convex_halfSpace n)
    let γx : ℝ → Vec n := fun τ => (1 - τ) • x₁ + τ • x₀
    have hγm : ∀ τ ∈ Icc (0 : ℝ) 1,
        γx τ ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun τ hτ =>
      hconv hx₁ hx₀ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    have hγc : Continuous γx :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let ψ : ℝ → ℝ := fun τ => B.g (γx τ) (B.T (γx τ)) u₂
    have hψc : ContinuousOn ψ (Icc 0 1) :=
      B.hg_cont.comp (hγc.continuousOn.prodMk
        ((B.hT_cont.comp hγc.continuousOn hγm).prodMk continuousOn_const))
        fun τ hτ => ⟨hγm τ hτ, trivial⟩
    have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ ≠ 0 := fun τ hτ h0 => by
      have hdτ : ‖γx τ - x₁‖ ≤ L₀ * d₁ := by
        have hEq : γx τ - x₁ = τ • (x₀ - x₁) := by dsimp [γx]; module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1, norm_sub_rev]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hlip₁
      have hneg : B.g (γx τ) u₂ u₂ < 0 := by
        have hq := hu₂_quad _ (hγm τ hτ) hdτ
        have hp : 0 < 2 * B.c₀ * s' ^ 2 := by positivity
        linarith
      have hu0 := lorentz_timelike_orth_causal_eq_zero (B.hg_lor _ (hγm τ hτ))
        (B.hT_time _ (hγm τ hτ)) (le_of_lt hneg) h0
      simp [hu0] at hneg
    have hψ0 : 0 < ψ 0 := by
      have hg0 : γx 0 = x₁ := by simp [γx]
      dsimp [ψ, u₂]; rw [hg0, map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos hc₂.2 (mul_pos hs'_pos (B.hw_past x₁ hx₁))
    by_contra hnot
    have hg1 : γx 1 = x₀ := by simp [γx]
    have hψ1 : ψ 1 < 0 := by dsimp [ψ]; rw [hg1]; exact lt_of_not_ge hnot
    rcases intermediate_value_Icc' zero_le_one hψc ⟨le_of_lt hψ1, le_of_lt hψ0⟩ with ⟨τ, hτ, h0⟩
    exact hne τ hτ h0
  have hadd := lorentz_past_cone_add (B.hg_lor x₀ hx₀) (B.hT_time x₀ hx₀)
    (v := d₁ • w₁) (w := d₂ • u₂)
    (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₁)
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₁) hc₁.1))
    (by simp only [map_smul, smul_eq_mul]; exact mul_nonneg (le_of_lt hd₁) hc₁.2)
    (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₂)
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₂) hu₂_g))
    (by simp only [map_smul, smul_eq_mul]; exact mul_nonneg (le_of_lt hd₂) hu₂_T)
  have hd : 0 < d₁ + d₂ := add_pos hd₁ hd₂
  have hEq : d₁ • w₁ + d₂ • u₂ = (d₁ + d₂) • w := by
    dsimp [w₁, w₂, u₂, s', w, α₀]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hd₁),
      mul_inv_cancel₀ (ne_of_gt hd₂), mul_inv_cancel₀ (ne_of_gt hd), one_smul]
    have h1 : x₂ - x₀ = (x₁ - x₀) + (x₂ - x₁) := by abel
    have h2 : (d₁ + d₂) * (B.Cg * L₀ ^ 2 / B.κ * (d₁ + d₂)) =
        d₁ * (B.Cg * L₀ ^ 2 / B.κ * d₁) +
          (d₂ * (B.Cg * L₀ ^ 2 / B.κ * d₂) + d₂ * (2 * (B.Cg * L₀ ^ 2 / B.κ) * d₁)) := by ring
    rw [h1, h2, add_smul, add_smul]; abel
  rw [hEq] at hadd
  have ha1 : B.g x₀ ((d₁ + d₂) • w) ((d₁ + d₂) • w) ≤ 0 := hadd.1
  have ha2 : 0 ≤ B.g x₀ (B.T x₀) ((d₁ + d₂) • w) := hadd.2.1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ha1 ha2
  exact ⟨nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right ha1 hd) hd,
    nonneg_of_mul_nonneg_right ha2 hd⟩

lemma arzela_ascoli_unit_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {R L : ℝ} (hL : 0 < L) {F : ℕ → C(Icc (0 : ℝ) 1, E)}
    (hbnd : ∀ m : ℕ, ∀ u : Icc (0 : ℝ) 1, ‖F m u‖ ≤ R)
    (hlip : ∀ m : ℕ, ∀ u v : Icc (0 : ℝ) 1, dist (F m u) (F m v) ≤ L * dist u v) :
    ∃ (φ : ℕ → ℕ) (f : C(Icc (0 : ℝ) 1, E)),
      StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ u : Icc (0 : ℝ) 1, dist (F (φ k) u) (f u) < ε := by
  let Q : Set E := Metric.closedBall 0 R
  have hQ : IsCompact Q := ProperSpace.isCompact_closedBall 0 R
  let S : Set C(Icc (0 : ℝ) 1, E) :=
    { g | (∀ u, g u ∈ Q) ∧ ∀ u v, dist (g u) (g v) ≤ L * dist u v }
  let Sp : Set (Icc (0 : ℝ) 1 → E) :=
    { g | (∀ u, g u ∈ Q) ∧ ∀ u v, dist (g u) (g v) ≤ L * dist u v }
  have himg : ContinuousMap.toFun '' S = Sp := by
    ext g; constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hg
      have hgc : Continuous g := Metric.continuous_iff.mpr fun u ε hε =>
        ⟨ε / L, div_pos hε hL, fun v hv => lt_of_le_of_lt (hg.2 v u)
          (by rwa [mul_comm, ← lt_div_iff₀ hL])⟩
      exact ⟨⟨g, hgc⟩, hg, rfl⟩
  have hSp_closed : IsClosed Sp := by
    have h1 : IsClosed { g : Icc (0 : ℝ) 1 → E | ∀ u, g u ∈ Q } := by
      have : { g : Icc (0 : ℝ) 1 → E | ∀ u, g u ∈ Q } = ⋂ u, { g | g u ∈ Q } := by
        ext g; exact ⟨fun h => mem_iInter.mpr h, fun h u => mem_iInter.mp h u⟩
      rw [this]; exact isClosed_iInter fun u =>
        Metric.isClosed_closedBall.preimage (continuous_apply u)
    have h2 : IsClosed { g : Icc (0 : ℝ) 1 → E | ∀ u v, dist (g u) (g v) ≤ L * dist u v } := by
      have : { g : Icc (0 : ℝ) 1 → E | ∀ u v, dist (g u) (g v) ≤ L * dist u v } =
          ⋂ u, ⋂ v, { g | dist (g u) (g v) ≤ L * dist u v } := by
        ext g; exact ⟨fun h => mem_iInter.mpr fun u => mem_iInter.mpr (h u),
          fun h u v => mem_iInter.mp (mem_iInter.mp h u) v⟩
      rw [this]; exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const
    exact h1.inter h2
  have hSp_comp : IsCompact Sp :=
    (isCompact_univ_pi fun _ : Icc (0 : ℝ) 1 => hQ).of_isClosed_subset hSp_closed
      fun g hg u _ => hg.1 u
  have heq : Equicontinuous ((↑) : S → Icc (0 : ℝ) 1 → E) := fun u =>
    Metric.equicontinuousAt_iff.mpr fun ε hε =>
      ⟨ε / L, div_pos hε hL, fun v hv f => lt_of_le_of_lt (f.2.2 u v)
        (by rw [dist_comm u v]; rwa [mul_comm, ← lt_div_iff₀ hL])⟩
  have hS_comp : IsCompact S :=
    ArzelaAscoli.isCompact_of_equicontinuous S (himg ▸ hSp_comp) heq
  have hFm : ∀ m : ℕ, F m ∈ S := fun m =>
    ⟨fun u => by simpa [Q, Metric.mem_closedBall] using hbnd m u, hlip m⟩
  rcases hS_comp.tendsto_subseq hFm with ⟨f, _, φ, hφ, hlim⟩
  refine ⟨φ, f, hφ, fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N, hN⟩
  exact ⟨N, fun k hk u => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist u) (hN k hk)⟩

lemma cutoff_hat_lip {n : ℕ} {R : ℝ} (hR : 0 < R) (x y : Vec n) :
    let h : Vec n → ℝ := fun v => max 0 (1 - ‖v‖ / R)
    |h x - h y| ≤ R⁻¹ * ‖x - y‖ ∧ ‖h x • x - h y • y‖ ≤ 2 * ‖x - y‖ := by
  intro h
  have hh_lip : ∀ a b : Vec n, |h a - h b| ≤ R⁻¹ * ‖a - b‖ := fun a b => by
    have h1 : |max 0 (1 - ‖a‖ / R) - max 0 (1 - ‖b‖ / R)| ≤
        |(1 - ‖a‖ / R) - (1 - ‖b‖ / R)| := by
      generalize 1 - ‖a‖ / R = x; generalize 1 - ‖b‖ / R = y
      have hnn := abs_nonneg (x - y)
      have hxy := le_abs_self (x - y)
      have hyx := neg_abs_le (x - y)
      have hax1 : 0 ≤ max 0 x := le_max_left 0 x
      have hax2 : x ≤ max 0 x := le_max_right 0 x
      have hay1 : 0 ≤ max 0 y := le_max_left 0 y
      have hay2 : y ≤ max 0 y := le_max_right 0 y
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have : max 0 y ≤ max 0 x + |x - y| := max_le (by linarith) (by linarith)
        linarith
      · have : max 0 x ≤ max 0 y + |x - y| := max_le (by linarith) (by linarith)
        linarith
    have h2 : (1 - ‖a‖ / R) - (1 - ‖b‖ / R) = (‖b‖ - ‖a‖) / R := by ring
    rw [h2, abs_div, abs_of_pos hR, abs_sub_comm ‖b‖ ‖a‖] at h1
    rw [← div_eq_inv_mul]
    exact h1.trans (div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) (le_of_lt hR))
  refine ⟨hh_lip x y, ?_⟩
  have hvec : ∀ a b : Vec n, ‖a‖ < R → ‖h a • a - h b • b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha
    have hEq : h a • a - h b • b = (h a - h b) • a + h b • (a - b) := by
      rw [sub_smul, smul_sub]; abel
    rw [hEq]
    have h1 : ‖(h a - h b) • a‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |h a - h b| * ‖a‖ ≤ (R⁻¹ * ‖a - b‖) * R :=
            mul_le_mul (hh_lip a b) (le_of_lt ha) (norm_nonneg a) (by positivity)
        _ = ‖a - b‖ := by field_simp
    have hhb : 0 ≤ h b ∧ h b ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (norm_nonneg b) (le_of_lt hR)])⟩
    have h2 : ‖h b • (a - b)‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hhb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hhb.2
    linarith [norm_add_le ((h a - h b) • a) (h b • (a - b))]
  by_cases hx : ‖x‖ < R
  · exact hvec x y hx
  · by_cases hy : ‖y‖ < R
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hvec y x hy
    · have hx0 : h x = 0 := max_eq_left (by
        have := (one_le_div hR).mpr (not_lt.mp hx); linarith)
      have hy0 : h y = 0 := max_eq_left (by
        have := (one_le_div hR).mpr (not_lt.mp hy); linarith)
      rw [hx0, hy0, zero_smul, zero_smul, sub_self, norm_zero]; positivity

lemma continuous_chart_cutoff {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    {E : Type*} [NormedAddCommGroup E] (e : BoundaryChart n M) (z : Vec n) {R : ℝ}
    (hsub : Metric.closedBall z R ∩ HalfSpace n ⊆ e.target)
    (φ : Vec n → E) (hφ_c : Continuous φ) (hφ_supp : ∀ y : Vec n, R < ‖y - z‖ → φ y = 0) :
    let f : M → E := fun w =>
      @ite E (w ∈ e.source) (Classical.propDecidable _) (φ (e.toFun w)) 0
    Continuous f ∧
      (∀ w : M, w ∈ e.source → f w = φ (e.toFun w)) ∧
      (∀ w : M, f w ≠ 0 → w ∈ e.source ∧ ‖e.toFun w - z‖ ≤ R) := by
  intro f
  have h1 : ∀ w : M, w ∈ e.source → f w = φ (e.toFun w) := fun w hw => by
    dsimp [f]; exact if_pos hw
  have h2 : ∀ w : M, f w ≠ 0 → w ∈ e.source ∧ ‖e.toFun w - z‖ ≤ R := fun w hne => by
    by_cases hw : w ∈ e.source
    · refine ⟨hw, not_lt.mp fun hgt => hne ?_⟩
      rw [h1 w hw, hφ_supp _ hgt]
    · exfalso; apply hne; dsimp [f]; exact if_neg hw
  let C : Set M := e.invFun '' (Metric.closedBall z R ∩ HalfSpace n)
  have hC_closed : IsClosed C :=
    ((isCompact_closedBall_inter_halfSpace n z R).image_of_continuousOn
      (e.continuousOn_invFun.mono hsub)).isClosed
  have hf_zero : ∀ w ∈ Cᶜ, f w = 0 := fun w hw => by
    by_contra hne
    rcases h2 w hne with ⟨hws, hle⟩
    apply hw
    refine ⟨e.toFun w, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
      e.target_subset (e.mapsTo hws)⟩, e.left_inv w hws⟩
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun w => by
    by_cases hw : w ∈ e.source
    · have hco : ContinuousOn f e.source :=
        (hφ_c.comp_continuousOn e.continuousOn_toFun).congr fun x hx => h1 x hx
      exact hco.continuousAt (e.isOpen_source.mem_nhds hw)
    · have hwC : w ∈ Cᶜ := fun ⟨y, hy, hyw⟩ => hw (hyw ▸ e.inv_mapsTo (hsub hy))
      have hco : ContinuousOn f Cᶜ := continuousOn_const.congr fun x hx => hf_zero x hx
      exact hco.continuousAt (hC_closed.isOpen_compl.mem_nhds hwC)
  exact ⟨hcont, h1, h2⟩

lemma reparam_by_positive_speed {spd : ℝ → ℝ} {Mspd : ℝ}
    (hint : IntegrableOn spd (Icc 0 1))
    (hge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ spd t)
    (hleM : ∀ t ∈ Icc (0 : ℝ) 1, spd t ≤ Mspd) :
    let Stot : ℝ := ∫ t in Icc (0 : ℝ) 1, spd t
    1 ≤ Stot ∧ ∃ τ : ℝ → ℝ,
      τ 0 = 0 ∧ τ 1 = 1 ∧ StrictMonoOn τ (Icc 0 1) ∧ ContinuousOn τ (Icc 0 1) ∧
      MapsTo τ (Icc 0 1) (Icc 0 1) ∧
      ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ ≤ u₂ →
        (∫ t in Icc (τ u₁) (τ u₂), spd t) = Stot * (u₂ - u₁) := by
  intro Stot
  have hM_pos : 0 < Mspd := lt_of_lt_of_le zero_lt_one
    ((hge1 0 ⟨le_rfl, zero_le_one⟩).trans (hleM 0 ⟨le_rfl, zero_le_one⟩))
  have hdiff_int : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      (∫ t in Icc 0 b, spd t) - (∫ t in Icc 0 a, spd t) = ∫ t in Icc a b, spd t ∧
      b - a ≤ (∫ t in Icc a b, spd t) ∧
      (∫ t in Icc a b, spd t) ≤ Mspd * (b - a) := by
    intro a ha b hb hab
    have haed : AEDisjoint volume (Icc 0 a) (Icc a b) :=
      measure_mono_null (fun t ht => mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1)) (by simp)
    have hsplit : (∫ t in Icc 0 b, spd t) =
        (∫ t in Icc 0 a, spd t) + ∫ t in Icc a b, spd t := by
      rw [← Icc_union_Icc_eq_Icc ha.1 hab]
      exact MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet
        (hint.mono_set (Icc_subset_Icc le_rfl ha.2))
        (hint.mono_set (Icc_subset_Icc ha.1 hb.2))
    have hi_ab : IntegrableOn spd (Icc a b) := hint.mono_set (Icc_subset_Icc ha.1 hb.2)
    have hlo : b - a ≤ ∫ t in Icc a b, spd t := by
      have h1 : (∫ _ in Icc a b, (1 : ℝ)) ≤ ∫ t in Icc a b, spd t :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi_ab measurableSet_Icc
          fun t ht => hge1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul,
        mul_one] at h1
      exact h1
    have hhi : (∫ t in Icc a b, spd t) ≤ Mspd * (b - a) := by
      have h1 : (∫ t in Icc a b, spd t) ≤ ∫ _ in Icc a b, Mspd :=
        setIntegral_mono_on hi_ab (integrableOn_const (by simp)) measurableSet_Icc
          fun t ht => hleM t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul,
        mul_comm] at h1
      exact h1
    exact ⟨by linarith, hlo, hhi⟩
  have hS_ge1 : 1 ≤ Stot := by
    have h := (hdiff_int 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one).2.1
    simpa [Stot] using h
  have hS_pos : 0 < Stot := lt_of_lt_of_le zero_lt_one hS_ge1
  refine ⟨hS_ge1, ?_⟩
  let σ : ℝ → ℝ := fun s => Stot⁻¹ * ∫ t in Icc 0 s, spd t
  have hσ0 : σ 0 = 0 := by
    dsimp [σ]; rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
  have hσ1 : σ 1 = 1 := by dsimp [σ, Stot]; exact inv_mul_cancel₀ (ne_of_gt hS_pos)
  have hσ_mono : StrictMonoOn σ (Icc 0 1) := fun a ha b hb hab => by
    rcases hdiff_int a ha b hb (le_of_lt hab) with ⟨heq, hlo, _⟩
    have hdiff : σ b - σ a = Stot⁻¹ * ∫ t in Icc a b, spd t := by
      dsimp [σ]; rw [← mul_sub, heq]
    have hpos : 0 < σ b - σ a := by
      rw [hdiff]; exact mul_pos (inv_pos.mpr hS_pos) (lt_of_lt_of_le (sub_pos.mpr hab) hlo)
    linarith
  have hσ_cont : ContinuousOn σ (Icc 0 1) := by
    refine Metric.continuousOn_iff.mpr fun a ha ε hε => ?_
    refine ⟨ε * Stot / Mspd, by positivity, fun b hb hba => ?_⟩
    have habs : |σ b - σ a| ≤ Stot⁻¹ * (Mspd * |b - a|) := by
      rcases le_total a b with hle | hle
      · rcases hdiff_int a ha b hb hle with ⟨heq, hlo, hhi⟩
        have hd : σ b - σ a = Stot⁻¹ * ∫ t in Icc a b, spd t := by
          dsimp [σ]; rw [← mul_sub, heq]
        have hnn : 0 ≤ σ b - σ a := by
          rw [hd]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos))
            ((sub_nonneg.mpr hle).trans hlo)
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle), hd]
        exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt hS_pos))
      · rcases hdiff_int b hb a ha hle with ⟨heq, hlo, hhi⟩
        have hd : σ a - σ b = Stot⁻¹ * ∫ t in Icc b a, spd t := by
          dsimp [σ]; rw [← mul_sub, heq]
        have hnn : 0 ≤ σ a - σ b := by
          rw [hd]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos))
            ((sub_nonneg.mpr hle).trans hlo)
        rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), hd]
        exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt hS_pos))
    rw [Real.dist_eq] at hba ⊢
    have hlt : Stot⁻¹ * (Mspd * |b - a|) < Stot⁻¹ * (Mspd * (ε * Stot / Mspd)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hba hM_pos) (inv_pos.mpr hS_pos)
    have hEq : Stot⁻¹ * (Mspd * (ε * Stot / Mspd)) = ε := by field_simp
    rw [hEq] at hlt
    exact lt_of_le_of_lt habs hlt
  have hsurj : ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, σ s = u := fun u hu =>
    intermediate_value_Icc zero_le_one hσ_cont (by rwa [hσ0, hσ1])
  let τ : ℝ → ℝ := fun u =>
    @dite ℝ (u ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hu => Classical.choose (hsurj u hu)) (fun _ => u)
  have hτ_spec : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 ∧ σ (τ u) = u := fun u hu => by
    have h : τ u = Classical.choose (hsurj u hu) := dif_pos hu
    rw [h]; exact Classical.choose_spec (hsurj u hu)
  have hτ0 : τ 0 = 0 := hσ_mono.injOn (hτ_spec 0 ⟨le_rfl, zero_le_one⟩).1
    ⟨le_rfl, zero_le_one⟩ ((hτ_spec 0 ⟨le_rfl, zero_le_one⟩).2.trans hσ0.symm)
  have hτ1 : τ 1 = 1 := hσ_mono.injOn (hτ_spec 1 ⟨zero_le_one, le_rfl⟩).1
    ⟨zero_le_one, le_rfl⟩ ((hτ_spec 1 ⟨zero_le_one, le_rfl⟩).2.trans hσ1.symm)
  have hτ_mono : StrictMonoOn τ (Icc 0 1) := fun u₁ hu₁ u₂ hu₂ hlt => by
    by_contra hge
    have hle : σ (τ u₂) ≤ σ (τ u₁) :=
      hσ_mono.monotoneOn (hτ_spec u₂ hu₂).1 (hτ_spec u₁ hu₁).1 (not_lt.mp hge)
    rw [(hτ_spec u₁ hu₁).2, (hτ_spec u₂ hu₂).2] at hle
    linarith
  have hτ_cont : ContinuousOn τ (Icc 0 1) := by
    refine Metric.continuousOn_iff.mpr fun u hu ε hε => ?_
    have hs := (hτ_spec u hu).1
    have hlo_ex : ∃ δ₁ > 0, ∀ v ∈ Icc (0 : ℝ) 1, u - δ₁ < v → τ u - ε < τ v := by
      rcases eq_or_lt_of_le hs.1 with heq | hpos
      · exact ⟨1, zero_lt_one, fun v hv _ => by linarith [(hτ_spec v hv).1.1, heq]⟩
      · let a' : ℝ := max 0 (τ u - ε / 2)
        have ha'_mem : a' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,
          max_le zero_le_one (by linarith [hs.2])⟩
        have ha'_lt : a' < τ u := max_lt hpos (by linarith)
        have hσ_lt : σ a' < u := (hτ_spec u hu).2 ▸ hσ_mono ha'_mem hs ha'_lt
        refine ⟨u - σ a', sub_pos.mpr hσ_lt, fun v hv hgt => ?_⟩
        have hlt_σ : σ a' < σ (τ v) := by rw [(hτ_spec v hv).2]; linarith
        have ha'_lt_v : a' < τ v := not_le.mp fun hle =>
          not_le.mpr hlt_σ (hσ_mono.monotoneOn (hτ_spec v hv).1 ha'_mem hle)
        have : τ u - ε / 2 ≤ a' := le_max_right _ _
        linarith
    have hhi_ex : ∃ δ₂ > 0, ∀ v ∈ Icc (0 : ℝ) 1, v < u + δ₂ → τ v < τ u + ε := by
      rcases eq_or_lt_of_le hs.2 with heq | hlt1
      · exact ⟨1, zero_lt_one, fun v hv _ => by linarith [(hτ_spec v hv).1.2, heq]⟩
      · let b' : ℝ := min 1 (τ u + ε / 2)
        have hb'_mem : b' ∈ Icc (0 : ℝ) 1 :=
          ⟨le_min zero_le_one (by linarith [hs.1]), min_le_left _ _⟩
        have hb'_gt : τ u < b' := lt_min hlt1 (by linarith)
        have hσ_gt : u < σ b' := (hτ_spec u hu).2 ▸ hσ_mono hs hb'_mem hb'_gt
        refine ⟨σ b' - u, sub_pos.mpr hσ_gt, fun v hv hlt' => ?_⟩
        have hlt_σ : σ (τ v) < σ b' := by rw [(hτ_spec v hv).2]; linarith
        have hv_lt_b' : τ v < b' := not_le.mp fun hle =>
          not_le.mpr hlt_σ (hσ_mono.monotoneOn hb'_mem (hτ_spec v hv).1 hle)
        have : b' ≤ τ u + ε / 2 := min_le_right _ _
        linarith
    rcases hlo_ex with ⟨δ₁, hδ₁, hlo⟩
    rcases hhi_ex with ⟨δ₂, hδ₂, hhi⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hvu => ?_⟩
    rw [Real.dist_eq, abs_lt] at hvu ⊢
    exact ⟨by linarith [hlo v hv (by linarith [min_le_left δ₁ δ₂])],
      by linarith [hhi v hv (by linarith [min_le_right δ₁ δ₂])]⟩
  refine ⟨τ, hτ0, hτ1, hτ_mono, hτ_cont, fun u hu => (hτ_spec u hu).1,
    fun u₁ hu₁ u₂ hu₂ hle => ?_⟩
  have h1 := hτ_spec u₁ hu₁; have h2 := hτ_spec u₂ hu₂
  have hτ_le : τ u₁ ≤ τ u₂ := hτ_mono.monotoneOn hu₁ hu₂ hle
  have heq := (hdiff_int (τ u₁) h1.1 (τ u₂) h2.1 hτ_le).1
  have hσ_diff : σ (τ u₂) - σ (τ u₁) = Stot⁻¹ * ∫ t in Icc (τ u₁) (τ u₂), spd t := by
    dsimp [σ]; rw [← mul_sub, heq]
  rw [h1.2, h2.2] at hσ_diff
  have := congr_arg (Stot * ·) hσ_diff
  change Stot * (u₂ - u₁) = Stot * (Stot⁻¹ * _) at this
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hS_pos), one_mul] at this
  exact this.symm

lemma compact_sep_of_injOn {M E : Type*} [TopologicalSpace M] [MetricSpace E]
    {K A U : Set M} {Ψ : M → E} (hKc : IsCompact K) (hAc : IsCompact A) (hAK : A ⊆ K)
    (hUo : IsOpen U) (hAU : A ⊆ U) (hΨc : Continuous Ψ) (hΨi : InjOn Ψ K) :
    ∃ ε > 0, ∀ a ∈ A, ∀ w ∈ K, dist (Ψ w) (Ψ a) < ε → w ∈ U := by
  let D : Set M := K \ U
  have hDc : IsCompact D := hKc.diff hUo
  by_cases hA : A.Nonempty
  · by_cases hD : D.Nonempty
    · have hprod : IsCompact (A ×ˢ D) := hAc.prod hDc
      have hdc : ContinuousOn (fun q : M × M => dist (Ψ q.2) (Ψ q.1)) (A ×ˢ D) :=
        ((hΨc.comp continuous_snd).dist (hΨc.comp continuous_fst)).continuousOn
      rcases hprod.exists_isMinOn (hA.prod hD) hdc with ⟨qm, hqm, hmin⟩
      have hpos_d : 0 < dist (Ψ qm.2) (Ψ qm.1) := dist_pos.mpr fun hEq =>
        hqm.2.2 (hΨi hqm.2.1 (hAK hqm.1) hEq ▸ hAU hqm.1)
      refine ⟨dist (Ψ qm.2) (Ψ qm.1), hpos_d, fun a ha w hw hlt => ?_⟩
      by_contra hnot
      exact not_le.mpr hlt (hmin (show (a, w) ∈ A ×ˢ D from ⟨ha, hw, hnot⟩))
    · exact ⟨1, zero_lt_one, fun _ _ w hw _ => Classical.not_not.mp fun hnot => hD ⟨w, hw, hnot⟩⟩
  · exact ⟨1, zero_lt_one, fun a ha _ _ _ => (hA ⟨a, ha⟩).elim⟩

lemma diamond_maximizing_sequence {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    {S : SpacetimeWithTimelikeBoundary n M} (hgh : IsGloballyHyperbolic S)
    {p q₁ q₂ : M}
    (hpos : ∃ c₀ : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c₀ ∧ c₀ 0 = p ∧ c₀ 1 = q₁ ∧
      0 < lorentzianLength S 0 1 c₀)
    (hq₂ : q₂ ∈ causalPast S q₁) :
    ∃ (Lmax : ℝ) (ck : ℕ → ℝ → M) (τk : ℕ → ℝ → ℝ) (α : ℝ → M) (Φ : ℝ → ℝ),
      0 < Lmax ∧ timeSeparation S p q₁ = ENNReal.ofReal Lmax ∧
      (∀ k : ℕ, IsPiecewiseSmoothPastCausal S 0 1 (ck k) ∧ ck k 0 = p ∧ ck k 1 = q₁) ∧
      (∀ k : ℕ, τk k 0 = 0 ∧ τk k 1 = 1 ∧ StrictMonoOn (τk k) (Icc 0 1) ∧
        ContinuousOn (τk k) (Icc 0 1) ∧ MapsTo (τk k) (Icc 0 1) (Icc 0 1)) ∧
      ContinuousOn α (Icc 0 1) ∧ α 0 = p ∧ α 1 = q₁ ∧
      ContinuousOn Φ (Icc 0 1) ∧ MonotoneOn Φ (Icc 0 1) ∧ Φ 0 = 0 ∧ Φ 1 = Lmax ∧
      (∀ (a b : ℝ) (U : Set M), 0 ≤ a → a ≤ b → b ≤ 1 → IsOpen U →
        (∀ u ∈ Icc a b, α u ∈ U) →
        ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ Icc a b, ck k (τk k u) ∈ U) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ Icc (0 : ℝ) 1,
        |lorentzianLength S 0 (τk k u) (ck k) - Φ u| < ε) ∧
      (∀ (e : BoundaryChart n M), e ∈ S.atlas → ∀ (z : Vec n) (R : ℝ),
        Metric.closedBall z R ∩ HalfSpace n ⊆ e.target →
        ∃ Le > 0, ∀ (k : ℕ) (u₁ u₂ : ℝ), 0 ≤ u₁ → u₁ < u₂ → u₂ ≤ 1 →
          (∀ t ∈ Icc (τk k u₁) (τk k u₂),
            ck k t ∈ e.source ∧ e.toFun (ck k t) ∈ Metric.closedBall z R ∩ HalfSpace n) →
          (∫ t in Icc (τk k u₁) (τk k u₂),
            ‖derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t‖) ≤
            Le * (u₂ - u₁)) := by
  let K : Set M := causalPast S p ∩ causalFuture S q₂
  have hK_comp : IsCompact K := hgh.2 p q₂
  have hq₁_fut : q₁ ∈ causalFuture S q₂ := (mem_causalFuture_iff_mem_causalPast S q₂ q₁).mpr hq₂
  have hcurve_in_K : ∀ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c →
      c 0 = p → c 1 = q₁ → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ K := fun c hc h0 h1 =>
    pastCausal_trans_diamond hc (h0.symm ▸ Or.inl rfl) (h1.symm ▸ hq₁_fut)
  have hloc : ∀ x : M, ∃ (e : BoundaryChart n M) (B : LocalBoxData n) (r₀ : ℝ) (V : Set M),
      e ∈ S.atlas ∧ x ∈ e.source ∧ B.g = S.metric e ∧ B.T = S.timeOrient e ∧
      B.z = e.toFun x ∧ B.r ≤ B.κ / (4 * B.Cg) ∧
      Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n ⊆ e.target ∧
      0 < r₀ ∧ 2 * r₀ ≤ B.r ∧
      (∀ w ∈ e.source, ‖e.toFun w - B.z‖ ≤ 2 * r₀ → w ∈ V) ∧
      (∀ (a b : ℝ) (c : ℝ → M), IsPiecewiseSmoothPastCausal S a b c →
        c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b,
          c t ∈ e.source ∧ e.toFun (c t) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n) := by
    intro x
    rcases S.cover x with ⟨e, he, hxe⟩
    rcases exists_localBoxData S he hxe with ⟨B, hBg, hBT, hBz, hBr, hBsub⟩
    let U : Set M := e.source ∩ e.toFun ⁻¹' Metric.ball B.z (2 * B.r)
    have hU_open : IsOpen U :=
      e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
    have hxU : x ∈ U := ⟨hxe, by
      rw [mem_preimage, ← hBz]; exact Metric.mem_ball_self (by linarith [B.hr])⟩
    rcases hgh.1 x U (hU_open.mem_nhds hxU) with ⟨V, hV, _, hVsc⟩
    have hzt : B.z ∈ e.target := hBz ▸ e.mapsTo hxe
    have hinv_z : e.invFun B.z = x := by rw [hBz, e.left_inv x hxe]
    have hpre : e.invFun ⁻¹' V ∈ nhdsWithin B.z e.target :=
      (e.continuousOn_invFun B.z hzt).preimage_mem_nhdsWithin (hinv_z.symm ▸ hV)
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδsub⟩
    let r₀ : ℝ := min (B.r / 2) (δ / 3)
    have hr₀ : 0 < r₀ := lt_min (half_pos B.hr) (by linarith)
    have h2r₀ : 2 * r₀ ≤ B.r := by have : r₀ ≤ B.r / 2 := min_le_left _ _; linarith
    refine ⟨e, B, r₀, V, he, hxe, hBg, hBT, hBz, hBr, hBsub, hr₀, h2r₀,
      fun w hws hle => ?_, fun a b c hc hca hcb t ht => ?_⟩
    · have hball : e.toFun w ∈ Metric.ball B.z δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : r₀ ≤ δ / 3 := min_le_right _ _
        linarith
      have hm : e.invFun (e.toFun w) ∈ V := hδsub ⟨hball, e.mapsTo hws⟩
      rwa [e.left_inv w hws] at hm
    · have htU := hVsc a b c hc hca hcb t ht
      exact ⟨htU.1, Metric.ball_subset_closedBall htU.2, e.target_subset (e.mapsTo htU.1)⟩
  choose ec Bc r₀c Vc hec hxec hBgc hBTc hBzc hBrc hBsubc hr₀c h2r₀c hVc_in hVc_sc using hloc
  let Wc : M → Set M := fun x => (ec x).source ∩ (ec x).toFun ⁻¹' Metric.ball (Bc x).z (r₀c x)
  have hWc_open : ∀ x : M, IsOpen (Wc x) := fun x =>
    (ec x).continuousOn_toFun.isOpen_inter_preimage (ec x).isOpen_source Metric.isOpen_ball
  have hWc_self : ∀ x : M, x ∈ Wc x := fun x =>
    ⟨hxec x, by rw [mem_preimage, ← hBzc x]; exact Metric.mem_ball_self (hr₀c x)⟩
  rcases hK_comp.elim_finite_subcover Wc hWc_open (fun x _ => mem_iUnion.mpr ⟨x, hWc_self x⟩)
    with ⟨Fcov, hFcov⟩
  classical
  let R₁ : M → ℝ := fun x => 3 * r₀c x / 2
  have hR₁_pos : ∀ x : M, 0 < R₁ x := fun x => by dsimp [R₁]; linarith [hr₀c x]
  have hsub_2r₀ : ∀ x : M,
      Metric.closedBall (Bc x).z (2 * r₀c x) ∩ HalfSpace n ⊆ (ec x).target := fun x y hy =>
    hBsubc x ⟨Metric.closedBall_subset_closedBall
      (by linarith [h2r₀c x, (Bc x).hr]) hy.1, hy.2⟩
  have hsub_R₁ : ∀ x : M,
      Metric.closedBall (Bc x).z (R₁ x) ∩ HalfSpace n ⊆ (ec x).target := fun x y hy =>
    hsub_2r₀ x ⟨Metric.closedBall_subset_closedBall (by dsimp [R₁]; linarith [hr₀c x]) hy.1, hy.2⟩
  let φhat : M → Vec n → ℝ := fun x y => max 0 (1 - ‖y - (Bc x).z‖ / R₁ x)
  let φvec : M → Vec n → Vec n := fun x y => φhat x y • (y - (Bc x).z)
  let φwt : M → Vec n → ℝ := fun x y =>
    max 0 (min 1 (4 - 2 * ‖y - (Bc x).z‖ / r₀c x))
  let hat : M → M → ℝ := fun x w =>
    @ite ℝ (w ∈ (ec x).source) (Classical.propDecidable _) (φhat x ((ec x).toFun w)) 0
  let vhat : M → M → Vec n := fun x w =>
    @ite (Vec n) (w ∈ (ec x).source) (Classical.propDecidable _) (φvec x ((ec x).toFun w)) 0
  let wt : M → M → ℝ := fun x w =>
    @ite ℝ (w ∈ (ec x).source) (Classical.propDecidable _) (φwt x ((ec x).toFun w)) 0
  have hhat_props : ∀ x : M, Continuous (hat x) ∧
      (∀ w ∈ (ec x).source, hat x w = φhat x ((ec x).toFun w)) ∧
      (∀ w : M, hat x w ≠ 0 → w ∈ (ec x).source ∧ ‖(ec x).toFun w - (Bc x).z‖ ≤ R₁ x) :=
    fun x => continuous_chart_cutoff (ec x) (Bc x).z (hsub_R₁ x) (φhat x)
      (continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).norm.div_const _)))
      (fun y hy => max_eq_left (by have := (one_lt_div (hR₁_pos x)).mpr hy; linarith))
  have hvhat_props : ∀ x : M, Continuous (vhat x) ∧
      (∀ w ∈ (ec x).source, vhat x w = φvec x ((ec x).toFun w)) ∧
      (∀ w : M, vhat x w ≠ 0 → w ∈ (ec x).source ∧ ‖(ec x).toFun w - (Bc x).z‖ ≤ R₁ x) :=
    fun x => continuous_chart_cutoff (ec x) (Bc x).z (hsub_R₁ x) (φvec x)
      ((continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).norm.div_const _))).smul
        (continuous_id.sub continuous_const))
      (fun y hy => by
        have h0 : φhat x y = 0 :=
          max_eq_left (by have := (one_lt_div (hR₁_pos x)).mpr hy; linarith)
        simp [φvec, h0])
  have hwt_props : ∀ x : M, Continuous (wt x) ∧
      (∀ w ∈ (ec x).source, wt x w = φwt x ((ec x).toFun w)) ∧
      (∀ w : M, wt x w ≠ 0 → w ∈ (ec x).source ∧ ‖(ec x).toFun w - (Bc x).z‖ ≤ 2 * r₀c x) :=
    fun x => continuous_chart_cutoff (ec x) (Bc x).z (hsub_2r₀ x) (φwt x)
      (continuous_const.max (continuous_const.min (continuous_const.sub
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _))))
      (fun y hy => max_eq_left (min_le_of_right_le (by
        have := (div_lt_div_iff_of_pos_right (hr₀c x)).mpr (show 2 * (2 * r₀c x) <
          2 * ‖y - (Bc x).z‖ by linarith)
        have hne : r₀c x ≠ 0 := ne_of_gt (hr₀c x)
        rw [show 2 * (2 * r₀c x) / r₀c x = 4 by field_simp; ring] at this
        linarith)))
  have hwt_bounds : ∀ x w : M, 0 ≤ wt x w ∧ wt x w ≤ 1 := fun x w => by
    by_cases hw : w ∈ (ec x).source
    · rw [(hwt_props x).2.1 w hw]; dsimp [φwt]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · have : wt x w = 0 := if_neg hw; rw [this]; exact ⟨le_rfl, zero_le_one⟩
  have hwt_eq1 : ∀ x w : M, w ∈ (ec x).source → ‖(ec x).toFun w - (Bc x).z‖ ≤ R₁ x →
      wt x w = 1 := fun x w hw hle => by
    rw [(hwt_props x).2.1 w hw]; dsimp [φwt]
    have hge1 : 1 ≤ 4 - 2 * ‖(ec x).toFun w - (Bc x).z‖ / r₀c x := by
      have h1 : 2 * ‖(ec x).toFun w - (Bc x).z‖ ≤ 3 * r₀c x := by dsimp [R₁] at hle; linarith
      have h2 : 2 * ‖(ec x).toFun w - (Bc x).z‖ / r₀c x ≤ 3 :=
        (div_le_iff₀ (hr₀c x)).mpr h1
      linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  let spd_i : M → (ℝ → M) → ℝ → ℝ := fun x c t =>
    wt x (c t) * ‖derivWithin ((ec x).toFun ∘ c) (Icc 0 1) t‖
  let spd : (ℝ → M) → ℝ → ℝ := fun c t => 1 + ∑ x ∈ Fcov, spd_i x c t
  let C₀ : ℝ := 1 + ∑ x ∈ Fcov, 8 * (Bc x).Mg * (Bc x).r / (Bc x).κ
  have hC₀_pos : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => by
      have := (Bc x).hMg; have := (Bc x).hr; have := (Bc x).hκ; positivity)
  have hspd_i_piece : ∀ (x : M) {c : ℝ → M} {a₁ b₁ : ℝ},
      0 ≤ a₁ → b₁ ≤ 1 → IsSmoothCurveOn S a₁ b₁ c →
      ∃ Mi ≥ 0, IntegrableOn (spd_i x c) (Icc a₁ b₁) ∧
        ∀ t ∈ Ioo a₁ b₁, spd_i x c t ≤ Mi := by
    intro x c a₁ b₁ ha₁ hb₁ hs
    let g : ℝ → ℝ := fun t => wt x (c t) * ‖derivWithin ((ec x).toFun ∘ c) (Icc a₁ b₁) t‖
    have hg_cont : ContinuousOn g (Icc a₁ b₁) := by
      intro t ht
      by_cases hct : c t ∈ (ec x).source
      · have hW : Icc a₁ b₁ ∩ c ⁻¹' (ec x).source ∈ nhdsWithin t (Icc a₁ b₁) :=
          inter_mem self_mem_nhdsWithin
            ((hs.2.1 t ht).preimage_mem_nhdsWithin ((ec x).isOpen_source.mem_nhds hct))
        have hgc : ContinuousOn g (Icc a₁ b₁ ∩ c ⁻¹' (ec x).source) :=
          (((hwt_props x).1.comp_continuousOn hs.2.1).mono inter_subset_left).mul
            (continuous_norm.comp_continuousOn
              (continuousOn_derivWithin_smooth_piece S hs (hec x)))
        exact (hgc t ⟨ht, hct⟩).mono_of_mem_nhdsWithin hW
      · let C : Set M := (ec x).invFun ''
          (Metric.closedBall (Bc x).z (2 * r₀c x) ∩ HalfSpace n)
        have hC_cl : IsClosed C :=
          ((isCompact_closedBall_inter_halfSpace n (Bc x).z (2 * r₀c x)).image_of_continuousOn
            ((ec x).continuousOn_invFun.mono (hsub_2r₀ x))).isClosed
        have hctC : c t ∈ Cᶜ := fun ⟨y, hy, hyw⟩ => hct (hyw ▸ (ec x).inv_mapsTo (hsub_2r₀ x hy))
        have hW : Icc a₁ b₁ ∩ c ⁻¹' Cᶜ ∈ nhdsWithin t (Icc a₁ b₁) :=
          inter_mem self_mem_nhdsWithin
            ((hs.2.1 t ht).preimage_mem_nhdsWithin (hC_cl.isOpen_compl.mem_nhds hctC))
        have h0 : ∀ s ∈ Icc a₁ b₁ ∩ c ⁻¹' Cᶜ, g s = 0 := fun s hs' => by
          have hw0 : wt x (c s) = 0 := by
            by_contra hne
            rcases (hwt_props x).2.2 (c s) hne with ⟨hcs, hle⟩
            exact hs'.2 ⟨(ec x).toFun (c s),
              ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
                (ec x).target_subset ((ec x).mapsTo hcs)⟩,
              (ec x).left_inv (c s) hcs⟩
          simp [g, hw0]
        exact ((continuousOn_const.congr h0) t ⟨ht, hctC⟩).mono_of_mem_nhdsWithin hW
    rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_of_lt hs.1)) hg_cont with
      ⟨tm, htm, hmax⟩
    have hgm_nn : 0 ≤ g tm := mul_nonneg (hwt_bounds x (c tm)).1 (norm_nonneg _)
    have hae : spd_i x c =ᵐ[volume.restrict (Icc a₁ b₁)] g :=
      (derivWithin_ae_eq_on_sub (ec x) c ha₁ hb₁).mono fun t ht =>
        congr_arg (fun v => wt x (c t) * ‖v‖) ht
    refine ⟨g tm, hgm_nn, hg_cont.integrableOn_Icc.congr hae.symm, fun t ht => ?_⟩
    have hdeq : derivWithin ((ec x).toFun ∘ c) (Icc 0 1) t =
        derivWithin ((ec x).toFun ∘ c) (Icc a₁ b₁) t := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha₁ ht.1)
          (lt_of_lt_of_le ht.2 hb₁)),
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    dsimp [spd_i]; rw [hdeq]; exact hmax ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hspd_props : ∀ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c →
      (∀ x : M, IntegrableOn (spd_i x c) (Icc 0 1) ∧
        (∫ t in Icc (0 : ℝ) 1, spd_i x c t) ≤ 8 * (Bc x).Mg * (Bc x).r / (Bc x).κ) ∧
      IntegrableOn (spd c) (Icc 0 1) ∧
      (∫ t in Icc (0 : ℝ) 1, spd c t) ≤ C₀ ∧
      ∃ Mspd : ℝ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), spd c t ≤ Mspd := by
    intro c hc
    have hi_all : ∀ x : M, IntegrableOn (spd_i x c) (Icc 0 1) ∧
        ∃ Mi ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), spd_i x c t ≤ Mi := fun x => by
      rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
      have hp := fun j : Fin (k + 1) => hspd_i_piece x
        (hp0 ▸ hpm.monotone (Fin.zero_le j.castSucc))
        (hpl ▸ hpm.monotone (Fin.le_last j.succ)) (hseg j).1
      choose Mj hMj_nn hMj_int hMj_le using hp
      refine ⟨(piecewise_integral_split hp0 hpl hpm hMj_int).1,
        ∑ j : Fin (k + 1), Mj j, Finset.sum_nonneg fun j _ => hMj_nn j, ?_⟩
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      let Bset : Set ℝ := range pts
      have hB_null : volume Bset = 0 := (Set.finite_range pts).measure_zero volume
      refine measure_mono_null (fun t ht => ?_) hB_null
      replace ht : t ∈ Icc _ _ ∧ ¬ _ := Classical.not_imp.mp ht
      by_contra hnot
      have hex : ∃ j : Fin (k + 1), t ≤ pts j.succ :=
        ⟨⟨k, Nat.lt_succ_self k⟩, by
          have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.ext rfl
          rw [this, hpl]; exact ht.1.2⟩
      let S' := Finset.univ.filter fun j : Fin (k + 1) => t ≤ pts j.succ
      let j := Finset.min' S'
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hj2 : t < pts j.succ := lt_of_le_of_ne
        (Finset.mem_filter.mp (Finset.min'_mem S' _)).2 (fun he => hnot ⟨j.succ, he.symm⟩)
      have hj1 : pts j.castSucc < t := by
        refine lt_of_le_of_ne ?_ (fun he => hnot ⟨j.castSucc, he⟩)
        by_cases hj0 : j.1 = 0
        · have : j.castSucc = 0 := Fin.ext hj0; rw [this, hp0]; exact ht.1.1
        · let jp : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
          have hltj : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
          have hgt : pts jp.succ < t := not_le.mp fun hle =>
            not_le.mpr hltj (Finset.min'_le S' jp (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩))
          have heq : jp.succ = j.castSucc := Fin.ext (by dsimp [jp]; omega)
          rw [heq] at hgt; exact le_of_lt hgt
      exact ht.2 ((hMj_le j t ⟨hj1, hj2⟩).trans
        (Finset.single_le_sum (fun i _ => hMj_nn i) (Finset.mem_univ j)))
    have hbox_i : ∀ x : M,
        (∫ t in Icc (0 : ℝ) 1, spd_i x c t) ≤ 8 * (Bc x).Mg * (Bc x).r / (Bc x).κ := fun x => by
      have hbd_nn : 0 ≤ 8 * (Bc x).Mg * (Bc x).r / (Bc x).κ := by
        have := (Bc x).hMg; have := (Bc x).hr; have := (Bc x).hκ; positivity
      let Sw : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | wt x (c t) ≠ 0 }
      by_cases hne : Sw.Nonempty
      · let aw : ℝ := sInf Sw; let bw : ℝ := sSup Sw
        have hbdd_lo : BddBelow Sw := ⟨0, fun _ h => h.1.1⟩
        have hbdd_hi : BddAbove Sw := ⟨1, fun _ h => h.1.2⟩
        have haw_mem : aw ∈ Icc (0 : ℝ) 1 :=
          ⟨le_csInf hne fun _ h => h.1.1, (csInf_le hbdd_lo hne.some_mem).trans hne.some_mem.1.2⟩
        have hbw_mem : bw ∈ Icc (0 : ℝ) 1 :=
          ⟨hne.some_mem.1.1.trans (le_csSup hbdd_hi hne.some_mem), csSup_le hne fun _ h => h.1.2⟩
        have haw_le_bw : aw ≤ bw :=
          (csInf_le hbdd_lo hne.some_mem).trans (le_csSup hbdd_hi hne.some_mem)
        let Cw : Set M := (ec x).invFun ''
          (Metric.closedBall (Bc x).z (2 * r₀c x) ∩ HalfSpace n)
        have hCw_cl : IsClosed Cw :=
          ((isCompact_closedBall_inter_halfSpace n (Bc x).z (2 * r₀c x)).image_of_continuousOn
            ((ec x).continuousOn_invFun.mono (hsub_2r₀ x))).isClosed
        have hSw_Cw : ∀ t ∈ Sw, c t ∈ Cw := fun t ht => by
          rcases (hwt_props x).2.2 (c t) ht.2 with ⟨hcs, hle⟩
          exact ⟨(ec x).toFun (c t),
            ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
              (ec x).target_subset ((ec x).mapsTo hcs)⟩,
            (ec x).left_inv (c t) hcs⟩
        have hCw_V : ∀ w ∈ Cw, w ∈ Vc x := by
          rintro _ ⟨y, hy, rfl⟩
          refine hVc_in x ((ec x).invFun y) ((ec x).inv_mapsTo (hsub_2r₀ x hy)) ?_
          rw [(ec x).right_inv y (hsub_2r₀ x hy)]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1
        have hcc := pastCausal_continuousOn hc
        have haw_V : c aw ∈ Vc x := by
          apply hCw_V; by_contra hnot
          have hpre := (hcc aw haw_mem).preimage_mem_nhdsWithin (hCw_cl.isOpen_compl.mem_nhds hnot)
          rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
          rcases Real.lt_sInf_add_pos hne hδ with ⟨t, ht, htlt⟩
          exact hδs ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
            ⟨by linarith [csInf_le hbdd_lo ht], by linarith⟩, ht.1⟩ (hSw_Cw t ht)
        have hbw_V : c bw ∈ Vc x := by
          apply hCw_V; by_contra hnot
          have hpre := (hcc bw hbw_mem).preimage_mem_nhdsWithin (hCw_cl.isOpen_compl.mem_nhds hnot)
          rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
          rcases Real.add_neg_lt_sSup hne (neg_lt_zero.mpr hδ) with ⟨t, ht, htgt⟩
          exact hδs ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
            ⟨by linarith, by linarith [le_csSup hbdd_hi ht]⟩, ht.1⟩ (hSw_Cw t ht)
        have heq_int : (∫ t in Icc (0 : ℝ) 1, spd_i x c t) =
            ∫ t in Icc aw bw, spd_i x c t := by
          have h1 : (∫ t in Icc (0 : ℝ) 1, spd_i x c t) =
              (∫ t in Icc aw bw, spd_i x c t) +
                ∫ t in Icc (0 : ℝ) 1 \ Icc aw bw, spd_i x c t := by
            rw [← setIntegral_union disjoint_sdiff_self_right
              (measurableSet_Icc.diff measurableSet_Icc)
              ((hi_all x).1.mono_set (Icc_subset_Icc haw_mem.1 hbw_mem.2))
              ((hi_all x).1.mono_set sdiff_subset),
              union_sdiff_cancel (Icc_subset_Icc haw_mem.1 hbw_mem.2)]
          have h2 : (∫ t in Icc (0 : ℝ) 1 \ Icc aw bw, spd_i x c t) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
              have h0 : wt x (c t) = 0 := Classical.not_not.mp fun hnz =>
                ht.2 ⟨csInf_le hbdd_lo ⟨ht.1, hnz⟩, le_csSup hbdd_hi ⟨ht.1, hnz⟩⟩
              simp [spd_i, h0]
          rw [h1, h2, add_zero]
        rw [heq_int]
        rcases eq_or_lt_of_le haw_le_bw with heq | hlt
        · rw [heq, Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simpa using hbd_nn
        · have hrc := (pastCausal_restrict hc haw_mem.1 hlt hbw_mem.2).1
          have hmem_ab : ∀ t ∈ Icc aw bw, c t ∈ (ec x).source ∧
              (ec x).toFun (c t) ∈ Metric.closedBall (Bc x).z (2 * (Bc x).r) ∩ HalfSpace n :=
            hVc_sc x aw bw c hrc haw_V hbw_V
          have hzb : (Bc x).z ∈ HalfSpace n :=
            hBzc x ▸ (ec x).target_subset ((ec x).mapsTo (hxec x))
          have harc := (box_pastCausal_arclength S (hec x) (Bc x) (hBgc x) (hBTc x) hzb
            (hBrc x) hrc hmem_ab).2
          have hint_n := (pastCausal_chart_ftc_norm S hrc (hec x) fun t ht => (hmem_ab t ht).1).1
          have hae := derivWithin_ae_eq_on_sub (ec x) c haw_mem.1 hbw_mem.2
          have hle_int : (∫ t in Icc aw bw, spd_i x c t) ≤
              ∫ t in Icc aw bw, ‖derivWithin ((ec x).toFun ∘ c) (Icc aw bw) t‖ := by
            refine integral_mono_ae ((hi_all x).1.mono_set (Icc_subset_Icc haw_mem.1 hbw_mem.2))
              hint_n (hae.mono fun t ht => ?_)
            have hteq : derivWithin ((ec x).toFun ∘ c) (Icc 0 1) t =
                derivWithin ((ec x).toFun ∘ c) (Icc aw bw) t := ht
            dsimp [spd_i]; rw [hteq]
            exact mul_le_of_le_one_left (norm_nonneg _) (hwt_bounds x (c t)).2
          exact hle_int.trans harc
      · have h0 : ∀ t ∈ Icc (0 : ℝ) 1, spd_i x c t = 0 := fun t ht => by
          have hw0 : wt x (c t) = 0 := not_not.mp fun hnz => hne ⟨t, ht, hnz⟩
          simp [spd_i, hw0]
        rw [setIntegral_congr_fun measurableSet_Icc h0, integral_zero]; exact hbd_nn
    have hsum_int : IntegrableOn (fun t => ∑ x ∈ Fcov, spd_i x c t) (Icc 0 1) :=
      integrable_finsetSum Fcov fun x _ => (hi_all x).1
    have hspd_int : IntegrableOn (spd c) (Icc 0 1) :=
      (integrableOn_const (by simp)).add hsum_int
    have hspd_le : (∫ t in Icc (0 : ℝ) 1, spd c t) ≤ C₀ := by
      dsimp [spd]
      have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
        integrableOn_const (by simp)
      rw [integral_add hc1 hsum_int, MeasureTheory.setIntegral_const,
        Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul, mul_one,
        integral_finsetSum Fcov fun x _ => (hi_all x).1]
      rw [sub_zero]; exact add_le_add le_rfl (Finset.sum_le_sum fun x _ => hbox_i x)
    choose Mx hMx_nn hMx_ae using fun x => (hi_all x).2
    have hae_sum : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        spd c t ≤ 1 + ∑ x ∈ Fcov, Mx x := by
      have hall : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ x ∈ Fcov, spd_i x c t ≤ Mx x :=
        (Eventually.filter_mono le_rfl) (by
          rw [Filter.eventually_all_finset]; intro x _; exact hMx_ae x)
      exact hall.mono fun t ht => add_le_add le_rfl (Finset.sum_le_sum ht)
    exact ⟨fun x => ⟨(hi_all x).1, hbox_i x⟩, hspd_int, hspd_le,
      1 + ∑ x ∈ Fcov, Mx x, hae_sum⟩
  let M₀ : ℝ := 1 + ∑ x ∈ Fcov, Real.sqrt (Bc x).Mg
  have hM₀_pos : 0 < M₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hspeed_le_spd : ∀ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c →
      c 0 = p → c 1 = q₁ →
      lorentzianSpeed S c 0 1 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t => M₀ * spd c t := by
    intro c hc h0 h1
    have hK := hcurve_in_K c hc h0 h1
    rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hB_null : volume (range pts) = 0 := (Set.finite_range pts).measure_zero volume
    refine measure_mono_null (fun t ht => ?_) hB_null
    replace ht : t ∈ Icc _ _ ∧ ¬ _ := Classical.not_imp.mp ht
    by_contra hnot
    have hex : ∃ j : Fin (k + 1), t ≤ pts j.succ :=
      ⟨⟨k, Nat.lt_succ_self k⟩, by
        have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.ext rfl
        rw [this, hpl]; exact ht.1.2⟩
    let S' := Finset.univ.filter fun j : Fin (k + 1) => t ≤ pts j.succ
    let j := Finset.min' S'
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hj2 : t < pts j.succ := lt_of_le_of_ne
      (Finset.mem_filter.mp (Finset.min'_mem S' _)).2 (fun he => hnot ⟨j.succ, he.symm⟩)
    have hj1 : pts j.castSucc < t := by
      refine lt_of_le_of_ne ?_ (fun he => hnot ⟨j.castSucc, he⟩)
      by_cases hj0 : j.1 = 0
      · have : j.castSucc = 0 := Fin.ext hj0; rw [this, hp0]; exact ht.1.1
      · let jp : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
        have hltj : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
        have hgt : pts jp.succ < t := not_le.mp fun hle =>
          not_le.mpr hltj (Finset.min'_le S' jp (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩))
        have heq : jp.succ = j.castSucc := Fin.ext (by dsimp [jp]; omega)
        rw [heq] at hgt; exact le_of_lt hgt
    have hcov_t := hFcov (hK t ht.1)
    simp only [mem_iUnion] at hcov_t
    rcases hcov_t with ⟨x, hxF, hct_s, hct_b⟩
    have ha_j : 0 ≤ pts j.castSucc := hp0 ▸ hpm.monotone (Fin.zero_le _)
    have hb_j : pts j.succ ≤ 1 := hpl ▸ hpm.monotone (Fin.le_last _)
    have hsp_eq := lorentzianSpeed_eq_chart_on_piece S ha_j hb_j (hseg j).1 ⟨hj1, hj2⟩
      (hec x) hct_s
    have hdeq : derivWithin ((ec x).toFun ∘ c) (Icc (pts j.castSucc) (pts j.succ)) t =
        derivWithin ((ec x).toFun ∘ c) (Icc 0 1) t := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hj1 hj2),
        derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha_j hj1) (lt_of_lt_of_le hj2 hb_j))]
    have hdist_r₀ : ‖(ec x).toFun (c t) - (Bc x).z‖ < r₀c x := by
      simpa [Metric.mem_ball, dist_eq_norm] using hct_b
    have hct_K₂ : (ec x).toFun (c t) ∈
        Metric.closedBall (Bc x).z (2 * (Bc x).r) ∩ HalfSpace n :=
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [h2r₀c x, hr₀c x],
        (ec x).target_subset ((ec x).mapsTo hct_s)⟩
    let v := derivWithin ((ec x).toFun ∘ c) (Icc 0 1) t
    have hgb : -(S.metric (ec x) ((ec x).toFun (c t)) v v) ≤ (Bc x).Mg * ‖v‖ ^ 2 := by
      rw [← hBgc x]
      have := (abs_le.mp ((Bc x).hg_bound _ hct_K₂ v v)).1
      linarith [show (Bc x).Mg * ‖v‖ * ‖v‖ = (Bc x).Mg * ‖v‖ ^ 2 by ring]
    have hsq : lorentzianSpeed S c 0 1 t ≤ Real.sqrt (Bc x).Mg * ‖v‖ := by
      rw [hsp_eq, hdeq]
      refine (Real.sqrt_le_sqrt hgb).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (le_of_lt (Bc x).hMg), Real.sqrt_sq (norm_nonneg v)]
    have hw1 : wt x (c t) = 1 :=
      hwt_eq1 x (c t) hct_s (by have := hr₀c x; dsimp [R₁]; linarith)
    have hM_le : Real.sqrt (Bc x).Mg ≤ M₀ := by
      have : Real.sqrt (Bc x).Mg ≤ ∑ y ∈ Fcov, Real.sqrt (Bc y).Mg :=
        Finset.single_le_sum (f := fun y => Real.sqrt (Bc y).Mg)
          (fun y _ => Real.sqrt_nonneg _) hxF
      dsimp [M₀]; linarith
    have hv_le : ‖v‖ ≤ spd c t := by
      have : spd_i x c t ≤ ∑ y ∈ Fcov, spd_i y c t :=
        Finset.single_le_sum (f := fun y => spd_i y c t)
          (fun y _ => mul_nonneg (hwt_bounds y (c t)).1 (norm_nonneg _)) hxF
      have heq1 : spd_i x c t = ‖v‖ := by dsimp [spd_i, v]; rw [hw1, one_mul]
      dsimp [spd]; linarith
    exact ht.2 (hsq.trans (mul_le_mul hM_le hv_le (norm_nonneg v) (le_of_lt hM₀_pos)))
  let Lset : Set ℝ := { L | ∃ c : ℝ → M,
    IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q₁ ∧
      L = lorentzianLength S 0 1 c }
  have hL_ub : ∀ L ∈ Lset, L ≤ M₀ * C₀ := by
    rintro _ ⟨c, hc, h0, h1, rfl⟩
    rcases hc with ⟨k, pts, hp0, hpl, hpm, hseg⟩
    have hc' : IsPiecewiseSmoothPastCausal S 0 1 c := ⟨k, pts, hp0, hpl, hpm, hseg⟩
    have hint_sp := (integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).1
    rcases hspd_props c hc' with ⟨_, hspd_i, hspd_le, _⟩
    have h1' : lorentzianLength S 0 1 c ≤ ∫ t in Icc (0 : ℝ) 1, M₀ * spd c t :=
      integral_mono_ae hint_sp (hspd_i.const_mul M₀) (hspeed_le_spd c hc' h0 h1)
    rw [integral_const_mul] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_left hspd_le (le_of_lt hM₀_pos))
  have hL_bdd : BddAbove Lset := ⟨M₀ * C₀, hL_ub⟩
  rcases hpos with ⟨c₀, hc₀, hc₀0, hc₀1, hL₀_pos⟩
  have hL_ne : Lset.Nonempty := ⟨lorentzianLength S 0 1 c₀, c₀, hc₀, hc₀0, hc₀1, rfl⟩
  let Lmax : ℝ := sSup Lset
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hL₀_pos (le_csSup hL_bdd ⟨c₀, hc₀, hc₀0, hc₀1, rfl⟩)
  have hLmax_le : Lmax ≤ M₀ * C₀ := csSup_le hL_ne hL_ub
  have hts_eq : timeSeparation S p q₁ = ENNReal.ofReal Lmax := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨c, hc, h0, h1, rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_csSup hL_bdd ⟨c, hc, h0, h1, rfl⟩)
    · by_cases htop : timeSeparation S p q₁ = ⊤
      · rw [htop]; exact le_top
      · refine ENNReal.ofReal_le_of_le_toReal (csSup_le hL_ne ?_)
        rintro _ ⟨c, hc, h0, h1, rfl⟩
        have hle_ts : ENNReal.ofReal (lorentzianLength S 0 1 c) ≤ timeSeparation S p q₁ :=
          le_sSup ⟨c, hc, h0, h1, rfl⟩
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle_ts
  have hmax_seq : ∀ m : ℕ, ∃ cm : ℝ → M,
      IsPiecewiseSmoothPastCausal S 0 1 cm ∧ cm 0 = p ∧ cm 1 = q₁ ∧
      Lmax - 1 / ((m : ℝ) + 1) < lorentzianLength S 0 1 cm := fun m => by
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    rcases Real.add_neg_lt_sSup hL_ne (neg_lt_zero.mpr hm) with ⟨_, ⟨c, hc, h0, h1, rfl⟩, hgt⟩
    exact ⟨c, hc, h0, h1, by linarith⟩
  choose cm hcm hcm0 hcm1 hcm_len using hmax_seq
  have hτ_ex : ∀ m : ℕ, ∃ τ : ℝ → ℝ,
      τ 0 = 0 ∧ τ 1 = 1 ∧ StrictMonoOn τ (Icc 0 1) ∧ ContinuousOn τ (Icc 0 1) ∧
      MapsTo τ (Icc 0 1) (Icc 0 1) ∧
      ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ ≤ u₂ →
        (∫ t in Icc (τ u₁) (τ u₂), spd (cm m) t) ≤ C₀ * (u₂ - u₁) := fun m => by
    rcases hspd_props (cm m) (hcm m) with ⟨_, hsi, hsle, Mspd, hMae⟩
    let spdm : ℝ → ℝ := fun t => min (max 1 Mspd) (spd (cm m) t)
    have hge1_all : ∀ t : ℝ, 1 ≤ spd (cm m) t := fun t =>
      le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hwt_bounds x (cm m t)).1 (norm_nonneg _))
    have hae_eq : spdm =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] spd (cm m) :=
      hMae.mono fun t ht => min_eq_right (ht.trans (le_max_right 1 Mspd))
    have hspdm_int : IntegrableOn spdm (Icc 0 1) := hsi.congr hae_eq.symm
    have hspdm_ge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ spdm t := fun t _ =>
      le_min (le_max_left _ _) (hge1_all t)
    have hspdm_le : ∀ t ∈ Icc (0 : ℝ) 1, spdm t ≤ max 1 Mspd := fun _ _ => min_le_left _ _
    rcases (reparam_by_positive_speed hspdm_int hspdm_ge1 hspdm_le).2 with
      ⟨τ, h0, h1, hmo, hco, hmp, hint_eq⟩
    refine ⟨τ, h0, h1, hmo, hco, hmp, fun u₁ hu₁ u₂ hu₂ hle => ?_⟩
    have hsub : Icc (τ u₁) (τ u₂) ⊆ Icc 0 1 := Icc_subset_Icc (hmp hu₁).1 (hmp hu₂).2
    have heq_sub : (∫ t in Icc (τ u₁) (τ u₂), spd (cm m) t) =
        ∫ t in Icc (τ u₁) (τ u₂), spdm t :=
      integral_congr_ae (MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hae_eq.symm)
    have heq_tot : (∫ t in Icc (0 : ℝ) 1, spdm t) = ∫ t in Icc (0 : ℝ) 1, spd (cm m) t :=
      integral_congr_ae hae_eq
    rw [heq_sub, hint_eq u₁ hu₁ u₂ hu₂ hle, heq_tot]
    exact mul_le_mul_of_nonneg_right hsle (sub_nonneg.mpr hle)
  choose τm hτm0 hτm1 hτm_mono hτm_cont hτm_maps hτm_int using hτ_ex
  let Emb := Fcov → ℝ × Vec n
  let Ψ : M → Emb := fun w x => (hat x.1 w, vhat x.1 w)
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun x => (hhat_props x.1).1.prodMk (hvhat_props x.1).1
  have hΨ_inj : InjOn Ψ K := by
    intro w₁ hw₁ w₂ _ hEq
    have hcov1 := hFcov hw₁
    simp only [mem_iUnion] at hcov1
    rcases hcov1 with ⟨x, hxF, hw₁s, hw₁b⟩
    have hpair := congr_fun hEq ⟨x, hxF⟩
    have hh_eq : hat x w₁ = hat x w₂ := congr_arg Prod.fst hpair
    have hv_eq : vhat x w₁ = vhat x w₂ := congr_arg Prod.snd hpair
    have hh_pos : 0 < hat x w₁ := by
      rw [(hhat_props x).2.1 w₁ hw₁s]; dsimp [φhat]
      have hd : ‖(ec x).toFun w₁ - (Bc x).z‖ < r₀c x := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw₁b
      have hlt1 : ‖(ec x).toFun w₁ - (Bc x).z‖ / R₁ x < 1 :=
        (div_lt_one (hR₁_pos x)).mpr (by dsimp [R₁]; linarith [hr₀c x])
      exact lt_max_of_lt_right (by linarith)
    have hw₂s : w₂ ∈ (ec x).source :=
      ((hhat_props x).2.2 w₂ (ne_of_gt (hh_eq ▸ hh_pos))).1
    rw [(hvhat_props x).2.1 w₁ hw₁s, (hvhat_props x).2.1 w₂ hw₂s] at hv_eq
    dsimp [φvec] at hv_eq
    have hφ1 : φhat x ((ec x).toFun w₁) = hat x w₁ := ((hhat_props x).2.1 w₁ hw₁s).symm
    have hφ2 : φhat x ((ec x).toFun w₂) = hat x w₁ := by
      rw [hh_eq, (hhat_props x).2.1 w₂ hw₂s]
    rw [hφ1, hφ2] at hv_eq
    have hsub_eq := smul_right_injective (Vec n) (ne_of_gt hh_pos) hv_eq
    have hto_eq : (ec x).toFun w₁ = (ec x).toFun w₂ := sub_left_inj.mp hsub_eq
    rw [← (ec x).left_inv w₁ hw₁s, ← (ec x).left_inv w₂ hw₂s, hto_eq]
  have hΨ_norm : ∀ w : M, ‖Ψ w‖ ≤ 1 + ∑ x ∈ Fcov, R₁ x := fun w => by
    refine pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun x _ => le_of_lt (hR₁_pos x))) |>.mpr fun x => ?_
    refine max_le ?_ ?_
    · by_cases hw : w ∈ (ec x.1).source
      · simp only [Ψ]; rw [Real.norm_eq_abs, (hhat_props x.1).2.1 w hw]; dsimp [φhat]
        rw [abs_of_nonneg (le_max_left _ _)]
        have h1 : max 0 (1 - ‖(ec x.1).toFun w - (Bc x.1).z‖ / R₁ x.1) ≤ 1 :=
          max_le zero_le_one (by linarith [div_nonneg (norm_nonneg
            ((ec x.1).toFun w - (Bc x.1).z)) (le_of_lt (hR₁_pos x.1))])
        exact h1.trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun y _ => le_of_lt (hR₁_pos y)))
      · have : hat x.1 w = 0 := if_neg hw
        simp only [Ψ, this, norm_zero]
        exact add_nonneg zero_le_one (Finset.sum_nonneg fun y _ => le_of_lt (hR₁_pos y))
    · by_cases hnz : vhat x.1 w = 0
      · simp only [Ψ, hnz, norm_zero]
        exact add_nonneg zero_le_one (Finset.sum_nonneg fun y _ => le_of_lt (hR₁_pos y))
      · rcases (hvhat_props x.1).2.2 w hnz with ⟨hws, hle⟩
        simp only [Ψ]; rw [(hvhat_props x.1).2.1 w hws]; dsimp [φvec]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        have hdn : 0 ≤ ‖(ec x.1).toFun w - (Bc x.1).z‖ / R₁ x.1 :=
          div_nonneg (norm_nonneg _) (le_of_lt (hR₁_pos x.1))
        have h1 : φhat x.1 ((ec x.1).toFun w) ≤ 1 := max_le zero_le_one (by linarith)
        have h2 : R₁ x.1 ≤ ∑ y ∈ Fcov, R₁ y :=
          Finset.single_le_sum (fun y _ => le_of_lt (hR₁_pos y)) x.2
        linarith [mul_le_of_le_one_left (norm_nonneg ((ec x.1).toFun w - (Bc x.1).z)) h1]
  let Lhat : ℝ := 2 + ∑ x ∈ Fcov, (R₁ x)⁻¹
  have hLhat_pos : 0 < Lhat := add_pos_of_pos_of_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _ => inv_nonneg.mpr (le_of_lt (hR₁_pos x)))
  have hΨ_curve_lip : ∀ (c : ℝ → M), IsPiecewiseSmoothPastCausal S 0 1 c →
      ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ ≤ s₂ →
      ‖Ψ (c s₂) - Ψ (c s₁)‖ ≤ Lhat * ∫ t in Icc s₁ s₂, spd c t := by
    intro c hc s₁ hs₁ s₂ hs₂ hle
    have hspd_nn : 0 ≤ ∫ t in Icc s₁ s₂, spd c t :=
      setIntegral_nonneg measurableSet_Icc fun t _ =>
        add_nonneg zero_le_one (Finset.sum_nonneg fun y _ =>
          mul_nonneg (hwt_bounds y (c t)).1 (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hLhat_pos) hspd_nn)).mpr fun x => ?_
    have hseg_lip : ∀ a b : ℝ, s₁ ≤ a → a < b → b ≤ s₂ →
        (∀ t ∈ Ioo a b, 0 < hat x.1 (c t)) →
        ‖(hat x.1 (c b), vhat x.1 (c b)) - (hat x.1 (c a), vhat x.1 (c a))‖ ≤
          max ((R₁ x.1)⁻¹) 2 * ∫ t in Icc a b, spd_i x.1 c t := by
      intro a b hsa hab hbs hopen
      let C₁ : Set M := (ec x.1).invFun ''
        (Metric.closedBall (Bc x.1).z (R₁ x.1) ∩ HalfSpace n)
      have hC₁_cl : IsClosed C₁ :=
        ((isCompact_closedBall_inter_halfSpace n (Bc x.1).z (R₁ x.1)).image_of_continuousOn
          ((ec x.1).continuousOn_invFun.mono (hsub_R₁ x.1))).isClosed
      have hio_C₁ : ∀ t ∈ Ioo a b, c t ∈ C₁ := fun t ht => by
        rcases (hhat_props x.1).2.2 (c t) (ne_of_gt (hopen t ht)) with ⟨hcs, hle'⟩
        exact ⟨(ec x.1).toFun (c t),
          ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle',
            (ec x.1).target_subset ((ec x.1).mapsTo hcs)⟩,
          (ec x.1).left_inv (c t) hcs⟩
      have hcc := pastCausal_continuousOn hc
      have hicc_C₁ : ∀ t ∈ Icc a b, c t ∈ C₁ := fun t ht => by
        by_contra hnot
        have hti : t ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1.trans (hsa.trans ht.1),
          (ht.2.trans hbs).trans hs₂.2⟩
        have hpre := (hcc t hti).preimage_mem_nhdsWithin (hC₁_cl.isOpen_compl.mem_nhds hnot)
        rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
        let d := min (δ / 2) ((b - a) / 4)
        have hd : 0 < d := lt_min (half_pos hδ) (by linarith)
        have hd_ba : d ≤ (b - a) / 4 := min_le_right _ _
        let t' : ℝ := if t ≤ (a + b) / 2 then t + d else t - d
        have ht'_io : t' ∈ Ioo a b := by
          dsimp [t']; split_ifs with h
          · exact ⟨by linarith [ht.1], by linarith⟩
          · exact ⟨by linarith, by linarith [ht.2]⟩
        have ht'_b : t' ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq]; dsimp [t']
          have : d ≤ δ / 2 := min_le_left _ _
          split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
        have ht'_01 : t' ∈ Icc (0 : ℝ) 1 :=
          ⟨hs₁.1.trans (hsa.trans (le_of_lt ht'_io.1)),
            ((le_of_lt ht'_io.2).trans hbs).trans hs₂.2⟩
        exact hδs ⟨ht'_b, ht'_01⟩ (hio_C₁ t' ht'_io)
      have hicc_sw : ∀ t ∈ Icc a b, c t ∈ (ec x.1).source ∧ wt x.1 (c t) = 1 := fun t ht => by
        rcases hicc_C₁ t ht with ⟨y, hy, hyw⟩
        have hcs : c t ∈ (ec x.1).source := hyw ▸ (ec x.1).inv_mapsTo (hsub_R₁ x.1 hy)
        refine ⟨hcs, hwt_eq1 x.1 (c t) hcs ?_⟩
        rw [← hyw, (ec x.1).right_inv y (hsub_R₁ x.1 hy)]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1
      have ha0 : 0 ≤ a := hs₁.1.trans hsa
      have hb1 : b ≤ 1 := hbs.trans hs₂.2
      have hrc := (pastCausal_restrict hc ha0 hab hb1).1
      have hftc := (pastCausal_chart_ftc_norm S hrc (hec x.1) fun t ht => (hicc_sw t ht).1).2
      have hae := derivWithin_ae_eq_on_sub (ec x.1) c ha0 hb1
      have hint_eq : (∫ t in Icc a b, ‖derivWithin ((ec x.1).toFun ∘ c) (Icc a b) t‖) =
          ∫ t in Icc a b, spd_i x.1 c t := by
        refine integral_congr_ae ?_
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htab
        have hteq : derivWithin ((ec x.1).toFun ∘ c) (Icc 0 1) t =
            derivWithin ((ec x.1).toFun ∘ c) (Icc a b) t := ht
        dsimp [spd_i]; rw [hteq, (hicc_sw t htab).2, one_mul]
      rw [hint_eq] at hftc
      have hlip := cutoff_hat_lip (hR₁_pos x.1)
        ((ec x.1).toFun (c b) - (Bc x.1).z) ((ec x.1).toFun (c a) - (Bc x.1).z)
      have hsub_eq : ((ec x.1).toFun (c b) - (Bc x.1).z) -
          ((ec x.1).toFun (c a) - (Bc x.1).z) =
          (ec x.1).toFun (c b) - (ec x.1).toFun (c a) := by abel
      rw [hsub_eq] at hlip
      have hca_s := (hicc_sw a ⟨le_rfl, le_of_lt hab⟩).1
      have hcb_s := (hicc_sw b ⟨le_of_lt hab, le_rfl⟩).1
      have h1 : |hat x.1 (c b) - hat x.1 (c a)| ≤
          max ((R₁ x.1)⁻¹) 2 * ∫ t in Icc a b, spd_i x.1 c t := by
        rw [(hhat_props x.1).2.1 (c b) hcb_s, (hhat_props x.1).2.1 (c a) hca_s]
        exact hlip.1.trans (mul_le_mul (le_max_left _ _) hftc (norm_nonneg _)
          (le_max_of_le_right (by norm_num)))
      have h2 : ‖vhat x.1 (c b) - vhat x.1 (c a)‖ ≤
          max ((R₁ x.1)⁻¹) 2 * ∫ t in Icc a b, spd_i x.1 c t := by
        rw [(hvhat_props x.1).2.1 (c b) hcb_s, (hvhat_props x.1).2.1 (c a) hca_s]
        exact hlip.2.trans (mul_le_mul (le_max_right _ _) hftc (norm_nonneg _)
          (le_max_of_le_right (by norm_num)))
      exact max_le (by simpa [Real.norm_eq_abs] using h1) h2
    have hv_zero_of_h : ∀ w : M, hat x.1 w = 0 → vhat x.1 w = 0 := fun w hw => by
      by_cases hws : w ∈ (ec x.1).source
      · rw [(hhat_props x.1).2.1 w hws] at hw
        rw [(hvhat_props x.1).2.1 w hws]; simp [φvec, hw]
      · exact if_neg hws
    have hh_nn : ∀ w : M, 0 ≤ hat x.1 w := fun w => by
      by_cases hws : w ∈ (ec x.1).source
      · rw [(hhat_props x.1).2.1 w hws]; exact le_max_left _ _
      · simp [hat, hws]
    have hsi_int := ((hspd_props c hc).1 x.1).1
    have hsi_nn : ∀ᵐ t ∂volume, 0 ≤ spd_i x.1 c t :=
      Eventually.of_forall fun t => mul_nonneg (hwt_bounds x.1 (c t)).1 (norm_nonneg _)
    let Cx : ℝ := max ((R₁ x.1)⁻¹) 2
    have hCx_le : Cx ≤ Lhat := max_le
      (by have := Finset.single_le_sum (fun y _ => inv_nonneg.mpr (le_of_lt (hR₁_pos y))) x.2
          dsimp [Lhat]; linarith)
      (by have : 0 ≤ ∑ y ∈ Fcov, (R₁ y)⁻¹ :=
            Finset.sum_nonneg fun y _ => inv_nonneg.mpr (le_of_lt (hR₁_pos y))
          dsimp [Lhat]; linarith)
    have hsi_le_spd : (∫ t in Icc s₁ s₂, spd_i x.1 c t) ≤ ∫ t in Icc s₁ s₂, spd c t := by
      have hsub := Icc_subset_Icc hs₁.1 hs₂.2
      refine setIntegral_mono_on (hsi_int.mono_set hsub)
        ((hspd_props c hc).2.1.mono_set hsub) measurableSet_Icc fun t _ => ?_
      have := Finset.single_le_sum (f := fun y => spd_i y c t)
        (fun y _ => mul_nonneg (hwt_bounds y (c t)).1 (norm_nonneg _)) x.2
      dsimp [spd]; linarith
    suffices hmain : ‖(hat x.1 (c s₂), vhat x.1 (c s₂)) - (hat x.1 (c s₁), vhat x.1 (c s₁))‖ ≤
        Cx * ∫ t in Icc s₁ s₂, spd_i x.1 c t by
      have hsi_int_nn : 0 ≤ ∫ t in Icc s₁ s₂, spd_i x.1 c t :=
        setIntegral_nonneg measurableSet_Icc fun t _ =>
          mul_nonneg (hwt_bounds x.1 (c t)).1 (norm_nonneg _)
      exact hmain.trans (mul_le_mul hCx_le hsi_le_spd hsi_int_nn (le_of_lt hLhat_pos))
    have hhc : ContinuousOn (fun t => hat x.1 (c t)) (Icc s₁ s₂) :=
      (hhat_props x.1).1.comp_continuousOn
        ((pastCausal_continuousOn hc).mono (Icc_subset_Icc hs₁.1 hs₂.2))
    let Z : Set ℝ := { t ∈ Icc s₁ s₂ | hat x.1 (c t) = 0 }
    by_cases hZ : Z.Nonempty
    · have hZ_cl : IsClosed Z := hhc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      let z₁ : ℝ := sInf Z; let z₂ : ℝ := sSup Z
      have hz₁_mem : z₁ ∈ Z := hZ_cl.csInf_mem hZ ⟨s₁, fun _ h => h.1.1⟩
      have hz₂_mem : z₂ ∈ Z := hZ_cl.csSup_mem hZ ⟨s₂, fun _ h => h.1.2⟩
      have hz₁_le_z₂ : z₁ ≤ z₂ :=
        (csInf_le ⟨s₁, fun _ h => h.1.1⟩ hZ.some_mem).trans
          (le_csSup ⟨s₂, fun _ h => h.1.2⟩ hZ.some_mem)
      have hpz₁ : (hat x.1 (c z₁), vhat x.1 (c z₁)) = 0 :=
        Prod.ext hz₁_mem.2 (hv_zero_of_h _ hz₁_mem.2)
      have hpz₂ : (hat x.1 (c z₂), vhat x.1 (c z₂)) = 0 :=
        Prod.ext hz₂_mem.2 (hv_zero_of_h _ hz₂_mem.2)
      have hleft : ‖(hat x.1 (c s₁), vhat x.1 (c s₁))‖ ≤ Cx * ∫ t in Icc s₁ z₁, spd_i x.1 c t := by
        rcases eq_or_lt_of_le hz₁_mem.1.1 with heq | hlt
        · rw [heq, hpz₁, norm_zero]
          exact mul_nonneg (le_max_of_le_right (by norm_num))
            (setIntegral_nonneg measurableSet_Icc fun t _ =>
              mul_nonneg (hwt_bounds x.1 (c t)).1 (norm_nonneg _))
        · have h := hseg_lip s₁ z₁ le_rfl hlt hz₁_mem.1.2 fun t ht =>
            lt_of_le_of_ne (hh_nn (c t)) fun h0 =>
              not_le.mpr ht.2 (csInf_le ⟨s₁, fun _ h => h.1.1⟩
                ⟨⟨le_of_lt ht.1, (le_of_lt ht.2).trans hz₁_mem.1.2⟩, h0.symm⟩)
          rwa [hpz₁, zero_sub, norm_neg] at h
      have hright : ‖(hat x.1 (c s₂), vhat x.1 (c s₂))‖ ≤
          Cx * ∫ t in Icc z₂ s₂, spd_i x.1 c t := by
        rcases eq_or_lt_of_le hz₂_mem.1.2 with heq | hlt
        · rw [← heq, hpz₂, norm_zero]
          exact mul_nonneg (le_max_of_le_right (by norm_num))
            (setIntegral_nonneg measurableSet_Icc fun t _ =>
              mul_nonneg (hwt_bounds x.1 (c t)).1 (norm_nonneg _))
        · have h := hseg_lip z₂ s₂ hz₂_mem.1.1 hlt le_rfl fun t ht =>
            lt_of_le_of_ne (hh_nn (c t)) fun h0 =>
              not_le.mpr ht.1 (le_csSup ⟨s₂, fun _ h => h.1.2⟩
                ⟨⟨hz₂_mem.1.1.trans (le_of_lt ht.1), le_of_lt ht.2⟩, h0.symm⟩)
          rwa [hpz₂, sub_zero] at h
      have hsum_i : (∫ t in Icc s₁ z₁, spd_i x.1 c t) + (∫ t in Icc z₂ s₂, spd_i x.1 c t) ≤
          ∫ t in Icc s₁ s₂, spd_i x.1 c t := by
        have haed : AEDisjoint volume (Icc s₁ z₁) (Icc z₂ s₂) :=
          measure_mono_null (fun t ht => mem_singleton_iff.mpr
            (le_antisymm ht.1.2 (hz₁_le_z₂.trans ht.2.1))) (by simp)
        have hi1 := hsi_int.mono_set (Icc_subset_Icc hs₁.1 (hz₁_mem.1.2.trans hs₂.2))
        have hi2 := hsi_int.mono_set (Icc_subset_Icc (hs₁.1.trans hz₂_mem.1.1) hs₂.2)
        rw [← MeasureTheory.setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet hi1 hi2]
        refine setIntegral_mono_set (hsi_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2))
          (ae_restrict_of_ae hsi_nn) (Eventually.of_forall fun t ht => ?_)
        rcases ht with ht | ht
        · exact ⟨ht.1, ht.2.trans hz₁_mem.1.2⟩
        · exact ⟨hz₂_mem.1.1.trans ht.1, ht.2⟩
      calc ‖(hat x.1 (c s₂), vhat x.1 (c s₂)) - (hat x.1 (c s₁), vhat x.1 (c s₁))‖
          ≤ ‖(hat x.1 (c s₂), vhat x.1 (c s₂))‖ + ‖(hat x.1 (c s₁), vhat x.1 (c s₁))‖ :=
            norm_sub_le _ _
        _ ≤ Cx * ((∫ t in Icc s₁ z₁, spd_i x.1 c t) + ∫ t in Icc z₂ s₂, spd_i x.1 c t) := by
            linarith
        _ ≤ Cx * ∫ t in Icc s₁ s₂, spd_i x.1 c t :=
            mul_le_mul_of_nonneg_left hsum_i (le_max_of_le_right (by norm_num))
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [sub_self, norm_zero]
        exact mul_nonneg (le_max_of_le_right (by norm_num))
          (setIntegral_nonneg measurableSet_Icc fun t _ =>
            mul_nonneg (hwt_bounds x.1 (c t)).1 (norm_nonneg _))
      · exact hseg_lip s₁ s₂ le_rfl hlt le_rfl fun t ht =>
          lt_of_le_of_ne (hh_nn (c t)) fun h0 =>
            hZ ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, h0.symm⟩
  let Φm : ℕ → ℝ → ℝ := fun m u => lorentzianLength S 0 (τm m u) (cm m)
  have hΦm_diff : ∀ (m : ℕ), ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ ≤ u₂ →
      0 ≤ Φm m u₂ - Φm m u₁ ∧ Φm m u₂ - Φm m u₁ ≤ M₀ * C₀ * (u₂ - u₁) := by
    intro m u₁ hu₁ u₂ hu₂ hle
    have ht1 := hτm_maps m hu₁; have ht2 := hτm_maps m hu₂
    have htle : τm m u₁ ≤ τm m u₂ := (hτm_mono m).monotoneOn hu₁ hu₂ hle
    have hmid : Φm m u₂ - Φm m u₁ = lorentzianLength S (τm m u₁) (τm m u₂) (cm m) := by
      dsimp [Φm]
      rcases eq_or_lt_of_le ht2.1 with heq2 | hlt2
      · have ht10 : τm m u₁ = 0 := le_antisymm (htle.trans (le_of_eq heq2.symm)) ht1.1
        rw [ht10, ← heq2, sub_self]; symm; dsimp [lorentzianLength]
        rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
      · have hrc := (pastCausal_restrict (hcm m) le_rfl hlt2 ht2.2).1
        linarith [lorentzianLength_split hrc ht1.1 htle]
    rw [hmid]
    refine ⟨lorentzianLength_nonneg S _ _ _, ?_⟩
    rcases eq_or_lt_of_le htle with heq | hlt
    · have h0 : lorentzianLength S (τm m u₂) (τm m u₂) (cm m) = 0 := by
        dsimp [lorentzianLength]; rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
      rw [heq, h0]; exact mul_nonneg (mul_nonneg (le_of_lt hM₀_pos) (le_of_lt hC₀_pos))
        (sub_nonneg.mpr hle)
    · rw [(pastCausal_restrict (hcm m) ht1.1 hlt ht2.2).2]
      rcases hcm m with ⟨k, pts, hp0, hpl, hpm, hseg⟩
      have hcm' : IsPiecewiseSmoothPastCausal S 0 1 (cm m) := ⟨k, pts, hp0, hpl, hpm, hseg⟩
      have hsub := Icc_subset_Icc ht1.1 ht2.2
      have hi1 := ((integrableOn_speed_of_pieces S hp0 hpl hpm fun j => (hseg j).1).1).mono_set
        hsub
      have hi2 := (((hspd_props (cm m) hcm').2.1).mono_set hsub).const_mul M₀
      have hae := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub
        (hspeed_le_spd (cm m) hcm' (hcm0 m) (hcm1 m))
      have h1 := (integral_mono_ae hi1 hi2 hae).trans (le_of_eq (integral_const_mul M₀ _))
      calc (∫ t in Icc (τm m u₁) (τm m u₂), lorentzianSpeed S (cm m) 0 1 t)
          ≤ M₀ * ∫ t in Icc (τm m u₁) (τm m u₂), spd (cm m) t := h1
        _ ≤ M₀ * (C₀ * (u₂ - u₁)) :=
            mul_le_mul_of_nonneg_left (hτm_int m u₁ hu₁ u₂ hu₂ hle) (le_of_lt hM₀_pos)
        _ = M₀ * C₀ * (u₂ - u₁) := by ring
  let CLip : ℝ := max (Lhat * C₀) (M₀ * C₀)
  have hCLip_pos : 0 < CLip := lt_max_of_lt_left (mul_pos hLhat_pos hC₀_pos)
  let Rtot : ℝ := max (1 + ∑ x ∈ Fcov, R₁ x) (M₀ * C₀)
  have hFm_lip : ∀ (m : ℕ) (u v : Icc (0 : ℝ) 1),
      dist (Ψ (cm m (τm m u.1)), Φm m u.1) (Ψ (cm m (τm m v.1)), Φm m v.1) ≤
        CLip * dist u v := by
    intro m u v
    have hpair : ∀ a b : Icc (0 : ℝ) 1, a.1 ≤ b.1 →
        dist (Ψ (cm m (τm m b.1)), Φm m b.1) (Ψ (cm m (τm m a.1)), Φm m a.1) ≤
          CLip * (b.1 - a.1) := fun a b hab => by
      refine max_le ?_ ?_
      · rw [dist_eq_norm]
        have h1 := hΨ_curve_lip (cm m) (hcm m) (τm m a.1) (hτm_maps m a.2)
          (τm m b.1) (hτm_maps m b.2) ((hτm_mono m).monotoneOn a.2 b.2 hab)
        have h2 := hτm_int m a.1 a.2 b.1 b.2 hab
        calc ‖Ψ (cm m (τm m b.1)) - Ψ (cm m (τm m a.1))‖
            ≤ Lhat * (C₀ * (b.1 - a.1)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hLhat_pos))
          _ = (Lhat * C₀) * (b.1 - a.1) := by ring
          _ ≤ CLip * (b.1 - a.1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hab)
      · rw [Real.dist_eq, abs_of_nonneg (hΦm_diff m a.1 a.2 b.1 b.2 hab).1]
        exact (hΦm_diff m a.1 a.2 b.1 b.2 hab).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab))
    rcases le_total u.1 v.1 with h | h
    · rw [dist_comm]
      have hd : dist u v = v.1 - u.1 := by
        change |u.1 - v.1| = v.1 - u.1; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [hd]; exact hpair u v h
    · have hd : dist u v = u.1 - v.1 := by
        change |u.1 - v.1| = u.1 - v.1; rw [abs_of_nonneg (sub_nonneg.mpr h)]
      rw [hd]; exact hpair v u h
  let Fm : ℕ → C(Icc (0 : ℝ) 1, Emb × ℝ) := fun m =>
    ⟨fun u => (Ψ (cm m (τm m u.1)), Φm m u.1),
      Metric.continuous_iff.mpr fun u ε hε =>
        ⟨ε / CLip, div_pos hε hCLip_pos, fun v hv => lt_of_le_of_lt (hFm_lip m v u)
          (by rwa [mul_comm, ← lt_div_iff₀ hCLip_pos])⟩⟩
  have hFm_bnd : ∀ (m : ℕ) (u : Icc (0 : ℝ) 1), ‖Fm m u‖ ≤ Rtot := fun m u => by
    refine max_le ((hΨ_norm _).trans (le_max_left _ _)) ?_
    have h0 : Φm m 0 = 0 := by
      dsimp [Φm, lorentzianLength]
      rw [hτm0 m, Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
    have hd := hΦm_diff m 0 ⟨le_rfl, zero_le_one⟩ u.1 u.2 u.2.1
    rw [h0, sub_zero, sub_zero] at hd
    change |Φm m u.1| ≤ _; rw [abs_of_nonneg hd.1]
    exact (hd.2.trans (mul_le_of_le_one_right (by positivity) u.2.2)).trans (le_max_right _ _)
  rcases arzela_ascoli_unit_lip hCLip_pos hFm_bnd hFm_lip with ⟨φ, flim, hφ_mono, hflim⟩
  let ck : ℕ → ℝ → M := fun k => cm (φ k)
  let τk : ℕ → ℝ → ℝ := fun k => τm (φ k)
  have hΨK_cl : IsClosed (Ψ '' K) := (hK_comp.image hΨ_cont).isClosed
  have hflim_mem : ∀ u : Icc (0 : ℝ) 1, ∃ w ∈ K, Ψ w = (flim u).1 := fun u => by
    have hmem : (flim u).1 ∈ Ψ '' K := by
      refine hΨK_cl.mem_of_tendsto
        (tendsto_iff_dist_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε => ?_))
        (Eventually.of_forall fun k =>
          ⟨ck k (τk k u.1), hcurve_in_K (ck k) (hcm (φ k)) (hcm0 (φ k)) (hcm1 (φ k))
            (τk k u.1) (hτm_maps (φ k) u.2), rfl⟩)
      rcases hflim ε hε with ⟨N, hN⟩
      exact ⟨N, fun k hk => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
        exact lt_of_le_of_lt (le_max_left _ _) (hN k hk u)⟩
    exact hmem
  let α : ℝ → M := fun u =>
    @dite M (u ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hu => Classical.choose (hflim_mem ⟨u, hu⟩)) (fun _ => p)
  have hα_spec : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1), α u ∈ K ∧ Ψ (α u) = (flim ⟨u, hu⟩).1 :=
    fun u hu => by
    have h : α u = Classical.choose (hflim_mem ⟨u, hu⟩) := dif_pos hu
    rw [h]; exact Classical.choose_spec (hflim_mem ⟨u, hu⟩)
  let Φ : ℝ → ℝ := fun u =>
    @dite ℝ (u ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hu => (flim ⟨u, hu⟩).2) (fun _ => 0)
  have hΦ_eq : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1), Φ u = (flim ⟨u, hu⟩).2 :=
    fun u hu => dif_pos hu
  have hsep_K : ∀ (A : Set M), IsCompact A → A ⊆ K → ∀ U : Set M, IsOpen U → A ⊆ U →
      ∃ ε > 0, ∀ a ∈ A, ∀ w ∈ K, dist (Ψ w) (Ψ a) < ε → w ∈ U :=
    fun _ hAc hAK _ hUo hAU => compact_sep_of_injOn hK_comp hAc hAK hUo hAU hΨ_cont hΨ_inj
  have hα_cont : ContinuousOn α (Icc 0 1) := by
    intro u hu V hV
    rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUo, hαU⟩
    refine Filter.mem_of_superset ?_ (preimage_mono hUV)
    rcases hsep_K {α u} isCompact_singleton (singleton_subset_iff.mpr (hα_spec u hu).1) U hUo
      (singleton_subset_iff.mpr hαU) with ⟨ε, hε, hεs⟩
    have hfc : Continuous fun v : Icc (0 : ℝ) 1 => (flim v).1 :=
      continuous_fst.comp flim.continuous
    rcases Metric.continuous_iff.mp hfc ⟨u, hu⟩ ε hε with ⟨δ, hδ, hδs⟩
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun v hv => hεs (α u) rfl (α v)
      (hα_spec v hv.2).1 ?_⟩
    rw [(hα_spec v hv.2).2, (hα_spec u hu).2]
    exact @hδs ⟨v, hv.2⟩ hv.1
  have hpt_Ψ : ∀ u : Icc (0 : ℝ) 1,
      Tendsto (fun k => Ψ (ck k (τk k u.1))) atTop (nhds (Ψ (α u.1))) := fun u => by
    rw [(hα_spec u.1 u.2).2]
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    rcases hflim ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => lt_of_le_of_lt (le_max_left _ _) (hN k hk u)⟩
  have hpt_Φ : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      Tendsto (fun k => lorentzianLength S 0 (τk k u) (ck k)) atTop (nhds (Φ u)) :=
    fun u hu => by
      rw [hΦ_eq u hu]
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      rcases hflim ε hε with ⟨N, hN⟩
      exact ⟨N, fun k hk => lt_of_le_of_lt (le_max_right _ _) (hN k hk ⟨u, hu⟩)⟩
  have hα0 : α 0 = p := by
    have h0 := hpt_Ψ ⟨0, le_rfl, zero_le_one⟩
    have hc : ∀ k, Ψ (ck k (τk k 0)) = Ψ p := fun k => by
      dsimp [ck, τk]; rw [hτm0 (φ k), hcm0 (φ k)]
    simp only [hc, tendsto_const_nhds_iff] at h0
    exact hΨ_inj (hα_spec 0 ⟨le_rfl, zero_le_one⟩).1
      (hc₀0 ▸ hcurve_in_K c₀ hc₀ hc₀0 hc₀1 0 ⟨le_rfl, zero_le_one⟩) h0.symm
  have hα1 : α 1 = q₁ := by
    have h1 := hpt_Ψ ⟨1, zero_le_one, le_rfl⟩
    have hc : ∀ k, Ψ (ck k (τk k 1)) = Ψ q₁ := fun k => by
      dsimp [ck, τk]; rw [hτm1 (φ k), hcm1 (φ k)]
    simp only [hc, tendsto_const_nhds_iff] at h1
    exact hΨ_inj (hα_spec 1 ⟨zero_le_one, le_rfl⟩).1
      (hc₀1 ▸ hcurve_in_K c₀ hc₀ hc₀0 hc₀1 1 ⟨zero_le_one, le_rfl⟩) h1.symm
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp flim.continuous).congr fun u => (hΦ_eq u.1 u.2).symm
  have hΦ_mono : MonotoneOn Φ (Icc 0 1) := fun u₁ hu₁ u₂ hu₂ hle =>
    le_of_tendsto_of_tendsto (hpt_Φ u₁ hu₁) (hpt_Φ u₂ hu₂)
      (Eventually.of_forall fun k =>
        sub_nonneg.mp (hΦm_diff (φ k) u₁ hu₁ u₂ hu₂ hle).1)
  have hΦ0 : Φ 0 = 0 := by
    have h := hpt_Φ 0 ⟨le_rfl, zero_le_one⟩
    have hc : ∀ k, lorentzianLength S 0 (τk k 0) (ck k) = 0 := fun k => by
      dsimp [τk]; rw [hτm0 (φ k)]; dsimp [lorentzianLength]
      rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]; simp
    simp only [hc, tendsto_const_nhds_iff] at h; exact h.symm
  have hΦ1 : Φ 1 = Lmax := by
    have h := hpt_Φ 1 ⟨zero_le_one, le_rfl⟩
    have h1 : ∀ k, lorentzianLength S 0 (τk k 1) (ck k) = lorentzianLength S 0 1 (ck k) :=
      fun k => by dsimp [τk]; rw [hτm1 (φ k)]
    simp only [h1] at h
    have hle : Φ 1 ≤ Lmax := le_of_tendsto h (Eventually.of_forall fun k =>
      le_csSup hL_bdd ⟨ck k, hcm (φ k), hcm0 (φ k), hcm1 (φ k), rfl⟩)
    have hge : Lmax ≤ Φ 1 := by
      by_contra hlt
      let d := Lmax - Φ 1
      have hd : 0 < d := by dsimp [d]; linarith
      rcases exists_nat_one_div_lt (half_pos hd) with ⟨N₁, hN₁⟩
      rcases Metric.tendsto_atTop.mp h (d / 2) (half_pos hd) with ⟨N₂, hN₂⟩
      let k := max N₁ N₂
      have hfk : (N₁ : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans (hφ_mono.id_le k))
      have hdiv : 1 / ((φ k : ℝ) + 1) < d / 2 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hfk) hN₁
      have hgt := hcm_len (φ k)
      have hcl := (abs_lt.mp (by simpa [Real.dist_eq] using hN₂ k (le_max_right N₁ N₂))).2
      change lorentzianLength S 0 1 (cm (φ k)) - Φ 1 < d / 2 at hcl
      linarith
    exact le_antisymm hle hge
  refine ⟨Lmax, ck, τk, α, Φ, hLmax_pos, hts_eq,
    fun k => ⟨hcm (φ k), hcm0 (φ k), hcm1 (φ k)⟩,
    fun k => ⟨hτm0 (φ k), hτm1 (φ k), hτm_mono (φ k), hτm_cont (φ k), hτm_maps (φ k)⟩,
    hα_cont, hα0, hα1, hΦ_cont, hΦ_mono, hΦ0, hΦ1, ?_, ?_, ?_⟩
  · intro a b U ha hab hb hUo hαU
    have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
    have hAc : IsCompact (α '' Icc a b) := isCompact_Icc.image_of_continuousOn (hα_cont.mono hsub)
    have hAK : α '' Icc a b ⊆ K := by rintro _ ⟨u, hu, rfl⟩; exact (hα_spec u (hsub hu)).1
    have hAU : α '' Icc a b ⊆ U := by rintro _ ⟨u, hu, rfl⟩; exact hαU u hu
    rcases hsep_K _ hAc hAK U hUo hAU with ⟨ε, hε, hεs⟩
    rcases hflim ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk u hu => hεs (α u) ⟨u, hu, rfl⟩ (ck k (τk k u))
      (hcurve_in_K (ck k) (hcm (φ k)) (hcm0 (φ k)) (hcm1 (φ k))
        (τk k u) (hτm_maps (φ k) (hsub hu))) ?_⟩
    rw [(hα_spec u (hsub hu)).2]
    exact lt_of_le_of_lt (le_max_left _ _) (hN k hk ⟨u, hsub hu⟩)
  · intro ε hε
    rcases hflim ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk u hu => ?_⟩
    rw [hΦ_eq u hu]
    exact lt_of_le_of_lt (le_max_right _ _) (hN k hk ⟨u, hu⟩)
  · intro e he z R hsubR
    let Ce : Set M := e.invFun '' (Metric.closedBall z R ∩ HalfSpace n)
    have hCe_cl : IsClosed Ce :=
      ((isCompact_closedBall_inter_halfSpace n z R).image_of_continuousOn
        (e.continuousOn_invFun.mono hsubR)).isClosed
    have hJ_ex : ∀ x : M, ∃ Jx ≥ 0, ∀ w ∈ Ce, w ∈ (ec x).source →
        ‖(ec x).toFun w - (Bc x).z‖ ≤ r₀c x →
        ‖fderivWithin ℝ (e.toFun ∘ (ec x).invFun)
          ((ec x).target ∩ (ec x).invFun ⁻¹' e.source) ((ec x).toFun w)‖ ≤ Jx := by
      intro x
      let Qx : Set (Vec n) := (Metric.closedBall (Bc x).z (r₀c x) ∩ HalfSpace n) ∩
        (ec x).invFun ⁻¹' Ce
      have hsub_r₀ : Metric.closedBall (Bc x).z (r₀c x) ∩ HalfSpace n ⊆ (ec x).target :=
        fun y hy => hsub_2r₀ x
          ⟨Metric.closedBall_subset_closedBall (by linarith [hr₀c x]) hy.1, hy.2⟩
      have hQx_comp : IsCompact Qx := by
        have hB := isCompact_closedBall_inter_halfSpace n (Bc x).z (r₀c x)
        have hcl := ((ec x).continuousOn_invFun.mono hsub_r₀).preimage_isClosed_of_isClosed
          hB.isClosed hCe_cl
        exact hB.of_isClosed_subset hcl inter_subset_left
      let Wx : Set (Vec n) := (ec x).target ∩ (ec x).invFun ⁻¹' e.source
      have hQx_W : Qx ⊆ Wx := fun y hy => by
        refine ⟨hsub_r₀ hy.1, ?_⟩
        rcases hy.2 with ⟨y', hy', hEq⟩
        change (ec x).invFun y ∈ e.source
        rw [← hEq]; exact e.inv_mapsTo (hsubR hy')
      have hudW : UniqueDiffOn ℝ Wx :=
        uniqueDiffOn_of_relOpen (BoundaryChart.isOpen_preimage_invFun (ec x) e.isOpen_source)
      have hfc : ContinuousOn
          (fun y => ‖fderivWithin ℝ (e.toFun ∘ (ec x).invFun) Wx y‖) Qx :=
        (continuous_norm.comp_continuousOn
          ((S.smooth_transition (ec x) (hec x) e he).continuousOn_fderivWithin
            hudW (by simp))).mono hQx_W
      by_cases hne : Qx.Nonempty
      · rcases hQx_comp.exists_isMaxOn hne hfc with ⟨ym, hym, hmax⟩
        refine ⟨‖fderivWithin ℝ (e.toFun ∘ (ec x).invFun) Wx ym‖, norm_nonneg _,
          fun w hw hws hle => hmax ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
            (ec x).target_subset ((ec x).mapsTo hws)⟩, ?_⟩⟩
        change (ec x).invFun ((ec x).toFun w) ∈ Ce
        rwa [(ec x).left_inv w hws]
      · refine ⟨0, le_rfl, fun w hw hws hle => (hne ⟨(ec x).toFun w,
          ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
            (ec x).target_subset ((ec x).mapsTo hws)⟩, ?_⟩).elim⟩
        change (ec x).invFun ((ec x).toFun w) ∈ Ce
        rwa [(ec x).left_inv w hws]
    choose Jx hJx_nn hJx_le using hJ_ex
    let Jmax : ℝ := 1 + ∑ x ∈ Fcov, Jx x
    have hJmax_pos : 0 < Jmax := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun x _ => hJx_nn x)
    refine ⟨Jmax * C₀, mul_pos hJmax_pos hC₀_pos, fun k u₁ u₂ hu₁ hlt hu₂ hmem => ?_⟩
    have ha : 0 ≤ τk k u₁ := (hτm_maps (φ k) ⟨hu₁, le_of_lt (hlt.trans_le hu₂)⟩).1
    have hb : τk k u₂ ≤ 1 := (hτm_maps (φ k) ⟨hu₁.trans (le_of_lt hlt), hu₂⟩).2
    have hlt_τ : τk k u₁ < τk k u₂ := hτm_mono (φ k)
      ⟨hu₁, le_of_lt (hlt.trans_le hu₂)⟩ ⟨hu₁.trans (le_of_lt hlt), hu₂⟩ hlt
    have hrc := (pastCausal_restrict (hcm (φ k)) ha hlt_τ hb).1
    have hi1 := (pastCausal_chart_ftc_norm S hrc he fun t ht => (hmem t ht).1).1
    have hi2 := (((hspd_props (ck k) (hcm (φ k))).2.1).mono_set (Icc_subset_Icc ha hb)).const_mul
      Jmax
    have hae_le : (fun t => ‖derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t‖)
        ≤ᵐ[volume.restrict (Icc (τk k u₁) (τk k u₂))] fun t => Jmax * spd (ck k) t := by
      rcases hrc with ⟨kr, pts, hp0, hpl, hpm, hseg⟩
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hBn : volume (range pts) = 0 := (Set.finite_range pts).measure_zero volume
      refine measure_mono_null (fun t ht => ?_) hBn
      replace ht : t ∈ Icc _ _ ∧ ¬ _ := Classical.not_imp.mp ht
      by_contra hnot
      have hex : ∃ j : Fin (kr + 1), t ≤ pts j.succ :=
        ⟨⟨kr, Nat.lt_succ_self kr⟩, by
          have : (⟨kr, Nat.lt_succ_self kr⟩ : Fin (kr + 1)).succ = Fin.last (kr + 1) := Fin.ext rfl
          rw [this, hpl]; exact ht.1.2⟩
      let S' := Finset.univ.filter fun j : Fin (kr + 1) => t ≤ pts j.succ
      let j := Finset.min' S'
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hj2 : t < pts j.succ := lt_of_le_of_ne
        (Finset.mem_filter.mp (Finset.min'_mem S' _)).2 (fun he => hnot ⟨j.succ, he.symm⟩)
      have hj1 : pts j.castSucc < t := by
        refine lt_of_le_of_ne ?_ (fun he => hnot ⟨j.castSucc, he⟩)
        by_cases hj0 : j.1 = 0
        · have : j.castSucc = 0 := Fin.ext hj0; rw [this, hp0]; exact ht.1.1
        · let jp : Fin (kr + 1) := ⟨j.1 - 1, by omega⟩
          have hltj : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
          have hgt : pts jp.succ < t := not_le.mp fun hle =>
            not_le.mpr hltj (Finset.min'_le S' jp (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩))
          have heq : jp.succ = j.castSucc := Fin.ext (by dsimp [jp]; omega)
          rw [heq] at hgt; exact le_of_lt hgt
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.1, ht.1.2.trans hb⟩
      have hcov_t := hFcov (hcurve_in_K (ck k) (hcm (φ k)) (hcm0 (φ k)) (hcm1 (φ k)) t ht01)
      simp only [mem_iUnion] at hcov_t
      rcases hcov_t with ⟨x, hxF, hxs, hxb⟩
      have haj : τk k u₁ ≤ pts j.castSucc := hp0 ▸ hpm.monotone (Fin.zero_le _)
      have hbj : pts j.succ ≤ τk k u₂ := hpl ▸ hpm.monotone (Fin.le_last _)
      have htr := chart_derivWithin_transition S (hseg j).1 ⟨le_of_lt hj1, le_of_lt hj2⟩
        (hec x) he hxs (hmem t ht.1).1
      have hde1 : derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t =
          derivWithin (e.toFun ∘ ck k) (Icc (pts j.castSucc) (pts j.succ)) t := by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt haj hj1)
            (lt_of_lt_of_le hj2 hbj)),
          derivWithin_of_mem_nhds (Icc_mem_nhds hj1 hj2)]
      have hde2 : derivWithin ((ec x).toFun ∘ ck k) (Icc (pts j.castSucc) (pts j.succ)) t =
          derivWithin ((ec x).toFun ∘ ck k) (Icc 0 1) t := by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hj1 hj2),
          derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt (ha.trans haj) hj1)
            (lt_of_lt_of_le hj2 (hbj.trans hb)))]
      have hCe_t : ck k t ∈ Ce :=
        ⟨e.toFun (ck k t), (hmem t ht.1).2, e.left_inv _ (hmem t ht.1).1⟩
      have hd_r₀ : ‖(ec x).toFun (ck k t) - (Bc x).z‖ ≤ r₀c x :=
        le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hxb)
      have hop := ContinuousLinearMap.le_opNorm
        (fderivWithin ℝ (e.toFun ∘ (ec x).invFun)
          ((ec x).target ∩ (ec x).invFun ⁻¹' e.source) ((ec x).toFun (ck k t)))
        (derivWithin ((ec x).toFun ∘ ck k) (Icc 0 1) t)
      have hJ := hJx_le x (ck k t) hCe_t hxs hd_r₀
      have hw1 : wt x (ck k t) = 1 :=
        hwt_eq1 x (ck k t) hxs (hd_r₀.trans (by dsimp [R₁]; linarith [hr₀c x]))
      have hJ_le : Jx x ≤ Jmax := by
        have := Finset.single_le_sum (f := Jx) (fun y _ => hJx_nn y) hxF
        dsimp [Jmax]; linarith
      have hv_le : ‖derivWithin ((ec x).toFun ∘ ck k) (Icc 0 1) t‖ ≤ spd (ck k) t := by
        have := Finset.single_le_sum (f := fun y => spd_i y (ck k) t)
          (fun y _ => mul_nonneg (hwt_bounds y (ck k t)).1 (norm_nonneg _)) hxF
        have heq1 : spd_i x (ck k) t = ‖derivWithin ((ec x).toFun ∘ ck k) (Icc 0 1) t‖ := by
          dsimp [spd_i]; rw [hw1, one_mul]
        dsimp [spd]; linarith
      have hfin : ‖derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t‖ ≤
          Jmax * spd (ck k) t := by
        rw [hde1, htr, hde2]
        exact hop.trans ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans
          (mul_le_mul hJ_le hv_le (norm_nonneg _) (le_of_lt hJmax_pos)))
      exact ht.2 hfin
    calc (∫ t in Icc (τk k u₁) (τk k u₂),
          ‖derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t‖)
        ≤ Jmax * ∫ t in Icc (τk k u₁) (τk k u₂), spd (ck k) t :=
          (integral_mono_ae hi1 hi2 hae_le).trans (le_of_eq (integral_const_mul Jmax _))
      _ ≤ Jmax * (C₀ * (u₂ - u₁)) :=
          mul_le_mul_of_nonneg_left (hτm_int (φ k) u₁ ⟨hu₁, le_of_lt (hlt.trans_le hu₂)⟩
            u₂ ⟨hu₁.trans (le_of_lt hlt), hu₂⟩ (le_of_lt hlt)) (le_of_lt hJmax_pos)
      _ = Jmax * C₀ * (u₂ - u₁) := by ring

lemma exists_affine_bridge {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (B : LocalBoxData n) (hBg : B.g = S.metric e) (hBT : B.T = S.timeOrient e)
    (hBsub : Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n ⊆ e.target)
    {x₀ x₁ v : Vec n} {ε : ℝ} (hε : 0 < ε)
    (hx₀ : x₀ ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n)
    (hx₁ : x₁ ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n)
    (hstep : x₁ - x₀ = ε • v)
    (hvel : ∀ s ∈ Icc (0 : ℝ) ε,
      let y := x₀ + s • v
      B.g y v v < 0 ∧ 0 < B.g y (B.T y) v) :
    (∃ δL > 0, ∀ w ∈ e.source, ‖e.toFun w - x₀‖ < δL →
      ∃ σ : ℝ → M, IsPiecewiseSmoothPastCausal S 0 ε σ ∧ σ 0 = w ∧ σ ε = e.invFun x₁) ∧
    (∃ δR > 0, ∀ w ∈ e.source, ‖e.toFun w - x₁‖ < δR →
      ∃ σ : ℝ → M, IsPiecewiseSmoothPastCausal S 0 ε σ ∧ σ 0 = e.invFun x₀ ∧ σ ε = w) := by
  let K₂ : Set (Vec n) := Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n
  have hconv : Convex ℝ K₂ := (convex_closedBall B.z (2 * B.r)).inter (convex_halfSpace n)
  have hseg_K : ∀ s ∈ Icc (0 : ℝ) ε, x₀ + s • v ∈ K₂ := fun s hs => by
    have hEq : x₀ + s • v = (1 - s / ε) • x₀ + (s / ε) • x₁ := by
      have : x₁ = x₀ + ε • v := eq_add_of_sub_eq' hstep
      rw [this, smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hε)]
      module
    rw [hEq]
    have hθ : s / ε ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 (le_of_lt hε), (div_le_one hε).mpr hs.2⟩
    exact hconv ⟨Metric.ball_subset_closedBall hx₀.1, hx₀.2⟩
      ⟨Metric.ball_subset_closedBall hx₁.1, hx₁.2⟩ (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  have hmin_ex : ∃ c₁ > 0, ∀ s ∈ Icc (0 : ℝ) ε,
      B.g (x₀ + s • v) v v ≤ -c₁ ∧ c₁ ≤ B.g (x₀ + s • v) (B.T (x₀ + s • v)) v := by
    have hyc : Continuous fun s : ℝ => x₀ + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hf1 : ContinuousOn (fun s => -(B.g (x₀ + s • v) v v)) (Icc 0 ε) :=
      (B.hg_cont.comp (hyc.continuousOn.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs => ⟨hseg_K s hs, trivial⟩).neg
    have hf2 : ContinuousOn (fun s => B.g (x₀ + s • v) (B.T (x₀ + s • v)) v) (Icc 0 ε) :=
      B.hg_cont.comp (hyc.continuousOn.prodMk
        ((B.hT_cont.comp hyc.continuousOn hseg_K).prodMk continuousOn_const))
        fun s hs => ⟨hseg_K s hs, trivial⟩
    rcases isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_of_lt hε)) (ContinuousOn.inf hf1
      hf2) with
      ⟨sm, hsm, hmin⟩
    have hpos : 0 < min (-(B.g (x₀ + sm • v) v v))
        (B.g (x₀ + sm • v) (B.T (x₀ + sm • v)) v) :=
      lt_min (neg_pos.mpr (hvel sm hsm).1) (hvel sm hsm).2
    refine ⟨_, hpos, fun s hs => ?_⟩
    have hm : min (-(B.g (x₀ + sm • v) v v)) (B.g (x₀ + sm • v) (B.T (x₀ + sm • v)) v) ≤
        min (-(B.g (x₀ + s • v) v v)) (B.g (x₀ + s • v) (B.T (x₀ + s • v)) v) := hmin hs
    exact ⟨by linarith [hm.trans (min_le_left _ _)], hm.trans (min_le_right _ _)⟩
  rcases hmin_ex with ⟨c₁, hc₁, hmin_v⟩
  have hT_unif : ∃ ηT > 0, ∀ x ∈ K₂, ∀ y ∈ K₂, ‖x - y‖ < ηT →
      ‖B.T x - B.T y‖ ≤ c₁ / (4 * B.Mg * (‖v‖ + 1)) := by
    have huc := (isCompact_closedBall_inter_halfSpace n B.z (2 *
      B.r)).uniformContinuousOn_of_continuous
      B.hT_cont
    have hpos : 0 < c₁ / (4 * B.Mg * (‖v‖ + 1)) := by have := B.hMg; positivity
    rcases Metric.uniformContinuousOn_iff.mp huc _ hpos with ⟨ηT, hηT, hηs⟩
    refine ⟨ηT, hηT, fun x hx y hy hxy => le_of_lt ?_⟩
    have hd := hηs y hy x hx (by rw [dist_eq_norm, norm_sub_rev]; exact hxy)
    rwa [dist_eq_norm, norm_sub_rev] at hd
  rcases hT_unif with ⟨ηT, hηT, hηT_le⟩
  have hT_bnd : ∃ MT > 0, ∀ x ∈ K₂, ‖B.T x‖ ≤ MT := by
    rcases (isCompact_closedBall_inter_halfSpace n B.z (2 * B.r)).exists_isMaxOn
      ⟨x₀, Metric.ball_subset_closedBall hx₀.1, hx₀.2⟩
      (continuous_norm.comp_continuousOn B.hT_cont) with ⟨xm, _, hmax⟩
    exact ⟨1 + ‖B.T xm‖, by positivity, fun x hx => by
      have : ‖B.T x‖ ≤ ‖B.T xm‖ := hmax hx; linarith⟩
  rcases hT_bnd with ⟨MT, hMT, hMT_le⟩
  have hpert : ∀ x' y' v' : Vec n, ∀ s ∈ Icc (0 : ℝ) ε,
      y' ∈ K₂ → x' = x₀ + s • v →
      ‖y' - x'‖ < min ηT (c₁ / (4 * B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT))) →
      ‖v' - v‖ < min 1 (c₁ / (4 * B.Mg * (2 * ‖v‖ + 1 + MT))) →
      IsPastCausalVel S e y' v' := by
    intro x' y' v' s hs hy' hx' hdy hdv
    have hx'_K : x' ∈ K₂ := hx' ▸ hseg_K s hs
    have hmv := hmin_v s hs; rw [← hx'] at hmv
    have hvn : ‖v'‖ ≤ ‖v‖ + 1 := by
      have : ‖v' - v‖ < 1 := lt_of_lt_of_le hdv (min_le_left _ _)
      have hEq : v' = v + (v' - v) := by abel
      rw [hEq]; linarith [norm_add_le v (v' - v)]
    have hdy_c : ‖y' - x'‖ < c₁ / (4 * B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT)) :=
      lt_of_lt_of_le hdy (min_le_right _ _)
    have hdv_c : ‖v' - v‖ < c₁ / (4 * B.Mg * (2 * ‖v‖ + 1 + MT)) :=
      lt_of_lt_of_le hdv (min_le_right _ _)
    have hBCg := B.hCg; have hBMg := B.hMg
    have hg1 : B.g y' v' v' < 0 := by
      have hdiff1 : |B.g y' v' v' - B.g y' v v| ≤ c₁ / 4 := by
        have hEq : B.g y' v' v' - B.g y' v v = B.g y' (v' - v) v' + B.g y' v (v' - v) := by
          simp only [map_sub, LinearMap.sub_apply]; ring
        rw [hEq]
        have hb1 := B.hg_bound y' hy' (v' - v) v'
        have hb2 := B.hg_bound y' hy' v (v' - v)
        have hsum : B.Mg * ‖v' - v‖ * ‖v'‖ + B.Mg * ‖v‖ * ‖v' - v‖ ≤
            B.Mg * (2 * ‖v‖ + 1 + MT) * ‖v' - v‖ := by
          have h1 : ‖v'‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 + MT := by linarith
          calc B.Mg * ‖v' - v‖ * ‖v'‖ + B.Mg * ‖v‖ * ‖v' - v‖
              = B.Mg * (‖v'‖ + ‖v‖) * ‖v' - v‖ := by ring
            _ ≤ B.Mg * (2 * ‖v‖ + 1 + MT) * ‖v' - v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt hBMg))
                  (norm_nonneg _)
        have hbd : B.Mg * (2 * ‖v‖ + 1 + MT) * ‖v' - v‖ ≤ c₁ / 4 := by
          have := (lt_div_iff₀ (by positivity : 0 < 4 * B.Mg * (2 * ‖v‖ + 1 + MT))).mp hdv_c
          linarith
        linarith [abs_add_le (B.g y' (v' - v) v') (B.g y' v (v' - v))]
      have hdiff2 : |B.g y' v v - B.g x' v v| ≤ c₁ / 4 := by
        have hl := B.hg_lip y' hy' x' hx'_K v v
        have hm1 : ‖v‖ ≤ ‖v‖ + 1 := by linarith
        have hm2 : ‖v‖ ≤ ‖v‖ + 1 + MT := by linarith
        have hm : B.Cg * ‖y' - x'‖ * ‖v‖ * ‖v‖ ≤
            B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT) * ‖y' - x'‖ := by
          calc B.Cg * ‖y' - x'‖ * ‖v‖ * ‖v‖
              = B.Cg * ‖y' - x'‖ * (‖v‖ * ‖v‖) := by ring
            _ ≤ B.Cg * ‖y' - x'‖ * ((‖v‖ + 1) * (‖v‖ + 1 + MT)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hm1 hm2 (norm_nonneg _) (by positivity))
                  (by positivity)
            _ = B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT) * ‖y' - x'‖ := by ring
        have hbd := (lt_div_iff₀ (by positivity :
          0 < 4 * B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT))).mp hdy_c
        linarith
      linarith [(abs_le.mp hdiff1).2, (abs_le.mp hdiff2).2, hmv.1]
    have hg2 : 0 < B.g y' (B.T y') v' := by
      have hd1 : |B.g y' (B.T y') v' - B.g y' (B.T y') v| ≤ c₁ / 4 := by
        have hEq : B.g y' (B.T y') v' - B.g y' (B.T y') v = B.g y' (B.T y') (v' - v) := by
          rw [← map_sub]
        rw [hEq]
        have hb := B.hg_bound y' hy' (B.T y') (v' - v)
        have h1 : ‖B.T y'‖ ≤ 2 * ‖v‖ + 1 + MT := by linarith [hMT_le y' hy', norm_nonneg v]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt hBMg))
          (norm_nonneg (v' - v))
        have hbd := (lt_div_iff₀ (by positivity :
          0 < 4 * B.Mg * (2 * ‖v‖ + 1 + MT))).mp hdv_c
        linarith
      have hd2 : |B.g y' (B.T y') v - B.g y' (B.T x') v| ≤ c₁ / 4 := by
        have hEq : B.g y' (B.T y') v - B.g y' (B.T x') v = B.g y' (B.T y' - B.T x') v := by
          simp only [map_sub, LinearMap.sub_apply]
        rw [hEq]
        have hb := B.hg_bound y' hy' (B.T y' - B.T x') v
        have hTlip := hηT_le y' hy' x' hx'_K (lt_of_lt_of_le hdy (min_le_left _ _))
        have hv1 : ‖v‖ ≤ ‖v‖ + 1 := by linarith
        have hm : B.Mg * ‖B.T y' - B.T x'‖ * ‖v‖ ≤
            B.Mg * (c₁ / (4 * B.Mg * (‖v‖ + 1))) * (‖v‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTlip (le_of_lt hBMg)) hv1
            (norm_nonneg _) (by positivity)
        have hEq2 : B.Mg * (c₁ / (4 * B.Mg * (‖v‖ + 1))) * (‖v‖ + 1) = c₁ / 4 := by field_simp
        rw [hEq2] at hm; linarith
      have hd3 : |B.g y' (B.T x') v - B.g x' (B.T x') v| ≤ c₁ / 4 := by
        have hl := B.hg_lip y' hy' x' hx'_K (B.T x') v
        have h1 : ‖B.T x'‖ ≤ ‖v‖ + 1 + MT := by linarith [hMT_le x' hx'_K, norm_nonneg v]
        have h2 : ‖v‖ ≤ ‖v‖ + 1 := by linarith
        have hm : B.Cg * ‖y' - x'‖ * ‖B.T x'‖ * ‖v‖ ≤
            B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT) * ‖y' - x'‖ := by
          calc B.Cg * ‖y' - x'‖ * ‖B.T x'‖ * ‖v‖
              = B.Cg * ‖y' - x'‖ * (‖B.T x'‖ * ‖v‖) := by ring
            _ ≤ B.Cg * ‖y' - x'‖ * ((‖v‖ + 1 + MT) * (‖v‖ + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
                  (by positivity)
            _ = B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT) * ‖y' - x'‖ := by ring
        have hbd := (lt_div_iff₀ (by positivity :
          0 < 4 * B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT))).mp hdy_c
        linarith
      linarith [(abs_le.mp hd1).1, (abs_le.mp hd2).1, (abs_le.mp hd3).1, hmv.2]
    exact ⟨le_of_lt (hBg ▸ hg1), by rw [← hBg, ← hBT]; exact hg2⟩
  let δy : ℝ := min ηT (c₁ / (4 * B.Cg * (‖v‖ + 1) * (‖v‖ + 1 + MT)))
  let δv : ℝ := min 1 (c₁ / (4 * B.Mg * (2 * ‖v‖ + 1 + MT)))
  have hδy : 0 < δy := by have := B.hCg; have := B.hMg; positivity
  have hδv : 0 < δv := by have := B.hMg; positivity
  have hr0 : 0 < 2 * B.r - ‖x₀ - B.z‖ := by
    have : ‖x₀ - B.z‖ < 2 * B.r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀.1
    linarith
  have hr1 : 0 < 2 * B.r - ‖x₁ - B.z‖ := by
    have : ‖x₁ - B.z‖ < 2 * B.r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁.1
    linarith
  constructor
  · let δL : ℝ := min (2 * B.r - ‖x₀ - B.z‖) (min δy (ε * δv))
    refine ⟨δL, lt_min hr0 (lt_min hδy (mul_pos hε hδv)), fun w hws hlt => ?_⟩
    let x' := e.toFun w
    let v' := ε⁻¹ • (x₁ - x')
    have hx'_K : x' ∈ K₂ := by
      refine ⟨?_, e.target_subset (e.mapsTo hws)⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖x' - x₀‖ < 2 * B.r - ‖x₀ - B.z‖ := lt_of_lt_of_le hlt (min_le_left _ _)
      have hEq : x' - B.z = (x' - x₀) + (x₀ - B.z) := by abel
      rw [hEq]; linarith [norm_add_le (x' - x₀) (x₀ - B.z)]
    have hmem_K : ∀ s ∈ Icc (0 : ℝ) ε, x' + (s - 0) • v' ∈ K₂ := fun s hs => by
      have hEq : x' + (s - 0) • v' = (1 - s / ε) • x' + (s / ε) • x₁ := by
        dsimp [v']; rw [sub_zero, smul_smul, div_eq_mul_inv]; module
      rw [hEq]
      have hθ : s / ε ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 (le_of_lt hε), (div_le_one hε).mpr hs.2⟩
      exact hconv hx'_K ⟨Metric.ball_subset_closedBall hx₁.1, hx₁.2⟩
        (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hvv' : ‖v' - v‖ < δv := by
      have hEq : v' - v = ε⁻¹ • (x₀ - x') := by
        dsimp [v']
        have hv_eq : v = ε⁻¹ • (x₁ - x₀) := by
          rw [hstep, inv_smul_smul₀ (ne_of_gt hε)]
        rw [hv_eq, ← smul_sub]; congr 1; abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, norm_sub_rev]
      have : ‖x' - x₀‖ < ε * δv :=
        lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
      exact (inv_mul_lt_iff₀ hε).mpr this
    have hpc := (pastCausal_of_chart_affine S he hε
      (fun s hs => hBsub (hmem_K s hs))
      (fun s hs => hpert (x₀ + s • v) (x' + (s - 0) • v') v' s hs (hmem_K s hs) rfl (by
        have hEq : (x' + (s - 0) • v') - (x₀ + s • v) = (1 - s / ε) • (x' - x₀) := by
          dsimp [v']
          have : x₁ = x₀ + ε • v := eq_add_of_sub_eq' hstep
          have hsub : x₁ - x' = ε • v - (x' - x₀) := by rw [this]; abel
          rw [hsub, sub_zero, smul_smul, smul_sub, smul_smul,
            inv_mul_cancel_right₀ (ne_of_gt hε), div_eq_mul_inv]; module
        rw [hEq, norm_smul, Real.norm_eq_abs]
        have hθ : |1 - s / ε| ≤ 1 := abs_le.mpr
          ⟨by linarith [(div_le_one hε).mpr hs.2], by linarith [div_nonneg hs.1 (le_of_lt hε)]⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hθ)
          (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))) hvv')).1
    refine ⟨_, hpc, by simp [x', e.left_inv w hws], ?_⟩
    dsimp [v']; rw [sub_zero, smul_inv_smul₀ (ne_of_gt hε), add_sub_cancel]
  · let δR : ℝ := min (2 * B.r - ‖x₁ - B.z‖) (min δy (ε * δv))
    refine ⟨δR, lt_min hr1 (lt_min hδy (mul_pos hε hδv)), fun w hws hlt => ?_⟩
    let x' := e.toFun w
    let v' := ε⁻¹ • (x' - x₀)
    have hx'_K : x' ∈ K₂ := by
      refine ⟨?_, e.target_subset (e.mapsTo hws)⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖x' - x₁‖ < 2 * B.r - ‖x₁ - B.z‖ := lt_of_lt_of_le hlt (min_le_left _ _)
      have hEq : x' - B.z = (x' - x₁) + (x₁ - B.z) := by abel
      rw [hEq]; linarith [norm_add_le (x' - x₁) (x₁ - B.z)]
    have hmem_K : ∀ s ∈ Icc (0 : ℝ) ε, x₀ + (s - 0) • v' ∈ K₂ := fun s hs => by
      have hEq : x₀ + (s - 0) • v' = (1 - s / ε) • x₀ + (s / ε) • x' := by
        dsimp [v']; rw [sub_zero, smul_smul, div_eq_mul_inv]; module
      rw [hEq]
      have hθ : s / ε ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 (le_of_lt hε), (div_le_one hε).mpr hs.2⟩
      exact hconv ⟨Metric.ball_subset_closedBall hx₀.1, hx₀.2⟩ hx'_K
        (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hvv' : ‖v' - v‖ < δv := by
      have hEq : v' - v = ε⁻¹ • (x' - x₁) := by
        dsimp [v']
        have hv_eq : v = ε⁻¹ • (x₁ - x₀) := by rw [hstep, inv_smul_smul₀ (ne_of_gt hε)]
        rw [hv_eq, ← smul_sub]; congr 1; abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
      have : ‖x' - x₁‖ < ε * δv :=
        lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
      exact (inv_mul_lt_iff₀ hε).mpr this
    have hpc := (pastCausal_of_chart_affine S he hε
      (fun s hs => hBsub (hmem_K s hs))
      (fun s hs => hpert (x₀ + s • v) (x₀ + (s - 0) • v') v' s hs (hmem_K s hs) rfl (by
        have hEq : (x₀ + (s - 0) • v') - (x₀ + s • v) = (s / ε) • (x' - x₁) := by
          dsimp [v']
          have hv_eq : v = ε⁻¹ • (x₁ - x₀) := by rw [hstep, inv_smul_smul₀ (ne_of_gt hε)]
          rw [hv_eq, sub_zero, smul_smul, smul_smul, div_eq_mul_inv]; module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1 (le_of_lt hε))]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hε).mpr hs.2))
          (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))) hvv')).1
    refine ⟨_, hpc, by simp, ?_⟩
    dsimp [v']; rw [sub_zero, smul_inv_smul₀ (ne_of_gt hε), add_sub_cancel, e.left_inv w hws]

lemma join_pastCausal_ge {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {p x q : M} {L₁ L₂ : ℝ}
    (h₁ : ∃ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = x ∧
      L₁ ≤ lorentzianLength S 0 1 c)
    (h₂ : ∃ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = x ∧ c 1 = q ∧
      L₂ ≤ lorentzianLength S 0 1 c) :
    ∃ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q ∧
      L₁ + L₂ ≤ lorentzianLength S 0 1 c := by
  rcases h₁ with ⟨c₁, hc₁, h10, h11, hL₁⟩
  rcases h₂ with ⟨c₂, hc₂, h20, h21, hL₂⟩
  rcases pastCausal_rescale hc₂ (show (1 : ℝ) < 2 by norm_num) with ⟨hc₂', h2a, h2b, h2l⟩
  rcases pastCausal_concat hc₁ hc₂' (h11.trans (h20.symm.trans h2a.symm)) with
    ⟨hc, ha, hb, hl⟩
  rcases pastCausal_rescale hc zero_lt_one with ⟨hcf, hf0, hf1, hfl⟩
  exact ⟨_, hcf, hf0.trans (ha.trans h10), hf1.trans (hb.trans (h2b.trans h21)),
    by linarith⟩

lemma seg_to_unit_ge {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SpacetimeWithTimelikeBoundary n M} {a b : ℝ} {c : ℝ → M}
    (hc : IsPiecewiseSmoothPastCausal S a b c) :
    ∃ c' : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c' ∧ c' 0 = c a ∧ c' 1 = c b ∧
      lorentzianLength S a b c ≤ lorentzianLength S 0 1 c' := by
  rcases pastCausal_rescale hc zero_lt_one with ⟨hcf, hf0, hf1, hfl⟩
  exact ⟨_, hcf, hf0, hf1, le_of_eq hfl.symm⟩

lemma curve_chart_lip_bound {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : SpacetimeWithTimelikeBoundary n M) {γ : ℝ → M}
    (hγ : IsPiecewiseSmoothPastCausal S 0 1 γ)
    {e : BoundaryChart n M} (he : e ∈ S.atlas) {z : Vec n} {R : ℝ}
    (hsubR : Metric.closedBall z R ∩ HalfSpace n ⊆ e.target) :
    ∃ Lγ > 0, ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → s₂ ≤ 1 →
      (∀ t ∈ Icc s₁ s₂, γ t ∈ e.source ∧ e.toFun (γ t) ∈ Metric.closedBall z R ∩ HalfSpace n) →
      (∫ t in Icc s₁ s₂, ‖derivWithin (e.toFun ∘ γ) (Icc s₁ s₂) t‖) ≤ Lγ * (s₂ - s₁) := by
  rcases hγ with ⟨k, pts, hp0, hpl, hpm, hseg⟩
  have hγ' : IsPiecewiseSmoothPastCausal S 0 1 γ := ⟨k, pts, hp0, hpl, hpm, hseg⟩
  let Ce : Set M := e.invFun '' (Metric.closedBall z R ∩ HalfSpace n)
  have hCe_cl : IsClosed Ce :=
    ((isCompact_closedBall_inter_halfSpace n z R).image_of_continuousOn
      (e.continuousOn_invFun.mono hsubR)).isClosed
  have hpiece : ∀ j : Fin (k + 1), ∃ Mj ≥ 0,
      ∀ t ∈ Icc (pts j.castSucc) (pts j.succ), γ t ∈ Ce →
        ‖derivWithin (e.toFun ∘ γ) (Icc (pts j.castSucc) (pts j.succ)) t‖ ≤ Mj := fun j => by
    let Qj := Icc (pts j.castSucc) (pts j.succ) ∩ γ ⁻¹' Ce
    have hQj_cl : IsClosed Qj := (hseg j).1.2.1.preimage_isClosed_of_isClosed isClosed_Icc hCe_cl
    have hQj_comp : IsCompact Qj := isCompact_Icc.of_isClosed_subset hQj_cl inter_subset_left
    have hQj_sub : Qj ⊆ Icc (pts j.castSucc) (pts j.succ) ∩ γ ⁻¹' e.source := fun t ht => by
      refine ⟨ht.1, ?_⟩
      rcases ht.2 with ⟨y, hy, hyw⟩
      change γ t ∈ e.source; rw [← hyw]; exact e.inv_mapsTo (hsubR hy)
    have hnc : ContinuousOn
        (fun t => ‖derivWithin (e.toFun ∘ γ) (Icc (pts j.castSucc) (pts j.succ)) t‖) Qj :=
      (continuous_norm.comp_continuousOn
        (continuousOn_derivWithin_smooth_piece S (hseg j).1 he)).mono hQj_sub
    by_cases hne : Qj.Nonempty
    · rcases hQj_comp.exists_isMaxOn hne hnc with ⟨tm, _, hmax⟩
      exact ⟨_, norm_nonneg _, fun t ht hCe => hmax ⟨ht, hCe⟩⟩
    · exact ⟨0, le_rfl, fun t ht hCe => (hne ⟨t, ht, hCe⟩).elim⟩
  choose Mj hMj_nn hMj_le using hpiece
  let Lγ : ℝ := 1 + ∑ j : Fin (k + 1), Mj j
  have hLγ : 0 < Lγ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => hMj_nn j)
  refine ⟨Lγ, hLγ, fun s₁ s₂ hs₁ hlt hs₂ hmem => ?_⟩
  have hrc := (pastCausal_restrict hγ' hs₁ hlt hs₂).1
  have hi := (pastCausal_chart_ftc_norm S hrc he fun t ht => (hmem t ht).1).1
  have hae : (fun t => ‖derivWithin (e.toFun ∘ γ) (Icc s₁ s₂) t‖)
      ≤ᵐ[volume.restrict (Icc s₁ s₂)] fun _ => Lγ := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hBn : volume (range pts) = 0 := (Set.finite_range pts).measure_zero volume
    refine measure_mono_null (fun t ht => ?_) hBn
    replace ht : t ∈ Icc _ _ ∧ ¬ _ := Classical.not_imp.mp ht
    by_contra hnot
    have hex : ∃ j : Fin (k + 1), t ≤ pts j.succ :=
      ⟨⟨k, Nat.lt_succ_self k⟩, by
        have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.ext rfl
        rw [this, hpl]; exact ht.1.2.trans hs₂⟩
    let S' := Finset.univ.filter fun j : Fin (k + 1) => t ≤ pts j.succ
    let j := Finset.min' S'
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hj2 : t < pts j.succ := lt_of_le_of_ne
      (Finset.mem_filter.mp (Finset.min'_mem S' _)).2 (fun he => hnot ⟨j.succ, he.symm⟩)
    have hj1 : pts j.castSucc < t := by
      refine lt_of_le_of_ne ?_ (fun he => hnot ⟨j.castSucc, he⟩)
      by_cases hj0 : j.1 = 0
      · have : j.castSucc = 0 := Fin.ext hj0; rw [this, hp0]; exact hs₁.trans ht.1.1
      · let jp : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
        have hltj : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
        have hgt : pts jp.succ < t := not_le.mp fun hle =>
          not_le.mpr hltj (Finset.min'_le S' jp (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hle⟩))
        have heq : jp.succ = j.castSucc := Fin.ext (by dsimp [jp]; omega)
        rw [heq] at hgt; exact le_of_lt hgt
    have hCet : γ t ∈ Ce :=
      ⟨e.toFun (γ t), (hmem t ht.1).2, e.left_inv _ (hmem t ht.1).1⟩
    have hMj_L : Mj j ≤ Lγ := by
      have := Finset.single_le_sum (fun i _ => hMj_nn i) (Finset.mem_univ j)
      dsimp [Lγ]; linarith
    have hlt' : max s₁ (pts j.castSucc) < min s₂ (pts j.succ) :=
      max_lt (lt_min hlt (lt_of_le_of_lt ht.1.1 hj2))
        (lt_min (lt_of_lt_of_le hj1 ht.1.2) (hpm j.castSucc_lt_succ))
    have htm : t ∈ Icc (max s₁ (pts j.castSucc)) (min s₂ (pts j.succ)) :=
      ⟨max_le ht.1.1 (le_of_lt hj1), le_min ht.1.2 (le_of_lt hj2)⟩
    have h1 := (smoothCurveOn_restrict (hseg j).1 (le_max_right _ _) hlt'
      (min_le_right _ _)).2 e he t htm (hmem t ht.1).1
    have h2 := (smoothCurveOn_restrict
      ((smoothCurveOn_restrict (hseg j).1 (le_max_right _ _) hlt' (min_le_right _ _)).1)
      le_rfl hlt' le_rfl).1
    clear h2
    have hset : Icc (max s₁ (pts j.castSucc)) (min s₂ (pts j.succ)) ∩
        Ioo (pts j.castSucc) (pts j.succ) =
        Icc s₁ s₂ ∩ Ioo (pts j.castSucc) (pts j.succ) := by
      ext u; exact ⟨fun h => ⟨⟨(le_max_left _ _).trans h.1.1,
          h.1.2.trans (min_le_left _ _)⟩, h.2⟩,
        fun h => ⟨⟨max_le h.1.1 (le_of_lt h.2.1), le_min h.1.2 (le_of_lt h.2.2)⟩, h.2⟩⟩
    have hnhds : Ioo (pts j.castSucc) (pts j.succ) ∈ nhds t := Ioo_mem_nhds hj1 hj2
    have hdeq : derivWithin (e.toFun ∘ γ) (Icc s₁ s₂) t =
        derivWithin (e.toFun ∘ γ) (Icc (pts j.castSucc) (pts j.succ)) t := by
      rw [← derivWithin_inter hnhds, ← hset, derivWithin_inter hnhds, h1]
    exact ht.2 (by rw [hdeq]; exact (hMj_le j t ⟨le_of_lt hj1, le_of_lt hj2⟩ hCet).trans hMj_L)
  have h1 := integral_mono_ae hi (integrableOn_const (by simp)) hae
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (le_of_lt hlt),
    smul_eq_mul, mul_comm] at h1
  exact h1

lemma chart_piecewise_affine_trim_ub {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) {e : BoundaryChart n M} (he : e ∈ S.atlas)
    (B : LocalBoxData n) (hBg : B.g = S.metric e) (hBT : B.T = S.timeOrient e)
    (hBsub : Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n ⊆ e.target)
    {Ttot : ℝ} {k : ℕ} {pts : Fin (k + 2) → ℝ} {vel : Fin (k + 1) → Vec n} {yt : ℝ → Vec n}
    (hp0 : pts 0 = 0) (hpl : pts (Fin.last (k + 1)) = Ttot) (hpm : StrictMono pts)
    (hyt_mem : ∀ s ∈ Icc 0 Ttot, yt s ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n)
    (hyt_seg : ∀ j : Fin (k + 1), ∀ s ∈ Icc (pts j.castSucc) (pts j.succ),
      yt s = yt (pts j.castSucc) + (s - pts j.castSucc) • vel j ∧
      B.g (yt s) (vel j) (vel j) < 0 ∧ 0 < B.g (yt s) (B.T (yt s)) (vel j))
    (j : Fin (k + 1)) {r₁ r₂ : ℝ}
    (hr₁ : pts j.castSucc ≤ r₁) (hlt : r₁ < r₂) (hr₂ : r₂ ≤ pts j.succ) :
    lorentzianLength S r₁ r₂ (e.invFun ∘ yt) ≤ (r₂ - r₁) * (Real.sqrt B.Mg * ‖vel j‖) := by
  let cyt : ℝ → M := e.invFun ∘ yt
  have hsub : Icc r₁ r₂ ⊆ Icc (pts j.castSucc) (pts j.succ) := Icc_subset_Icc hr₁ hr₂
  have hsub0 : Icc r₁ r₂ ⊆ Icc 0 Ttot := Icc_subset_Icc
    ((hp0 ▸ hpm.monotone (Fin.zero_le j.castSucc)).trans hr₁)
    (hr₂.trans (hpl ▸ hpm.monotone (Fin.le_last j.succ)))
  have hseg_r : ∀ s ∈ Icc r₁ r₂, yt s = yt r₁ + (s - r₁) • vel j := fun s hs => by
    rw [(hyt_seg j s (hsub hs)).1, (hyt_seg j r₁ (hsub ⟨le_rfl, le_of_lt hlt⟩)).1]; module
  have hvel_r : ∀ s ∈ Icc r₁ r₂, IsPastCausalVel S e (yt r₁ + (s - r₁) • vel j) (vel j) :=
    fun s hs => by
      rw [← hseg_r s hs]
      exact ⟨le_of_lt (hBg ▸ (hyt_seg j s (hsub hs)).2.1),
        by rw [← hBg, ← hBT]; exact (hyt_seg j s (hsub hs)).2.2⟩
  have haf := pastCausal_of_chart_affine S he hlt
    (fun s hs => by rw [← hseg_r s hs]; exact hBsub (hyt_mem s (hsub0 hs))) hvel_r
  have hleq : lorentzianLength S r₁ r₂ cyt =
      lorentzianLength S r₁ r₂ (fun s => e.invFun (yt r₁ + (s - r₁) • vel j)) := by
    dsimp [lorentzianLength]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hce : ∀ u ∈ Icc r₁ r₂, cyt u = e.invFun (yt r₁ + (u - r₁) • vel j) :=
      fun u hu => congr_arg e.invFun (hseg_r u hu)
    dsimp [lorentzianSpeed]
    have hdv : ∀ e' : BoundaryChart n M,
        derivWithin (e'.toFun ∘ cyt) (Icc r₁ r₂) s =
          derivWithin (e'.toFun ∘ fun u => e.invFun (yt r₁ + (u - r₁) • vel j))
            (Icc r₁ r₂) s := fun e' =>
      derivWithin_congr (fun u hu => congr_arg e'.toFun (hce u hu))
        (congr_arg e'.toFun (hce s hs))
    have hcs := hce s hs
    simp only [hdv, hcs]
  rw [hleq, haf.2]
  have hconst : (r₂ - r₁) * (Real.sqrt B.Mg * ‖vel j‖) =
      ∫ _ in r₁..r₂, Real.sqrt B.Mg * ‖vel j‖ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  have hgc : ContinuousOn
      (fun s => Real.sqrt (-(S.metric e (yt r₁ + (s - r₁) • vel j) (vel j) (vel j))))
      (Icc r₁ r₂) :=
    Real.continuous_sqrt.comp_continuousOn ((hBg ▸ B.hg_cont).comp
      ((continuousOn_const.add
        ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)).prodMk
        (continuousOn_const.prodMk continuousOn_const))
      fun s hs => ⟨hseg_r s hs ▸ hyt_mem s (hsub0 hs), trivial⟩).neg
  refine intervalIntegral.integral_mono_on (le_of_lt hlt)
    (hgc.intervalIntegrable_of_Icc (le_of_lt hlt)) intervalIntegrable_const fun s hs => ?_
  rw [← hseg_r s hs, ← hBg]
  have hbnd := (abs_le.mp (B.hg_bound _ (hyt_mem s (hsub0 hs)) (vel j) (vel j))).1
  have hle_g : -(B.g (yt s) (vel j) (vel j)) ≤ B.Mg * ‖vel j‖ ^ 2 := by
    linarith [show B.Mg * ‖vel j‖ * ‖vel j‖ = B.Mg * ‖vel j‖ ^ 2 by ring]
  exact (Real.sqrt_le_sqrt hle_g).trans (by
    rw [Real.sqrt_mul (le_of_lt B.hMg), Real.sqrt_sq (norm_nonneg _)])

lemma timeSeparation_strict_step {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    {S : SpacetimeWithTimelikeBoundary n M} (hgh : IsGloballyHyperbolic S)
    {p q₁ q₂ : M}
    (hpos : ∃ c₀ : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c₀ ∧ c₀ 0 = p ∧ c₀ 1 = q₁ ∧
      0 < lorentzianLength S 0 1 c₀)
    {γ₁ : ℝ → M} (hγ₁ : IsPiecewiseSmoothPastCausal S 0 1 γ₁)
    (hγ0 : γ₁ 0 = q₁) (hγ1 : γ₁ 1 = q₂) :
    timeSeparation S p q₁ < timeSeparation S p q₂ := by
  have hq₂_past : q₂ ∈ causalPast S q₁ := Or.inr ⟨γ₁, hγ₁, hγ0, hγ1⟩
  rcases diamond_maximizing_sequence hgh hpos hq₂_past with
    ⟨Lmax, ck, τk, α, Φ, hLmax_pos, hts_q₁, hck, hτk, hα_cont, hα0, hα1,
      hΦ_cont, hΦ_mono, hΦ0, hΦ1, hα_unif, hΦ_unif, harc_unif⟩
  suffices hgoal : ∃ (δ : ℝ) (c : ℝ → M), 0 < δ ∧
      IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q₂ ∧
      Lmax + δ ≤ lorentzianLength S 0 1 c by
    rcases hgoal with ⟨δ, c, hδ, hc, hc0, hc1, hlen⟩
    rw [hts_q₁]
    have hlt : ENNReal.ofReal Lmax < ENNReal.ofReal (Lmax + δ) :=
      ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
    exact lt_of_lt_of_le hlt
      ((ENNReal.ofReal_le_ofReal hlen).trans (le_sSup ⟨c, hc, hc0, hc1, rfl⟩))
  let Slt : Set ℝ := { u ∈ Icc (0 : ℝ) 1 | Φ u < Lmax }
  have h0_Slt : (0 : ℝ) ∈ Slt := ⟨⟨le_rfl, zero_le_one⟩, by rw [hΦ0]; exact hLmax_pos⟩
  have hSlt_bdd : BddAbove Slt := ⟨1, fun _ h => h.1.2⟩
  let m : ℝ := sSup Slt
  have hm_mem : m ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hSlt_bdd h0_Slt, csSup_le ⟨0, h0_Slt⟩ fun _ h => h.1.2⟩
  have hm_pos : 0 < m := by
    have hpre := (hΦ_cont 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
      ((isOpen_lt continuous_id continuous_const).mem_nhds (by rw [hΦ0]; exact hLmax_pos))
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
    let u₀ : ℝ := min 1 (δ / 2)
    have hu₀ : 0 < u₀ := lt_min zero_lt_one (half_pos hδ)
    have hu₀_Slt : u₀ ∈ Slt := ⟨⟨le_of_lt hu₀, min_le_left _ _⟩,
      hδs ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu₀]
              exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ),
        le_of_lt hu₀, min_le_left _ _⟩⟩
    exact lt_of_lt_of_le hu₀ (le_csSup hSlt_bdd hu₀_Slt)
  have hΦm : Φ m = Lmax := by
    refine le_antisymm (hΦ1 ▸ hΦ_mono hm_mem ⟨zero_le_one, le_rfl⟩ hm_mem.2) ?_
    by_contra hlt
    have hm_lt1 : m < 1 := lt_of_le_of_ne hm_mem.2 fun heq => hlt (by rw [heq, hΦ1])
    have hpre := (hΦ_cont m hm_mem).preimage_mem_nhdsWithin
      ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_of_not_ge hlt))
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
    let u₁ : ℝ := m + min ((1 - m) / 2) (δ / 2)
    have hu₁_gt : m < u₁ := by
      dsimp [u₁]; linarith [lt_min (half_pos (sub_pos.mpr hm_lt1)) (half_pos hδ)]
    have hu₁_mem : u₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (hm_pos.trans hu₁_gt), by
        dsimp [u₁]; linarith [min_le_left ((1 - m) / 2) (δ / 2)]⟩
    have hu₁_b : u₁ ∈ Metric.ball m δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu₁_gt)]
      dsimp [u₁]; linarith [min_le_right ((1 - m) / 2) (δ / 2)]
    exact not_le.mpr hu₁_gt (le_csSup hSlt_bdd ⟨hu₁_mem, hδs ⟨hu₁_b, hu₁_mem⟩⟩)
  have hΦ_lt_of_lt : ∀ a ∈ Ico (0 : ℝ) m, Φ a < Lmax := fun a ha => by
    by_contra hge
    have hub : ∀ u ∈ Slt, u ≤ a := fun u hu => by
      by_contra hgt
      have hle := hΦ_mono ⟨ha.1, (le_of_lt ha.2).trans hm_mem.2⟩ hu.1 (le_of_lt (not_le.mp hgt))
      linarith [hu.2]
    exact not_le.mpr ha.2 (csSup_le ⟨0, h0_Slt⟩ hub)
  have hαm_ne_q₂ : α m ≠ q₂ := by
    intro heq
    have hq_ne : q₁ ≠ q₂ := hγ0 ▸ hγ1 ▸ no_closed_past_causal hgh.1 hγ₁
    have hopen : IsOpen ({q₁}ᶜ : Set M) := isClosed_singleton.isOpen_compl
    rcases hgh.1 q₂ ({q₁}ᶜ) (hopen.mem_nhds hq_ne.symm) with ⟨V, hV, hVsub, hVsc⟩
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWo, hq₂W⟩
    rcases hα_unif m m W hm_mem.1 le_rfl hm_mem.2 hWo
      (fun u hu => by have : u = m := le_antisymm hu.2 hu.1; rwa [this, heq]) with ⟨N, hN⟩
    have hkm_V : ck N (τk N m) ∈ V := hWV (hN N le_rfl m ⟨le_rfl, le_rfl⟩)
    have hτm_lt1 : τk N m < 1 := lt_of_le_of_ne ((hτk N).2.2.2.2 hm_mem).2 fun h1 => by
      have : ck N (τk N m) = q₁ := by rw [h1, (hck N).2.2]
      exact hVsub hkm_V this
    have hrc1 := (pastCausal_restrict (hck N).1 ((hτk N).2.2.2.2 hm_mem).1 hτm_lt1 le_rfl).1
    rcases pastCausal_rescale hγ₁ (show (1 : ℝ) < 2 by norm_num) with ⟨hrc2, h2a, h2b, _⟩
    have hcat_all := pastCausal_concat hrc1 hrc2
      ((hck N).2.2.trans (hγ0.symm.trans h2a.symm))
    have hmid := hVsc (τk N m) 2 _ hcat_all.1
      (by rw [if_pos (le_of_lt hτm_lt1)]; exact hkm_V)
      (by rw [if_neg (show ¬ (2 : ℝ) ≤ 1 by norm_num), h2b, hγ1]; exact mem_of_mem_nhds hV)
      1 ⟨le_of_lt hτm_lt1, by norm_num⟩
    simp only [le_rfl, ↓reduceIte, (hck N).2.2, mem_compl_iff, mem_singleton_iff,
      not_true_eq_false] at hmid
  let β : ℝ → M := fun u => if u ≤ 1 then α u else γ₁ (u - 1)
  have hβ_cont : ContinuousOn β (Icc 0 2) := by
    have hc1 : ContinuousOn β (Icc 0 1) := hα_cont.congr fun u hu => if_pos hu.2
    have hshift_c : ContinuousOn (fun u : ℝ => u - 1) (Icc 1 2) :=
      (continuous_id.sub continuous_const).continuousOn
    have hc2 : ContinuousOn β (Icc 1 2) :=
      ((pastCausal_continuousOn hγ₁).comp hshift_c
        fun u (hu : u ∈ Icc (1 : ℝ) 2) => ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr
        fun u hu => by
          by_cases h : u ≤ 1
          · have hu1 : u = 1 := le_antisymm h hu.1; rw [hu1]
            change (if (1 : ℝ) ≤ 1 then α 1 else _) = γ₁ ((1 : ℝ) - 1)
            rw [if_pos le_rfl, sub_self, hα1, hγ0]
          · exact if_neg h
    rw [← Icc_union_Icc_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have hβm : β m = α m := if_pos hm_mem.2
  have hβ2 : β 2 = q₂ := by
    simp only [β, show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
      show (2 : ℝ) - 1 = 1 by norm_num, hγ1]
  let Seq : Set ℝ := { u ∈ Icc m 2 | β u = β m }
  have hm_Seq : m ∈ Seq := ⟨⟨le_rfl, by linarith [hm_mem.2]⟩, rfl⟩
  have hSeq_cl : IsClosed Seq :=
    (hβ_cont.mono (Icc_subset_Icc hm_mem.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  let m' : ℝ := sSup Seq
  have hm'_Seq : m' ∈ Seq := hSeq_cl.csSup_mem ⟨m, hm_Seq⟩ ⟨2, fun _ h => h.1.2⟩
  have hm'_lt2 : m' < 2 := lt_of_le_of_ne hm'_Seq.1.2 fun heq =>
    hαm_ne_q₂ (by rw [← hβm, ← hm'_Seq.2, heq, hβ2])
  have hβ_ne : ∀ b ∈ Ioc m' 2, β b ≠ β m' := fun b hb heq =>
    not_le.mpr hb.1 (le_csSup ⟨2, fun _ h => h.1.2⟩
      ⟨⟨hm'_Seq.1.1.trans (le_of_lt hb.1), hb.2⟩, heq.trans hm'_Seq.2⟩)
  let p₀ : M := β m
  rcases S.cover p₀ with ⟨e, he, hp₀⟩
  rcases exists_localBoxData S he hp₀ with ⟨B, hBg, hBT, hBz, _, hBsub⟩
  have hsub_r : Metric.closedBall B.z B.r ∩ HalfSpace n ⊆ e.target := fun x hx =>
    hBsub ⟨Metric.closedBall_subset_closedBall (by linarith [B.hr]) hx.1, hx.2⟩
  rcases harc_unif e he B.z B.r hsub_r with ⟨Lα, hLα, harc_α⟩
  rcases curve_chart_lip_bound S hγ₁ he hsub_r with ⟨Lγ, hLγ, harc_γ⟩
  let L₀ : ℝ := max Lα Lγ
  have hL₀ : 0 < L₀ := lt_max_of_lt_left hLα
  let Whalf : Set M := e.source ∩ e.toFun ⁻¹' Metric.ball B.z (B.r / 2)
  have hWh_open : IsOpen Whalf :=
    e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
  have hp₀_Wh : p₀ ∈ Whalf :=
    ⟨hp₀, by rw [mem_preimage, ← hBz]; exact Metric.mem_ball_self (half_pos B.hr)⟩
  have hWh_r : ∀ w ∈ Whalf,
      w ∈ e.source ∧ e.toFun w ∈ Metric.closedBall B.z B.r ∩ HalfSpace n := fun w hw =>
    ⟨hw.1, Metric.closedBall_subset_closedBall (by linarith [B.hr])
      (Metric.ball_subset_closedBall hw.2), e.target_subset (e.mapsTo hw.1)⟩
  let hcap : ℝ := B.κ / (8 * B.Cg * L₀)
  have hhcap : 0 < hcap := by have := B.hκ; have := B.hCg; positivity
  have ha_ex : ∃ a ∈ Ico (0 : ℝ) m, m - a ≤ hcap ∧ ∀ u ∈ Icc a m, α u ∈ Whalf := by
    have hpre := (hα_cont m hm_mem).preimage_mem_nhdsWithin (hWh_open.mem_nhds (hβm ▸ hp₀_Wh))
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
    let d := min m (min hcap (δ / 2))
    have hd : 0 < d := lt_min hm_pos (lt_min hhcap (half_pos hδ))
    refine ⟨m - d, ⟨by linarith [min_le_left m (min hcap (δ / 2))], by linarith⟩,
      by linarith [(min_le_right m _).trans (min_le_left hcap (δ / 2))], fun u hu => ?_⟩
    have hd_δ : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact hδs ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
      ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      ⟨by linarith [hu.1, min_le_left m (min hcap (δ / 2))], hu.2.trans hm_mem.2⟩⟩
  rcases ha_ex with ⟨a, ha_mem, ha_cap, ha_Wh⟩
  have hb_ex : ∃ b ∈ Ioc m' 2, b - m' ≤ hcap ∧ (m' < 1 → b < 1) ∧
      ∀ u ∈ Icc m' b, β u ∈ Whalf := by
    have hm'_02 : m' ∈ Icc (0 : ℝ) 2 := ⟨hm_mem.1.trans hm'_Seq.1.1, hm'_Seq.1.2⟩
    have hpre := (hβ_cont m' hm'_02).preimage_mem_nhdsWithin
      (hWh_open.mem_nhds (hm'_Seq.2.symm ▸ hp₀_Wh))
    rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨δ, hδ, hδs⟩
    let step_ub : ℝ := if m' < 1 then (1 - m') / 2 else 2 - m'
    have hsub_pos : 0 < step_ub := by
      dsimp [step_ub]; split_ifs with h <;> linarith
    let d := min step_ub (min hcap (δ / 2))
    have hd : 0 < d := lt_min hsub_pos (lt_min hhcap (half_pos hδ))
    have hd_ub : d ≤ step_ub := min_le_left _ _
    have hb_le2 : m' + d ≤ 2 := by
      dsimp [step_ub] at hd_ub; split_ifs at hd_ub with h <;> linarith
    refine ⟨m' + d, ⟨by linarith, hb_le2⟩,
      by linarith [(min_le_right step_ub _).trans (min_le_left hcap (δ / 2))],
      fun hlt1 => by have : step_ub = (1 - m') / 2 := if_pos hlt1; linarith,
      fun u hu => ?_⟩
    have hd_δ : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact hδs ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
      ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      ⟨hm'_02.1.trans hu.1, hu.2.trans hb_le2⟩⟩
  rcases hb_ex with ⟨b, hb_mem, hb_cap, hb_lt1, hb_Wh⟩
  have hα_chord : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ < u₂ → u₂ ≤ 1 →
      u₂ - u₁ ≤ B.κ / (4 * B.Cg * L₀) →
      (∀ u ∈ Icc u₁ u₂, α u ∈ Whalf) →
      ‖e.toFun (α u₂) - e.toFun (α u₁)‖ ≤ L₀ * (u₂ - u₁) ∧
      (let w := (u₂ - u₁)⁻¹ • (e.toFun (α u₂) - e.toFun (α u₁)) +
          (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀;
        B.g (e.toFun (α u₁)) w w ≤ 0 ∧
        0 ≤ B.g (e.toFun (α u₁)) (B.T (e.toFun (α u₁))) w ∧
        Φ u₂ - Φ u₁ ≤ (u₂ - u₁) * Real.sqrt (-(B.g (e.toFun (α u₁)) w w))) := by
    intro u₁ u₂ hu₁ hlt hu₂ hsm hWh
    rcases hα_unif u₁ u₂ Whalf hu₁ (le_of_lt hlt) hu₂ hWh_open hWh with ⟨N₀, hN₀⟩
    have hstep_k : ∀ k ≥ N₀,
        let x₁ := e.toFun (ck k (τk k u₁))
        let x₂ := e.toFun (ck k (τk k u₂))
        let w := (u₂ - u₁)⁻¹ • (x₂ - x₁) + (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀
        ‖x₂ - x₁‖ ≤ L₀ * (u₂ - u₁) ∧
        B.g x₁ w w ≤ 0 ∧ 0 ≤ B.g x₁ (B.T x₁) w ∧
        lorentzianLength S 0 (τk k u₂) (ck k) - lorentzianLength S 0 (τk k u₁) (ck k) ≤
          (u₂ - u₁) * Real.sqrt (-(B.g x₁ w w)) := by
      intro k hk
      have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁, le_of_lt (hlt.trans_le hu₂)⟩
      have hu₂I : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₁.trans (le_of_lt hlt), hu₂⟩
      have hτ_lt : τk k u₁ < τk k u₂ := (hτk k).2.2.1 hu₁I hu₂I hlt
      have hmem_r : ∀ t ∈ Icc (τk k u₁) (τk k u₂),
          ck k t ∈ e.source ∧ e.toFun (ck k t) ∈ Metric.closedBall B.z B.r ∩ HalfSpace n := by
        intro t ht
        rcases intermediate_value_Icc (le_of_lt hlt)
          ((hτk k).2.2.2.1.mono (Icc_subset_Icc hu₁ hu₂)) ht with ⟨u, hu, rfl⟩
        exact hWh_r _ (hN₀ k hk u hu)
      have hmem_2r : ∀ t ∈ Icc (τk k u₁) (τk k u₂),
          ck k t ∈ e.source ∧
            e.toFun (ck k t) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun t ht =>
        ⟨(hmem_r t ht).1, Metric.closedBall_subset_closedBall (by linarith [B.hr])
          (hmem_r t ht).2.1, (hmem_r t ht).2.2⟩
      have harc : (∫ t in Icc (τk k u₁) (τk k u₂),
          ‖derivWithin (e.toFun ∘ ck k) (Icc (τk k u₁) (τk k u₂)) t‖) ≤ L₀ * (u₂ - u₁) :=
        (harc_α k u₁ u₂ hu₁ hlt hu₂ hmem_r).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (sub_pos.mpr hlt)))
      have hrc := (pastCausal_restrict (hck k).1 ((hτk k).2.2.2.2 hu₁I).1 hτ_lt
        ((hτk k).2.2.2.2 hu₂I).2).1
      have hlip := (pastCausal_chart_ftc_norm S hrc he fun t ht => (hmem_r t ht).1).2.trans harc
      have hch := box_chord_law S he B hBg hBT hrc hL₀ (sub_pos.mpr hlt) hsm hmem_2r harc
      have hlen_eq : lorentzianLength S 0 (τk k u₂) (ck k) -
          lorentzianLength S 0 (τk k u₁) (ck k) =
          lorentzianLength S (τk k u₁) (τk k u₂) (ck k) := by
        have ht1 := (hτk k).2.2.2.2 hu₁I; have ht2 := (hτk k).2.2.2.2 hu₂I
        have hrc2 := (pastCausal_restrict (hck k).1 le_rfl (lt_of_le_of_lt ht1.1 hτ_lt) ht2.2).1
        linarith [lorentzianLength_split hrc2 ht1.1 (le_of_lt hτ_lt)]
      exact ⟨hlip, hch.1, hch.2.1, hlen_eq.symm ▸ hch.2.2⟩
    have hto_lim : ∀ u ∈ Icc u₁ u₂,
        Tendsto (fun k => e.toFun (ck k (τk k u))) atTop (nhds (e.toFun (α u))) := by
      intro u hu
      have hαs : α u ∈ e.source := (hWh u hu).1
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hUo : IsOpen (e.source ∩ e.toFun ⁻¹' Metric.ball (e.toFun (α u)) ε) :=
        e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
      rcases hα_unif u u _ (hu₁.trans hu.1) le_rfl (hu.2.trans hu₂) hUo
        (fun v hv => by have : v = u := le_antisymm hv.2 hv.1
                        rw [this]; exact ⟨hαs, Metric.mem_ball_self hε⟩) with ⟨N, hN⟩
      exact ⟨N, fun k hk => (hN k hk u ⟨le_rfl, le_rfl⟩).2⟩
    have hx1_t := hto_lim u₁ ⟨le_rfl, le_of_lt hlt⟩
    have hx2_t := hto_lim u₂ ⟨le_of_lt hlt, le_rfl⟩
    have hw_t : Tendsto (fun k => (u₂ - u₁)⁻¹ •
        (e.toFun (ck k (τk k u₂)) - e.toFun (ck k (τk k u₁))) +
        (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀) atTop
        (nhds ((u₂ - u₁)⁻¹ • (e.toFun (α u₂) - e.toFun (α u₁)) +
          (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀)) :=
      ((hx2_t.sub hx1_t).const_smul _).add tendsto_const_nhds
    have hx1_K : ∀ᶠ k in atTop,
        e.toFun (ck k (τk k u₁)) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
      Filter.eventually_atTop.mpr ⟨N₀, fun k hk => by
        have h := hWh_r _ (hN₀ k hk u₁ ⟨le_rfl, le_of_lt hlt⟩)
        exact ⟨Metric.closedBall_subset_closedBall (by linarith [B.hr]) h.2.1, h.2.2⟩⟩
    have hα1_K : e.toFun (α u₁) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := by
      have h := hWh_r _ (hWh u₁ ⟨le_rfl, le_of_lt hlt⟩)
      exact ⟨Metric.closedBall_subset_closedBall (by linarith [B.hr]) h.2.1, h.2.2⟩
    have hgww_t : Tendsto (fun k => B.g (e.toFun (ck k (τk k u₁)))
        ((u₂ - u₁)⁻¹ • (e.toFun (ck k (τk k u₂)) - e.toFun (ck k (τk k u₁))) +
          (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀)
        ((u₂ - u₁)⁻¹ • (e.toFun (ck k (τk k u₂)) - e.toFun (ck k (τk k u₁))) +
          (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀)) atTop
        (nhds (B.g (e.toFun (α u₁))
          ((u₂ - u₁)⁻¹ • (e.toFun (α u₂) - e.toFun (α u₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀)
          ((u₂ - u₁)⁻¹ • (e.toFun (α u₂) - e.toFun (α u₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀))) :=
      (B.hg_cont _ ⟨hα1_K, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hx1_t.prodMk_nhds (hw_t.prodMk_nhds hw_t),
          hx1_K.mono fun _ h => ⟨h, trivial⟩⟩)
    have hT_t : Tendsto (fun k => B.T (e.toFun (ck k (τk k u₁)))) atTop
        (nhds (B.T (e.toFun (α u₁)))) :=
      (B.hT_cont _ hα1_K).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx1_t, hx1_K⟩)
    have hgTw_t : Tendsto (fun k => B.g (e.toFun (ck k (τk k u₁)))
        (B.T (e.toFun (ck k (τk k u₁))))
        ((u₂ - u₁)⁻¹ • (e.toFun (ck k (τk k u₂)) - e.toFun (ck k (τk k u₁))) +
          (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀)) atTop
        (nhds (B.g (e.toFun (α u₁)) (B.T (e.toFun (α u₁)))
          ((u₂ - u₁)⁻¹ • (e.toFun (α u₂) - e.toFun (α u₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * (u₂ - u₁)) • B.w₀))) :=
      (B.hg_cont _ ⟨hα1_K, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hx1_t.prodMk_nhds (hT_t.prodMk_nhds hw_t),
          hx1_K.mono fun _ h => ⟨h, trivial⟩⟩)
    have hΦ_t : ∀ u ∈ Icc (0 : ℝ) 1,
        Tendsto (fun k => lorentzianLength S 0 (τk k u) (ck k)) atTop (nhds (Φ u)) :=
      fun u hu => Metric.tendsto_atTop.mpr fun ε hε =>
        let ⟨N, hN⟩ := hΦ_unif ε hε
        ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk u hu⟩
    have hev := Filter.eventually_atTop.mpr ⟨N₀, hstep_k⟩
    refine ⟨le_of_tendsto (hx2_t.sub hx1_t).norm (hev.mono fun _ h => h.1),
      le_of_tendsto hgww_t (hev.mono fun _ h => h.2.1),
      ge_of_tendsto hgTw_t (hev.mono fun _ h => h.2.2.1),
      le_of_tendsto_of_tendsto
        ((hΦ_t u₂ ⟨hu₁.trans (le_of_lt hlt), hu₂⟩).sub
          (hΦ_t u₁ ⟨hu₁, le_of_lt (hlt.trans_le hu₂)⟩))
        (((Real.continuous_sqrt.continuousAt.tendsto.comp hgww_t.neg)).const_mul (u₂ - u₁))
        (hev.mono fun _ h => h.2.2.2)⟩
  let T₁ : ℝ := m - a
  let T₂ : ℝ := b - m'
  have hT₁ : 0 < T₁ := sub_pos.mpr ha_mem.2
  have hT₂ : 0 < T₂ := sub_pos.mpr hb_mem.1
  have hTsum : T₁ + T₂ ≤ B.κ / (4 * B.Cg * L₀) := by
    have : hcap + hcap = B.κ / (4 * B.Cg * L₀) := by dsimp [hcap]; ring
    dsimp [T₁, T₂]; linarith
  let A : ℝ := Lmax - Φ a
  have hA : 0 < A := sub_pos.mpr (hΦ_lt_of_lt a ha_mem)
  let y : ℝ → Vec n := fun s =>
    if s ≤ T₁ then e.toFun (α (a + s)) else e.toFun (β (m' + (s - T₁)))
  have haT₁ : a + T₁ = m := by dsimp [T₁]; ring
  have hm'T₂ : m' + T₂ = b := by dsimp [T₂]; ring
  clear hcap hhcap ha_cap hb_cap harc_α harc_unif hβ_cont hSeq_cl hαm_ne_q₂ hΦ_lt_of_lt
  have hy_left : ∀ s ∈ Icc 0 T₁, y s = e.toFun (α (a + s)) ∧ α (a + s) ∈ Whalf :=
    fun s hs => ⟨if_pos hs.2, ha_Wh (a + s) ⟨by linarith only [hs.1],
      by linarith only [hs.2, haT₁]⟩⟩
  have hy_right : ∀ s ∈ Icc T₁ (T₁ + T₂),
      y s = e.toFun (β (m' + (s - T₁))) ∧ β (m' + (s - T₁)) ∈ Whalf := fun s hs => by
    refine ⟨?_, hb_Wh _ ⟨by linarith only [hs.1], by linarith only [hs.2, hm'T₂]⟩⟩
    by_cases h : s ≤ T₁
    · have heq : s = T₁ := le_antisymm h hs.1
      change y s = e.toFun (β (m' + (s - T₁)))
      rw [heq]; dsimp only [y]; rw [if_pos le_rfl, sub_self, add_zero, haT₁, hm'_Seq.2, hβm]
    · exact if_neg h
  have hy_opq : ∃ y' : ℝ → Vec n,
      (∀ s ∈ Icc 0 T₁, y' s = e.toFun (α (a + s)) ∧ α (a + s) ∈ Whalf) ∧
      (∀ s ∈ Icc T₁ (T₁ + T₂), y' s = e.toFun (β (m' + (s - T₁))) ∧
        β (m' + (s - T₁)) ∈ Whalf) := ⟨y, hy_left, hy_right⟩
  clear hy_left hy_right y
  rcases hy_opq with ⟨y, hy_left, hy_right⟩
  clear h0_Slt hSlt_bdd hm_Seq
  have hy_mem : ∀ s ∈ Icc 0 (T₁ + T₂), y s ∈ Metric.closedBall B.z B.r ∩ HalfSpace n := by
    intro s hs
    by_cases h : s ≤ T₁
    · rcases hy_left s ⟨hs.1, h⟩ with ⟨heq, hw⟩; rw [heq]; exact (hWh_r _ hw).2
    · rcases hy_right s ⟨le_of_not_ge h, hs.2⟩ with ⟨heq, hw⟩; rw [heq]; exact (hWh_r _ hw).2
  have hy_right_chord : ∀ s t : ℝ, T₁ ≤ s → s < t → t ≤ T₁ + T₂ →
      ‖y t - y s‖ ≤ L₀ * (t - s) ∧
      (let w := (t - s)⁻¹ • (y t - y s) + (B.Cg * L₀ ^ 2 / B.κ * (t - s)) • B.w₀;
        B.g (y s) w w ≤ 0 ∧ 0 ≤ B.g (y s) (B.T (y s)) w) := by
    intro s t hs hlt ht
    have hsm : t - s ≤ B.κ / (4 * B.Cg * L₀) := by linarith
    rw [(hy_right s ⟨hs, le_of_lt (hlt.trans_le ht)⟩).1,
      (hy_right t ⟨hs.trans (le_of_lt hlt), ht⟩).1]
    by_cases hm'1 : m' < 1
    · have hb1 : b < 1 := hb_lt1 hm'1
      let u₁ := m' + (s - T₁); let u₂ := m' + (t - T₁)
      have hu₁_le1 : u₁ ≤ 1 := by dsimp [u₁]; dsimp [T₂] at ht; linarith
      have hu₂_le1 : u₂ ≤ 1 := by dsimp [u₂]; dsimp [T₂] at ht; linarith
      have hβ1 : β u₁ = α u₁ := if_pos hu₁_le1
      have hβ2' : β u₂ = α u₂ := if_pos hu₂_le1
      have hdiff : u₂ - u₁ = t - s := by dsimp [u₁, u₂]; ring
      have hc := hα_chord u₁ u₂ (by dsimp [u₁]; linarith [hm_mem.1, hm'_Seq.1.1])
        (by linarith) hu₂_le1 (by rwa [hdiff]) (fun u hu => by
          have : β u = α u := if_pos (hu.2.trans hu₂_le1)
          have hu1' : m' + (s - T₁) ≤ u := hu.1
          have hu2' : u ≤ m' + (t - T₁) := hu.2
          rw [← this]; exact hb_Wh u ⟨by linarith only [hs, hu1'],
            by linarith only [ht, hm'T₂, hu2']⟩)
      rw [hβ1, hβ2']; rw [hdiff] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · have hm'ge : 1 ≤ m' := not_lt.mp hm'1
      let s₁ := m' + (s - T₁) - 1; let s₂ := m' + (t - T₁) - 1
      have hdiff : s₂ - s₁ = t - s := by dsimp [s₁, s₂]; ring
      have hs₁_0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith only [hm'ge, hs]
      have hb2_le : b ≤ 2 := hb_mem.2
      have hs₂_1 : s₂ ≤ 1 := by dsimp only [s₂]; linarith only [ht, hm'T₂, hb2_le]
      have hβ_eq : ∀ r ∈ Icc s₁ s₂, β (r + 1) = γ₁ r := fun r hr => by
        dsimp only [β]
        by_cases h : r + 1 ≤ 1
        · have hr0 : r = 0 := le_antisymm (by linarith only [h]) (hs₁_0.trans hr.1)
          rw [if_pos h, hr0, hγ0, zero_add, hα1]
        · rw [if_neg h, add_sub_cancel_right]
      have hmem_r : ∀ r ∈ Icc s₁ s₂,
          γ₁ r ∈ e.source ∧ e.toFun (γ₁ r) ∈ Metric.closedBall B.z B.r ∩ HalfSpace n := by
        intro r hr
        rw [← hβ_eq r hr]
        have hr1 : m' + (s - T₁) - 1 ≤ r := hr.1
        have hr2 : r ≤ m' + (t - T₁) - 1 := hr.2
        exact hWh_r _ (hb_Wh (r + 1) ⟨by linarith only [hs, hr1],
          by linarith only [ht, hm'T₂, hr2]⟩)
      have hmem_2r : ∀ r ∈ Icc s₁ s₂,
          γ₁ r ∈ e.source ∧ e.toFun (γ₁ r) ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n :=
        fun r hr => ⟨(hmem_r r hr).1, Metric.closedBall_subset_closedBall (by linarith [B.hr])
          (hmem_r r hr).2.1, (hmem_r r hr).2.2⟩
      have hs₁_lt : s₁ < s₂ := by linarith only [hdiff, hlt]
      have hrc := (pastCausal_restrict hγ₁ hs₁_0 hs₁_lt hs₂_1).1
      have harc : (∫ r in Icc s₁ s₂, ‖derivWithin (e.toFun ∘ γ₁) (Icc s₁ s₂) r‖) ≤
          L₀ * (t - s) := by
        have h1 := harc_γ s₁ s₂ hs₁_0 hs₁_lt hs₂_1 hmem_r
        rw [hdiff] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right Lα Lγ)
          (le_of_lt (sub_pos.mpr hlt)))
      have hlip := (pastCausal_chart_ftc_norm S hrc he fun r hr => (hmem_r r hr).1).2.trans harc
      have hch := box_chord_law S he B hBg hBT hrc hL₀ (sub_pos.mpr hlt) hsm hmem_2r harc
      have he1 : β (m' + (s - T₁)) = γ₁ s₁ := by
        have := hβ_eq s₁ ⟨le_rfl, by linarith⟩
        rwa [show s₁ + 1 = m' + (s - T₁) by dsimp [s₁]; ring] at this
      have he2 : β (m' + (t - T₁)) = γ₁ s₂ := by
        have := hβ_eq s₂ ⟨by linarith, le_rfl⟩
        rwa [show s₂ + 1 = m' + (t - T₁) by dsimp [s₂]; ring] at this
      rw [he1, he2]; exact ⟨hlip, hch.1, hch.2.1⟩
  have hy_left_chord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T₁ →
      ‖y t - y s‖ ≤ L₀ * (t - s) ∧
      (let w := (t - s)⁻¹ • (y t - y s) + (B.Cg * L₀ ^ 2 / B.κ * (t - s)) • B.w₀;
        B.g (y s) w w ≤ 0 ∧ 0 ≤ B.g (y s) (B.T (y s)) w ∧
        Φ (a + t) - Φ (a + s) ≤ (t - s) * Real.sqrt (-(B.g (y s) w w))) := by
    intro s t hs hlt ht
    rw [(hy_left s ⟨hs, le_of_lt (hlt.trans_le ht)⟩).1,
      (hy_left t ⟨hs.trans (le_of_lt hlt), ht⟩).1]
    have hdiff : (a + t) - (a + s) = t - s := by ring
    have hc := hα_chord (a + s) (a + t) (by linarith [ha_mem.1]) (by linarith)
      (by dsimp [T₁] at ht; linarith [hm_mem.2]) (by rw [hdiff]; linarith)
      (fun u hu => ha_Wh u ⟨by linarith [hu.1], by dsimp [T₁] at ht; linarith [hu.2]⟩)
    rw [hdiff] at hc; exact hc
  have hy_lip : ∀ s ∈ Icc 0 (T₁ + T₂), ∀ t ∈ Icc 0 (T₁ + T₂), ‖y t - y s‖ ≤ L₀ * |t - s| := by
    have hord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T₁ + T₂ → ‖y t - y s‖ ≤ L₀ * (t - s) := by
      intro s t hs hlt ht
      by_cases ht1 : t ≤ T₁
      · exact (hy_left_chord s t hs hlt ht1).1
      · by_cases hs1 : T₁ ≤ s
        · exact (hy_right_chord s t hs1 hlt ht).1
        · have h1 := (hy_left_chord s T₁ hs (not_le.mp hs1) le_rfl).1
          have h2 := (hy_right_chord T₁ t le_rfl (not_le.mp ht1) ht).1
          have hEq : y t - y s = (y t - y T₁) + (y T₁ - y s) := by abel
          rw [hEq]; linarith [norm_add_le (y t - y T₁) (y T₁ - y s)]
    intro s hs t ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hord s t hs.1 hlt ht.2
    · simp
    · rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
      exact hord t s ht.1 hgt hs.2
  have hy_chord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T₁ + T₂ →
      let w := (t - s)⁻¹ • (y t - y s) + (B.Cg * L₀ ^ 2 / B.κ * (t - s)) • B.w₀
      B.g (y s) w w ≤ 0 ∧ 0 ≤ B.g (y s) (B.T (y s)) w := by
    intro s t hs hlt ht
    by_cases ht1 : t ≤ T₁
    · have h := (hy_left_chord s t hs hlt ht1).2; exact ⟨h.1, h.2.1⟩
    · by_cases hs1 : T₁ ≤ s
      · exact (hy_right_chord s t hs1 hlt ht).2
      · have h1 := hy_left_chord s T₁ hs (not_le.mp hs1) le_rfl
        have h2 := hy_right_chord T₁ t le_rfl (not_le.mp ht1) ht
        have hd : (T₁ - s) + (t - T₁) = t - s := by ring
        have h2r : ∀ r ∈ Icc 0 (T₁ + T₂),
            y r ∈ Metric.closedBall B.z (2 * B.r) ∩ HalfSpace n := fun r hr =>
          ⟨Metric.closedBall_subset_closedBall (by linarith [B.hr]) (hy_mem r hr).1,
            (hy_mem r hr).2⟩
        have hst := B.straddle_chord hL₀ (sub_pos.mpr (not_le.mp hs1))
          (sub_pos.mpr (not_le.mp ht1)) (by rw [hd]; linarith)
          (h2r s ⟨hs, le_of_lt (hlt.trans_le ht)⟩) (h2r T₁ ⟨le_of_lt hT₁, by linarith⟩)
          h1.1 h2.1 ⟨h1.2.1, h1.2.2.1⟩ h2.2
        simpa only [hd] using hst
  have hy_disp : y (T₁ + T₂) ≠ y T₁ := by
    rcases hy_right (T₁ + T₂) ⟨by linarith, le_rfl⟩ with ⟨he2, hw2⟩
    rcases hy_right T₁ ⟨le_rfl, by linarith⟩ with ⟨he1, hw1⟩
    rw [he2, he1, show m' + (T₁ + T₂ - T₁) = b by dsimp [T₂]; ring,
      show m' + (T₁ - T₁) = m' by ring]
    intro hEq
    have hb_s : β b ∈ e.source := by
      simpa only [show m' + (T₁ + T₂ - T₁) = b by dsimp [T₂]; ring] using hw2.1
    have hm'_s : β m' ∈ e.source := by
      simpa only [show m' + (T₁ - T₁) = m' by ring] using hw1.1
    have := congr_arg e.invFun hEq
    rw [e.left_inv _ hb_s, e.left_inv _ hm'_s] at this
    exact hβ_ne b hb_mem this
  have hy_len : ∀ M : ℕ,
      let h₁ := T₁ / (M + 1 : ℝ)
      A ≤ ∑ j : Fin (M + 1),
        h₁ * Real.sqrt (-(B.g (y ((j.1 : ℝ) * h₁))
          (h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * h₁) • B.w₀)
          (h₁⁻¹ • (y (((j.1 : ℝ) + 1) * h₁) - y ((j.1 : ℝ) * h₁)) +
            (B.Cg * L₀ ^ 2 / B.κ * h₁) • B.w₀))) := by
    intro M h₁
    have hMp : 0 < (M + 1 : ℝ) := by positivity
    have hh₁ : 0 < h₁ := div_pos hT₁ hMp
    have htel : A = ∑ j : Fin (M + 1),
        (Φ (a + ((j.1 : ℝ) + 1) * h₁) - Φ (a + (j.1 : ℝ) * h₁)) := by
      have h := fin_sum_telescope (fun i : Fin (M + 2) => Φ (a + (i.1 : ℝ) * h₁))
      have h0 : a + ((0 : Fin (M + 2)).1 : ℝ) * h₁ = a := by simp
      have hl : a + ((Fin.last (M + 1)).1 : ℝ) * h₁ = m := by
        simp only [Fin.val_last]; push_cast; dsimp [h₁, T₁]
        rw [mul_div_cancel₀ _ (ne_of_gt hMp)]; ring
      rw [h0, hl, hΦm] at h
      dsimp [A]; rw [← h]
      refine Finset.sum_congr rfl fun j _ => by simp [Fin.val_succ, Fin.val_castSucc]
    rw [htel]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_le : ((j.1 : ℝ) + 1) * h₁ ≤ T₁ := by
      have h1 : (j.1 : ℝ) + 1 ≤ (M + 1 : ℝ) := by exact_mod_cast j.2
      dsimp [h₁]; rw [← mul_div_assoc, div_le_iff₀ hMp, mul_comm T₁]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hT₁)
    have hdiff : ((j.1 : ℝ) + 1) * h₁ - (j.1 : ℝ) * h₁ = h₁ := by ring
    have hc := (hy_left_chord ((j.1 : ℝ) * h₁) (((j.1 : ℝ) + 1) * h₁)
      (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hh₁)) (by linarith) hj_le).2.2.2
    simpa only [hdiff] using hc
  rcases B.exists_strictly_longer_piecewise_affine hL₀ hT₁ hT₂ hA hTsum
    hy_mem hy_lip hy_chord hy_disp hy_len with
    ⟨δ, k, pts, vel, yt, hδ, hp0, hpl, hpm, hyt0, hyt_end, hyt_mem, hyt_seg, hyt_len⟩
  have hy0_dist : dist (y 0) B.z ≤ B.r := (hy_mem 0 ⟨le_rfl, by linarith⟩).1
  have hy0_h : y 0 ∈ HalfSpace n := (hy_mem 0 ⟨le_rfl, by linarith⟩).2
  have hy0_eq : y 0 = e.toFun (α a) := by
    rw [(hy_left 0 ⟨le_rfl, le_of_lt hT₁⟩).1, add_zero]
  have hye_dist : dist (y (T₁ + T₂)) B.z ≤ B.r :=
    (hy_mem (T₁ + T₂) ⟨by linarith, le_rfl⟩).1
  have hye_h : y (T₁ + T₂) ∈ HalfSpace n :=
    (hy_mem (T₁ + T₂) ⟨by linarith, le_rfl⟩).2
  have hye_eq : y (T₁ + T₂) = e.toFun (β b) := by
    rw [(hy_right (T₁ + T₂) ⟨by linarith, le_rfl⟩).1,
      show m' + (T₁ + T₂ - T₁) = b by dsimp [T₂]; ring]
  clear hy_len hy_disp hy_chord hy_lip hy_left_chord hy_right_chord hα_chord harc_γ
    hy_mem hy_left hy_right hTsum hWh_r hWh_open hp₀_Wh hsub_r hBz hβ_ne hm'_lt2 hβ2
  have hpc_yt_pair := pastCausal_of_chart_piecewise_affine S he hpm
    (fun s hs => hBsub (hyt_mem s (by rwa [hp0, hpl] at hs)))
    (fun j s hs => ⟨(hyt_seg j s hs).1,
      le_of_lt (hBg ▸ (hyt_seg j s hs).2.1),
      by rw [← hBg, ← hBT]; exact (hyt_seg j s hs).2.2⟩)
  rw [hp0, hpl] at hpc_yt_pair
  let cyt : ℝ → M := e.invFun ∘ yt
  have hpc_yt : IsPiecewiseSmoothPastCausal S 0 (T₁ + T₂) cyt := hpc_yt_pair.1
  have hlen_yt : A + 3 * δ ≤ lorentzianLength S 0 (T₁ + T₂) cyt := by
    rw [hpc_yt_pair.2]; simpa only [← hBg] using hyt_len
  have htrim_ub : ∀ j : Fin (k + 1), ∀ r₁ r₂ : ℝ,
      pts j.castSucc ≤ r₁ → r₁ < r₂ → r₂ ≤ pts j.succ →
      lorentzianLength S r₁ r₂ cyt ≤ (r₂ - r₁) * (Real.sqrt B.Mg * ‖vel j‖) :=
    fun j _ _ hr₁ hlt hr₂ => chart_piecewise_affine_trim_ub S he B hBg hBT hBsub
      hp0 hpl hpm hyt_mem hyt_seg j hr₁ hlt hr₂
  let j0 : Fin (k + 1) := 0
  have hp_j0 : pts j0.castSucc = 0 := hp0
  have hd_j0 : 0 < pts j0.succ := by rw [← hp_j0]; exact hpm j0.castSucc_lt_succ
  let εL : ℝ := min (pts j0.succ / 3)
    (min (B.r / (2 * (‖vel j0‖ + 1))) (δ / (2 * (Real.sqrt B.Mg * ‖vel j0‖ + 1))))
  have hεL : 0 < εL := by have := B.hr; have := B.hMg; positivity
  have hεL_lt : εL < pts j0.succ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεL_sub : Icc 0 εL ⊆ Icc (pts j0.castSucc) (pts j0.succ) := by
    rw [hp_j0]; exact Icc_subset_Icc le_rfl (le_of_lt hεL_lt)
  have hyt0_ball : yt 0 ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n := by
    rw [hyt0]
    exact ⟨lt_of_le_of_lt hy0_dist (by linarith [B.hr]), hy0_h⟩
  have hytεL_eq : yt εL = yt 0 + εL • vel j0 := by
    have h := (hyt_seg j0 εL (hεL_sub ⟨le_of_lt hεL, le_rfl⟩)).1
    rwa [hp_j0, sub_zero] at h
  have hytεL_ball : yt εL ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n := by
    refine ⟨?_, (hyt_mem εL ⟨le_of_lt hεL,
      (le_of_lt hεL_lt).trans (hpl ▸ hpm.monotone (Fin.le_last _))⟩).2⟩
    rw [Metric.mem_ball, dist_eq_norm, hytεL_eq]
    have h1 : ‖yt 0 - B.z‖ ≤ B.r := by rw [hyt0, ← dist_eq_norm]; exact hy0_dist
    have h2 : εL * ‖vel j0‖ < B.r := by
      have hle : εL ≤ B.r / (2 * (‖vel j0‖ + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (‖vel j0‖ + 1))).mp hle
      have h4 : εL * ‖vel j0‖ ≤ εL * (‖vel j0‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεL)
      linarith [B.hr, mul_nonneg (le_of_lt hεL) (norm_nonneg (vel j0))]
    have hEq : yt 0 + εL • vel j0 - B.z = (yt 0 - B.z) + εL • vel j0 := by abel
    rw [hEq]; have hn := norm_add_le (yt 0 - B.z) (εL • vel j0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεL] at hn; linarith
  rcases (exists_affine_bridge S he B hBg hBT hBsub hεL hyt0_ball hytεL_ball
    (by rw [hytεL_eq, add_sub_cancel_left]) (fun s hs => by
      have h := hyt_seg j0 s (hεL_sub hs)
      rw [hp_j0, sub_zero] at h; rw [← h.1]; exact h.2)).1 with ⟨δL, hδL, hbrL⟩
  have hloss_L : lorentzianLength S 0 εL cyt ≤ δ / 2 := by
    have h1 := htrim_ub j0 0 εL (le_of_eq hp_j0) hεL (le_of_lt hεL_lt)
    rw [sub_zero] at h1
    have h2 : εL ≤ δ / (2 * (Real.sqrt B.Mg * ‖vel j0‖ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h3 := (le_div_iff₀ (by positivity :
      0 < 2 * (Real.sqrt B.Mg * ‖vel j0‖ + 1))).mp h2
    have h4 : εL * (Real.sqrt B.Mg * ‖vel j0‖) ≤
        εL * (Real.sqrt B.Mg * ‖vel j0‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεL)
    linarith
  have hleft_seg : ∀ N₁ : ℕ, ∃ k ≥ N₁, ∃ cL : ℝ → M,
      IsPiecewiseSmoothPastCausal S 0 1 cL ∧ cL 0 = p ∧ cL 1 = cyt εL ∧
      Φ a - δ ≤ lorentzianLength S 0 1 cL := by
    intro N₁
    have hαa_s : α a ∈ e.source := (ha_Wh a ⟨le_rfl, le_of_lt ha_mem.2⟩).1
    have hyt0_a : yt 0 = e.toFun (α a) := hyt0.trans hy0_eq
    rcases eq_or_lt_of_le ha_mem.1 with rfl | ha_pos
    · rcases hbrL p (hα0 ▸ hαa_s) (by rw [hyt0_a, hα0, sub_self, norm_zero]; exact hδL)
        with ⟨σL, hσL, hσ0, hσ1⟩
      rcases seg_to_unit_ge hσL with ⟨cu, hcu, hu0, hu1, _⟩
      exact ⟨N₁, le_rfl, cu, hcu, hu0.trans hσ0, hu1.trans hσ1,
        by rw [hΦ0]; linarith [lorentzianLength_nonneg S 0 1 cu]⟩
    · have hUL : IsOpen (e.source ∩ e.toFun ⁻¹' Metric.ball (yt 0) δL) :=
        e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
      rcases hα_unif a a _ (le_of_lt ha_pos) le_rfl ((le_of_lt ha_mem.2).trans hm_mem.2) hUL
        (fun u hu => by have : u = a := le_antisymm hu.2 hu.1
                        rw [this]; exact ⟨hαa_s, by rw [mem_preimage, hyt0_a]
                                                    exact Metric.mem_ball_self hδL⟩) with ⟨N₂, hN₂⟩
      rcases hΦ_unif δ hδ with ⟨N₃, hN₃⟩
      let k := max N₁ (max N₂ N₃)
      have hk2 : N₂ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
      have hk3 : N₃ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ha_pos, (le_of_lt ha_mem.2).trans hm_mem.2⟩
      have hka := hN₂ k hk2 a ⟨le_rfl, le_rfl⟩
      rcases hbrL (ck k (τk k a)) hka.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hka.2)
        with ⟨σL, hσL, hσ0, hσ1⟩
      have hτa_pos : 0 < τk k a := by
        rw [← (hτk k).1]; exact (hτk k).2.2.1 ⟨le_rfl, zero_le_one⟩ haI ha_pos
      have hrc := (pastCausal_restrict (hck k).1 le_rfl hτa_pos ((hτk k).2.2.2.2 haI).2).1
      have hΦ_ge : Φ a - δ ≤ lorentzianLength S 0 (τk k a) (ck k) :=
        by linarith [(abs_lt.mp (hN₃ k hk3 a haI)).1]
      rcases seg_to_unit_ge hrc with ⟨c1, hc1, h10, h11, h1l⟩
      rcases seg_to_unit_ge hσL with ⟨c2, hc2, h20, h21, _⟩
      rcases join_pastCausal_ge
        ⟨c1, hc1, h10.trans (hck k).2.1, h11, hΦ_ge.trans h1l⟩
        ⟨c2, hc2, h20.trans hσ0, h21.trans hσ1, lorentzianLength_nonneg S 0 1 c2⟩ with
        ⟨cL, hcL, hL0, hL1, hLl⟩
      exact ⟨k, le_max_left _ _, cL, hcL, hL0, hL1, by linarith⟩
  by_cases hm'1 : m' < 1
  · have hb1 : b < 1 := hb_lt1 hm'1
    let jl : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hp_jl : pts jl.succ = T₁ + T₂ := by
      have : jl.succ = Fin.last (k + 1) := Fin.ext rfl
      rw [this, hpl]
    have hd_jl : 0 < T₁ + T₂ - pts jl.castSucc :=
      sub_pos.mpr (hp_jl ▸ hpm jl.castSucc_lt_succ)
    let εR : ℝ := min ((T₁ + T₂ - pts jl.castSucc) / 3)
      (min (B.r / (2 * (‖vel jl‖ + 1))) (δ / (2 * (Real.sqrt B.Mg * ‖vel jl‖ + 1))))
    have hεR : 0 < εR := by have := B.hr; have := B.hMg; positivity
    have hεR_gt : pts jl.castSucc < T₁ + T₂ - εR := by
      have : εR ≤ (T₁ + T₂ - pts jl.castSucc) / 3 := min_le_left _ _
      linarith
    have hmid_lt : εL < T₁ + T₂ - εR := by
      have h1 : εL ≤ pts j0.succ / 3 := min_le_left _ _
      have h2 : εR ≤ (T₁ + T₂ - pts jl.castSucc) / 3 := min_le_left _ _
      by_cases hk0 : k = 0
      · have hjeq : j0 = jl := Fin.ext (by dsimp [j0, jl]; omega)
        rw [← hjeq] at hp_jl h2
        rw [hp_jl] at h1; rw [hp_j0, sub_zero] at h2; linarith
      · have hle_p : pts j0.succ ≤ pts jl.castSucc :=
          hpm.monotone (Fin.le_def.mpr (show 0 + 1 ≤ k by omega))
        linarith
    have hεR_sub : Icc (T₁ + T₂ - εR) (T₁ + T₂) ⊆ Icc (pts jl.castSucc) (pts jl.succ) := by
      rw [hp_jl]; exact Icc_subset_Icc (le_of_lt hεR_gt) le_rfl
    have hyt_end_step : ∀ s ∈ Icc (0 : ℝ) εR,
        yt (T₁ + T₂ - εR + s) = yt (T₁ + T₂ - εR) + s • vel jl := fun s hs => by
      have hm1 : T₁ + T₂ - εR + s ∈ Icc (pts jl.castSucc) (pts jl.succ) :=
        hεR_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hm0 : T₁ + T₂ - εR ∈ Icc (pts jl.castSucc) (pts jl.succ) :=
        hεR_sub ⟨le_rfl, by linarith⟩
      rw [(hyt_seg jl _ hm1).1, (hyt_seg jl _ hm0).1]; module
    have hyt_end_ball : yt (T₁ + T₂) ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n := by
      rw [hyt_end]
      exact ⟨lt_of_le_of_lt hye_dist (by linarith [B.hr]), hye_h⟩
    have hyt_pre_ball : yt (T₁ + T₂ - εR) ∈ Metric.ball B.z (2 * B.r) ∩ HalfSpace n := by
      refine ⟨?_, (hyt_mem (T₁ + T₂ - εR) ⟨by linarith, by linarith⟩).2⟩
      have hstep := hyt_end_step εR ⟨le_of_lt hεR, le_rfl⟩
      rw [sub_add_cancel] at hstep
      have h1 : ‖yt (T₁ + T₂) - B.z‖ ≤ B.r := by rw [hyt_end, ← dist_eq_norm]; exact hye_dist
      have h2 : εR * ‖vel jl‖ < B.r := by
        have hle : εR ≤ B.r / (2 * (‖vel jl‖ + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (‖vel jl‖ + 1))).mp hle
        have h4 : εR * ‖vel jl‖ ≤ εR * (‖vel jl‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεR)
        linarith [B.hr, mul_nonneg (le_of_lt hεR) (norm_nonneg (vel jl))]
      have hEq : yt (T₁ + T₂ - εR) - B.z = (yt (T₁ + T₂) - B.z) - εR • vel jl := by
        rw [hstep]; abel
      rw [Metric.mem_ball, dist_eq_norm, hEq]
      have hn := norm_sub_le (yt (T₁ + T₂) - B.z) (εR • vel jl)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεR] at hn; linarith
    rcases (exists_affine_bridge S he B hBg hBT hBsub hεR hyt_pre_ball hyt_end_ball
      (by have h := hyt_end_step εR ⟨le_of_lt hεR, le_rfl⟩
          rw [sub_add_cancel] at h; rw [h, add_sub_cancel_left])
      (fun s hs => by
        rw [← hyt_end_step s hs]
        exact (hyt_seg jl _ (hεR_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2)).2
      with ⟨δR, hδR, hbrR⟩
    have hloss_R : lorentzianLength S (T₁ + T₂ - εR) (T₁ + T₂) cyt ≤ δ / 2 := by
      have h1 := htrim_ub jl (T₁ + T₂ - εR) (T₁ + T₂) (le_of_lt hεR_gt)
        (by linarith) (le_of_eq hp_jl.symm)
      have h2 : εR ≤ δ / (2 * (Real.sqrt B.Mg * ‖vel jl‖ + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h3 := (le_div_iff₀ (by positivity :
        0 < 2 * (Real.sqrt B.Mg * ‖vel jl‖ + 1))).mp h2
      have hsub_eq : T₁ + T₂ - (T₁ + T₂ - εR) = εR := by ring
      rw [hsub_eq] at h1
      have h4 : εR * (Real.sqrt B.Mg * ‖vel jl‖) ≤
          εR * (Real.sqrt B.Mg * ‖vel jl‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεR)
      linarith
    have hyt_end_b : yt (T₁ + T₂) = e.toFun (α b) := by
      rw [hyt_end, hye_eq]; exact congr_arg e.toFun (if_pos (le_of_lt hb1))
    have hαb_s : α b ∈ e.source := by
      have h := (hb_Wh b ⟨le_of_lt hb_mem.1, le_rfl⟩).1
      dsimp only [β] at h; rwa [if_pos (le_of_lt hb1)] at h
    have hbI : b ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (hm_pos.trans (lt_of_le_of_lt hm'_Seq.1.1 hb_mem.1)), le_of_lt hb1⟩
    have hUR : IsOpen (e.source ∩ e.toFun ⁻¹' Metric.ball (yt (T₁ + T₂)) δR) :=
      e.continuousOn_toFun.isOpen_inter_preimage e.isOpen_source Metric.isOpen_ball
    rcases hα_unif b b _ hbI.1 le_rfl hbI.2 hUR
      (fun u hu => by have : u = b := le_antisymm hu.2 hu.1
                      rw [this]; exact ⟨hαb_s, by rw [mem_preimage, hyt_end_b]
                                                  exact Metric.mem_ball_self hδR⟩) with ⟨NR, hNR⟩
    rcases hleft_seg NR with ⟨k, hk, cL, hcL, hL0, hL1, hLl⟩
    have hkb := hNR k hk b ⟨le_rfl, le_rfl⟩
    rcases hbrR (ck k (τk k b)) hkb.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hkb.2)
      with ⟨σR, hσR, hσ0, hσ1⟩
    have hmid_rc := (pastCausal_restrict hpc_yt (le_of_lt hεL) hmid_lt (by linarith)).1
    have hmid_len : A + 2 * δ ≤ lorentzianLength S εL (T₁ + T₂ - εR) cyt := by
      have hs1 := lorentzianLength_split hpc_yt (le_of_lt hεL) (by linarith : εL ≤ T₁ + T₂)
      have hrc1 := (pastCausal_restrict hpc_yt (le_of_lt hεL)
        (by linarith : εL < T₁ + T₂) le_rfl).1
      have hs2 := lorentzianLength_split hrc1 (le_of_lt hmid_lt) (by linarith)
      linarith
    have hτb_lt1 : τk k b < 1 := by
      rw [← (hτk k).2.1]; exact (hτk k).2.2.1 hbI ⟨zero_le_one, le_rfl⟩ hb1
    have htail_rc := (pastCausal_restrict (hck k).1 ((hτk k).2.2.2.2 hbI).1 hτb_lt1 le_rfl).1
    rcases join_pastCausal_ge ⟨cL, hcL, hL0, hL1, hLl⟩ (by
      rcases seg_to_unit_ge hmid_rc with ⟨cm, hcm, hm0, hm1, hml⟩
      exact ⟨cm, hcm, hm0, hm1, hmid_len.trans hml⟩) with ⟨c12, hc12, h120, h121, h12l⟩
    rcases join_pastCausal_ge ⟨c12, hc12, h120, h121, h12l⟩ (by
      rcases seg_to_unit_ge hσR with ⟨cr, hcr, hr0, hr1, _⟩
      exact ⟨cr, hcr, hr0.trans hσ0, hr1.trans hσ1, lorentzianLength_nonneg S 0 1 cr⟩) with
      ⟨c123, hc123, h1230, h1231, h123l⟩
    rcases join_pastCausal_ge ⟨c123, hc123, h1230, h1231, h123l⟩ (by
      rcases seg_to_unit_ge htail_rc with ⟨ct, hct, ht0, ht1, _⟩
      exact ⟨ct, hct, ht0, ht1.trans (hck k).2.2, lorentzianLength_nonneg S 0 1 ct⟩) with
      ⟨c1234, hc1234, h12340, h12341, h1234l⟩
    rcases join_pastCausal_ge ⟨c1234, hc1234, h12340, h12341, h1234l⟩
      ⟨γ₁, hγ₁, hγ0, hγ1, lorentzianLength_nonneg S 0 1 γ₁⟩ with
      ⟨cfin, hcfin, hf0, hf1, hfl⟩
    exact ⟨δ, cfin, hδ, hcfin, hf0, hf1, by dsimp [A] at hfl; linarith⟩
  · have hb_gt1 : 1 < b := lt_of_le_of_lt (not_lt.mp hm'1) hb_mem.1
    have hεL_end : εL < T₁ + T₂ :=
      lt_of_lt_of_le hεL_lt (hpl ▸ hpm.monotone (Fin.le_last _))
    have hmid_rc := (pastCausal_restrict hpc_yt (le_of_lt hεL) hεL_end le_rfl).1
    have hmid_len : A + 2 * δ ≤ lorentzianLength S εL (T₁ + T₂) cyt := by
      have hs1 := lorentzianLength_split hpc_yt (le_of_lt hεL) (le_of_lt hεL_end)
      linarith
    have hcyt_end : cyt (T₁ + T₂) = γ₁ (b - 1) := by
      dsimp [cyt]
      have hβb : β b = γ₁ (b - 1) := if_neg (not_le.mpr hb_gt1)
      have hbw := (hb_Wh b ⟨le_of_lt hb_mem.1, le_rfl⟩).1
      rw [hyt_end, hye_eq, e.left_inv _ hbw, hβb]
    rcases hleft_seg 0 with ⟨_, _, cL, hcL, hL0, hL1, hLl⟩
    rcases join_pastCausal_ge ⟨cL, hcL, hL0, hL1, hLl⟩ (by
      rcases seg_to_unit_ge hmid_rc with ⟨cm, hcm, hm0, hm1, hml⟩
      exact ⟨cm, hcm, hm0, hm1.trans hcyt_end, hmid_len.trans hml⟩) with
      ⟨c12, hc12, h120, h121, h12l⟩
    rcases eq_or_lt_of_le hb_mem.2 with heq2 | hlt2
    · refine ⟨δ, c12, hδ, hc12, h120, ?_, by dsimp [A] at h12l; linarith⟩
      rw [h121, heq2, show (2 : ℝ) - 1 = 1 by norm_num, hγ1]
    · have hγ_rc := (pastCausal_restrict hγ₁ (by linarith) (by linarith : b - 1 < 1) le_rfl).1
      rcases join_pastCausal_ge ⟨c12, hc12, h120, h121, h12l⟩ (by
        rcases seg_to_unit_ge hγ_rc with ⟨cg, hcg, hg0, hg1, _⟩
        exact ⟨cg, hcg, hg0, hg1.trans hγ1, lorentzianLength_nonneg S 0 1 cg⟩) with
        ⟨cfin, hcfin, hf0, hf1, hfl⟩
      exact ⟨δ, cfin, hδ, hcfin, hf0, hf1, by dsimp [A] at hfl; linarith⟩

end GlobalHyperbolicMonotonicity

end OMA.Mo217958

theorem OMA.solution : type_of% @OMA.S_mo_217958.main := by
  intro n M _ _ _ _ S hgh p q hq γ hγ hγ0 lam₁ lam₂ hlt
  have hlt' : lam₁.1 < lam₂.1 := hlt
  rcases hq with ⟨c₀, hc₀, hc₀0, hc₀1⟩
  rcases OMA.Mo217958.pastTimelike_to_pastCausal_and_pos hc₀ with ⟨hc₀_c, hc₀_pos⟩
  have hpos : ∃ c : ℝ → M, OMA.S_mo_217958.IsPiecewiseSmoothPastCausal S 0 1 c ∧
      c 0 = p ∧ c 1 = γ lam₁.1 ∧ 0 < OMA.S_mo_217958.lorentzianLength S 0 1 c := by
    rcases eq_or_lt_of_le lam₁.2.1 with heq | hpos₁
    · exact ⟨c₀, hc₀_c, hc₀0, by rw [← heq, hγ0, hc₀1], hc₀_pos⟩
    · have hγ_pre := (OMA.Mo217958.pastCausal_restrict hγ le_rfl hpos₁ lam₁.2.2).1
      rcases OMA.Mo217958.seg_to_unit_ge hγ_pre with ⟨cg, hcg, hg0, hg1, _⟩
      rcases OMA.Mo217958.join_pastCausal_ge (L₁ := OMA.S_mo_217958.lorentzianLength S 0 1 c₀)
        (L₂ := 0) ⟨c₀, hc₀_c, hc₀0, hc₀1, le_rfl⟩
        ⟨cg, hcg, hg0.trans hγ0, hg1, OMA.Mo217958.lorentzianLength_nonneg S 0 1 cg⟩ with
        ⟨c, hc, h0, h1, hl⟩
      exact ⟨c, hc, h0, h1, by linarith⟩
  have hγ_step := (OMA.Mo217958.pastCausal_restrict hγ lam₁.2.1 hlt' lam₂.2.2).1
  rcases OMA.Mo217958.seg_to_unit_ge hγ_step with ⟨γ₁, hγ₁, h0, h1, _⟩
  exact OMA.Mo217958.timeSeparation_strict_step hgh hpos hγ₁ h0 h1
