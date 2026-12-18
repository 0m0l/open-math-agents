import OMAStatements.S_mo_57813

/-!
# Proof of MathOverflow 57813

Settles both parts of MO 57813:
1. Disproves stability of countably convex sets under Riemann integration by taking
   `E = ℝ → ℝ` (product topology), `U` the countably convex set of bounded nonnegative
   functions with countable support and at least one strictly positive coordinate, and
   `γ(t) = 1_{t}`, whose Riemann integral is `0 ∉ U`.
2. Proves no Riemann-integrable `γ : [0, 1] → U2` has integral `0`: each positive coordinate
   has integral `0` and is nonnegative, hence vanishes almost everywhere; thus `γ(t) 0 > 0`
   almost everywhere, while `γ(·) 0` is continuous almost everywhere by Riemann integrability,
   yielding a subinterval where `γ(·) 0` is bounded away from `0` and positive elsewhere a.e.,
   forcing a strictly positive Riemann sum.
-/

namespace OMA.S_mo_57813.Proof

open MeasureTheory

private def U1 : Set (ℝ → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Set.Countable {x | f x ≠ 0} ∧ ∃ x, 0 < f x}

private noncomputable def gamma1 (t : ℝ) : ℝ → ℝ :=
  fun s => if s = t then 1 else 0

private lemma gamma1_mem_U1 (t : ℝ) : gamma1 t ∈ U1 := by
  refine ⟨fun s => ?_, ?_, ⟨t, ?_⟩⟩
  · dsimp [gamma1]
    split_ifs <;> norm_num
  · have hsub : {s : ℝ | gamma1 t s ≠ 0} ⊆ {t} := by
      intro s hs
      by_contra hst
      have hne : s ≠ t := hst
      exact hs (if_neg hne)
    exact (Set.finite_singleton t).countable.mono hsub
  · simp [gamma1]

private lemma zero_not_mem_U1 : (0 : ℝ → ℝ) ∉ U1 := by
  rintro ⟨_, _, x, hx⟩
  simp at hx

private lemma U1_countablyConvex : CountablyConvex U1 := by
  intro x c hx hc0 hc1
  let y : ℝ → ℝ := fun a => ∑' i, c i * x i a
  have hsum_pt : ∀ a : ℝ, Summable (fun i => c i * x i a) := by
    intro a
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hc0 i) ((hx i).1 a).1) ?_ hc1.summable
    intro i
    exact mul_le_of_le_one_right (hc0 i) ((hx i).1 a).2
  have hsum : HasSum (fun i => c i • x i) y := by
    rw [HasSum, tendsto_pi_nhds]
    intro a
    dsimp only [y]
    simpa [HasSum, Finset.sum_apply, smul_eq_mul] using (hsum_pt a).hasSum
  refine ⟨y, ⟨fun a => ⟨?_, ?_⟩, ?_, ?_⟩, hsum⟩
  · exact tsum_nonneg (fun i => mul_nonneg (hc0 i) ((hx i).1 a).1)
  · calc
      y a ≤ ∑' i, c i := (hsum_pt a).tsum_le_tsum
        (fun i => mul_le_of_le_one_right (hc0 i) ((hx i).1 a).2) hc1.summable
      _ = 1 := hc1.tsum_eq
  · have hsub : {a : ℝ | y a ≠ 0} ⊆ ⋃ i : ℕ, {a : ℝ | x i a ≠ 0} := by
      intro a ha
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      apply ha
      dsimp only [y]
      simp [hnot]
    exact (Set.countable_iUnion (fun i => (hx i).2.1)).mono hsub
  · have hne : ∃ i₀ : ℕ, c i₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hc0' : c = 0 := funext h0
      rw [hc0'] at hc1
      have := hc1.unique hasSum_zero
      norm_num at this
    rcases hne with ⟨i₀, hi₀⟩
    have hcpos : 0 < c i₀ := lt_of_le_of_ne (hc0 i₀) hi₀.symm
    rcases (hx i₀).2.2 with ⟨a₀, ha₀⟩
    refine ⟨a₀, lt_of_lt_of_le (mul_pos hcpos ha₀) ?_⟩
    exact (hsum_pt a₀).le_tsum i₀ (fun i _ => mul_nonneg (hc0 i) ((hx i).1 a₀).1)

private lemma hasRInt_gamma1 : HasRInt gamma1 (0 : ℝ → ℝ) := by
  classical
  intro V hV
  rw [nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hIfin, p, hp, hpi⟩
  let J : Finset ℝ := hIfin.toFinset
  have hr : ∀ a : ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℝ) r ⊆ p a :=
    fun a => Metric.mem_nhds_iff.mp (hp a)
  choose rad hrad_pos hrad_ball using hr
  let ε : ℝ := if hJ : J.Nonempty then J.inf' hJ rad else 1
  have hε_pos : 0 < ε := by
    by_cases hJ : J.Nonempty
    · dsimp only [ε]
      rw [dif_pos hJ, Finset.lt_inf'_iff]
      intro a _
      exact hrad_pos a
    · dsimp only [ε]
      rw [dif_neg hJ]
      exact zero_lt_one
  have hε_sub : ∀ a ∈ I, Metric.ball (0 : ℝ) ε ⊆ p a := by
    intro a ha
    have haJ : a ∈ J := hIfin.mem_toFinset.mpr ha
    have hJ : J.Nonempty := ⟨a, haJ⟩
    have hle : ε ≤ rad a := by
      dsimp only [ε]
      rw [dif_pos hJ]
      exact Finset.inf'_le rad haJ
    exact (Metric.ball_subset_ball hle).trans (hrad_ball a)
  refine ⟨ε / 3, by positivity, fun k t s ht0 htk hts => hpi ?_⟩
  intro a ha
  refine hε_sub a ha ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  have hcoord : (∑ i ∈ Finset.range k, (t (i + 1) - t i) • gamma1 (s i)) a =
      ∑ i ∈ (Finset.range k).filter (fun i => s i = a), (t (i + 1) - t i) := by
    rw [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [gamma1, eq_comm]
  rw [hcoord]
  have hnonneg : ∀ i < k, 0 ≤ t (i + 1) - t i := fun i hi => by
    have := hts i hi
    linarith
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ k → t i ≤ t j := by
    intro i j hij hjk
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · exact (ih (by omega) (by omega)).trans (by linarith [hnonneg j (by omega)])
  let F := (Finset.range k).filter (fun i => s i = a)
  have hFnonneg : 0 ≤ ∑ i ∈ F, (t (i + 1) - t i) :=
    Finset.sum_nonneg (fun i hi => hnonneg i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
  rw [abs_of_nonneg hFnonneg]
  by_cases hF : F.Nonempty
  · let m := F.min' hF
    let M := F.max' hF
    have hm_mem : m ∈ F := Finset.min'_mem F hF
    have hM_mem : M ∈ F := Finset.max'_mem F hF
    have hm_k : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hM_k : M < k := Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1
    have hm_eq : s m = a := (Finset.mem_filter.mp hm_mem).2
    have hM_eq : s M = a := (Finset.mem_filter.mp hM_mem).2
    have hmM : m ≤ M + 1 := Nat.le_succ_of_le (Finset.min'_le F M hM_mem)
    let G := (Finset.range (M + 1 - m)).image (fun j => m + j)
    have hsub : F ⊆ G := by
      intro i hi
      have hmi : m ≤ i := Finset.min'_le F i hi
      have hiM : i ≤ M := Finset.le_max' F i hi
      refine Finset.mem_image.mpr ⟨i - m, Finset.mem_range.mpr (by omega), by omega⟩
    have hle_sum : ∑ i ∈ F, (t (i + 1) - t i) ≤ ∑ i ∈ G, (t (i + 1) - t i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        have hlt : m + j < k := by
          have := Finset.mem_range.mp hj
          omega
        exact hnonneg (m + j) hlt)
    have hrange_tel : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, (t (m + j + 1) - t (m + j)) = t (m + n) - t m := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have htel : ∑ i ∈ G, (t (i + 1) - t i) = t (M + 1) - t m := by
      dsimp only [G]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      have h1 := hrange_tel (M + 1 - m)
      have h2 : m + (M + 1 - m) = M + 1 := by omega
      rw [h2] at h1
      simpa [add_assoc] using h1
    have hma : a - ε / 3 < t m := by
      have := hts m hm_k
      linarith
    have hMa : t (M + 1) < a + ε / 3 := by
      have := hts M hM_k
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
    exact hε_pos

private lemma part1 :
    ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (U : Set E) (γ : ℝ → E) (y : E),
        CountablyConvex U → HasRInt γ y → (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) → y ∈ U := by
  intro h
  exact zero_not_mem_U1 (h (ℝ → ℝ) U1 gamma1 0 U1_countablyConvex hasRInt_gamma1
    (fun t _ => gamma1_mem_U1 t))

private lemma hasRInt_coord {γ : ℝ → (ℕ → ℝ)} (h : HasRInt γ 0) (j : ℕ) :
    HasRInt (fun t => γ t j) 0 := by
  intro W hW
  have hV : (fun f : ℕ → ℝ => f j) ⁻¹' W ∈ nhds (0 : ℕ → ℝ) :=
    (continuous_apply j).continuousAt.preimage_mem_nhds (by simpa using hW)
  rcases h _ hV with ⟨δ, hδ, hspec⟩
  refine ⟨δ, hδ, fun k t s ht0 htk hts => ?_⟩
  have hsum := hspec k t s ht0 htk hts
  simpa [Finset.sum_apply, smul_eq_mul] using hsum

private lemma unif_mem_Icc {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg i) hN0.le) ht.1
  · have hi1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    exact ht.2.trans ((div_le_one hN0).mpr hi1)

private lemma unif_cover {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i < N, t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      exact (div_le_one hN0).mpr this
    · have h1N : 1 ≤ N := hN
      rw [Nat.cast_sub h1N, Nat.cast_one, sub_add_cancel, div_self hN0.ne']
  · let i := ⌊(N : ℝ) * t⌋₊
    have hi_lt : i < N := (Nat.floor_lt (mul_nonneg hN0.le ht.1)).mpr ((mul_lt_iff_lt_one_right hN0).mpr ht1)
    refine ⟨i, hi_lt, ?_, ?_⟩
    · exact (div_le_iff₀ hN0).mpr (Nat.floor_le (mul_nonneg hN0.le ht.1) |>.trans_eq (mul_comm _ _))
    · exact (le_div_iff₀ hN0).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one ((N : ℝ) * t)).le)

private lemma measure_eq_zero_of_le_ofReal {A : Set ℝ}
    (hle : ∀ ε : ℝ, 0 < ε → volume A ≤ ENNReal.ofReal ε) : volume A = 0 := by
  have hfin : volume A ≠ ⊤ := lt_top_iff_ne_top.mp ((hle 1 one_pos).trans_lt (by simp))
  by_contra hne
  have hpos : 0 < (volume A).toReal := ENNReal.toReal_pos hne hfin
  have hbad := hle ((volume A).toReal / 2) (by linarith)
  have hlt : ENNReal.ofReal ((volume A).toReal / 2) < volume A := by
    have hlt' : ENNReal.ofReal ((volume A).toReal / 2) < ENNReal.ofReal (volume A).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    rwa [ENNReal.ofReal_toReal hfin] at hlt'
  exact not_lt_of_ge hbad hlt

private lemma volume_zero_of_nonneg_hasRInt {f : ℝ → ℝ}
    (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (hInt : HasRInt f 0) (m : ℕ) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 | 1 / ((m : ℝ) + 1) ≤ f t} = 0 := by
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | 1 / ((m : ℝ) + 1) ≤ f t}
  refine measure_eq_zero_of_le_ofReal (fun ε hε => ?_)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases hInt (Metric.ball 0 (ε / ((m : ℝ) + 1))) (Metric.ball_mem_nhds 0 (by positivity)) with
    ⟨δ, hδ, hspec⟩
  rcases exists_nat_one_div_lt hδ with ⟨N', hN'⟩
  let N := N' + 1
  have hN : 0 < N := Nat.succ_pos N'
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 1 / (N : ℝ) < δ := by simpa [N] using hN'
  let I : ℕ → Set ℝ := fun i => Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)
  classical
  let s : ℕ → ℝ := fun i => if h : (I i ∩ A).Nonempty then h.choose else (i : ℝ) / N
  let t : ℕ → ℝ := fun i => (i : ℝ) / N
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = 1 := by simp [t, hN0.ne']
  have hts : ∀ i < N, t i ≤ s i ∧ s i ≤ t (i + 1) ∧ t (i + 1) - t i < δ := by
    intro i hi
    have hs_mem : s i ∈ I i := by
      dsimp [s]
      split_ifs with h
      · exact h.choose_spec.1
      · refine ⟨le_rfl, ?_⟩
        rw [div_le_div_iff_of_pos_right hN0]
        linarith
    have hdiff : t (i + 1) - t i = 1 / (N : ℝ) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨hs_mem.1, ?_, by linarith⟩
    simpa [t, Nat.cast_add, Nat.cast_one] using hs_mem.2
  have hsum_bd : ∑ i ∈ Finset.range N, (t (i + 1) - t i) * f (s i) < ε / ((m : ℝ) + 1) := by
    have := hspec N t s ht0 htN hts
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt (by simpa [smul_eq_mul] using this)
  let F : Finset ℕ := (Finset.range N).filter (fun i => (I i ∩ A).Nonempty)
  have hF_bd : (F.card : ℝ) * (1 / (N : ℝ)) * (1 / ((m : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range N, (t (i + 1) - t i) * f (s i) := by
    have hterm_nonneg : ∀ i ∈ Finset.range N, 0 ≤ (t (i + 1) - t i) * f (s i) := by
      intro i hi
      have hik := Finset.mem_range.mp hi
      have hsi : s i ∈ Set.Icc (0 : ℝ) 1 := by
        have := hts i hik
        refine ⟨(div_nonneg (Nat.cast_nonneg i) hN0.le).trans this.1, this.2.1.trans ?_⟩
        simp only [t, Nat.cast_add, Nat.cast_one]
        exact (div_le_one hN0).mpr (by exact_mod_cast hik)
      exact mul_nonneg (by linarith [(hts i hik).1, (hts i hik).2.1]) (hf0 (s i) hsi)
    calc
      (F.card : ℝ) * (1 / (N : ℝ)) * (1 / ((m : ℝ) + 1)) =
          ∑ _i ∈ F, (1 / (N : ℝ)) * (1 / ((m : ℝ) + 1)) := by simp [mul_assoc]
      _ ≤ ∑ i ∈ F, (t (i + 1) - t i) * f (s i) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi_ne : (I i ∩ A).Nonempty := (Finset.mem_filter.mp hi).2
        have hsiA : s i ∈ A := by
          dsimp [s]
          rw [dif_pos hi_ne]
          exact hi_ne.choose_spec.2
        have hdiff : t (i + 1) - t i = 1 / (N : ℝ) := by
          simp only [t, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left hsiA.2 (by positivity)
      _ ≤ ∑ i ∈ Finset.range N, (t (i + 1) - t i) * f (s i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hterm_nonneg i hi)
  have hF_len : (F.card : ℝ) * (1 / (N : ℝ)) ≤ ε := by
    have h1 : (F.card : ℝ) * (1 / (N : ℝ)) * (1 / ((m : ℝ) + 1)) < ε / ((m : ℝ) + 1) :=
      hF_bd.trans_lt hsum_bd
    rw [div_eq_mul_inv, one_div] at h1
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hA_sub : A ⊆ ⋃ i ∈ F, I i := by
    intro x hx
    rcases unif_cover hN hx.1 with ⟨i, hiN, hxI⟩
    refine Set.mem_iUnion₂.mpr ⟨i, ?_, hxI⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, ⟨x, hxI, hx⟩⟩
  calc
    volume A ≤ volume (⋃ i ∈ F, I i) := measure_mono hA_sub
    _ ≤ ∑ i ∈ F, volume (I i) := measure_biUnion_finset_le F I
    _ = ∑ _i ∈ F, ENNReal.ofReal (1 / (N : ℝ)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [I]
      rw [Real.volume_Icc]
      congr 1
      ring
    _ = (F.card : ENNReal) * ENNReal.ofReal (1 / (N : ℝ)) := by simp
    _ = ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hF_len

private lemma volume_osc_zero {g : ℝ → ℝ} (hInt : HasRInt g 0) (k : ℕ) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 | ∀ δ > 0, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      |u - t| < δ ∧ |v - t| < δ ∧ 1 / ((k : ℝ) + 1) ≤ g u - g v} = 0 := by
  let B : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ δ > 0, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    ∃ v ∈ Set.Icc (0 : ℝ) 1, |u - t| < δ ∧ |v - t| < δ ∧ 1 / ((k : ℝ) + 1) ≤ g u - g v}
  classical
  refine measure_eq_zero_of_le_ofReal (fun ε hε => ?_)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let η : ℝ := ε / (8 * ((k : ℝ) + 1))
  rcases hInt (Metric.ball 0 η) (Metric.ball_mem_nhds 0 (by positivity)) with ⟨δ, hδ, hspec⟩
  rcases exists_nat_one_div_lt hδ with ⟨M', hM'⟩
  let M := M' + 1
  have hM : 0 < M := Nat.succ_pos M'
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep : 1 / (M : ℝ) < δ := by simpa [M] using hM'
  -- Helper: any partition of `[0, 1]` of mesh `< δ` captures at most `ε / 4` length of intervals
  -- whose open interior `(t i, t (i + 1))` meets `B`.
  have part_bound : ∀ (K : ℕ) (t : ℕ → ℝ), t 0 = 0 → t K = 1 →
      (∀ i < K, t i ≤ t (i + 1) ∧ t (i + 1) - t i < δ ∧ t i ∈ Set.Icc (0 : ℝ) 1 ∧
        t (i + 1) ∈ Set.Icc (0 : ℝ) 1) →
      volume (⋃ i ∈ (Finset.range K).filter (fun i => (Set.Ioo (t i) (t (i + 1)) ∩ B).Nonempty),
        Set.Icc (t i) (t (i + 1))) ≤ ENNReal.ofReal (ε / 4) := by
    intro K t ht0 htK hmesh
    let F := (Finset.range K).filter (fun i => (Set.Ioo (t i) (t (i + 1)) ∩ B).Nonempty)
    change volume (⋃ i ∈ F, Set.Icc (t i) (t (i + 1))) ≤ ENNReal.ofReal (ε / 4)
    have hUV : ∀ i ∈ F, ∃ u ∈ Set.Icc (t i) (t (i + 1)), ∃ v ∈ Set.Icc (t i) (t (i + 1)),
        1 / ((k : ℝ) + 1) ≤ g u - g v := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨x, hxIoo, hxB⟩
      let δx := min (x - t i) (t (i + 1) - x)
      have hδx : 0 < δx := lt_min (sub_pos.mpr hxIoo.1) (sub_pos.mpr hxIoo.2)
      rcases hxB.2 δx hδx with ⟨u, _, v, _, hu, hv, hgap⟩
      have hut : u ∈ Set.Icc (t i) (t (i + 1)) := by
        rw [abs_lt] at hu
        exact ⟨by linarith [min_le_left (x - t i) (t (i + 1) - x)],
          by linarith [min_le_right (x - t i) (t (i + 1) - x)]⟩
      have hvt : v ∈ Set.Icc (t i) (t (i + 1)) := by
        rw [abs_lt] at hv
        exact ⟨by linarith [min_le_left (x - t i) (t (i + 1) - x)],
          by linarith [min_le_right (x - t i) (t (i + 1) - x)]⟩
      exact ⟨u, hut, v, hvt, hgap⟩
    let su : ℕ → ℝ := fun i => if h : i ∈ F then (hUV i h).choose else t i
    let sv : ℕ → ℝ := fun i => if h : i ∈ F then (hUV i h).choose_spec.2.choose else t i
    have hsu_spec : ∀ i < K, t i ≤ su i ∧ su i ≤ t (i + 1) ∧ t (i + 1) - t i < δ := by
      intro i hi
      dsimp [su]
      split_ifs with h
      · exact ⟨(hUV i h).choose_spec.1.1, (hUV i h).choose_spec.1.2, (hmesh i hi).2.1⟩
      · exact ⟨le_rfl, (hmesh i hi).1, (hmesh i hi).2.1⟩
    have hsv_spec : ∀ i < K, t i ≤ sv i ∧ sv i ≤ t (i + 1) ∧ t (i + 1) - t i < δ := by
      intro i hi
      dsimp [sv]
      split_ifs with h
      · exact ⟨(hUV i h).choose_spec.2.choose_spec.1.1,
          (hUV i h).choose_spec.2.choose_spec.1.2, (hmesh i hi).2.1⟩
      · exact ⟨le_rfl, (hmesh i hi).1, (hmesh i hi).2.1⟩
    have hsumU : |∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (su i)| < η := by
      have := hspec K t su ht0 htK hsu_spec
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        show (∑ i ∈ Finset.range K, (t (i + 1) - t i) • g (su i)) =
          ∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (su i) by rfl] at this
    have hsumV : |∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (sv i)| < η := by
      have := hspec K t sv ht0 htK hsv_spec
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        show (∑ i ∈ Finset.range K, (t (i + 1) - t i) • g (sv i)) =
          ∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (sv i) by rfl] at this
    have hdiff_lt : ∑ i ∈ Finset.range K, (t (i + 1) - t i) * (g (su i) - g (sv i)) < 2 * η := by
      have h1 : ∑ i ∈ Finset.range K, (t (i + 1) - t i) * (g (su i) - g (sv i)) =
          (∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (su i)) -
            ∑ i ∈ Finset.range K, (t (i + 1) - t i) * g (sv i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1]
      linarith [(abs_lt.mp hsumU).2, (abs_lt.mp hsumV).1]
    have hdiff_eq : ∑ i ∈ Finset.range K, (t (i + 1) - t i) * (g (su i) - g (sv i)) =
        ∑ i ∈ F, (t (i + 1) - t i) * (g (su i) - g (sv i)) := by
      dsimp only [F]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K)
        (fun i => (Set.Ioo (t i) (t (i + 1)) ∩ B).Nonempty)]
      have hzero : ∑ i ∈ (Finset.range K).filter
          (fun i => ¬ (Set.Ioo (t i) (t (i + 1)) ∩ B).Nonempty),
          (t (i + 1) - t i) * (g (su i) - g (sv i)) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hnot : i ∉ F := by
          intro hF
          exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hF).2
        simp [su, sv, hnot]
      rw [hzero, add_zero]
    have hlow : (∑ i ∈ F, (t (i + 1) - t i)) * (1 / ((k : ℝ) + 1)) ≤
        ∑ i ∈ F, (t (i + 1) - t i) * (g (su i) - g (sv i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hgap : 1 / ((k : ℝ) + 1) ≤ g (su i) - g (sv i) := by
        simp only [su, sv, dif_pos hi]
        exact (hUV i hi).choose_spec.2.choose_spec.2
      exact mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (hmesh i hik).1)
    have hlen_le : ∑ i ∈ F, (t (i + 1) - t i) ≤ ε / 4 := by
      have h2 : (∑ i ∈ F, (t (i + 1) - t i)) * (1 / ((k : ℝ) + 1)) < 2 * η :=
        hlow.trans_lt (hdiff_eq ▸ hdiff_lt)
      have h2' : (∑ i ∈ F, (t (i + 1) - t i)) * ((k : ℝ) + 1)⁻¹ <
          (ε / 4) * ((k : ℝ) + 1)⁻¹ := by
        have hη : 2 * η = (ε / 4) * ((k : ℝ) + 1)⁻¹ := by
          dsimp [η]
          field_simp
          ring
        simpa [one_div, hη] using h2
      exact le_of_lt (lt_of_mul_lt_mul_right h2' (by positivity))
    calc
      volume (⋃ i ∈ F, Set.Icc (t i) (t (i + 1))) ≤ ∑ i ∈ F, volume (Set.Icc (t i) (t (i + 1))) :=
        measure_biUnion_finset_le F (fun i => Set.Icc (t i) (t (i + 1)))
      _ = ∑ i ∈ F, ENNReal.ofReal (t (i + 1) - t i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Real.volume_Icc]
      _ = ENNReal.ofReal (∑ i ∈ F, (t (i + 1) - t i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i hi
        exact sub_nonneg.mpr (hmesh i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).1
      _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hlen_le
  -- Partition 1: `i / M` for `i = 0..M`
  let t1 : ℕ → ℝ := fun i => (i : ℝ) / M
  have h1_mesh : ∀ i < M, t1 i ≤ t1 (i + 1) ∧ t1 (i + 1) - t1 i < δ ∧
      t1 i ∈ Set.Icc (0 : ℝ) 1 ∧ t1 (i + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    have hdiff : t1 (i + 1) - t1 i = 1 / (M : ℝ) := by
      simp only [t1, Nat.cast_add, Nat.cast_one]
      ring
    have hpos_step : 0 ≤ 1 / (M : ℝ) := by positivity
    have hi1 : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    refine ⟨by linarith [hdiff, hpos_step], by linarith [hdiff, hstep],
      ⟨div_nonneg (Nat.cast_nonneg i) hM0.le, (div_le_one hM0).mpr (by linarith)⟩,
      ⟨div_nonneg (Nat.cast_nonneg (i + 1)) hM0.le, by simpa [t1] using (div_le_one hM0).mpr hi1⟩⟩
  have hb1 := part_bound M t1 (by simp [t1]) (by simp [t1, hM0.ne']) h1_mesh
  -- Partition 2: `0`, `(2i-1)/(2M)` for `1 ≤ i ≤ M`, and `1` (length `M + 1`)
  have hM1_real : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let t2 : ℕ → ℝ := fun i =>
    if i = 0 then 0 else if i ≤ M then (2 * (i : ℝ) - 1) / (2 * M) else 1
  have ht2_0 : t2 0 = 0 := by simp [t2]
  have ht2_M1 : t2 (M + 1) = 1 := by
    dsimp [t2]
    split_ifs <;> first | rfl | omega
  have h2_mesh : ∀ i < M + 1, t2 i ≤ t2 (i + 1) ∧ t2 (i + 1) - t2 i < δ ∧
      t2 i ∈ Set.Icc (0 : ℝ) 1 ∧ t2 (i + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · have ht2_0' : t2 0 = 0 := ht2_0
      have ht2_1' : t2 1 = 1 / (2 * (M : ℝ)) := by
        dsimp [t2]
        split_ifs <;> first | omega | norm_num
      rw [ht2_0', ht2_1']
      have hpos2M : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
      have hhalf_step : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := by
        rw [one_div_lt_one_div (by positivity) hM0]
        linarith
      have hlt2M : 1 / (2 * (M : ℝ)) < δ := hhalf_step.trans hstep
      have hle2M1 : 1 / (2 * (M : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      refine ⟨hpos2M, by linarith, ⟨le_rfl, zero_le_one⟩, ⟨hpos2M, hle2M1⟩⟩
    · by_cases hiM : i = M
      · subst hiM
        have ht2_M : t2 M = (2 * (M : ℝ) - 1) / (2 * M) := by
          dsimp [t2]
          split_ifs <;> first | rfl | omega
        rw [ht2_M, ht2_M1]
        have hnum_nonneg : 0 ≤ 2 * (M : ℝ) - 1 := by linarith
        have hM_nonneg : 0 ≤ (2 * (M : ℝ) - 1) / (2 * M) := div_nonneg hnum_nonneg (by positivity)
        have h2M1 : (2 * (M : ℝ) - 1) / (2 * M) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        have hdiff : 1 - (2 * (M : ℝ) - 1) / (2 * M) = 1 / (2 * (M : ℝ)) := by
          field_simp
          ring
        have hhalf_step : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := by
          rw [one_div_lt_one_div (by positivity) hM0]
          linarith
        have hlt2M : 1 / (2 * (M : ℝ)) < δ := hhalf_step.trans hstep
        refine ⟨h2M1, by linarith, ⟨hM_nonneg, h2M1⟩, ⟨zero_le_one, le_rfl⟩⟩
      · have hi1 : i + 1 ≤ M := by omega
        have hi_le : i ≤ M := by omega
        have ht2_i : t2 i = (2 * (i : ℝ) - 1) / (2 * M) := by
          dsimp [t2]
          split_ifs <;> first | rfl | omega
        have ht2_i1 : t2 (i + 1) = (2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * M) := by
          dsimp [t2]
          split_ifs <;> first | rfl | omega
        rw [ht2_i, ht2_i1]
        have hdiff : (2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * M) - (2 * (i : ℝ) - 1) / (2 * M) =
            1 / (M : ℝ) := by
          push_cast
          field_simp
          ring
        have hpos_step : 0 ≤ 1 / (M : ℝ) := by positivity
        have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have h_nonneg : 0 ≤ (2 * (i : ℝ) - 1) / (2 * M) :=
          div_nonneg (by linarith) (by positivity)
        have h1_le : (2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * M) ≤ 1 := by
          have hi1'' : ((i + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hi1
          exact (div_le_one (by positivity)).mpr (by linarith)
        refine ⟨by linarith [hdiff, hpos_step], by linarith [hdiff, hstep],
          ⟨h_nonneg, by linarith [hdiff, hpos_step, h1_le]⟩,
          ⟨by linarith [hdiff, hpos_step, h_nonneg], h1_le⟩⟩
  have hb2 := part_bound (M + 1) t2 ht2_0 ht2_M1 h2_mesh
  let F1 := (Finset.range M).filter (fun i => (Set.Ioo (t1 i) (t1 (i + 1)) ∩ B).Nonempty)
  let F2 := (Finset.range (M + 1)).filter (fun i => (Set.Ioo (t2 i) (t2 (i + 1)) ∩ B).Nonempty)
  have hB_sub : B ⊆ ({(0 : ℝ), 1} : Set ℝ) ∪ (⋃ i ∈ F1, Set.Icc (t1 i) (t1 (i + 1))) ∪
      (⋃ i ∈ F2, Set.Icc (t2 i) (t2 (i + 1))) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1.1 with rfl | hx0
    · left; left; exact Or.inl rfl
    rcases eq_or_lt_of_le hx.1.2 with rfl | hx1
    · left; left; exact Or.inr rfl
    rcases unif_cover hM hx.1 with ⟨i, hiM, hxI_raw⟩
    have hxI : x ∈ Set.Icc (t1 i) (t1 (i + 1)) := by
      simpa [t1, Nat.cast_add, Nat.cast_one] using hxI_raw
    by_cases hgt : t1 i < x ∧ x < t1 (i + 1)
    · left; right
      have hiF1 : i ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiM, ⟨x, hgt, hx⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hiF1, hxI⟩
    · right
      have hcase : x = t1 i ∨ x = t1 (i + 1) := by
        rcases eq_or_lt_of_le hxI.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm hxI.2 (by contrapose! hgt; exact ⟨h, hgt⟩))
      rcases hcase with rfl | h_eq
      · have hi0 : i ≠ 0 := by
          intro h0
          subst h0
          simp [t1] at hx0
        have hiM' : i ≤ M := by omega
        have hmem2 : t1 i ∈ Set.Ioo (t2 i) (t2 (i + 1)) := by
          by_cases heq : i = M
          · subst heq
            omega
          · have hi1 : i + 1 ≤ M := by omega
            have ht2_i : t2 i = (2 * (i : ℝ) - 1) / (2 * M) := by
              dsimp [t2]; split_ifs <;> first | rfl | omega
            have ht2_i1 : t2 (i + 1) = (2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * M) := by
              dsimp [t2]; split_ifs <;> first | rfl | omega
            dsimp only [t1]
            rw [ht2_i, ht2_i1]
            constructor
            · rw [div_lt_div_iff₀ (by positivity) hM0]
              nlinarith
            · rw [div_lt_div_iff₀ hM0 (by positivity)]
              push_cast
              nlinarith
        have hiF2 : i ∈ F2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t1 i, hmem2, hx⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hiF2, ⟨hmem2.1.le, hmem2.2.le⟩⟩
      · subst h_eq
        have hi1 : i + 1 < M := by
          by_contra hge
          have heq : i + 1 = M := by omega
          have h1 : t1 (i + 1) = 1 := by simp [t1, heq, hM0.ne']
          linarith
        have hmem2 : t1 (i + 1) ∈ Set.Ioo (t2 (i + 1)) (t2 (i + 2)) := by
          have hi2 : i + 2 ≤ M := by omega
          have ht2_i1 : t2 (i + 1) = (2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * M) := by
            dsimp [t2]; split_ifs <;> first | rfl | omega
          have ht2_i2 : t2 (i + 2) = (2 * ((i + 2 : ℕ) : ℝ) - 1) / (2 * M) := by
            dsimp [t2]; split_ifs <;> first | rfl | omega
          dsimp only [t1]
          rw [ht2_i1, ht2_i2]
          constructor
          · rw [div_lt_div_iff₀ (by positivity) hM0]
            push_cast
            nlinarith
          · rw [div_lt_div_iff₀ hM0 (by positivity)]
            push_cast
            nlinarith
        have hiF2 : i + 1 ∈ F2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t1 (i + 1), hmem2, hx⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨i + 1, hiF2, ⟨hmem2.1.le, hmem2.2.le⟩⟩
  have hzero01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
    ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)).measure_zero volume
  calc
    volume B ≤ volume (({(0 : ℝ), 1} : Set ℝ) ∪ (⋃ i ∈ F1, Set.Icc (t1 i) (t1 (i + 1))) ∪
        (⋃ i ∈ F2, Set.Icc (t2 i) (t2 (i + 1)))) := measure_mono hB_sub
    _ ≤ volume (({(0 : ℝ), 1} : Set ℝ) ∪ ⋃ i ∈ F1, Set.Icc (t1 i) (t1 (i + 1))) +
        volume (⋃ i ∈ F2, Set.Icc (t2 i) (t2 (i + 1))) := measure_union_le _ _
    _ ≤ volume ({(0 : ℝ), 1} : Set ℝ) + volume (⋃ i ∈ F1, Set.Icc (t1 i) (t1 (i + 1))) +
        volume (⋃ i ∈ F2, Set.Icc (t2 i) (t2 (i + 1))) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ 0 + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
      rw [hzero01]
      have hb1' : volume (⋃ i ∈ F1, Set.Icc (t1 i) (t1 (i + 1))) ≤ ENNReal.ofReal (ε / 4) := hb1
      have hb2' : volume (⋃ i ∈ F2, Set.Icc (t2 i) (t2 (i + 1))) ≤ ENNReal.ofReal (ε / 4) := hb2
      exact add_le_add (add_le_add le_rfl hb1') hb2'
    _ ≤ ENNReal.ofReal ε := by
      rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma part2 :
    ¬ ∃ γ : ℝ → (ℕ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U2) ∧ HasRInt γ 0 := by
  rintro ⟨γ, hU, hInt⟩
  have hcoord : ∀ j : ℕ, HasRInt (fun t => γ t j) 0 := hasRInt_coord hInt
  let E : Set ℝ := ⋃ j : ℕ, ⋃ m : ℕ,
    {t ∈ Set.Icc (0 : ℝ) 1 | 1 / ((m : ℝ) + 1) ≤ γ t (j + 1)}
  have hE0 : volume E = 0 := by
    refine measure_iUnion_null (fun j => measure_iUnion_null (fun m => ?_))
    refine volume_zero_of_nonneg_hasRInt (fun t ht => ?_) (hcoord (j + 1)) m
    rcases hU t ht with ⟨s, hs01, _, _, _, _, hxs⟩
    rw [hxs]
    exact (hs01 (j + 1)).1
  let B : ℕ → Set ℝ := fun k => {t ∈ Set.Icc (0 : ℝ) 1 | ∀ δ > 0,
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      |u - t| < δ ∧ |v - t| < δ ∧ 1 / ((k : ℝ) + 1) ≤ γ u 0 - γ v 0}
  have hB0 : volume (⋃ k : ℕ, B k) = 0 :=
    measure_iUnion_null (fun k => volume_osc_zero (hcoord 0) k)
  have hnull : volume (E ∪ ⋃ k : ℕ, B k) = 0 := measure_union_null hE0 hB0
  have hex : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, t₀ ∉ E ∧ ∀ k : ℕ, t₀ ∉ B k := by
    by_contra hnot
    push Not at hnot
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ E ∪ ⋃ k : ℕ, B k := by
      intro t ht
      by_cases htE : t ∈ E
      · exact Or.inl htE
      · rcases hnot t ht htE with ⟨k, hk⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hvol := (measure_mono hsub).trans_eq hnull
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hvol
    exact absurd hvol (by norm_num)
  rcases hex with ⟨t₀, ht₀, ht₀E, ht₀B⟩
  have pos0_of_not_mem_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ E → 0 < γ t 0 := by
    intro t ht htE
    rcases hU t ht with ⟨s, hs01, hs_summ, hsum_pos, _, hx0, hxs⟩
    have hs_zero : ∀ j : ℕ, s (j + 1) = 0 := by
      intro j
      rw [← hxs j]
      by_contra hne
      have hpos : 0 < γ t (j + 1) :=
        lt_of_le_of_ne (by rw [hxs]; exact (hs01 (j + 1)).1) (Ne.symm hne)
      rcases exists_nat_one_div_lt hpos with ⟨m, hm⟩
      exact htE (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨m, ht, hm.le⟩⟩)
    have hsum_tail : ∑' j : ℕ, s (j + 1) = 0 := by simp [hs_zero]
    have htot : ∑' j : ℕ, s j = s 0 + ∑' j : ℕ, s (j + 1) :=
      Summable.tsum_eq_zero_add hs_summ
    rw [hsum_tail, add_zero] at htot
    rw [hx0, hsum_tail, sub_zero, ← htot]
    exact hsum_pos
  have hpos0 : 0 < γ t₀ 0 := pos0_of_not_mem_E t₀ ht₀ ht₀E
  rcases exists_nat_one_div_lt (by linarith : 0 < γ t₀ 0 / 2) with ⟨k, hk_lt⟩
  have hk_notB := ht₀B k
  simp only [B, Set.mem_ofPred_eq, not_and, not_forall, not_exists, not_le] at hk_notB
  rcases hk_notB ht₀ with ⟨δ₀, hδ₀, hk_spec⟩
  have hlow_nbhd : ∀ v ∈ Set.Icc (0 : ℝ) 1, |v - t₀| < δ₀ → γ t₀ 0 / 2 < γ v 0 := by
    intro v hv hvt
    have hgap := hk_spec t₀ ht₀ v hv (by simp [hδ₀]) hvt
    linarith
  let a : ℝ := max 0 (t₀ - δ₀ / 2)
  let b : ℝ := min 1 (t₀ + δ₀ / 2)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hab : a < b := by
    refine max_lt (lt_min zero_lt_one (by linarith [ht₀.1])) (lt_min ?_ ?_)
    · linarith [ht₀.2]
    · linarith
  have hsub_ab : ∀ v ∈ Set.Icc a b, γ t₀ 0 / 2 < γ v 0 := by
    intro v hv
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hv.1, hv.2.trans hb1⟩
    have hv_abs : |v - t₀| < δ₀ := by
      rw [abs_lt]
      have ha_ge : t₀ - δ₀ / 2 ≤ v := (le_max_right 0 _).trans hv.1
      have hb_le : v ≤ t₀ + δ₀ / 2 := hv.2.trans (min_le_right 1 _)
      constructor <;> linarith
    exact hlow_nbhd v hv01 hv_abs
  let ε : ℝ := ((b - a) / 2) * (γ t₀ 0 / 2)
  have hε : 0 < ε := by
    have hba : 0 < b - a := sub_pos.mpr hab
    positivity
  rcases hcoord 0 (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε) with ⟨δ, hδ, hspec⟩
  rcases exists_nat_one_div_lt (lt_min hδ (by linarith : 0 < (b - a) / 4)) with ⟨K', hK'⟩
  let K := K' + 1
  have hK : 0 < K := Nat.succ_pos K'
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_δ : 1 / (K : ℝ) < δ := lt_of_lt_of_le (by simpa [K] using hK') (min_le_left _ _)
  have hK_ba : 1 / (K : ℝ) < (b - a) / 4 :=
    lt_of_lt_of_le (by simpa [K] using hK') (min_le_right _ _)
  let I : ℕ → Set ℝ := fun i => Set.Icc ((i : ℝ) / K) (((i : ℝ) + 1) / K)
  have hIE : ∀ i < K, (I i \ E).Nonempty := by
    intro i hi
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hvol := (measure_mono hemp).trans_eq hE0
    rw [Real.volume_Icc] at hvol
    have hpos_diff : 0 < ((i : ℝ) + 1) / K - (i : ℝ) / K := by
      have : ((i : ℝ) + 1) / K - (i : ℝ) / K = 1 / (K : ℝ) := by ring
      rw [this]
      positivity
    exact not_le_of_gt (ENNReal.ofReal_pos.mpr hpos_diff) hvol
  classical
  let s : ℕ → ℝ := fun i => if h : (I i \ E).Nonempty then h.choose else (i : ℝ) / K
  let t : ℕ → ℝ := fun i => (i : ℝ) / K
  have hs_spec : ∀ i < K, s i ∈ I i ∧ s i ∉ E := by
    intro i hi
    dsimp [s]
    rw [dif_pos (hIE i hi)]
    exact (hIE i hi).choose_spec
  have hts : ∀ i < K, t i ≤ s i ∧ s i ≤ t (i + 1) ∧ t (i + 1) - t i < δ := by
    intro i hi
    have hsi := (hs_spec i hi).1
    have hdiff : t (i + 1) - t i = 1 / (K : ℝ) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨hsi.1, ?_, by linarith⟩
    simpa [t, Nat.cast_add, Nat.cast_one] using hsi.2
  have hsum_lt : ∑ i ∈ Finset.range K, (t (i + 1) - t i) * γ (s i) 0 < ε := by
    have := hspec K t s (by simp [t]) (by simp [t, hK0.ne']) hts
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt (by simpa [smul_eq_mul] using this)
  have hterm_pos : ∀ i ∈ Finset.range K, 0 < (t (i + 1) - t i) * γ (s i) 0 := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hsi01 : s i ∈ Set.Icc (0 : ℝ) 1 := unif_mem_Icc hK hik (hs_spec i hik).1
    have hγpos : 0 < γ (s i) 0 := pos0_of_not_mem_E (s i) hsi01 (hs_spec i hik).2
    have hdiff : t (i + 1) - t i = 1 / (K : ℝ) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    exact mul_pos (by positivity) hγpos
  let G : Finset ℕ := (Finset.range K).filter (fun i => a ≤ (i : ℝ) / K ∧ ((i : ℝ) + 1) / K ≤ b)
  let ilo := ⌈a * K⌉₊
  let ihi := ⌊b * K⌋₊
  have hIco_sub : Finset.Ico ilo ihi ⊆ G := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hlo_real : a * K ≤ i := (Nat.le_ceil (a * K)).trans (by exact_mod_cast hi.1)
    have hhi_real : (i : ℝ) + 1 ≤ b * K := by
      have hi1 : (i + 1 : ℕ) ≤ ihi := hi.2
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ b * K :=
        (Nat.cast_le.mpr hi1).trans (Nat.floor_le (mul_nonneg (ha0.trans hab.le) hK0.le))
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hiK : i < K := by
      have : (i : ℝ) + 1 ≤ K := hhi_real.trans (mul_le_of_le_one_left hK0.le hb1)
      exact_mod_cast (by linarith : (i : ℝ) < K)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiK,
      (le_div_iff₀ hK0).mpr hlo_real, (div_le_iff₀ hK0).mpr hhi_real⟩
  have hG_card : (b - a) / 2 ≤ (G.card : ℝ) * (1 / (K : ℝ)) := by
    have hlo_lt : (ilo : ℝ) < a * K + 1 := Nat.ceil_lt_add_one (mul_nonneg ha0 hK0.le)
    have hhi_gt : b * K - 1 < (ihi : ℝ) := Nat.sub_one_lt_floor (b * K)
    have hcard_le : (ihi : ℝ) - (ilo : ℝ) ≤ G.card := by
      have hle_nat := (Finset.card_le_card hIco_sub).trans_eq' (Nat.card_Ico ilo ihi)
      by_cases h_order : ilo ≤ ihi
      · have : ((ihi - ilo : ℕ) : ℝ) ≤ G.card := by exact_mod_cast hle_nat
        rwa [Nat.cast_sub h_order] at this
      · have hlt : (ihi : ℝ) < ilo := by exact_mod_cast Nat.lt_of_not_ge h_order
        linarith [(Nat.cast_nonneg G.card : (0 : ℝ) ≤ G.card)]
    have h2 : (b - a) / 2 * (K : ℝ) ≤ (ihi : ℝ) - (ilo : ℝ) := by
      have hK_mul : 2 ≤ (b - a) / 2 * (K : ℝ) := by
        have h1 : 1 / (K : ℝ) < (b - a) / 4 := hK_ba
        rw [div_lt_div_iff₀ hK0 (by norm_num)] at h1
        linarith
      linarith
    have hdiv := div_le_div_of_nonneg_right (h2.trans hcard_le) hK0.le
    rw [mul_div_cancel_right₀ _ hK0.ne'] at hdiv
    rwa [← div_eq_mul_one_div]
  have hG_sum : ε ≤ ∑ i ∈ G, (t (i + 1) - t i) * γ (s i) 0 := by
    calc
      ε = ((b - a) / 2) * (γ t₀ 0 / 2) := rfl
      _ ≤ (G.card : ℝ) * (1 / (K : ℝ)) * (γ t₀ 0 / 2) :=
        mul_le_mul_of_nonneg_right hG_card (by linarith)
      _ = ∑ _i ∈ G, (1 / (K : ℝ)) * (γ t₀ 0 / 2) := by simp [mul_assoc]
      _ ≤ ∑ i ∈ G, (t (i + 1) - t i) * γ (s i) 0 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hfi := Finset.mem_filter.mp hi
        have hik := Finset.mem_range.mp hfi.1
        have hsi_ab : s i ∈ Set.Icc a b :=
          ⟨hfi.2.1.trans (hs_spec i hik).1.1, (hs_spec i hik).1.2.trans hfi.2.2⟩
        have hdiff : t (i + 1) - t i = 1 / (K : ℝ) := by
          simp only [t, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left (hsub_ab (s i) hsi_ab).le (by positivity)
  have hfull_sum : ∑ i ∈ G, (t (i + 1) - t i) * γ (s i) 0 ≤
      ∑ i ∈ Finset.range K, (t (i + 1) - t i) * γ (s i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => (hterm_pos i hi).le)
  linarith [hG_sum, hfull_sum, hsum_lt]

end OMA.S_mo_57813.Proof

theorem OMA.solution : type_of% @OMA.S_mo_57813.main :=
  ⟨OMA.S_mo_57813.Proof.part1, OMA.S_mo_57813.Proof.part2⟩
