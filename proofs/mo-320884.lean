import OMAStatements.S_mo_320884

open MeasureTheory ProbabilityTheory Filter

private def blockEnd : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 2) * blockEnd k

private lemma blockEnd_succ (k : ℕ) : blockEnd (k + 1) = (k + 2) * blockEnd k := rfl

private lemma blockEnd_pos (k : ℕ) : 0 < blockEnd k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [blockEnd_succ]
    positivity

private lemma blockEnd_strictMono : StrictMono blockEnd := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [blockEnd_succ]
  have := blockEnd_pos k
  nlinarith

private lemma le_blockEnd (n : ℕ) : n ≤ blockEnd n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [blockEnd_succ]
    have := blockEnd_pos n
    nlinarith

private noncomputable def blockIdx (n : ℕ) : ℕ :=
  Nat.find (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k) - 1

private lemma blockEnd_blockIdx_lt {n : ℕ} (hn : 2 ≤ n) : blockEnd (blockIdx n) < n := by
  unfold blockIdx
  set m := Nat.find (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k) with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have hle : n ≤ blockEnd m := Nat.find_spec (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k)
    rw [h0] at hle
    change n ≤ 1 at hle
    omega
  have hlt : m - 1 < m := by omega
  have hnot := Nat.find_min (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k) hlt
  omega

private lemma le_blockEnd_blockIdx_succ {n : ℕ} (hn : 2 ≤ n) : n ≤ blockEnd (blockIdx n + 1) := by
  unfold blockIdx
  set m := Nat.find (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k) with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have hle : n ≤ blockEnd m := Nat.find_spec (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k)
    rw [h0] at hle
    change n ≤ 1 at hle
    omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  exact Nat.find_spec (⟨n, le_blockEnd n⟩ : ∃ k, n ≤ blockEnd k)

private lemma blockIdx_eq_of_mem {n k : ℕ} (h1 : blockEnd k < n) (h2 : n ≤ blockEnd (k + 1)) :
    blockIdx n = k := by
  have hn : 2 ≤ n := by
    have := blockEnd_pos k
    omega
  have hlt1 := blockEnd_blockIdx_lt hn
  have hle2 := le_blockEnd_blockIdx_succ hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : blockIdx n + 1 ≤ k := by omega
    have := blockEnd_strictMono.monotone this
    omega
  · have : k + 1 ≤ blockIdx n := by omega
    have := blockEnd_strictMono.monotone this
    omega

private lemma blockIdx_ge_of_gt {n k : ℕ} (h : blockEnd k < n) : k ≤ blockIdx n := by
  have hn : 2 ≤ n := by
    have := blockEnd_pos k
    omega
  have hle := le_blockEnd_blockIdx_succ hn
  by_contra hlt
  have : blockIdx n + 1 ≤ k := by omega
  have := blockEnd_strictMono.monotone this
  omega

private noncomputable def pairIdx (r n : ℕ) : ℕ :=
  (blockIdx n + r) / 2

private noncomputable def blockMap (r : ℕ) (x : ℕ → Fin 2) (m : ℕ) : Fin 2 :=
  if m ≤ 1 then 0 else x (pairIdx r m)

private lemma continuous_blockMap (r : ℕ) : Continuous (blockMap r) := by
  refine continuous_pi fun m => ?_
  unfold blockMap
  by_cases hm : m ≤ 1
  · simp only [hm, ↓reduceIte]
    exact continuous_const
  · simp only [hm, ↓reduceIte]
    exact continuous_apply (pairIdx r m)

private lemma pairIdx_eq_on_pair {r n m : ℕ} (hr : r = 0 ∨ r = 1) (hn : blockEnd 2 < n)
    (hpar : blockIdx n % 2 = (1 - r) % 2)
    (hm1 : blockEnd (blockIdx n - 1) < m) (hm2 : m ≤ n) :
    pairIdx r m = pairIdx r n := by
  set k := blockIdx n
  have hk2 : 2 ≤ k := blockIdx_ge_of_gt hn
  have hn2 : 2 ≤ n := by
    have := blockEnd_pos 2
    omega
  have hle_n : n ≤ blockEnd (k + 1) := le_blockEnd_blockIdx_succ hn2
  have hm_idx : blockIdx m = k - 1 ∨ blockIdx m = k := by
    by_cases hmid : m ≤ blockEnd k
    · left
      exact blockIdx_eq_of_mem hm1 (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    · right
      exact blockIdx_eq_of_mem (by omega) (le_trans hm2 hle_n)
  unfold pairIdx
  rcases hm_idx with h | h
  · rw [h]
    rcases hr with rfl | rfl <;> omega
  · rw [h]

private noncomputable def coinMeasure : Measure (Fin 2) :=
  (2 : ENNReal)⁻¹ • Measure.dirac (0 : Fin 2) + (2 : ENNReal)⁻¹ • Measure.dirac (1 : Fin 2)

private instance : IsProbabilityMeasure coinMeasure := by
  constructor
  unfold coinMeasure
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma coinMeasure_map_flip :
    coinMeasure.map (fun b : Fin 2 => (1 : Fin 2) - b) = coinMeasure := by
  have hmeas : Measurable (fun b : Fin 2 => (1 : Fin 2) - b) := measurable_of_finite _
  unfold coinMeasure
  rw [Measure.map_add _ _ hmeas, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac, Measure.map_dirac]
  have h0 : (1 : Fin 2) - 0 = 1 := by decide
  have h1 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h0, h1, add_comm]

private lemma not_measurable_free_ultrafilter (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.atTop) :
    ¬ MeasurableSet {x : ℕ → Fin 2 | {j : ℕ | x j = 0} ∈ U} := by
  intro hmeas
  let A : Set (ℕ → Fin 2) := {x : ℕ → Fin 2 | {j : ℕ | x j = 0} ∈ U}
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ => coinMeasure)
  let s : ℕ → MeasurableSpace (ℕ → Fin 2) := fun i =>
    MeasurableSpace.comap (fun x : ℕ → Fin 2 => x i) inferInstance
  have hs_le : ∀ i : ℕ, s i ≤ MeasurableSpace.pi := fun i =>
    (measurable_pi_apply i).comap_le
  have hindep_fun : iIndepFun (fun (i : ℕ) (x : ℕ → Fin 2) => x i) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    have hid : (fun (x : ℕ → Fin 2) (i : ℕ) => x i) = id := rfl
    rw [hid, Measure.map_id]
    dsimp only [μ]
    congr 1
    funext i
    exact (Measure.infinitePi_map_eval (μ := fun _ : ℕ => coinMeasure) i).symm
  have hindep : iIndep s μ := hindep_fun
  have htail : MeasurableSet[Filter.limsup s Filter.atTop] A := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    rw [MeasurableSpace.measurableSet_iInf]
    intro N
    let trunc : (ℕ → Fin 2) → (ℕ → Fin 2) := fun x k => if k < N then 0 else x k
    have htrunc_eq : trunc ⁻¹' A = A := by
      ext x
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq]
      have htailN : Set.Ici N ∈ (U : Filter ℕ) := hU (Filter.Ici_mem_atTop N)
      have hev : ∀ᶠ j in (U : Filter ℕ), (trunc x j = 0) ↔ (x j = 0) := by
        filter_upwards [htailN] with j hj
        have hnot : ¬ j < N := not_lt.mpr hj
        simp [trunc, hnot]
      exact Filter.eventually_congr hev
    rw [← htrunc_eq]
    have htrunc_meas : @Measurable (ℕ → Fin 2) (ℕ → Fin 2) (⨆ i ≥ N, s i) MeasurableSpace.pi trunc := by
      refine @measurable_pi_lambda (ℕ → Fin 2) ℕ (fun _ => Fin 2) (⨆ i ≥ N, s i) _ trunc fun k => ?_
      by_cases hk : k < N
      · have : (fun x : ℕ → Fin 2 => trunc x k) = fun _ => (0 : Fin 2) := by
          ext x; simp [trunc, hk]
        rw [this]
        exact @measurable_const (Fin 2) (ℕ → Fin 2) _ (⨆ i ≥ N, s i) 0
      · have hkN : N ≤ k := not_lt.mp hk
        have : (fun x : ℕ → Fin 2 => trunc x k) = fun x => x k := by
          ext x; simp [trunc, hk]
        rw [this]
        exact Measurable.mono (comap_measurable (fun x : ℕ → Fin 2 => x k))
          (le_iSup₂_of_le k hkN le_rfl) le_rfl
    exact htrunc_meas hmeas
  have h01 : μ A = 0 ∨ μ A = 1 :=
    measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hindep htail
  let flip : (ℕ → Fin 2) → (ℕ → Fin 2) := fun x k => (1 : Fin 2) - x k
  have hflip_meas : Measurable flip := by
    rw [measurable_pi_iff]
    intro k
    exact (measurable_of_finite (fun b : Fin 2 => (1 : Fin 2) - b)).comp (measurable_pi_apply k)
  have hflip_mp : μ.map flip = μ := by
    have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coinMeasure)
      (f := fun (_ : ℕ) (b : Fin 2) => (1 : Fin 2) - b) (fun _ => measurable_of_finite _)
    rw [h1]
    congr 1
    funext _
    exact coinMeasure_map_flip
  have hflip_pre : flip ⁻¹' A = Aᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, A, Set.mem_ofPred_eq, flip]
    have hset : {j : ℕ | (1 : Fin 2) - x j = 0} = {j : ℕ | x j = 0}ᶜ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      have hfin : ∀ b : Fin 2, ((1 : Fin 2) - b = 0 ↔ ¬ b = 0) := by decide
      exact hfin (x j)
    rw [hset, Ultrafilter.compl_mem_iff_notMem]
  have hμ_eq : μ A = μ Aᶜ := by
    calc μ A = (μ.map flip) A := by rw [hflip_mp]
      _ = μ (flip ⁻¹' A) := Measure.map_apply hflip_meas hmeas
      _ = μ Aᶜ := by rw [hflip_pre]
  have hsum : μ A + μ Aᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [← hμ_eq] at hsum
  rcases h01 with h0 | h1
  · rw [h0, zero_add] at hsum
    exact zero_ne_one hsum
  · rw [h1] at hsum
    norm_num at hsum

theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  intro F hF hmeas_borel
  have hmem_gt2 : {n : ℕ | blockEnd 2 < n} ∈ (F : Filter ℕ) :=
    hF (Filter.Ioi_mem_atTop (blockEnd 2))
  have hpart : {n : ℕ | blockIdx n % 2 = 1} ∈ (F : Filter ℕ) ∨
      {n : ℕ | blockIdx n % 2 = 0} ∈ (F : Filter ℕ) := by
    have hcompl : {n : ℕ | blockIdx n % 2 = 0} = {n : ℕ | blockIdx n % 2 = 1}ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      omega
    rw [hcompl]
    exact Ultrafilter.mem_or_compl_mem F _
  have hchoose : ∃ r : ℕ, (r = 0 ∨ r = 1) ∧
      {n : ℕ | blockIdx n % 2 = (1 - r) % 2} ∈ (F : Filter ℕ) := by
    rcases hpart with h1 | h0
    · exact ⟨0, Or.inl rfl, by simpa using h1⟩
    · exact ⟨1, Or.inr rfl, by simpa using h0⟩
  rcases hchoose with ⟨r, hr, hpar_mem⟩
  let G : Ultrafilter ℕ := F.map (pairIdx r)
  have hG_free : (G : Filter ℕ) ≤ Filter.atTop := by
    intro s hs
    rw [Filter.mem_atTop_sets] at hs
    rcases hs with ⟨J, hJ⟩
    have hmem : {n : ℕ | blockEnd (2 * J + 2) < n} ∈ (F : Filter ℕ) :=
      hF (Filter.Ioi_mem_atTop (blockEnd (2 * J + 2)))
    change pairIdx r ⁻¹' s ∈ (F : Filter ℕ)
    refine Filter.mem_of_superset hmem fun n hn => ?_
    have hk : 2 * J + 2 ≤ blockIdx n := blockIdx_ge_of_gt hn
    apply hJ
    unfold pairIdx
    omega
  let S : Set (ℕ → Fin 2) :=
    {a : ℕ → Fin 2 | Filter.Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ))
      (F : Filter ℕ) (nhds (0 : ℝ))}
  have hpre : blockMap r ⁻¹' S = {x : ℕ → Fin 2 | {j : ℕ | x j = 0} ∈ G} := by
    ext x
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
    constructor
    · intro htend
      by_contra hnot
      have h1mem : {j : ℕ | x j = 1} ∈ (G : Filter ℕ) := by
        have hcompl : {j : ℕ | x j = 1} = {j : ℕ | x j = 0}ᶜ := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          have hfin : ∀ b : Fin 2, (b = 1 ↔ ¬ b = 0) := by decide
          exact hfin (x j)
        rw [hcompl]
        exact Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have h1F : {n : ℕ | x (pairIdx r n) = 1} ∈ (F : Filter ℕ) := h1mem
      have hlt : ∀ᶠ n in (F : Filter ℕ),
          (((Finset.Icc 1 n).filter (fun k => blockMap r x k = 1)).card : ℝ) / (n : ℝ) < 1 / 2 :=
        htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hev : ∀ᶠ n in (F : Filter ℕ),
          blockEnd 2 < n ∧ blockIdx n % 2 = (1 - r) % 2 ∧ x (pairIdx r n) = 1 ∧
          (((Finset.Icc 1 n).filter (fun k => blockMap r x k = 1)).card : ℝ) / (n : ℝ) < 1 / 2 := by
        filter_upwards [hmem_gt2, hpar_mem, h1F, hlt] with n h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨n, hn_gt, hn_par, hx1, hdens_lt⟩ := hev.exists
      set k := blockIdx n
      have hk2 : 2 ≤ k := blockIdx_ge_of_gt hn_gt
      have hn2 : 2 ≤ n := by have := blockEnd_pos 2; omega
      have hsub : Finset.Ioc (blockEnd (k - 1)) n ⊆
          (Finset.Icc 1 n).filter (fun m => blockMap r x m = 1) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hm2 : 2 ≤ m := by have := blockEnd_pos (k - 1); omega
        refine ⟨⟨by omega, hm.2⟩, ?_⟩
        unfold blockMap
        rw [if_neg (by omega : ¬ m ≤ 1), pairIdx_eq_on_pair hr hn_gt hn_par hm.1 hm.2, hx1]
      have hcard_ge : n - blockEnd (k - 1) ≤
          ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card := by
        calc n - blockEnd (k - 1) = (Finset.Ioc (blockEnd (k - 1)) n).card := by
              rw [Nat.card_Ioc]
          _ ≤ ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card :=
              Finset.card_le_card hsub
      have hblk_lt : blockEnd k < n := blockEnd_blockIdx_lt hn2
      have hblk_step : 2 * blockEnd (k - 1) ≤ blockEnd k := by
        have hEq : blockEnd k = (k + 1) * blockEnd (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [blockEnd_succ]
          congr 1
          omega
        rw [hEq]
        have := blockEnd_pos (k - 1)
        nlinarith
      have h2le : 2 * blockEnd (k - 1) ≤ n := by omega
      have hcard_half : (n : ℝ) ≤
          2 * (((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card : ℝ) := by
        have : n ≤ 2 * ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card := by omega
        exact_mod_cast this
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdens_ge : (1 / 2 : ℝ) ≤
          (((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hn_pos]
        linarith
      linarith
    · intro h0mem
      have h0F : {n : ℕ | x (pairIdx r n) = 0} ∈ (F : Filter ℕ) := h0mem
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      have hK_mem : {n : ℕ | blockEnd (max K 2) < n} ∈ (F : Filter ℕ) :=
        hF (Filter.Ioi_mem_atTop (blockEnd (max K 2)))
      filter_upwards [hK_mem, hpar_mem, h0F] with n hn_K hn_par hx0
      have hn_gt : blockEnd 2 < n :=
        lt_of_le_of_lt (blockEnd_strictMono.monotone (le_max_right K 2)) hn_K
      set k := blockIdx n
      have hk_ge : max K 2 ≤ k := blockIdx_ge_of_gt hn_K
      have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hk_ge
      have hkK : K ≤ k := le_trans (le_max_left K 2) hk_ge
      have hn2 : 2 ≤ n := by have := blockEnd_pos 2; omega
      have hsub : (Finset.Icc 1 n).filter (fun m => blockMap r x m = 1) ⊆
          Finset.Icc 1 (blockEnd (k - 1)) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        refine ⟨hm.1.1, ?_⟩
        by_contra hgt
        push Not at hgt
        have hm2 : 2 ≤ m := by have := blockEnd_pos (k - 1); omega
        have hval : blockMap r x m = 0 := by
          unfold blockMap
          rw [if_neg (by omega : ¬ m ≤ 1), pairIdx_eq_on_pair hr hn_gt hn_par hgt hm.1.2, hx0]
        rw [hval] at hm
        exact (by decide : (0 : Fin 2) ≠ 1) hm.2
      have hcard_le : ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card ≤
          blockEnd (k - 1) := by
        calc ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card
            ≤ (Finset.Icc 1 (blockEnd (k - 1))).card := Finset.card_le_card hsub
          _ = blockEnd (k - 1) := by rw [Nat.card_Icc]; omega
      have hblk_lt : blockEnd k < n := blockEnd_blockIdx_lt hn2
      have hblk_eq : blockEnd k = (k + 1) * blockEnd (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [blockEnd_succ]
        congr 1
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdens_nn : 0 ≤
          (((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card : ℝ) / (n : ℝ) := by
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdens_nn]
      have h1 : (((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card : ℝ) / (n : ℝ) ≤
          1 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have hnat : ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card * (k + 1) ≤ n := by
          calc ((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card * (k + 1)
              ≤ blockEnd (k - 1) * (k + 1) := Nat.mul_le_mul_right _ hcard_le
            _ = blockEnd k := by rw [hblk_eq, mul_comm]
            _ ≤ n := hblk_lt.le
        have hcast : (((Finset.Icc 1 n).filter (fun m => blockMap r x m = 1)).card : ℝ) *
            ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hK_le_k : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
        have h1e : 1 < ε * (K : ℝ) := (div_lt_iff₀ hε).mp hK |>.trans_eq (mul_comm _ _)
        nlinarith
      linarith
  have hmeas_pre_borel : @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {x : ℕ → Fin 2 | {j : ℕ | x j = 0} ∈ G} := by
    rw [← hpre]
    exact (continuous_blockMap r).borel_measurable hmeas_borel
  have hborel_eq : borel (ℕ → Fin 2) = MeasurableSpace.pi := BorelSpace.measurable_eq.symm
  rw [hborel_eq] at hmeas_pre_borel
  exact not_measurable_free_ultrafilter G hG_free hmeas_pre_borel
