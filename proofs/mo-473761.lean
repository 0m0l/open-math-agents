import OMAStatements.S_mo_473761
import Mathlib

open Filter Topology PowerSeries

private lemma ultrametric_norm_sum_le_sup' {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → K) :
    ‖∑ i ∈ s, f i‖ ≤ s.sup' hs (fun i => ‖f i‖) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons, Finset.sup'_cons ht]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max_left _ ih)

private lemma ultrametric_summable_of_tendsto_zero {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {f : ℕ → K}
    (hf : Tendsto f atTop (nhds 0)) : Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf ε hε
  refine ⟨Finset.range N, fun s hs => ?_⟩
  by_cases hne : s.Nonempty
  · have hsup := ultrametric_norm_sum_le_sup' s hne f
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖f i‖)
    have hge : N ≤ i := by
      by_contra hlt
      exact Finset.disjoint_left.mp hs hi (Finset.mem_range.mpr (by omega))
    have hlt := hN i hge
    rw [dist_zero_right] at hlt
    exact lt_of_le_of_lt (by rwa [himax] at hsup) hlt
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact hε

private lemma mul_tendsto_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (π : K) (hπ0 : 0 < ‖π‖) (n : ℕ) (f g : PowerSeries K)
    (hf : Tendsto (fun k : ℕ => ‖coeff k f‖ * ‖π‖ ^ (k * n)) atTop (nhds 0))
    (hg : Tendsto (fun k : ℕ => ‖coeff k g‖ * ‖π‖ ^ (k * n)) atTop (nhds 0)) :
    Tendsto (fun k : ℕ => ‖coeff k (f * g)‖ * ‖π‖ ^ (k * n)) atTop (nhds 0) := by
  have hbound : ∀ (a : PowerSeries K),
      Tendsto (fun k : ℕ => ‖coeff k a‖ * ‖π‖ ^ (k * n)) atTop (nhds 0) →
      ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ‖coeff k a‖ * ‖π‖ ^ (k * n) ≤ B := by
    intro a ha
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha 1 one_pos
    by_cases hN0 : N = 0
    · refine ⟨1, one_pos, fun k => ?_⟩
      have := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    · refine ⟨max 1 ((Finset.range N).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun k => ‖coeff k a‖ * ‖π‖ ^ (k * n))), by positivity, fun k => ?_⟩
      by_cases hk : k < N
      · exact le_trans (Finset.le_sup' (fun j => ‖coeff j a‖ * ‖π‖ ^ (j * n))
          (Finset.mem_range.mpr hk)) (le_max_right _ _)
      · have := hN k (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact le_trans this.le (le_max_left _ _)
  obtain ⟨Bf, hBf, hle_f⟩ := hbound f hf
  obtain ⟨Bg, hBg, hle_g⟩ := hbound g hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.1 hf (ε / Bg) (div_pos hε hBg)
  obtain ⟨Ng, hNg⟩ := Metric.tendsto_atTop.1 hg (ε / Bf) (div_pos hε hBf)
  refine ⟨Nf + Ng, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [PowerSeries.coeff_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal k).Nonempty :=
    ⟨(0, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)⟩
  have hnorm_sum := ultrametric_norm_sum_le_sup' (Finset.HasAntidiagonal.antidiagonal k) hne
    (fun p => coeff p.1 f * coeff p.2 g)
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      ‖coeff p.1 f * coeff p.2 g‖ * ‖π‖ ^ (k * n) < ε := by
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hpow : ‖π‖ ^ (k * n) = ‖π‖ ^ (p.1 * n) * ‖π‖ ^ (p.2 * n) := by
      rw [← hsum, add_mul, pow_add]
    rw [norm_mul, hpow,
      show ‖coeff p.1 f‖ * ‖coeff p.2 g‖ * (‖π‖ ^ (p.1 * n) * ‖π‖ ^ (p.2 * n)) =
        (‖coeff p.1 f‖ * ‖π‖ ^ (p.1 * n)) * (‖coeff p.2 g‖ * ‖π‖ ^ (p.2 * n)) by ring]
    by_cases h1 : Nf ≤ p.1
    · have hf1 := hNf p.1 h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hf1
      calc (‖coeff p.1 f‖ * ‖π‖ ^ (p.1 * n)) * (‖coeff p.2 g‖ * ‖π‖ ^ (p.2 * n))
          ≤ (‖coeff p.1 f‖ * ‖π‖ ^ (p.1 * n)) * Bg :=
            mul_le_mul_of_nonneg_left (hle_g p.2) (by positivity)
        _ < (ε / Bg) * Bg := mul_lt_mul_of_pos_right hf1 hBg
        _ = ε := div_mul_cancel₀ ε hBg.ne'
    · have h2 : Ng ≤ p.2 := by omega
      have hg2 := hNg p.2 h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hg2
      calc (‖coeff p.1 f‖ * ‖π‖ ^ (p.1 * n)) * (‖coeff p.2 g‖ * ‖π‖ ^ (p.2 * n))
          ≤ Bf * (‖coeff p.2 g‖ * ‖π‖ ^ (p.2 * n)) :=
            mul_le_mul_of_nonneg_right (hle_f p.1) (by positivity)
        _ < Bf * (ε / Bf) := mul_lt_mul_of_pos_left hg2 hBf
        _ = ε := mul_div_cancel₀ ε hBf.ne'
  calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 f * coeff p.2 g‖ * ‖π‖ ^ (k * n)
      ≤ ((Finset.HasAntidiagonal.antidiagonal k).sup' hne
          (fun p => ‖coeff p.1 f * coeff p.2 g‖)) * ‖π‖ ^ (k * n) :=
        mul_le_mul_of_nonneg_right hnorm_sum (by positivity)
    _ < ε := by
        obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' hne
          (fun p => ‖coeff p.1 f * coeff p.2 g‖)
        rw [hpmax]; exact hterm p hp

theorem OMA.solution : type_of% @OMA.S_mo_473761.main := by
  intro K _ _ _ π hπ0 hπ1
  let T : ℕ → Subalgebra K (PowerSeries K) := fun n =>
    { carrier := { f | Tendsto (fun k : ℕ => ‖coeff k f‖ * ‖π‖ ^ (k * n)) atTop (nhds 0) }
      mul_mem' := fun {f g} hf hg => mul_tendsto_zero π hπ0 n f g hf hg
      one_mem' := by
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
        have : k ≠ 0 := by omega
        simp [PowerSeries.coeff_one, this]
      add_mem' := fun {f g} hf hg => by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_) (by simpa using hf.add hg)
        rw [map_add]
        calc ‖coeff k f + coeff k g‖ * ‖π‖ ^ (k * n)
            ≤ (‖coeff k f‖ + ‖coeff k g‖) * ‖π‖ ^ (k * n) :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
          _ = ‖coeff k f‖ * ‖π‖ ^ (k * n) + ‖coeff k g‖ * ‖π‖ ^ (k * n) := by ring
      zero_mem' := by simp
      algebraMap_mem' := fun c => by
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
        have : k ≠ 0 := by omega
        simp [PowerSeries.coeff_C, this] }
  have hT_mono : Monotone T := fun n m hnm f hf => by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hf
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hπ0.le hπ1.le (Nat.mul_le_mul_left k hnm)) (norm_nonneg _)
  let Odag : Subalgebra K (PowerSeries K) := ⨆ n : ℕ, T n
  have hmem_Odag : ∀ f, f ∈ Odag ↔ ∃ n, f ∈ T n := fun f => by
    have hdir : Directed (· ≤ ·) T := hT_mono.directed_le
    constructor
    · intro hf
      have hsup : (⨆ n : ℕ, (T n : Set (PowerSeries K))) = (Odag : Set (PowerSeries K)) :=
        (Subalgebra.coe_iSup_of_directed hdir).symm
      have hmem : f ∈ (Odag : Set (PowerSeries K)) := hf
      rw [← hsup] at hmem
      exact Set.mem_iUnion.mp hmem
    · rintro ⟨n, hn⟩
      exact Algebra.mem_iSup_of_mem n hn
  have hconv : ∀ n f, f ∈ T n → ∀ z : K, ‖z‖ ≤ ‖π‖ ^ n →
      Summable (fun k : ℕ => coeff k f * z ^ k) := fun n f hf z hz => by
    refine ultrametric_summable_of_tendsto_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hf
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (by
        calc ‖z‖ ^ k ≤ (‖π‖ ^ n) ^ k := pow_le_pow_left₀ (norm_nonneg _) hz k
          _ = ‖π‖ ^ (k * n) := by rw [← pow_mul, mul_comm])
      (norm_nonneg _)
  have hpoly : ∀ p : Polynomial K, (p : PowerSeries K) ∈ T 0 := fun p => by
    refine tendsto_atTop_of_eventually_const (i₀ := p.natDegree + 1) fun k hk => ?_
    simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  have hT0_strict : ∃ f, f ∈ T 0 ∧ ∀ p : Polynomial K, (p : PowerSeries K) ≠ f := by
    let f : PowerSeries K := PowerSeries.mk fun k => π ^ k
    refine ⟨f, ?_, fun p hp => ?_⟩
    · simpa [T, f, norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1
    · have hc := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      simp [f, Polynomial.coeff_coe] at hc
      exact pow_ne_zero (p.natDegree + 1) hπne hc.symm
  have hOdag_strict : ∃ f, f ∈ Odag ∧ f ∉ T 0 := by
    let f : PowerSeries K := PowerSeries.mk fun k => (π⁻¹) ^ k
    refine ⟨f, (hmem_Odag f).2 ⟨2, ?_⟩, ?_⟩
    · have heq : (fun k : ℕ => ‖coeff k f‖ * ‖π‖ ^ (k * 2)) = fun k => ‖π‖ ^ k := by
        funext k
        simp only [f, PowerSeries.coeff_mk, norm_pow, norm_inv, inv_pow]
        rw [show k * 2 = k + k by ring, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k hπ0.ne'), one_mul]
      change Tendsto (fun k : ℕ => ‖coeff k f‖ * ‖π‖ ^ (k * 2)) atTop (nhds 0)
      rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1
    · intro h0
      have hge : ∀ k : ℕ, 1 ≤ ‖coeff k f‖ * ‖π‖ ^ (k * 0) := fun k => by
        simp only [f, PowerSeries.coeff_mk, norm_pow, norm_inv, inv_pow, mul_zero, pow_zero, mul_one]
        exact one_le_inv₀ (pow_pos hπ0 k) |>.2 (pow_le_one₀ hπ0.le hπ1.le)
      have hlt := (Metric.tendsto_atTop.1 h0) (1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := hlt
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      linarith [hge N]
  have hnot_all : ∃ f : PowerSeries K, f ∉ Odag := by
    let f : PowerSeries K := PowerSeries.mk fun k => (π⁻¹) ^ (k * k)
    refine ⟨f, fun hf => ?_⟩
    obtain ⟨n, hn⟩ := (hmem_Odag f).1 hf
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hn) (1 / 2) (by norm_num)
    let k := max N n
    have hk := hN k (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    have hge : 1 ≤ ‖coeff k f‖ * ‖π‖ ^ (k * n) := by
      simp only [f, PowerSeries.coeff_mk, norm_pow, norm_inv, inv_pow]
      have hle : k * n ≤ k * k := Nat.mul_le_mul_left k (le_max_right _ _)
      have hsplit : k * k = k * n + (k * k - k * n) := by omega
      rw [hsplit, pow_add, mul_inv, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero _ hπ0.ne'), one_mul]
      exact (one_le_inv₀ (pow_pos hπ0 _)).2 (pow_le_one₀ hπ0.le hπ1.le)
    linarith
  have hdom : IsDomain Odag := Subtype.val_injective.isDomain Odag.val.toRingHom
  have hunit : ∀ f : Odag, IsUnit f ↔ PowerSeries.constantCoeff f.1 ≠ 0 := by
    intro f
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : PowerSeries.constantCoeff u.1.1 * PowerSeries.constantCoeff u.inv.1 = 1 := by
        rw [← map_mul]; exact congrArg (fun x : Odag => PowerSeries.constantCoeff x.1) u.val_inv
      exact left_ne_zero_of_mul_eq_one h1
    · intro hc
      -- Reduce to f = 1 - g with constantCoeff g = 0 and g ∈ T n
      let c := PowerSeries.constantCoeff f.1
      let g : PowerSeries K := 1 - PowerSeries.C c⁻¹ * f.1
      have hg0 : PowerSeries.constantCoeff g = 0 := by
        simp [g, c, inv_mul_cancel₀ hc]
      obtain ⟨n, hn⟩ := (hmem_Odag f.1).1 f.2
      have hgn : g ∈ T n := by
        refine (T n).sub_mem (T n).one_mem ?_
        have hC : PowerSeries.C c⁻¹ ∈ T n := (T n).algebraMap_mem c⁻¹
        exact (T n).mul_mem hC hn
      -- Choose m ≥ n so that ‖coeff k g‖ * ‖π‖^(k*m) ≤ ‖π‖ for ALL k ≥ 1
      obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 hgn) 1 one_pos
      have hM : ∃ M : ℕ, ∀ k : ℕ, 1 ≤ k → ‖coeff k g‖ * ‖π‖ ^ (k * (n + M)) ≤ ‖π‖ := by
        have hsmall : ∀ k : ℕ, ∃ m : ℕ, ‖coeff k g‖ * ‖π‖ ^ (k * (n + m)) ≤ ‖π‖ := by
          intro k
          by_cases hk0 : k = 0
          · subst hk0; simp [hg0]
          · have htd : Tendsto (fun m : ℕ => ‖coeff k g‖ * (‖π‖ ^ k) ^ m * ‖π‖ ^ (k * n))
                atTop (nhds 0) := by
              have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hπ0.le k)
                (pow_lt_one₀ hπ0.le hπ1 hk0)
              simpa using (h1.const_mul (‖coeff k g‖)).mul_const (‖π‖ ^ (k * n))
            obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 htd) ‖π‖ hπ0
            refine ⟨m, ?_⟩
            have := hm m le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
            have heq : ‖π‖ ^ (k * (n + m)) = (‖π‖ ^ k) ^ m * ‖π‖ ^ (k * n) := by
              rw [mul_add, pow_add, pow_mul, pow_mul, mul_comm]
            rw [heq]; linarith
        choose mm hmm using hsmall
        refine ⟨max 1 ((Finset.range K0).sup mm), fun k hk => ?_⟩
        by_cases hlt : k < K0
        · have hle : mm k ≤ max 1 ((Finset.range K0).sup mm) :=
            le_trans (Finset.le_sup (Finset.mem_range.mpr hlt)) (le_max_right _ _)
          exact le_trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hπ0.le hπ1.le (Nat.mul_le_mul_left k (Nat.add_le_add_left hle n)))
            (norm_nonneg _)) (hmm k)
        · have hge := hK0 k (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hge
          have h1M : 1 ≤ max 1 ((Finset.range K0).sup mm) := le_max_left _ _
          have heq : ‖π‖ ^ (k * (n + max 1 ((Finset.range K0).sup mm))) =
              ‖π‖ ^ (k * n) * ‖π‖ ^ (k * max 1 ((Finset.range K0).sup mm)) := by
            rw [mul_add, pow_add]
          rw [heq, ← mul_assoc]
          calc (‖coeff k g‖ * ‖π‖ ^ (k * n)) * ‖π‖ ^ (k * max 1 ((Finset.range K0).sup mm))
              ≤ 1 * ‖π‖ ^ 1 := mul_le_mul hge.le
                (pow_le_pow_of_le_one hπ0.le hπ1.le (by nlinarith))
                (by positivity) zero_le_one
            _ = ‖π‖ := by simp
      obtain ⟨M, hM⟩ := hM
      let m := n + M
      have hgpow : ∀ r k : ℕ, ‖coeff k (g ^ r)‖ * ‖π‖ ^ (k * m) ≤ ‖π‖ ^ r := by
        intro r
        induction r with
        | zero =>
          intro k; cases k with
          | zero => simp
          | succ k => simp [PowerSeries.coeff_one]
        | succ r ih =>
          intro k
          rw [pow_succ, PowerSeries.coeff_mul]
          have hne : (Finset.HasAntidiagonal.antidiagonal k).Nonempty :=
            ⟨(0, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)⟩
          have hns := ultrametric_norm_sum_le_sup' (Finset.HasAntidiagonal.antidiagonal k) hne
            (fun p => coeff p.1 (g ^ r) * coeff p.2 g)
          obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' hne
            (fun p => ‖coeff p.1 (g ^ r) * coeff p.2 g‖)
          calc ‖∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, coeff q.1 (g ^ r) * coeff q.2 g‖ * ‖π‖ ^ (k * m)
              ≤ ‖coeff p.1 (g ^ r) * coeff p.2 g‖ * ‖π‖ ^ (k * m) := by
                rw [← hpmax]; exact mul_le_mul_of_nonneg_right hns (by positivity)
            _ = (‖coeff p.1 (g ^ r)‖ * ‖π‖ ^ (p.1 * m)) *
                (‖coeff p.2 g‖ * ‖π‖ ^ (p.2 * m)) := by
                rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, add_mul, pow_add]; ring
            _ ≤ ‖π‖ ^ r * ‖π‖ := by
                by_cases hp2 : p.2 = 0
                · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hg0]; positivity
                · exact mul_le_mul (ih p.1) (hM p.2 (by omega)) (by positivity) (by positivity)
            _ = ‖π‖ ^ (r + 1) := by rw [pow_succ]
      -- Now (1 - g)⁻¹ in PowerSeries K lies in T (m + 1)!
      have h1g_unit : IsUnit (1 - g) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        simp [hg0]
      let invf : PowerSeries K := PowerSeries.C c⁻¹ * (h1g_unit.unit⁻¹).1
      have hinv_eq : f.1 * invf = 1 := by
        have hfg : PowerSeries.C c⁻¹ * f.1 = 1 - g := by simp [g]
        calc f.1 * invf = (PowerSeries.C c⁻¹ * f.1) * (h1g_unit.unit⁻¹).1 := by
              dsimp [invf]; ring
          _ = (1 - g) * (h1g_unit.unit⁻¹).1 := by rw [hfg]
          _ = 1 := h1g_unit.mul_val_inv
      have hcoeff_inv : ∀ k : ℕ, ‖coeff k (h1g_unit.unit⁻¹).1‖ * ‖π‖ ^ (k * m) ≤ 1 := by
        intro k
        -- (1 - g) * (∑_{r ≤ k} g^r) = 1 - g^{k+1}, and X^{k+1} ∣ g^{k+1}
        have hgeom : (1 - g) * ∑ r ∈ Finset.range (k + 1), g ^ r = 1 - g ^ (k + 1) := by
          have := mul_geom_sum g (k + 1)
          calc (1 - g) * ∑ r ∈ Finset.range (k + 1), g ^ r
              = -((g - 1) * ∑ r ∈ Finset.range (k + 1), g ^ r) := by ring
            _ = -(g ^ (k + 1) - 1) := by rw [this]
            _ = 1 - g ^ (k + 1) := by ring
        have hdvd_g : ∀ r j : ℕ, j < r → coeff j (g ^ r) = 0 := by
          intro r
          induction r with
          | zero => intro j hj; omega
          | succ r ih =>
            intro j hj
            rw [pow_succ, PowerSeries.coeff_mul]
            apply Finset.sum_eq_zero; intro p hp
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            by_cases hp2 : p.2 = 0
            · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hg0]
            · simp [ih p.1 (by omega)]
        have hagree : ∀ j ≤ k, coeff j (h1g_unit.unit⁻¹).1 =
            coeff j (∑ r ∈ Finset.range (k + 1), g ^ r) := by
          intro j hj
          have heq : (h1g_unit.unit⁻¹).1 - ∑ r ∈ Finset.range (k + 1), g ^ r =
              (h1g_unit.unit⁻¹).1 * g ^ (k + 1) := by
            have := congrArg ((h1g_unit.unit⁻¹).1 * ·) hgeom
            simp only [← mul_assoc, h1g_unit.val_inv_mul, one_mul, mul_sub, mul_one] at this
            calc (h1g_unit.unit⁻¹).1 - ∑ r ∈ Finset.range (k + 1), g ^ r
                = (h1g_unit.unit⁻¹).1 - ((h1g_unit.unit⁻¹).1 - (h1g_unit.unit⁻¹).1 * g ^ (k + 1)) := by
                  rw [this]
              _ = (h1g_unit.unit⁻¹).1 * g ^ (k + 1) := by ring
          have hc0 : coeff j ((h1g_unit.unit⁻¹).1 * g ^ (k + 1)) = 0 := by
            rw [PowerSeries.coeff_mul]
            apply Finset.sum_eq_zero; intro p hp
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            simp [hdvd_g (k + 1) p.2 (by omega)]
          exact sub_eq_zero.mp (by rw [← map_sub, heq, hc0])
        rw [hagree k le_rfl, map_sum]
        have hns := ultrametric_norm_sum_le_sup' (Finset.range (k + 1))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (fun r => coeff k (g ^ r))
        obtain ⟨r, _, hrmax⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (fun r => ‖coeff k (g ^ r)‖)
        calc ‖∑ r ∈ Finset.range (k + 1), coeff k (g ^ r)‖ * ‖π‖ ^ (k * m)
            ≤ ‖coeff k (g ^ r)‖ * ‖π‖ ^ (k * m) := by
              rw [← hrmax]; exact mul_le_mul_of_nonneg_right hns (by positivity)
          _ ≤ ‖π‖ ^ r := hgpow r k
          _ ≤ 1 := pow_le_one₀ hπ0.le hπ1.le
      have hinv_mem : (h1g_unit.unit⁻¹).1 ∈ T (m + 1) := by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1)
        rw [mul_add, mul_one, pow_add, ← mul_assoc]
        calc (‖coeff k (h1g_unit.unit⁻¹).1‖ * ‖π‖ ^ (k * m)) * ‖π‖ ^ k
            ≤ 1 * ‖π‖ ^ k := mul_le_mul_of_nonneg_right (hcoeff_inv k) (by positivity)
          _ = ‖π‖ ^ k := one_mul _
      have hinv_Odag : invf ∈ Odag :=
        (hmem_Odag invf).2 ⟨m + 1, (T (m + 1)).mul_mem ((T (m + 1)).algebraMap_mem c⁻¹) hinv_mem⟩
      exact ⟨⟨f, ⟨invf, hinv_Odag⟩, Subtype.ext hinv_eq, Subtype.ext (by rw [mul_comm]; exact hinv_eq)⟩, rfl⟩
  have hloc : IsLocalRing Odag :=
    IsLocalRing.of_nonunits_add fun a b ha hb hsum => by
      have ha0 : PowerSeries.constantCoeff a.1 = 0 := by
        by_contra hne; exact ha ((hunit a).2 hne)
      have hb0 : PowerSeries.constantCoeff b.1 = 0 := by
        by_contra hne; exact hb ((hunit b).2 hne)
      have hs0 := (hunit (a + b)).1 hsum
      simp [map_add, ha0, hb0] at hs0
  have hX_mem : PowerSeries.X ∈ Odag := (hmem_Odag PowerSeries.X).2 ⟨0, by
    simpa [Polynomial.coe_X] using hpoly Polynomial.X⟩
  let Xo : Odag := ⟨PowerSeries.X, hX_mem⟩
  have hX_irred : Irreducible Xo := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := (hunit Xo).1 hu; simp [Xo] at this
    · have h0 : PowerSeries.constantCoeff a.1 * PowerSeries.constantCoeff b.1 = 0 := by
        rw [← map_mul]; exact (congrArg (fun z : Odag => PowerSeries.constantCoeff z.1) hab).symm.trans (by simp [Xo])
      rcases mul_eq_zero.mp h0 with ha | hb
      · right; refine (hunit b).2 fun hb0 => ?_
        have h1 := congrArg (fun z : Odag => coeff 1 z.1) hab
        rw [show coeff 1 Xo.1 = 1 by simp [Xo], Subalgebra.coe_mul, PowerSeries.coeff_mul] at h1
        have hzero : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, coeff p.1 a.1 * coeff p.2 b.1 = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          rcases Finset.HasAntidiagonal.mem_antidiagonal.mp hp with hsum
          match p with
          | (0, 1) => simp [PowerSeries.coeff_zero_eq_constantCoeff, ha]
          | (1, 0) => simp [PowerSeries.coeff_zero_eq_constantCoeff, hb0]
          | (i + 2, j) => omega
          | (i, j + 2) => omega
        rw [hzero] at h1; exact one_ne_zero h1
      · left; refine (hunit a).2 fun ha0 => ?_
        have h1 := congrArg (fun z : Odag => coeff 1 z.1) hab
        rw [show coeff 1 Xo.1 = 1 by simp [Xo], Subalgebra.coe_mul, PowerSeries.coeff_mul] at h1
        have hzero : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, coeff p.1 a.1 * coeff p.2 b.1 = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          rcases Finset.HasAntidiagonal.mem_antidiagonal.mp hp with hsum
          match p with
          | (0, 1) => simp [PowerSeries.coeff_zero_eq_constantCoeff, ha0]
          | (1, 0) => simp [PowerSeries.coeff_zero_eq_constantCoeff, hb]
          | (i + 2, j) => omega
          | (i, j + 2) => omega
        rw [hzero] at h1; exact one_ne_zero h1
  have hshift_mem : ∀ (f : PowerSeries K), f ∈ Odag →
      PowerSeries.constantCoeff f = 0 →
      ∃ g : PowerSeries K, g ∈ Odag ∧ f = PowerSeries.X * g := by
    intro f hf hf0
    let g : PowerSeries K := PowerSeries.mk fun k => coeff (k + 1) f
    obtain ⟨n, hn⟩ := (hmem_Odag f).1 hf
    have hgn : g ∈ T n := by
      have hshift : Tendsto (fun k : ℕ => ‖coeff (k + 1) f‖ * ‖π‖ ^ ((k + 1) * n)) atTop (nhds 0) :=
        hn.comp (tendsto_add_atTop_nat 1)
      have heq : (fun k : ℕ => ‖coeff k g‖ * ‖π‖ ^ (k * n)) =
          fun k => (‖coeff (k + 1) f‖ * ‖π‖ ^ ((k + 1) * n)) * (‖π‖ ^ n)⁻¹ := by
        funext k
        simp only [g, PowerSeries.coeff_mk, add_mul, one_mul, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n hπ0.ne'), mul_one]
      change Tendsto (fun k : ℕ => ‖coeff k g‖ * ‖π‖ ^ (k * n)) atTop (nhds 0)
      rw [heq]; simpa using hshift.mul_const (‖π‖ ^ n)⁻¹
    refine ⟨g, (hmem_Odag g).2 ⟨n, hgn⟩, ?_⟩
    ext k; cases k with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
    | succ k => simp [g, PowerSeries.coeff_succ_X_mul]
  have hdvd_factor : ∀ (f : Odag), f ≠ 0 → ∃ (r : ℕ) (u : Odag), IsUnit u ∧ f = Xo ^ r * u := by
    classical
    intro f hf
    have hne : ∃ k : ℕ, coeff k f.1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (Subtype.ext (PowerSeries.ext hall))
    let r := Nat.find hne
    have hstep : ∀ (t : ℕ) (h : Odag), (∀ j < t, coeff j h.1 = 0) →
        ∃ w : Odag, h = Xo ^ t * w := by
      intro t
      induction t with
      | zero => intro h _; exact ⟨h, by simp⟩
      | succ t ih =>
        intro h hh
        obtain ⟨g, hgO, hfg⟩ := hshift_mem h.1 h.2 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hh 0 (Nat.succ_pos t))
        have hg_zero : ∀ j < t, coeff j g = 0 := fun j hj => by
          have := congrArg (coeff (j + 1)) hfg
          rw [PowerSeries.coeff_succ_X_mul] at this
          rw [← this]; exact hh (j + 1) (Nat.succ_lt_succ hj)
        obtain ⟨w, hw⟩ := ih ⟨g, hgO⟩ hg_zero
        refine ⟨w, Subtype.ext ?_⟩
        rw [hfg, show g = (⟨g, hgO⟩ : Odag).1 from rfl, hw]
        simp [Xo, pow_succ', mul_assoc]
    obtain ⟨u, hu⟩ := hstep r f (fun j hj => by
      have := Nat.find_min hne hj; push Not at this; exact this)
    refine ⟨r, u, (hunit u).2 ?_, hu⟩
    intro hu0
    have hr := congrArg (fun z : Odag => coeff r z.1) hu
    have hcoeff_Xr : coeff r (Xo ^ r * u).1 = coeff 0 u.1 := by
      change coeff r (PowerSeries.X ^ r * u.1) = coeff 0 u.1
      clear hu hr hu0
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih]
    rw [hcoeff_Xr, PowerSeries.coeff_zero_eq_constantCoeff, hu0] at hr
    exact Nat.find_spec hne hr
  have hdvr : IsDiscreteValuationRing Odag :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨Xo, hX_irred, fun {f} hf => by
      obtain ⟨r, u, hu, hfu⟩ := hdvd_factor f hf
      exact ⟨r, ⟨hu.unit, by rw [hfu]; simp [mul_comm]⟩⟩⟩
  have hnot_complete : ¬ IsAdicComplete (Ideal.span ({Xo} : Set Odag)) Odag := by
    intro hcomp
    let seq : ℕ → Odag := fun N =>
      ⟨(∑ k ∈ Finset.range N, Polynomial.monomial k ((π⁻¹) ^ (k * k)) : Polynomial K),
        (hmem_Odag _).2 ⟨0, hpoly _⟩⟩
    have hcauchy : ∀ {m n : ℕ}, m ≤ n →
        seq m ≡ seq n [SMOD (Ideal.span ({Xo} : Set Odag)) ^ m • (⊤ : Submodule Odag Odag)] := by
      intro m n hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      have hzero : ∀ j < m, coeff j (seq m - seq n).1 = 0 := fun j hj => by
        have hdiff : (seq m - seq n).1 =
            -(∑ k ∈ Finset.Ico m n, ((Polynomial.monomial k ((π⁻¹) ^ (k * k)) : Polynomial K) : PowerSeries K)) := by
          dsimp [seq]
          change (↑(∑ k ∈ Finset.range m, Polynomial.monomial k ((π⁻¹) ^ (k * k)) : Polynomial K) : PowerSeries K) -
            (↑(∑ k ∈ Finset.range n, Polynomial.monomial k ((π⁻¹) ^ (k * k)) : Polynomial K) : PowerSeries K) = _
          rw [← Finset.sum_range_add_sum_Ico _ hmn]
          have hadd : ∀ p q : Polynomial K, ((p + q : Polynomial K) : PowerSeries K) = p + q :=
            fun p q => map_add Polynomial.coeToPowerSeries.ringHom p q
          have hcoe_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K),
              ((∑ k ∈ s, f k : Polynomial K) : PowerSeries K) = ∑ k ∈ s, (f k : PowerSeries K) := by
            intro s f
            induction s using Finset.cons_induction with
            | empty =>
              simp [map_zero]
            | cons a s ha ih =>
              rw [Finset.sum_cons, hadd, ih, Finset.sum_cons]
          rw [hadd]; simp_rw [hcoe_sum]
          ring
        rw [hdiff, map_neg, map_sum, neg_eq_zero]
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Polynomial.coeff_coe, Polynomial.coeff_monomial, if_neg (by omega)]
      have hfac : ∀ t (h : Odag), (∀ j < t, coeff j h.1 = 0) → ∃ w : Odag, h = Xo ^ t * w := by
        intro t; induction t with
        | zero => intro h _; exact ⟨h, by simp⟩
        | succ t ih =>
          intro h hh
          obtain ⟨g, hgO, hfg⟩ := hshift_mem h.1 h.2
            (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hh 0 (Nat.succ_pos t))
          obtain ⟨w, hw⟩ := ih ⟨g, hgO⟩ (fun j hj => by
            have := congrArg (coeff (j + 1)) hfg
            rw [PowerSeries.coeff_succ_X_mul] at this
            rw [← this]; exact hh (j + 1) (Nat.succ_lt_succ hj))
          refine ⟨w, Subtype.ext ?_⟩
          rw [hfg, show g = (⟨g, hgO⟩ : Odag).1 from rfl, hw]; simp [Xo, pow_succ', mul_assoc]
      obtain ⟨w, hw⟩ := hfac m (seq m - seq n) hzero
      exact ⟨w, trivial, hw.symm⟩
    obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec (f := seq) (fun hmn => hcauchy hmn)
    have hcoeff_L : ∀ k : ℕ, coeff k L.1 = (π⁻¹) ^ (k * k) := fun k => by
      have hmod := hL (k + 1)
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at hmod
      obtain ⟨w, _, hw⟩ := hmod
      have hck := congrArg (fun z : Odag => coeff k z.1) hw
      have hX0 : coeff k (Xo ^ (k + 1) * w).1 = 0 := by
        change coeff k (PowerSeries.X ^ (k + 1) * w.1) = 0
        have hgen : ∀ r j, j < r → coeff j (PowerSeries.X ^ r * w.1) = 0 := by
          intro r; induction r with
          | zero => intro j hj; omega
          | succ r ih =>
            intro j hj; cases j with
            | zero => simp [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
            | succ j => rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]; exact ih j (by omega)
        exact hgen (k + 1) k (Nat.lt_succ_self k)
      rw [smul_eq_mul] at hck
      rw [hX0] at hck
      have hseqk : coeff k (seq (k + 1)).1 = (π⁻¹) ^ (k * k) := by
        dsimp [seq]
        rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
      rw [Subalgebra.coe_sub, map_sub] at hck
      exact (eq_of_sub_eq_zero hck.symm).symm.trans hseqk
    have hLeq : L.1 = PowerSeries.mk fun k => (π⁻¹) ^ (k * k) := PowerSeries.ext fun k => by
      simp [hcoeff_L k]
    obtain ⟨n, hn⟩ := (hmem_Odag L.1).1 L.2
    rw [hLeq] at hn
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hn) (1 / 2) (by norm_num)
    let k := max N n
    have hk := hN k (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    have hge : 1 ≤ ‖coeff k (PowerSeries.mk fun k => (π⁻¹) ^ (k * k))‖ * ‖π‖ ^ (k * n) := by
      simp only [PowerSeries.coeff_mk, norm_pow, norm_inv, inv_pow]
      have hle : k * n ≤ k * k := Nat.mul_le_mul_left k (le_max_right _ _)
      have hsplit : k * k = k * n + (k * k - k * n) := by omega
      rw [hsplit, pow_add, mul_inv, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero _ hπ0.ne'), one_mul]
      exact (one_le_inv₀ (pow_pos hπ0 _)).2 (pow_le_one₀ hπ0.le hπ1.le)
    linarith
  exact ⟨T, Odag, fun _ _ => Iff.rfl, hT_mono, hmem_Odag, hconv, hpoly, hT0_strict,
    hOdag_strict, hnot_all, hdom, hunit, hloc, hdvr, ⟨hX_mem, hnot_complete⟩⟩
