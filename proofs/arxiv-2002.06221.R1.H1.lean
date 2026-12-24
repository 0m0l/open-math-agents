-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2002_06221_R1

/-!
# Proof of H1: Khintchine Divergence Theorem (1924)

Complete proof of `OMA.R_arxiv_2002_06221_R1.H1`: for every positive-dimensional affine subspace
`L ⊆ ℝ^1` and every positive antitone function `ψ : ℕ+ → ℝ` with `¬ Summable ψ`, the exceptional
set `{x ∈ L | ¬ Approximable ψ x}` has 1-dimensional Hausdorff measure `0`.

Proof architecture:
1. Isometric identification `EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ` identifies 1-dimensional Hausdorff
   measure with Lebesgue measure `volume` on `ℝ`.
2. Truncation: `truncFn ψ n = min (ψ n) (1 / (2 * n))` remains positive, antitone on `ℕ+`, and
   non-summable (if summable, antitone Cauchy tail bounds force `truncFn ψ n < 1 / (2 * n)`
   eventually, contradicting `¬ Summable ψ`).
3. Reduced-fraction intervals `coprimeSet f q ⊆ (0, 1)` for `q ≥ 2` are pairwise disjoint with
   exact Lebesgue measure `2 * (Nat.totient q) * f q / q`.
4. Pairwise overlap bound (`volume_coprimeSet_inter_le`): for `2 ≤ m < n`,
   `volume (coprimeSet f m ∩ coprimeSet f n) ≤ ENNReal.ofReal (8 * f m * f n)` via a direct
   fiber count over nonzero `t = a * (n / g) - b * (m / g)` with `g = gcd m n`.
5. Totient Abel summation: `∑ d ∈ Icc 1 k, φ(d) / d ≥ k / 2` (from `Nat.sum_totient`) implies
   `∑ q ∈ Icc M N, (φ(q) / q) * f q ≥ (1 / 2) * ∑ q ∈ Icc M N, f q - M * f M`.
6. Chung-Erdos / Paley-Zygmund second moment method yields `volume (⋃ q ≥ M, coprimeSet f q) ≥ 1/36`
   for every `M ≥ 2`, hence the limsup set has Lebesgue measure at least `1 / 36 > 0`.
7. Gallagher's ergodic zero-one law on `UnitAddCircle` (`AddCircle.addWellApproximable_ae_empty_or_univ`)
   upgrades positive measure to full measure on `UnitAddCircle`, and pullback across unit translates
   `Ioc k (k + 1)` concludes `volume {x : ℝ | ¬ Approximable1D ψ x} = 0`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal
open OMA.S_arxiv_2002_06221 (Approximable)

/-- Coordinate isometry `EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ`. -/
private noncomputable def euclideanFinOneIso : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 => r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [PiLp.dist_eq_of_L2]
    simp [Real.sqrt_sq dist_nonneg]

/-- Truncated approximation function `f(n) = min (ψ n) (1 / (2 * n))` extended by `0` at `0`. -/
private noncomputable def truncFn (ψ : ℕ+ → ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then min (ψ ⟨n, h⟩) (1 / (2 * (n : ℝ))) else 0

private lemma truncFn_pos {ψ : ℕ+ → ℝ} (hψ : ∀ q, 0 < ψ q) {n : ℕ} (hn : 0 < n) :
    0 < truncFn ψ n := by
  simp only [truncFn, dif_pos hn]
  refine lt_min (hψ ⟨n, hn⟩) ?_
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

private lemma truncFn_nonneg {ψ : ℕ+ → ℝ} (hψ : ∀ q, 0 < ψ q) (n : ℕ) :
    0 ≤ truncFn ψ n := by
  by_cases hn : 0 < n
  · exact le_of_lt (truncFn_pos hψ hn)
  · simp [truncFn, hn]

private lemma truncFn_le_psi (ψ : ℕ+ → ℝ) (q : ℕ+) :
    truncFn ψ (q : ℕ) ≤ ψ q := by
  simp only [truncFn, dif_pos q.pos]
  exact min_le_left _ _

private lemma truncFn_le_half_div (ψ : ℕ+ → ℝ) {n : ℕ} (hn : 0 < n) :
    truncFn ψ n ≤ 1 / (2 * (n : ℝ)) := by
  simp only [truncFn, dif_pos hn]
  exact min_le_right _ _

private lemma truncFn_anti {ψ : ℕ+ → ℝ} (hanti : Antitone ψ) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    truncFn ψ n ≤ truncFn ψ m := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  simp only [truncFn, dif_pos hm, dif_pos hn]
  refine min_le_min ?_ ?_
  · exact hanti (show (⟨m, hm⟩ : ℕ+) ≤ ⟨n, hn⟩ from hmn)
  · have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    have hle : 2 * (m : ℝ) ≤ 2 * (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    exact one_div_le_one_div_of_le hm_pos hle

/-- If `ψ : ℕ+ → ℝ` is positive, antitone, and non-summable, then `truncFn ψ` is non-summable. -/
private lemma not_summable_truncFn {ψ : ℕ+ → ℝ} (hψ : ∀ q, 0 < ψ q) (hanti : Antitone ψ)
    (hnsum : ¬ Summable ψ) :
    ¬ Summable (truncFn ψ) := by
  intro hsum
  set f := truncFn ψ
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, f i
  have hS : Tendsto S atTop (𝓝 (∑' i, f i)) := hsum.hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun n : ℕ => S (n + 1)) atTop (𝓝 (∑' i, f i)) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hhalf : Tendsto (fun n : ℕ => n / 2 + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have h2 : Tendsto (fun n : ℕ => S (n / 2 + 1)) atTop (𝓝 (∑' i, f i)) :=
    hS.comp hhalf
  have hdiff : Tendsto (fun n : ℕ => S (n + 1) - S (n / 2 + 1)) atTop (𝓝 0) := by
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdiff) (1 / 4) (by norm_num)
  let N : ℕ := max N₀ 2
  have hev : ∀ n : ℕ, N ≤ n → f n < 1 / (2 * (n : ℝ)) := by
    intro n hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlt4 : S (n + 1) - S (n / 2 + 1) < 1 / 4 := by
      have hdist := hN₀ n hn0
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    have hsum_ico : S (n + 1) - S (n / 2 + 1) =
        ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), f i := by
      dsimp only [S]
      exact (Finset.sum_Ico_eq_sub f (by omega : n / 2 + 1 ≤ n + 1)).symm
    have hge : ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), f n ≤
        ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), f i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : 0 < i := by
        have := (Finset.mem_Ico.mp hi).1
        omega
      have hi2 : i ≤ n := by
        have := (Finset.mem_Ico.mp hi).2
        omega
      exact truncFn_anti hanti hi1 hi2
    have hcard : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) * f n ≤
        S (n + 1) - S (n / 2 + 1) := by
      rw [hsum_ico]
      simpa [Finset.sum_const, nsmul_eq_mul] using hge
    have hcard_ge : (n : ℝ) / 2 ≤ ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) := by
      rw [Nat.card_Ico]
      have hnat : n ≤ 2 * (n + 1 - (n / 2 + 1)) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n + 1 - (n / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hfn_nonneg : 0 ≤ f n := truncFn_nonneg hψ n
    have hmul_lt : (n : ℝ) / 2 * f n < 1 / 4 :=
      lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right hcard_ge hfn_nonneg) hcard) hlt4
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    linarith
  have heq : ∀ q : ℕ+, N ≤ (q : ℕ) → ψ q = f (q : ℕ) := by
    intro q hq
    have hlt := hev (q : ℕ) hq
    have hmin : f (q : ℕ) = min (ψ q) (1 / (2 * ((q : ℕ) : ℝ))) := by
      simp only [f, truncFn, dif_pos q.pos]
      rfl
    rw [hmin] at hlt ⊢
    rcases le_total (ψ q) (1 / (2 * ((q : ℕ) : ℝ))) with hle | hle
    · exact (min_eq_left hle).symm
    · rw [min_eq_right hle] at hlt
      exact absurd hlt (lt_irrefl _)
  have hsum_pnat : Summable (fun q : ℕ+ => f (q : ℕ)) :=
    hsum.comp_injective PNat.coe_injective
  let finN : Finset ℕ+ := (Finset.range N).image (fun k => ⟨k + 1, Nat.succ_pos k⟩)
  have hsum_diff : Summable (fun q : ℕ+ => ψ q - f (q : ℕ)) := by
    refine summable_of_ne_finset_zero (s := finN) fun q hq => ?_
    have hge : N ≤ (q : ℕ) := by
      by_contra hlt
      push Not at hlt
      apply hq
      refine Finset.mem_image.mpr ⟨(q : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply PNat.eq
      have hpos : 1 ≤ (q : ℕ) := q.pos
      change ((q : ℕ) - 1) + 1 = (q : ℕ)
      omega
    rw [heq q hge, sub_self]
  have hsum_psi : Summable ψ := by
    have hadd := hsum_pnat.add hsum_diff
    refine hadd.congr fun q => ?_
    ring
  exact hnsum hsum_psi

/-- Partial sums of a nonnegative non-summable sequence starting at any `M` are unbounded. -/
private lemma exists_sum_Icc_ge_of_not_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hnsum : ¬ Summable f) (M : ℕ) (B : ℝ) :
    ∃ N : ℕ, M ≤ N ∧ B ≤ ∑ q ∈ Finset.Icc M N, f q := by
  by_contra hall
  push Not at hall
  let C : ℝ := (∑ q ∈ Finset.range M, f q) + max B 0
  apply hnsum
  refine summable_of_sum_range_le hf (c := C) fun k => ?_
  rcases le_or_gt k M with hk | hk
  · have h1 : ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range M, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ => hf i)
    have h2 : 0 ≤ max B 0 := le_max_right B 0
    dsimp only [C]
    linarith
  · have hkM : M ≤ k - 1 := by omega
    have hsplit : ∑ i ∈ Finset.range k, f i =
        (∑ i ∈ Finset.range M, f i) + ∑ i ∈ Finset.Icc M (k - 1), f i := by
      have hico : Finset.Icc M (k - 1) = Finset.Ico M k := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hico, Finset.sum_range_add_sum_Ico f (le_of_lt hk)]
    rw [hsplit]
    have hlt := hall (k - 1) hkM
    have hle : ∑ i ∈ Finset.Icc M (k - 1), f i ≤ max B 0 :=
      le_trans (le_of_lt hlt) (le_max_left B 0)
    dsimp only [C]
    linarith

/-- Open approximation interval around `a / q` of radius `f q / q`. -/
private noncomputable def approxInterval (f : ℕ → ℝ) (q a : ℕ) : Set ℝ :=
  Set.Ioo ((a : ℝ) / (q : ℝ) - f q / (q : ℝ)) ((a : ℝ) / (q : ℝ) + f q / (q : ℝ))

/-- Reduced numerators in `[1, q)`. -/
private def coprimeFinset (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)

/-- Union of reduced-fraction approximation intervals at denominator `q`. -/
private noncomputable def coprimeSet (f : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ coprimeFinset q, approxInterval f q a

private lemma card_coprimeFinset {q : ℕ} (hq : 2 ≤ q) :
    (coprimeFinset q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [coprimeFinset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, haq⟩, hcop⟩
    exact ⟨haq, hcop.symm⟩
  · rintro ⟨haq, hcop⟩
    refine ⟨⟨?_, haq⟩, hcop.symm⟩
    by_contra hlt
    have ha0 : a = 0 := by omega
    subst ha0
    have hq1 : q = 1 := by simpa [Nat.Coprime] using hcop
    omega

private lemma coprimeSet_subset_Ioc {f : ℕ → ℝ}
    (hf_le : ∀ n, 0 < n → f n ≤ 1 / (2 * (n : ℝ))) {q : ℕ} (hq : 2 ≤ q) :
    coprimeSet f q ⊆ Set.Ioc 0 1 := by
  intro x hx
  simp only [coprimeSet, mem_iUnion, exists_prop] at hx
  obtain ⟨a, ha, hxI⟩ := hx
  have ha1 : 1 ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
  have haq : a + 1 ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hf_bd : f q ≤ 1 / (2 * (q : ℝ)) := hf_le q (by omega)
  have hr_lt : f q / (q : ℝ) < 1 / (q : ℝ) := by
    have h1 : f q < 1 := by
      have : 1 / (2 * (q : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      exact lt_of_le_of_lt hf_bd this
    exact div_lt_div_of_pos_right h1 hq_pos
  have ha1_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have haq_real : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast haq
  have hlo : 0 < (a : ℝ) / (q : ℝ) - f q / (q : ℝ) := by
    have hge : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right ha1_real (le_of_lt hq_pos)
    linarith
  have hhi : (a : ℝ) / (q : ℝ) + f q / (q : ℝ) < 1 := by
    have hle : (a : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq_pos]
      exact haq_real
    linarith
  exact ⟨lt_trans hlo hxI.1, le_of_lt (lt_trans hxI.2 hhi)⟩

private lemma coprimeSet_measurableSet (f : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (coprimeSet f q) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

private lemma approxInterval_pairwiseDisjoint {f : ℕ → ℝ}
    (hf_le : ∀ n, 0 < n → f n ≤ 1 / (2 * (n : ℝ))) {q : ℕ} (hq : 2 ≤ q) :
    (coprimeFinset q : Set ℕ).PairwiseDisjoint (approxInterval f q) := by
  intro a₁ _ a₂ _ hne
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hf_bd : f q ≤ 1 / (2 * (q : ℝ)) := hf_le q (by omega)
  have h2r : 2 * (f q / (q : ℝ)) < 1 / (q : ℝ) := by
    have h1 : 2 * f q ≤ 1 / (q : ℝ) := by
      have : 2 * f q ≤ 2 * (1 / (2 * (q : ℝ))) := mul_le_mul_of_nonneg_left hf_bd (by norm_num)
      have hsimp : 2 * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) := by field_simp [ne_of_gt hq_pos]
      linarith
    have h2 : 1 / (q : ℝ) < 1 := by
      rw [div_lt_one hq_pos]
      linarith
    have h3 : 2 * f q < 1 := lt_of_le_of_lt h1 h2
    calc
      2 * (f q / (q : ℝ)) = (2 * f q) / (q : ℝ) := by ring
      _ < 1 / (q : ℝ) := div_lt_div_of_pos_right h3 hq_pos
  change Disjoint (approxInterval f q a₁) (approxInterval f q a₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : (a₁ : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ (a₂ : ℝ) / (q : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hstep (le_of_lt hq_pos)
    linarith [hx₁.2, hx₂.1]
  · have hstep : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : (a₂ : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ (a₁ : ℝ) / (q : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hstep (le_of_lt hq_pos)
    linarith [hx₂.2, hx₁.1]

private lemma volume_coprimeSet {f : ℕ → ℝ}
    (hf_le : ∀ n, 0 < n → f n ≤ 1 / (2 * (n : ℝ)))
    {q : ℕ} (hq : 2 ≤ q) :
    volume (coprimeSet f q) =
      ENNReal.ofReal (2 * (Nat.totient q : ℝ) * f q / (q : ℝ)) := by
  have hdisj := approxInterval_pairwiseDisjoint hf_le hq
  rw [coprimeSet, measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
  have hvol_i : ∀ a : ℕ, volume (approxInterval f q a) = ENNReal.ofReal (2 * f q / (q : ℝ)) := by
    intro a
    rw [approxInterval, Real.volume_Ioo]
    congr 1
    ring
  simp_rw [hvol_i]
  rw [Finset.sum_const, card_coprimeFinset hq, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Pairwise overlap bound for reduced-fraction approximation sets: for `2 ≤ m < n`,
`volume (coprimeSet f m ∩ coprimeSet f n) ≤ ENNReal.ofReal (8 * f m * f n)`. -/
private lemma volume_coprimeSet_inter_le {f : ℕ → ℝ}
    (hf_pos : ∀ n, 0 < n → 0 < f n)
    (hf_anti : ∀ m n, 0 < m → m ≤ n → f n ≤ f m)
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    volume (coprimeSet f m ∩ coprimeSet f n) ≤ ENNReal.ofReal (8 * f m * f n) := by
  classical
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hfm_pos : 0 < f m := hf_pos m hm_pos
  have hfn_pos : 0 < f n := hf_pos n hn_pos
  let P : Finset (ℕ × ℕ) :=
    (coprimeFinset m ×ˢ coprimeFinset n).filter
      (fun p => (approxInterval f m p.1 ∩ approxInterval f n p.2).Nonempty)
  have hsub : coprimeSet f m ∩ coprimeSet f n ⊆
      ⋃ p ∈ P, (approxInterval f m p.1 ∩ approxInterval f n p.2) := by
    intro x hx
    rcases hx with ⟨hxm, hxn⟩
    simp only [coprimeSet, mem_iUnion, exists_prop] at hxm hxn
    obtain ⟨a, ha, hxa⟩ := hxm
    obtain ⟨b, hb, hxb⟩ := hxn
    refine mem_iUnion₂.mpr ⟨(a, b), ?_, ⟨hxa, hxb⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ⟨x, hxa, hxb⟩⟩
  let g : ℕ := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm_pos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  let m' : ℕ := m / g
  let n' : ℕ := n / g
  have hm_eq : m' * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn_eq : n' * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hm'_pos : 0 < m' :=
    Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m n)) hg_pos
  have hcop' : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hg_pos
  let F : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) * (n' : ℤ) - (p.2 : ℤ) * (m' : ℤ)
  let K : ℕ := ⌊2 * (n : ℝ) * f m / (g : ℝ)⌋₊
  let T : Finset ℤ :=
    ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ))) ∪
    ((Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ)))
  have hF_mem : ∀ p ∈ P, F p ∈ T := by
    intro p hp
    have hp_prod := (Finset.mem_filter.mp hp).1
    have hp_ne := (Finset.mem_filter.mp hp).2
    have ha_cop : Nat.Coprime p.1 m := (Finset.mem_filter.mp (Finset.mem_product.mp hp_prod).1).2
    have hb_cop : Nat.Coprime p.2 n := (Finset.mem_filter.mp (Finset.mem_product.mp hp_prod).2).2
    have hF_ne : F p ≠ 0 := by
      intro hzero
      have hmul : (p.1 : ℤ) * (n : ℤ) = (p.2 : ℤ) * (m : ℤ) := by
        have hg_z : (g : ℤ) * F p = 0 := by rw [hzero, mul_zero]
        have hm_z : (m' : ℤ) * (g : ℤ) = (m : ℤ) := by exact_mod_cast hm_eq
        have hn_z : (n' : ℤ) * (g : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
        dsimp only [F] at hg_z
        nlinarith
      have hmul_nat : p.1 * n = p.2 * m := by exact_mod_cast hmul
      have hm_dvd_n : m ∣ n := ha_cop.symm.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
      have hn_dvd_m : n ∣ m := hb_cop.symm.dvd_of_dvd_mul_left ⟨p.1, by linarith⟩
      have hmeqn : m = n := Nat.dvd_antisymm hm_dvd_n hn_dvd_m
      omega
    obtain ⟨x, hxm, hxn⟩ := hp_ne
    have hxm_abs : |x - (p.1 : ℝ) / (m : ℝ)| < f m / (m : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [hxm.1, hxm.2]
    have hxn_abs : |x - (p.2 : ℝ) / (n : ℝ)| < f n / (n : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [hxn.1, hxn.2]
    have hfn_le_fm : f n / (n : ℝ) ≤ f m / (m : ℝ) := by
      have h1 : f n ≤ f m := hf_anti m n hm_pos (le_of_lt hmn)
      have h2 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hmn)
      calc
        f n / (n : ℝ) ≤ f m / (n : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hn_rpos)
        _ ≤ f m / (m : ℝ) := div_le_div_of_nonneg_left (le_of_lt hfm_pos) hm_rpos h2
    have hdiff_frac : |(p.1 : ℝ) / (m : ℝ) - (p.2 : ℝ) / (n : ℝ)| < 2 * (f m / (m : ℝ)) := by
      have htri : |(p.1 : ℝ) / (m : ℝ) - (p.2 : ℝ) / (n : ℝ)| ≤
          |x - (p.1 : ℝ) / (m : ℝ)| + |x - (p.2 : ℝ) / (n : ℝ)| := by
        have h1 : (p.1 : ℝ) / (m : ℝ) - (p.2 : ℝ) / (n : ℝ) =
            ((p.1 : ℝ) / (m : ℝ) - x) + (x - (p.2 : ℝ) / (n : ℝ)) := by ring
        rw [h1]
        have h2 := abs_add_le ((p.1 : ℝ) / (m : ℝ) - x) (x - (p.2 : ℝ) / (n : ℝ))
        rw [abs_sub_comm ((p.1 : ℝ) / (m : ℝ)) x] at h2
        exact h2
      linarith
    have hdiff_cross : |(p.1 : ℝ) * (n : ℝ) - (p.2 : ℝ) * (m : ℝ)| < 2 * (n : ℝ) * f m := by
      have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm_rpos hn_rpos
      have hmul_eq : (m : ℝ) * (n : ℝ) * |(p.1 : ℝ) / (m : ℝ) - (p.2 : ℝ) / (n : ℝ)| =
          |(p.1 : ℝ) * (n : ℝ) - (p.2 : ℝ) * (m : ℝ)| := by
        rw [← abs_of_pos hmn_pos, ← abs_mul]
        congr 1
        field_simp [ne_of_gt hm_rpos, ne_of_gt hn_rpos]
      rw [← hmul_eq]
      calc
        (m : ℝ) * (n : ℝ) * |(p.1 : ℝ) / (m : ℝ) - (p.2 : ℝ) / (n : ℝ)|
            < (m : ℝ) * (n : ℝ) * (2 * (f m / (m : ℝ))) :=
          mul_lt_mul_of_pos_left hdiff_frac hmn_pos
        _ = 2 * (n : ℝ) * f m := by field_simp [ne_of_gt hm_rpos]
    have hFp_abs : |(F p : ℝ)| < 2 * (n : ℝ) * f m / (g : ℝ) := by
      have hscale : (g : ℝ) * |(F p : ℝ)| = |(p.1 : ℝ) * (n : ℝ) - (p.2 : ℝ) * (m : ℝ)| := by
        rw [← abs_of_pos hg_rpos, ← abs_mul]
        congr 1
        have hm_r : (m' : ℝ) * (g : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
        have hn_r : (n' : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
        dsimp only [F]
        push_cast
        linear_combination (p.1 : ℝ) * hn_r - (p.2 : ℝ) * hm_r
      rw [lt_div_iff₀ hg_rpos, mul_comm, hscale]
      exact hdiff_cross
    have hnat_pos : 1 ≤ (F p).natAbs := Int.natAbs_pos.mpr hF_ne
    have hnat_le : (F p).natAbs ≤ K := by
      refine Nat.le_floor ?_
      have hcast : ((F p).natAbs : ℝ) = |(F p : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]
      exact le_of_lt hFp_abs
    have hmem_Icc : (F p).natAbs ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hnat_pos, hnat_le⟩
    rcases Int.natAbs_eq (F p) with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(F p).natAbs, hmem_Icc, hpos.symm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(F p).natAbs, hmem_Icc, ?_⟩)
      omega
  have hfiber_le : ∀ t ∈ T, (P.filter (fun p => F p = t)).card ≤ g := by
    intro t _
    have hmaps : ∀ p ∈ P.filter (fun p => F p = t), p.1 / m' ∈ Finset.range g := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have ha_lt : p.1 < m :=
        (Finset.mem_Ico.mp (Finset.mem_filter.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).1).2
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rwa [hm_eq])
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 / m') (P.filter (fun p => F p = t) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      have hF₁ : F p₁ = t := (Finset.mem_filter.mp hp₁).2
      have hF₂ : F p₂ = t := (Finset.mem_filter.mp hp₂).2
      have hEq : F p₁ = F p₂ := hF₁.trans hF₂.symm
      have hmul_diff : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (n' : ℤ) =
          ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * (m' : ℤ) := by
        dsimp only [F] at hEq
        linarith
      have hdvd_mul : (m' : ℤ) ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (n' : ℤ) :=
        ⟨(p₁.2 : ℤ) - (p₂.2 : ℤ), by linarith⟩
      have hcopZ : IsCoprime (m' : ℤ) (n' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop'
      have hdvd : (m' : ℤ) ∣ (p₁.1 : ℤ) - (p₂.1 : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd_mul
      have hmodZ : (p₁.1 : ℤ) % (m' : ℤ) = (p₂.1 : ℤ) % (m' : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      have hmod : p₁.1 % m' = p₂.1 % m' := by
        exact_mod_cast hmodZ
      have hfst : p₁.1 = p₂.1 := by
        dsimp only at hdiv
        rw [← Nat.div_add_mod p₁.1 m', ← Nat.div_add_mod p₂.1 m', hdiv, hmod]
      have hsnd : p₁.2 = p₂.2 := by
        dsimp only [F] at hEq
        rw [hfst] at hEq
        have hm'_ne : (m' : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm'_pos)
        have hsub : ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * (m' : ℤ) = 0 := by linarith
        have hzero : (p₁.2 : ℤ) - (p₂.2 : ℤ) = 0 := (mul_eq_zero.mp hsub).resolve_right hm'_ne
        omega
      exact Prod.ext hfst hsnd
    simpa [Finset.card_range] using
      Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 / m') hmaps hinj
  have hT_card : T.card ≤ 2 * K := by
    calc
      T.card ≤ ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ))).card +
          ((Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by
          rw [Nat.card_Icc]
          omega
  have hP_card : P.card ≤ 2 * K * g := by
    have hpart : P.card = ∑ t ∈ T, (P.filter (fun p => F p = t)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨F p, hF_mem p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro t₁ _ t₂ _ hne
        change Disjoint (P.filter (fun p => F p = t₁)) (P.filter (fun p => F p = t₂))
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    calc
      P.card = ∑ t ∈ T, (P.filter (fun p => F p = t)).card := hpart
      _ ≤ ∑ _t ∈ T, g := Finset.sum_le_sum hfiber_le
      _ = T.card * g := by simp
      _ ≤ 2 * K * g := Nat.mul_le_mul_right g hT_card
  have hP_real : (P.card : ℝ) ≤ 4 * (n : ℝ) * f m := by
    have hK_le : (K : ℝ) ≤ 2 * (n : ℝ) * f m / (g : ℝ) :=
      Nat.floor_le (by positivity)
    have h1 : (P.card : ℝ) ≤ 2 * (K : ℝ) * (g : ℝ) := by exact_mod_cast hP_card
    calc
      (P.card : ℝ) ≤ 2 * (K : ℝ) * (g : ℝ) := h1
      _ ≤ 2 * (2 * (n : ℝ) * f m / (g : ℝ)) * (g : ℝ) := by
          have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := le_of_lt hg_rpos
          nlinarith
      _ = 4 * (n : ℝ) * f m := by field_simp [ne_of_gt hg_rpos]; ring
  calc
    volume (coprimeSet f m ∩ coprimeSet f n)
        ≤ volume (⋃ p ∈ P, (approxInterval f m p.1 ∩ approxInterval f n p.2)) :=
          measure_mono hsub
    _ ≤ ∑ p ∈ P, volume (approxInterval f m p.1 ∩ approxInterval f n p.2) :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (2 * f n / (n : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc
            volume (approxInterval f m p.1 ∩ approxInterval f n p.2)
                ≤ volume (approxInterval f n p.2) := measure_mono Set.inter_subset_right
            _ = ENNReal.ofReal (2 * f n / (n : ℝ)) := by
                rw [approxInterval, Real.volume_Ioo]
                congr 1
                ring
    _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * f n / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((P.card : ℝ) * (2 * f n / (n : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((4 * (n : ℝ) * f m) * (2 * f n / (n : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right hP_real (by positivity)
    _ = ENNReal.ofReal (8 * f m * f n) := by
          congr 1
          field_simp [ne_of_gt hn_rpos]
          ring

/-- Totient reciprocal partial sum lower bound: `∑ d ∈ Icc 1 k, φ(d) / d ≥ k / 2`. -/
private lemma sum_totient_div_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hsum_m : ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ m ∈ Finset.Icc 1 k, m = k * (k + 1) := by
      have hrange : ∑ m ∈ Finset.Icc 1 k, m = ∑ m ∈ Finset.range (k + 1), m := by
        have hzero : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hzero, Finset.sum_insert (by simp)]
        simp
      rw [hrange]
      have h := Finset.sum_range_id_mul_two (k + 1)
      simpa [Nat.mul_comm] using h
    have hreal : (2 : ℝ) * ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast (R := ℝ)) hnat
    linarith
  have hdouble : ∑ m ∈ Finset.Icc 1 k, m =
      ∑ d ∈ Finset.Icc 1 k, ((Finset.Icc 1 k).filter (fun m => d ∣ m)).card * Nat.totient d := by
    calc
      ∑ m ∈ Finset.Icc 1 k, m
          = ∑ m ∈ Finset.Icc 1 k, ∑ d ∈ m.divisors, Nat.totient d := by
            refine Finset.sum_congr rfl fun m _ => (Nat.sum_totient m).symm
      _ = ∑ m ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k, if d ∣ m then Nat.totient d else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext d
            simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨hdvd, hm0⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
                le_trans (Nat.le_of_dvd (by omega) hdvd) hmk⟩, hdvd⟩
            · rintro ⟨_, hdvd⟩
              exact ⟨hdvd, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 k, if d ∣ m then Nat.totient d else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 k, ((Finset.Icc 1 k).filter (fun m => d ∣ m)).card * Nat.totient d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hmult_le : ∀ d ∈ Finset.Icc 1 k,
      ((Finset.Icc 1 k).filter (fun m => d ∣ m)).card ≤ k / d := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hmaps : ∀ m ∈ (Finset.Icc 1 k).filter (fun m => d ∣ m),
        m / d ∈ Finset.Icc 1 (k / d) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hdvd : d ∣ m := (Finset.mem_filter.mp hm).2
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmk⟩
      have hdm : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact Nat.div_pos hdm hd_pos
    have hinj : Set.InjOn (fun m => m / d) (((Finset.Icc 1 k).filter (fun m => d ∣ m)) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : d ∣ m₁ := (Finset.mem_filter.mp hm₁).2
      have h2 : d ∣ m₂ := (Finset.mem_filter.mp hm₂).2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    simpa [Nat.card_Icc] using
      Finset.card_le_card_of_injOn (fun m => m / d) hmaps hinj
  have hineq_nat : ∑ m ∈ Finset.Icc 1 k, m ≤
      ∑ d ∈ Finset.Icc 1 k, (k / d) * Nat.totient d := by
    rw [hdouble]
    exact Finset.sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hmult_le d hd)
  have hineq_real : (k : ℝ) * ((k : ℝ) + 1) / 2 ≤
      (k : ℝ) * ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
    have hcast : ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 k, ((k / d : ℕ) : ℝ) * (Nat.totient d : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hineq_nat
    rw [hsum_m] at hcast
    refine le_trans hcast ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdiv : ((k / d : ℕ) : ℝ) ≤ (k : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc
      ((k / d : ℕ) : ℝ) * (Nat.totient d : ℝ)
          ≤ ((k : ℝ) / (d : ℝ)) * (Nat.totient d : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = (k : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ)) := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcancel : ((k : ℝ) + 1) / 2 ≤ ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
    nlinarith
  linarith

/-- Totient reciprocal partial sum upper bound: `∑ d ∈ Icc 1 k, φ(d) / d ≤ k`. -/
private lemma sum_totient_div_le (k : ℕ) :
    ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) ≤ (k : ℝ) := by
  calc
    ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Finset.Icc 1 k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [div_le_one hd_pos]
          exact_mod_cast Nat.totient_le d
    _ = (k : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp

/-- Exact discrete summation by parts identity on `Finset.Icc M N`. -/
private lemma abel_summation (T f : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ q ∈ Finset.Icc M N, (T q - T (q - 1)) * f q =
      T N * f N - T (M - 1) * f M + ∑ q ∈ Finset.Ico M N, T q * (f q - f (q + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp
    ring
  | succ N hMN ih =>
    have hIcc : Finset.Icc M (N + 1) = insert (N + 1) (Finset.Icc M N) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext q
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

/-- Abel summation lower bound for `∑ q ∈ Icc M N, (φ(q) / q) * f q`. -/
private lemma sum_totient_div_mul_ge {f : ℕ → ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_anti : ∀ m n, 0 < m → m ≤ n → f n ≤ f m)
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (1 / 2 : ℝ) * (∑ q ∈ Finset.Icc M N, f q) - (M : ℝ) * f M ≤
      ∑ q ∈ Finset.Icc M N, (Nat.totient q : ℝ) / (q : ℝ) * f q := by
  let T : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ)
  let S : ℕ → ℝ := fun k => (k : ℝ) / 2
  have hT_step : ∀ q ∈ Finset.Icc M N, (Nat.totient q : ℝ) / (q : ℝ) = T q - T (q - 1) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans (by omega) (Finset.mem_Icc.mp hq).1
    have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    dsimp only [T]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hS_step : ∀ q ∈ Finset.Icc M N, (1 / 2 : ℝ) = S q - S (q - 1) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans (by omega) (Finset.mem_Icc.mp hq).1
    dsimp only [S]
    have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hq1
    rw [hsub]
    ring
  have hT_eq : ∑ q ∈ Finset.Icc M N, (Nat.totient q : ℝ) / (q : ℝ) * f q =
      T N * f N - T (M - 1) * f M + ∑ q ∈ Finset.Ico M N, T q * (f q - f (q + 1)) := by
    rw [← abel_summation T f hMN]
    refine Finset.sum_congr rfl fun q hq => by rw [hT_step q hq]
  have hS_eq : (1 / 2 : ℝ) * (∑ q ∈ Finset.Icc M N, f q) =
      S N * f N - S (M - 1) * f M + ∑ q ∈ Finset.Ico M N, S q * (f q - f (q + 1)) := by
    rw [Finset.mul_sum, ← abel_summation S f hMN]
    refine Finset.sum_congr rfl fun q hq => by rw [hS_step q hq]
  have hterm1 : S N * f N ≤ T N * f N :=
    mul_le_mul_of_nonneg_right (sum_totient_div_ge N) (hf_nonneg N)
  have hterm2 : ∑ q ∈ Finset.Ico M N, S q * (f q - f (q + 1)) ≤
      ∑ q ∈ Finset.Ico M N, T q * (f q - f (q + 1)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : 0 < q := by
      have := (Finset.mem_Ico.mp hq).1
      omega
    have hdiff_nonneg : 0 ≤ f q - f (q + 1) :=
      sub_nonneg.mpr (hf_anti q (q + 1) hq_pos (Nat.le_succ q))
    exact mul_le_mul_of_nonneg_right (sum_totient_div_ge q) hdiff_nonneg
  have hbound_M : (T (M - 1) - S (M - 1)) * f M ≤ (M : ℝ) * f M := by
    refine mul_le_mul_of_nonneg_right ?_ (hf_nonneg M)
    have hTle : T (M - 1) ≤ ((M - 1 : ℕ) : ℝ) := sum_totient_div_le (M - 1)
    have hSnonneg : 0 ≤ S (M - 1) := by
      dsimp only [S]
      positivity
    have hMle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    linarith
  linarith

/-- Elementary Cauchy-Schwarz discriminant inequality from a nonnegative quadratic. -/
private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hspec := h ((|c| + 1) / (2 * b))
      have hmul : 2 * b * ((|c| + 1) / (2 * b)) = |c| + 1 := by
        field_simp [hne]
      have hle : c ≤ |c| := le_abs_self c
      linarith
    simp [hb0]
  · have hspec := h (b / a)
    have hsimp : a * (b / a) ^ 2 - 2 * b * (b / a) + c = c - b ^ 2 / a := by
      field_simp [ne_of_gt ha_pos]
      ring
    rw [hsimp] at hspec
    have hdiv : b ^ 2 / a ≤ c := by linarith
    have hmul := (div_le_iff₀ ha_pos).mp hdiv
    linarith

/-- Second-moment lower bound (Chung-Erdos): for every `M ≥ 2`, the union of `coprimeSet f q`
over `q ≥ M` has Lebesgue measure at least `1 / 36`. -/
private lemma volume_biUnion_coprimeSet_ge {f : ℕ → ℝ}
    (hf_pos : ∀ n, 0 < n → 0 < f n)
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_le : ∀ n, 0 < n → f n ≤ 1 / (2 * (n : ℝ)))
    (hf_anti : ∀ m n, 0 < m → m ≤ n → f n ≤ f m)
    (hnsum : ¬ Summable f)
    {M : ℕ} (hM : 2 ≤ M) :
    ENNReal.ofReal (1 / 36) ≤ volume (⋃ q ∈ Set.Ici M, coprimeSet f q) := by
  obtain ⟨N, hMN, hU_ge⟩ :=
    exists_sum_Icc_ge_of_not_summable hf_nonneg hnsum M (max (4 * (M : ℝ) * f M) 2)
  let I : Finset ℕ := Finset.Icc M N
  let S : Set ℝ := ⋃ q ∈ I, coprimeSet f q
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion I fun q _ => coprimeSet_measurableSet f q
  have hS_sub : S ⊆ Set.Ioc 0 1 := by
    refine iUnion₂_subset fun q hq => ?_
    have hq2 : 2 ≤ q := le_trans hM (Finset.mem_Icc.mp hq).1
    exact coprimeSet_subset_Ioc hf_le hq2
  have hS_fin : volume S ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤) (measure_mono hS_sub)
  have hA_fin : ∀ q ∈ I, volume (coprimeSet f q) ≠ ⊤ := fun q hq =>
    ne_top_of_le_ne_top hS_fin (measure_mono (subset_biUnion_of_mem hq))
  let Z : ℝ → ℝ := fun x => ∑ q ∈ I, (coprimeSet f q).indicator (fun _ => (1 : ℝ)) x
  let U : ℝ := ∑ q ∈ I, f q
  let V : ℝ := ∑ q ∈ I, (volume (coprimeSet f q)).toReal
  have h1S_int : Integrable (S.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hS_fin).integrable_indicator hS_meas
  have hZ_int : Integrable Z volume := by
    refine integrable_finsetSum I fun q hq => ?_
    exact (integrableOn_const (hA_fin q hq)).integrable_indicator (coprimeSet_measurableSet f q)
  have hZ_sq_eq : (fun x => Z x ^ 2) = fun x =>
      ∑ q ∈ I, ∑ r ∈ I, (coprimeSet f q ∩ coprimeSet f r).indicator (fun _ => (1 : ℝ)) x := by
    ext x
    dsimp only [Z]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hq : x ∈ coprimeSet f q <;> by_cases hr : x ∈ coprimeSet f r <;> simp [hq, hr]
  have hZ_sq_int : Integrable (fun x => Z x ^ 2) volume := by
    rw [hZ_sq_eq]
    refine integrable_finsetSum I fun q hq => integrable_finsetSum I fun r _ => ?_
    have hqr_fin : volume (coprimeSet f q ∩ coprimeSet f r) ≠ ⊤ :=
      ne_top_of_le_ne_top (hA_fin q hq) (measure_mono Set.inter_subset_left)
    exact (integrableOn_const hqr_fin).integrable_indicator
      ((coprimeSet_measurableSet f q).inter (coprimeSet_measurableSet f r))
  have hint_1S : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂volume = (volume S).toReal := by
    rw [integral_indicator_const (1 : ℝ) hS_meas]
    simp [Measure.real]
  have hint_Z : ∫ x, Z x ∂volume = V := by
    dsimp only [Z, V]
    rw [integral_finsetSum I fun q hq =>
      (integrableOn_const (hA_fin q hq)).integrable_indicator (coprimeSet_measurableSet f q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator_const (1 : ℝ) (coprimeSet_measurableSet f q)]
    simp [Measure.real]
  have hint_Z_sq : ∫ x, Z x ^ 2 ∂volume =
      ∑ q ∈ I, ∑ r ∈ I, (volume (coprimeSet f q ∩ coprimeSet f r)).toReal := by
    rw [hZ_sq_eq, integral_finsetSum I]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [integral_finsetSum I]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_indicator_const (1 : ℝ)
          ((coprimeSet_measurableSet f q).inter (coprimeSet_measurableSet f r))]
        simp [Measure.real]
      · intro r _
        have hqr_fin : volume (coprimeSet f q ∩ coprimeSet f r) ≠ ⊤ :=
          ne_top_of_le_ne_top (hA_fin q hq) (measure_mono Set.inter_subset_left)
        exact (integrableOn_const hqr_fin).integrable_indicator
          ((coprimeSet_measurableSet f q).inter (coprimeSet_measurableSet f r))
    · intro q hq
      refine integrable_finsetSum I fun r _ => ?_
      have hqr_fin : volume (coprimeSet f q ∩ coprimeSet f r) ≠ ⊤ :=
        ne_top_of_le_ne_top (hA_fin q hq) (measure_mono Set.inter_subset_left)
      exact (integrableOn_const hqr_fin).integrable_indicator
        ((coprimeSet_measurableSet f q).inter (coprimeSet_measurableSet f r))
  have hCS : V ^ 2 ≤ (volume S).toReal * ∫ x, Z x ^ 2 ∂volume := by
    refine sq_le_mul_of_quad_nonneg ENNReal.toReal_nonneg fun t => ?_
    have hpoint : ∀ x : ℝ,
        (t * S.indicator (fun _ => (1 : ℝ)) x - Z x) ^ 2 =
          t ^ 2 * S.indicator (fun _ => (1 : ℝ)) x - 2 * t * Z x + Z x ^ 2 := by
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
        ring
      · have hZx : Z x = 0 := by
          dsimp only [Z]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hxq : x ∉ coprimeSet f q := fun h => hx (mem_iUnion₂.mpr ⟨q, hq, h⟩)
          simp [hxq]
        simp [hx, hZx]
    have hnn : 0 ≤ ∫ x, (t * S.indicator (fun _ => (1 : ℝ)) x - Z x) ^ 2 ∂volume :=
      integral_nonneg fun x => sq_nonneg _
    simp_rw [hpoint] at hnn
    have h1 : Integrable (fun x => t ^ 2 * S.indicator (fun _ => (1 : ℝ)) x) volume :=
      h1S_int.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * Z x) volume :=
      hZ_int.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * S.indicator (fun _ => (1 : ℝ)) x - 2 * t * Z x) volume :=
      h1.sub h2
    have hsplit_int :
        ∫ x, (t ^ 2 * S.indicator (fun _ => (1 : ℝ)) x - 2 * t * Z x + Z x ^ 2) ∂volume =
          (volume S).toReal * t ^ 2 - 2 * V * t + ∫ x, Z x ^ 2 ∂volume := by
      rw [integral_add h12 hZ_sq_int, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, hint_1S, hint_Z]
      ring
    linarith
  have hV_eq : V = 2 * ∑ q ∈ I, (Nat.totient q : ℝ) / (q : ℝ) * f q := by
    dsimp only [V]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : 2 ≤ q := le_trans hM (Finset.mem_Icc.mp hq).1
    rw [volume_coprimeSet hf_le hq2,
      ENNReal.toReal_ofReal (by
        have := hf_nonneg q
        positivity)]
    ring
  have hV_ge : U / 2 ≤ V := by
    have habel := sum_totient_div_mul_ge hf_nonneg hf_anti hM hMN
    have hU4 : 4 * (M : ℝ) * f M ≤ U := le_trans (le_max_left _ _) hU_ge
    rw [hV_eq]
    linarith
  have hV_le : V ≤ 2 * U := by
    rw [hV_eq]
    dsimp only [U]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
      have := (Finset.mem_Icc.mp hq).1
      omega)
    have htot_le : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast Nat.totient_le q
    have hfq : 0 ≤ f q := hf_nonneg q
    nlinarith
  have hZ2_le : ∫ x, Z x ^ 2 ∂volume ≤ V + 8 * U ^ 2 := by
    rw [hint_Z_sq]
    have hbound : ∑ q ∈ I, ∑ r ∈ I, (volume (coprimeSet f q ∩ coprimeSet f r)).toReal ≤
        ∑ q ∈ I, ∑ r ∈ I,
          ((if q = r then (volume (coprimeSet f q)).toReal else 0) + 8 * f q * f r) := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
      have hq2 : 2 ≤ q := le_trans hM (Finset.mem_Icc.mp hq).1
      have hr2 : 2 ≤ r := le_trans hM (Finset.mem_Icc.mp hr).1
      by_cases hqr : q = r
      · subst hqr
        simp only [inter_self, ite_true]
        have h1 : 0 ≤ f q := hf_nonneg q
        nlinarith
      · simp only [hqr, ite_false, zero_add]
        rcases lt_or_gt_of_ne hqr with hlt | hgt
        · have hle := volume_coprimeSet_inter_le hf_pos hf_anti hq2 hlt
          have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          rwa [ENNReal.toReal_ofReal (by
            have := hf_nonneg q
            have := hf_nonneg r
            positivity)] at htoReal
        · rw [Set.inter_comm]
          have hle := volume_coprimeSet_inter_le hf_pos hf_anti hr2 hgt
          have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          rw [ENNReal.toReal_ofReal (by
            have := hf_nonneg q
            have := hf_nonneg r
            positivity)] at htoReal
          linarith
    refine le_trans hbound ?_
    have hsplit : ∑ q ∈ I, ∑ r ∈ I,
        ((if q = r then (volume (coprimeSet f q)).toReal else 0) + 8 * f q * f r) =
        V + 8 * U ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hdiag : ∑ q ∈ I, ∑ r ∈ I, (if q = r then (volume (coprimeSet f q)).toReal else 0) = V := by
        dsimp only [V]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp [hq]
      have hoff : ∑ q ∈ I, ∑ r ∈ I, 8 * f q * f r = 8 * U ^ 2 := by
        dsimp only [U]
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hdiag, hoff]
    linarith
  have hU2 : 2 ≤ U := le_trans (le_max_right _ _) hU_ge
  have hS_toReal_ge : (1 / 36 : ℝ) ≤ (volume S).toReal := by
    have hZ2_9 : ∫ x, Z x ^ 2 ∂volume ≤ 9 * U ^ 2 := by nlinarith
    have hS_nn : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
    have h1 : (U / 2) ^ 2 ≤ V ^ 2 := by nlinarith
    have h2 : (volume S).toReal * ∫ x, Z x ^ 2 ∂volume ≤ (volume S).toReal * (9 * U ^ 2) :=
      mul_le_mul_of_nonneg_left hZ2_9 hS_nn
    have h3 : U ^ 2 / 4 ≤ (volume S).toReal * (9 * U ^ 2) := by linarith
    have hU2_pos : 0 < U ^ 2 := by nlinarith
    nlinarith
  have hS_ge : ENNReal.ofReal (1 / 36) ≤ volume S := by
    rw [← ENNReal.ofReal_toReal hS_fin]
    exact ENNReal.ofReal_le_ofReal hS_toReal_ge
  refine le_trans hS_ge (measure_mono ?_)
  refine iUnion₂_subset fun q hq => subset_biUnion_of_mem (Finset.mem_Icc.mp hq).1

/-- Full one-dimensional Khintchine divergence theorem on `ℝ` with respect to Lebesgue measure. -/
private lemma volume_not_approximable_real_eq_zero (ψ : ℕ+ → ℝ)
    (hψ : ∀ q, 0 < ψ q) (hanti : Antitone ψ) (hnsum : ¬ Summable ψ) :
    volume {x : ℝ | ¬ {q : ℕ+ | ∃ p : ℤ, |((q : ℕ) : ℝ) * x - (p : ℝ)| < ψ q}.Infinite} = 0 := by
  set f := truncFn ψ
  have hf_pos : ∀ n, 0 < n → 0 < f n := fun n hn => truncFn_pos hψ hn
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => truncFn_nonneg hψ n
  have hf_le : ∀ n, 0 < n → f n ≤ 1 / (2 * (n : ℝ)) := fun n hn => truncFn_le_half_div ψ hn
  have hf_anti : ∀ m n, 0 < m → m ≤ n → f n ≤ f m := fun m n hm hmn => truncFn_anti hanti hm hmn
  have hf_nsum : ¬ Summable f := not_summable_truncFn hψ hanti hnsum
  let δ : ℕ → ℝ := fun n => f n / (n : ℝ)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by
      dsimp only [δ]
      exact div_nonneg (hf_nonneg n) (Nat.cast_nonneg n))
      (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    dsimp only [δ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : f n ≤ 1 := by
        have hle := hf_le n hn
        have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : 1 / (2 * (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        exact le_trans hle h2
      exact div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
  let B : ℕ → Set ℝ := fun M => ⋃ q ∈ Set.Ici (max 2 M), coprimeSet f q
  let E_Ico : Set ℝ := ⋂ M : ℕ, B M
  have hB_anti : Antitone B := by
    intro M₁ M₂ hle
    refine iUnion₂_subset fun q hq => subset_biUnion_of_mem ?_
    exact le_trans (max_le_max_left 2 hle) hq
  have hB_meas : ∀ M, NullMeasurableSet (B M) volume := fun M =>
    (MeasurableSet.biUnion (Set.to_countable _) fun q _ =>
      coprimeSet_measurableSet f q).nullMeasurableSet
  have hB0_fin : volume (B 0) ≠ ⊤ := by
    have hsub : B 0 ⊆ Set.Ioc 0 1 := by
      refine iUnion₂_subset fun q hq => coprimeSet_subset_Ioc hf_le ?_
      exact le_trans (le_max_left 2 0) hq
    exact ne_top_of_le_ne_top (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤) (measure_mono hsub)
  have hE_Ico_pos : ENNReal.ofReal (1 / 36) ≤ volume E_Ico := by
    rw [show E_Ico = ⋂ M, B M from rfl, hB_anti.measure_iInter hB_meas ⟨0, hB0_fin⟩]
    refine le_iInf fun M => ?_
    exact volume_biUnion_coprimeSet_ge hf_pos hf_nonneg hf_le hf_anti hf_nsum (le_max_left 2 M)
  let E : Set UnitAddCircle := addWellApproximable UnitAddCircle δ
  have hE_meas : MeasurableSet E :=
    MeasurableSet.measurableSet_blimsup fun _ _ => Metric.isOpen_thickening.measurableSet
  have hE_Ico_sub_pre : E_Ico ⊆ ((↑) : ℝ → UnitAddCircle) ⁻¹' E := by
    intro x hx
    change (x : UnitAddCircle) ∈ addWellApproximable UnitAddCircle δ
    rw [UnitAddCircle.mem_addWellApproximable_iff]
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    have hxM : x ∈ B (M + 1) := mem_iInter.mp hx (M + 1)
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxM
    have hq_gt : M < q := by
      have : M + 1 ≤ q := le_trans (le_max_right 2 (M + 1)) hq
      omega
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxq
    have ha_lt : a < q := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
    have ha_cop : Nat.gcd a q = 1 := (Finset.mem_filter.mp ha).2
    refine ⟨q, ⟨a, ha_lt, ha_cop, ?_⟩, hq_gt⟩
    have hsub_coe : (x : UnitAddCircle) - ↑((a : ℝ) / (q : ℝ)) =
        ((x - (a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) :=
      (QuotientAddGroup.mk_sub _ x ((a : ℝ) / (q : ℝ))).symm
    rw [hsub_coe, UnitAddCircle.norm_eq]
    have hle_abs : |x - (a : ℝ) / (q : ℝ) - (round (x - (a : ℝ) / (q : ℝ)) : ℝ)| ≤
        |x - (a : ℝ) / (q : ℝ)| := by
      simpa using round_le (x - (a : ℝ) / (q : ℝ)) 0
    have hlt_δ : |x - (a : ℝ) / (q : ℝ)| < δ q := by
      dsimp only [δ]
      rw [abs_lt]
      constructor <;> linarith [hxa.1, hxa.2]
    exact lt_of_le_of_lt hle_abs hlt_δ
  have hE_Ico_sub_Ioc : E_Ico ⊆ Set.Ioc 0 1 := by
    intro x hx
    have hx0 : x ∈ B 0 := mem_iInter.mp hx 0
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx0
    exact coprimeSet_subset_Ioc hf_le (le_trans (le_max_left 2 0) hq) hxq
  have hE_vol_ne_zero : volume E ≠ 0 := by
    have h1 : volume E_Ico ≤ volume E := by
      have hmp := (UnitAddCircle.measurePreserving_mk 0).measure_preimage hE_meas.nullMeasurableSet
      have h2 : volume E_Ico ≤ volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))
          (((↑) : ℝ → UnitAddCircle) ⁻¹' E) := by
        rw [Measure.restrict_apply' measurableSet_Ioc, zero_add]
        exact measure_mono (subset_inter hE_Ico_sub_pre hE_Ico_sub_Ioc)
      exact le_trans h2 (le_of_eq hmp)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 36) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt (lt_of_lt_of_le hpos (le_trans hE_Ico_pos h1))
  have hE_compl_zero : volume Eᶜ = 0 := by
    rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := 1) δ hδ_tendsto with hempty | huniv
    · exfalso
      have hzero : volume E = 0 := by
        rw [ae_iff] at hempty
        simpa [E] using hempty
      exact hE_vol_ne_zero hzero
    · rw [ae_iff] at huniv
      exact huniv
  have hpre_zero : volume (((↑) : ℝ → UnitAddCircle) ⁻¹' Eᶜ) = 0 := by
    have hcov : ((↑) : ℝ → UnitAddCircle) ⁻¹' Eᶜ =
        ⋃ k : ℤ, (((↑) : ℝ → UnitAddCircle) ⁻¹' Eᶜ ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Ioc]
      constructor
      · intro hx
        refine ⟨⌈x⌉ - 1, hx, ?_, ?_⟩
        · push_cast
          linarith [Int.ceil_lt_add_one x]
        · push_cast
          linarith [Int.le_ceil x]
      · rintro ⟨_, hx, _⟩
        exact hx
    rw [hcov]
    refine measure_iUnion_null fun k => ?_
    have hmp := (UnitAddCircle.measurePreserving_mk (k : ℝ)).measure_preimage
      hE_meas.compl.nullMeasurableSet
    rw [Measure.restrict_apply' measurableSet_Ioc] at hmp
    rw [hmp, hE_compl_zero]
  refine measure_mono_null (fun x hx => ?_) hpre_zero
  intro hmem
  apply hx
  change (x : UnitAddCircle) ∈ addWellApproximable UnitAddCircle δ at hmem
  rw [UnitAddCircle.mem_addWellApproximable_iff] at hmem
  have hinf_img :
      (Set.image (fun q : ℕ+ => (q : ℕ))
        {q : ℕ+ | ∃ p : ℤ, |((q : ℕ) : ℝ) * x - (p : ℝ)| < ψ q}).Infinite := by
    refine hmem.mono fun n hn => ?_
    obtain ⟨m, hm_lt, _, hnorm⟩ := hn
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hm_lt
    let q : ℕ+ := ⟨n, hn_pos⟩
    refine ⟨q, ?_, rfl⟩
    have hsub_coe : (x : UnitAddCircle) - ↑((m : ℝ) / (n : ℝ)) =
        ((x - (m : ℝ) / (n : ℝ) : ℝ) : UnitAddCircle) :=
      (QuotientAddGroup.mk_sub _ x ((m : ℝ) / (n : ℝ))).symm
    rw [hsub_coe, UnitAddCircle.norm_eq] at hnorm
    let k : ℤ := round (x - (m : ℝ) / (n : ℝ))
    refine ⟨(m : ℤ) + (n : ℤ) * k, ?_⟩
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hmul : |((q : ℕ) : ℝ) * x - (((m : ℤ) + (n : ℤ) * k : ℤ) : ℝ)| =
        (n : ℝ) * |x - (m : ℝ) / (n : ℝ) - (k : ℝ)| := by
      calc
        |((q : ℕ) : ℝ) * x - (((m : ℤ) + (n : ℤ) * k : ℤ) : ℝ)|
            = |(n : ℝ) * (x - (m : ℝ) / (n : ℝ) - (k : ℝ))| := by
              congr 1
              change (n : ℝ) * x - (((m : ℤ) + (n : ℤ) * k : ℤ) : ℝ) = _
              push_cast
              field_simp [ne_of_gt hn_rpos]
              ring
        _ = |(n : ℝ)| * |x - (m : ℝ) / (n : ℝ) - (k : ℝ)| := abs_mul _ _
        _ = (n : ℝ) * |x - (m : ℝ) / (n : ℝ) - (k : ℝ)| := by rw [abs_of_pos hn_rpos]
    rw [hmul]
    calc
      (n : ℝ) * |x - (m : ℝ) / (n : ℝ) - (k : ℝ)| < (n : ℝ) * δ n :=
        mul_lt_mul_of_pos_left hnorm hn_rpos
      _ = f n := by
        dsimp only [δ]
        field_simp [ne_of_gt hn_rpos]
      _ ≤ ψ q := truncFn_le_psi ψ q
  exact hinf_img.of_image

theorem OMA.solution : OMA.R_arxiv_2002_06221_R1.H1 := by
  intro L hdim ψ hψ hanti hnsum
  have hdim_eq : Module.finrank ℝ L.direction = 1 := by
    have hle : Module.finrank ℝ L.direction ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
      Submodule.finrank_le L.direction
    rw [finrank_euclideanSpace_fin] at hle
    omega
  rw [hdim_eq, Nat.cast_one]
  refine measure_mono_null (s := {x ∈ (L : Set (EuclideanSpace ℝ (Fin 1))) | ¬ Approximable ψ x})
    (t := {x : EuclideanSpace ℝ (Fin 1) | ¬ Approximable ψ x}) (fun _ hx => hx.2) ?_
  rw [← euclideanFinOneIso.hausdorffMeasure_image 1, hausdorffMeasure_real]
  have himg : euclideanFinOneIso '' {x : EuclideanSpace ℝ (Fin 1) | ¬ Approximable ψ x} =
      {r : ℝ | ¬ {q : ℕ+ | ∃ p : ℤ, |((q : ℕ) : ℝ) * r - (p : ℝ)| < ψ q}.Infinite} := by
    ext r
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro hinf
      apply hx
      refine hinf.mono fun q hq => ?_
      obtain ⟨p, hp⟩ := hq
      exact ⟨fun _ => p, fun i => by fin_cases i; exact hp⟩
    · intro hr
      refine ⟨euclideanFinOneIso.symm r, ?_, euclideanFinOneIso.apply_symm_apply r⟩
      intro hinf
      apply hr
      refine hinf.mono fun q hq => ?_
      obtain ⟨p, hp⟩ := hq
      exact ⟨p 0, hp 0⟩
  rw [himg]
  exact volume_not_approximable_real_eq_zero ψ hψ hanti hnsum
