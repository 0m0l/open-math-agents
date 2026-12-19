import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2

/-!
A positive trigonometric test for the upper endpoint of the unit spacing interval.
The factor x² kills the diagonal. Only upper estimates on high cosine modes are
needed, with a height threshold allowed to depend on the mode. We choose the
size of the sum first, then dilate its frequencies past the cutoff.
-/

open Filter Set Finset MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H2_R1

/-- A bounded normalized number of pairs in the unit spacing interval. -/
def H1 : Prop :=
  RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    (zetaPairCorrelationCount T 0 1 : ℝ) / ((T / (2 * Real.pi)) * Real.log T) ≤ C

/-- High cosine modes centered at the upper endpoint, with quadratic
suppression of coincident ordinates. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
    let Z := (finite_ordinate_support T).toFinset
    (∑ y ∈ Z, ∑ x ∈ Z,
      (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
        (Icc (0 : ℝ) 1).indicator (fun u ↦ u^2 * Real.cos (k * (u-1)))
          ((x-y) * Real.log T / (2 * Real.pi))) /
      ((T / (2 * Real.pi)) * Real.log T) ≤ δ

section

private noncomputable def test (k : ℕ) (x : ℝ) := x^2 * Real.cos (k * (x-1))

private def gap (d i j : ℕ) := (max i j - min i j) * d

private noncomputable def kernel (m d : ℕ) : ℝ → ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, test (gap d i j)

private lemma diff (d i j : ℕ) (x : ℝ) :
    test (gap d i j) x =
      x^2 * Real.cos (i * (d : ℝ) * (x-1) - j * (d : ℝ) * (x-1)) := by
  unfold test gap
  rcases le_total i j with hij|hji
  · rw [max_eq_right hij, min_eq_left hij, Nat.cast_mul, Nat.cast_sub hij,
      ← Real.cos_neg ((j - (i : ℝ)) * d * (x-1))]
    congr 2
    ring
  · rw [max_eq_left hji, min_eq_right hji, Nat.cast_mul, Nat.cast_sub hji]
    congr 2
    ring

private lemma positive (m d : ℕ) (x : ℝ) : 0 ≤ kernel m d x := by
  let θ := fun i : ℕ => i * (d : ℝ) * (x-1)
  have eq : kernel m d x = x^2 *
      ((∑ i ∈ range m, Real.cos (θ i))^2 + (∑ i ∈ range m, Real.sin (θ i))^2) := by
    simp only [kernel, Finset.sum_apply]
    rw [sum_comm]
    simp only [diff, Real.cos_sub, θ, sq, mul_add, mul_sum,
      sum_mul, sum_add_distrib]
  rw [eq]
  positivity

private lemma near_one (m d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x : ℝ, ((m : ℝ)^2/2) * (Icc c 1).indicator (fun _ => (1 : ℝ)) x ≤ kernel m d x := by
  have hc : Continuous (kernel m d) := by
    simp only [show kernel m d = fun x => ∑ i ∈ range m, ∑ j ∈ range m,
        test (gap d i j) x by ext; simp [kernel], test]
    fun_prop
  have at_one : kernel m d 1 = (m : ℝ)^2 := by simp [kernel, test, sq]
  by_cases h : m = 0
  · exact ⟨1/2, by norm_num, by norm_num, fun x => by simp [h, kernel]⟩
  have hp : (m : ℝ)^2/2 < kernel m d 1 := by
    rw [at_one]
    linarith [show 0 < (m : ℝ)^2 by positivity]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually_const_lt hp)
  obtain ⟨c, hl, hu⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num)
    (show 1-r < 1 by linarith))
  refine ⟨c, (max_lt_iff.mp hl).1, hu, fun x => ?_⟩
  rw [indicator_apply]
  split
  · rename_i hx
    rw [mul_one]
    apply le_of_lt (hball ?_)
    rw [Real.dist_eq, abs_lt]
    obtain ⟨h₁,h₂⟩ := hx
    constructor <;> linarith [(max_lt_iff.mp hl).2]
  · rw [mul_zero]
    exact positive m d x

private lemma majorant (m d : ℕ) (C δ : ℝ) (hδ : 0 ≤ δ)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (hzero : L (test 0) ≤ C)
    (hhigh : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j → L (test (gap d i j)) ≤ δ) :
    L (kernel m d) ≤ (m : ℝ) * (m * δ + C) := by
  simp only [kernel, map_sum]
  have row (i : ℕ) (hi : i ∈ range m) :
      ∑ j ∈ range m, L (test (gap d i j)) ≤ (m : ℝ) * δ + C := by
    calc
      _ ≤ ∑ j ∈ range m, (δ + if i = j then C else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases e : i = j
        · subst j
          simpa [gap] using hzero.trans (le_add_of_nonneg_left hδ)
        · simpa [e] using hhigh i hi j hj e
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq (range m) i (fun _ => C)]
        simp [hi]
  simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul (range m)
    (fun i => ∑ j ∈ range m, L (test (gap d i j))) (m * δ + C) row

end

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2.H2 := by
  intro hcount hmode rh ε hε
  obtain ⟨C, hC, hmass⟩ := hcount rh
  obtain ⟨m, hm⟩ := exists_nat_gt (4*C/ε)
  have mp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have δp : 0 < ε/4 := by positivity
  obtain ⟨d, hd⟩ := eventually_atTop.mp (hmode rh (ε/4) δp)
  obtain ⟨c, hc, hc1, hlower⟩ := near_one m d
  refine ⟨c, hc, hc1, ?_⟩
  obtain ⟨L, hL⟩ := pair_functional
  have high : ∀ᶠ T : ℝ in atTop, ∀ i ∈ range m, ∀ j ∈ range m,
      i ≠ j → L T (test (gap d i j)) ≤ ε/4 := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hij => (hij e).elim
    have hg : d ≤ gap d i j := Nat.le_mul_of_pos_left _ (by omega)
    filter_upwards [hd _ hg] with T hT
    intro _
    rw [hL]
    exact hT
  filter_upwards [eventually_gt_atTop (1 : ℝ), hmass, high] with T hT hmassT hhi
  have mono (f g : ℝ → ℝ) (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) : L T f ≤ L T g := by
    rw [hL, hL]
    apply div_le_div_of_nonneg_right _ (normalizer_pos hT).le
    refine sum_le_sum fun y _ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact indicator_le_indicator' (fun hu => h _ hu)
  let χ := fun a : ℝ => (Icc a 1).indicator (fun _ => (1 : ℝ))
  have count (a : ℝ) (ha : 0 ≤ a) :
      (zetaPairCorrelationCount T a 1 : ℝ) / ((T / (2 * Real.pi)) * Real.log T) = L T (χ a) := by
    rw [hL, pair_sum hT ha le_rfl]
  rw [count 0 le_rfl] at hmassT
  have zero : L T (test 0) ≤ C := by
    refine (mono _ _ ?_).trans hmassT
    intro x hx
    simp only [χ, indicator_of_mem hx, test, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact pow_le_one₀ hx.1 hx.2
  have hu := majorant m d C (ε/4) δp.le (L T) zero hhi
  have hl : L T (((m : ℝ)^2/2) • χ c) ≤ L T (kernel m d) :=
    mono _ _ (fun x _ => hlower x)
  rw [map_smul, smul_eq_mul] at hl
  rw [count c hc.le]
  apply (mul_lt_mul_iff_right₀ (show 0 < (m : ℝ)^2 / 2 by positivity)).mp
  apply (hl.trans hu).trans_lt
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm) mp]

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H2_R1
