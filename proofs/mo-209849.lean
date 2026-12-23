import OMAStatements.S_mo_209849
import Mathlib

namespace OMA.MO209849

open OMA.S_mo_209849

open OMA.S_mo_209849

open MeasureTheory

noncomputable def muU (n : ℕ) : Measure (Bool × Fin (n + 1)) :=
  (PMF.uniformOfFintype (Bool × Fin (n + 1))).toMeasure

instance muU_prob (n : ℕ) : IsProbabilityMeasure (muU n) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem unif_int (n : ℕ) (f : Bool × Fin (n + 1) → ℝ) :
    ∫ ω, f ω ∂(muU n) =
      (2 * ((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), (f (true, j) + f (false, j)) := by
  unfold muU
  rw [PMF.integral_eq_sum]
  have e1 : ∀ ω : Bool × Fin (n + 1),
      ((PMF.uniformOfFintype (Bool × Fin (n + 1))) ω).toReal • f ω =
        (2 * ((n : ℝ) + 1))⁻¹ * f ω := by
    intro ω
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun ω _ => e1 ω), ← Finset.mul_sum, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib]

def famX (n : ℕ) (c : ℝ) (i : Fin (n + 1)) (ω : Bool × Fin (n + 1)) : ℝ :=
  if ω.2 = i then (if ω.1 = true then c else -c) else 0

theorem famX_true (n : ℕ) (c : ℝ) (i j : Fin (n + 1)) :
    famX n c i (true, j) = if j = i then c else 0 := by
  simp [famX]

theorem famX_false (n : ℕ) (c : ℝ) (i j : Fin (n + 1)) :
    famX n c i (false, j) = if j = i then -c else 0 := by
  simp [famX]

theorem famX_norm (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin (n + 1)) (ω : Bool × Fin (n + 1)) :
    ‖famX n c i ω‖ ≤ c := by
  obtain ⟨b, j⟩ := ω
  rw [Real.norm_eq_abs]
  cases b with
  | true =>
    rw [famX_true]
    by_cases h : j = i
    · rw [if_pos h, abs_of_pos hc]
    · rw [if_neg h, abs_zero]
      exact hc.le
  | false =>
    rw [famX_false]
    by_cases h : j = i
    · rw [if_pos h, abs_neg, abs_of_pos hc]
    · rw [if_neg h, abs_zero]
      exact hc.le

theorem max_true (n : ℕ) (c : ℝ) (hc : 0 < c) (j : Fin (n + 1)) :
    familyMax (famX n c) (true, j) = c := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    rw [famX_true]
    by_cases h : j = i
    · rw [if_pos h]
    · rw [if_neg h]
      exact hc.le
  · have h1 : famX n c j (true, j) ≤ familyMax (famX n c) (true, j) :=
      Finset.le_sup' (fun i => famX n c i (true, j)) (Finset.mem_univ j)
    rw [famX_true, if_pos rfl] at h1
    exact h1

theorem max_false (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) (j : Fin (n + 1)) :
    familyMax (famX n c) (false, j) = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    rw [famX_false]
    by_cases h : j = i
    · rw [if_pos h]
      linarith
    · rw [if_neg h]
  · obtain ⟨i, hi⟩ := @exists_ne (Fin (n + 1)) (Fin.nontrivial_iff_two_le.mpr (by omega)) j
    have h1 : famX n c i (false, j) ≤ familyMax (famX n c) (false, j) :=
      Finset.le_sup' (fun i => famX n c i (false, j)) (Finset.mem_univ i)
    rw [famX_false, if_neg (fun h => hi h.symm)] at h1
    exact h1

theorem max_int (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) :
    ∫ ω, familyMax (famX n c) ω ∂(muU n) = c / 2 := by
  rw [unif_int]
  have e : ∀ j : Fin (n + 1),
      familyMax (famX n c) (true, j) + familyMax (famX n c) (false, j) = c := by
    intro j
    rw [max_true n c hc j, max_false n hn c hc j, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  field_simp

theorem moment_ok (n : ℕ) (p K c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (hn : c ^ p ≤ ((n : ℝ) + 1) * K) (i : Fin (n + 1)) :
    MomentBounded p K (muU n) (famX n c i) := by
  have hmeas : Measurable (famX n c i) := measurable_of_countable _
  refine ⟨hmeas, MemLp.of_bound hmeas.aestronglyMeasurable c
    (Filter.Eventually.of_forall (fun ω => famX_norm n c hc i ω)), ?_, ?_⟩
  · rw [unif_int]
    have e : ∀ j : Fin (n + 1), famX n c i (true, j) + famX n c i (false, j) = 0 := by
      intro j
      rw [famX_true, famX_false]
      by_cases h : j = i
      · rw [if_pos h, if_pos h]
        exact add_neg_cancel c
      · rw [if_neg h, if_neg h]
        exact add_zero 0
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_const_zero, mul_zero]
  · rw [unif_int]
    have e : ∀ j : Fin (n + 1),
        |famX n c i (true, j)| ^ p + |famX n c i (false, j)| ^ p =
          if j = i then 2 * c ^ p else 0 := by
      intro j
      rw [famX_true, famX_false]
      by_cases h : j = i
      · rw [if_pos h, if_pos h, if_pos h, abs_neg, abs_of_pos hc]
        ring
      · rw [if_neg h, if_neg h, if_neg h, abs_zero, Real.zero_rpow hp.ne']
        exact add_zero 0
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    linarith

theorem part1 (p : ℝ) (hp : 0 < p) (K : ℝ) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t) :
    ∃ (n : ℕ) (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin (n + 1) → Ω → ℝ),
      (∀ i, MomentBounded p K μ (X i)) ∧ μ (deviationEvent μ X t) = 1 := by
  have hc : (0 : ℝ) < 2 * t + 2 := by linarith
  have hN : (2 * t + 2) ^ p ≤ (((⌈(2 * t + 2) ^ p / K⌉₊ + 1 : ℕ) : ℝ) + 1) * K := by
    have h1 : (2 * t + 2) ^ p / K ≤ (⌈(2 * t + 2) ^ p / K⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 * t + 2) ^ p ≤ (⌈(2 * t + 2) ^ p / K⌉₊ : ℝ) * K := (div_le_iff₀ hK).mp h1
    push_cast
    nlinarith
  refine ⟨⌈(2 * t + 2) ^ p / K⌉₊ + 1, Bool × Fin (⌈(2 * t + 2) ^ p / K⌉₊ + 1 + 1), inferInstance,
    muU (⌈(2 * t + 2) ^ p / K⌉₊ + 1), inferInstance,
    famX (⌈(2 * t + 2) ^ p / K⌉₊ + 1) (2 * t + 2),
    fun i => moment_ok _ p K (2 * t + 2) hp hc hN i, ?_⟩
  have hu : deviationEvent (muU (⌈(2 * t + 2) ^ p / K⌉₊ + 1))
      (famX (⌈(2 * t + 2) ^ p / K⌉₊ + 1) (2 * t + 2)) t = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨b, j⟩ := ω
    show t < |familyMax (famX (⌈(2 * t + 2) ^ p / K⌉₊ + 1) (2 * t + 2)) (b, j) -
      ∫ x, familyMax (famX (⌈(2 * t + 2) ^ p / K⌉₊ + 1) (2 * t + 2)) x
        ∂(muU (⌈(2 * t + 2) ^ p / K⌉₊ + 1))|
    rw [max_int _ (Nat.le_add_left 1 _) _ hc]
    cases b with
    | true =>
      rw [max_true _ _ hc j, show (2 * t + 2) - (2 * t + 2) / 2 = t + 1 by ring,
        abs_of_pos (by linarith)]
      linarith
    | false =>
      rw [max_false _ (Nat.le_add_left 1 _) _ hc j,
        show (0 : ℝ) - (2 * t + 2) / 2 = -(t + 1) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
  rw [hu]
  exact measure_univ

theorem main' : 
    (∀ p : ℝ, 0 < p → ∀ K : ℝ, 0 < K → ∀ t : ℝ, 0 ≤ t →
      ∃ (n : ℕ) (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : Fin (n + 1) → Ω → ℝ),
        (∀ i, MomentBounded p K μ (X i)) ∧ μ (deviationEvent μ X t) = 1) ∧
    (∀ p : ℝ, 0 < p → ∀ K : ℝ, 0 < K → ∀ C α : ℝ, 0 < α →
      ¬ ∀ (n : ℕ) (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ → ∀ X : Fin (n + 1) → Ω → ℝ,
          (∀ i, MomentBounded p K μ (X i)) → ∀ t : ℝ, 0 < t →
          (μ (deviationEvent μ X t)).toReal ≤ min (C * t ^ (-α)) 1)
    := by
  refine ⟨part1, ?_⟩
  intro p hp K hK C α hα H
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  have ht : (0 : ℝ) < (|C| + 1) ^ (1 / α) := Real.rpow_pos_of_pos hpos _
  have hpow : ((|C| + 1) ^ (1 / α)) ^ (-α) = (|C| + 1)⁻¹ := by
    rw [← Real.rpow_mul hpos.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
  have hlt : C * ((|C| + 1) ^ (1 / α)) ^ (-α) < 1 := by
    rw [hpow, ← div_eq_mul_inv, div_lt_one hpos]
    linarith [le_abs_self C]
  obtain ⟨n, Ω, m, μ, hμ, X, hX, hdev⟩ := part1 p hp K hK ((|C| + 1) ^ (1 / α)) ht.le
  have h := H n Ω m μ hμ X hX ((|C| + 1) ^ (1 / α)) ht
  rw [hdev, ENNReal.toReal_one] at h
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt (le_trans h (min_le_left _ _)) hlt)

end OMA.MO209849

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  exact OMA.MO209849.main'
