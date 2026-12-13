import OMAStatements.S_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_arxiv_2406_17619

lemma tailMass_split_succ {ψ : ℕ → ℝ} {T n : ℕ} (hn : n + 1 ≤ T) :
    tailMass ψ T n = (1 - ψ (n + 1)) * tailMass ψ T (n + 1) := by
  symm
  simpa only [tailMass, Nat.Ioc_succ_singleton, Finset.prod_singleton] using
    Finset.prod_Ioc_consecutive (fun i => 1 - ψ i) (Nat.le_succ n) hn

lemma tailMass_pos_after_zero {ψ : ℕ → ℝ} {T n : ℕ}
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (hn : 0 < n) :
    0 < tailMass ψ T n := by
  apply Finset.prod_pos
  intro i hi
  obtain ⟨hni, hiT⟩ := Finset.mem_Ioc.mp hi
  exact sub_pos.mpr (hψ i (by omega) hiT).2

lemma tailMass_monotone {ψ : ℕ → ℝ} {T : ℕ} (hfirst : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) :
    Monotone (tailMass ψ T) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n + 1 ≤ T
  · have hweight : 0 ≤ ψ (n + 1) := by
      by_cases hn0 : n = 0
      · simp [hn0, hfirst]
      · exact (hψ _ (by omega) hn).1.le
    rw [tailMass_split_succ hn]
    exact mul_le_of_le_one_left (tailMass_pos_after_zero hψ (Nat.succ_pos n)).le
      (sub_le_self 1 hweight)
  · have hnT : T ≤ n := by omega
    simp [tailMass, Finset.Ioc_eq_empty_of_le hnT,
      Finset.Ioc_eq_empty_of_le (hnT.trans (Nat.le_succ n))]

lemma endpoint_preimage_succ_of_monotone {S : ℕ → ℝ} (hS : Monotone S) (i : ℕ) :
    endpoint S ⁻¹' {i + 1} = Ico (S i) (S (i + 1)) := by
  classical
  ext x
  change (endpoint S x = i + 1) ↔ x ∈ Ico (S i) (S (i + 1))
  unfold endpoint
  split
  next h =>
    constructor
    · intro he
      have hi : Nat.find h = i := Nat.add_right_cancel he
      simpa only [hi] using Nat.find_spec h
    · intro hx
      have hi : Nat.find h = i := (Nat.find_eq_iff h).2 ⟨hx, fun j hj hjx =>
        (not_lt_of_ge ((hS (Nat.succ_le_of_lt hj)).trans hx.1)) hjx.2⟩
      rw [hi]
  next h =>
    exact ⟨fun he => by omega, fun hx => (h ⟨i, hx⟩).elim⟩

lemma endpoint_measurable_of_monotone {S : ℕ → ℝ} (hS : Monotone S) :
    Measurable (endpoint S) := by
  apply measurable_to_countable'
  intro v
  cases v with
  | zero =>
    have hzero : endpoint S ⁻¹' {0} = (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
      classical
      ext x
      change (endpoint S x = 0) ↔ x ∉ ⋃ i : ℕ, Ico (S i) (S (i + 1))
      rw [mem_iUnion]
      unfold endpoint
      split
      next h => exact ⟨fun hz => by omega, fun hn => (hn h).elim⟩
      next h => exact ⟨fun _ => h, fun _ => rfl⟩
    rw [hzero]
    exact (MeasurableSet.iUnion fun _ => measurableSet_Ico).compl
  | succ i =>
    rw [endpoint_preimage_succ_of_monotone hS i]
    exact measurableSet_Ico

end OMA.S_arxiv_2406_17619

open OMA.S_arxiv_2406_17619

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT _ ψ hfirst hψ U hU hind law
  let S := tailMass ψ T
  have hS : Monotone S := tailMass_monotone hfirst hψ
  refine ⟨hind.comp (fun _ => endpoint S) (fun _ => endpoint_measurable_of_monotone hS), ?_⟩
  intro e v hv hve
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have he_min := e.1.property.1
  have he_max := e.1.property.2
  have hi : i + 1 ≤ e.1.val - 1 := by omega
  have hcut : 0 < S (e.1.val - 1) := tailMass_pos_after_zero hψ (by omega)
  have hzero : S 0 = 0 := by
    change tailMass ψ T 0 = 0
    rw [tailMass_split_succ (by omega : 0 + 1 ≤ T)]
    simp [hfirst]
  have hleft : 0 ≤ S i := by
    rw [← hzero]
    exact hS (Nat.zero_le i)
  have hsub : Ico (S i) (S (i + 1)) ⊆ Ico 0 (S (e.1.val - 1)) :=
    Ico_subset_Ico hleft (hS hi)
  have hwidth : S (i + 1) - S i = ψ (i + 1) * S (i + 1) := by
    change tailMass ψ T (i + 1) - tailMass ψ T i = _
    rw [tailMass_split_succ (by omega : i + 1 ≤ T)]
    ring
  change P ((endpoint S ∘ U e) ⁻¹' {i + 1}) =
    ENNReal.ofReal (ψ (i + 1) * S (i + 1) / S (e.1.val - 1))
  rw [preimage_comp, endpoint_preimage_succ_of_monotone hS i,
    ← Measure.map_apply (hU e) measurableSet_Ico, law e, cond_apply measurableSet_Ico,
    inter_eq_right.mpr hsub, Real.volume_Ico, Real.volume_Ico, sub_zero, hwidth,
    ENNReal.ofReal_div_of_pos hcut, ENNReal.div_eq_inv_mul]
