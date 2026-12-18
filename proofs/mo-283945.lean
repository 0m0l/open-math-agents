import OMAStatements.S_mo_283945
import Mathlib

open Filter Polynomial
open scoped Topology

lemma roots_prod_lin {ι : Type} [Fintype ι] (c : ι → ℂ) :
    (∏ i, (X - C (c i))).roots = (Finset.univ.val.map c) := by
  have : (∏ i, (X - C (c i))) = ((Finset.univ.val.map c).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [this, roots_multiset_prod_X_sub_C]

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  refine ⟨?_, ?_⟩
  · intro ι _ a b K ha z w
    simp only [roots_prod_lin]
    rw [Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro i _
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖a i * z + b i - (a i * w + b i)‖ = ‖a i‖ * ‖z - w‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ K * ‖z - w‖ := mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · intro P K hK0 hK1 hP hRC
    refine ⟨?_, ?_⟩
    · set M := ((P 0).roots.map (fun v => ‖v‖)).sum with hM
      refine ⟨M / (1 - K), ?_⟩
      intro z hz u hu
      obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (hRC z 0) hu
      have hvM : ‖v‖ ≤ M := by
        apply Multiset.single_le_sum
        · intro x hx
          obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg _
        · exact Multiset.mem_map_of_mem _ hv
      have h1K : 0 < 1 - K := by linarith
      have hz' : M < (1 - K) * ‖z‖ := by
        rw [div_lt_iff₀ h1K] at hz; linarith
      rw [dist_zero_right, dist_eq_norm] at huv
      have : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
        calc ‖u‖ = ‖v + (u - v)‖ := by congr 1; ring
          _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      nlinarith
    · intro w hw z
      have hwr : w ∈ (P w).roots := (mem_roots (hP w)).mpr hw
      have step : ∀ y : ℂ, ∃ u ∈ (P y).roots, dist u w ≤ K * dist y w := by
        intro y
        obtain ⟨u, hu, h⟩ := Multiset.exists_mem_of_rel_of_mem
          (hRC w y) hwr
        exact ⟨u, hu, by rw [dist_comm u w, dist_comm y w]; exact h⟩
      choose f hf1 hf2 using step
      refine ⟨fun n => f^[n] z, rfl, ?_, ?_⟩
      · intro n
        simp only [Function.iterate_succ_apply']
        exact hf1 _
      · have hb : ∀ n, dist (f^[n] z) w ≤ K ^ n * dist z w := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            calc dist (f (f^[n] z)) w ≤ K * dist (f^[n] z) w := hf2 _
              _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK0
              _ = K ^ (n + 1) * dist z w := by ring
        rw [tendsto_iff_dist_tendsto_zero]
        apply squeeze_zero (fun n => dist_nonneg) hb
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist z w)
        simpa using this
