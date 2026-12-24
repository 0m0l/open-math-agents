import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

/-!
# Fixed-point frontier localization and dyadic (`p = 2`) vs. odd-prime (`p ≥ 3`) split for `Hilbert5.hilbert_smith_padic_formulation.R1.H2.R1.H1`

Given a continuous faithful `ℤ_[p]`-action on a connected Hausdorff second-countable `n`-manifold
`Y` (`n ≥ 4`) fixing a nonempty open set `U` pointwise, we prove unconditionally:
1. **Nonempty frontier of the fixed interior** (`exists_fixed_frontier_point`):
   letting `F = {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y}`, `F` is closed, `U ⊆ interior F` so
   `(interior F).Nonempty`, and faithfulness (`(1 : ℤ_[p]) ≠ 0`) ensures `F ≠ Set.univ`. By
   connectedness of `Y`, `interior F` cannot be closed, yielding a boundary point
   `y₀ ∈ frontier (interior F)` which itself lies in `F` (is fixed by `ℤ_[p]`).
2. **Chart localization around `y₀`**: intersecting `interior F` with the open Euclidean chart
   `(chartAt (EuclideanSpace ℝ (Fin n)) y₀).source` gives a nonempty open fixed subset inside the
   chart containing `y₀` in its frontier.

This splits `OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H1` cleanly into:
- `H1`: the dyadic case `p = 2` with a fixed frontier point `y₀ ∈ frontier (interior Fix(ℤ_[2]))`;
- `H2`: the odd-prime case `3 ≤ p` with a fixed frontier point `y₀ ∈ frontier (interior Fix(ℤ_[p]))`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H1_R1

/-- Dyadic (`p = 2`) higher-dimensional (`4 ≤ n`) Newman open-fixed-set impossibility localized at
a fixed boundary point `y₀ ∈ frontier (interior Fix(ℤ_[2]))`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      [AddAction ℤ_[2] Y] [ContinuousVAdd ℤ_[2] Y],
      FaithfulVAdd ℤ_[2] Y →
      ¬ ∃ y₀ : Y,
        (∀ z : ℤ_[2], z +ᵥ y₀ = y₀) ∧
        y₀ ∈ frontier (interior {y : Y | ∀ z : ℤ_[2], z +ᵥ y = y}) ∧
        (interior {y : Y | ∀ z : ℤ_[2], z +ᵥ y = y} ∩
          (chartAt (EuclideanSpace ℝ (Fin n)) y₀).source).Nonempty

/-- Odd-prime (`3 ≤ p`) higher-dimensional (`4 ≤ n`) Newman open-fixed-set impossibility localized
at a fixed boundary point `y₀ ∈ frontier (interior Fix(ℤ_[p]))`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ∀ [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ y₀ : Y,
        (∀ z : ℤ_[p], z +ᵥ y₀ = y₀) ∧
        y₀ ∈ frontier (interior {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y}) ∧
        (interior {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y} ∩
          (chartAt (EuclideanSpace ℝ (Fin n)) y₀).source).Nonempty

lemma exists_fixed_frontier_point {n : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    (hfaith : FaithfulVAdd ℤ_[p] Y)
    {U : Set Y} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_fix : ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y) :
    ∃ y₀ : Y,
      (∀ z : ℤ_[p], z +ᵥ y₀ = y₀) ∧
      y₀ ∈ frontier (interior {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y}) ∧
      (interior {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y} ∩
        (chartAt (EuclideanSpace ℝ (Fin n)) y₀).source).Nonempty := by
  let F : Set Y := {y : Y | ∀ z : ℤ_[p], z +ᵥ y = y}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ z : ℤ_[p], {y : Y | z +ᵥ y = y} := by ext y; simp [F]
    rw [heq]
    exact isClosed_iInter (fun z => isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  have hU_sub : U ⊆ interior F := interior_maximal (fun y hy z => hU_fix z y hy) hU_open
  have hint_ne : (interior F).Nonempty := hU_ne.mono hU_sub
  have hF_ne_univ : F ≠ Set.univ := by
    intro huniv
    have h10 : (1 : ℤ_[p]) = 0 := hfaith.eq_of_vadd_eq_vadd (fun y => by
      have hy : y ∈ F := huniv ▸ Set.mem_univ y
      rw [hy 1, zero_vadd])
    exact one_ne_zero h10
  have hint_not_closed : ¬ IsClosed (interior F) := by
    intro hcl
    have hclopen : IsClopen (interior F) := ⟨hcl, isOpen_interior⟩
    have huniv : interior F = Set.univ := hclopen.eq_univ hint_ne
    apply hF_ne_univ
    exact Set.eq_univ_of_univ_subset (huniv ▸ interior_subset)
  have hfront_ne : (frontier (interior F)).Nonempty := by
    rw [frontier, interior_interior]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : closure (interior F) ⊆ interior F := Set.sdiff_eq_empty.mp hemp
    have heq : closure (interior F) = interior F := Set.Subset.antisymm hsub subset_closure
    exact hint_not_closed (heq ▸ isClosed_closure)
  obtain ⟨y₀, hy₀_front⟩ := hfront_ne
  have hy₀_cl : y₀ ∈ closure (interior F) := hy₀_front.1
  have hy₀_F : y₀ ∈ F := (closure_minimal interior_subset hF_closed) hy₀_cl
  have hmeet : (interior F ∩ (chartAt (EuclideanSpace ℝ (Fin n)) y₀).source).Nonempty := by
    have hopen := (chartAt (EuclideanSpace ℝ (Fin n)) y₀).open_source
    have hmem := mem_chart_source (EuclideanSpace ℝ (Fin n)) y₀
    have hmem_inter := mem_closure_iff.mp hy₀_cl _ hopen hmem
    simpa [Set.inter_comm] using hmem_inter
  exact ⟨y₀, hy₀_F, hy₀_front, hmeet⟩

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H1 := by
  intro h1 h2 n hn Y _ _ _ _ _ p _ _ _ hfaith hU_ex
  obtain ⟨U, hU_open, hU_ne, hU_fix⟩ := hU_ex
  obtain ⟨y₀, hy₀_fix, hy₀_front, hmeet⟩ :=
    exists_fixed_frontier_point (n := n) p hfaith hU_open hU_ne hU_fix
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 n hn hfaith ⟨y₀, hy₀_fix, hy₀_front, hmeet⟩
  · exact h2 n hn p (by omega) hfaith ⟨y₀, hy₀_fix, hy₀_front, hmeet⟩

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H1_R1
