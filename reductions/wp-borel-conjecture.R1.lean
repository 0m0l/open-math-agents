import OMAStatements.S_wp_borel_conjecture

-- Reduction wp-borel-conjecture.R1 of Borel conjecture
-- Source: https://en.wikipedia.org/wiki/Borel_conjecture

-- Preserved upstream attribution:
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Borel Rigidity Conjecture on closed aspherical topological manifolds, step R1: unconditional
classification and rigidity of `0`-dimensional closed manifolds (`DiscreteTopology M`,
`Subsingleton M`, and `borel_zero_zero`), exact finiteness characterization `Finite M ↔ m = 0`
for closed `m`-manifolds (`Infinite M` for all `m ≥ 1`), converse and symmetry of homotopy
equivalence / homeomorphism, and canonical reduction to strict dimension-invariance / low-
dimensional rigidity (`m < n ∨ (m = n ∧ 1 ≤ n ∧ n ≤ 3)`) vs equal-dimension high-dimensional
topological Borel rigidity (`4 ≤ n`).

What this file proves unconditionally:
1. `0`-Manifold Classification & Complete `m = 0, n = 0` Borel Rigidity:
   - `closedManifold_nonempty`: every `ClosedManifold m M` is nonempty (`ConnectedSpace.toNonempty`).
   - `isOpen_singleton_of_chartedSpace_zero` & `discreteTopology_of_chartedSpace_zero`: in any space
     charted on `EuclideanSpace ℝ (Fin 0)`, every chart source `(chartAt _ x).source` equals `{x}`
     by chart injectivity into `Subsingleton (EuclideanSpace ℝ (Fin 0))`, proving every singleton
     is open and `DiscreteTopology M`.
   - `closedManifold_zero_subsingleton`: in a `0`-dimensional `ClosedManifold`, every `{x}` is
     clopen and nonempty in `ConnectedSpace M`, forcing `{x} = Set.univ` and `Subsingleton M`.
   - `borel_zero_zero`: complete unconditional proof of `Nonempty (M ≃ₜ N)` when `m = 0` and `n = 0`.
2. Exact Finiteness Characterization `Finite M ↔ m = 0`:
   - `infinite_of_chartedSpace_pos` & `closedManifold_infinite_of_pos`: for `1 ≤ m` and `Nonempty M`,
     mapping `k ↦ e.symm (e x₀ + ((r / (2 * ‖u‖)) * (1 / (k + 1))) • u)` inside an open ball
     `Metric.ball (e x₀) r ⊆ (chartAt _ x₀).target` injects `ℕ` into `M`, proving `Infinite M`.
   - `closedManifold_finite_iff_zero`: for every `ClosedManifold m M`, `Finite M ↔ m = 0`.
3. Converse & Symmetry Reductions:
   - `nonempty_homotopyEquiv_of_homeomorph`: every homeomorphism `M ≃ₜ N` induces a homotopy
     equivalence `ContinuousMap.HomotopyEquiv M N` (the converse direction of Borel rigidity).
   - `homotopyEquiv_symm` & `homeomorph_symm`: symmetry folds `n < m` into `m < n`.
4. Decomposition into Two Independent Sub-goals:
   - `H1`: Strict dimension mismatch `m < n` or low-dimensional equal-dimension closed aspherical
     manifolds `m = n ∧ 1 ≤ n ∧ n ≤ 3` (proved theorems: Brouwer invariance of domain / mod-`2`
     fundamental class, `S¹` in dimension `1`, surface classification in dimension `2`, and
     Waldhausen / Thurston–Perelman geometrization in dimension `3`).
   - `H2`: High-dimensional equal-dimension Borel Conjecture (`4 ≤ n`, single dimension `n` for both
     `M` and `N`, with `Infinite M` and `Infinite N` supplied).
-/

namespace OMA.R_wp_borel_conjecture_R1

open Classical OMA.S_wp_borel_conjecture

/-- Every `ClosedManifold m M` is nonempty via its `ConnectedSpace` field. -/
private lemma closedManifold_nonempty (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (hM : ClosedManifold m M) :
    Nonempty M :=
  @ConnectedSpace.toNonempty M _ hM.connected

/-- In any space charted on `0`-dimensional Euclidean space `ℝ⁰`, every singleton `{x}` is open. -/
private lemma isOpen_singleton_of_chartedSpace_zero (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (x : M) :
    IsOpen ({x} : Set M) := by
  let H := EuclideanSpace ℝ (Fin 0)
  let e := chartAt H x
  have hsrc : e.source = ({x} : Set M) := by
    apply Set.Subset.antisymm
    · intro y hy
      rw [Set.mem_singleton_iff]
      exact e.injOn hy (mem_chart_source H x) (Subsingleton.elim (e y) (e x))
    · rw [Set.singleton_subset_iff]
      exact mem_chart_source H x
  exact hsrc ▸ e.open_source

/-- Every space charted on `EuclideanSpace ℝ (Fin 0)` carries the discrete topology. -/
private lemma discreteTopology_of_chartedSpace_zero (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    DiscreteTopology M :=
  discreteTopology_iff_isOpen_singleton.mpr (isOpen_singleton_of_chartedSpace_zero M)

/-- Every `0`-dimensional closed manifold is a subsingleton (`∀ x y : M, x = y`). -/
private lemma closedManifold_zero_subsingleton (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (hM : ClosedManifold 0 M) :
    Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have hopen_compl : IsOpen (({x} : Set M)ᶜ) := by
    have hcov : (({x} : Set M)ᶜ) = ⋃ (z : M) (_ : z ≠ x), ({z} : Set M) := by
      ext z
      simp
    rw [hcov]
    exact isOpen_biUnion fun z _ => isOpen_singleton_of_chartedSpace_zero M z
  have hcl : IsClosed ({x} : Set M) := isOpen_compl_iff.mp hopen_compl
  have hclopen : IsClopen ({x} : Set M) := ⟨hcl, isOpen_singleton_of_chartedSpace_zero M x⟩
  have huniv : ({x} : Set M) = Set.univ :=
    @IsClopen.eq_univ M _ (@ConnectedSpace.toPreconnectedSpace M _ hM.connected) ({x} : Set M)
      hclopen ⟨x, rfl⟩
  have hy_mem : y ∈ ({x} : Set M) := by
    rw [huniv]
    exact Set.mem_univ y
  exact (Set.mem_singleton_iff.mp hy_mem).symm

/-- Complete unconditional proof of Borel rigidity when `m = 0` and `n = 0`. -/
private lemma borel_zero_zero (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    (hM : ClosedManifold 0 M) (hN : ClosedManifold 0 N) :
    Nonempty (M ≃ₜ N) := by
  rcases closedManifold_nonempty 0 M hM with ⟨x₀⟩
  rcases closedManifold_nonempty 0 N hN with ⟨y₀⟩
  have hsubM : Subsingleton M := closedManifold_zero_subsingleton M hM
  have hsubN : Subsingleton N := closedManifold_zero_subsingleton N hN
  exact ⟨{
    toFun := fun _ => y₀
    invFun := fun _ => x₀
    left_inv := fun x => @Subsingleton.elim M hsubM x₀ x
    right_inv := fun y => @Subsingleton.elim N hsubN y₀ y
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩

/-- Every nonempty space charted on `EuclideanSpace ℝ (Fin m)` with `1 ≤ m` is infinite. -/
private lemma infinite_of_chartedSpace_pos (m : ℕ) (hm : 1 ≤ m) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (hne : Nonempty M) :
    Infinite M := by
  rcases hne with ⟨x₀⟩
  let H := EuclideanSpace ℝ (Fin m)
  let e := chartAt H x₀
  rcases Metric.isOpen_iff.mp e.open_target (e x₀) (mem_chart_target H x₀) with ⟨r, hr_pos, hball⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let u : H := EuclideanSpace.single i₀ (1 : ℝ)
  have hu_i₀ : u i₀ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h0i : u i₀ = 0 := by
      rw [h0]
      simp
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let c : ℝ := r / (2 * ‖u‖)
  have hc_pos : 0 < c := div_pos hr_pos (mul_pos zero_lt_two hu_pos)
  let g : ℕ → H := fun k => e x₀ + (c * (1 / ((k : ℝ) + 1))) • u
  have hg_mem : ∀ k : ℕ, g k ∈ e.target := by
    intro k
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk_pos.le
    have hnn : 0 ≤ c * (1 / ((k : ℝ) + 1)) := mul_nonneg hc_pos.le (by positivity)
    rw [abs_of_nonneg hnn]
    have hcu : c * ‖u‖ = r / 2 := by
      dsimp only [c]
      field_simp [hu_pos.ne']
    calc
      c * (1 / ((k : ℝ) + 1)) * ‖u‖ = (c * ‖u‖) * (1 / ((k : ℝ) + 1)) := by ring
      _ = (r / 2) * (1 / ((k : ℝ) + 1)) := by rw [hcu]
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hk_le (by linarith)
      _ < r := by linarith
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hgk
    have hi : (e x₀).ofLp i₀ + (c * (1 / ((k₁ : ℝ) + 1))) * u.ofLp i₀ =
        (e x₀).ofLp i₀ + (c * (1 / ((k₂ : ℝ) + 1))) * u.ofLp i₀ :=
      congrArg (fun z : H => z.ofLp i₀) hgk
    simp only [hu_i₀, mul_one, one_div] at hi
    have hdiv : ((k₁ : ℝ) + 1)⁻¹ = ((k₂ : ℝ) + 1)⁻¹ :=
      mul_left_cancel₀ hc_pos.ne' (add_left_cancel hi)
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp hdiv))
  have hf_inj : Function.Injective (fun k : ℕ => e.symm (g k)) := by
    intro k₁ k₂ hf
    apply hg_inj
    calc
      g k₁ = e (e.symm (g k₁)) := (e.right_inv (hg_mem k₁)).symm
      _ = e (e.symm (g k₂)) := congrArg e hf
      _ = g k₂ := e.right_inv (hg_mem k₂)
  exact Infinite.of_injective (fun k : ℕ => e.symm (g k)) hf_inj

/-- Every closed manifold of positive dimension `1 ≤ m` is infinite. -/
private lemma closedManifold_infinite_of_pos (m : ℕ) (hm : 1 ≤ m) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (hM : ClosedManifold m M) :
    Infinite M :=
  infinite_of_chartedSpace_pos m hm M (closedManifold_nonempty m M hM)

/-- Exact finiteness characterization for closed manifolds: `Finite M ↔ m = 0`. -/
private lemma closedManifold_finite_iff_zero (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (hM : ClosedManifold m M) :
    Finite M ↔ m = 0 := by
  constructor
  · intro hfin
    by_contra hm0
    have hinf : Infinite M := closedManifold_infinite_of_pos m (by omega) M hM
    exact (not_finite_iff_infinite.mpr hinf) hfin
  · rintro rfl
    have hsub : Subsingleton M := closedManifold_zero_subsingleton M hM
    exact Finite.of_injective (fun _ : M => (0 : Fin 1))
      (fun x y _ => @Subsingleton.elim M hsub x y)

/-- Converse of Borel rigidity: every homeomorphism `M ≃ₜ N` induces a homotopy equivalence. -/
private lemma nonempty_homotopyEquiv_of_homeomorph (M N : Type) [TopologicalSpace M]
    [TopologicalSpace N] (h : Nonempty (M ≃ₜ N)) :
    Nonempty (ContinuousMap.HomotopyEquiv M N) := by
  rcases h with ⟨e⟩
  have hleft : (⟨e.symm, e.symm.continuous⟩ : C(N, M)).comp ⟨e, e.continuous⟩ =
      ContinuousMap.id M := by
    ext x
    exact e.symm_apply_apply x
  have hright : (⟨e, e.continuous⟩ : C(M, N)).comp ⟨e.symm, e.symm.continuous⟩ =
      ContinuousMap.id N := by
    ext y
    exact e.apply_symm_apply y
  exact ⟨{
    toFun := ⟨e, e.continuous⟩
    invFun := ⟨e.symm, e.symm.continuous⟩
    left_inv := by rw [hleft]
    right_inv := by rw [hright] }⟩

/-- Symmetry of homotopy equivalence `Nonempty (ContinuousMap.HomotopyEquiv M N)`. -/
private lemma homotopyEquiv_symm (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    (h : Nonempty (ContinuousMap.HomotopyEquiv M N)) :
    Nonempty (ContinuousMap.HomotopyEquiv N M) := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

/-- Symmetry of homeomorphism existence `Nonempty (M ≃ₜ N)`. -/
private lemma homeomorph_symm (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    (h : Nonempty (M ≃ₜ N)) :
    Nonempty (N ≃ₜ M) := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

/-- Dimension invariance (`m < n`) and low-dimensional closed aspherical manifold rigidity
(`m = n ∧ 1 ≤ n ∧ n ≤ 3`). -/
def H1 : Prop :=
  ∀ (m n : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    (m < n ∨ (m = n ∧ 1 ≤ n ∧ n ≤ 3)) →
    ClosedManifold m M → ClosedManifold n N →
    Aspherical M → Aspherical N →
    Nonempty (ContinuousMap.HomotopyEquiv M N) → Nonempty (M ≃ₜ N)

/-- High-dimensional equal-dimension Borel Conjecture (`4 ≤ n`, single dimension `n` for both
closed aspherical manifolds `M` and `N`, with `Infinite M` and `Infinite N` supplied). -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
      ClosedManifold n M → ClosedManifold n N →
      Infinite M → Infinite N →
      Aspherical M → Aspherical N →
      Nonempty (ContinuousMap.HomotopyEquiv M N) → Nonempty (M ≃ₜ N)

theorem main : H1 → H2 → type_of% @OMA.S_wp_borel_conjecture.main := by
  intro h1 h2 m n M N _ _ _ _ hM hN hAsphM hAsphN hHE
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact h1 m n M N (Or.inl hlt) hM hN hAsphM hAsphN hHE
  · by_cases hm0 : m = 0
    · subst hm0
      exact borel_zero_zero M N hM hN
    · by_cases hm3 : m ≤ 3
      · exact h1 m m M N (Or.inr ⟨rfl, by omega, hm3⟩) hM hN hAsphM hAsphN hHE
      · have hm4 : 4 ≤ m := by omega
        have hinfM : Infinite M := closedManifold_infinite_of_pos m (by omega) M hM
        have hinfN : Infinite N := closedManifold_infinite_of_pos m (by omega) N hN
        exact h2 m hm4 M N hM hN hinfM hinfN hAsphM hAsphN hHE
  · exact homeomorph_symm N M
      (h1 n m N M (Or.inl hgt) hN hM hAsphN hAsphM (homotopyEquiv_symm M N hHE))

end OMA.R_wp_borel_conjecture_R1
