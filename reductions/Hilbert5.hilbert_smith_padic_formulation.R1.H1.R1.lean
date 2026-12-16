import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1

/-!
# Baire-category dichotomy, free-orbit topological embedding, and 2-manifold vs. 3-manifold split for `Hilbert5.hilbert_smith_padic_formulation.R1.H1`

We decompose the low-dimensional (`n = 2` or `n = 3`) `p`-adic Hilbert–Smith conjecture into three
independent topological cores:
1. **Local compactness & Baire-category open-fixed-set dichotomy** (`locallyCompactSpace_of_chartedSpace`,
   `exists_pow_open_fixed`): if a continuous faithful `ℤ_[p]`-action on a connected Hausdorff
   manifold `Y` has no free point, then `Y = ⋃_k Fix(p^k ℤ_[p])`; by Baire category some
   `Fix(p^k ℤ_[p])` has nonempty interior `U`, and restricting along `z ↦ p^k * z` produces a
   continuous faithful `ℤ_[p]`-action fixing a nonempty open set `U` pointwise.
2. **Closed topological embedding of free orbits** (`free_orbit_isEmbedding`): at any free point
   `y : Y` (`∀ g : ℤ_[p], g +ᵥ y = y → g = 0`), compactness of `ℤ_[p]` and Hausdorffness of `Y`
   imply that `z ↦ z +ᵥ y` is a topological embedding (`Topology.IsEmbedding`) of `ℤ_[p]` into `Y`.

This splits `OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1.H1` cleanly into:
- `H1`: Newman-type open-fixed-set impossibility in dimensions `n = 2` and `n = 3`;
- `H2`: Montgomery–Zippin 2-manifold free-orbit impossibility (`n = 2`, with an embedded `ℤ_[p]`-orbit);
- `H3`: Pardon 3-manifold free-orbit impossibility (`n = 3`, with an embedded `ℤ_[p]`-orbit).
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1

/-- Open-fixed-set impossibility in dimensions `2` and `3`: no continuous faithful `ℤ_[p]`-action
on a connected Hausdorff second-countable 2- or 3-manifold fixes a nonempty open set pointwise. -/
def H1 : Prop :=
  ∀ (n : ℕ), (n = 2 ∨ n = 3) →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y

/-- 2-manifold free-orbit core: no continuous faithful `ℤ_[p]`-action on a connected Hausdorff
second-countable 2-manifold has a free point whose orbit map embeds `ℤ_[p]` into `Y`. -/
def H2 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
    FaithfulVAdd ℤ_[p] Y →
    ¬ ∃ y : Y, (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
      Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y)

/-- 3-manifold free-orbit core: no continuous faithful `ℤ_[p]`-action on a connected Hausdorff
second-countable 3-manifold has a free point whose orbit map embeds `ℤ_[p]` into `Y`. -/
def H3 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
    FaithfulVAdd ℤ_[p] Y →
    ¬ ∃ y : Y, (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
      Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y)

lemma locallyCompactSpace_of_chartedSpace {H Y : Type*}
    [TopologicalSpace H] [LocallyCompactSpace H] [TopologicalSpace Y] [ChartedSpace H Y] :
    LocallyCompactSpace Y := by
  refine ⟨fun y U hU ↦ ?_⟩
  let e := chartAt H y
  have hy_src : y ∈ e.source := mem_chart_source H y
  have hU' : U ∩ e.source ∈ nhds y :=
    Filter.inter_mem hU (e.open_source.mem_nhds hy_src)
  have hK_nhds : e.symm ⁻¹' (U ∩ e.source) ∩ e.target ∈ nhds (e y) := by
    have hcont : ContinuousAt e.symm (e y) := e.symm.continuousAt (e.map_source hy_src)
    have h1 : e.symm ⁻¹' (U ∩ e.source) ∈ nhds (e y) := by
      apply hcont.preimage_mem_nhds
      rwa [e.left_inv hy_src]
    exact Filter.inter_mem h1 (e.open_target.mem_nhds (e.map_source hy_src))
  obtain ⟨K, hK_mem, hK_sub, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds (e y) _ hK_nhds
  refine ⟨e.symm '' K, ?_, ?_, ?_⟩
  · have hpre : e.source ∩ e ⁻¹' K ∈ nhds y :=
      Filter.inter_mem (e.open_source.mem_nhds hy_src)
        ((e.continuousAt hy_src).preimage_mem_nhds hK_mem)
    refine Filter.mem_of_superset hpre ?_
    rintro z ⟨hz_src, hz_K⟩
    exact ⟨e z, hz_K, e.left_inv hz_src⟩
  · rintro _ ⟨w, hwK, rfl⟩
    exact (hK_sub hwK).1.1
  · exact hK_comp.image_of_continuousOn
      (e.continuousOn_invFun.mono (fun w hw ↦ (hK_sub hw).2))

lemma exists_pow_smul_fix_of_nonfree {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    (y : Y) (hy : ∃ g : ℤ_[p], g +ᵥ y = y ∧ g ≠ 0) :
    ∃ k : ℕ, ∀ h : ℤ_[p], ((p : ℤ_[p]) ^ k * h) +ᵥ y = y := by
  obtain ⟨g, hg_fix, hg_ne⟩ := hy
  refine ⟨g.valuation, fun h ↦ ?_⟩
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hg_ne
  have hspec : g = (u : ℤ_[p]) * (p : ℤ_[p]) ^ g.valuation := PadicInt.unitCoeff_spec hg_ne
  let S : Set ℤ_[p] := {a : ℤ_[p] | (a * g) +ᵥ y = y}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
  have hnat_mem : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    induction m with
    | zero =>
      change ((0 : ℕ) : ℤ_[p]) * g +ᵥ y = y
      simp
    | succ m ih =>
      change ((m + 1 : ℕ) : ℤ_[p]) * g +ᵥ y = y
      have hexp : ((m + 1 : ℕ) : ℤ_[p]) * g = g + (m : ℤ_[p]) * g := by
        push_cast; ring
      rw [hexp, add_vadd]
      have hm_eq : ((m : ℕ) : ℤ_[p]) * g +ᵥ y = y := ih
      rw [hm_eq]
      exact hg_fix
  have ha_mem : h * (↑(u⁻¹) : ℤ_[p]) ∈ S :=
    (closure_minimal hnat_mem hS_closed) (PadicInt.denseRange_natCast (h * (↑(u⁻¹) : ℤ_[p])))
  have heq : (h * (↑(u⁻¹) : ℤ_[p])) * g = (p : ℤ_[p]) ^ g.valuation * h := by
    calc
      (h * (↑(u⁻¹) : ℤ_[p])) * g
          = (h * (↑(u⁻¹) : ℤ_[p])) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ g.valuation) := by
            conv_lhs => rw [hspec]
      _ = h * (((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ g.valuation) := by ring
      _ = (p : ℤ_[p]) ^ g.valuation * h := by rw [Units.inv_mul u, one_mul, mul_comm]
  change ((h * (↑(u⁻¹) : ℤ_[p])) * g) +ᵥ y = y at ha_mem
  rwa [heq] at ha_mem

lemma exists_pow_open_fixed {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [LocallyCompactSpace Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    (hnonfree : ∀ y : Y, ∃ g : ℤ_[p], g +ᵥ y = y ∧ g ≠ 0) :
    ∃ k : ℕ, ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧
      ∀ (z : ℤ_[p]) (y : Y), y ∈ U → ((p : ℤ_[p]) ^ k * z) +ᵥ y = y := by
  let F : ℕ → Set Y := fun k ↦ {y : Y | ∀ h : ℤ_[p], ((p : ℤ_[p]) ^ k * h) +ᵥ y = y}
  have hF_closed : ∀ k : ℕ, IsClosed (F k) := by
    intro k
    have heq : F k = ⋂ h : ℤ_[p], {y : Y | ((p : ℤ_[p]) ^ k * h) +ᵥ y = y} := by
      ext y; simp [F]
    rw [heq]
    exact isClosed_iInter (fun h ↦ isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  have hF_cover : (⋃ k : ℕ, F k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_pow_smul_fix_of_nonfree p y (hnonfree y)
  have hbaire : Dense (⋃ k : ℕ, interior (F k)) :=
    dense_iUnion_interior_of_closed hF_closed hF_cover
  obtain ⟨y₀, hy₀⟩ := hbaire.nonempty
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy₀
  refine ⟨k, interior (F k), isOpen_interior, ⟨y₀, hk⟩, fun z y hy ↦ ?_⟩
  exact interior_subset hy z

lemma free_orbit_isEmbedding {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    {y : Y} (hfree : ∀ g : ℤ_[p], g +ᵥ y = y → g = 0) :
    Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y) := by
  have hcont : Continuous (fun z : ℤ_[p] => z +ᵥ y) := continuous_id.vadd continuous_const
  have hinj : Function.Injective (fun z : ℤ_[p] => z +ᵥ y) := by
    intro z₁ z₂ heq
    dsimp only at heq
    have hdiff : (z₁ - z₂) +ᵥ y = y := by
      calc (z₁ - z₂) +ᵥ y = (-z₂ + z₁) +ᵥ y := by rw [sub_eq_neg_add]
        _ = (-z₂) +ᵥ (z₁ +ᵥ y) := add_vadd (-z₂) z₁ y
        _ = (-z₂) +ᵥ (z₂ +ᵥ y) := by rw [heq]
        _ = (-z₂ + z₂) +ᵥ y := (add_vadd (-z₂) z₂ y).symm
        _ = y := by rw [neg_add_cancel, zero_vadd]
    exact sub_eq_zero.mp (hfree (z₁ - z₂) hdiff)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma false_of_open_fixed_pow {n : ℕ} (hn : n = 2 ∨ n = 3)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (p : ℕ) [Fact p.Prime]
    (act : AddAction ℤ_[p] Y)
    (hcont : Continuous (fun q : ℤ_[p] × Y ↦ @VAdd.vadd ℤ_[p] Y act.toVAdd q.1 q.2))
    (hfaith : ∀ {z₁ z₂ : ℤ_[p]},
      (∀ y : Y, @VAdd.vadd ℤ_[p] Y act.toVAdd z₁ y = @VAdd.vadd ℤ_[p] Y act.toVAdd z₂ y) →
      z₁ = z₂)
    (h1 : H1)
    (k : ℕ) (U : Set Y) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_fix : ∀ (z : ℤ_[p]) (y : Y), y ∈ U →
      @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z) y = y) :
    False := by
  let act' : AddAction ℤ_[p] Y :=
    { vadd := fun z y ↦ @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * 0) y = y
        rw [mul_zero]
        exact act.zero_vadd y
      add_vadd := fun z₁ z₂ y ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * (z₁ + z₂)) y =
          @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₁)
            (@VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₂) y)
        rw [mul_add]
        exact act.add_vadd _ _ y }
  have hcont' : @ContinuousVAdd ℤ_[p] Y act'.toVAdd _ _ :=
    ⟨hcont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)⟩
  have hfaith' : @FaithfulVAdd ℤ_[p] Y act'.toVAdd := by
    refine ⟨fun {z₁ z₂} hz ↦ ?_⟩
    have hmul : (p : ℤ_[p]) ^ k * z₁ = (p : ℤ_[p]) ^ k * z₂ := hfaith hz
    have hp_ne : (p : ℤ_[p]) ^ k ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact mul_left_cancel₀ hp_ne hmul
  exact @h1 n hn Y _ _ _ _ _ p _ act' hcont' hfaith' ⟨U, hU_open, hU_ne, hU_fix⟩

theorem main : H1 → H2 → H3 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1.H1 := by
  intro h1 h2 h3 n hn Y _ _ _ _ _ p _ act hcont hfaith
  by_cases hfree : ∃ y : Y, ∀ g : ℤ_[p], g +ᵥ y = y → g = 0
  · obtain ⟨y, hy⟩ := hfree
    have hemb : Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y) := free_orbit_isEmbedding p hy
    rcases hn with rfl | rfl
    · exact h2 p hfaith ⟨y, hy, hemb⟩
    · exact h3 p hfaith ⟨y, hy, hemb⟩
  · push Not at hfree
    have : LocallyCompactSpace Y :=
      locallyCompactSpace_of_chartedSpace (H := EuclideanSpace ℝ (Fin n))
    obtain ⟨k, U, hU_open, hU_ne, hU_fix⟩ := exists_pow_open_fixed p hfree
    exact false_of_open_fixed_pow hn p act hcont.continuous_vadd
      (fun hz ↦ hfaith.eq_of_vadd_eq_vadd hz) h1 k U hU_open hU_ne hU_fix

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1
